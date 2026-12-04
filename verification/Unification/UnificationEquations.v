From Stdlib Require Import List Lia.
Require Import Terms Renaming.

(** * Системы уравнений над термами

    Вход унификации содержит конечный список уравнений сверх тех, что уже
    записаны в хранилище. Порядок списка важен для обработки, но не для
    понятия решения. Здесь задаём условия на сам список, независимо
    от хранилища и способа поиска. *)

(** Уравнение состоит из двух runtime-термов. *)
Definition equation := (runtime_term * runtime_term)%type.

(** Обе стороны каждого уравнения используют лишь допустимые листья. *)
Definition equations_leaves_in L R (work : list equation) : Prop :=
  Forall (fun ab => term_names_satisfy L R (fst ab) /\
                    term_names_satisfy L R (snd ab)) work.

(** Список уравнений переименовывается по обеим сторонам, сохраняя порядок. *)
Definition search_rename_work n m (work : list equation) : list equation :=
  map (fun ab => (rename_free_term (search_rename_var n m) (fst ab),
                  rename_free_term (search_rename_var n m) (snd ab))) work.

(** Подстановка решает систему, если синтаксически равны её образы левой
    и правой стороны каждого уравнения. Допустимость по уровням и
    удовлетворение связей хранилища — отдельные требования. *)
Definition equations_model (rho : variable -> runtime_term)
    (work : list equation) : Prop :=
  Forall (fun ab => subst_logical rho (fst ab) = subst_logical rho (snd ab)) work.

(** Одновременная подстановка в обе стороны каждого уравнения. *)
Definition equations_instance (rho : variable -> runtime_term)
    (work : list equation) : list equation :=
  map (fun ab => (subst_logical rho (fst ab), subst_logical rho (snd ab))) work.

(** Решение преобразованной системы равносильно решению исходной
    при композиции подстановок: сначала [inner], затем [outer]. *)
Lemma equations_model_instance : forall work inner outer,
    equations_model outer (equations_instance inner work) <->
    equations_model (compose_instance outer inner) work.
Proof.
  intros work inner outer.
  unfold equations_model, equations_instance, compose_instance.
  rewrite Forall_map, !Forall_forall.
  split; intros H [a b] Member; specialize (H (a, b) Member);
    simpl in *.
  - now rewrite !subst_logical_compose in H.
  - now rewrite !subst_logical_compose.
Qed.

(** Общая граница для списка уравнений позволяет выбирать новые имена так,
    чтобы они не встречались ни в одной из ещё не обработанных сторон. *)
Definition equations_below n (work : list equation) :=
  Forall (fun ab => ids_below n (fst ab) /\ ids_below n (snd ab)) work.

(** Увеличение границы сохраняет ограниченность списка: применяем монотонность
    идентификаторов к обеим сторонам каждого уравнения. *)
Lemma equations_below_mono : forall n m work,
    n <= m -> equations_below n work -> equations_below m work.
Proof.
  intros n m work L B; eapply Forall_impl; [|exact B].
  intros [a b] [A B']; split; eapply ids_below_mono; eauto.
Qed.

(** Конечная система и заранее заданная граница допускают общую большую
    границу; это свойство синтаксиса не предполагает существования модели. *)
Lemma equations_choose_bound :
    forall work base, exists limit,
      base <= limit /\ equations_below limit work.
Proof.
  induction work as [|[a b] work IH]; intros base.
  - exists base. split; [lia|constructor].
  - destruct (runtime_ids_have_bound a) as [na A].
    destruct (runtime_ids_have_bound b) as [nb B].
    destruct (IH (Nat.max base (Nat.max na nb))) as [limit [Bound Work]].
    exists limit. split; [lia|]. constructor; [|exact Work].
    split.
    + eapply (ids_below_mono na limit); [lia|exact A].
    + eapply (ids_below_mono nb limit); [lia|exact B].
Qed.

(** Модель ограниченного списка переносится между подстановками, совпадающими
    ниже его границы; границу можно увеличить. Доказательство действует поэлементно. *)
Lemma equations_transport : forall n m rho sigma work,
    n <= m -> same_below n rho sigma -> equations_below n work ->
    equations_model rho work ->
    equations_below m work /\ equations_model sigma work.
Proof.
  intros n m rho sigma work L A B M; split.
  - eapply Forall_impl; [|exact B]; intros [a b] [X Y]; split;
      eapply ids_below_mono; eauto.
  - unfold equations_below in B; unfold equations_model in *.
    rewrite Forall_forall in *; intros [a b] I.
    destruct (B _ I) as [X Y]; specialize (M _ I); simpl in *.
    now rewrite <- (subst_logical_same_below n rho sigma a X A),
      <- (subst_logical_same_below n rho sigma b Y A).
Qed.
