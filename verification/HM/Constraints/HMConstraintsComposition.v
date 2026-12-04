From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Unification.UnificationEquations
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsWitness.

(** * Композиция конечных назначений для независимых ветвей

    Исходная модель произвольна и может иметь бесконечную поддержку.
    Сравниваются только конечные списки новых назначений и конечная
    синтаксическая поддержка ограничений. *)

(** Числовые ID в списке назначений, без удаления повторов. *)
Definition hm_assign_ids (xs : list (variable * runtime_term)) : list nat :=
  map (fun p => fst (fst p)) xs.

(** Поддержка логических переменных обеих сторон конечной системы. *)
Definition hm_equations_support (work : list equation) : list variable :=
  flat_map (fun ab => term_logical_support (fst ab) ++
                       term_logical_support (snd ab)) work.

(** Решение одной и той же системы переносится на другую модель, если
    модели совпадают на конечной поддержке её логических переменных.
    Обратный перенос получается перестановкой моделей. *)
Lemma hm_equations_model_support :
    forall work rho sigma,
    (forall x, In x (hm_equations_support work) -> rho x = sigma x) ->
    equations_model rho work -> equations_model sigma work.
Proof.
  intros work rho sigma Agree Model. unfold equations_model in *.
  apply Forall_forall. intros [a b] Member.
  apply Forall_forall with (x := (a, b)) in Model; auto. simpl in *.
  assert (A : subst_logical rho a = subst_logical sigma a).
  { apply hm_fact_instance_support. intros x I. apply Agree.
    unfold hm_equations_support. apply in_flat_map. exists (a, b).
    simpl. split; [exact Member|]. apply in_or_app. now left. }
  assert (B : subst_logical rho b = subst_logical sigma b).
  { apply hm_fact_instance_support. intros x I. apply Agree.
    unfold hm_equations_support. apply in_flat_map. exists (a, b).
    simpl. split; [exact Member|]. apply in_or_app. now right. }
  now rewrite <- A, <- B.
Qed.

(** Независимые границы двух систем синхронизируются единой верхней
    границей; это касается исходных термов уравнений, не образов модели. *)
Lemma hm_equations_below_join :
    forall left right n m bound,
    n <= bound -> m <= bound ->
    equations_below n left -> equations_below m right ->
    equations_below bound (left ++ right).
Proof.
  intros left right n m bound N M Left Right.
  pose proof (equations_below_mono n bound left N Left) as L.
  pose proof (equations_below_mono m bound right M Right) as R.
  unfold equations_below in *. now apply Forall_app.
Qed.

(** Последовательное расширение совпадает с расширением конкатенацией:
    значения назначений не подвергаются повторной подстановке. *)
Lemma hm_extend_append : forall a b rho x,
    hm_constraint_extend (a ++ b) rho x =
    hm_constraint_extend a (hm_constraint_extend b rho) x.
Proof.
  induction a as [|[y t] a IH]; intros b rho x; simpl; [reflexivity|].
  destruct (variable_eq_dec x y); auto.
Qed.

(** Совпадение базовых моделей в одной точке сохраняется произвольным
    общим конечным расширением. *)
Lemma hm_extend_same_point : forall a rho sigma x,
    rho x = sigma x ->
    hm_constraint_extend a rho x = hm_constraint_extend a sigma x.
Proof.
  induction a as [|[y t] a IH]; intros rho sigma x E; simpl; auto.
  destruct (variable_eq_dec x y); auto.
Qed.

(** Добавление правой ветви не меняет значение переменной, ID которой не
    выделялся правой ветвью, даже если этот ID присутствует в старой модели. *)
Lemma hm_extend_append_left_point : forall a b rho x,
    ~ In (fst x) (hm_assign_ids b) ->
    hm_constraint_extend (a ++ b) rho x = hm_constraint_extend a rho x.
Proof.
  intros a b rho x Fresh. rewrite hm_extend_append.
  apply hm_extend_same_point, hm_constraint_extend_outside.
  intro I. apply in_map_iff in I. destruct I as [[y t] [E I]].
  simpl in E. subst y. apply Fresh. unfold hm_assign_ids.
  apply in_map_iff. exists (x, t). auto.
Qed.

(** Аналогичная независимость правой ветви от назначений левой ветви. *)
Lemma hm_extend_append_right_point : forall a b rho x,
    ~ In (fst x) (hm_assign_ids a) ->
    hm_constraint_extend (a ++ b) rho x = hm_constraint_extend b rho x.
Proof.
  intros a b rho x Fresh. rewrite hm_extend_append.
  apply hm_constraint_extend_outside.
  intro I. apply in_map_iff in I. destruct I as [[y t] [E I]].
  simpl in E. subst y. apply Fresh. unfold hm_assign_ids.
  apply in_map_iff. exists (x, t). auto.
Qed.

(** Никакое изменение модели вне поддержки системы не нарушает её
    решения; условие сформулировано по числовым ID и охватывает все уровни. *)
Lemma hm_equations_append_left :
    forall a b rho work,
    (forall x, In x (hm_equations_support work) ->
      ~ In (fst x) (hm_assign_ids b)) ->
    equations_model (hm_constraint_extend a rho) work ->
    equations_model (hm_constraint_extend (a ++ b) rho) work.
Proof.
  intros a b rho work Fresh Model.
  eapply hm_equations_model_support; [|exact Model].
  intros x I. symmetry. now apply hm_extend_append_left_point, Fresh.
Qed.

(** Правый вариант независимости ограничений от чужих свежих ячеек. *)
Lemma hm_equations_append_right :
    forall a b rho work,
    (forall x, In x (hm_equations_support work) ->
      ~ In (fst x) (hm_assign_ids a)) ->
    equations_model (hm_constraint_extend b rho) work ->
    equations_model (hm_constraint_extend (a ++ b) rho) work.
Proof.
  intros a b rho work Fresh Model.
  eapply hm_equations_model_support; [|exact Model].
  intros x I. symmetry. now apply hm_extend_append_right_point, Fresh.
Qed.

(** Два раздельных списка новых ID образуют один список без повторов;
    это сильнее различия пар «ID, уровень». *)
Lemma hm_assign_ids_append_nodup : forall a b,
    NoDup (hm_assign_ids a) -> NoDup (hm_assign_ids b) ->
    (forall id, In id (hm_assign_ids a) -> ~ In id (hm_assign_ids b)) ->
    NoDup (hm_assign_ids (a ++ b)).
Proof.
  intros a b A B Disjoint. unfold hm_assign_ids in *.
  rewrite map_app. now apply NoDup_app.
Qed.

(** Единая модель двух ветвей. Свежие ID ветвей попарно различны,
    каждая ветвь не читает новые ID другой, а каждый записываемый терм
    допустим на уровне своей переменной. Эти условия достаточны для
    сохранения обеих систем и всех старых ID одновременно. *)
Theorem hm_constraint_compose_branches :
    forall rho old_bound a b left right,
    scoped_instance rho ->
    NoDup (hm_assign_ids a) -> NoDup (hm_assign_ids b) ->
    (forall id, In id (hm_assign_ids a) -> ~ In id (hm_assign_ids b)) ->
    Forall (fun xt => old_bound <= fst (fst xt)) (a ++ b) ->
    Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) (a ++ b) ->
    (forall x, In x (hm_equations_support left) ->
      ~ In (fst x) (hm_assign_ids b)) ->
    (forall x, In x (hm_equations_support right) ->
      ~ In (fst x) (hm_assign_ids a)) ->
    equations_model (hm_constraint_extend a rho) left ->
    equations_model (hm_constraint_extend b rho) right ->
    exists model,
      scoped_instance model /\ same_below old_bound model rho /\
      equations_model model (left ++ right) /\
      NoDup (hm_assign_ids (a ++ b)) /\
      forall x t, In (x, t) (a ++ b) -> model x = t.
Proof.
  intros rho old_bound a b left right Scoped A B Disjoint Above Values
    LeftFresh RightFresh LeftModel RightModel.
  assert (UniqueIDs : NoDup (hm_assign_ids (a ++ b))).
  { now apply hm_assign_ids_append_nodup. }
  assert (UniqueVars : NoDup (map fst (a ++ b))).
  { apply (NoDup_map_inv fst (map fst (a ++ b))).
    rewrite map_map. exact UniqueIDs. }
  exists (hm_constraint_extend (a ++ b) rho). split.
  - now apply hm_constraint_extend_scoped.
  - split; [now apply hm_constraint_extend_same_below|].
    split.
    + unfold equations_model in *. apply Forall_app. split.
      * eapply hm_equations_append_left; eauto.
      * eapply hm_equations_append_right; eauto.
    + split; [exact UniqueIDs|].
      intros x t I. now apply hm_constraint_extend_lookup.
Qed.

(** Последовательная композиция допускает, что правая ветвь читает
    назначения левой: она решается уже над расширенной левой моделью.
    Отсутствие новых правых ID в поддержке требуется только левой системе.
    Равенство моделей используется поточечно, без равенства функций. *)
Theorem hm_constraint_compose_sequential :
    forall rho old_bound a b left right,
    scoped_instance rho ->
    NoDup (hm_assign_ids a) -> NoDup (hm_assign_ids b) ->
    (forall id, In id (hm_assign_ids b) -> ~ In id (hm_assign_ids a)) ->
    Forall (fun xt => old_bound <= fst (fst xt)) (b ++ a) ->
    Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) (b ++ a) ->
    (forall x, In x (hm_equations_support left) ->
      ~ In (fst x) (hm_assign_ids b)) ->
    equations_model (hm_constraint_extend a rho) left ->
    equations_model
      (hm_constraint_extend b (hm_constraint_extend a rho)) right ->
    exists model,
      scoped_instance model /\ same_below old_bound model rho /\
      equations_model model (left ++ right) /\
      NoDup (hm_assign_ids (b ++ a)) /\
      forall x t, In (x, t) (b ++ a) -> model x = t.
Proof.
  intros rho old_bound a b left right Scoped A B Disjoint Above Values
    LeftFresh LeftModel RightModel.
  assert (UniqueIDs : NoDup (hm_assign_ids (b ++ a))).
  { now apply hm_assign_ids_append_nodup. }
  assert (UniqueVars : NoDup (map fst (b ++ a))).
  { apply (NoDup_map_inv fst (map fst (b ++ a))).
    rewrite map_map. exact UniqueIDs. }
  exists (hm_constraint_extend (b ++ a) rho). split.
  - now apply hm_constraint_extend_scoped.
  - split; [now apply hm_constraint_extend_same_below|].
    split.
    + unfold equations_model in *. apply Forall_app. split.
      * eapply hm_equations_append_right; eauto.
      * eapply hm_equations_model_support; [|exact RightModel].
        intros x I. symmetry. apply hm_extend_append.
    + split; [exact UniqueIDs|].
      intros x t I. now apply hm_constraint_extend_lookup.
Qed.

(** Следующая свободная граница после последовательного выделения по
    конечной трассе: один ID на каждый свидетель. *)
Definition hm_fact_next_bound (start : nat) (witnesses : list runtime_term) :=
  start + length witnesses.

(** Все ID выделенной трассы строго ниже следующей границы. *)
Lemma hm_fact_allocate_below_next : forall witnesses start x w,
    In (x, w) (hm_fact_allocate start witnesses) ->
    fst x < hm_fact_next_bound start witnesses.
Proof.
  induction witnesses as [|v witnesses IH]; intros start x w Member;
    simpl in Member.
  - contradiction.
  - unfold hm_fact_next_bound. simpl.
    destruct Member as [E|Member].
    + inversion E; subst. simpl. lia.
    + specialize (IH (S start) x w Member).
      unfold hm_fact_next_bound in IH. simpl in IH. lia.
Qed.

(** Последовательное выделение двух трасс буквально совпадает с одним
    выделением их конкатенации. Вторая ветвь начинается в точной следующей
    границе первой, без дополнительного запаса или переименования. *)
Lemma hm_fact_allocate_append : forall first second start,
    hm_fact_allocate start (first ++ second) =
      hm_fact_allocate start first ++
      hm_fact_allocate (hm_fact_next_bound start first) second.
Proof.
  induction first as [|w first IH]; intros second start; simpl.
  - unfold hm_fact_next_bound. simpl. now rewrite Nat.add_0_r.
  - rewrite IH. unfold hm_fact_next_bound in *. simpl.
    replace (start + S (length first)) with (S (start + length first)) by lia.
    reflexivity.
Qed.

(** Интервалы ID двух последовательно выделенных ветвей не пересекаются. *)
Lemma hm_fact_allocated_branches_disjoint : forall first second start id,
    In id (hm_assign_ids (hm_fact_allocate start first)) ->
    ~ In id (hm_assign_ids
      (hm_fact_allocate (hm_fact_next_bound start first) second)).
Proof.
  intros first second start id Left Right.
  unfold hm_assign_ids in *. apply in_map_iff in Left, Right.
  destruct Left as [[x w] [LX InLeft]].
  destruct Right as [[y v] [RY InRight]]. simpl in *. subst id.
  pose proof (hm_fact_allocate_below_next first start x w InLeft).
  pose proof (hm_fact_allocate_above second
    (hm_fact_next_bound start first) y v InRight). lia.
Qed.
