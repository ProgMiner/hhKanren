From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Renaming.
Require Export Substitution.Substitution.

(** * Разыменование головы

    Разыменование [walk] читает запись, пока текущий терм — логическая
    переменная с видимым ключом. Оно останавливается на переменной без
    записи, eigen-переменной, константе или паре. В компоненты пары оно
    не спускается; их обход относится к полной нормализации. Цикл на пути
    по ключам может исключить конечный вывод, но это не явный отказ
    унификации. *)
Inductive walk (s : StoreImpl.t) : runtime_term -> runtime_term -> Prop :=
(** Свободная переменная остаётся собой. *)
| Walk_free : forall x,
    StoreImpl.lookup x s = None -> walk s (LVar x) (LVar x)
(** Для логической переменной с записью продолжаем разыменование её значения. *)
| Walk_bound : forall x t u,
    StoreImpl.lookup x s = Some t -> walk s t u -> walk s (LVar x) u
(** Eigen-переменная уже является головой. *)
| Walk_eigen : forall x, walk s (EVar x) (EVar x)
(** Константа уже является головой. *)
| Walk_constant : forall c, walk s (Cst c) (Cst c)
(** Пара является головой: компоненты здесь не обходятся. *)
| Walk_pair : forall a b, walk s (Con a b) (Con a b).

(** Петля на себе не допускает конечного walk: индукция по выводу приводит
    к тому же случаю с меньшим выводом. *)
Theorem walk_self_loop_no_result : forall s x,
    StoreImpl.lookup x s = Some (LVar x) -> forall u, ~ walk s (LVar x) u.
Proof.
  intros s x L u W.
  remember (LVar x) as t eqn:E.
  induction W; inversion E; subst; try congruence.
  apply IHW; congruence.
Qed.

(** Добавление связи свободного [x] заменяет в результате [walk] лишь головной
    корень [x] на [u], если [u] свободен в новом хранилище. Это применение
    одношаговой подстановки [instance_single] к голове. Индукция по пути
    сохраняет прежние связи и отдельно разбирает свободный конечный корень. *)
Lemma walk_bind_root : forall s x u t h,
    StoreImpl.lookup x s = None -> unbound_term (StoreImpl.set x u s) u ->
    walk s t h ->
    walk (StoreImpl.set x u s) t
      (match h with LVar y => instance_single x u y | _ => h end).
Proof.
  intros s x u t h Free U W; induction W; simpl.
  - unfold instance_single.
    destruct (variable_eq_dec x0 x) as [E|E].
    + subst. eapply Walk_bound; [apply StoreImpl.lookup_set_eq|].
      destruct u as [v|v|z|c|a b].
      * apply Walk_free, U, Occurs_variable.
      * constructor.
      * destruct z.
      * constructor.
      * constructor.
    + apply Walk_free. now rewrite StoreImpl.lookup_set_neq.
  - eapply Walk_bound; [|exact IHW].
    rewrite StoreImpl.lookup_set_neq; [exact H|congruence].
  - constructor.
  - constructor.
  - constructor.
Qed.

(** Разыменование использует только допустимые видимые записи. *)
Lemma walk_leaves_in : forall L R s t u,
  walk s t u -> store_leaves_in L R s ->
  term_names_satisfy L R t -> term_names_satisfy L R u.
Proof.
  intros L R s t u W S. induction W; auto.
  intros _. apply IHW. exact (proj2 (S _ _ H)).
Qed.

(** Конечное разыменование коммутирует с переименованием. Для этого не
    нужны ни нормализуемость, ни завершение произвольного [walk]. *)
Lemma search_walk_rename : forall st a b,
    walk st a b -> forall f st', search_store_rel f st st' ->
    walk st' (rename_free_term f a) (rename_free_term f b).
Proof.
  intros st a b W; induction W; intros f st' [F Range]; simpl.
  - apply Walk_free. now rewrite F, H.
  - eapply Walk_bound; [rewrite F, H; reflexivity|].
    apply IHW; now split.
  - constructor.
  - constructor.
  - constructor.
Qed.

(** Переменная в результате разыменования свободна: индукция по выводу
    приводит к правилу [Walk_free]. *)
Lemma walk_variable_free : forall s t y,
    walk s t (LVar y) -> StoreImpl.lookup y s = None.
Proof.
  intros s t y W; remember (LVar y) as h eqn:E.
  induction W; inversion E; subst; eauto.
Qed.

(** Поскольку отношение допускает циклическое хранилище, существование
    конечного разыменования записываем отдельно, а не предполагаем для любого
    терма. *)
Definition walkable (s : StoreImpl.t) (t : runtime_term) : Prop :=
  exists u, walk s t u.

(** Разыменование сохраняет ограничение идентификаторов при store_below;
    индукция использует ограничение значения каждой найденной связи. *)
Lemma walk_ids_below : forall s t u n,
    walk s t u -> store_below n s -> ids_below n t -> ids_below n u.
Proof.
  intros s t u n W; induction W; intros B T; try assumption.
  apply IHW; auto. apply (proj2 (B _ _ H)).
Qed.

(** Результат разыменовывается в себя; индукция доходит до конечной головы. *)
Lemma walk_head_stable : forall s t u,
    walk s t u -> walk s u u.
Proof.
  intros s t u W; induction W; try assumption; constructor; assumption.
Qed.

(** Конечный результат единственен: индукция сопоставляет выводы и lookup. *)
Lemma walk_deterministic : forall s t u v,
  walk s t u -> walk s t v -> u = v.
Proof.
  intros s t u v H. revert v.
  induction H; intros v Hv; inversion Hv; subst; try reflexivity;
    try congruence.
  match goal with
  | H1 : StoreImpl.lookup _ _ = Some _, H2 : StoreImpl.lookup _ _ = Some _ |- _ =>
      rewrite H1 in H2; inversion H2; subst; eauto
  end.
Qed.

(** ** Разыменование в модели хранилища *)

(** Модель хранилища отождествляет терм с его разыменованной головой;
    при переходе по записи используется уравнение модели и индукция. *)
Lemma walk_instance : forall s t u rho,
    walk s t u -> store_model rho s -> subst_logical rho t = subst_logical rho u.
Proof.
  intros s t u rho H; induction H; intros Hmodel; simpl; try reflexivity.
  transitivity (subst_logical rho t).
  - now apply Hmodel.
  - now apply IHwalk.
Qed.

(** Eigen-переменная уровня выше уровня [x] исключает равенство образов
    после обхода: оно нарушило бы ограничение видимости в образе [x]. *)
Lemma walked_escape_no_model : forall s x t y rho,
    walk (store s) t (EVar y) -> snd x < snd y ->
    store_model rho (store s) -> scoped_instance rho ->
    rho x <> subst_logical rho t.
Proof.
  intros s x t y rho W L M S E.
  pose proof (walk_instance _ _ _ _ W M) as I.
  rewrite I in E; simpl in E.
  specialize (S x); rewrite E in S; simpl in S; lia.
Qed.

(** Вхождение [x] под конструктором пары исключает конечное решение уравнения;
    переносим равенство через [walk] и применяем лемму о вхождении. *)
Lemma walked_occurs_pair_no_model : forall s x t a b rho,
    walk (store s) t (Con a b) -> occurs x (Con a b) ->
    store_model rho (store s) -> rho x <> subst_logical rho t.
Proof.
  intros s x t a b rho W O M E.
  apply (subst_logical_occurs_pair x a b rho O).
  rewrite <- (walk_instance _ _ _ _ W M). exact E.
Qed.

(** Разыменование сохраняет область видимости в scoped_store; для связи
    ограничение её значения переносится монотонностью уровней. *)
Lemma walk_preserves_scope : forall s t u,
    walk s t u -> scoped_store s -> forall k,
    scoped_term k t -> scoped_term k u.
Proof.
  intros s t u W; induction W; intros S k T; try exact T.
  apply IHW; [exact S|].
  eapply scoped_term_mono; [exact T|].
  now apply S with (x := x).
Qed.

(** ** Ограниченное вычисление головы *)

(** Теперь, имея свойства отношения, можно потребовать от вычисления головы
    сертификат именно этого отношения. Предпосылка [walkable] не обещает
    результата для циклической цепочки. *)
Module Type WALK_API.
  (** Вычисляет голову с сертификатом конечного разыменования. *)
  Parameter walk_certificate : forall (s : StoreImpl.t) (t : runtime_term),
    walkable s t -> {u : runtime_term | walk s t u}.
End WALK_API.

(** Реализация выбирает достаточную границу по числу видимых ключей. *)
Module WalkImplementation : WALK_API.

(** Разыменование с произвольным запасом шагов. [None] здесь может означать
    только недостаток запаса и не является отказом унификации. *)
Fixpoint walk_steps (fuel : nat) (s : StoreImpl.t) (t : runtime_term)
    : option runtime_term :=
  match fuel with
  | O => None
  | S fuel' =>
      match t with
      | LVar x =>
          match StoreImpl.lookup x s with
          | None => Some t
          | Some t' => walk_steps fuel' s t'
          end
      | EVar _ | Cst _ | Con _ _ => Some t
      | BVar x => match x with end
      end
  end.

(** Для фиксированного запуска берём число видимых ключей и ещё один шаг на
    распознавание конечной головы. Ниже будет доказано, что этого запаса хватает
    всякий раз, когда конечный вывод [walk] существует. *)
Definition walk_bounded (s : StoreImpl.t) (t : runtime_term)
    : option runtime_term :=
  walk_steps (S (length (StoreImpl.keys s))) s t.

(** Ограниченное вычисление не придумывает новых результатов: по каждому его
    успеху восстанавливается вывод [walk]. Индукция по запасу сопоставляет
    рекурсивному вызову переход по найденной связи. *)
Theorem walk_steps_sound : forall fuel s t u,
    walk_steps fuel s t = Some u -> walk s t u.
Proof.
  induction fuel as [|fuel IH]; intros s t u H; [discriminate|].
  destruct t as [x|x|x|c|a b]; simpl in H.
  - destruct (StoreImpl.lookup x s) as [v|] eqn:E.
    + eapply Walk_bound; [exact E|]. now apply IH.
    + inversion H; subst. now apply Walk_free.
  - inversion H; subst. constructor.
  - destruct x.
  - inversion H; subst. constructor.
  - inversion H; subst. constructor.
Qed.

(** Любой конечный вывод walk воспроизводится при некотором запасе;
    индукция добавляет единицу на каждую пройденную связь. *)
Theorem walk_steps_complete : forall s t u,
    walk s t u -> exists fuel, walk_steps fuel s t = Some u.
Proof.
  intros s t u W; induction W.
  - exists 1; simpl; now rewrite H.
  - destruct IHW as [fuel F]. exists (S fuel); simpl; now rewrite H.
  - exists 1; reflexivity.
  - exists 1; reflexivity.
  - exists 1; reflexivity.
Qed.

(** Увеличение запаса не меняет успешный результат: индукция по исходному
    запасу повторяет те же поиски связей, а на конечной голове результат
    уже не зависит от оставшегося запаса. Для [None] такого утверждения нет. *)
Lemma walk_steps_more : forall fuel s t u,
    walk_steps fuel s t = Some u -> forall extra,
    walk_steps (fuel + extra) s t = Some u.
Proof.
  induction fuel as [|fuel IH]; intros s t u H extra; [discriminate|].
  destruct t as [x|x|x|c|a b]; simpl in *.
  - destruct (StoreImpl.lookup x s) as [v|] eqn:E; [now apply IH|exact H].
  - exact H.
  - destruct x.
  - exact H.
  - exact H.
Qed.

(** Таким образом, существование подходящего запаса характеризует именно
    конечные выводы [walk]. Эта эквивалентность пока не выбирает запас заранее:
    фиксированную границу обоснуем с помощью следа логических переменных
    с записями в хранилище. *)
Theorem walk_steps_spec : forall s t u,
    walk s t u <-> exists fuel, walk_steps fuel s t = Some u.
Proof.
  split; [apply walk_steps_complete|].
  intros [fuel H]; eapply walk_steps_sound; eauto.
Qed.

(** Успех вычисления с фиксированной границей корректен по walk_steps_sound. *)
Theorem walk_bounded_sound : forall s t u,
    walk_bounded s t = Some u -> walk s t u.
Proof. unfold walk_bounded; eauto using walk_steps_sound. Qed.

(** ** Достаточный запас и сертификат разыменования *)

(** След содержит пройденные логические переменные с записями без повторов;
    все они входят в ключи хранилища. Длина следа плюс единица — минимальный
    успешный запас.
    Повтор привёл бы к противоречию между неудачей с меньшим запасом и
    сохранением успеха при увеличении запаса. *)
Lemma walk_trace : forall s t u, walk s t u ->
    exists xs, NoDup xs /\
      (forall x, In x xs -> In x (StoreImpl.keys s)) /\
      walk_steps (S (length xs)) s t = Some u /\
      walk_steps (length xs) s t = None /\
      (forall x, In x xs -> exists n, n <= S (length xs) /\
        walk_steps n s (LVar x) = Some u).
Proof.
  intros s t u W; induction W.
  - exists []; simpl. rewrite H.
    repeat split; try reflexivity; try constructor; intros; contradiction.
  - destruct IHW as [xs [ND [Keys [Success [Failure Members]]]]].
    assert (Fresh : ~ In x xs).
    { intro InX. destruct (Members x InX) as [n [Bound Result]].
      assert (AtBound : walk_steps (S (length xs)) s (LVar x) = Some u).
      { replace (S (length xs)) with (n + (S (length xs) - n)) by lia.
        now apply walk_steps_more. }
      simpl in AtBound. rewrite H, Failure in AtBound. discriminate. }
    exists (x :: xs). simpl. repeat split.
    + constructor; assumption.
    + intros y [E|InY]; [subst; apply StoreImpl.keys_spec; eauto|now apply Keys].
    + rewrite H. exact Success.
    + rewrite H. exact Failure.
    + intros y [E|InY].
      * subst y. exists (S (S (length xs))); split; [lia|].
        simpl. rewrite H. exact Success.
      * destruct (Members y InY) as [n [Bound Result]].
        exists n; split; [lia|exact Result].
  - exists []; simpl. repeat split; try reflexivity; try constructor;
      intros; contradiction.
  - exists []; simpl. repeat split; try reflexivity; try constructor;
      intros; contradiction.
  - exists []; simpl. repeat split; try reflexivity; try constructor;
      intros; contradiction.
Qed.

(** Фиксированной границы хватает для любого конечного walk: след без повторов
    не длиннее списка ключей, а дополнительный запас сохраняет результат. *)
Theorem walk_bounded_complete : forall s t u,
    walk s t u -> walk_bounded s t = Some u.
Proof.
  intros s t u W.
  destruct (walk_trace s t u W) as [xs [ND [Keys [Success _]]]].
  assert (Bound : length xs <= length (StoreImpl.keys s)).
  { apply NoDup_incl_length; assumption. }
  unfold walk_bounded.
  replace (S (length (StoreImpl.keys s))) with
    (S (length xs) + (length (StoreImpl.keys s) - length xs)) by lia.
  now apply walk_steps_more.
Qed.

(** Ограниченное вычисление даёт голову с доказательством [walk]. Ветвь
    исчерпания запаса противоречит предпосылке [walkable] по только что
    доказанной полноте фиксированной границы. *)
Definition walk_certificate (s : StoreImpl.t) (t : runtime_term)
    (W : walkable s t) : {u : runtime_term | walk s t u}.
Proof.
  destruct (walk_bounded s t) as [u|] eqn:Result.
  - exists u. now apply walk_bounded_sound.
  - exfalso. destruct W as [u H].
    apply walk_bounded_complete in H. congruence.
Defined.

End WalkImplementation.
Export WalkImplementation.

(** Извлекает голову из сертификата конечного разыменования. *)
Definition walk_total (s : StoreImpl.t) (t : runtime_term)
    (W : walkable s t) : runtime_term :=
  proj1_sig (walk_certificate s t W).

(** Извлечённая голова удовлетворяет walk по второй проекции сертификата. *)
Theorem walk_total_spec : forall s t W,
    walk s t (walk_total s t W).
Proof. intros; apply (proj2_sig (walk_certificate s t W)). Qed.

(** Любой другой результат равен извлечённому по детерминированности walk. *)
Theorem walk_total_unique : forall s t W u,
    walk s t u -> walk_total s t W = u.
Proof. intros; eapply walk_deterministic; eauto using walk_total_spec. Qed.

(** Рассмотрим теперь добавление связи между двумя различными свободными
    переменными [old] и [fresh]. Старый конечный вывод [walk] переносится в
    расширенное хранилище: если его результатом была [old], новая голова есть
    [fresh]; все остальные головы не меняются. Именно это изменение выражает
    [rename_head] из [Terms], не затрагивая компоненты пары. Индукция по старому
    выводу сохраняет прежние связи и разбирает свободную конечную голову. *)
Lemma walk_root_rename : forall s old fresh t u,
    old <> fresh -> StoreImpl.lookup old s = None -> StoreImpl.lookup fresh s = None ->
    walk s t u ->
    walk (StoreImpl.set old (LVar fresh) s) t (rename_head old fresh u).
Proof.
  intros s old fresh t u Ne Old Fresh W.
  induction W; simpl.
  - unfold instance_single. destruct (variable_eq_dec x old) as [E|E].
    + subst x. eapply Walk_bound; [apply StoreImpl.lookup_set_eq|].
      apply Walk_free. rewrite StoreImpl.lookup_set_neq; [exact Fresh|congruence].
    + apply Walk_free. now rewrite StoreImpl.lookup_set_neq.
  - eapply Walk_bound; [|exact IHW].
    rewrite StoreImpl.lookup_set_neq; [exact H|]. congruence.
  - constructor.
  - constructor.
  - constructor.
Qed.
