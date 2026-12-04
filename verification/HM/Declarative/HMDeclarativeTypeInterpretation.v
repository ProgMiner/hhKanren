From Stdlib Require Import List Bool Arith.
Require Import Terms HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding.

(** * Термовая интерпретация декларативных типов и схем

    Оценка действует непосредственно на имена HM. Её образы являются
    произвольными runtime-термами; условие [scoped_instance] на логических
    переменных FOHH и предположение о различности образов не вводятся.
    Это синтаксическая интерпретация типов runtime-термами, не оценка
    модели Крипке; её допустимость проверяется на используемых именах. *)

(** ** Интерпретация монотипа и допустимость в мире *)

(** Интерпретация монотипа в произвольной runtime-оценке. *)
Fixpoint hm_sem_type (nu : nat -> runtime_term) (t : hm_type) : runtime_term :=
  match t with
  | TVar x => nu x
  | TInt => tint
  | TBool => tbool
  | TArrow a b => tarrow (hm_sem_type nu a) (hm_sem_type nu b)
  | TPair a b => tpair (hm_sem_type nu a) (hm_sem_type nu b)
  end.

(** Интерпретация зависит только от свободных имён типа. *)
Lemma hm_sem_type_ext : forall t nu mu,
  (forall x, In x (type_fv t) -> nu x = mu x) ->
  hm_sem_type nu t = hm_sem_type mu t.
Proof.
  induction t; intros nu mu Agree; simpl in *; try reflexivity.
  - apply Agree. now left.
  - unfold tarrow. f_equal. f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
  - unfold tpair. f_equal. f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
Qed.

(** Интерпретация совпадает с применением FOHH-оценки к закодированному
    типу при поточечном совпадении лишь на его свободных именах. *)
Lemma hm_sem_type_encode : forall t names nu rho,
  (forall x, In x (type_fv t) -> nu x = rho (names x)) ->
  hm_sem_type nu t = Terms.subst_logical rho (encode_type names t).
Proof.
  induction t; intros names nu rho Agree; simpl in *; try reflexivity.
  - apply Agree. now left.
  - unfold tarrow. simpl. f_equal. f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
  - unfold tpair. simpl. f_equal. f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
Qed.

(** Если образы свободных имён допустимы, то и интерпретация типа
    является допустимым свидетелем в том же мире. *)
Lemma hm_sem_type_wf : forall t nu bound level,
  (forall x, In x (type_fv t) -> runtime_term_wf bound level (nu x)) ->
  runtime_term_wf bound level (hm_sem_type nu t).
Proof.
  induction t; intros nu bound level Valid; simpl in *;
    try solve [apply Valid; now left |
      unfold runtime_term_wf, ids_below, tint, tbool; simpl; firstorder];
    pose proof (IHt1 nu bound level ltac:(
      intros x X; apply Valid, in_or_app; now left)) as Left;
    pose proof (IHt2 nu bound level ltac:(
      intros x X; apply Valid, in_or_app; now right)) as Right;
    clear IHt1 IHt2 Valid;
    unfold tarrow, tpair, runtime_term_wf in *;
    rewrite !ids_below_pair;
    unfold ids_below in *; simpl in *; firstorder.
Qed.

(** Допустимость интерпретации обратно ограничивает образ каждого реально
    встречающегося имени; неиспользуемые образы остаются произвольными. *)
Lemma hm_sem_type_occurs_wf : forall t nu bound level x,
  In x (type_fv t) ->
  runtime_term_wf bound level (hm_sem_type nu t) ->
  runtime_term_wf bound level (nu x).
Proof.
  induction t; intros nu bound level x Occ Valid; simpl in *.
  - destruct Occ as [E|[]]. now subst x.
  - contradiction.
  - contradiction.
  - destruct (in_app_or _ _ _ Occ) as [Left|Right];
      unfold tarrow, runtime_term_wf in Valid; simpl in Valid;
      rewrite !ids_below_pair in Valid.
    + eapply IHt1; [exact Left|]. unfold runtime_term_wf. tauto.
    + eapply IHt2; [exact Right|]. unfold runtime_term_wf. tauto.
  - destruct (in_app_or _ _ _ Occ) as [Left|Right];
      unfold tpair, runtime_term_wf in Valid; simpl in Valid;
      rewrite !ids_below_pair in Valid.
    + eapply IHt1; [exact Left|]. unfold runtime_term_wf. tauto.
    + eapply IHt2; [exact Right|]. unfold runtime_term_wf. tauto.
Qed.

(** ** Инстанцирование и локальное открытие схем *)

(** Значение переменной после декларативного инстанцирования: замена
    одновременна и внутри выбранного образа повторно не применяется. *)
Definition hm_sem_instance_assignment nu bound theta x :=
  if existsb (Nat.eqb x) bound then
    match subst_lookup x theta with
    | Some t => hm_sem_type nu t
    | None => nu x
    end
  else nu x.

(** Интерпретация коммутирует с декларативным инстанцированием без
    требования глобальной корректности или scoped-свойства оценки. *)
Lemma hm_sem_instance_type : forall t nu bound theta,
  hm_sem_type nu (instantiate_type bound theta t) =
  hm_sem_type (hm_sem_instance_assignment nu bound theta) t.
Proof.
  induction t; intros nu bound theta; unfold instantiate_type in *; simpl;
    try reflexivity.
  - unfold hm_sem_instance_assignment.
    destruct (existsb (Nat.eqb n) bound); [destruct (subst_lookup n theta)|];
      reflexivity.
  - now rewrite IHt1, IHt2.
  - now rewrite IHt1, IHt2.
Qed.

(** Локальное открытие заменяет именно указанный конечный набор имён;
    остальные образы остаются общими для всего захваченного окружения. *)
Definition hm_sem_override (xs : list nat) (nu witness : nat -> runtime_term)
    (x : nat) : runtime_term :=
  if in_dec Nat.eq_dec x xs then witness x else nu x.

(** Образы при локальном открытии допустимы, если обе исходные оценки
    допустимы в текущем мире. *)
Lemma hm_sem_override_wf : forall xs nu witness bound level,
  (forall x, runtime_term_wf bound level (nu x)) ->
  (forall x, In x xs -> runtime_term_wf bound level (witness x)) ->
  forall x, runtime_term_wf bound level (hm_sem_override xs nu witness x).
Proof.
  intros xs nu witness bound level Valid Witness x.
  unfold hm_sem_override. destruct (in_dec Nat.eq_dec x xs); auto.
Qed.

(** Свободные имена старого окружения не меняются при открытии именно
    кванторов декларативного обобщения, независимо от образов оценки. *)
Lemma hm_sem_generalization_fixed : forall g t nu witness x,
  In x (env_fv g) ->
  hm_sem_override (gen_vars g t) nu witness x = nu x.
Proof.
  intros g t nu witness x Env. unfold hm_sem_override.
  destruct (in_dec Nat.eq_dec x (gen_vars g t)) as [InGen|Out]; auto.
  apply gen_vars_spec in InGen. tauto.
Qed.

(** Открытие схемы использует отдельные значения её связанных имён,
    не затрагивая исходную оценку свободной части. *)
Definition hm_sem_scheme (nu witness : nat -> runtime_term) (s : hm_scheme) :=
  hm_sem_type (hm_sem_override (scheme_bound s) nu witness) (scheme_body s).

(** Открытая схема зависит от исходной оценки только на своих свободных
    именах; совпадения и составная структура образов несущественны. *)
Lemma hm_sem_scheme_ext : forall s nu mu witness,
  (forall x, In x (scheme_fv s) -> nu x = mu x) ->
  hm_sem_scheme nu witness s = hm_sem_scheme mu witness s.
Proof.
  intros s nu mu witness Agree. unfold hm_sem_scheme.
  apply hm_sem_type_ext. intros x X.
  unfold hm_sem_override.
  destruct (in_dec Nat.eq_dec x (scheme_bound s)) as [Bound|Free]; auto.
  apply Agree. unfold scheme_fv. apply filter_In. split; [exact X|].
  apply Bool.negb_true_iff.
  destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E; [|reflexivity].
  apply existsb_exists in E as [y [Y E]]. apply Nat.eqb_eq in E.
  subst y. contradiction.
Qed.

(** Переоценка обобщённых переменных сохраняет любую старую схему из Γ
    при каждом выборе её собственных связанных свидетелей. *)
Lemma hm_sem_generalization_preserves_scheme :
  forall g t s nu general_witness scheme_witness,
  In s g ->
  hm_sem_scheme (hm_sem_override (gen_vars g t) nu general_witness)
    scheme_witness s =
  hm_sem_scheme nu scheme_witness s.
Proof.
  intros g t s nu general_witness scheme_witness InS.
  apply hm_sem_scheme_ext. intros x X.
  apply hm_sem_generalization_fixed.
  unfold env_fv. apply in_flat_map. exists s. auto.
Qed.

(** Любой декларативный экземпляр схемы реализуется конкретными
    допустимыми свидетелями связанных имён. Неиспользуемые кванторы
    получают константу; образы переменных в результате могут быть
    произвольными runtime-термами. *)
Theorem hm_sem_instance_witness :
  forall s t nu bound level,
  instance s t ->
  runtime_term_wf bound level (hm_sem_type nu t) ->
  exists witness,
    (forall x, In x (scheme_bound s) -> runtime_term_wf bound level (witness x)) /\
    hm_sem_scheme nu witness s = hm_sem_type nu t.
Proof.
  intros s t nu bound level [theta Equal] Valid.
  unfold instantiate in Equal. rewrite <- Equal in Valid.
  rewrite hm_sem_instance_type in Valid.
  set (sigma := hm_sem_instance_assignment nu (scheme_bound s) theta).
  set (witness := fun x =>
    if in_dec Nat.eq_dec x (type_fv (scheme_body s)) then sigma x else tint).
  exists witness. split.
  - intros x Bound. unfold witness.
    destruct (in_dec Nat.eq_dec x (type_fv (scheme_body s))) as [Occ|Absent].
    + eapply hm_sem_type_occurs_wf; eauto.
    + unfold runtime_term_wf, ids_below, tint. simpl. firstorder.
  - unfold hm_sem_scheme. rewrite <- Equal, hm_sem_instance_type.
    change (hm_sem_type
      (hm_sem_override (scheme_bound s) nu witness) (scheme_body s) =
      hm_sem_type sigma (scheme_body s)).
    apply hm_sem_type_ext. intros x Occ.
    unfold hm_sem_override, witness.
    destruct (in_dec Nat.eq_dec x (scheme_bound s)) as [Bound|Free].
    + destruct (in_dec Nat.eq_dec x (type_fv (scheme_body s)));
        [reflexivity|contradiction].
    + unfold sigma, hm_sem_instance_assignment.
      destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E; [|reflexivity].
      apply existsb_exists in E as [y [Y E]]. apply Nat.eqb_eq in E.
      subst y. contradiction.
Qed.
