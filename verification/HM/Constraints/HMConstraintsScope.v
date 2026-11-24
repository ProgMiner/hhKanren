From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsCanonical.

(** * Структурная независимость связности от мономорфных типов

    Этот слой не меняет соответствие фактических замыканий и не
    утверждает, что расширение модели сохраняет буквальное равенство
    функций их окружений. *)

(** Совместимые по связности кадры различаются только символическим
    типом мономорфного параметра. Законы сохраняют точный RHS, а фактные
    схемы — точное исходное замыкание и eigen-ключ. *)
Inductive hm_scope_frame_compatible :
    hm_constraint_frame -> hm_constraint_frame -> Prop :=
| hm_scope_frame_mono : forall a b,
    hm_scope_frame_compatible (hm_cmono a) (hm_cmono b)
| hm_scope_frame_fact : forall key c,
    hm_scope_frame_compatible (hm_cfact key c) (hm_cfact key c)
| hm_scope_frame_law : forall value,
    hm_scope_frame_compatible (hm_claw value) (hm_claw value).

(** Совместимость списков переносит выбор кадра по тому же индексу. *)
Lemma hm_scope_compatible_nth :
    forall a b, Forall2 hm_scope_frame_compatible a b ->
    forall i x, nth_error a i = Some x ->
    exists y, nth_error b i = Some y /\ hm_scope_frame_compatible x y.
Proof.
  intros a b Related. induction Related; intros i z At;
    destruct i; simpl in *; try discriminate.
  - inversion At; subst. eauto.
  - now apply IHRelated.
Qed.

(** Структурная связность не зависит от конкретных мономорфных типов.
    Доказательство проходит также через любое число раскрытий [let] в
    соответствующих старых хвостах. *)
Theorem hm_layout_wellscoped_mono_transport :
    forall frames e, hm_layout_wellscoped frames e ->
    forall frames', Forall2 hm_scope_frame_compatible frames frames' ->
      hm_layout_wellscoped frames' e.
Proof.
  intros frames e Scope. induction Scope; intros frames' Related.
  - constructor.
  - constructor.
  - destruct (hm_scope_compatible_nth _ _ Related i (hm_cmono u) H)
      as (f & At & Compatible).
    inversion Compatible; subst. eapply hm_ws_mono. exact At.
  - destruct (hm_scope_compatible_nth _ _ Related i (hm_cfact key c) H)
      as (f & At & Compatible).
    inversion Compatible; subst. eapply hm_ws_scheme; eauto.
  - destruct (Forall2_app_inv_l prefix (hm_claw value :: older) Related)
      as (prefix' & rest' & Prefix & Rest & Frames).
    inversion Rest; subst.
    match goal with
    | C : hm_scope_frame_compatible (hm_claw value) ?f |- _ =>
        inversion C; subst
    end.
    eapply hm_ws_law.
    + pose proof (Forall2_length Prefix). lia.
    + eapply IHScope; eauto.
  - apply hm_ws_lambda. intros arg.
    eapply (H0 arg). constructor; [apply hm_scope_frame_mono|exact Related].
  - apply hm_ws_apply; [now apply IHScope1|now apply IHScope2].
  - apply hm_ws_pair; [now apply IHScope1|now apply IHScope2].
  - apply hm_ws_let.
    + now apply IHScope1.
    + apply IHScope2. constructor; [constructor|exact Related].
Qed.

(** В частности, одного доказательства связности тела λ при некотором
    типе параметра достаточно для всех типов. Это чистый структурный
    перенос, а не построение модели уравнений. *)
Corollary hm_lambda_scope_all_mono_types :
    forall stack body a,
    hm_layout_wellscoped (hm_cmono a :: stack) body ->
    forall b, hm_layout_wellscoped (hm_cmono b :: stack) body.
Proof.
  intros stack body a Scope b.
  eapply hm_layout_wellscoped_mono_transport; [exact Scope|].
  constructor; [constructor|]. clear Scope.
  induction stack; constructor; auto. destruct a0; constructor.
Qed.

(** Если лексическое окружение содержит в каком-либо связанном имени
    изменяемую ячейку, его полные образы до и после конечного расширения
    различаются. Это верно даже когда данное связанное имя не встречается
    в текущей формуле; никакого предположения о конечной поддержке [rho]
    и никакой функциональной экстенсиональности не используется. *)
Lemma hm_full_environment_changes_at_assigned_cell :
    forall B (env : environment B) b rho assignments x value,
    env b = LVar x ->
    rho x <> value ->
    NoDup (map fst assignments) ->
    In (x, value) assignments ->
    solution_environment (hm_constraint_extend assignments rho) env <>
      solution_environment rho env.
Proof.
  intros B env b rho assignments x value Cell Different Unique Member Equal.
  pose proof (f_equal (fun f => f b) Equal) as At.
  unfold solution_environment in At. rewrite Cell in At. simpl in At.
  rewrite (hm_constraint_extend_lookup assignments rho x value Unique Member)
    in At.
  apply Different. symmetry. exact At.
Qed.
