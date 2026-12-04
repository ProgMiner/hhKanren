From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Unification.Unification HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalLookup
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsInduction
  HM.Constraints.HMConstraintsLocalPrincipal
  HM.Positions.HMPositionsFamily
  HM.Positions.HMPositionsSaved HM.Positions.HMPositionsRawContext
  HM.Reconstruction.HMReconstructionLinearFrameOrigin
  HM.Reconstruction.HMReconstructionConditionalPrincipalInput
  HM.Reconstruction.HMReconstructionRootResult
  HM.Lexical.HMLexicalGroundReflection
  Pure.Uniform.PureUniformStructural
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.Preparation.RulePreparationSymbolicInterface.
Require Rule.RuleFormulas.
Require Import Substitution.SubstitutionCanonical.

Module SI := RulePreparationSymbolicInterface.
Module RF := RuleFormulas.

(** * Принципиальный вход и форма выражения запроса *)

(** ** Принципиальный вход без предположения о внешнем хранилище

    Вспомогательное конечное состояние выбирается после построения
    системы и не является состоянием исполнения поиска. Принципиальность
    относится к моделям дополненной системы [W+], включая уравнение,
    фиксирующее образ выражения, и к указанной границе факторизации.
    Ранговый исходный вывод и прочие гипотезы теорем не устраняются. *)

(** Условная конструкция принципиального входа для [W+] использует пустое
    хранилище и счётчик, покрывающий нормализованную систему. Внешняя
    модель не ограничивается по идентификаторам своих образов. *)
Theorem hm_application_principal_ground_image_empty_store :
    forall source h r bound level rho alpha old n names frames local
      expr value target start out,
    old + n <= start ->
    symbolic_canonical_shape old alpha -> guided_absorbs rho alpha ->
    scoped_instance rho ->
    hm_observed_stack rho names frames local ->
    hm_lexical_stack names local -> hm_layout_stack_linear frames ->
    hm_ground_expression value -> subst_logical rho expr = value ->
    ids_below start expr -> ids_below start target ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    ranked_uniform h r bound level
      (local ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 value (hm_names names) (subst_logical rho target))) ->
    hm_layout_expr frames value target start level out ->
    exists pi delta,
      scoped_instance pi /\ scoped_instance delta /\
      guided_absorbs pi alpha /\
      SI.symbolic_factor (old + n) rho pi delta /\
      subst_logical pi expr = value /\
      equations_model pi (hm_layout_work out) /\
      (forall model, scoped_instance model -> guided_absorbs model alpha ->
        equations_model model ((expr, value) :: hm_layout_work out) ->
        exists residual, scoped_instance residual /\
          SI.symbolic_factor (old + n) model pi residual).
Proof.
  intros source h r bound level rho alpha old n names frames local expr value
    target start out Start Canon Abs Scoped Stack Lexical Linear Ground Image
    ExprBound TargetBound Frames Query Layout.
  destruct (equations_choose_bound
    (equations_instance alpha ((expr, value) :: hm_layout_work out))
    (old + n)) as [limit [Limit Below]].
  set (s := {| store := StoreImpl.empty; next_id := limit |}).
  assert (Fresh : fresh_state s).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  assert (StoreBelow : store_below start (store s)).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  assert (StoreScoped : scoped_store (store s)).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  assert (Normal : store_normalizes (store s)).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  assert (StoreModel : store_model rho (store s)).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  destruct (hm_application_observed_principal_input_ground_image
    source h r bound level rho alpha old n names frames local expr value target
    start out s Limit Start Canon Abs Fresh StoreBelow Below StoreScoped Normal
    Scoped StoreModel Stack Lexical Linear Ground Image ExprBound TargetBound
    Frames Query Layout)
    as (result & sigma & delta & pi & Run & Sigma & Delta & Pi & PiAbs &
      Factor & PiEq & Expr & Work & Principal).
  exists pi, delta. split; [exact Pi|]. split; [exact Delta|].
  split; [exact PiAbs|]. split; [exact Factor|]. split; [exact Expr|].
  split; [exact Work|].
  intros model ModelScoped ModelAbs Equations.
  assert (EmptyModel : store_model model (store s)).
  { intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  destruct (Principal model EmptyModel ModelScoped ModelAbs Equations)
    as (residual & Residual & _ & Factor').
  exists residual. auto.
Qed.

(** ** Отражение формы исходного выражения *)

(** Чистый вывод типизации отражает ground-форму образа исходного
    открытого выражения; ни сам исходный терм, ни его образ при [alpha]
    заранее ground не предполагаются. *)
Lemma hm_application_source_expression_ground :
    forall B (env : environment B) ctx locals
      (expr ns typ : term B) rho names bound level h r,
    ctx = locals ++ hm_context ->
    hm_lexical_stack names
      (marked_solution_context rho (marked_translate_context locals)) ->
    ranked_uniform h r bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))) ->
    hm_ground_expression (subst_logical rho (apply_bound_env env expr)).
Proof.
  intros B env ctx locals expr ns typ rho names bound level h r Context
    Lexical Source.
  assert (Ctx :
    marked_solution_context rho (marked_translate_context ctx) =
      marked_solution_context rho (marked_translate_context locals) ++
      marked_solution_context rho (marked_translate_context hm_context)).
  { rewrite Context. unfold marked_solution_context, marked_translate_context.
    now rewrite !map_app. }
  rewrite Ctx in Source.
  change (ranked_uniform h r bound level
    (marked_solution_context rho (marked_translate_context locals) ++
      marked_solution_context rho (marked_translate_context hm_context))
    B (solution_environment rho env)
    (MGAtom hm_typeof (args3 (solution_term rho expr)
      (solution_term rho ns) (solution_term rho typ)))) in Source.
  pose proof (hm_ranked_typeof_ground_reflection h r bound level rho
    (marked_solution_context rho (marked_translate_context locals))
    B (solution_environment rho env) (solution_term rho expr)
    (solution_term rho ns) (solution_term rho typ)) as Reflect.
  assert (Keyed : forall c,
    In c (marked_solution_context rho (marked_translate_context locals)) ->
    exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)).
  { intros c Member.
    destruct (hm_lexical_stack_keyed _ _ Lexical c Member) as (key & _ & Tree).
    now exists key. }
  specialize (Reflect Keyed Source).
  now rewrite apply_bound_env_solution_term in Reflect.
Qed.
