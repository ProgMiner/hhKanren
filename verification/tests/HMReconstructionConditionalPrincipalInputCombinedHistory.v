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

Module SI := RulePreparationSymbolicInterface.
Module RF := RuleFormulas.

Require Import HM.Reconstruction.HMReconstructionConditionalPrincipalInputCombined.
Require Import tests.HMPositionsFamilyHistory.
Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsRawContextHistory.
Require Import tests.HMPositionsSavedHistory.
Require Import tests.HMReconstructionLinearFrameOriginHistory.
Require Import Substitution.SubstitutionCanonical.

(** * Специализации старого семейства с фиксированным корнем *)

(** Для общего сырого стека строится принципиальный [pi] системы [W+]
    и восстанавливается исходный запрос при [pi]. Ground-свойство образа
    при [rho] предъявляется явно; сырой аргумент может содержать свободные
    логические переменные. *)
Theorem hm_application_common_stack_principal_query :
    forall B (env : environment B) ctx locals
      (expr ns typ : term B) old n level alpha rho
      names frames bound hq rq rk,
    RF.context_wf old level ctx ->
    environment_wf old level env ->
    RF.goal_wf old level (RF.GAtom hm_typeof (args3 expr ns typ)) ->
    symbolic_canonical_shape old alpha ->
    scoped_instance rho -> guided_absorbs rho alpha ->
    ctx = locals ++ hm_context ->
    hm_layout_stack_linear frames ->
    (forall theta, hm_constraint_stack theta names frames
      (marked_solution_context theta (marked_translate_context locals))) ->
    (forall theta, hm_observed_stack theta names frames
      (marked_solution_context theta (marked_translate_context locals))) ->
    (forall theta, hm_lexical_stack names
      (marked_solution_context theta (marked_translate_context locals))) ->
    subst_logical alpha (apply_bound_env env ns) = hm_names names ->
    hm_ground_expression (subst_logical rho (apply_bound_env env expr)) ->
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))) ->
    exists pi delta start out hpi rpi bpi,
      scoped_instance pi /\ scoped_instance delta /\
      guided_absorbs pi alpha /\
      SI.symbolic_factor (old + n) rho pi delta /\
      hm_layout_expr frames (subst_logical rho (apply_bound_env env expr))
        (apply_bound_env env typ) start level out /\
      subst_logical pi (apply_bound_env env expr) = subst_logical rho (apply_bound_env env expr) /\
      equations_model pi (hm_layout_work out) /\
      (forall model, scoped_instance model -> guided_absorbs model alpha ->
        equations_model model
          ((apply_bound_env env expr, subst_logical rho (apply_bound_env env expr)) ::
            hm_layout_work out) ->
        exists residual, scoped_instance residual /\
          SI.symbolic_factor (old + n) model pi residual) /\
      old + n <= bpi /\ start <= bpi /\ rpi < S (Nat.max rq rk) /\
      ranked_uniform hpi rpi bpi level
        (marked_solution_context pi (marked_translate_context ctx)) B
        (solution_environment pi env)
        (marked_solution_goal pi
          (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))).
Proof.
  intros B env ctx locals expr ns typ old n level alpha rho names frames
    bound hq rq rk RawContext RawEnv RawGoal Canon Scoped Abs Context Linear
    Stack Observed Lexical Names Ground Source.
  assert (NamesRho : subst_logical rho (apply_bound_env env ns) = hm_names names).
  { rewrite <-
      (Terms.instance_absorbs_term rho alpha Abs (apply_bound_env env ns)).
    now rewrite Names, hm_names_instance. }
  assert (SourceAtom :
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context locals) ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (subst_logical rho (apply_bound_env env expr)) (hm_names names)
          (subst_logical rho (apply_bound_env env typ))))).
  { eapply (hm_ranked_atom_instantiate_transport hq rq bound level
      (marked_solution_context rho (marked_translate_context locals) ++
        marked_solution_context rho (marked_translate_context hm_context))
      B Empty_set (solution_environment rho env) closed_environment hm_typeof
      (solution_term rho (args3 expr ns typ))
      (args3 (subst_logical rho (apply_bound_env env expr)) (hm_names names)
        (subst_logical rho (apply_bound_env env typ)))).
    - cbn [marked_solution_goal marked_translate_goal].
      rewrite apply_bound_env_solution_term.
      cbn [args3 apply_bound_env subst_logical]. rewrite NamesRho.
      repeat rewrite apply_bound_env_runtime. reflexivity.
    - assert (CtxRho :
        marked_solution_context rho (marked_translate_context ctx) =
        marked_solution_context rho (marked_translate_context locals) ++
          marked_solution_context rho (marked_translate_context hm_context)).
      { rewrite Context.
        unfold marked_solution_context, marked_translate_context.
        now rewrite !map_app. }
      rewrite <- CtxRho. exact Source. }
  pose proof (hm_observed_clean_layout_scope rho hq rq bound level rho names
    frames (marked_solution_context rho (marked_translate_context locals))
    (subst_logical rho (apply_bound_env env expr)) (subst_logical rho (apply_bound_env env typ))
    Scoped (Observed rho) (Lexical rho) Linear Ground SourceAtom) as Scope.
  destruct (runtime_ids_have_bound (apply_bound_env env expr)) as [be ExprBound].
  destruct (runtime_ids_have_bound (apply_bound_env env typ)) as [bt TypeBound].
  set (start := Nat.max (old + n)
    (Nat.max be (Nat.max bt
      (open_ids_bound (map fst (hm_observed_frames_support frames)))))).
  assert (Start : old + n <= start) by (unfold start; lia).
  assert (EB : ids_below start (apply_bound_env env expr)).
  { eapply ids_below_mono; [|exact ExprBound]. unfold start. lia. }
  assert (TB : ids_below start (apply_bound_env env typ)).
  { eapply ids_below_mono; [|exact TypeBound]. unfold start. lia. }
  assert (FB : forall x, In x (hm_observed_frames_support frames) ->
    fst x < start).
  { intros x Member. assert (InId : In (fst x)
      (map fst (hm_observed_frames_support frames))) by (now apply in_map).
    pose proof (open_ids_bound_member _ _ InId). unfold start. lia. }
  destruct (hm_wellscoped_layout_exists frames _ Scope
    (apply_bound_env env typ) start level) as [out Layout].
  destruct (hm_application_principal_ground_image_empty_store
    rho hq rq bound level rho alpha old n names frames
    (marked_solution_context rho (marked_translate_context locals))
    (apply_bound_env env expr) (subst_logical rho (apply_bound_env env expr))
    (apply_bound_env env typ) start out Start Canon Abs Scoped (Observed rho)
    (Lexical rho) Linear Ground eq_refl EB TB FB SourceAtom Layout)
    as (pi & delta & PiScoped & DeltaScoped & PiAbs & Factor & PiExpr &
      PiWork & Principal).
  assert (HeadPi :
    subst_logical pi (apply_bound_env env (args3 expr ns typ)) =
      args3 (subst_logical rho (apply_bound_env env expr)) (hm_names names)
        (subst_logical pi (apply_bound_env env typ))).
  { now apply hm_application_open_query_head with (alpha := alpha). }
  assert (ContextPi :
    marked_solution_context pi (marked_translate_context ctx) =
      marked_solution_context pi (marked_translate_context locals) ++
        marked_solution_context pi (marked_translate_context hm_context)).
  { rewrite Context. unfold marked_solution_context, marked_translate_context.
    now rewrite !map_app. }
  destruct (hm_final_layout_ranked_query_reconstruction B env ctx expr ns typ
    old n level alpha rho pi delta names frames
    (marked_solution_context pi (marked_translate_context locals))
    (subst_logical rho (apply_bound_env env expr)) (apply_bound_env env typ) start out
    bound hq rq rk RawContext RawEnv RawGoal Canon Start Scoped Abs PiScoped
    PiAbs DeltaScoped Factor Ground Layout PiWork ContextPi (Stack pi)
    (Lexical pi) Linear HeadPi Source) as (hpi & rpi & bpi & OldBound &
      StartBound & Rank & Target).
  exists pi, delta, start, out, hpi, rpi, bpi.
  repeat split; auto.
Qed.

(** Общий сырой стек и чистый вывод дают принципиальный вход и [Qpi]
    без предпосылки ground-формы. Для покрытия экспортируется
    принципиальность системы [W+] с сохранённым образом выражения. *)
Theorem hm_application_common_stack_principal_query_reflected :
    forall B (env : environment B) ctx locals
      (expr ns typ : term B) old n level alpha rho
      names frames bound hq rq rk,
    RF.context_wf old level ctx ->
    environment_wf old level env ->
    RF.goal_wf old level (RF.GAtom hm_typeof (args3 expr ns typ)) ->
    symbolic_canonical_shape old alpha ->
    scoped_instance rho -> guided_absorbs rho alpha ->
    ctx = locals ++ hm_context ->
    hm_layout_stack_linear frames ->
    (forall theta, hm_constraint_stack theta names frames
      (marked_solution_context theta (marked_translate_context locals))) ->
    (forall theta, hm_observed_stack theta names frames
      (marked_solution_context theta (marked_translate_context locals))) ->
    (forall theta, hm_lexical_stack names
      (marked_solution_context theta (marked_translate_context locals))) ->
    subst_logical alpha (apply_bound_env env ns) = hm_names names ->
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))) ->
    exists pi delta start out hpi rpi bpi,
      scoped_instance pi /\ scoped_instance delta /\
      guided_absorbs pi alpha /\
      SI.symbolic_factor (old + n) rho pi delta /\
      hm_layout_expr frames (subst_logical rho (apply_bound_env env expr))
        (apply_bound_env env typ) start level out /\
      subst_logical pi (apply_bound_env env expr) = subst_logical rho (apply_bound_env env expr) /\
      equations_model pi (hm_layout_work out) /\
      (forall model, scoped_instance model -> guided_absorbs model alpha ->
        equations_model model
          ((apply_bound_env env expr, subst_logical rho (apply_bound_env env expr)) ::
            hm_layout_work out) ->
        exists residual, scoped_instance residual /\
          SI.symbolic_factor (old + n) model pi residual) /\
      old + n <= bpi /\ start <= bpi /\ rpi < S (Nat.max rq rk) /\
      ranked_uniform hpi rpi bpi level
        (marked_solution_context pi (marked_translate_context ctx)) B
        (solution_environment pi env)
        (marked_solution_goal pi
          (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))).
Proof.
  intros B env ctx locals expr ns typ old n level alpha rho names frames
    bound hq rq rk RawContext RawEnv RawGoal Canon Scoped Abs Context Linear
    Stack Observed Lexical Names Source.
  eapply hm_application_common_stack_principal_query; eauto.
  eapply hm_application_source_expression_ground; eauto.
Qed.

(** На достижимой позиции [rule] общий сырой стек, сохранённый список имён,
    отражение ground и принципиальная реконструкция объединяются при
    явно заданных корректности корневой цели, каноничности входа,
    scoped-модели, поглощении и исходном ранговом выводе запроса.
    Успешность поиска и готовый ответ продолжения не предполагаются. *)
Theorem hm_application_reachable_principal_query :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (expr ns typ : term B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      k bound hq rq rk,
    RF.goal_wf root_old root_level (hm_query e t) ->
    symbolic_canonical_shape root_old root_alpha ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho
        (RF.GRule (RF.GAtom hm_typeof (args3 expr ns typ)) n a d k)) ->
    scoped_instance rho -> guided_absorbs rho alpha ->
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))) ->
    exists names locals frames pi delta start out hpi rpi bpi,
      ctx = locals ++ hm_context /\
      hm_application_linear_origin names locals /\
      hm_layout_stack_linear frames /\
      scoped_instance pi /\ scoped_instance delta /\
      guided_absorbs pi alpha /\
      SI.symbolic_factor (old + n) rho pi delta /\
      hm_layout_expr frames (subst_logical rho (apply_bound_env env expr))
        (apply_bound_env env typ) start level out /\
      subst_logical pi (apply_bound_env env expr) = subst_logical rho (apply_bound_env env expr) /\
      equations_model pi (hm_layout_work out) /\
      (forall model, scoped_instance model -> guided_absorbs model alpha ->
        equations_model model
          ((apply_bound_env env expr, subst_logical rho (apply_bound_env env expr)) ::
            hm_layout_work out) ->
        exists residual, scoped_instance residual /\
          SI.symbolic_factor (old + n) model pi residual) /\
      old + n <= bpi /\ start <= bpi /\ rpi < S (Nat.max rq rk) /\
      ranked_uniform hpi rpi bpi level
        (marked_solution_context pi (marked_translate_context ctx)) B
        (solution_environment pi env)
        (marked_solution_goal pi
          (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho expr ns typ n a d k bound hq rq rk RootWF RootCanon Reach
    Scoped Abs Source.
  destruct (hm_application_reachable_common_frames _ _ _ _ _ _ _ Reach)
    as (names & locals & frames & Context & Origin & Linear & Stacks).
  cbn [hm_family_position_context] in Context.
  destruct (hm_saved_reachable_rule_typeof_capture e t root_old root_level
    root_alpha root_rho B ctx env old level alpha rho (args3 expr ns typ)
    n a d k RootCanon Reach)
    as (savedNames & savedLocals & key & b & savedTyp & value & result &
      SavedContext & SavedOrigin & Shape & Key & SavedHead & SavedGoal).
  assert (Locals : locals = savedLocals).
  { apply app_inv_tail with (l := hm_context). congruence. }
  subst savedLocals.
  assert (NamesEqual : names = savedNames).
  { eapply hm_application_fact_stack_names_unique.
    - apply hm_application_raw_solution_fact_stack with (theta := rho).
      apply hm_family_origin_is_raw, hm_application_linear_origin_origin.
      exact Origin.
    - apply hm_application_raw_solution_fact_stack with (theta := rho).
      now apply hm_family_origin_is_raw. }
  subst savedNames.
  assert (Names : subst_logical alpha (apply_bound_env env ns) = hm_names names).
  { cbn [args3 apply_bound_env subst_logical] in SavedHead. now inversion SavedHead. }
  pose proof (hm_raw_reachable_wf e t root_old root_level root_alpha root_rho
    RootWF _ Reach) as Raw.
  cbn [hm_raw_position_wf RF.goal_wf] in Raw.
  destruct Raw as (RawContext & RawEnv & RawGoal & _).
  pose proof (hm_family_reachable_input_canonical e t root_old root_level
    root_alpha root_rho RootCanon _ Reach) as Canon.
  cbn [hm_family_input_canonical] in Canon.
  destruct (hm_application_common_stack_principal_query_reflected B env ctx
    locals expr ns typ old n level alpha rho names frames bound hq rq rk
    RawContext RawEnv RawGoal Canon Scoped Abs Context Linear
    (fun theta => proj1 (Stacks theta))
    (fun theta => proj1 (proj2 (Stacks theta)))
    (fun theta => proj2 (proj2 (Stacks theta))) Names Source)
    as (pi & delta & start & out & hpi & rpi & bpi & Rest).
  exists names, locals, frames, pi, delta, start, out, hpi, rpi, bpi.
  split; [exact Context|]. split; [exact Origin|]. split; [exact Linear|].
  exact Rest.
Qed.
