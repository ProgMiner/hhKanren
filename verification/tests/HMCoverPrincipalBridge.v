From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.Unification HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsObservation
  HM.Positions.HMPositionsFamily
  HM.Positions.HMPositionsSaved HM.Positions.HMPositionsRawContext
  HM.Reconstruction.HMReconstructionLinearFrameOrigin
  HM.Reconstruction.HMReconstructionConditionalPrincipalInputCombined
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.Preparation.RulePreparationSymbolicInterface Rule.RuleFormulas.

Module SI := RulePreparationSymbolicInterface.
Module RF := RuleFormulas.

Require Import tests.HMPositionsFamilyHistory.
Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsRawContextHistory.
Require Import tests.HMPositionsSavedHistory.
Require Import tests.HMReconstructionConditionalPrincipalInputCombinedHistory.
Require Import tests.HMReconstructionLinearFrameOriginHistory.
Require Import Substitution.SubstitutionCanonical.

(** * Общие кадры принципиального запроса и покрытия *)

(** Чтобы применить результат о принципиальности в покрытии, обе части
    должны говорить об одних и тех же кадрах ограничений. Для достижимой
    позиции ниже выбирается общий список, после чего строятся layout,
    факторизация и чистый вывод запроса. Достижимость, исходный вывод и
    остальные условия теоремы существенны; кадры не являются синтаксисом
    HM и утверждение не обещает произвольного ответа поиска. *)

(** Достижимая позиция имеет один и тот же список кадров для системы
    ограничений, принципиального решения и наблюдения при любой целевой
    оценке. Кадры выбираются до применения теоремы принципиальности;
    равенство двух независимо выбранных списков не предполагается.

    [W+] содержит исходное выражение и его фактический ground-образ.
    Чистый вывод запроса при [pi] получается из данного вывода при [rho];
    существование ответа операционного поиска не требуется. *)
Theorem hm_cover_reachable_principal_common_frames :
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
      (forall theta,
        hm_constraint_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_observed_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_lexical_stack names
          (marked_solution_context theta (marked_translate_context locals))) /\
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
  split; [exact Stacks|exact Rest].
Qed.
