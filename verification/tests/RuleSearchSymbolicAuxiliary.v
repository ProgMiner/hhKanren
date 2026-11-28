From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformTransport
  Pure.Uniform.PureUniformObservations
  Pure.Search.PureSearchPreparation Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleInstantiation
  Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.RuleTranslationContext
  Rule.Search.Scheduling.RuleSearchSchedulingFairness
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.Derived.RuleDerivedUniform
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.Search.RuleSearchSoundness Rule.Search.Invariants.RuleSearchInvariantsStore.

Require Export Rule.Search.Completeness.RuleSearchCompletenessMatchingEligibility.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RS := RuleSearch.
Module RSound := RuleTranslationContext.
Module MS := RuleMatchingSyntax.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.
Module PF := PureFormulas.
Module RSI := RuleSearchInvariants.

Require Import Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Import Rule.Preparation.RulePreparationSymbolic.

(** * Отдельные следствия символической подготовки

    Фиксируются конечная высота продолжения и перенос конъюнкции
    на границе состояния. Эти факты не заменяют ранговую индукцию. *)

(** Локальный символический контракт даёт конечную высоту вывода
    продолжения с конкретной производной. Величина высоты здесь
    экзистенциальная: утверждение не обещает уменьшения относительно
    исходного вывода и потому не завершает well-founded индукцию. *)
Lemma local_symbolic_rule_finite_height :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    ctx (env : environment B) old level initial vs a' d' matching
    bound target query_solution residual,
  local_symbolic_rule q n a d k ctx env old level ->
  scoped_instance initial ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  scoped_instance target -> scoped_instance query_solution ->
  scoped_instance residual ->
  SI.symbolic_factor old query_solution initial query_solution ->
  SI.symbolic_factor old target query_solution residual ->
  uniform bound level
    (solution_context query_solution (RSound.translate_context ctx)) B
    (solution_environment query_solution env)
    (solution_goal query_solution (RT.translate_goal q)) ->
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RT.law n (RT.translate_goal a)
      (RT.translate_clause d);
    PF.closure_env := env |} in
  uniform bound level
    (solution_context target (law :: RSound.translate_context ctx)) B
    (solution_environment target env)
    (solution_goal target (RT.translate_goal k)) ->
  let derived := {| PF.closure_binders := B;
    PF.closure_clause := RT.translate_clause
      (SG.symbolic_derived query_solution
        (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx);
    PF.closure_env := env |} in
  exists h, bounded_uniform h bound level
    (solution_context residual
      (derived :: solution_context query_solution
        (RSound.translate_context ctx))) B
    (solution_environment residual (solution_environment query_solution env))
    (solution_goal residual
      (solution_goal query_solution (RT.translate_goal k))).
Proof.
  cbn zeta.
  intros B q n a d k ctx env old level initial vs a' d' matching bound
    target query_solution residual Local Initial Prepare Target Query Residual
    InitialFactor TargetFactor QueryProof LawProof.
  eapply (proj1 uniform_has_bounded_height).
  exact (Local initial vs a' d' matching Initial Prepare bound target
    query_solution residual Target Query Residual InitialFactor TargetFactor
    QueryProof LawProof).
Qed.

(** После ответа левой части конъюнкции остаточная подстановка переносит
    правый чистый подвывод без роста высоты и одной факторизацией покрывает
    все старые идентификаторы. Используется фактическая достижимость ответа,
    а не предполагается ответ произвольного Rule. *)
Lemma rule_bounded_conjunction_transport :
  forall h B (a b : RF.goal B) (ctx : RF.context) (env : environment B)
    level s rho lt mid,
  RS.leaf_wf ctx env level (RF.GAnd a b) s ->
  bounded_uniform h (next_id s) level
    (solution_context rho (RSound.translate_context ctx)) B
    (solution_environment rho env) (solution_goal rho (RT.translate_goal b)) ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level a s)) lt ->
  in_stream (RS.RAnswer mid) lt -> represents_below (next_id s) rho mid ->
  exists q, RS.leaf_wf ctx env level b mid /\
    store_model q (store mid) /\ scoped_instance q /\
    bounded_uniform h (next_id mid) level
      (solution_context q (RSound.translate_context ctx)) B
      (solution_environment q env) (solution_goal q (RT.translate_goal b)) /\
    forall out, represents_below (next_id mid) q out ->
      represents_below (next_id s) rho out.
Proof.
  intros h B a b ctx env level s rho lt mid W U Ex In Rep.
  assert (WA : RS.leaf_wf ctx env level a s).
  { unfold RS.leaf_wf in *; simpl in *; tauto. }
  destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    (RS.RLeaf ctx env level a s) mid lt Ex) In) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.tree_structural_reaches _ _ _
    (RSI.leaf_structural_initial _ _ _ _ _ _ WA) Reach) as Structural.
  destruct (RSI.structural_step u (RS.RAnswer mid) next (next_id s)
    Structural Step) as [_ [SW Bound]].
  destruct (represents_below_residual _ _ _ (proj1 (proj2 SW)) Rep)
    as [q [SC [Model Same]]].
  destruct W as [_ [CW [EW [AW BW]]]].
  assert (PW : PF.context_wf (next_id s) level (RSound.translate_context ctx)).
  { now apply RSound.translate_context_wf. }
  assert (PB : PF.goal_wf (next_id s) level (RT.translate_goal b)).
  { apply (proj2 (proj1 RT.translate_wf _ b _ _)). exact BW. }
  exists q. split.
  - unfold RS.leaf_wf. split; [exact SW|]. split.
    + eapply RSI.context_wf_mono; [exact Bound|apply le_n|exact CW].
    + split.
      * intros x. eapply PF.runtime_wf_mono; [exact Bound|apply le_n|apply EW].
      * eapply (proj1 RF.formulas_wf_mono); [exact Bound|apply le_n|exact BW].
  - split; [exact Model|]. split; [exact SC|]. split.
    + eapply (proj1 bounded_uniform_bound_mutual); [|exact Bound].
      eapply bounded_solution_uniform_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.
