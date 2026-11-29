From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Store Streams Substitution.SubstitutionNormal
  Pure.PureSemantics Pure.PureSolution
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleGuard Rule.Search.RuleSearch
  Rule.RuleTranslationContext Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  tests.RuleCounterexampleSearch
  tests.RuleCounterexampleFinal.

Module CE := RuleCounterexampleSearch.
Module RT := RuleTranslation.
Module RSound := RuleTranslationContext.
Module RF := RuleFormulas.
Module RS := RuleSearch.
Module SC := RuleSearchCompletenessSymbolic.
Module CF := RuleCounterexampleFinal.

(** * Семантическое следствие контрпримера

    Истинность рассматривается относительно исходной программы из одного
    замыкания, а не относительно пустого контекста. *)

(** Переведённая цель истинна в каждом мире каждой модели, если в этом
    мире истинно переведённое программное замыкание [C]. *)
Theorem counterexample_sequent_valid :
  sequent_valid (RSound.translate_context (CE.ce_context 0))
    closed_environment (RT.translate_goal (@CE.ce_rule Empty_set)).
Proof.
  intros M w rho Valid Context.
  inversion Context as [|c cs C Rest]; subst.
  cbn [RSound.translate_context CE.ce_context CE.ce_program_clause
    RSound.translate_closure forces_closure closure_valuation
    environment_valuation CE.ce_clause CE.ce_rule CE.ce_a CE.ce_m CE.ce_p
    CE.ce_t RT.translate_clause RT.translate_goal RT.law RT.guard_close
    RuleGuard.pure_guard forces_clause forces_goal eval extend] in C |- *.
  split.
  - intros v F M0.
    apply (C v F). left. exact M0.
  - intros v F Law.
    apply (C v F). right. right. left.
    apply (Law v (constant M 1) (future_refl M v)
      (constant_in_domain M v 1) v (future_refl M v)).
    intros u G M1.
    apply (C u (future_trans M w v u F G)).
    right. left. exact M1.
Qed.

(** Семантическая общезначимость секвенции совмещена с точными
    операционными предпосылками и отсутствием ответа в любом исполнении. *)
Theorem counterexample_semantic_all_executions :
  RS.leaf_wf (CE.ce_context 0) closed_environment 0
    CE.ce_rule CE.ce_initial /\
  SC.symbolic_invariant (@CE.ce_rule Empty_set) (CE.ce_context 0) /\
  RuleSearchCompletenessMatchingEligibility.matching_well_formed
    (RS.RLeaf (CE.ce_context 0) closed_environment 0
      CE.ce_rule CE.ce_initial) /\
  store_model (fun x => LVar x) (store CE.ce_initial) /\
  scoped_instance (fun x => LVar x) /\
  sequent_valid (RSound.translate_context (CE.ce_context 0))
    closed_environment (RT.translate_goal (@CE.ce_rule Empty_set)) /\
  (forall tr, RS.executes
    (RS.RRunning (RS.RLeaf (CE.ce_context 0) closed_environment 0
      CE.ce_rule CE.ce_initial)) tr ->
    ~ exists out, in_stream (RS.RAnswer out) tr).
Proof.
  destruct CF.counterexample_all_hypotheses as
    (tr & WF & Inv & Matching & Model & Scoped & Pure & Run & NoAnswer).
  split; [exact WF|]. split; [exact Inv|]. split; [exact Matching|].
  split; [exact Model|]. split; [exact Scoped|].
  split; [exact counterexample_sequent_valid|].
  intros t Exec [out Answer].
  destruct CE.ce_matching_operational_gap as
    (_ & _ & _ & _ & _ & NoAnswers).
  exact (NoAnswers out t Exec Answer).
Qed.

(** Даже при общезначимости секвенции во всех моделях, выполнении полного
    символического инварианта и условии matching соответствующая общая
    формулировка полноты поиска неверна. *)
Theorem counterexample_not_semantic_completeness :
  ~ (forall B (ctx : RF.context) (env : environment B) level
      (g : RF.goal B) s rho tr,
    RS.leaf_wf ctx env level g s ->
    SC.symbolic_invariant g ctx ->
    RuleSearchCompletenessMatchingEligibility.matching_well_formed (RS.RLeaf ctx env level g s) ->
    store_model rho (store s) ->
    scoped_instance rho ->
    sequent_valid (RSound.translate_context ctx) env (RT.translate_goal g) ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
    exists out, in_stream (RS.RAnswer out) tr /\
      represents_below (next_id s) rho out).
Proof.
  intro Complete.
  destruct counterexample_semantic_all_executions as
    (WF & Inv & Matching & Model & Scoped & Semantic & NoAnswer).
  destruct CF.counterexample_execution_exists as [tr Run].
  destruct (Complete Empty_set (CE.ce_context 0) closed_environment 0
    CE.ce_rule CE.ce_initial (fun x => LVar x) tr
    WF Inv Matching Model Scoped Semantic Run) as [out [Answer _]].
  apply (NoAnswer tr Run). now exists out.
Qed.

Print Assumptions counterexample_sequent_valid.
Print Assumptions counterexample_semantic_all_executions.
Print Assumptions counterexample_not_semantic_completeness.
