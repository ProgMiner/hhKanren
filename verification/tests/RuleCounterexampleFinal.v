From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.RuleTranslationContext Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  tests.RuleCounterexampleSearch
  tests.RuleCounterexampleInvariant.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RT := RuleTranslation.
Module RSound := RuleTranslationContext.
Module SC := RuleSearchCompletenessSymbolic.
Module CE := RuleCounterexampleSearch.
Module CI := RuleCounterexampleInvariant.

(** * Контрпример к точной формулировке символической полноты *)

(** Оба независимых построения используют буквально одну замкнутую цель. *)
Lemma counterexample_rule_equal : @CE.ce_rule Empty_set = CI.ci_rule.
Proof. reflexivity. Qed.

(** Исходные программные формулы также совпадают буквально. *)
Lemma counterexample_clause_equal : @CE.ce_clause Empty_set = CI.ci_clause.
Proof. reflexivity. Qed.

(** Окружения замыканий и программы совпадают по вычислению без
    функциональной экстенсиональности. *)
Lemma counterexample_program_equal : CE.ce_context 0 = CI.ci_program.
Proof. reflexivity. Qed.

(** Точный символический инвариант независимо доказанной программы
    переносится на операционный пример по буквальным равенствам. *)
Lemma counterexample_symbolic_invariant :
  SC.symbolic_invariant (@CE.ce_rule Empty_set) (CE.ce_context 0).
Proof.
  rewrite counterexample_rule_equal, counterexample_program_equal.
  exact CI.ci_symbolic_invariant.
Qed.

(** Корректное начальное дерево имеет фактическую трассу LTS; её
    конечность или наличие ответа не предполагаются. *)
Lemma counterexample_execution_exists :
  exists tr, RS.executes
    (RS.RRunning (RS.RLeaf (CE.ce_context 0) closed_environment 0
      CE.ce_rule CE.ce_initial)) tr.
Proof.
  eapply RuleSearchScheduling.structural_execution_exists with (bound := 0).
  cbn [RuleSearchInvariants.tree_structural]. split.
  - exact CE.ce_initial_leaf_wf.
  - reflexivity.
Qed.

(** Конкретная трасса удовлетворяет всем входным условиям теоремы и не
    содержит ни одного ответа, даже без ограничения на представляемость. *)
Theorem counterexample_all_hypotheses :
  exists tr,
    RS.leaf_wf (CE.ce_context 0) closed_environment 0
      CE.ce_rule CE.ce_initial /\
    SC.symbolic_invariant (@CE.ce_rule Empty_set) (CE.ce_context 0) /\
    RuleSearchCompletenessMatchingEligibility.matching_well_formed
      (RS.RLeaf (CE.ce_context 0) closed_environment 0
        CE.ce_rule CE.ce_initial) /\
    store_model (fun x => LVar x) (store CE.ce_initial) /\
    scoped_instance (fun x => LVar x) /\
    uniform (next_id CE.ce_initial) 0
      (solution_context (fun x => LVar x)
        (RSound.translate_context (CE.ce_context 0)))
      Empty_set (solution_environment (fun x => LVar x) closed_environment)
      (solution_goal (fun x => LVar x) (RT.translate_goal CE.ce_rule)) /\
    RS.executes
      (RS.RRunning (RS.RLeaf (CE.ce_context 0) closed_environment 0
        CE.ce_rule CE.ce_initial)) tr /\
    ~ exists out, in_stream (RS.RAnswer out) tr.
Proof.
  destruct counterexample_execution_exists as [tr Run]. exists tr.
  destruct CE.ce_matching_operational_gap as
    [WF [Matching [Scoped [Model [Pure NoAnswer]]]]].
  split; [exact WF|]. split; [exact counterexample_symbolic_invariant|].
  split; [exact Matching|]. split; [exact Model|]. split; [exact Scoped|].
  split; [exact Pure|]. split; [exact Run|].
  intros [out Answer]. exact (NoAnswer out tr Run Answer).
Qed.

(** Прямое отрицание полного типа [rule_search_symbolic_completeness].
    Доказательство не применяет эту теорему или её недоказанную лемму. *)
Theorem counterexample_not_rule_search_symbolic_completeness :
  ~ (forall B (ctx : RF.context) (env : environment B) level
      (g : RF.goal B) s rho tr,
    RS.leaf_wf ctx env level g s ->
    SC.symbolic_invariant g ctx ->
    RuleSearchCompletenessMatchingEligibility.matching_well_formed (RS.RLeaf ctx env level g s) ->
    store_model rho (store s) ->
    scoped_instance rho ->
    uniform (next_id s) level
      (solution_context rho (RSound.translate_context ctx)) B
      (solution_environment rho env) (solution_goal rho (RT.translate_goal g)) ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
    exists out, in_stream (RS.RAnswer out) tr /\
      represents_below (next_id s) rho out).
Proof.
  intro Complete.
  destruct counterexample_all_hypotheses as
    (tr & WF & Inv & Matching & Model & Scoped & Pure & Run & NoAnswer).
  destruct (Complete Empty_set (CE.ce_context 0) closed_environment 0
    CE.ce_rule CE.ce_initial (fun x => LVar x) tr
    WF Inv Matching Model Scoped Pure Run) as [out [Answer _]].
  apply NoAnswer. now exists out.
Qed.

Print Assumptions counterexample_rule_equal.
Print Assumptions counterexample_clause_equal.
Print Assumptions counterexample_program_equal.
Print Assumptions counterexample_symbolic_invariant.
Print Assumptions counterexample_execution_exists.
Print Assumptions counterexample_all_hypotheses.
Print Assumptions counterexample_not_rule_search_symbolic_completeness.
