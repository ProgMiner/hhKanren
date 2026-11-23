From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Streams
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchSchedulingFairness
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism.
Require Import Rule.Search.Scheduling.RuleSearchScheduling.

Require Import tests.RuleSearchSchedulingExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions RSD.step_unique.
Print Assumptions RSD.functional_step_relation.
Print Assumptions derive_clause_wf_obligation_holds.
Print Assumptions structural_step.
Print Assumptions tree_structural_reaches.
Print Assumptions product_fair_ready_of_structural.
Print Assumptions rule_product_fair_ready_of_structural.
Print Assumptions product_answer_resume_future_ready.
Print Assumptions product_answer_product_future_ready.
Print Assumptions rule_product_answer_resume_future_ready.
Print Assumptions rule_product_answer_product_future_ready.
Print Assumptions structural_execution_exists.
Print Assumptions and_product_structural.
Print Assumptions or_sum_structural.
Print Assumptions prepared_rule_product_structural.
Print Assumptions and_product_fair_ready.
Print Assumptions prepared_rule_product_fair_ready.
Print Assumptions or_sum_executes_in.
Print Assumptions and_product_executes_in.
Print Assumptions prepared_rule_product_executes_in.
Print Assumptions and_leaf_scheduling_fair.
Print Assumptions or_leaf_scheduling_fair.
Print Assumptions rule_leaf_scheduling_fair.
Print Assumptions in_stream_cons_inv.
Print Assumptions executes_scheduling_true.
Print Assumptions executes_scheduling_or.
Print Assumptions scheduling_or_leaf_wf.
Print Assumptions or_leaf_reverse_inclusion_fails.
Print Assumptions or_leaf_converse_counterexample.
