From Stdlib Require Import List Arith Lia.
Require Import Terms Streams Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition.
Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge.
Require Import tests.RuleSyntacticStreamExamples.

Require Import tests.RuleSyntacticStreamCounterexample.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions executes_stop_nil.
Print Assumptions not_in_stream_nil.
Print Assumptions executes_cons_inv.
Print Assumptions executes_running_cons.
Print Assumptions in_stream_steps.
Print Assumptions in_stream_answer_emits.
Print Assumptions emits_in_stream.
Print Assumptions executes_answer_iff.
Print Assumptions executes_answer_reaches.
Print Assumptions executes_answer_chain.
Print Assumptions executes_future_live.
Print Assumptions stream_answer_store_extends.
Require Import tests.RuleSyntacticPhaseDecomposition.

Print Assumptions stream_sum_decomposition.
Print Assumptions stream_product_decomposition.
Print Assumptions stream_rule_product_decomposition.
Print Assumptions stream_sum_attribution.
Print Assumptions stream_product_attribution.
Print Assumptions emits_without_stream.
Print Assumptions stream_answer_membership_consistent.
Print Assumptions emits_of_stream_membership.
Print Assumptions witness_true_emits_unique.
Print Assumptions witness_true_stream_iff.
Print Assumptions witness_pair_answer_in_stream.
Print Assumptions second_answer_emits.
Print Assumptions initial_leaf_stream_bridge.
Print Assumptions initial_true_leaf_answer_in_stream.
Print Assumptions initial_leaf_stream_live.
Print Assumptions witness_sum_stream_composition.
Print Assumptions RSD.step_unique.
