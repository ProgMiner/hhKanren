From Stdlib Require Import List Arith Lia Bool.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Pure.Search.PureSearchAnswerUniform
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism Pure.Uniform.PureUniformCut
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerCoverage.
Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction.
Require Renaming.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions rule_chain_uniform_answer_coverage.
Print Assumptions rule_execution_uniform_answer_coverage.
Print Assumptions rule_chain_store_extends.
Print Assumptions canonical_lookup_factor.
Print Assumptions bounded_answer_substitution_wf.
Print Assumptions bounded_canonical_lookup_factor.
Print Assumptions canonical_uniform_transport.
Print Assumptions canonical_context_wf.
Print Assumptions Renaming.rename_exchange_variable_involutive.
Print Assumptions eigen_swap_levels.
Print Assumptions eigen_swap_below.
Print Assumptions swap_runtime_wf.
Print Assumptions eigen_swap_scoped_fixed.
Print Assumptions swap_uniform_mutual.
Print Assumptions swap_formulas_fixed.
Print Assumptions swap_context_fixed.
Print Assumptions rule_uniform_introduction.
Print Assumptions bounded_sum_factor.
Print Assumptions bounded_product_factor.
Print Assumptions bounded_rule_product_factor.
Print Assumptions bounded_and_factor.
Print Assumptions bounded_leaf_answer_safe.
Print Assumptions concrete_rule_uniform.
Print Assumptions bounded_true_uniform.
Print Assumptions bounded_eq_uniform.
Print Assumptions bounded_false_no_answer.
Print Assumptions bounded_or_factor.
Print Assumptions bounded_implies_factor.
Print Assumptions bounded_exists_factor.
Print Assumptions bounded_forall_factor.
Print Assumptions bounded_atom_factor.
Print Assumptions bounded_select_factor.
Print Assumptions bounded_back_fact_unifies.
Print Assumptions bounded_back_fact_uniform.
Print Assumptions bounded_back_rule_factor.
Print Assumptions bounded_back_and_factor.
Print Assumptions bounded_back_forall_factor.
Print Assumptions bounded_back_uniform_mutual.
Print Assumptions bounded_rule_enter_factor.
Print Assumptions bounded_prepare_factor.
Print Assumptions rule_answer_chain_uniform.
Print Assumptions rule_answer_reaches_uniform.
