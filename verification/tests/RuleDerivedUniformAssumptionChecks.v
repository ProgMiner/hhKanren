From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge Rule.Search.RuleSearchBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Search.Invariants.RuleSearchInvariantsSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.Invariants.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.
Require Export Rule.Derived.RuleDerivedActualWitnesses.
Require Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction.
Require Rule.AnswerCoverage.RuleAnswerCoverage.
Require Import Rule.Derived.RuleDerivedUniform.

(** Проверка совпадения локальной формулировки с контрактом индукции. *)
Check (concrete_forward_uniform_complete :
  RuleReductionSyntacticUniformReduction.concrete_forward_uniform).

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions concrete_forward_uniform_complete.
Print Assumptions RuleSearchInvariants.context_wf_mono.
Print Assumptions PureSearchAnswerUniform.answer_goal_wf.
Print Assumptions PureSearchAnswerUniform.answer_environment_wf.
Print Assumptions PureSearchAnswerUniform.solution_formulas_wf_both.
Print Assumptions RuleSearch.prepare_opened_formulas_wf.
Print Assumptions inst_pure_uniform_iff.
Print Assumptions parallel_final_witness_instance_wf.
Print Assumptions RuleReductionSyntacticUniformReduction.rule_answer_chain_uniform.
Print Assumptions RuleAnswerCoverage.rule_execution_uniform_answer_coverage.
Print Assumptions law_binders_environment_solution3.
Print Assumptions law_binders_environment_base_agree.
Print Assumptions law_binders_environment_external_agree.
Print Assumptions inst_pure_law_telescope.
Print Assumptions prepare_opened_telescope_exact.
