From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.RuleSearchFreshness Rule.Search.RuleSearchFreshnessConnection
  Rule.Reduction.RuleReductionSyntacticBridge Rule.Search.RuleSearchSoundness
  Rule.Reduction.RuleReductionSyntacticMatching Rule.Reduction.RuleReductionSyntacticMatchTransport
  Rule.Reduction.RuleReductionSyntacticTrace Rule.Search.RuleSearchInvariantsSupport
  Rule.Search.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.
Require Export Rule.Derived.RuleDerivedActualWitnesses.
Require Rule.Reduction.RuleReductionUniformReduction.
Require Import Rule.Derived.RuleDerivedUniform.

(** Проверка совпадения локальной формулировки с контрактом индукции. *)
Check (concrete_forward_uniform_complete :
  RuleReductionUniformReduction.concrete_forward_uniform).

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions rule_answer_chain_uniform_complete.
Print Assumptions rule_execution_uniform_answer_coverage_complete.
Print Assumptions concrete_forward_uniform_complete.
Print Assumptions RuleSearchInvariants.context_wf_mono.
Print Assumptions PureSearchAnswerUniform.answer_goal_wf.
Print Assumptions PureSearchAnswerUniform.answer_environment_wf.
Print Assumptions PureSearchAnswerUniform.solution_formulas_wf_both.
Print Assumptions RuleSearch.prepare_opened_formulas_wf.
Print Assumptions inst_pure_uniform_iff.
Print Assumptions parallel_final_witness_instance_wf.
Print Assumptions RuleReductionUniformReduction.rule_answer_chain_uniform.
Print Assumptions RuleReductionUniformReduction.rule_execution_uniform_answer_coverage.
Print Assumptions law_binders_environment_solution3.
Print Assumptions law_binders_environment_base_agree.
Print Assumptions law_binders_environment_external_agree.
Print Assumptions inst_pure_law_telescope.
Print Assumptions prepare_opened_telescope_exact.
