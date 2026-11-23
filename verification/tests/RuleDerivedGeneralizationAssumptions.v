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
Require Export Rule.Derived.RuleDerivedCut.
Require Import Rule.Derived.RuleDerivedGeneralization.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions uniform_supported_transport_bounded.
Print Assumptions generalization_substitution_wf.
Print Assumptions generalization_substitution_selected.
Print Assumptions generalization_substitution_other.
Print Assumptions generalization_substitution_formulas_fixed.
Print Assumptions generalization_substitution_context_rel.
Print Assumptions uniform_generalization_transport.
Print Assumptions derive_quantified_context_disjoint.
Print Assumptions formula_free_norm_fresh.
Print Assumptions query_answer_free_norm_fresh.
Print Assumptions query_answer_quantified_fresh.
Print Assumptions term_norm_support_bridge.
Print Assumptions formula_norm_support_bridge.
Print Assumptions context_norm_support_bridge.
Print Assumptions query_answer_quantified_pure_context_fresh.
