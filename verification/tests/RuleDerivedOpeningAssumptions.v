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
Require Export Rule.Derived.RuleDerivedWitnesses.
Require Import Rule.Derived.RuleDerivedOpening.

Require Import tests.RuleDerivedOpeningExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions pure_open_uniform_mutual.
Print Assumptions pure_open_uniform_reverse_mutual.
Print Assumptions pure_open_reverse_needs_environment_wf.
Print Assumptions pure_open_reverse_needs_context_back.
Print Assumptions pure_open_guard_close.
Print Assumptions pure_open_law.
Print Assumptions pure_open_translate.
Print Assumptions pure_open_context_birel_refl.
Print Assumptions close_body_back_open.
Print Assumptions backchain_open_many_transport.
