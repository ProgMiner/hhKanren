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
Require Export Pure.Uniform.PureUniformBoundedCut.
Require Import Rule.Derived.RuleDerivedCut.
Require Import tests.RuleDerivedCutExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions derived_example_prepare.
Print Assumptions derived_example_derive.
Print Assumptions derived_example_query_uniform.
Print Assumptions derived_example_realizable_above.
Print Assumptions derived_example_replace.
Print Assumptions derived_example_not_universally_realizable.
Print Assumptions forall_example_prepare.
Print Assumptions forall_example_derive.
Print Assumptions forall_example_query_uniform.
Print Assumptions forall_example_query_bad_context.
Print Assumptions forall_example_arbitrary_prefix_fails.
Print Assumptions forall_example_realizable_wf.
Print Assumptions forall_example_replace_wf.
