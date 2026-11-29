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
Require Export Rule.Derived.RuleDerivedGeneralization.
Require Import Rule.Derived.RuleDerivedWitnesses.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions close_many_back_witness.
Print Assumptions uniform_back_open_many.
Print Assumptions close_many_outer_foralls.
Print Assumptions close_many_back_witnesses.
Print Assumptions quantified_witness_assignment_pair.
Print Assumptions close_many_witness_substitution.
Print Assumptions derive_ctx_back_witness_substitution.
Print Assumptions derive_ctx_witnesses_transport_query.
Print Assumptions translate_close_body_open.
Print Assumptions answer_normal_model_postcompose.
Print Assumptions prepare_answer_match_postcompose.
Print Assumptions match_after_normal_variable.
Print Assumptions match_after_normal_formulas.
Print Assumptions prepare_answer_match_witnesses.
Print Assumptions prepare_mid_final_match_witnesses.
Print Assumptions derive_mid_witnesses_matching.
