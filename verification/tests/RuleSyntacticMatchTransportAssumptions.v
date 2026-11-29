From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching.
Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport.
Require Import tests.RuleSyntacticMatchTransportExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions solution_term_lift_runtime.
Print Assumptions solution_term_compose.
Print Assumptions solution_term_norm_model.
Print Assumptions solution_goal_norm_model_both.
Print Assumptions solution_goal_norm_model.
Print Assumptions solution_goal_compose_both.
Print Assumptions solution_goal_compose.
Print Assumptions instance_fresh_insensitive.
Print Assumptions normal_substitution_fresh.
Print Assumptions store_model_reassign_absent.
Print Assumptions prepare_pure_match_final_congruence.
Print Assumptions prepare_pure_match_final_model.
Print Assumptions prepare_pure_match_final_compose.
Print Assumptions prepare_pure_match_final_compose_model.
Print Assumptions prepare_pure_match_answered.
Print Assumptions prepare_pure_match_answered_normal.
Print Assumptions prepare_pure_match_answered_normal_compose.
Print Assumptions prepare_answer_normal_substitution_fresh.
Print Assumptions instance_final_fresh_insensitive.
