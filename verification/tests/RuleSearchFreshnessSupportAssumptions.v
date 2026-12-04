From Stdlib Require Import List Arith Lia.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness.
Require Import Rule.Search.Freshness.RuleSearchFreshnessSupport.
Require tests.RulePrepareTreeHistorical.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions solution_term_fresh.
Print Assumptions rename_open_term_fresh.
Print Assumptions closeTerm_fresh.
Print Assumptions sigma_subst_fresh.
Print Assumptions norm_fresh.
Print Assumptions rename_open_fresh.
Print Assumptions open_goal_fresh.
Print Assumptions open_telescope_goal_fresh.
Print Assumptions open_telescope_clause_fresh.
Print Assumptions close_fresh.
Print Assumptions close_many_fresh.
Print Assumptions match_term_preserves_absent.
Print Assumptions RulePrepareTreeHistorical.match_tree_preserves_absent.
Print Assumptions prepare_opened_fresh.
Print Assumptions prepare_match_store_absent.
Print Assumptions unify_next_id_mono.
Print Assumptions derived_clause_fresh_proof.
