From Stdlib Require Import List Arith Lia.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch.
Require Import Rule.Search.Freshness.RuleSearchFreshness.
Require tests.RuleSearchFreshnessHistorical.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions unify_preserves_absent.
Print Assumptions lower_preserves_absent.
Print Assumptions step_eq_preserves_absent.
Print Assumptions step_back_atom_preserves_absent.
Print Assumptions step_back_implies_preserves_absent.
Print Assumptions prepare_store_absent.
Print Assumptions prepare_vs_below.
Print Assumptions prepare_sigma_domain.
Print Assumptions goal_fresh_wf.
Print Assumptions instantiate_fresh.
Print Assumptions norm_term_absent.
Print Assumptions inst_tree_absent.
Print Assumptions tree_map_norm_absent.
Print Assumptions realizes_reassign_absent.
Print Assumptions prepare_query_leaf_fresh.

(** Условные результаты исторического инварианта проверяются отдельно. *)
Print Assumptions RuleSearchFreshnessHistorical.tree_fresh_reaches.
Print Assumptions RuleSearchFreshnessHistorical.answer_store_absent.
