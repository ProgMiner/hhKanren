From Stdlib Require Import List Arith Lia Setoid.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleInstantiation.
Require Import Rule.Preparation.RulePreparation.
Require Import tests.RulePrepareTreeHistorical.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions allocate_fresh_length.
Print Assumptions allocate_fresh_nth.
Print Assumptions allocate_fresh_nodup.
Print Assumptions allocate_fresh_store_fresh.
Print Assumptions norm_term_instance.
Print Assumptions instantiate_binder_free.
Print Assumptions inst_tree_binder_free.
Print Assumptions match_tree_extends.
Print Assumptions match_tree_occurs_bound.
Print Assumptions match_tree_store_restrict.
Print Assumptions match_tree_image.
Print Assumptions match_tree_image_component.
Print Assumptions match_tree_hold.
Print Assumptions match_tree_domain.
Print Assumptions tree_pairs_hold_map_norm.
Print Assumptions prepare_spec.
Print Assumptions prepare_match_image.
Print Assumptions prepare_opened_wf.
