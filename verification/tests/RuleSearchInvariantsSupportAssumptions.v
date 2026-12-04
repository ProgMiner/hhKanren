From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch.
Require Import Rule.Search.Invariants.RuleSearchInvariantsSupport.

Require Import tests.RuleSearchInvariantsExamples.
Require tests.RulePrepareTreeHistorical.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions RD.derive_wf.
Print Assumptions match_store_wf_mono.
Print Assumptions RulePreparationDerive.match_term_preserves_wf.
Print Assumptions RulePrepareTreeHistorical.match_tree_preserves_wf.
Print Assumptions leaves_norm_wf.
Print Assumptions RD.prepare_match_store_wf_any.
Print Assumptions inst_tree_leaves_wf.
Print Assumptions prepare_match_store_wf_of_wf.
Print Assumptions prepare_fresh_names_wf.
Print Assumptions legacy_derive_clause_wf_obligation_false.
