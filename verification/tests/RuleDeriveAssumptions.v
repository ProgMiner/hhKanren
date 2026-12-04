From Stdlib Require Import List Arith Lia Setoid.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleInstantiation Rule.Preparation.RulePreparation.
Require Import Rule.Preparation.RulePreparationDerive.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions Utils.list_minus_spec.
Print Assumptions derive_remain_spec.
Print Assumptions derive_structure.
Print Assumptions derive_wf.
Print Assumptions Utils.list_minus_spec.
Print Assumptions derive_remain_spec.
Print Assumptions derive_structure.
Print Assumptions closure_free_support_spec.
Print Assumptions context_free_support_spec.
Print Assumptions derive_wf.
Print Assumptions close_body_open.
