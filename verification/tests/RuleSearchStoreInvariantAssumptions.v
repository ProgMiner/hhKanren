From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution
  Unification.Unification
  Rule.RuleFormulas Rule.Preparation.RulePreparation Rule.Search.RuleSearch
  Rule.Preparation.RulePreparationDerive.
Require Import Rule.Search.Invariants.RuleSearchInvariantsStore.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions store_step.
Print Assumptions answer_preserves_binding.
Print Assumptions tree_store_extends_reaches.
Print Assumptions answer_lookup_extends.
Print Assumptions leaf_answer_lookup_extends.
Print Assumptions leaf_answer_store_model_restrict.
