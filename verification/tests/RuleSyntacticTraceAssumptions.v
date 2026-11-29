From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariantsStore.
Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticTrace.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions emits_iff_reaches.
Print Assumptions emits_steps_once.
Print Assumptions step_sum_inv.
Print Assumptions step_product_inv.
Print Assumptions product_step_not_answer.
Print Assumptions step_rule_product_inv.
Print Assumptions rule_product_step_not_answer.
Print Assumptions chain_sound.
Print Assumptions chain_complete.
Print Assumptions emits_iff_chain.
Print Assumptions chain_sum_inv.
Print Assumptions chain_product_inv.
Print Assumptions chain_rule_product_inv.
Print Assumptions emits_store_extends.
