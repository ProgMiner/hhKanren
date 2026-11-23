From Stdlib Require Import List Arith Lia.
Require Import Streams Rule.Search.RuleSearch Unification.Unification
  Terms Store Substitution.SubstitutionNormal Rule.Preparation.RulePreparationDerive Rule.Preparation.RulePreparation
  Rule.RuleFormulas.
Require Import Rule.Search.Scheduling.RuleSearchSchedulingFairness.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions resume_rule_witness_independent.
Print Assumptions sum_executes_in.
Print Assumptions product_executes_in.
Print Assumptions rule_product_executes_in.
