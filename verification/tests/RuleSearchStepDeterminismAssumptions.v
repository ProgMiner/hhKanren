From Stdlib Require Import List Arith.
Require Import Streams Terms Store Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.Preparation.RulePreparation Rule.Search.RuleSearch
  Rule.Search.Scheduling.RuleSearchSchedulingFairness.
Require Import Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions prepare_witness_independent.
Print Assumptions step_graph_unique.
Print Assumptions step_unique.
Print Assumptions functional_step_relation.
