From Stdlib Require Import List Arith Lia.
Require Export Rule.Search.RuleSearch.
Require Import Terms Store Substitution.Substitution
  Unification.Unification Rule.RuleFormulas Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive Pure.PureFormulas Rule.Search.Invariants.RuleSearchInvariantsSupport.
Require Import Rule.Search.Invariants.RuleSearchInvariants.

Require Import tests.RuleSearchInvariantsExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions derive_clause_wf_obligation_holds.
Print Assumptions rule_continuation_wf_mono.
Print Assumptions legacy_continuation_not_rule_continuation_wf.
Print Assumptions prepare_rule_continuation_wf.
Print Assumptions prepare_success_structural.
Print Assumptions structural_resume_rule.
Print Assumptions structural_atomic_step.
Print Assumptions structural_step.
Print Assumptions structural_future_ready.
Print Assumptions leaf_future_ready.
Print Assumptions initial_leaf_progress.
