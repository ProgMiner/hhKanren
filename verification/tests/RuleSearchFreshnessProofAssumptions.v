From Stdlib Require Import List Arith Lia.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness
  Rule.Search.Freshness.RuleSearchFreshnessSupport.
Require Import Rule.Search.Freshness.RuleSearchFreshnessProof.

Require Import tests.RuleSearchFreshnessExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions cx_left_fresh.
Print Assumptions step_fresh_obligation_false.
Print Assumptions continuation_fresh.
Print Assumptions rule_continuation_fresh_full.
Print Assumptions tree_fresh_strong.
Print Assumptions tree_states_below.
Print Assumptions strong_state_below.
Print Assumptions step_answer_below.
Print Assumptions step_fresh_strong.
Print Assumptions tree_fresh_strong_reaches.
Print Assumptions answer_store_absent_strong.
