From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Unification.UnificationSoundness Unification.UnificationTermination Streams
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive.
Require Import Rule.Search.RuleSearch.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions unify_state_wf.
Print Assumptions prepare_state_invariant.
Print Assumptions prepare_opened_formulas_wf.
Print Assumptions resume_rule.
Print Assumptions leaf_progress.
Print Assumptions backchain_progress.
Print Assumptions tree_progress.
Print Assumptions ready_trace_executes.
Print Assumptions answer_equiv_below_refl.
Print Assumptions answer_equiv_below_sym.
Print Assumptions RD.close_body_open.
Print Assumptions RD.derive_wf.
