From Stdlib Require Import List Arith Lia Bool.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureSemantics
  Matching.Matching Rule.RuleFormulas Rule.RuleTranslation Rule.RuleGuard
  Rule.RuleInstantiation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch
  Rule.Search.RuleSearchSoundness.
Require Import Rule.Preparation.RulePreparationForwardSound.

Require Import tests.RuleForwardSoundExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions derive_forward_sound_counterexample.
Print Assumptions norm_rule_forces.
Print Assumptions sigma_subst_rule_forces.
Print Assumptions telescope_valuation_binders.
Print Assumptions law_forward_telescope.
