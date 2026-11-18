From Stdlib Require Import List Arith Lia.
Require Import Terms Store Kripke
  Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSemantics
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationForwardSound.
Require Import tests.RuleMatchingSemanticsClosure.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions close_many_atom.
Print Assumptions bridge_hypothesis.
Print Assumptions bridge_conclusion_false.
Print Assumptions close_many_bridge_false.
