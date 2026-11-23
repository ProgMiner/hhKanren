From Stdlib Require Import List Arith Lia.
Require Import Terms Store Kripke
  Substitution.Substitution Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.Freshness.RuleSearchFreshness.
Require Import Rule.Preparation.RulePreparationForwardSound.
Require Import Rule.Preparation.RulePreparationMatchingSemantics.

Require Import tests.RuleMatchingSemanticsExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions tree_holds_forces.
Print Assumptions inst_tree_forces.
Print Assumptions eval_subst_norm.
Print Assumptions realizes_match_image.
Print Assumptions matching_premise_link.
Print Assumptions sigma_premise_link_false.
Print Assumptions matching_premise_link_from_answer.
Print Assumptions matching_premise_link_prepare.
