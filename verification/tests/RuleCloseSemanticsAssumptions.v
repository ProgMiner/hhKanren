From Stdlib Require Import List Arith Lia.
Require Import Terms Store Kripke
  Substitution.Substitution Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Preparation.RulePreparationForwardSound.
Require Import Rule.Preparation.RulePreparationCloseSemantics.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions term_eval_supp_agrees.
Print Assumptions rule_forces_supp_agrees.
Print Assumptions rename_open_term_supp.
Print Assumptions rename_open_supp.
Print Assumptions closeTerm_supp_avoid.
Print Assumptions close_gen_supp_avoid.
Print Assumptions sigma_subst_identity.
Print Assumptions close_body_subst_fusion.
Print Assumptions open_agree_id_close.
Print Assumptions close_body_rule_forces.
Print Assumptions reassign_many_eigen.
Print Assumptions reassign_many_bound.
Print Assumptions reassign_many_base_reassign.
Print Assumptions reassign_many_commute.
Print Assumptions close_many_rule_forces.
Print Assumptions close_many_bridge_pure.
