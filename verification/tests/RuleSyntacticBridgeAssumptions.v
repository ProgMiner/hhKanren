From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleGuard Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Pure.Uniform.PureUniformLemmaReuse.
Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticBridge.
Require Import tests.RuleSyntacticReductionAlternative.

Require Import tests.RuleSyntacticBridgeExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions bridge_solution_term_comp.
Print Assumptions bridge_sigma_subst_comp.
Print Assumptions bridge_translate_sigma_subst.
Print Assumptions bridge_norm_sigma_subst.
Print Assumptions bridge_translate_norm_goal.
Print Assumptions bridge_translate_norm_clause.
Print Assumptions bridge_instantiate_open_term.
Print Assumptions bridge_instantiate_rename_open_term.
Print Assumptions bridge_normal_leaf_free.
Print Assumptions bridge_instance_normal_fixed.
Print Assumptions bridge_derived_pure_wf.
Print Assumptions bridge_use_mirror.
Print Assumptions bridge_derived_use.
Print Assumptions bridge_derived_head_unwind_nil.
Print Assumptions env_tele_head_two_correct.
Print Assumptions bridge_derived_quantified_domain.
Print Assumptions bridge_close_term_shift.
Print Assumptions binders_opt_back_ms.
Print Assumptions env_tele_track_none.
Print Assumptions env_tele_track_deepest.
Print Assumptions env_tele_track_context.
Print Assumptions support_closeTerm.
Print Assumptions support_tele_head.
Print Assumptions support_solution_term.
Print Assumptions support_lift_occurs.
Print Assumptions normal_substitution_unbound.
Print Assumptions bridge_tele_head_mark.
Print Assumptions support_binder_closeTerm.
Print Assumptions bridge_unwind_step.
Print Assumptions bridge_derived_head_unwind.
Print Assumptions rule_syntactic_reduction.
