From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleInstantiation
  Rule.Preparation.RulePreparation.
Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticMatching.

Require Import tests.RuleSyntacticMatchingExamples.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions lift_runtime_runtime.
Print Assumptions solution_term_runtime.
Print Assumptions tree_goal_norm.
Print Assumptions tree_goal_solution.
Print Assumptions inst_tree_inst_pure_both.
Print Assumptions inst_tree_inst_pure.
Print Assumptions match_image_outside.
Print Assumptions match_image_reads_store.
Print Assumptions prepare_sigma_domain.
Print Assumptions prepare_match_image_store_read.
Print Assumptions RulePreparation.prepare_match_image.
Print Assumptions prepare_pure_match_image_flat.
Print Assumptions tree_instance_identity.
Print Assumptions match_image_empty.
Print Assumptions prepare_pure_match_empty_sigma.
Print Assumptions cstore_normalizes.
Print Assumptions cstore_cy_free.
Print Assumptions cstore_normal_cx.
Print Assumptions cstore_normal_cy.
Print Assumptions norm_not_identity.
Print Assumptions cta_norm_eq_ctq.
Print Assumptions cta_not_ctq.
Print Assumptions unnormalized_form_fails.
Print Assumptions norm_instance_do_not_commute.
