From Stdlib Require Import List.
Require Import Unification.UnificationCompleteness
  Unification.UnificationTermination.
Require Import Substitution.SubstitutionNormal Substitution.SubstitutionLower.
Require Import tests.SubstitutionWalkSelfLoop.

(* The former implementation libraries must not exist in a clean build. *)
Fail Require Import Unification.UnificationMeasure.
Fail Require Import Unification.UnificationRoots.

Check search_lower.
Fail Check lower_bound.
Fail Check Substitution.SubstitutionLower.lower_bound.
Fail Check LowerSearch.lower_bound.
Fail Check Substitution.SubstitutionLower.LowerSearch.lower_bound.
Fail Check lower_bound_spec.
Fail Check Substitution.SubstitutionLower.lower_bound_spec.
Fail Check LowerSearch.lower_bound_spec.
Fail Check Substitution.SubstitutionLower.LowerSearch.lower_bound_spec.
Fail Check search_lower_from_relation.
Fail Check LowerSearch.search_lower_from_relation.
Check unify_result_correct.
Check unify_iff_unify_result.
Check lower_iff_search_lower.
Check normal_iff_normal_form.
Check unify_terminates.
Check Unification.bind_preserves_search_invariants.
Check Unification.walked_bind_preserves_search_invariants.
Fail Check Unification.UnificationCompleteness.search_unify.
Fail Check Unification.UnificationCompleteness.unify_fuel.
Fail Check unification_task_drop.
Fail Check unification_task_bind.
Fail Check unification_measure_lt.
Fail Check unification_task_measure.
Fail Check unify_task_search.
Fail Check UnificationSearchImplementation.unification_task_drop.
Fail Check UnificationSearchImplementation.unification_task_bind.
Fail Check UnificationSearchImplementation.unification_measure_lt.
Fail Check UnificationSearchImplementation.unification_task_measure.
Fail Check UnificationSearchImplementation.unify_task_search.
Fail Check Unification.UnificationTermination.UnificationSearchImplementation.unification_task_drop.
Fail Check Unification.UnificationTermination.UnificationSearchImplementation.unification_task_bind.
Fail Check Unification.UnificationTermination.UnificationSearchImplementation.unification_measure_lt.
Fail Check Unification.UnificationTermination.UnificationSearchImplementation.unification_task_measure.
Fail Check Unification.UnificationTermination.UnificationSearchImplementation.unify_task_search.
Fail Check Unification.UnificationMeasure.unification_measure_lt.
Fail Check Unification.UnificationRoots.unification_task_measure.
Fail Check Unification.UnificationTermination.unify_task_search.
Fail Check Unification.UnificationTermination.unification_task_decompose.
Fail Check Unification.UnificationTermination.unify_work_terminates.
Fail Check UnificationSearchImplementation.unify_work_terminates.
Check Unification.store_normalizes_normal_work.
Check Unification.unify_iff_unify_work.
Fail Check unify_fuel.
Fail Check UnificationSearch.unify_fuel.
Fail Check unify_work_fuel.
Fail Check UnificationSearch.unify_work_fuel.
Fail Check preflight_fuel.
Fail Check UnificationSearch.preflight_fuel.
Fail Check lower_fuel.
Fail Check lower_fuel_normal_bound.
Fail Check LowerSearch.lower_fuel_normal_bound.
Fail Check UnificationSearch.lower_fuel.
Fail Check Unification.UnificationCompleteness.UnificationSearch.lower_fuel.
Fail Check Substitution.SubstitutionLower.lower_fuel.
Fail Check LowerSearch.lower_fuel.
Fail Check Substitution.SubstitutionLower.LowerSearch.lower_fuel.
Fail Check lower_fuel_sound.
Fail Check UnificationSearch.lower_fuel_sound.
Fail Check lower_fuel_complete.
Fail Check UnificationSearch.lower_fuel_complete.
Fail Check search_lower_fuel.
Fail Check UnificationSearch.search_lower_fuel.
Fail Check bounded_result.
Fail Check UnificationSearch.bounded_result.
Fail Check result_option.
Fail Check UnificationSearch.result_option.
Fail Check Timeout.
Fail Check UnificationSearch.Timeout.

(* These proof helpers are absent even via their implementation modules. *)
Fail Check walk_bounded.
Fail Check WalkImplementation.walk_bounded.
Fail Check Substitution.SubstitutionWalk.walk_bounded.
Fail Check Substitution.SubstitutionWalk.WalkImplementation.walk_bounded.
Fail Check walk_bounded_sound.
Fail Check walk_bounded_complete.
Fail Check walk_bounded_spec.
Fail Check walk_bounded_none.
Fail Check walk_total_bounded.
Fail Check store_normalizes_walk_bounded.
Check walk_certificate.
Check walk_total_spec.
Fail Check walk_trace.
Fail Check WalkBoundedProof.walk_trace.
Fail Check walk_steps.
Fail Check WalkImplementation.walk_steps.
Fail Check Substitution.SubstitutionWalk.walk_steps.
Fail Check Substitution.SubstitutionWalk.WalkImplementation.walk_steps.
Fail Check walk_steps_sound.
Fail Check WalkImplementation.walk_steps_sound.
Fail Check WalkImplementation.walk_steps_complete.
Fail Check WalkImplementation.walk_steps_more.
Fail Check WalkImplementation.walk_steps_spec.
Fail Check WalkImplementation.walk_trace.
Fail Check normalize_fuel_walk.
Fail Check NormalizeFuelCompleteProof.normalize_fuel_walk.
Fail Check normalize_fuel_finite.
Fail Check StoreNormalizesCommonFuelProof.normalize_fuel_finite.
Fail Check certificate_list_fuel_le.
Fail Check CertificateStoreCoversProof.certificate_list_fuel_le.
Fail Check normalize_fuel.
Fail Check Substitution.SubstitutionNormal.normalize_fuel.
Fail Check normalize_fuel_sound.
Fail Check normalize_fuel_monotone.
Fail Check normalize_fuel_complete.
Fail Check store_normalizes_common_fuel.
Fail Check fuel_substitution.
Fail Check fuel_covers_store.
Fail Check fuel_store_check.
Fail Check normalization_certificate.
Fail Check certificate_fuel.
Fail Check certificate_result.
Fail Check certificate_sound.
Fail Check certificate_complete.
Fail Check certificate_store_covers.
Fail Check certificate_store_check.
Fail Check normal_step.
Fail Check NormalFormImplementation.normal_step.
Fail Check Substitution.SubstitutionNormal.normal_step.
Fail Check Substitution.SubstitutionNormal.NormalFormImplementation.normal_step.
Fail Check walk_accessible.
Fail Check NormalFormImplementation.walk_accessible.
Fail Check Substitution.SubstitutionNormal.walk_accessible.
Fail Check normal_accessible.
Fail Check NormalFormImplementation.normal_accessible.
Fail Check Substitution.SubstitutionNormal.normal_accessible.
Fail Check store_accessible.
Fail Check NormalFormImplementation.store_accessible.
Fail Check Substitution.SubstitutionNormal.store_accessible.
Fail Check normal_form_accessible.
Fail Check NormalFormImplementation.normal_form_accessible.
Fail Check Substitution.SubstitutionNormal.normal_form_accessible.
Fail Check Substitution.SubstitutionNormal.NormalFormImplementation.walk_accessible.
Fail Check Substitution.SubstitutionNormal.NormalFormImplementation.normal_accessible.
Fail Check Substitution.SubstitutionNormal.NormalFormImplementation.store_accessible.
Fail Check Substitution.SubstitutionNormal.NormalFormImplementation.normal_form_accessible.
Check normal_form.
Check normal_form_correct.
Check Substitution.SubstitutionNormal.normal_con_inv.
Check Substitution.SubstitutionNormal.normal_ids_below.
Check Substitution.SubstitutionNormal.normal_substitution_instance_independent.
Check Terms.occurs_id_in_term_ids.
Fail Check search_term_normal_form.
Fail Check search_term_normalize.
Fail Check search_term_normalize_correct.
Fail Check search_store_normalize.
Fail Check search_store_normalize_correct.
Fail Check certificate_computes.
Fail Check Substitution.SubstitutionNormal.certificate_computes.

(** Вычисленная нормальная подстановка моделирует любое нормализуемое хранилище. *)
Example computed_normal_substitution_is_model : forall s H,
    store_model (normal_substitution s H) s.
Proof. apply normal_substitution_is_model. Qed.

Fail Check search_term_fuel.
Fail Check search_store_fuel.
Fail Check FuelMGU.fuel_unifier_principal.

(* A cycle has no normal derivation; it is not a logical failure result. *)
Example self_loop_has_no_normal_form : forall s x u,
    StoreImpl.lookup x s = Some (Terms.LVar x) ->
    ~ normal s (Terms.LVar x) u.
Proof.
  intros s x u L N; inversion N; subst;
    eapply walk_self_loop_no_result; eauto.
Qed.
