From Stdlib Require Import List.
Import ListNotations.
Require Import Substitution.SubstitutionProjection.
Require Import Terms Kripke Store Substitution.SubstitutionSemantics Substitution.Substitution
  Pure.PureFormulas Pure.PureSemantics Pure.PureStoreSemantics
  Pure.PureUnificationSemantics Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchProjection Pure.Herbrand.PureHerbrandReflection
  tests.PureHerbrandClosedCompleteness.

(** Nested quantifiers discard their own indices, but retain outer ones. *)
Example nested_binder_support :
    goal_binder_support
      (GForall (GExists (GEq
        (Con (BVar None) (BVar (Some None)))
        (BVar (Some (Some 7)))))) = [7].
Proof. reflexivity. Qed.

Definition infinite_lexical_environment (n : nat) : runtime_term :=
  LVar (n, 0).

Example used_lexical_entry_is_covered :
    environment_support_in infinite_lexical_environment [0] [(0, 0)].
Proof.
  intros b Hb x Hx. simpl in Hb. destruct Hb as [<-|[]].
  exact Hx.
Qed.

(** A visible right-hand side contributes its shared logic variables, even
    when they are not keys themselves. *)
Example visible_binding_requires_key_and_image : forall observed,
    let s := StoreImpl.set (0, 0) (Con (LVar (1, 0)) (EVar (2, 0)))
      StoreImpl.empty in
    support_in (store_logical_support s) observed ->
    In (0, 0) observed /\ In (1, 0) observed.
Proof.
  intros observed s H; split; apply H; unfold store_logical_support;
    apply in_or_app.
  - left; apply StoreImpl.keys_spec; eexists; apply StoreImpl.lookup_set_eq.
  - right; apply in_flat_map; exists (0, 0); split.
    + apply StoreImpl.keys_spec; eexists; apply StoreImpl.lookup_set_eq.
    + change (In (1, 0) (match StoreImpl.lookup (0, 0) s with
        | Some t => term_logical_support t | None => [] end)).
      unfold s; rewrite StoreImpl.lookup_set_eq; simpl; auto.
Qed.

Example unused_lexical_entry_is_not_covered :
    ~ environment_support_in infinite_lexical_environment [1] [(0, 0)].
Proof.
  intros H. specialize (H 1 (or_introl eq_refl) (1, 0)).
  simpl in H. specialize (H (or_introl eq_refl)).
  destruct H as [H|[]]. discriminate.
Qed.

Print Assumptions unify_realizes.
Print Assumptions equality_answer_sound.
Print Assumptions backchain_fact_answer_sound.
Print Assumptions scoped_eigen_update.
Print Assumptions realizes_eigen_update_below.
Print Assumptions fresh_eigen_generalization.
Print Assumptions scoped_fresh_eigen_generalization.
Print Assumptions equality_step_denotation.
Print Assumptions backchain_fact_step_denotation.
Print Assumptions backchain_implies_step_denotation.
Print Assumptions conjunction_step_denotation.
Print Assumptions disjunction_step_denotation.
Print Assumptions semantic_sum_step.
Print Assumptions semantic_product_step.
Print Assumptions semantic_true_transition.
Print Assumptions semantic_equality_transition.
Print Assumptions semantic_backchain_fact_transition.
Print Assumptions scoped_fresh_eigen_generalization_typed.
Print Assumptions exists_step_denotation.
Print Assumptions backchain_forall_step_denotation.
Print Assumptions backchain_and_step_denotation.
Print Assumptions select_cons_step_denotation.
Print Assumptions atom_step_denotation.
Print Assumptions implies_step_denotation.
Print Assumptions forall_step_denotation.
Print Assumptions structural_denotation_forget.
Print Assumptions structural_product_answer_resume.
Print Assumptions structural_product_map.
Print Assumptions structural_semantic_product_step.
Print Assumptions structural_semantic_sum_step.
Print Assumptions structural_conjunction_step_denotation.
Print Assumptions structural_semantic_preservation.
Print Assumptions structural_semantic_prefix.
Print Assumptions structural_answer_sound.
Print Assumptions leaf_answer_sound.
Print Assumptions answer_sound.
Print Assumptions executes_answer_reaches.
Print Assumptions executes_answer_sound.
Print Assumptions projected_answer_exists.
Print Assumptions projected_answer_project.
Print Assumptions projected_answer_scoped.
Print Assumptions normalized_realizes.
Print Assumptions normalized_admissible.
Print Assumptions normalizing_store_has_admissible_realization.
Print Assumptions projection_represents_store.
Print Assumptions executes_projected_answer_sound.
Print Assumptions term_support_agrees.
Print Assumptions formula_support_agrees.
Print Assumptions outer_binder_support_some.
Print Assumptions eval_binder_support_agrees.
Print Assumptions bound_support_agrees_extend.
Print Assumptions binder_support_semantics.
Print Assumptions supported_environment_values.
Print Assumptions supported_context_agrees.
Print Assumptions executes_projected_answer_sound_at_input.
Print Assumptions supported_store_realizes.
Print Assumptions executes_projected_answer_sound_with_input_store.

(** Проверка отсутствия аксиом в отражении Эрбрана и логической полноте. *)
Print Assumptions herbrand_reflection_availability.
Print Assumptions pure_closed_logical_completeness.
