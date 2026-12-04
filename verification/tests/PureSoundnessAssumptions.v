From Stdlib Require Import List.
Import ListNotations.
Require Import Substitution.SubstitutionProjection.
Require Import Substitution.SubstitutionNormal Unification.Unification.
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
    List.incl (store_logical_support s) observed ->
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
Section RelationalSemantics.
  Context (M : kripke_model).
  Local Notation tree_denotation := (PureSearchSoundness.tree_denotation M).

  (** Неусиленная семантика шага переносит будущие денотации назад и отдельно
      удостоверяет непосредственный ответ, без структурных ограничений. *)
  Definition semantic_step (t : search_tree) (l : label)
      (next : configuration) : Prop :=
    (match next with
     | Stop => True
     | Running u => forall out, tree_denotation u out -> tree_denotation t out
     end) /\
    (match l with Tick => True | Answer out => tree_denotation t out end).

  (** Непосредственный ответ истинной цели семантически корректен по её
      денотации. *)
  Lemma semantic_true_transition : forall B d (env : environment B) level s,
      semantic_step (Leaf d env level GTrue s) (Answer s) Stop.
  Proof. intros; simpl; split; [exact I|apply true_answer_denotation]. Qed.

  (** Успешный переход равенства семантически корректен, если результат
      унификации нормализуем; используется денотация шага равенства. *)
  Lemma semantic_equality_transition :
    forall B d (env : environment B) level a b s out,
      unify [(apply_bound_env env a, apply_bound_env env b)] s (Some out) ->
      store_normalizes (store out) ->
      semantic_step (Leaf d env level (GEq a b) s) (Answer out) Stop.
  Proof.
    intros; simpl; split; [exact I|]. eapply equality_step_denotation; eauto.
  Qed.

  (** Успешный переход по факту корректен при нормализуемом результате
      унификации, непосредственно по денотации обратной цепочки. *)
  Lemma semantic_backchain_fact_transition :
    forall B d (env : environment B) level p head target s out,
      unify [(apply_bound_env env head, target)] s (Some out) ->
      store_normalizes (store out) ->
      semantic_step (Backchain d env level (DAtom p head) p target s)
        (Answer out) Stop.
  Proof.
    intros; simpl; split; [exact I|].
    eapply backchain_fact_step_denotation; eauto.
  Qed.

  (** Обычная семантическая корректность шага распространяется с левой ветви
      на сумму; случаи остановки и перестановки разбираются по правилу шага. *)
  Lemma semantic_sum_step : forall lhs rhs l next,
      (forall a result, step lhs a result -> semantic_step lhs a result) ->
      step (Sum lhs rhs) l next -> semantic_step (Sum lhs rhs) l next.
  Proof.
    intros lhs rhs l next IH S; inversion S; subst; unfold semantic_step in *.
    - match goal with H : step lhs l Stop |- _ =>
        destruct (IH l Stop H) as [_ A] end.
      simpl in *; split; [intros; auto|].
      destruct l; simpl in *; auto.
    - match goal with H : step lhs l (Running left') |- _ =>
        destruct (IH l (Running left') H) as [P A] end.
      simpl in *; split.
      + intros out [R|L]; [right; exact R|left; now apply P].
      + destruct l; simpl in *; auto.
  Qed.

  (** Обычная корректность шага левого множителя поднимается на произведение:
      ответ запускает продолжение, а продолжение поиска отображается назад. *)
  Lemma semantic_product_step : forall lhs k l next,
      (forall a result, step lhs a result -> semantic_step lhs a result) ->
      step (Product lhs k) l next -> semantic_step (Product lhs k) l next.
  Proof.
    intros lhs k l next IH S; inversion S; subst; unfold semantic_step in *;
      simpl; split; try exact I.
    - intros out R. eapply product_denotation_resume; [|exact R].
      match goal with H : step lhs (Answer s) Stop |- _ =>
        exact (proj2 (IH (Answer s) Stop H)) end.
    - intros out R. eapply product_denotation_map; [|exact R].
      match goal with H : step lhs Tick (Running left') |- _ =>
        exact (proj1 (IH Tick (Running left') H)) end.
    - intros out [R|R].
      + eapply product_denotation_resume; [|exact R].
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj2 (IH (Answer s) (Running left') H)) end.
      + eapply product_denotation_map; [|exact R].
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj1 (IH (Answer s) (Running left') H)) end.
  Qed.
End RelationalSemantics.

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

(** При допустимой реализации достигнутого выхода и истинном контексте
    исходное хранилище реализовано и исходная цель истинна. Следует из
    денотации листа для произвольного мира и оценки. *)
Corollary answer_sound : forall (M : kripke_model) B d
    (env : environment B) level g s u out next w
    (rho : valuation M Empty_set),
    leaf_wf d env level g s ->
    tree_reaches (Leaf d env level g s) u ->
    step u (Answer out) next -> valuation_in M w rho ->
    realizes M rho (store out) -> forces_context M w rho d ->
    realizes M rho (store s) /\
    forces_goal M w (environment_valuation M rho env) g.
Proof.
  intros M B d env level g s u out next w rho W R S V Real C.
  destruct (leaf_answer_sound M B d env level g s u out next W R S)
    as [_ Den].
  destruct (Den w rho V Real) as [Old Goal]. auto.
Qed.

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
Print Assumptions Utils.outer_binder_support_some.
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
