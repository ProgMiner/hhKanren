From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Streams Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchProgress
  Substitution.SubstitutionLower Unification.Unification
  Unification.UnificationSoundness.

Definition one_env (t : runtime_term) : environment (option Empty_set) :=
  extend_environment t closed_environment.

Definition initial_store : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

Example search_trace_uses_shared_interleave :
  interleave (Cons Tick Nil)
    (Cons (Answer initial_store) Nil)
    (Cons Tick (Cons (Answer initial_store) Nil)).
Proof. constructor; constructor; constructor; constructor. Qed.

Example search_trace_shared_finite :
  finite (Cons Tick (Cons (Answer initial_store) Nil)).
Proof. repeat constructor. Qed.

Print Assumptions interleave_in.
Print Assumptions interleave_finite.

Example implication_captures_environment :
  step (Leaf [] (one_env (Cst 3)) 0 (GImplies (DAtom 1 (BVar None)) GTrue)
             initial_store) Tick
    (Running (Leaf
      [{| closure_binders := option Empty_set;
          closure_clause := DAtom 1 (BVar None);
          closure_env := one_env (Cst 3) |}]
      (one_env (Cst 3)) 0 GTrue initial_store)).
Proof. constructor. Qed.

Example universal_allocates_rigid_at_new_level :
  step (Leaf [] closed_environment 0 (GForall GTrue) initial_store) Tick
    (Running (Leaf [] (one_env (EVar (0, 1))) 1 GTrue
      {| store := StoreImpl.empty; next_id := 1 |})).
Proof. constructor. Qed.

Example equality_uses_relational_unification :
  step (Leaf [] closed_environment 0 (GEq (Cst 7) (Cst 7)) initial_store)
       (Answer initial_store) Stop.
Proof.
  eapply Step_eq_success; [reflexivity | reflexivity |].
  constructor.
  - constructor; [split|constructor].
    + exists (Cst 7); apply Normal_constant, Walk_constant.
    + exists (Cst 7); apply Normal_constant, Walk_constant.
  - eapply Unify_walk; [constructor | constructor |].
    apply Unify_equal, Unify_done.
Qed.

Example disjunction_rotates_after_tick :
  step (Sum (Leaf [] closed_environment 0 GFalse initial_store)
            (Leaf [] closed_environment 0 GTrue initial_store)) Tick
       (Running (Leaf [] closed_environment 0 GTrue initial_store)).
Proof. apply Step_sum_stop, Step_false. Qed.

Lemma constant_unifies : forall c s, unify [(Cst c, Cst c)] s (Some s).
Proof.
  intros; constructor.
  - constructor; [split; eexists; constructor; constructor|constructor].
  - eapply Unify_walk; [constructor | constructor |].
    apply Unify_equal, Unify_done.
Qed.

Example atom_instantiates_caller_environment :
  step (Leaf [] (one_env (Cst 4)) 0 (GAtom 2 (BVar None)) initial_store) Tick
    (Running (Select [] [] 0 2 (Cst 4) initial_store)).
Proof. apply Step_atom; reflexivity. Qed.

Example empty_context_exhausted :
  step (Select [] [] 0 2 (Cst 4) initial_store) Tick Stop.
Proof. constructor. Qed.

Definition two_clauses : context :=
  [{| closure_binders := Empty_set; closure_clause := DAtom 1 (Cst 0);
      closure_env := closed_environment |};
   {| closure_binders := option Empty_set;
      closure_clause := DAtom 2 (BVar None);
      closure_env := one_env (Cst 4) |}].

Example selection_preserves_full_context :
  step (Select two_clauses (tl two_clauses) 0 2 (Cst 4) initial_store) Tick
    (Running (Sum
      (Backchain two_clauses (one_env (Cst 4)) 0 (DAtom 2 (BVar None)) 2 (Cst 4)
        initial_store)
      (Select two_clauses [] 0 2 (Cst 4) initial_store))).
Proof. constructor. Qed.

Example wrong_predicate_is_finite_failure :
  step (Backchain two_clauses (one_env (Cst 4)) 0
    (DAtom 1 (BVar None)) 2 (Cst 4)
    initial_store) Tick Stop.
Proof. apply Step_back_atom_other; discriminate. Qed.

Example fact_uses_captured_environment :
  step (Backchain two_clauses (one_env (Cst 4)) 0 (DAtom 2 (BVar None)) 2 (Cst 4)
    initial_store) (Answer initial_store) Stop.
Proof. eapply Step_back_atom_success; [reflexivity | apply constant_unifies]. Qed.

Example clause_conjunction_enumerates_both :
  step (Backchain [] closed_environment 0
    (DAnd (DAtom 1 (Cst 0)) (DAtom 2 (Cst 4)))
    2 (Cst 4) initial_store) Tick
    (Running (Sum (Backchain [] closed_environment 0 (DAtom 1 (Cst 0)) 2 (Cst 4)
                    initial_store)
                  (Backchain [] closed_environment 0 (DAtom 2 (Cst 4)) 2 (Cst 4)
                    initial_store))).
Proof. constructor. Qed.

Example clause_forall_extends_lexical_environment :
  step (Backchain [] (one_env (Cst 4)) 0 (DForall (DAtom 2 (BVar (Some None)))) 2 (Cst 4)
    initial_store) Tick
    (Running (Backchain [] (extend_environment (LVar (0, 0)) (one_env (Cst 4))) 0
      (DAtom 2 (BVar (Some None))) 2 (Cst 4) {| store := StoreImpl.empty; next_id := 1 |})).
Proof. constructor. Qed.

Example implication_body_receives_full_context_and_clause_environment :
  step (Backchain two_clauses (one_env (Cst 4)) 0
    (DImplies (GAtom 1 (BVar None)) 2 (BVar None)) 2 (Cst 4) initial_store)
    Tick (Running (Leaf two_clauses (one_env (Cst 4)) 0 (GAtom 1 (BVar None))
                        initial_store)).
Proof.
  eapply Step_back_implies_success; [reflexivity | apply constant_unifies].
Qed.

Example mismatched_head_fails_by_unification :
  step (Backchain [] closed_environment 0
    (DAtom 2 (Cst 0)) 2 (Cst 1) initial_store)
    Tick Stop.
Proof.
  eapply Step_back_atom_failure; [reflexivity |].
  constructor.
  - constructor; [split; eexists; constructor; constructor|constructor].
  - eapply Unify_walk; [constructor | constructor |].
    apply Unify_clash, Clash_constants; discriminate.
Qed.

(** The fresh binder is represented by [None]; there is no out-of-scope
    index to instantiate in the empty binder type. *)
Example typed_quantified_atom_step :
  step (Leaf [] (fun x : Empty_set => match x with end) 0
      (GExists (GAtom 2 (BVar None))) initial_store) Tick
    (Running (Leaf []
      (extend_environment (LVar (0, 0))
        (fun x : Empty_set => match x with end)) 0
      (GAtom 2 (BVar None)) {| store := StoreImpl.empty; next_id := 1 |})).
Proof. constructor. Qed.

Example implication_scope_is_restored_for_continuation :
  step (Product
    (Leaf [{| closure_binders := Empty_set; closure_clause := DAtom 1 (Cst 0);
              closure_env := closed_environment |}]
      closed_environment 0 GTrue initial_store)
    {| cont_context := []; cont_binders := Empty_set;
       cont_env := closed_environment; cont_level := 0;
       cont_goal := GAtom 1 (Cst 0) |}) Tick
    (Running (Leaf [] closed_environment 0 (GAtom 1 (Cst 0)) initial_store)).
Proof. apply Step_product_answer_stop, Step_true. Qed.

Definition allocated_store : state := {| store := StoreImpl.empty; next_id := 1 |}.
Definition bound_store : state := put (0, 0) (Cst 4) allocated_store.

Example quantified_fact_binds_fresh_variable :
  step (Backchain [] (one_env (LVar (0, 0))) 0 (DAtom 2 (BVar None)) 2 (Cst 4)
      allocated_store) (Answer bound_store) Stop.
Proof.
  eapply Step_back_atom_success; [reflexivity |].
  split.
  - constructor; [split|constructor].
    + eexists; apply Normal_variable, Walk_free, StoreImpl.lookup_empty.
    + eexists; constructor; constructor.
  - eapply Unify_walk; [apply Walk_free, StoreImpl.lookup_empty | constructor |].
    eapply Unify_left_success with (u := Cst 4) (s' := allocated_store).
    + discriminate.
    + apply Lower_walk with (u := Cst 4); constructor.
    + constructor.
Qed.

Definition rule_context : context :=
  [{| closure_binders := Empty_set; closure_clause := DAtom 1 (Cst 4);
      closure_env := closed_environment |};
   {| closure_binders := option Empty_set;
      closure_clause := DImplies (GAtom 1 (BVar None)) 2 (BVar None);
      closure_env := one_env (Cst 4) |}].

(** The second clause calls the first one. The selection tail alone is
    insufficient: the body must search [rule_context] from its beginning. *)
Example body_can_use_clause_before_selected_rule :
  exists tr, executes (Running (Leaf rule_context closed_environment 0
    (GAtom 2 (Cst 4)) initial_store)) tr /\
    in_stream (Answer initial_store) tr.
Proof.
  eexists; split.
  - eapply Executes_step; [apply Step_atom; reflexivity |].
    eapply Executes_step; [apply Step_select_cons |].
    eapply Executes_step.
    { apply Step_sum_stop, Step_back_atom_other; discriminate. }
    eapply Executes_step; [apply Step_select_cons |].
    eapply Executes_step.
    { apply Step_sum_more. eapply Step_back_implies_success;
        [reflexivity | apply constant_unifies]. }
    eapply Executes_step; [apply Step_sum_stop, Step_select_nil |].
    eapply Executes_step; [apply Step_atom; reflexivity |].
    eapply Executes_step; [apply Step_select_cons |].
    eapply Executes_step.
    { apply Step_sum_stop. eapply Step_back_atom_success;
        [reflexivity | apply constant_unifies]. }
    eapply Executes_step; [apply Step_select_cons |].
    eapply Executes_step.
    { apply Step_sum_stop, Step_back_implies_other; discriminate. }
    eapply Executes_step; [apply Step_select_nil |].
    constructor.
  - do 8 apply inTail. apply inHead.
Qed.

Print Assumptions sum_two_turns.
Print Assumptions interleave_in_2.

(** Quantifier order matters: the level-0 logic variable cannot be bound
    to the level-1 eigenvariable introduced afterwards. *)
Definition exists_forall_eq : goal Empty_set :=
  GExists (GForall (GEq (BVar (Some None)) (BVar None))).
Definition forall_exists_eq : goal Empty_set :=
  GForall (GExists (GEq (BVar None) (BVar (Some None)))).
Definition two_allocations : state := {| store := StoreImpl.empty; next_id := 2 |}.

Lemma older_variable_eigen_fails :
  unify [(LVar (0, 0), EVar (1, 1))] two_allocations None.
Proof.
  constructor.
  - constructor; [split|constructor].
    + eexists; apply Normal_variable, Walk_free, StoreImpl.lookup_empty.
    + eexists; constructor; constructor.
  - eapply Unify_walk; [apply Walk_free, StoreImpl.lookup_empty | constructor |].
    apply Unify_left_failure; [discriminate |].
    apply Lower_walk with (u := EVar (1, 1)); [constructor |].
    apply Lower_escape; simpl; auto.
Qed.

Example exists_forall_finite_failure :
  executes (Running (Leaf [] closed_environment 0 exists_forall_eq initial_store))
    (Cons Tick (Cons Tick (Cons Tick Nil))).
Proof.
  unfold exists_forall_eq.
  eapply Executes_step; [apply Step_exists |].
  eapply Executes_step; [apply Step_forall |].
  eapply Executes_step.
  - eapply Step_eq_failure; [reflexivity | reflexivity |].
    exact older_variable_eigen_fails.
  - constructor.
Qed.

(** This checks the concrete finite execution through failure, not yet the
    absence of answers in every possible execution of the initial tree. *)
Definition equality_terms (tree : search_tree)
    : option (runtime_term * runtime_term * state) :=
  match tree with
  | @Leaf B _ env _ g s =>
      match g in goal T return environment T -> _ with
      | GEq a b => fun e => Some (apply_bound_env e a, apply_bound_env e b, s)
      | _ => fun _ => None
      end env
  | _ => None
  end.

Lemma equality_answer_unifies : forall tree l next,
    step tree l next -> forall a b input s,
    equality_terms tree = Some (a, b, input) -> l = Answer s ->
    unify [(a, b)] input (Some s).
Proof.
  intros tree l next S. destruct S; simpl; intros a0 b0 input out E L;
    try discriminate.
  inversion E; inversion L; subst. assumption.
Qed.

Example failed_equality_has_no_answer :
  ~ exists s next, step
    (Leaf [] (extend_environment (EVar (1, 1)) (one_env (LVar (0, 0)))) 1
      (GEq (BVar (Some None)) (BVar None)) two_allocations) (Answer s) next.
Proof.
  intros (s & next & H).
  pose proof (equality_answer_unifies _ _ _ H _ _ _ _ eq_refl eq_refl) as U.
  pose proof (unify_deterministic _ _ _ _ older_variable_eigen_fails U) as E.
  discriminate E.
Qed.

Definition eigen_answer : state := put (1, 1) (EVar (0, 1)) two_allocations.

Example forall_exists_has_answer :
  exists tr, executes
    (Running (Leaf [] closed_environment 0 forall_exists_eq initial_store)) tr /\
    in_stream (Answer eigen_answer) tr.
Proof.
  unfold forall_exists_eq.
  eexists; split.
  - eapply Executes_step; [apply Step_forall |].
    eapply Executes_step; [apply Step_exists |].
    eapply Executes_step.
    + eapply Step_eq_success; [reflexivity | reflexivity |].
      constructor.
      * constructor; [split|constructor].
        -- eexists; apply Normal_variable, Walk_free, StoreImpl.lookup_empty.
        -- eexists; constructor; constructor.
      * eapply Unify_walk; [apply Walk_free, StoreImpl.lookup_empty | constructor |].
        eapply Unify_left_success with (u := EVar (0, 1))
          (s' := two_allocations).
        -- discriminate.
        -- apply Lower_walk with (u := EVar (0, 1));
             [constructor | apply Lower_eigen; simpl; auto].
        -- constructor.
    + constructor.
  - do 2 apply inTail. apply inHead.
Qed.

(** Both branches inherit the same allocator snapshot; the allocation in
    one alternative does not mutate the other alternative's state. *)
Example alternatives_reuse_local_fresh_id :
  executes (Running (Leaf [] closed_environment 0
    (GOr (GExists GTrue) (GExists GTrue)) initial_store))
    (Cons Tick (Cons Tick (Cons Tick
      (Cons (Answer allocated_store)
        (Cons (Answer allocated_store) Nil))))).
Proof.
  eapply Executes_step; [apply Step_or |].
  eapply Executes_step; [apply Step_sum_more, Step_exists |].
  eapply Executes_step; [apply Step_sum_more, Step_exists |].
  eapply Executes_step; [apply Step_sum_stop, Step_true |].
  eapply Executes_step; [apply Step_true |].
  constructor.
Qed.

(** A pre-existing free eigenvariable at the allocator's next ID is not a
    well-formed input. Here it also lies above the initial universe level;
    without those conditions the new binder aliases it and falsely succeeds. *)
Definition bad_forall_eq : goal Empty_set := GForall (GEq (BVar None) (EVar (0, 1))).
Definition occupied_store : state := put (0, 0) (Cst 7) initial_store.
Definition occupied_allocated : state :=
  {| store := store occupied_store; next_id := 1 |}.

Example occupied_store_is_not_fresh : ~ fresh_state occupied_store.
Proof.
  intro H.
  assert (L : StoreImpl.lookup (0, 0) (store occupied_store) = Some (Cst 7)).
  { apply StoreImpl.lookup_set_eq. }
  specialize (H (0, 0) (Cst 7) L). destruct H as [H _].
  simpl in H. inversion H.
Qed.

Example occupied_id_is_allocated_again :
  step (Leaf [] closed_environment 0 bad_forall_eq occupied_store) Tick
    (Running (Leaf [] (one_env (EVar (0, 1))) 1
      (GEq (BVar None) (EVar (0, 1))) occupied_allocated)).
Proof. apply Step_forall. Qed.

Example insufficient_allocator_aliases_eigen :
  exists tr, executes
    (Running (Leaf [] closed_environment 0 bad_forall_eq initial_store)) tr /\
    in_stream (Answer allocated_store) tr.
Proof.
  unfold bad_forall_eq.
  eexists; split.
  - eapply Executes_step; [apply Step_forall |].
    eapply Executes_step.
    + eapply Step_eq_success; [reflexivity | reflexivity |].
      constructor.
      * constructor; [split; eexists; constructor; constructor|constructor].
      * eapply Unify_walk; [constructor | constructor |].
        apply Unify_equal, Unify_done.
    + constructor.
  - apply inTail, inHead.
Qed.

Print Assumptions exists_forall_finite_failure.
Print Assumptions failed_equality_has_no_answer.
Print Assumptions forall_exists_has_answer.
Print Assumptions alternatives_reuse_local_fresh_id.
Print Assumptions insufficient_allocator_aliases_eigen.
Print Assumptions occupied_store_is_not_fresh.
Print Assumptions occupied_id_is_allocated_again.

Lemma initial_store_wf : state_wf initial_store.
Proof.
  split; [|split]; intros x t H; rewrite StoreImpl.lookup_empty in H; discriminate.
Qed.

(** A visible singleton binding is fresh and normalizing independently of
    whether the eigenvariable's level is permitted by the key. *)
Definition singleton_eigen (key eigen : variable) : state :=
  put key (EVar eigen) two_allocations.

Lemma singleton_eigen_fresh : forall key eigen,
    fst key < 2 -> fst eigen < 2 -> fresh_state (singleton_eigen key eigen).
Proof.
  intros key eigen K E x t L.
  change (StoreImpl.lookup x (StoreImpl.set key (EVar eigen) StoreImpl.empty) = Some t) in L.
  destruct (variable_eq_dec x key) as [->|Ne].
  - rewrite StoreImpl.lookup_set_eq in L. inversion L; subst. split; simpl; auto.
    intros i [<-|[]]; exact E.
  - rewrite StoreImpl.lookup_set_neq in L by exact Ne.
    rewrite StoreImpl.lookup_empty in L; discriminate.
Qed.

Lemma singleton_eigen_normalizes : forall key eigen,
    store_normalizes (store (singleton_eigen key eigen)).
Proof.
  intros key eigen x t L.
  change (StoreImpl.lookup x (StoreImpl.set key (EVar eigen) StoreImpl.empty) = Some t) in L.
  destruct (variable_eq_dec x key) as [->|Ne].
  - rewrite StoreImpl.lookup_set_eq in L. inversion L; subst.
    exists (EVar eigen). apply Normal_eigen.
    eapply Walk_bound; [apply StoreImpl.lookup_set_eq|constructor].
  - rewrite StoreImpl.lookup_set_neq in L by exact Ne.
    rewrite StoreImpl.lookup_empty in L; discriminate.
Qed.

Example fresh_normalizing_escape_is_not_wf :
    fresh_state (singleton_eigen (0, 0) (1, 1)) /\
    store_normalizes (store (singleton_eigen (0, 0) (1, 1))) /\
    ~ state_wf (singleton_eigen (0, 0) (1, 1)).
Proof.
  split; [apply singleton_eigen_fresh; simpl; lia|].
  split; [apply singleton_eigen_normalizes|].
  intros [_ [_ S]].
  specialize (S (0, 0) (EVar (1, 1)) (StoreImpl.lookup_set_eq _ _ _)).
  simpl in S; lia.
Qed.

(** Returning to level zero does not invalidate a level-one binding that
    was legal relative to its own level-one key. *)
Example inner_binding_survives_outer_continuation :
    leaf_wf [] closed_environment 0 GTrue (singleton_eigen (1, 1) (0, 1)) /\
    ~ scoped_term 0 (EVar (0, 1)).
Proof.
  split.
  - split.
    + split; [apply singleton_eigen_fresh; simpl; lia|].
      split; [apply singleton_eigen_normalizes|].
      apply scoped_store_cons; [|simpl; lia].
      intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate.
    + split; [constructor|]. split; [intros []|constructor].
  - simpl; lia.
Qed.

Example inner_answer_resumes_at_outer_level :
    step (Product
      (Leaf [] closed_environment 1 GTrue (singleton_eigen (1, 1) (0, 1)))
      {| cont_context := []; cont_binders := Empty_set;
         cont_env := closed_environment; cont_level := 0;
         cont_goal := GTrue |}) Tick
      (Running (Leaf [] closed_environment 0 GTrue
        (singleton_eigen (1, 1) (0, 1)))) /\
    leaf_wf [] closed_environment 0 GTrue (singleton_eigen (1, 1) (0, 1)).
Proof.
  split; [apply Step_product_answer_stop, Step_true|].
  exact (proj1 inner_binding_survives_outer_continuation).
Qed.

Print Assumptions unification_state_wf.
Print Assumptions fresh_normalizing_escape_is_not_wf.
Print Assumptions inner_answer_resumes_at_outer_level.

Example unequal_constants_have_constructive_step :
  {l : label & {next : configuration &
    step (Leaf [] closed_environment 0 (GEq (Cst 0) (Cst 1)) initial_store)
      l next}}.
Proof.
  apply tree_progress. simpl. split; [exact initial_store_wf|].
  split; [constructor|]. split; [intros []|]. simpl; auto.
Defined.

(** Local readiness does not check a product's continuation and therefore
    cannot serve as the invariant needed to build an entire trace. *)
Example local_readiness_is_not_preserved :
  exists tree next,
    tree_ready tree /\ step tree Tick (Running next) /\ ~ tree_ready next.
Proof.
  exists (Product (Leaf [] closed_environment 0 GTrue initial_store)
    {| cont_context := []; cont_binders := Empty_set;
       cont_env := closed_environment; cont_level := 0;
       cont_goal := GAtom 0 (EVar (0, 1)) |}),
    (Leaf [] closed_environment 0 (GAtom 0 (EVar (0, 1))) initial_store).
  split.
  - simpl. split; [exact initial_store_wf|].
    split; [constructor|]. split; [intros []|constructor].
  - split.
    + apply Step_product_answer_stop, Step_true.
    + simpl. intros [_ [_ [_ H]]]. destruct H as [H _].
      unfold initial_store in H; simpl in H; lia.
Qed.

Print Assumptions leaf_progress.
Print Assumptions backchain_progress.
Print Assumptions tree_progress.
Print Assumptions local_readiness_is_not_preserved.

Definition true_continuation : continuation :=
  {| cont_context := []; cont_binders := Empty_set;
     cont_env := closed_environment; cont_level := 0;
     cont_goal := GTrue |}.

Example true_left_answer_contract :
  answer_contract (Leaf [] closed_environment 0 GTrue initial_store) 0.
Proof.
  intros u s next R A. inversion R; subst.
  - inversion A; subst. split; [apply initial_store_wf|simpl; auto].
  - inversion H; subst; inversion H0.
Qed.

Example true_product_future_ready :
  future_ready
    (Product (Leaf [] closed_environment 0 GTrue initial_store) true_continuation).
Proof.
  intros u R. inversion R; subst.
  - simpl. split; [apply initial_store_wf|].
    split; [constructor|]. split; [intros []|constructor].
  - inversion H; subst; try solve [inversion H1].
    all: inversion H4; subst.
    inversion H0; subst.
    + simpl. split; [apply initial_store_wf|].
      split; [constructor|]. split; [intros []|constructor].
    + inversion H1.
Qed.

Example true_product_constructed_trace :
  executes
    (Running (Product (Leaf [] closed_environment 0 GTrue initial_store)
      true_continuation))
    (ready_trace
      (Running (Product (Leaf [] closed_environment 0 GTrue initial_store)
        true_continuation))
      true_product_future_ready).
Proof. apply ready_trace_executes. Qed.

Print Assumptions product_step_ready.
Print Assumptions ready_trace_executes.
Print Assumptions true_product_constructed_trace.
Print Assumptions back_implies_success_wf.
Print Assumptions structural_and_successor.
Print Assumptions structural_or_successor.
Print Assumptions structural_sum_step.
Print Assumptions structural_product_step.
Print Assumptions structural_step_from_atomic.
Print Assumptions structural_preservation_implies_future_ready.
Print Assumptions structural_preservation_implies_answer_contract.

Definition structural_example_goal : goal Empty_set :=
  GAnd (GExists (GEq (BVar None) (Cst 0))) (GOr GTrue GFalse).

Lemma structural_example_wf :
    leaf_wf [] closed_environment 0 structural_example_goal initial_store.
Proof.
  unfold leaf_wf, structural_example_goal; simpl.
  split; [apply initial_store_wf|].
  split; [constructor|]. split; [intros []|]. simpl; auto.
Qed.

Example structural_example_future_ready :
    future_ready (Leaf [] closed_environment 0 structural_example_goal initial_store).
Proof. apply leaf_future_ready, structural_example_wf. Qed.

Example structural_example_trace :
    executes (Running
      (Leaf [] closed_environment 0 structural_example_goal initial_store))
      (leaf_trace [] closed_environment 0 structural_example_goal initial_store
        structural_example_wf).
Proof. apply leaf_trace_executes. Qed.

Print Assumptions structural_atomic_step.
Print Assumptions structural_step.
Print Assumptions structural_future_ready.
Print Assumptions structural_answer_contract.
Print Assumptions leaf_future_ready.
Print Assumptions leaf_trace_executes.
Print Assumptions structural_example_trace.
