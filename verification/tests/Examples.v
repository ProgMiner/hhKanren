From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Substitution.SubstitutionNormal Substitution.SubstitutionLower
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness tests.SubstitutionWalkSelfLoop.

Example cyclic_store_has_no_walk : forall x u,
    ~ walk (StoreImpl.set x (LVar x) StoreImpl.empty) (LVar x) u.
Proof. intros; apply walk_self_loop_no_result, StoreImpl.lookup_set_eq. Qed.

(** A shadowed conflicting equation does not constrain the visible model. *)
Example shadowed_binding_has_visible_model :
  let s := StoreImpl.set (0, 0) (Cst 0)
    (StoreImpl.set (0, 0) (Cst 1) StoreImpl.empty) in
  store_normalizes s /\
  exists rho, store_model rho s /\
    rho (0, 0) = Cst 0 /\ rho (0, 0) <> Cst 1.
Proof.
  cbn zeta.
  split.
  - intros x t L; exists (Cst 0).
    destruct (variable_eq_dec x (0, 0)) as [E|E].
    2: { rewrite !StoreImpl.lookup_set_neq, StoreImpl.lookup_empty in L by exact E;
         discriminate. }
    subst x.
    eapply Normal_constant, Walk_bound; [apply StoreImpl.lookup_set_eq|constructor].
  - exists (fun _ => Cst 0).
    split.
    + intros x t H.
      destruct (variable_eq_dec x (0, 0)) as [E|E].
      * subst x; rewrite StoreImpl.lookup_set_eq in H; inversion H; reflexivity.
      * rewrite !StoreImpl.lookup_set_neq, StoreImpl.lookup_empty in H by exact E;
          discriminate.
    + split; [reflexivity | discriminate].
Qed.

(** Rigid mismatch has a finite failure derivation. *)
Example unify_constants_fail : forall s,
    unify [(Cst 0, Cst 1)] s None.
Proof.
  intro s. split.
  - constructor; [split; eexists; constructor; constructor|constructor].
  - eapply Unify_walk; [constructor|constructor|].
    apply Unify_clash, Clash_constants. discriminate.
Qed.

(** A cyclic input has no finite result, neither success nor failure. *)
Example unify_cycle_no_result : forall r,
    let x := (0, 0) in
    let s := {| store := StoreImpl.set x (LVar x) StoreImpl.empty; next_id := 1 |} in
    ~ unify [(LVar x, Cst 0)] s r.
Proof.
  intro r. cbn zeta. intro H.
  destruct H as [NW UW].
  inversion NW as [|ab rest [N _] Tail]; subst.
  destruct N as [u N]. inversion N; subst.
  all: eapply walk_self_loop_no_result; [apply StoreImpl.lookup_set_eq|eassumption].
Qed.

(** Normalization alone does not enforce universe levels. *)
Example normalizing_store_not_scoped_model :
    let s := StoreImpl.set (0, 0) (EVar (0, 1)) StoreImpl.empty in
    store_normalizes s /\
    ~ exists rho, scoped_instance rho /\ store_model rho s.
Proof.
  cbn zeta; split.
  - intros x t E.
    destruct (variable_eq_dec x (0, 0)) as [Ex|Ex].
    2: { rewrite StoreImpl.lookup_set_neq, StoreImpl.lookup_empty in E by exact Ex; discriminate. }
    subst x; rewrite StoreImpl.lookup_set_eq in E; inversion E; subst.
    exists (EVar (0, 1)). eapply Normal_eigen, Walk_bound.
    + apply StoreImpl.lookup_set_eq.
    + constructor.
  - intros [rho [S M]].
    specialize (M (0, 0) (EVar (0, 1)) (StoreImpl.lookup_set_eq _ _ _)).
    specialize (S (0, 0)). rewrite M in S. simpl in S. lia.
Qed.

(** A binding and its nested free variable have the expected normal form. *)
Definition example_store : StoreImpl.t :=
  StoreImpl.set (0, 0) (Con (Cst 4) (LVar (1, 0))) StoreImpl.empty.

Example example_computes :
    normal example_store (LVar (0, 0)) (Con (Cst 4) (LVar (1, 0))).
Proof.
  eapply Normal_pair with (a := Cst 4) (b := LVar (1, 0)).
  - eapply Walk_bound with (t := Con (Cst 4) (LVar (1, 0))).
    + apply StoreImpl.lookup_set_eq.
    + constructor.
  - constructor; constructor.
  - constructor; constructor. unfold example_store.
    rewrite StoreImpl.lookup_set_neq by discriminate. apply StoreImpl.lookup_empty.
Qed.

Example example_normal_form : forall S : store_normalizes example_store,
    normal_form example_store S (LVar (0, 0)) =
      Con (Cst 4) (LVar (1, 0)).
Proof.
  intros S; eapply normal_deterministic.
  - apply normal_form_correct.
  - apply example_computes.
Qed.

(** Success alone cannot guarantee normalization of every old variable:
    the empty worklist does not inspect an unrelated cyclic input store. *)
Lemma walk_not_self_binding : forall s t u,
    walk s t u -> forall x, t = LVar x ->
    StoreImpl.lookup x s <> Some (LVar x).
Proof.
  intros s t u W; induction W; intros y E L; inversion E; subst;
    try discriminate; try congruence.
  assert (t = LVar y) by congruence; subst t.
  eapply IHW; eauto.
Qed.

Example successful_unify_with_non_normalizing_old_variable :
  exists s x, fresh_state s /\ fst x < next_id s /\
    unify [] s (Some s) /\
    forall u, ~ normal (store s) (LVar x) u.
Proof.
  exists {| store := StoreImpl.set (0,0) (LVar (0,0)) StoreImpl.empty;
            next_id := 1 |}, (0,0).
  split.
  - intros x t E; simpl in E.
    destruct (variable_eq_dec x (0, 0)) as [Ex|Ex].
    2: { rewrite StoreImpl.lookup_set_neq, StoreImpl.lookup_empty in E by exact Ex; discriminate. }
    subst x; rewrite StoreImpl.lookup_set_eq in E; inversion E; subst; simpl; split; [lia|].
    intros i [Ei|[]]; subst; simpl in *; lia.
  - split; [simpl; lia|]. split.
    + constructor; constructor.
    + intros u H; inversion H; subst;
        match goal with
        | W : walk _ (LVar _) _ |- _ =>
            eapply (walk_not_self_binding _ _ _ W (0,0) eq_refl);
            apply StoreImpl.lookup_set_eq
        end.
Qed.
