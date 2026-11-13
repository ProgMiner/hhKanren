From Stdlib Require Import List Arith Bool Lia Sorting.Permutation
  Sorting.Sorted Sorting.Mergesort.
Import ListNotations.
Require Import Terms.
Require Export Substitution.Substitution.

(** Dereferencing may have no finite derivation, for example for a cyclic
    store. Such absence of an answer is not a unification failure. *)
Inductive walk (s : substitution) : runtime_term -> runtime_term -> Prop :=
| Walk_free : forall x,
    lookup x s = None -> walk s (LVar x) (LVar x)
| Walk_bound : forall x t u,
    lookup x s = Some t -> walk s t u -> walk s (LVar x) u
| Walk_eigen : forall x, walk s (EVar x) (EVar x)
| Walk_constant : forall c, walk s (Cst c) (Cst c)
| Walk_pair : forall a b, walk s (Con a b) (Con a b).

Definition walkable (s : substitution) (t : runtime_term) : Prop :=
  exists u, walk s t u.

Lemma walk_ids_below : forall s t u n,
    walk s t u -> store_below n s -> ids_below n t -> ids_below n u.
Proof.
  intros s t u n W; induction W; intros B T; try assumption.
  apply IHW; auto. apply (proj2 (B _ _ H)).
Qed.

Lemma walk_head_stable : forall s t u,
    walk s t u -> walk s u u.
Proof.
  intros s t u W; induction W; try assumption; constructor; assumption.
Qed.

Lemma walk_deterministic : forall s t u v,
  walk s t u -> walk s t v -> u = v.
Proof.
  intros s t u v H. revert v.
  induction H; intros v Hv; inversion Hv; subst; try reflexivity;
    try congruence.
  match goal with
  | H1 : lookup _ _ = Some _, H2 : lookup _ _ = Some _ |- _ =>
      rewrite H1 in H2; inversion H2; subst; eauto
  end.
Qed.

Lemma walk_instance : forall s t u rho,
    walk s t u -> store_model rho s -> instance rho t = instance rho u.
Proof.
  intros s t u rho H; induction H; intros Hmodel; simpl; try reflexivity.
  transitivity (instance rho t).
  - now apply Hmodel.
  - now apply IHwalk.
Qed.

Lemma walk_preserves_scope : forall s t u,
    walk s t u -> scoped_store s -> forall k,
    scoped_term k t -> scoped_term k u.
Proof.
  intros s t u W; induction W; intros S k T; try exact T.
  apply IHW; [exact S|].
  eapply scoped_term_mono; [exact T|].
  now apply S with (x := x).
Qed.

Module Type WALK_API.
  Parameter walk_bounded : substitution -> runtime_term -> option runtime_term.
  Parameter walk_bounded_sound : forall s t u,
    walk_bounded s t = Some u -> walk s t u.
  Parameter walk_bounded_complete : forall s t u,
    walk s t u -> walk_bounded s t = Some u.
End WALK_API.

Module WalkImplementation : WALK_API.

(** [None] means that no finite walk was found, not unification failure. *)
Fixpoint walk_steps (fuel : nat) (s : substitution) (t : runtime_term)
    : option runtime_term :=
  match fuel with
  | O => None
  | S fuel' =>
      match t with
      | LVar x =>
          match lookup x s with
          | None => Some t
          | Some t' => walk_steps fuel' s t'
          end
      | EVar _ | Cst _ | Con _ _ => Some t
      | BVar x => match x with end
      end
  end.

Definition walk_bounded (s : substitution) (t : runtime_term)
    : option runtime_term :=
  walk_steps (S (length (keys s))) s t.

Theorem walk_steps_sound : forall fuel s t u,
    walk_steps fuel s t = Some u -> walk s t u.
Proof.
  induction fuel as [|fuel IH]; intros s t u H; [discriminate|].
  destruct t as [x|x|x|c|a b]; simpl in H.
  - destruct (lookup x s) as [v|] eqn:E.
    + eapply Walk_bound; [exact E|]. now apply IH.
    + inversion H; subst. now apply Walk_free.
  - inversion H; subst. constructor.
  - destruct x.
  - inversion H; subst. constructor.
  - inversion H; subst. constructor.
Qed.

Theorem walk_steps_complete : forall s t u,
    walk s t u -> exists fuel, walk_steps fuel s t = Some u.
Proof.
  intros s t u W; induction W.
  - exists 1; simpl; now rewrite H.
  - destruct IHW as [fuel F]. exists (S fuel); simpl; now rewrite H.
  - exists 1; reflexivity.
  - exists 1; reflexivity.
  - exists 1; reflexivity.
Qed.

Lemma walk_steps_more : forall fuel s t u,
    walk_steps fuel s t = Some u -> forall extra,
    walk_steps (fuel + extra) s t = Some u.
Proof.
  induction fuel as [|fuel IH]; intros s t u H extra; [discriminate|].
  destruct t as [x|x|x|c|a b]; simpl in *.
  - destruct (lookup x s) as [v|] eqn:E; [now apply IH|exact H].
  - exact H.
  - destruct x.
  - exact H.
  - exact H.
Qed.

Theorem walk_steps_spec : forall s t u,
    walk s t u <-> exists fuel, walk_steps fuel s t = Some u.
Proof.
  split; [apply walk_steps_complete|].
  intros [fuel H]; eapply walk_steps_sound; eauto.
Qed.

Theorem walk_bounded_sound : forall s t u,
    walk_bounded s t = Some u -> walk s t u.
Proof. unfold walk_bounded; eauto using walk_steps_sound. Qed.

(** The list records precisely the bound variables traversed by the walk.
    Its length plus one is the least successful budget. *)
Lemma walk_trace : forall s t u, walk s t u ->
    exists xs, NoDup xs /\
      (forall x, In x xs -> In x (keys s)) /\
      walk_steps (S (length xs)) s t = Some u /\
      walk_steps (length xs) s t = None /\
      (forall x, In x xs -> exists n, n <= S (length xs) /\
        walk_steps n s (LVar x) = Some u).
Proof.
  intros s t u W; induction W.
  - exists []; simpl. rewrite H.
    repeat split; try reflexivity; try constructor; intros; contradiction.
  - destruct IHW as [xs [ND [Keys [Success [Failure Members]]]]].
    assert (Fresh : ~ In x xs).
    { intro InX. destruct (Members x InX) as [n [Bound Result]].
      assert (AtBound : walk_steps (S (length xs)) s (LVar x) = Some u).
      { replace (S (length xs)) with (n + (S (length xs) - n)) by lia.
        now apply walk_steps_more. }
      simpl in AtBound. rewrite H, Failure in AtBound. discriminate. }
    exists (x :: xs). simpl. repeat split.
    + constructor; assumption.
    + intros y [E|InY]; [subst; apply keys_spec; eauto|now apply Keys].
    + rewrite H. exact Success.
    + rewrite H. exact Failure.
    + intros y [E|InY].
      * subst y. exists (S (S (length xs))); split; [lia|].
        simpl. rewrite H. exact Success.
      * destruct (Members y InY) as [n [Bound Result]].
        exists n; split; [lia|exact Result].
  - exists []; simpl. repeat split; try reflexivity; try constructor;
      intros; contradiction.
  - exists []; simpl. repeat split; try reflexivity; try constructor;
      intros; contradiction.
  - exists []; simpl. repeat split; try reflexivity; try constructor;
      intros; contradiction.
Qed.

Theorem walk_bounded_complete : forall s t u,
    walk s t u -> walk_bounded s t = Some u.
Proof.
  intros s t u W.
  destruct (walk_trace s t u W) as [xs [ND [Keys [Success _]]]].
  assert (Bound : length xs <= length (keys s)).
  { apply NoDup_incl_length; assumption. }
  unfold walk_bounded.
  replace (S (length (keys s))) with
    (S (length xs) + (length (keys s) - length xs)) by lia.
  now apply walk_steps_more.
Qed.

End WalkImplementation.
Export WalkImplementation.

Corollary walk_bounded_spec : forall s t u,
    walk_bounded s t = Some u <-> walk s t u.
Proof.
  split; [apply walk_bounded_sound|apply walk_bounded_complete].
Qed.

Corollary walk_bounded_none : forall s t,
    walk_bounded s t = None <-> ~ walkable s t.
Proof.
  intros s t; split.
  - intros N [u W]. apply walk_bounded_complete in W. congruence.
  - intros N. destruct (walk_bounded s t) as [u|] eqn:W; auto.
    exfalso; apply N. exists u. now apply walk_bounded_sound.
Qed.

(** The bounded computation supplies the witness; walkability only rules out
    its [None] branch, without eliminating an existential proof into [Type]. *)
Definition walk_certificate (s : substitution) (t : runtime_term)
    (W : walkable s t) : {u : runtime_term | walk s t u}.
Proof.
  destruct (walk_bounded s t) as [u|] eqn:Result.
  - exists u. now apply walk_bounded_spec.
  - exfalso. destruct W as [u H].
    apply walk_bounded_complete in H. congruence.
Defined.

Definition walk_total (s : substitution) (t : runtime_term)
    (W : walkable s t) : runtime_term :=
  proj1_sig (walk_certificate s t W).

Theorem walk_total_spec : forall s t W,
    walk s t (walk_total s t W).
Proof. intros; apply (proj2_sig (walk_certificate s t W)). Qed.

Theorem walk_total_bounded : forall s t W,
    walk_bounded s t = Some (walk_total s t W).
Proof. intros; apply walk_bounded_spec, walk_total_spec. Qed.

Theorem walk_total_unique : forall s t W u,
    walk s t u -> walk_total s t W = u.
Proof. intros; eapply walk_deterministic; eauto using walk_total_spec. Qed.

(** A self-loop cannot have a finite relational walk derivation. *)
Theorem walk_self_loop_no_result : forall s x,
    lookup x s = Some (LVar x) -> forall u, ~ walk s (LVar x) u.
Proof.
  intros s x L u W.
  remember (LVar x) as t eqn:E.
  induction W; inversion E; subst; try congruence.
  apply IHW; congruence.
Qed.


