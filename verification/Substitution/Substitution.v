From Stdlib Require Import List Arith Bool Lia Sorting.Permutation
  Sorting.Sorted Sorting.Mergesort.
Import ListNotations.
Require Import Terms.

Require Export Store.

(** Compatibility aliases for the original substitution interface. *)
Definition variable_eqb := Store.variable_eqb.
Definition variable_eqb_eq := Store.variable_eqb_eq.
Definition variable_eqb_neq := Store.variable_eqb_neq.
Module Type STORE := Store.STORE.
Module VariableOrder := Store.VariableOrder.
Module VariableSort := Store.VariableSort.
Definition variable_sorted_permutation_eq := Store.variable_sorted_permutation_eq.
Module StoreImpl := Store.StoreImpl.

Definition substitution := StoreImpl.t.
Definition empty := StoreImpl.empty.
Definition set := StoreImpl.set.
Definition lookup := StoreImpl.lookup.
Definition keys := StoreImpl.keys.

Lemma lookup_empty : forall x, lookup x empty = None.
Proof. exact StoreImpl.lookup_empty. Qed.

Lemma lookup_set_eq : forall x u s, lookup x (set x u s) = Some u.
Proof. exact StoreImpl.lookup_set_eq. Qed.

Lemma lookup_set_neq : forall x y u s,
    x <> y -> lookup x (set y u s) = lookup x s.
Proof. exact StoreImpl.lookup_set_neq. Qed.

Lemma keys_spec : forall x s, In x (keys s) <->
    exists u, lookup x s = Some u.
Proof. exact StoreImpl.keys_spec. Qed.

Lemma keys_nodup : forall s, NoDup (keys s).
Proof. exact StoreImpl.keys_nodup. Qed.

Lemma keys_ext_permutation : forall s s',
    (forall x, lookup x s = lookup x s') -> Permutation (keys s) (keys s').
Proof. exact StoreImpl.keys_ext_permutation. Qed.

Lemma keys_ext_eq : forall s s',
    (forall x, lookup x s = lookup x s') -> keys s = keys s'.
Proof. exact StoreImpl.keys_ext_eq. Qed.

(** [next_id] must be fresh for the input terms and the visible store bindings;
    callers must maintain this allocator invariant. Levels are the second
    components of variables, as in verification-var2. *)
Record state : Type := {
  store : substitution;
  next_id : nat
}.

Definition put (x : variable) (t : runtime_term) (s : state) : state :=
  {| store := StoreImpl.set x t (store s); next_id := next_id s |}.

Definition fresh (level : nat) (s : state) : runtime_term * state :=
  (LVar (next_id s, level),
   {| store := store s; next_id := S (next_id s) |}).

Lemma lookup_cons_eq : forall x t s, lookup x (StoreImpl.set x t s) = Some t.
Proof. exact StoreImpl.lookup_set_eq. Qed.

Lemma lookup_cons_neq : forall x y t s,
  x <> y -> lookup x (StoreImpl.set y t s) = lookup x s.
Proof. exact StoreImpl.lookup_set_neq. Qed.

(** A model satisfies precisely the equations selected by [lookup]. *)
Definition store_model (rho : variable -> runtime_term)
    (s : substitution) : Prop :=
  forall x t, lookup x s = Some t -> rho x = instance rho t.

Definition store_below n (s : substitution) :=
  forall x t, lookup x s = Some t -> fst x < n /\ ids_below n t.
Definition fresh_state s := store_below (next_id s) (store s).
Definition same_below n (rho sigma : variable -> runtime_term) :=
  forall x, fst x < n -> rho x = sigma x.

Lemma instance_same_below : forall n rho sigma t,
    ids_below n t -> same_below n rho sigma ->
    instance rho t = instance sigma t.
Proof.
  intros n rho sigma t; induction t as [x|x|x|c|a IH1 b IH2];
    intros B A; simpl; try reflexivity.
  - apply A, B; simpl; auto.
  - apply ids_below_pair in B as [Ba Bb]; f_equal; auto.
Qed.

Lemma store_model_transport : forall n rho sigma s,
    store_below n s -> same_below n rho sigma -> store_model rho s ->
    store_model sigma s.
Proof.
  intros n rho sigma s B A M x t I.
  destruct (B x t I) as [X T].
  rewrite <- (A x X), <- (instance_same_below n rho sigma t T A).
  now apply M.
Qed.

Lemma lookup_above_bound : forall n s x,
    store_below n s -> n <= fst x -> lookup x s = None.
Proof.
  intros n s x B X; destruct (lookup x s) as [u|] eqn:L; auto.
  destruct (B _ _ L); lia.
Qed.

Definition lookup_extends (s out : substitution) : Prop :=
  forall x t, lookup x s = Some t -> lookup x out = Some t.

Lemma lookup_extends_trans : forall s mid out,
    lookup_extends s mid -> lookup_extends mid out -> lookup_extends s out.
Proof. unfold lookup_extends; eauto. Qed.

Lemma lookup_extends_cons : forall x t s,
    lookup x s = None -> lookup_extends s (StoreImpl.set x t s).
Proof.
  intros x t s Fresh y u L.
  destruct (variable_eq_dec y x) as [E | E].
  - subst; congruence.
  - now rewrite lookup_cons_neq.
Qed.

Lemma lookup_extends_put : forall x t s,
    lookup x (store s) = None ->
    lookup_extends (store s) (store (put x t s)).
Proof. intros; now apply lookup_extends_cons. Qed.

Lemma store_model_restrict : forall rho s out,
    lookup_extends s out -> store_model rho out -> store_model rho s.
Proof. unfold lookup_extends, store_model; eauto. Qed.

Lemma store_model_cons : forall rho x t s,
    lookup x s = None ->
    store_model rho (StoreImpl.set x t s) <->
    rho x = instance rho t /\ store_model rho s.
Proof.
  intros rho x t s Fresh; split.
  - intro H; split.
    + apply H, lookup_cons_eq.
    + eapply store_model_restrict; eauto using lookup_extends_cons.
  - intros [H M] y u L.
    destruct (variable_eq_dec y x) as [E | E].
    + subst y. rewrite lookup_cons_eq in L. inversion L; subst; exact H.
    + rewrite lookup_cons_neq in L by exact E. now apply M.
Qed.

Lemma store_model_put : forall rho x t s,
    lookup x (store s) = None ->
    store_model rho (store (put x t s)) <->
    rho x = instance rho t /\ store_model rho (store s).
Proof. intros; now apply store_model_cons. Qed.

(** Every visible binding respects its key's level. *)
Definition scoped_store (s : substitution) : Prop :=
  forall x t, lookup x s = Some t -> scoped_term (snd x) t.

Lemma scoped_store_cons : forall s x t,
    scoped_store s -> scoped_term (snd x) t -> scoped_store (StoreImpl.set x t s).
Proof.
  intros s x t S T y u L.
  destruct (variable_eq_dec y x) as [E | E].
  - subst y. rewrite lookup_cons_eq in L. inversion L; subst; exact T.
  - rewrite lookup_cons_neq in L by exact E. now apply S.
Qed.

Definition unbound_term (s : substitution) (t : runtime_term) : Prop :=
  forall x, occurs x t -> lookup x s = None.
