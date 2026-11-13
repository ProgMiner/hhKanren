From Stdlib Require Import List Arith Bool Lia Sorting.Permutation
  Sorting.Sorted Sorting.Mergesort.
Import ListNotations.
Require Import Terms.

Definition variable_eqb (x y : variable) : bool :=
  Nat.eqb (fst x) (fst y) && Nat.eqb (snd x) (snd y).

Lemma variable_eqb_eq : forall x y, variable_eqb x y = true <-> x = y.
Proof.
  intros [a b] [c d]. unfold variable_eqb; simpl.
  rewrite andb_true_iff, !Nat.eqb_eq. split.
  - intros [-> ->]. reflexivity.
  - intro H. inversion H. auto.
Qed.

Lemma variable_eqb_neq : forall x y, variable_eqb x y = false <-> x <> y.
Proof.
  intros x y. rewrite <- variable_eqb_eq.
  destruct (variable_eqb x y); split; congruence.
Qed.

Module Type STORE.
  Parameter t : Type.
  Parameter empty : t.
  Parameter set : variable -> runtime_term -> t -> t.
  Parameter lookup : variable -> t -> option runtime_term.
  Parameter keys : t -> list variable.
  Parameter lookup_empty : forall x, lookup x empty = None.
  Parameter lookup_set_eq : forall x u s, lookup x (set x u s) = Some u.
  Parameter lookup_set_neq : forall x y u s,
      x <> y -> lookup x (set y u s) = lookup x s.
  Parameter keys_spec : forall x s, In x (keys s) <->
      exists u, lookup x s = Some u.
  Parameter keys_nodup : forall s, NoDup (keys s).
  Parameter keys_ext_permutation : forall s s',
      (forall x, lookup x s = lookup x s') -> Permutation (keys s) (keys s').
  Parameter keys_ext_eq : forall s s',
      (forall x, lookup x s = lookup x s') -> keys s = keys s'.
End STORE.

Module VariableOrder.
  Definition t := variable.
  Definition leb (x y : t) : bool :=
    Nat.ltb (fst x) (fst y) ||
      (Nat.eqb (fst x) (fst y) && Nat.leb (snd x) (snd y)).

  Lemma leb_spec : forall x y, leb x y = true <->
      fst x < fst y \/ fst x = fst y /\ snd x <= snd y.
  Proof.
    intros; unfold leb. rewrite orb_true_iff, andb_true_iff,
      Nat.ltb_lt, Nat.eqb_eq, Nat.leb_le. reflexivity.
  Qed.

  Lemma leb_total : forall x y, leb x y = true \/ leb y x = true.
  Proof.
    intros [a b] [c d]; rewrite !leb_spec; simpl; lia.
  Qed.

  Lemma leb_trans : forall x y z,
      leb x y = true -> leb y z = true -> leb x z = true.
  Proof.
    intros [a b] [c d] [e f]; rewrite !leb_spec; simpl; lia.
  Qed.

  Lemma leb_antisym : forall x y,
      leb x y = true -> leb y x = true -> x = y.
  Proof.
    intros [a b] [c d]; rewrite !leb_spec; simpl; intros; f_equal; lia.
  Qed.
End VariableOrder.

Module VariableSort := Mergesort.Sort VariableOrder.

(** Sorted permutations are identical for an antisymmetric order. *)
Lemma variable_sorted_permutation_eq : forall l l',
    StronglySorted (fun x y => VariableOrder.leb x y = true) l ->
    StronglySorted (fun x y => VariableOrder.leb x y = true) l' ->
    Permutation l l' -> l = l'.
Proof.
  intros l l' S; revert l'.
  induction S as [|x xs S IH All]; intros l' S' P.
  - symmetry; now apply Permutation_nil.
  - destruct l' as [|y ys]; [symmetry in P; apply Permutation_nil in P;
      discriminate |].
    inversion S' as [|? ? Sy Ay]; subst.
    assert (x = y) as E.
    { apply VariableOrder.leb_antisym.
      - assert (In y (x :: xs)) as H by
          (eapply Permutation_in; [symmetry; exact P | left; reflexivity]).
        destruct H as [H | H].
        + subst; apply VariableOrder.leb_spec; right; split; [reflexivity | lia].
        + apply Forall_forall with (x := y) in All; assumption.
      - assert (In x (y :: ys)) as H by
          (eapply Permutation_in; [exact P | left; reflexivity]).
        destruct H as [H | H].
        + subst; apply VariableOrder.leb_spec; right; split; [reflexivity | lia].
        + apply Forall_forall with (x := x) in Ay; assumption. }
    subst y. f_equal. apply IH; [exact Sy | now apply Permutation_cons_inv in P].
Qed.

(** Sealing hides the representation from kernel reduction. Extraction still
    retains the executable implementations of these operations. *)
Module StoreImpl : STORE.
  Definition t := list (variable * runtime_term).
  Definition empty : t := [].
  Definition set (x : variable) (u : runtime_term) (s : t) : t :=
    (x, u) :: s.
  Fixpoint lookup (x : variable) (s : t) : option runtime_term :=
    match s with
    | [] => None
    | (y, u) :: rest => if variable_eqb x y then Some u else lookup x rest
    end.
  (** Sort distinct keys so their order does not reflect insertion history. *)
  Definition keys (s : t) : list variable :=
    VariableSort.sort (nodup variable_eq_dec (map fst s)).
  Lemma lookup_empty : forall x, lookup x empty = None.
  Proof. reflexivity. Qed.
  Lemma lookup_set_eq : forall x u s, lookup x (set x u s) = Some u.
  Proof. intros; simpl; now rewrite (proj2 (variable_eqb_eq x x) eq_refl). Qed.
  Lemma lookup_set_neq : forall x y u s,
      x <> y -> lookup x (set y u s) = lookup x s.
  Proof. intros; simpl; now rewrite (proj2 (variable_eqb_neq x y) H). Qed.
  Lemma keys_spec : forall x s, In x (keys s) <->
      exists u, lookup x s = Some u.
  Proof.
    intros x s; unfold keys.
    assert (P : forall l, In x (VariableSort.sort l) <-> In x l).
    { intro l; split; intro H; eapply Permutation_in; [|exact H| |exact H];
        [symmetry |]; apply VariableSort.Permuted_sort. }
    rewrite P, nodup_In.
    induction s as [|[y u] s IH]; simpl.
    - split; [contradiction|intros [v H]; discriminate].
    - destruct (variable_eqb x y) eqn:E.
      + apply variable_eqb_eq in E; subst y. split; eauto.
      + apply variable_eqb_neq in E. rewrite <- IH. intuition congruence.
  Qed.
  Lemma keys_nodup : forall s, NoDup (keys s).
  Proof.
    intros s; unfold keys. eapply Permutation_NoDup;
      [apply VariableSort.Permuted_sort | apply NoDup_nodup].
  Qed.
  Lemma keys_ext_permutation : forall s s',
      (forall x, lookup x s = lookup x s') -> Permutation (keys s) (keys s').
  Proof.
    intros s s' H. apply NoDup_Permutation; try apply keys_nodup.
    intro x; rewrite !keys_spec, H; reflexivity.
  Qed.
  Lemma keys_ext_eq : forall s s',
      (forall x, lookup x s = lookup x s') -> keys s = keys s'.
  Proof.
    intros s s' H. apply variable_sorted_permutation_eq.
    - apply VariableSort.StronglySorted_sort.
      intros x y z; exact (VariableOrder.leb_trans x y z).
    - apply VariableSort.StronglySorted_sort.
      intros x y z; exact (VariableOrder.leb_trans x y z).
    - now apply keys_ext_permutation.
  Qed.
End StoreImpl.
