From Stdlib Require Import List Arith Lia Bool Wellfounded.
Import ListNotations.
Require Import Terms.
Require Export Substitution.SubstitutionWalk.

(** Full traversal follows bindings throughout a term. It has no failure
    case: a cyclic store instead has no finite derivation. *)
Inductive normal (s : substitution) : runtime_term -> runtime_term -> Prop :=
| Normal_variable : forall t x,
    walk s t (LVar x) -> normal s t (LVar x)
| Normal_eigen : forall t x,
    walk s t (EVar x) -> normal s t (EVar x)
| Normal_constant : forall t c,
    walk s t (Cst c) -> normal s t (Cst c)
| Normal_pair : forall t a b a' b',
    walk s t (Con a b) -> normal s a a' -> normal s b b' ->
    normal s t (Con a' b').

Lemma normal_deterministic : forall s t u v,
  normal s t u -> normal s t v -> u = v.
Proof.
  intros s t u v H. revert v.
  induction H; intros v Hv; inversion Hv; subst;
    match goal with
    | H1 : walk _ _ _, H2 : walk _ _ _ |- _ =>
        pose proof (walk_deterministic _ _ _ _ H1 H2) as E;
        inversion E; subst; try reflexivity; try congruence
    end.
  f_equal; eauto.
Qed.

Lemma normal_instance : forall s t u rho,
    normal s t u -> store_model rho s -> instance rho t = instance rho u.
Proof.
  intros s t u rho H; induction H; intros Hmodel.
  - eapply walk_instance; eauto.
  - eapply walk_instance; eauto.
  - eapply walk_instance; eauto.
  - transitivity (instance rho (Con a b)).
    + eapply walk_instance; eauto.
    + simpl. now rewrite IHnormal1, IHnormal2 by assumption.
Qed.

(** Termination of full dereferencing and normalization. *)
Definition normalizes (s : substitution) (t : runtime_term) : Prop :=
  exists u, normal s t u.

Lemma normal_prepend_walk : forall s t h,
    walk s t h -> forall u, normal s h u -> normal s t u.
Proof.
  intros s t h W; induction W; intros v N; try assumption.
  apply IHW in N. inversion N; subst.
  - eapply Normal_variable, Walk_bound; eauto.
  - eapply Normal_eigen, Walk_bound; eauto.
  - eapply Normal_constant, Walk_bound; eauto.
  - eapply Normal_pair; eauto using Walk_bound.
Qed.

Lemma unbound_normal_self : forall s t,
    unbound_term s t -> normal s t t.
Proof.
  intros s t; induction t as [x | x | z | c | a IA b IB]; intros U.
  - apply Normal_variable, Walk_free, U, Occurs_variable.
  - apply Normal_eigen, Walk_eigen.
  - destruct z.
  - apply Normal_constant, Walk_constant.
  - eapply Normal_pair; [constructor | apply IA | apply IB];
      intros x X; apply U; [apply Occurs_left | apply Occurs_right]; exact X.
Qed.

Lemma walk_variable_free : forall s t y,
    walk s t (LVar y) -> lookup y s = None.
Proof.
  intros s t y W; remember (LVar y) as h eqn:E.
  induction W; inversion E; subst; eauto.
Qed.

Lemma normal_bound : forall s x u v,
    lookup x s = Some u -> normal s u v -> normal s (LVar x) v.
Proof.
  intros s x u v L N; inversion N; subst;
    eauto using normal, Walk_bound.
Qed.

Lemma normalizes_walk_cons : forall x u s,
    normalizes (StoreImpl.set x u s) u -> forall t h,
    walk s t h -> normalizes (StoreImpl.set x u s) h ->
    normalizes (StoreImpl.set x u s) t.
Proof.
  intros x u s [v V] t h W; induction W; intros [z Z];
    try solve [exists z; exact Z].
  destruct (variable_eq_dec x0 x) as [E | E].
  - subst x0; exists v; eapply normal_bound; [apply lookup_cons_eq | exact V].
  - destruct (IHW (ex_intro _ z Z)) as [q Q].
    exists q; eapply normal_bound;
      [rewrite lookup_cons_neq by congruence; eauto | exact Q].
Qed.

(** A binding whose image terminates in the extended store preserves
    termination of terms that terminated before the extension. *)
Lemma normalizes_cons : forall x u s,
    normalizes (StoreImpl.set x u s) u -> forall t,
    normalizes s t -> normalizes (StoreImpl.set x u s) t.
Proof.
  intros x u s [v V] t [n N].
  induction N as [t y W | t y W | t c W | t a b a' b' W A IA B IB].
  all: assert (P := normalizes_walk_cons x u s (ex_intro _ v V) t).
  - apply P with (h := LVar y); [exact W |].
    destruct (variable_eq_dec y x) as [E | E].
    + subst y; exists v; eapply normal_bound; [apply lookup_cons_eq | exact V].
    + exists (LVar y); apply Normal_variable, Walk_free;
        rewrite lookup_cons_neq by assumption; eapply walk_variable_free; eauto.
  - apply P with (h := EVar y); [exact W |].
    exists (EVar y); constructor; constructor.
  - apply P with (h := Cst c); [exact W |].
    exists (Cst c); constructor; constructor.
  - apply P with (h := Con a b); [exact W |].
    destruct IA as [aa AA]; destruct IB as [bb BB].
    exists (Con aa bb); eapply Normal_pair; eauto using Walk_pair.
Qed.

Corollary normalizes_cons_unbound : forall x u s,
    unbound_term (StoreImpl.set x u s) u -> forall t,
    normalizes s t -> normalizes (StoreImpl.set x u s) t.
Proof.
  intros x u s U; apply normalizes_cons.
  exists u; now apply unbound_normal_self.
Qed.

(** It suffices to check the visible bindings; every unbound variable is
    already in normal form. *)
Definition store_normalizes s :=
  forall x t, lookup x s = Some t -> normalizes s (LVar x).

Lemma store_normalizes_variable : forall s,
    store_normalizes s -> forall x, normalizes s (LVar x).
Proof.
  intros s S x; destruct (lookup x s) as [t|] eqn:L.
  - now apply S with (t := t).
  - exists (LVar x); apply Normal_variable, Walk_free; exact L.
Qed.

(** Normalization of every binding extends to every finite runtime term. *)
Lemma store_normalizes_term : forall s,
    store_normalizes s -> forall t, normalizes s t.
Proof.
  intros s S t; induction t as [x|x|z|c|a [a' A] b [b' B]].
  - now apply store_normalizes_variable.
  - exists (EVar x); eapply Normal_eigen; constructor.
  - destruct z.
  - exists (Cst c); eapply Normal_constant; constructor.
  - exists (Con a' b'); eapply Normal_pair; [constructor|exact A|exact B].
Qed.

(** Accessibility follows from the inductive normalization relation, and
    provides a total normalizer without choosing a numerical bound. *)
Module Type NormalFormInterface.
  Parameter normal_form : forall (s : substitution),
    store_normalizes s -> runtime_term -> runtime_term.
  Parameter normal_form_correct : forall s S t,
    normal s t (normal_form s S t).
End NormalFormInterface.

Module NormalFormImplementation : NormalFormInterface.

Inductive normal_step (s : substitution) : runtime_term -> runtime_term -> Prop :=
| step_binding : forall x t, lookup x s = Some t -> normal_step s t (LVar x)
| step_left : forall a b, normal_step s a (Con a b)
| step_right : forall a b, normal_step s b (Con a b).

Lemma walk_accessible : forall s t h,
    walk s t h -> Acc (normal_step s) h -> Acc (normal_step s) t.
Proof.
  intros s t h W; induction W; intros A; try assumption.
  constructor; intros y Step; inversion Step; subst; try congruence.
  match goal with
  | L : lookup _ _ = Some _ |- _ => rewrite H in L; inversion L; subst
  end.
  now apply IHW.
Qed.

Lemma normal_accessible : forall s t u,
    normal s t u -> Acc (normal_step s) t.
Proof.
  intros s t u N; induction N.
  - eapply walk_accessible; [exact H|].
    constructor; intros y Step; inversion Step; subst.
    pose proof (walk_variable_free _ _ _ H); congruence.
  - eapply walk_accessible; [exact H|].
    constructor; intros y Step; inversion Step.
  - eapply walk_accessible; [exact H|].
    constructor; intros y Step; inversion Step.
  - eapply walk_accessible; [exact H|].
    constructor; intros y Step; inversion Step; subst; assumption.
Qed.

Lemma store_accessible : forall s,
    store_normalizes s -> forall t, Acc (normal_step s) t.
Proof.
  intros s S t; destruct (store_normalizes_term s S t) as [u N].
  eapply normal_accessible; exact N.
Qed.

Fixpoint normal_form_accessible (s : substitution) (t : runtime_term)
    (A : Acc (normal_step s) t) {struct A} :
    {u : runtime_term | normal s t u}.
Proof.
  destruct A as [A].
  destruct t as [x|x|z|c|a b].
  - destruct (lookup x s) as [u|] eqn:L.
    + destruct (normal_form_accessible s u (A u (step_binding s x u L)))
        as [v V].
      exists v; eapply normal_bound; eauto.
    + exists (LVar x); constructor; constructor; exact L.
  - exists (EVar x); constructor; constructor.
  - destruct z.
  - exists (Cst c); constructor; constructor.
  - destruct (normal_form_accessible s a (A a (step_left s a b))) as [u U].
    destruct (normal_form_accessible s b (A b (step_right s a b))) as [v V].
    exists (Con u v); eapply Normal_pair; [constructor|exact U|exact V].
Defined.

Definition normal_form (s : substitution) (S : store_normalizes s)
    (t : runtime_term) : runtime_term :=
  proj1_sig (normal_form_accessible s t (store_accessible s S t)).

Theorem normal_form_correct : forall s S t,
    normal s t (normal_form s S t).
Proof.
  intros; apply (proj2_sig (normal_form_accessible s t
    (store_accessible s S t))).
Qed.

End NormalFormImplementation.
Export NormalFormImplementation.

Theorem normal_iff_normal_form : forall s S t u,
    normal s t u <-> normal_form s S t = u.
Proof.
  intros s S t u; split.
  - intro H. eapply normal_deterministic; [apply normal_form_correct|exact H].
  - intro E. rewrite <- E. apply normal_form_correct.
Qed.

Definition normal_substitution (s : substitution) (S : store_normalizes s)
    (x : variable) : runtime_term := normal_form s S (LVar x).

Theorem normal_substitution_correct : forall s S x,
    normal s (LVar x) (normal_substitution s S x).
Proof. intros; apply normal_form_correct. Qed.

Theorem normal_preserves_scope : forall s t u,
    normal s t u -> scoped_store s -> forall k,
    scoped_term k t -> scoped_term k u.
Proof.
  intros s t u N; induction N; intros S k T;
    try solve [eapply walk_preserves_scope; eauto].
  pose proof (walk_preserves_scope _ _ _ H S k T) as P.
  simpl in P |- *; destruct P; split; eauto.
Qed.

(** Store normalization guarantees termination of head dereferencing, even
    for terms that are not themselves among the store's keys. *)
Lemma store_normalizes_walkable : forall s,
    store_normalizes s -> forall t, walkable s t.
Proof.
  intros s Normal t; unfold walkable.
  destruct t as [x|x|z|c|a b].
  - destruct (store_normalizes_variable s Normal x) as [u N].
    inversion N; subst; eauto.
  - eauto using Walk_eigen.
  - destruct z.
  - eauto using Walk_constant.
  - eauto using Walk_pair.
Qed.

Corollary store_normalizes_walk_bounded : forall s,
    store_normalizes s -> forall t,
    exists u, walk_bounded s t = Some u /\ walk s t u.
Proof.
  intros s Normal t.
  destruct (store_normalizes_walkable s Normal t) as [u W].
  exists u; split; [now apply walk_bounded_complete|exact W].
Qed.

Lemma normal_result_unbound : forall s t u,
    normal s t u -> unbound_term s u.
Proof.
  intros s t u N; induction N; unfold unbound_term in *.
  - intros y O; inversion O; subst; eapply walk_variable_free; eauto.
  - intros y O; inversion O.
  - intros y O; inversion O.
  - intros y O; inversion O; subst; eauto.
Qed.

Lemma normal_substitution_free : forall s sigma,
    (forall x, normal s (LVar x) (sigma x)) ->
    forall x, lookup x s = None -> sigma x = LVar x.
Proof.
  intros s sigma N x L.
  eapply normal_deterministic; [apply N|].
  constructor; constructor; exact L.
Qed.

Lemma instance_unbound_normal_substitution : forall s sigma,
    (forall x, normal s (LVar x) (sigma x)) ->
    forall t, unbound_term s t -> instance sigma t = t.
Proof.
  intros s sigma N t; induction t as [x|x|z|c|a IA b IB];
    intros U; simpl; try reflexivity.
  - apply normal_substitution_free with (s := s); auto.
    apply U, Occurs_variable.
  - destruct z.
  - f_equal.
    + apply IA; intros x O; apply U; now apply Occurs_left.
    + apply IB; intros x O; apply U; now apply Occurs_right.
Qed.

Lemma instance_normal_substitution : forall s sigma,
    (forall x, normal s (LVar x) (sigma x)) ->
    forall t u, normal s t u -> instance sigma t = u.
Proof.
  intros s sigma N t; induction t as [x|x|z|c|a IA b IB];
    intros u H; simpl.
  - eapply normal_deterministic; [apply N|exact H].
  - inversion H; subst; match goal with
      | W : walk s (EVar x) _ |- _ => inversion W; subst
      end; reflexivity.
  - destruct z.
  - inversion H; subst; match goal with
      | W : walk s (Cst c) _ |- _ => inversion W; subst
      end; reflexivity.
  - inversion H; subst; match goal with
      | W : walk s (Con a b) _ |- _ => inversion W; subst
      end; f_equal; eauto.
Qed.

(** Any total selection of normal forms models the visible store.  No scoped
    assumption is needed for this algebraic fact. *)
Lemma normal_substitution_model : forall s sigma,
    (forall x, normal s (LVar x) (sigma x)) -> store_model sigma s.
Proof.
  intros s sigma N x t L.
  assert (NormalT : normal s t (sigma x)).
  { pose proof (N x) as Nx.
    inversion Nx; subst;
      match goal with
      | W : walk s (LVar x) _ |- _ =>
          inversion W; subst; try congruence;
          match goal with
          | L' : lookup x s = Some _ |- _ =>
              rewrite L in L'; inversion L'; subst
          end
      end; eauto using normal. }
  symmetry.
  eapply instance_normal_substitution; eauto.
Qed.

(** Compatibility names for the accessibility-based normalizer. *)
Definition search_term_normal_form (s : substitution) (t : runtime_term)
    (H : store_normalizes s) : {u : runtime_term | normal s t u} :=
  exist _ (normal_form s H t) (normal_form_correct s H t).

Definition search_term_normalize (s : substitution) (t : runtime_term)
    (H : store_normalizes s) : runtime_term := normal_form s H t.

Theorem search_term_normalize_correct : forall s t H,
    normal s t (search_term_normalize s t H).
Proof. intros; apply normal_form_correct. Qed.

Definition search_store_normalize (s : substitution)
    (H : store_normalizes s) (x : variable) : runtime_term :=
  normal_substitution s H x.

Theorem search_store_normalize_correct : forall s H x,
    normal s (LVar x) (search_store_normalize s H x).
Proof. intros; apply normal_substitution_correct. Qed.
