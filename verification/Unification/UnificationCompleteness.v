From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Substitution.SubstitutionWalk Unification.Unification
  Unification.UnificationSoundness.

(** A rigid clash cannot be repaired by any simultaneous instance. *)
Lemma clash_instance_neq : forall a b rho,
    clash a b -> instance rho a <> instance rho b.
Proof.
  intros a b rho H; inversion H; subst; simpl; congruence.
Qed.

Definition lower_failure_small (x : variable) (t : runtime_term) (s : state)
    (result : option (runtime_term * state)) : Prop :=
  match result with
  | Some _ => True
  | None => forall rho, fresh_state s -> fst x < next_id s ->
      ids_below (next_id s) t -> store_model rho (store s) ->
      scoped_instance rho -> scoped_term (snd x) (instance rho t) ->
      term_size (instance rho t) < term_size (rho x) -> False
  end.

Lemma lower_failure_smaller : forall x,
    (forall t s result, lower x t s result ->
       lower_failure_small x t s result) /\
    (forall t s result, lower_head x t s result ->
       lower_failure_small x t s result).
Proof.
  intro x; apply lower_mutind; unfold lower_failure_small; simpl.
  - intros t s u result W H IH; destruct result as [[v out]|]; simpl in *; auto.
    intros rho FS X T M SC S Z.
    pose proof (walk_ids_below _ _ _ _ W FS T) as U.
    pose proof (walk_instance _ _ _ _ W M) as E.
    eapply IH; eauto; now rewrite <- E.
  - intros s rho FS X T M SC S Z; simpl in Z; lia.
  - auto.
  - auto.
  - auto.
  - intros y s L rho FS X T M SC S Z; simpl in S; lia.
  - auto.
  - intros a b s LA IH rho FS X T M SC S Z.
    apply ids_below_pair in T as [TA TB]; simpl in S; destruct S as [SA SB].
    simpl in Z; pose proof (term_size_positive (instance rho b));
      eapply IH; eauto; lia.
  - intros a b s a' s' LA IHA LB IHB rho FS X T M SC S Z.
    apply ids_below_pair in T as [TA TB]; simpl in S; destruct S as [SA SB].
    destruct (proj1 (lower_extension_mutual x) _ _ _ LA rho FS TA M SC SA)
      as [q [FQ [NQ [AQ [EQ [MQ [SQ QA]]]]]]].
    assert (EB : instance rho b = instance q b) by
      (exact (instance_same_below (next_id s) rho q b TB EQ)).
    assert (EX : rho x = q x) by (apply EQ; exact X).
    eapply IHB; eauto.
    + lia.
    + eapply ids_below_mono; eauto.
    + now rewrite <- EB.
    + simpl in Z; pose proof (term_size_positive (instance rho a));
        rewrite <- EB, <- EX; lia.
  - auto.
Qed.

(** The root exclusion is needed because [lower x (LVar x)] fails, while
    the reflexive equation is solved before lowering by the unifier. *)
Lemma lower_failure_no_solution : forall x t s rho,
    lower x t s None -> fresh_state s -> fst x < next_id s ->
    ids_below (next_id s) t -> store_model rho (store s) ->
    scoped_instance rho -> ~ walk (store s) t (LVar x) ->
    rho x <> instance rho t.
Proof.
  intros x t s rho L FS X T M SC ROOT E.
  inversion L as [t0 s0 u result W LH]; subst.
  pose proof (walk_ids_below _ _ _ _ W FS T) as U.
  pose proof (walk_instance _ _ _ _ W M) as EW.
  rewrite EW in E.
  assert (S : scoped_term (snd x) (instance rho u)) by
    (rewrite <- E; apply SC).
  inversion LH; subst.
  - apply ROOT; exact W.
  - simpl in S; lia.
  - apply ids_below_pair in U as [UA UB]; simpl in S; destruct S as [SA SB].
    pose proof (proj1 (lower_failure_smaller x) a s None H) as F.
    cbn [lower_failure_small] in F; eapply F; eauto.
    simpl in E; rewrite E; simpl.
    pose proof (term_size_positive (instance rho b)); lia.
  - apply ids_below_pair in U as [UA UB]; simpl in S; destruct S as [SA SB].
    pose proof (proj1 (lower_extension_mutual x) _ _ _ H) as EXT.
    cbn [lower_extension_property] in EXT.
    destruct (EXT rho FS UA M SC SA)
      as [q [FQ [NQ [AQ [EQ [MQ [SQ QA]]]]]]].
    assert (EB : instance rho b = instance q b) by
      (exact (instance_same_below (next_id s) rho q b UB EQ)).
    assert (EX : rho x = q x) by (apply EQ; exact X).
    pose proof (proj1 (lower_failure_smaller x) b s' None H0) as F.
    cbn [lower_failure_small] in F; eapply F with (rho := q); eauto.
    + lia.
    + eapply ids_below_mono; eauto.
    + now rewrite <- EB.
    + rewrite <- EB, <- EX, E; simpl.
      pose proof (term_size_positive (instance rho a)); lia.
Qed.

Definition work_failure (work : list equation) (s : state)
    (result : option state) : Prop :=
  match result with
  | Some _ => True
  | None => forall rho, fresh_state s -> equations_below (next_id s) work ->
      store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work -> False
  end.

Definition heads_failure (a b : runtime_term) (todo : list equation)
    (s : state) (result : option state) : Prop :=
  match result with
  | Some _ => True
  | None => forall rho, fresh_state s -> ids_below (next_id s) a ->
      ids_below (next_id s) b -> equations_below (next_id s) todo ->
      store_model rho (store s) -> scoped_instance rho ->
      instance rho a = instance rho b -> equations_model rho todo ->
      walk (store s) a a -> walk (store s) b b -> False
  end.

Lemma unify_failure_complete :
    (forall work s result, unify_work work s result ->
       work_failure work s result) /\
    (forall a b todo s result, unify_heads a b todo s result ->
       heads_failure a b todo s result).
Proof.
  apply unify_mutind; unfold work_failure, heads_failure; simpl.
  - auto.
  - intros a b todo s a' b' result WA WB H IH.
    destruct result as [out|]; simpl in *; auto.
    intros rho FS B M SC EM.
    inversion B as [|ab rest [BA BB] BT]; subst; simpl in *.
    inversion EM as [|ab rest E MT]; subst; simpl in *.
    eapply IH; eauto using walk_ids_below, walk_head_stable.
    rewrite <- (walk_instance _ _ _ _ WA M),
      <- (walk_instance _ _ _ _ WB M); exact E.
  - intros t todo s result H IH; destruct result; simpl in *; auto.
    intros rho FS A B BT M SC E EM WA WB; eapply IH; eauto.
  - intros x t todo s NE L rho FS BX BT B M SC E EM WX WT.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    eapply (lower_failure_no_solution x t s rho L FS X BT M SC); [|exact E].
    intro W; apply NE; symmetry; eapply walk_deterministic; eauto.
  - intros x t todo s u mid result NE L H IH.
    destruct result as [out|]; simpl in *; auto.
    intros rho FS BX BT B M SC E EM WX WT.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (bind_solution_extension x t s u mid rho L FS X BT M SC E)
      as [q [FQ [NQ [A [MQ SQ]]]]].
    destruct (equations_transport _ _ _ _ _ NQ A B EM) as [BQ EQ].
    eapply IH; eauto.
  - intros t x todo s NV L rho FS BT BX B M SC E EM WT WX.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    eapply (lower_failure_no_solution x t s rho L FS X BT M SC); [|symmetry; exact E].
    intro W; pose proof (walk_deterministic _ _ _ _ WT W) as D.
    subst t; exact NV.
  - intros t x todo s u mid result NV L H IH.
    destruct result as [out|]; simpl in *; auto.
    intros rho FS BT BX B M SC E EM WT WX.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (bind_solution_extension x t s u mid rho L FS X BT M SC
      (eq_sym E)) as [q [FQ [NQ [A [MQ SQ]]]]].
    destruct (equations_transport _ _ _ _ _ NQ A B EM) as [BQ EQ].
    eapply IH; eauto.
  - intros a b c d todo s result NE H IH.
    destruct result as [out|]; simpl in *; auto.
    intros rho FS AB CD B M SC E EM WA WB.
    apply ids_below_pair in AB as [A B'];
      apply ids_below_pair in CD as [C D].
    simpl in E; injection E as E1 E2.
    eapply IH; eauto.
    + constructor; [split; assumption|constructor; [split; assumption|exact B]].
    + constructor; [exact E1|constructor; assumption].
  - intros a b todo s C rho FS A B BT M SC E EM WA WB.
    exact (clash_instance_neq a b rho C E).
Qed.

Corollary unify_work_none_excludes_scoped_solution : forall work s rho,
    unify_work work s None -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> ~ equations_model rho work.
Proof.
  intros work s rho U FS B M SC EM.
  pose proof (proj1 unify_failure_complete work s None U) as F.
  exact (F rho FS B M SC EM).
Qed.

Theorem unify_none_excludes_scoped_solution : forall work s rho,
    unify work s None -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> ~ equations_model rho work.
Proof.
  intros work s rho U FS B M SC EM.
  inversion U; subst.
  pose proof (proj1 unify_failure_complete work s None H0) as F.
  exact (F rho FS B M SC EM).
Qed.

(** Consequently a clash reached by walking refutes a model of the original
    equation, even without freshness or scope assumptions. *)
Lemma walked_clash_no_model : forall s a b a' b' rho,
    walk (store s) a a' -> walk (store s) b b' -> clash a' b' ->
    store_model rho (store s) -> instance rho a <> instance rho b.
Proof.
  intros s a b a' b' rho A B C M E.
  apply (clash_instance_neq _ _ rho C).
  rewrite <- (walk_instance _ _ _ _ A M),
    <- (walk_instance _ _ _ _ B M).
  exact E.
Qed.

(** An escaping eigenvariable cannot be the value of a scoped variable. *)
Lemma walked_escape_no_model : forall s x t y rho,
    walk (store s) t (EVar y) -> snd x < snd y ->
    store_model rho (store s) -> scoped_instance rho ->
    rho x <> instance rho t.
Proof.
  intros s x t y rho W L M S E.
  pose proof (walk_instance _ _ _ _ W M) as I.
  rewrite I in E; simpl in E.
  specialize (S x); rewrite E in S; simpl in S; lia.
Qed.

(** A direct occurrence beneath a pair cannot be solved by a finite term. *)
Lemma walked_occurs_pair_no_model : forall s x t a b rho,
    walk (store s) t (Con a b) -> occurs x (Con a b) ->
    store_model rho (store s) -> rho x <> instance rho t.
Proof.
  intros s x t a b rho W O M E.
  apply (instance_occurs_pair x a b rho O).
  rewrite <- (walk_instance _ _ _ _ W M). exact E.
Qed.

