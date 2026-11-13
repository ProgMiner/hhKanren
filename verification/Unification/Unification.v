From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms.
Require Export Substitution.SubstitutionLower.

Definition equation := (runtime_term * runtime_term)%type.

Definition equations_model (rho : variable -> runtime_term)
    (work : list equation) : Prop :=
  Forall (fun ab => instance rho (fst ab) = instance rho (snd ab)) work.

(** A rigid clash excludes pairs, which are decomposed left-to-right. *)
Inductive clash : runtime_term -> runtime_term -> Prop :=
| Clash_constants : forall c d, c <> d -> clash (Cst c) (Cst d)
| Clash_eigens : forall x y, x <> y -> clash (EVar x) (EVar y)
| Clash_eigen_constant : forall x c, clash (EVar x) (Cst c)
| Clash_constant_eigen : forall c x, clash (Cst c) (EVar x)
| Clash_eigen_pair : forall x a b, clash (EVar x) (Con a b)
| Clash_pair_eigen : forall a b x, clash (Con a b) (EVar x)
| Clash_constant_pair : forall c a b, clash (Cst c) (Con a b)
| Clash_pair_constant : forall a b c, clash (Con a b) (Cst c).

Definition non_variable (t : runtime_term) : Prop :=
  match t with LVar _ => False | _ => True end.

(** Finite derivations yield [Some s] for success or [None] for failure.
    No derivation represents absence of an answer, not [None]. Equal walked
    terms are skipped first; otherwise the left variable has priority. *)
Inductive unify_work : list equation -> state -> option state -> Prop :=
| Unify_done : forall s, unify_work [] s (Some s)
| Unify_walk : forall a b todo s a' b' result,
    walk (store s) a a' -> walk (store s) b b' ->
    unify_heads a' b' todo s result -> unify_work ((a, b) :: todo) s result
with unify_heads :
    runtime_term -> runtime_term -> list equation -> state ->
    option state -> Prop :=
| Unify_equal : forall t todo s result,
    unify_work todo s result -> unify_heads t t todo s result
| Unify_left_failure : forall x t todo s,
    LVar x <> t -> lower x t s None ->
    unify_heads (LVar x) t todo s None
| Unify_left_success : forall x t todo s u s' result,
    LVar x <> t -> lower x t s (Some (u, s')) ->
    unify_work todo (put x u s') result ->
    unify_heads (LVar x) t todo s result
| Unify_right_failure : forall t x todo s,
    non_variable t -> lower x t s None ->
    unify_heads t (LVar x) todo s None
| Unify_right_success : forall t x todo s u s' result,
    non_variable t -> lower x t s (Some (u, s')) ->
    unify_work todo (put x u s') result ->
    unify_heads t (LVar x) todo s result
| Unify_pair : forall a b c d todo s result,
    Con a b <> Con c d ->
    unify_work ((a, c) :: (b, d) :: todo) s result ->
    unify_heads (Con a b) (Con c d) todo s result
| Unify_clash : forall a b todo s,
    clash a b -> unify_heads a b todo s None.

Inductive normal_work (s : substitution) : list equation -> Prop :=
| Normal_work_nil : normal_work s []
| Normal_work_cons : forall a b a' b' todo,
    normal s a a' -> normal s b b' -> normal_work s todo ->
    normal_work s ((a, b) :: todo).

(** The relational specification requires all input equations to normalize.
    Their normalized values are not substituted into the worklist. *)
Inductive unify : list equation -> state -> option state -> Prop :=
| Unify_run : forall work s result,
    normal_work (store s) work -> unify_work work s result ->
    unify work s result.

Lemma store_normalizes_normal_work : forall s work,
    store_normalizes s -> normal_work s work.
Proof.
  intros s work S; induction work as [|[a b] todo IH]; [constructor|].
  destruct (store_normalizes_term _ S a) as [a' A].
  destruct (store_normalizes_term _ S b) as [b' B].
  eapply Normal_work_cons; eauto.
Qed.

Lemma unify_iff_unify_work : forall work s result,
    store_normalizes (store s) ->
    (unify work s result <-> unify_work work s result).
Proof.
  intros work s result S; split.
  - intro H; inversion H; assumption.
  - intro H; constructor; [now apply store_normalizes_normal_work|exact H].
Qed.

(** Rigid clashes are symmetric, unequal, and never involve a logical
    variable or two pairs. *)
Lemma clash_sym : forall a b, clash a b -> clash b a.
Proof.
  intros a b H; inversion H; subst; constructor; congruence.
Qed.

Lemma clash_neq : forall a b, clash a b -> a <> b.
Proof.
  intros a b H; inversion H; subst; congruence.
Qed.

Lemma clash_non_variable : forall a b,
    clash a b -> non_variable a /\ non_variable b.
Proof.
  intros a b H; inversion H; simpl; auto.
Qed.

Lemma clash_classification : forall a b,
    clash a b <->
    non_variable a /\ non_variable b /\ a <> b /\
    ~ (exists a1 a2 b1 b2, a = Con a1 a2 /\ b = Con b1 b2).
Proof.
  intros a b; split.
  - intro H; repeat split.
    + exact (proj1 (clash_non_variable _ _ H)).
    + exact (proj2 (clash_non_variable _ _ H)).
    + exact (clash_neq _ _ H).
    + inversion H; subst; intros (a1 & a2 & b1 & b2 & E & F);
        discriminate.
  - destruct a, b; simpl; intros (Ha & Hb & Hneq & Hpair);
      try contradiction; try (constructor; congruence).
    exfalso; apply Hpair; do 4 eexists; split; reflexivity.
Qed.

(** Once walked heads clash, no other unification branch can apply. *)
Lemma unify_heads_clash : forall a b todo s result,
    clash a b -> unify_heads a b todo s result -> result = None.
Proof.
  intros a b todo s result Hclash H; inversion H; subst;
    try reflexivity; inversion Hclash; subst; congruence.
Qed.

Lemma unify_heads_equal : forall t todo s result,
    unify_heads t t todo s result -> unify_work todo s result.
Proof.
  intros t todo s result H; inversion H; subst; try assumption;
    try contradiction; try (inversion H1; subst; congruence).
  all: try match goal with
    | Hc : clash _ _ |- _ => inversion Hc; subst; congruence
    end.
Qed.

Scheme unify_work_ind' := Induction for unify_work Sort Prop
with unify_heads_ind' := Induction for unify_heads Sort Prop.
Combined Scheme unify_mutind from unify_work_ind', unify_heads_ind'.

Lemma unify_lookup_extends_mutual :
  (forall w s r, unify_work w s r -> forall out,
    r = Some out -> lookup_extends (store s) (store out)) /\
  (forall a b w s r, unify_heads a b w s r ->
    lower_head_free s a -> lower_head_free s b -> forall out,
    r = Some out -> lookup_extends (store s) (store out)).
Proof.
  apply unify_mutind; intros; try discriminate.
  - inversion H; subst; unfold lookup_extends; auto.
  - eapply H; [| |exact H0]; unfold lower_head_free; intros y E; subst;
      eapply walk_variable_free; eauto.
  - eauto.
  - eapply lookup_extends_trans; [eapply lower_lookup_extends; eauto |].
    eapply lookup_extends_trans; [apply lookup_extends_put | eauto].
    rewrite (lower_lookup_target _ _ _ _ _ l).
    apply H0 with (y := x); reflexivity.
  - eapply lookup_extends_trans; [eapply lower_lookup_extends; eauto |].
    eapply lookup_extends_trans; [apply lookup_extends_put | eauto].
    rewrite (lower_lookup_target _ _ _ _ _ l).
    apply H1 with (y := x); reflexivity.
  - eauto.
Qed.

Lemma unify_lookup_extends : forall work s out,
  unify work s (Some out) -> lookup_extends (store s) (store out).
Proof.
  intros work s out H; inversion H; subst.
  eapply (proj1 unify_lookup_extends_mutual); eauto.
Qed.

Lemma unify_deterministic_mutual :
  (forall w s r, unify_work w s r ->
    forall r', unify_work w s r' -> r = r') /\
  (forall a b w s r, unify_heads a b w s r ->
    forall r', unify_heads a b w s r' -> r = r').
Proof.
  apply unify_mutind; intros;
    match goal with
    | H : unify_work _ _ ?r |- _ = ?r => inversion H; subst; clear H
    | H : unify_heads _ _ _ _ ?r |- _ = ?r => inversion H; subst; clear H
    end;
    try reflexivity; try congruence.
  all: repeat match goal with
    | H : walk _ ?t ?u, H' : walk _ ?t ?v |- _ =>
        first [constr_eq u v; fail 1 |
          let E := fresh in
          pose proof (walk_deterministic _ _ _ _ H H') as E;
          subst]
    end.
  all: try solve [eauto | congruence].
  all: repeat match goal with
    | H : lower ?x ?t ?s ?r, H' : lower ?x ?t ?s ?r' |- _ =>
        first [constr_eq r r'; fail 1 |
          let E := fresh in
          pose proof (lower_deterministic _ _ _ _ _ H H') as E;
          inversion E; subst; clear E]
    end.
  all: try solve [eauto | congruence].
  all: try match goal with
    | H : clash _ _ |- _ => inversion H; subst; simpl in *; congruence
    end.
  all: try solve [simpl in *; contradiction | eauto | congruence].
Qed.

Lemma unify_deterministic : forall work s r r',
  unify work s r -> unify work s r' -> r = r'.
Proof.
  intros work s r r' H H'. inversion H; inversion H'; subst.
  eapply (proj1 unify_deterministic_mutual); eauto.
Qed.

Definition equations_below n (work : list equation) :=
  Forall (fun ab => ids_below n (fst ab) /\ ids_below n (snd ab)) work.

Lemma equations_transport : forall n m rho sigma work,
    n <= m -> same_below n rho sigma -> equations_below n work ->
    equations_model rho work ->
    equations_below m work /\ equations_model sigma work.
Proof.
  intros n m rho sigma work L A B M; split.
  - eapply Forall_impl; [|exact B]; intros [a b] [X Y]; split;
      eapply ids_below_mono; eauto.
  - unfold equations_below in B; unfold equations_model in *.
    rewrite Forall_forall in *; intros [a b] I.
    destruct (B _ I) as [X Y]; specialize (M _ I); simpl in *.
    now rewrite <- (instance_same_below n rho sigma a X A),
      <- (instance_same_below n rho sigma b Y A).
Qed.

Theorem bind_preserves_normalization : forall x t s u mid,
    lower x t s (Some (u, mid)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    fresh_state (put x u mid) /\ next_id s <= next_id (put x u mid) /\
    (forall v, normalizes (store s) v ->
      normalizes (store (put x u mid)) v).
Proof.
  intros x t s u mid L FS X T.
  destruct (lower_structure x t s u mid L FS X T)
    as [FM [NM [BU [SU [UU [NX [LOW N]]]]]]].
  assert (U : unbound_term (StoreImpl.set x u (store mid)) u).
  { intros y O; rewrite lookup_cons_neq.
    - apply UU; exact O.
    - intro E; subst; contradiction. }
  split.
  - intros y v I.
    change (lookup y (StoreImpl.set x u (store mid)) = Some v) in I.
    destruct (variable_eq_dec y x) as [E|E].
    + subst y; rewrite lookup_cons_eq in I; inversion I; subst; split;
        [simpl; lia|exact BU].
    + rewrite lookup_cons_neq in I by exact E. apply FM; exact I.
  - split; [exact NM|]. intros v V.
    apply normalizes_cons_unbound; [exact U|now apply N].
Qed.

(** The invariants needed to continue a work-list search after a binding. *)
Corollary bind_preserves_search_invariants : forall x t s u mid todo,
    lower x t s (Some (u, mid)) -> fresh_state s ->
    store_normalizes (store s) -> fst x < next_id s ->
    ids_below (next_id s) t -> equations_below (next_id s) todo ->
    fresh_state (put x u mid) /\
    store_normalizes (store (put x u mid)) /\
    equations_below (next_id (put x u mid)) todo.
Proof.
  intros x t s u mid todo L FS SN X T B.
  destruct (bind_preserves_normalization x t s u mid L FS X T)
    as [F [N P]].
  split; [exact F|]. split.
  - intros y v I. apply P, store_normalizes_variable; exact SN.
  - unfold equations_below in *.
    eapply Forall_impl; [|exact B].
    intros [a b] [A B']; split; eapply ids_below_mono; eauto.
Qed.

(** Walking the next equation preserves the bounds needed by [search_lower]. *)
Lemma walked_equation_search_bounds : forall a b a' b' todo s,
    fresh_state s -> equations_below (next_id s) ((a, b) :: todo) ->
    walk (store s) a a' -> walk (store s) b b' ->
    ids_below (next_id s) a' /\ ids_below (next_id s) b' /\
    equations_below (next_id s) todo.
Proof.
  intros a b a' b' todo s FS B WA WB.
  inversion B as [|ab rest [A B'] BT]; subst; simpl in *.
  repeat split; eauto using walk_ids_below.
Qed.

(** Either orientation of a walked variable equation supplies the same
    invariants for continuing after its successful binding. *)
Corollary walked_bind_preserves_search_invariants :
  forall a b a' b' todo s x t u mid,
    fresh_state s -> store_normalizes (store s) ->
    equations_below (next_id s) ((a, b) :: todo) ->
    walk (store s) a a' -> walk (store s) b b' ->
    ((a' = LVar x /\ b' = t) \/ (a' = t /\ b' = LVar x)) ->
    lower x t s (Some (u, mid)) ->
    fresh_state (put x u mid) /\
    store_normalizes (store (put x u mid)) /\
    equations_below (next_id (put x u mid)) todo.
Proof.
  intros a b a' b' todo s x t u mid FS SN B WA WB Orientation L.
  destruct (walked_equation_search_bounds _ _ _ _ _ _ FS B WA WB)
    as [A [B' BT]].
  assert (X : fst x < next_id s) by
    (destruct Orientation as [[E _] | [_ E]];
     [rewrite E in A; apply A | rewrite E in B'; apply B']; simpl; auto).
  assert (T : ids_below (next_id s) t) by
    (destruct Orientation as [[_ ->] | [-> _]]; assumption).
  eapply bind_preserves_search_invariants; eauto.
Qed.

Definition work_normalization work s result : Prop :=
  match result with
  | None => True
  | Some out => fresh_state s -> equations_below (next_id s) work ->
      fresh_state out /\ next_id s <= next_id out /\
      (forall v, normalizes (store s) v -> normalizes (store out) v)
  end.

Definition heads_normalization a b todo s result : Prop :=
  work_normalization ((a,b)::todo) s result.

Lemma equations_below_mono : forall n m work,
    n <= m -> equations_below n work -> equations_below m work.
Proof.
  intros n m work L B; eapply Forall_impl; [|exact B].
  intros [a b] [A B']; split; eapply ids_below_mono; eauto.
Qed.

Lemma unify_normalization_mutual :
  (forall work s r, unify_work work s r -> work_normalization work s r) /\
  (forall a b todo s r, unify_heads a b todo s r ->
    heads_normalization a b todo s r).
Proof.
  apply unify_mutind; unfold heads_normalization, work_normalization; simpl.
  - intros s FS B; split; [exact FS|]. split; [lia|auto].
  - intros a b todo s a' b' result WA WB U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B; inversion B as [|ab rest [BA BB] BT]; subst; simpl in *.
    apply IH; [exact FS|]. constructor; [|exact BT].
    split; eapply walk_ids_below; eauto.
  - intros t todo s result U IH; destruct result as [out|]; simpl; auto.
    intros FS B; inversion B; subst; eauto.
  - auto.
  - intros x t todo s u mid result NE L U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B; inversion B as [|ab rest [BX BT] BW]; subst; simpl in *.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (bind_preserves_normalization x t s u mid L FS X BT)
      as [FM [NM N]].
    destruct (IH FM (equations_below_mono _ _ _ NM BW)) as [FO [NO NN]].
    split; [exact FO|]. split; [eapply Nat.le_trans; eauto|].
    intros v V; apply NN, N, V.
  - auto.
  - intros t x todo s u mid result NV L U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B; inversion B as [|ab rest [BT BX] BW]; subst; simpl in *.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (bind_preserves_normalization x t s u mid L FS X BT)
      as [FM [NM N]].
    destruct (IH FM (equations_below_mono _ _ _ NM BW)) as [FO [NO NN]].
    split; [exact FO|]. split; [eapply Nat.le_trans; eauto|].
    intros v V; apply NN, N, V.
  - intros a b c d todo s result NE U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B; inversion B as [|ab rest [BA BC] BW]; subst; simpl in *.
    apply ids_below_pair in BA as [BA BB].
    apply ids_below_pair in BC as [BC BD].
    apply IH; [exact FS|]. constructor; [split; assumption|].
    constructor; [split; assumption|exact BW].
  - auto.
Qed.

Theorem unify_work_preserves_normalization : forall work s out,
    unify_work work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work ->
    fresh_state out /\ next_id s <= next_id out /\
    (forall t, normalizes (store s) t -> normalizes (store out) t).
Proof.
  intros work s out U; exact (proj1 unify_normalization_mutual work s _ U).
Qed.

Corollary unify_preserves_normalization : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work ->
    fresh_state out /\ next_id s <= next_id out /\
    (forall t, normalizes (store s) t -> normalizes (store out) t).
Proof.
  intros work s out U; inversion U; subst.
  eapply unify_work_preserves_normalization; eauto.
Qed.

Theorem unify_preserves_store_normalization : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> store_normalizes (store s) ->
    fresh_state out /\ next_id s <= next_id out /\
    store_normalizes (store out) /\
    (forall t, normalizes (store s) t -> normalizes (store out) t).
Proof.
  intros work s out U FS B S.
  destruct (unify_preserves_normalization work s out U FS B) as [F [N P]].
  split; [exact F|]. split; [exact N|]. split; [|exact P].
  intros x t I; apply P, store_normalizes_variable; exact S.
Qed.

