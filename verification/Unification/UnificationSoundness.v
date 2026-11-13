From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Substitution.SubstitutionNormal Unification.Unification.

(* UnificationSound *)
Definition work_sound_property work s result : Prop :=
  match result with
  | None => True
  | Some out => forall rho, store_model rho (store out) ->
      store_model rho (store s) /\ equations_model rho work
  end.

Definition heads_sound_property a b todo s result : Prop :=
  work_sound_property ((a, b) :: todo) s result.

Lemma unify_sound_mutual :
  (forall work s r, unify_work work s r -> work_sound_property work s r) /\
  (forall a b todo s r, unify_heads a b todo s r ->
    lower_head_free s a -> lower_head_free s b ->
    heads_sound_property a b todo s r).
Proof.
  apply unify_mutind; unfold heads_sound_property, work_sound_property;
    simpl; intros; try exact I.
  - split; auto. constructor.
  - destruct result; simpl in *; auto.
    assert (Fa : lower_head_free s a').
    { intros y Q; subst; eapply walk_variable_free; eauto. }
    assert (Fb : lower_head_free s b').
    { intros y Q; subst; eapply walk_variable_free; eauto. }
    intros rho R; destruct (H Fa Fb rho R) as [M E].
    inversion E; subst; split; [exact M|]. constructor; auto.
    simpl in *.
    rewrite (walk_instance _ _ _ _ w M),
      (walk_instance _ _ _ _ w0 M). assumption.
  - destruct result; simpl in *; auto.
    intros rho R; destruct (H rho R) as [M E]; split; auto.
    constructor; auto.
  - destruct result; simpl in *; auto.
    intros rho R; destruct (H rho R) as [M E].
    assert (Fresh : lookup x (store s') = None).
    { rewrite (lower_lookup_target _ _ _ _ _ l).
      apply H0 with (y := x); reflexivity. }
    assert (M' : store_model rho (store s')).
    { eapply store_model_restrict; [apply lookup_extends_put; exact Fresh|exact M]. }
    destruct ((proj1 (lower_sound_mutual x)) _ _ _ l rho M') as [Ms Et].
    split; [exact Ms|]. constructor; [|exact E]. simpl.
    rewrite Et. apply M; apply lookup_cons_eq.
  - destruct result; simpl in *; auto.
    intros rho R; destruct (H rho R) as [M E].
    assert (Fresh : lookup x (store s') = None).
    { rewrite (lower_lookup_target _ _ _ _ _ l).
      apply H1 with (y := x); reflexivity. }
    assert (M' : store_model rho (store s')).
    { eapply store_model_restrict; [apply lookup_extends_put; exact Fresh|exact M]. }
    destruct ((proj1 (lower_sound_mutual x)) _ _ _ l rho M') as [Ms Et].
    split; [exact Ms|]. constructor; [|exact E]. simpl.
    rewrite Et. symmetry; apply M; apply lookup_cons_eq.
  - destruct result; simpl in *; auto.
    intros rho R; destruct (H rho R) as [M E].
    inversion E as [|? ? Ea E']; subst.
    inversion E' as [|? ? Eb E'']; subst.
    split; [exact M|]. constructor; [|exact E''].
    simpl in *; now rewrite Ea, Eb.
Qed.

Theorem unify_model_sound : forall work s out rho,
  unify work s (Some out) -> store_model rho (store out) ->
  store_model rho (store s) /\ equations_model rho work.
Proof.
  intros work s out rho H M; inversion H; subst.
  exact ((proj1 unify_sound_mutual) _ _ _ H1 rho M).
Qed.

(* UnificationPrincipal *)
(** A solution is a simultaneous, finite-term valuation.  The residual
    valuation is allowed to interpret aliases allocated by lowering. *)
Definition factors_through (rho sigma : variable -> runtime_term) : Prop :=
  exists residual, forall x, rho x = instance residual (sigma x).

Lemma factors_through_identity : forall rho,
    factors_through rho (fun x => LVar x).
Proof. intros rho; exists rho; reflexivity. Qed.

Lemma factors_through_trans : forall rho sigma tau,
    factors_through rho sigma -> factors_through sigma tau ->
    factors_through rho tau.
Proof.
  intros rho sigma tau [r R] [q Q].
  exists (fun x => instance r (q x)); intro x.
  rewrite R, Q, instance_compose; reflexivity.
Qed.

(** The new alias may be assigned an arbitrary finite scoped solution image;
    that image itself need not have identifiers below the allocator bound. *)
Lemma fresh_alias_extension : forall s y level rho,
    fresh_state s -> fst y < next_id s -> store_model rho (store s) ->
    scoped_instance rho -> scoped_term level (rho y) ->
    exists q,
      same_below (next_id s) rho q /\ scoped_instance q /\
      store_model q (store (put y (LVar (next_id s, level))
        (snd (fresh level s)))) /\
      q (next_id s, level) = rho y.
Proof.
  intros s y level rho FS Y M SC S.
  set (q := fun x => if variable_eq_dec x (next_id s, level)
                     then rho y else rho x).
  assert (A : same_below (next_id s) rho q).
  { intros x X; unfold q; destruct (variable_eq_dec x (next_id s, level));
      [subst; simpl in X; lia|reflexivity]. }
  assert (Q : q (next_id s, level) = rho y).
  { unfold q; destruct (variable_eq_dec (next_id s, level)
      (next_id s, level)); congruence. }
  exists q; split; [exact A|]. split.
  - intros x; unfold q; destruct (variable_eq_dec x (next_id s, level));
      [subst; exact S|apply SC].
  - split; [|exact Q].
    intros x t I.
    change (lookup x (StoreImpl.set y (LVar (next_id s, level)) (store s)) = Some t) in I.
    destruct (variable_eq_dec x y) as [E|E].
    + subst x; rewrite lookup_cons_eq in I; inversion I; subst t.
      simpl; rewrite Q; symmetry; apply A; assumption.
    + rewrite lookup_cons_neq in I by exact E.
      eapply store_model_transport; eauto.
Qed.

Lemma same_below_trans : forall n m rho sigma tau,
    n <= m -> same_below n rho sigma -> same_below m sigma tau ->
    same_below n rho tau.
Proof. intros n m rho sigma tau L A B x X; rewrite A by exact X;
  apply B; lia. Qed.

Definition lower_extension_property (x : variable) t s result :=
  match result with
  | None => True
  | Some (u, out) => forall rho,
      fresh_state s -> ids_below (next_id s) t ->
      store_model rho (store s) -> scoped_instance rho ->
      scoped_term (snd x) (instance rho t) ->
      exists q, fresh_state out /\ next_id s <= next_id out /\
        ids_below (next_id out) u /\ same_below (next_id s) rho q /\
        store_model q (store out) /\ scoped_instance q /\
        instance q u = instance rho t
  end.

Lemma lower_extension_mutual : forall x,
  (forall t s r, lower x t s r -> lower_extension_property x t s r) /\
  (forall t s r, lower_head x t s r -> lower_extension_property x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_extension_property; simpl; intros;
    try exact I.
  - destruct result as [[v out]|]; simpl in *; auto.
    intros rho FS B M SC S.
    pose proof (walk_instance _ _ _ rho w M) as E.
    rewrite E in S |- *.
    apply H with (rho := rho); auto.
    eapply walk_ids_below; eauto.
  - idtac.
    exists rho; split; [assumption|]. split; [lia|].
    split; [assumption|]. split; [unfold same_below; auto|].
    split; [assumption|]. split; [assumption|reflexivity].
  - rename H into FS; rename H0 into B; rename H1 into M;
      rename H2 into SC; rename H3 into S.
    assert (Y : fst y < next_id s) by (apply B; simpl; auto).
    destruct (fresh_alias_extension s y (snd x) rho FS Y M SC S)
      as [q [A [SQ [MQ Q]]]].
    exists q; split.
    + intros z v I.
      change (lookup z (StoreImpl.set y (LVar (next_id s, snd x)) (store s)) = Some v) in I.
      destruct (variable_eq_dec z y) as [E|E].
      * subst z; rewrite lookup_cons_eq in I; inversion I; subst; split;
          [simpl; lia|].
        intros i [Ei|[]]; subst; simpl; lia.
      * rewrite lookup_cons_neq in I by exact E.
        destruct (FS _ _ I) as [Z V]; split; [simpl; lia|].
        eapply (ids_below_mono (next_id s)); [simpl; lia|exact V].
    + split; [simpl; lia|]. split.
      * intros i [E|[]]; subst; simpl; lia.
      * split; [exact A|]. split; [exact MQ|]. split; [exact SQ|].
        simpl; exact Q.
  - exists rho; split; [assumption|]. split; [lia|].
    split; [assumption|]. split; [unfold same_below; auto|].
    split; [assumption|]. split; [assumption|reflexivity].
  - exists rho; split; [assumption|]. split; [lia|].
    split; [assumption|]. split; [unfold same_below; auto|].
    split; [assumption|]. split; [assumption|reflexivity].
  - rename H1 into FS; rename H2 into B; rename H3 into M;
      rename H4 into SC; rename H5 into S.
    apply ids_below_pair in B as [BA BB]. simpl in S; destruct S as [SA SB].
    destruct (H rho FS BA M SC SA)
      as [q [FQ [NQ [AQ [A [MQ [SQ EQ]]]]]]].
    assert (BB' : ids_below (next_id s') b)
      by (eapply ids_below_mono; eauto).
    assert (EB : instance rho b = instance q b)
      by (apply (instance_same_below (next_id s)); assumption).
    destruct (H0 q FQ BB' MQ SQ ltac:(now rewrite <- EB))
      as [v [FV [NV [BV [C [MV [SV EV]]]]]]].
    exists v; split; [exact FV|]. split; [lia|]. split.
    + apply ids_below_pair; split; [eapply ids_below_mono; eauto|exact BV].
    + split; [eapply same_below_trans; eauto|]. split; [exact MV|].
      split; [exact SV|]. simpl.
      rewrite <- (instance_same_below _ _ _ _ AQ C), EQ, EV, <- EB.
      reflexivity.
Qed.

Lemma bind_solution_extension : forall x t s u mid rho,
    lower x t s (Some (u, mid)) -> fresh_state s -> fst x < next_id s ->
    ids_below (next_id s) t -> store_model rho (store s) ->
    scoped_instance rho -> rho x = instance rho t ->
    exists q, fresh_state (put x u mid) /\
      next_id s <= next_id (put x u mid) /\
      same_below (next_id s) rho q /\
      store_model q (store (put x u mid)) /\ scoped_instance q.
Proof.
  intros x t s u mid rho L FS X T M SC E.
  destruct ((proj1 (lower_extension_mutual x)) _ _ _ L rho FS T M SC
    ltac:(rewrite <- E; apply SC))
    as [q [FQ [NQ [UQ [A [MQ [SQ EQ]]]]]]].
  exists q; split.
  - intros y v I.
    change (lookup y (StoreImpl.set x u (store mid)) = Some v) in I.
    destruct (variable_eq_dec y x) as [H|H].
    + subst y; rewrite lookup_cons_eq in I; inversion I; subst; split;
        [simpl; lia|exact UQ].
    + rewrite lookup_cons_neq in I by exact H. apply FQ; exact I.
  - split; [exact NQ|]. split; [exact A|]. split; [|exact SQ].
    intros y v I.
    change (lookup y (StoreImpl.set x u (store mid)) = Some v) in I.
    destruct (variable_eq_dec y x) as [H|H].
    + subst y; rewrite lookup_cons_eq in I; inversion I; subst v.
      rewrite <- (A x X), E; symmetry; exact EQ.
    + rewrite lookup_cons_neq in I by exact H; now apply MQ.
Qed.

Definition work_extension_property work s result :=
  match result with
  | None => True
  | Some out => forall rho,
      fresh_state s -> equations_below (next_id s) work ->
      store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work ->
      exists q, fresh_state out /\ next_id s <= next_id out /\
        same_below (next_id s) rho q /\ store_model q (store out) /\
        scoped_instance q
  end.

Definition heads_extension_property a b todo s result :=
  work_extension_property ((a,b)::todo) s result.

Lemma work_bind_extension : forall x t s u mid todo out rho,
    lower x t s (Some (u, mid)) ->
    work_extension_property todo (put x u mid) (Some out) ->
    fresh_state s -> fst x < next_id s -> ids_below (next_id s) t ->
    equations_below (next_id s) todo -> store_model rho (store s) ->
    scoped_instance rho -> rho x = instance rho t ->
    equations_model rho todo ->
    exists q, fresh_state out /\ next_id s <= next_id out /\
      same_below (next_id s) rho q /\ store_model q (store out) /\
      scoped_instance q.
Proof.
  intros x t s u mid todo out rho L IH FS X T B M SC E EM.
  destruct (bind_solution_extension x t s u mid rho L FS X T M SC E)
    as [q [FQ [NQ [A [MQ SQ]]]]].
  destruct (equations_transport (next_id s) (next_id mid) rho q todo
    NQ A B EM) as [BQ EQ].
  destruct (IH q FQ BQ MQ SQ EQ) as [v [FV [NV [AV [MV SV]]]]].
  exists v; split; [exact FV|]. split; [simpl in NQ, NV; lia|].
  split; [eapply same_below_trans; eauto|auto].
Qed.

Lemma unify_extension_mutual :
  (forall work s r, unify_work work s r -> work_extension_property work s r) /\
  (forall a b todo s r, unify_heads a b todo s r ->
    heads_extension_property a b todo s r).
Proof.
  apply unify_mutind; unfold heads_extension_property, work_extension_property;
    simpl; intros; try exact I.
  - exists rho; split; [assumption|]. split; [lia|].
    split; [unfold same_below; auto|auto].
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E.
    inversion B as [|? ? [BA BB] BT]; subst.
    inversion E as [|? ? EQ ET]; subst; simpl in *.
    eapply H; eauto.
    + constructor; [split; eapply walk_ids_below; eauto|exact BT].
    + constructor; [|exact ET]; simpl.
      rewrite <- (walk_instance _ _ _ rho w M),
        <- (walk_instance _ _ _ rho w0 M); exact EQ.
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E; inversion B; inversion E; subst; eauto.
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E.
    inversion B as [|? ? [BX BT] BW]; subst.
    inversion E as [|? ? EQ EW]; subst; simpl in *.
    eapply work_bind_extension; eauto.
    apply BX; simpl; auto.
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E.
    inversion B as [|? ? [BT BX] BW]; subst.
    inversion E as [|? ? EQ EW]; subst; simpl in *.
    eapply work_bind_extension; eauto.
    apply BX; simpl; auto.
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E.
    inversion B as [|? ? [BA BC] BW]; subst.
    apply ids_below_pair in BA as [BA BB].
    apply ids_below_pair in BC as [BC BD].
    inversion E as [|? ? EQ EW]; subst; simpl in EQ.
    injection EQ as EA EB.
    eapply H; eauto.
    + constructor; [split; assumption|].
      constructor; [split; assumption|exact BW].
    + constructor; [exact EA|]. constructor; assumption.
Qed.

Theorem unify_solution_extension : forall work s out rho,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> equations_model rho work ->
    exists q, fresh_state out /\ next_id s <= next_id out /\
      same_below (next_id s) rho q /\ store_model q (store out) /\
      scoped_instance q.
Proof.
  intros work s out rho U FS B M SC E; inversion U; subst.
  exact ((proj1 unify_extension_mutual) work s (Some out) H0 rho
    FS B M SC E).
Qed.


(** The successful store represents exactly the initial scoped solutions,
    modulo values assigned to fresh aliases.  This is principality of the
    constraint store, not yet a normalized substitution theorem. *)
Theorem unify_scoped_solution_iff : forall work s out rho,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_instance rho ->
    (store_model rho (store s) /\ equations_model rho work <->
     exists q, same_below (next_id s) rho q /\
       store_model q (store out) /\ scoped_instance q).
Proof.
  intros work s out rho U FS B SC; split.
  - intros [M E].
    destruct (unify_solution_extension work s out rho U FS B M SC E)
      as [q [F [N [A [MQ SQ]]]]].
    exists q; auto.
  - intros [q [A [MQ SQ]]].
    destruct (unify_model_sound work s out q U MQ)
      as [MS ES].
    assert (A' : same_below (next_id s) q rho).
    { intros x X; symmetry; apply A; exact X. }
    split.
    + eapply store_model_transport; eauto.
    + destruct (equations_transport (next_id s) (next_id s) q rho work
        (le_n _) A' B ES) as [_ E]; exact E.
Qed.

Theorem unify_factorization : forall work s out rho,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> equations_model rho work ->
    exists residual, scoped_instance residual /\
      store_model residual (store out) /\
      forall x u, fst x < next_id s ->
        normal (store out) (LVar x) u -> rho x = instance residual u.
Proof.
  intros work s out rho U FS B M SC E.
  destruct (unify_solution_extension work s out rho U FS B M SC E)
    as [q [F [N [A [MQ SQ]]]]].
  exists q; split; [exact SQ|]. split; [exact MQ|].
  intros x u X H; rewrite (A x X).
  change (instance q (LVar x) = instance q u).
  eapply normal_instance; eauto.
Qed.

(** A single residual works for an arbitrary collection of available normal
    forms, including ones containing aliases allocated during unification. *)
Corollary unify_factorization_on : forall work s out rho sigma,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> equations_model rho work ->
    (forall x, fst x < next_id s ->
      normal (store out) (LVar x) (sigma x)) ->
    exists residual, scoped_instance residual /\
      forall x, fst x < next_id s -> rho x = instance residual (sigma x).
Proof.
  intros work s out rho sigma U FS B M SC E N.
  destruct (unify_factorization work s out rho U FS B M SC E)
    as [r [SR [MR F]]].
  exists r; split; [exact SR|]. intros x X; apply F; auto.
Qed.



(* UnificationScoped *)
Corollary scoped_store_normal_forms : forall s,
    scoped_store s -> store_normalizes s ->
    forall x, exists u, normal s (LVar x) u /\ scoped_term (snd x) u.
Proof.
  intros s S N x.
  destruct (store_normalizes_variable s N x) as [u U].
  exists u; split; [exact U|].
  eapply normal_preserves_scope; [exact U|exact S|].
  simpl; lia.
Qed.

Definition lower_scoped_result (s : state) (r : option (runtime_term * state)) : Prop :=
  match r with
  | None => True
  | Some (_, out) => scoped_store (store s) -> scoped_store (store out)
  end.

Lemma lower_scoped_mutual : forall x,
  (forall t s r, lower x t s r -> lower_scoped_result s r) /\
  (forall t s r, lower_head x t s r -> lower_scoped_result s r).
Proof.
  intro x; apply lower_mutind; unfold lower_scoped_result; simpl; intros;
    try exact I; try assumption.
  - apply scoped_store_cons; [assumption|simpl; lia].
  - eauto.
Qed.

Lemma lower_preserves_scoped_store : forall x t s u out,
    lower x t s (Some (u, out)) ->
    scoped_store (store s) -> scoped_store (store out).
Proof.
  intros x t s u out L; exact (proj1 (lower_scoped_mutual x) t s _ L).
Qed.

Definition work_scoped_result work s r : Prop :=
  match r with
  | None => True
  | Some out => fresh_state s -> equations_below (next_id s) work ->
      scoped_store (store s) -> scoped_store (store out)
  end.

Lemma unify_scoped_mutual :
  (forall work s r, unify_work work s r -> work_scoped_result work s r) /\
  (forall a b todo s r, unify_heads a b todo s r ->
    work_scoped_result ((a,b)::todo) s r).
Proof.
  apply unify_mutind; unfold work_scoped_result; simpl.
  - auto.
  - intros a b todo s a' b' result WA WB U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B S; inversion B as [|ab rest [BA BB] BT]; subst; simpl in *.
    apply IH; auto. constructor; [|exact BT].
    split; eapply walk_ids_below; eauto.
  - intros t todo s result U IH; destruct result; simpl; auto.
    intros FS B S; inversion B; subst; eauto.
  - auto.
  - intros x t todo s u mid result NE L U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B S; inversion B as [|ab rest [BX BT] BW]; subst; simpl in *.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (lower_structure x t s u mid L FS X BT)
      as [FM [NM [BU [SU REST]]]].
    apply IH; [|eapply equations_below_mono; eauto|].
    + destruct (bind_preserves_normalization x t s u mid L FS X BT); assumption.
    + apply scoped_store_cons; [eapply lower_preserves_scoped_store; eauto|exact SU].
  - auto.
  - intros t x todo s u mid result NV L U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B S; inversion B as [|ab rest [BT BX] BW]; subst; simpl in *.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (lower_structure x t s u mid L FS X BT)
      as [FM [NM [BU [SU REST]]]].
    apply IH; [|eapply equations_below_mono; eauto|].
    + destruct (bind_preserves_normalization x t s u mid L FS X BT); assumption.
    + apply scoped_store_cons; [eapply lower_preserves_scoped_store; eauto|exact SU].
  - intros a b c d todo s result NE U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B S; inversion B as [|ab rest [BA BC] BW]; subst; simpl in *.
    apply ids_below_pair in BA as [BA BB].
    apply ids_below_pair in BC as [BC BD].
    apply IH; auto. constructor; [split; assumption|].
    constructor; [split; assumption|exact BW].
  - auto.
Qed.

Theorem unify_preserves_scoped_store : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store s) ->
    scoped_store (store out).
Proof.
  intros work s out U; inversion U; subst.
  exact (proj1 unify_scoped_mutual work s _ H0).
Qed.

Corollary unify_preserves_scoped_normalization : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store s) ->
    store_normalizes (store s) ->
    scoped_store (store out) /\ store_normalizes (store out) /\
    (forall t u k, normal (store out) t u -> scoped_term k t -> scoped_term k u).
Proof.
  intros work s out U F B S N.
  pose proof (unify_preserves_scoped_store work s out U F B S) as SO.
  destruct (unify_preserves_store_normalization work s out U F B N)
    as [_ [_ [NO _]]].
  split; [exact SO|]. split; [exact NO|].
  intros; eapply normal_preserves_scope; eauto.
Qed.

(* UnificationMGU *)
Theorem relational_scoped_mgu : forall work s out sigma,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work ->
    (forall x, normal (store out) (LVar x) (sigma x)) ->
    store_model sigma (store out) /\ store_model sigma (store s) /\
    equations_model sigma work /\
    forall rho, store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work ->
      exists residual, scoped_instance residual /\
        store_model residual (store out) /\
        forall x, fst x < next_id s ->
          rho x = instance residual (sigma x).
Proof.
  intros work s out sigma U F B N.
  assert (M : store_model sigma (store out)).
  { apply normal_substitution_model; exact N. }
  destruct (unify_model_sound work s out sigma U M) as [MS E].
  split; [exact M|]. split; [exact MS|]. split; [exact E|].
  intros rho MR SR ER.
  destruct (unify_factorization work s out rho U F B MR SR ER)
    as [r [R [RM RF]]].
  exists r; split; [exact R|]. split; [exact RM|].
  intros x X; apply RF; auto.
Qed.

Corollary relational_scoped_mgu_from_store : forall work s out sigma,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store out) ->
    (forall x, normal (store out) (LVar x) (sigma x)) ->
    scoped_instance sigma /\ store_model sigma (store out) /\
    store_model sigma (store s) /\ equations_model sigma work /\
    forall rho, store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work ->
      exists residual, scoped_instance residual /\
        store_model residual (store out) /\
        forall x, fst x < next_id s ->
          rho x = instance residual (sigma x).
Proof.
  intros work s out sigma U F B S N.
  assert (SC : scoped_instance sigma).
  { intros x; eapply normal_preserves_scope; [apply N|exact S|].
    simpl; lia. }
  split; [exact SC|]. eapply relational_scoped_mgu; eauto.
Qed.

Theorem normal_unifier_principal : forall work s out
    (S : store_normalizes (store out)),
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store out) ->
    let sigma := normal_substitution (store out) S in
    scoped_instance sigma /\ store_model sigma (store out) /\
    store_model sigma (store s) /\ equations_model sigma work /\
    forall rho, store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work ->
      exists residual, scoped_instance residual /\
        store_model residual (store out) /\
        forall x, fst x < next_id s ->
          rho x = instance residual (sigma x).
Proof.
  intros work s out S U F B Scope; cbn zeta.
  eapply relational_scoped_mgu_from_store; eauto using
    normal_substitution_correct.
Qed.

(** The explicit principal substitution is computed by accessibility
    recursion over the inductive normalization relation. *)
Theorem unify_explicit_scoped_mgu : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store s) ->
    store_normalizes (store s) ->
    exists S : store_normalizes (store out),
      let sigma := normal_substitution (store out) S in
      scoped_instance sigma /\ store_model sigma (store out) /\
      store_model sigma (store s) /\ equations_model sigma work /\
      forall rho, store_model rho (store s) -> scoped_instance rho ->
        equations_model rho work ->
        exists residual, scoped_instance residual /\
          store_model residual (store out) /\
          forall x, fst x < next_id s ->
            rho x = instance residual (sigma x).
Proof.
  intros work s out U F B Scope Normal.
  destruct (unify_preserves_scoped_normalization work s out U F B Scope Normal)
    as [OutScope [OutNormal _]].
  exists OutNormal; eapply normal_unifier_principal; eauto.
Qed.

Definition unify_normal_scoped_mgu := unify_explicit_scoped_mgu.

(** A principal scoped substitution, stated entirely through public
    normalization and unification relations. *)
Theorem unify_scoped_mgu : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store s) ->
    store_normalizes (store s) ->
    exists sigma, scoped_instance sigma /\ store_model sigma (store out) /\
      store_model sigma (store s) /\ equations_model sigma work /\
      forall rho, store_model rho (store s) -> scoped_instance rho ->
        equations_model rho work ->
        exists residual, scoped_instance residual /\
          store_model residual (store out) /\
          forall x, fst x < next_id s ->
            rho x = instance residual (sigma x).
Proof.
  intros work s out U Fresh Bound Scoped Normal.
  destruct (unify_explicit_scoped_mgu work s out U Fresh Bound Scoped Normal)
    as [S Principal].
  exists (normal_substitution (store out) S); exact Principal.
Qed.
