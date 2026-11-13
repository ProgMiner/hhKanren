From Stdlib Require Import List Arith Lia.
From Stdlib Require Import Logic.ConstructiveEpsilon.
Require Import Terms.
Require Export Substitution.SubstitutionNormal.

(** [None] denotes a finite occurs-check or eigen-escape failure. [Some]
    returns the lowered term and the updated state. Failure discards all
    intermediate changes, just as Python's copied substitution does. *)
Inductive lower (x : variable) :
    runtime_term -> state -> option (runtime_term * state) -> Prop :=
| Lower_walk : forall t s u result,
    walk (store s) t u -> lower_head x u s result -> lower x t s result
with lower_head (x : variable) :
    runtime_term -> state -> option (runtime_term * state) -> Prop :=
| Lower_occurs : forall s,
    lower_head x (LVar x) s None
| Lower_variable : forall y s,
    y <> x -> snd y <= snd x ->
    lower_head x (LVar y) s (Some (LVar y, s))
| Lower_younger : forall y s,
    y <> x -> snd x < snd y ->
    let '(v, s') := fresh (snd x) s in
    lower_head x (LVar y) s (Some (v, put y v s'))
| Lower_eigen : forall y s,
    snd y <= snd x -> lower_head x (EVar y) s (Some (EVar y, s))
| Lower_escape : forall y s,
    snd x < snd y -> lower_head x (EVar y) s None
| Lower_constant : forall c s,
    lower_head x (Cst c) s (Some (Cst c, s))
| Lower_pair_left_failure : forall a b s,
    lower x a s None -> lower_head x (Con a b) s None
| Lower_pair_right_failure : forall a b s a' s',
    lower x a s (Some (a', s')) -> lower x b s' None ->
    lower_head x (Con a b) s None
| Lower_pair_success : forall a b s a' b' s' s'',
    lower x a s (Some (a', s')) -> lower x b s' (Some (b', s'')) ->
    lower_head x (Con a b) s (Some (Con a' b', s'')).

Scheme lower_ind' := Induction for lower Sort Prop
with lower_head_ind' := Induction for lower_head Sort Prop.
Combined Scheme lower_mutind from lower_ind', lower_head_ind'.

(** A walked variable is free, even when the store contains shadowed entries. *)
Definition lower_head_free (s : state) (t : runtime_term) : Prop :=
  forall y, t = LVar y -> lookup y (store s) = None.

Lemma lower_lookup_properties_mutual : forall x,
  (forall t s r, lower x t s r -> forall u out,
    r = Some (u, out) ->
    lookup_extends (store s) (store out) /\
    lookup x (store out) = lookup x (store s)) /\
  (forall t s r, lower_head x t s r -> lower_head_free s t ->
    forall u out, r = Some (u, out) ->
    lookup_extends (store s) (store out) /\
    lookup x (store out) = lookup x (store s)).
Proof.
  intro x. apply lower_mutind; intros; try discriminate.
  - eapply H; [|exact H0].
    unfold lower_head_free; intros y E; subst.
    eapply walk_variable_free; eauto.
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    split; [unfold lookup_extends; auto | reflexivity].
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    simpl in *; split.
    + apply lookup_extends_cons. match goal with
      | F : lower_head_free _ _ |- _ => apply F with (y := y); reflexivity
      end.
    + apply lookup_cons_neq. congruence.
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    split; [unfold lookup_extends; auto | reflexivity].
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    split; [unfold lookup_extends; auto | reflexivity].
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    match goal with
    | I : forall u out, Some (?a, ?s) = Some (u, out) -> _,
      J : forall u out, Some (?b, ?q) = Some (u, out) -> _ |- _ =>
        destruct (I a s eq_refl) as [A B];
        destruct (J b q eq_refl) as [C D]
    end.
    split; [eapply lookup_extends_trans; eauto | congruence].
Qed.

Lemma lower_lookup_extends : forall x t s u out,
  lower x t s (Some (u, out)) -> lookup_extends (store s) (store out).
Proof.
  intros; eapply (proj1 (proj1 (lower_lookup_properties_mutual x) _ _ _ H
    _ _ eq_refl)).
Qed.

Lemma lower_lookup_target : forall x t s u out,
  lower x t s (Some (u, out)) ->
  lookup x (store out) = lookup x (store s).
Proof.
  intros; eapply (proj2 (proj1 (lower_lookup_properties_mutual x) _ _ _ H
    _ _ eq_refl)).
Qed.

Lemma lower_deterministic_mutual : forall x,
  (forall t s r, lower x t s r ->
    forall r', lower x t s r' -> r = r') /\
  (forall t s r, lower_head x t s r ->
    forall r', lower_head x t s r' -> r = r').
Proof.
  intro x. apply lower_mutind; intros;
    match goal with
    | H : lower _ _ _ ?r |- _ = ?r => inversion H; subst; clear H
    | H : lower_head _ _ _ ?r |- _ = ?r => inversion H; subst; clear H
    end;
    try reflexivity; try congruence.
  all: try match goal with
    | H : walk _ ?t ?u, H' : walk _ ?t ?v |- _ =>
        pose proof (walk_deterministic _ _ _ _ H H'); subst
    end.
  all: try solve [eauto | congruence].
  all: repeat match goal with
    | IH : forall r, lower _ ?t ?s r -> _ = r,
      H : lower _ ?t ?s _ |- _ =>
        specialize (IH _ H); inversion IH; subst; clear IH
    end.
  all: try solve [eauto | congruence].
  all: try lia.
Qed.

Lemma lower_deterministic : forall x t s r r',
  lower x t s r -> lower x t s r' -> r = r'.
Proof.
  intros. eapply (proj1 (lower_deterministic_mutual x)); eauto.
Qed.

(* UnificationNormalization *)
Definition lower_shape x t s result : Prop :=
  match result with
  | None => True
  | Some (u, out) =>
      fresh_state s -> fst x < next_id s -> ids_below (next_id s) t ->
      fresh_state out /\ next_id s <= next_id out /\
      ids_below (next_id out) u /\ scoped_term (snd x) u /\
      unbound_term (store out) u /\ ~ occurs x u /\
      (forall y, snd y <= snd x ->
        lookup y (store out) = lookup y (store s)) /\
      (forall v, normalizes (store s) v -> normalizes (store out) v)
  end.

Definition lower_head_shape x t s result : Prop :=
  walk (store s) t t -> lower_shape x t s result.

Lemma lower_shape_mutual : forall x,
  (forall t s r, lower x t s r -> lower_shape x t s r) /\
  (forall t s r, lower_head x t s r -> lower_head_shape x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_head_shape, lower_shape; simpl.
  - intros t s u result W L IH. destruct result as [[v out]|]; simpl; auto.
    intros FS X T. apply IH.
    + eapply walk_head_stable; exact W.
    + exact FS.
    + exact X.
    + eapply walk_ids_below; eauto.
  - auto.
  - intros y s NE LE W FS X T.
    split; [exact FS|]. split; [lia|]. split; [exact T|].
    split; [exact LE|]. split.
    + intros z O; inversion O; subst; eapply walk_variable_free; exact W.
    + split; [intro O; inversion O; subst; contradiction|].
      split; auto.
  - intros y s NE LT W FS X T.
    assert (Y : fst y < next_id s) by (apply T; simpl; auto).
    assert (LY : lookup y (store s) = None)
      by (eapply walk_variable_free; exact W).
    assert (LF : lookup (next_id s, snd x) (store s) = None).
    { eapply lookup_above_bound; [exact FS|simpl; lia]. }
    assert (NF : (next_id s, snd x) <> y).
    { intro E; apply (f_equal fst) in E; simpl in E; lia. }
    assert (NX : x <> (next_id s, snd x)).
    { intro E; apply (f_equal fst) in E; simpl in E; lia. }
    split.
    + intros z v I.
      change (lookup z (StoreImpl.set y (LVar (next_id s, snd x)) (store s)) = Some v) in I.
      destruct (variable_eq_dec z y) as [E|E].
      * subst z; rewrite lookup_cons_eq in I; inversion I; subst; split; [simpl; lia|].
        intros i [<-|[]]; simpl; lia.
      * rewrite lookup_cons_neq in I by exact E.
        destruct (FS _ _ I) as [Z V]; split; [simpl; lia|].
        eapply (ids_below_mono (next_id s)); [simpl; lia|exact V].
    + split; [simpl; lia|]. split.
      * intros i [<-|[]]; simpl; lia.
      * split; [simpl; lia|]. split.
        -- intros z O; inversion O; subst.
           rewrite lookup_cons_neq; [exact LF|exact NF].
        -- split.
           ++ intro O; inversion O; subst; apply NX; assumption.
           ++ split.
              ** intros z Z.
                  change (lookup z (StoreImpl.set y (LVar (next_id s, snd x))
                    (store s)) = lookup z (store s)).
                 rewrite lookup_cons_neq; [reflexivity|].
                 intro E; subst; simpl in *; lia.
              ** intros v V; apply normalizes_cons_unbound; [|exact V].
                 intros z O; inversion O; subst.
                 rewrite lookup_cons_neq; [exact LF|exact NF].
  - intros y s LE W FS X T.
    split; [exact FS|]. split; [lia|]. split; [exact T|].
    split; [exact LE|]. split; [intros z O; inversion O|].
    split; [intro O; inversion O|]. split; auto.
  - auto.
  - intros c s W FS X T.
    split; [exact FS|]. split; [lia|]. split; [exact T|].
    split; [exact I|]. split; [intros z O; inversion O|].
    split; [intro O; inversion O|]. split; auto.
  - auto.
  - auto.
  - intros a b s a' b' mid out LA IHA LB IHB W FS X T.
    apply ids_below_pair in T as [TA TB].
    destruct (IHA FS X TA) as [FM [NM [BA [SA [UA [XA [LOWA NA]]]]]]].
    destruct (IHB FM ltac:(lia) ltac:(eapply ids_below_mono; eauto))
      as [FO [NO [BB [SB [UB [XB [LOWB NB]]]]]]].
    split; [exact FO|]. split; [lia|]. split.
    + apply ids_below_pair; split; [eapply ids_below_mono; eauto|exact BB].
    + split; [simpl; auto|]. split.
      * intros y O; inversion O; subst.
        -- rewrite LOWB; [apply UA; assumption|].
           eapply (occurs_scoped a' (snd x) y); eauto.
        -- apply UB; assumption.
      * split.
        -- intro O; inversion O; subst; contradiction.
        -- split.
           ++ intros y Y; rewrite LOWB, LOWA; auto.
           ++ intros v V; apply NB, NA, V.
Qed.

Theorem lower_structure : forall x t s u out,
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    fresh_state out /\ next_id s <= next_id out /\
    ids_below (next_id out) u /\ scoped_term (snd x) u /\
    unbound_term (store out) u /\ ~ occurs x u /\
    (forall y, snd y <= snd x ->
      lookup y (store out) = lookup y (store s)) /\
    (forall v, normalizes (store s) v -> normalizes (store out) v).
Proof.
  intros x t s u out L; exact (proj1 (lower_shape_mutual x) t s _ L).
Qed.


(** Renaming one free root to another does not change tree size. *)
Definition root_rename (old fresh : variable) (v : variable) : runtime_term :=
  if variable_eq_dec v old then LVar fresh else LVar v.

Lemma root_rename_size : forall old fresh t,
    term_size (instance (root_rename old fresh) t) = term_size t.
Proof.
  intros old fresh t; induction t as [v|v|z|c|a IHa b IHb]; simpl.
  - unfold root_rename; destruct (variable_eq_dec v old); reflexivity.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

Definition rename_head old fresh (t : runtime_term) : runtime_term :=
  match t with
  | LVar v => root_rename old fresh v
  | _ => t
  end.

Lemma walk_root_rename : forall s old fresh t u,
    old <> fresh -> lookup old s = None -> lookup fresh s = None ->
    walk s t u ->
    walk (StoreImpl.set old (LVar fresh) s) t (rename_head old fresh u).
Proof.
  intros s old fresh t u Ne Old Fresh W.
  induction W; simpl.
  - unfold root_rename. destruct (variable_eq_dec x old) as [E|E].
    + subst x. eapply Walk_bound; [apply lookup_cons_eq|].
      apply Walk_free. rewrite lookup_cons_neq; [exact Fresh|congruence].
    + apply Walk_free. now rewrite lookup_cons_neq.
  - eapply Walk_bound; [|exact IHW].
    rewrite lookup_cons_neq; [exact H|]. congruence.
  - constructor.
  - constructor.
  - constructor.
Qed.

Lemma normal_root_rename : forall s old fresh t u,
    old <> fresh -> lookup old s = None -> lookup fresh s = None ->
    normal s t u ->
    normal (StoreImpl.set old (LVar fresh) s) t
      (instance (root_rename old fresh) u).
Proof.
  intros s old fresh t u Ne Old Fresh N.
  induction N; simpl.
  - pose proof (walk_root_rename _ _ _ _ _ Ne Old Fresh H) as W.
    simpl in W. unfold root_rename in *.
    destruct (variable_eq_dec x old); eapply Normal_variable; exact W.
  - eapply Normal_eigen. exact (walk_root_rename _ _ _ _ _ Ne Old Fresh H).
  - eapply Normal_constant. exact (walk_root_rename _ _ _ _ _ Ne Old Fresh H).
  - eapply Normal_pair.
    + exact (walk_root_rename _ _ _ _ _ Ne Old Fresh H).
    + exact IHN1.
    + exact IHN2.
Qed.

Corollary normal_root_rename_size : forall s old fresh t u v,
    old <> fresh -> lookup old s = None -> lookup fresh s = None ->
    normal s t u -> normal (StoreImpl.set old (LVar fresh) s) t v ->
    term_size u = term_size v.
Proof.
  intros s old fresh t u v Ne Old Fresh N N'.
  pose proof (normal_root_rename _ _ _ _ _ Ne Old Fresh N) as R.
  pose proof (normal_deterministic _ _ _ _ R N') as E.
  rewrite <- E, root_rename_size; reflexivity.
Qed.

Definition lower_preserves_size (x : variable) (t : runtime_term) (s : state)
    (r : option (runtime_term * state)) : Prop :=
  match r with
  | None => True
  | Some (_, out) =>
      fresh_state s -> fst x < next_id s -> ids_below (next_id s) t ->
      forall v a b, normal (store s) v a -> normal (store out) v b ->
        term_size a = term_size b
  end.

Lemma lower_preserves_size_mutual : forall x,
  (forall t s r, lower x t s r -> lower_preserves_size x t s r) /\
  (forall t s r, lower_head x t s r -> walk (store s) t t ->
    lower_preserves_size x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_preserves_size; simpl.
  - intros t s u r W L IH. destruct r as [[v out]|]; simpl; auto.
    intros FS X T. apply IH.
    + eapply walk_head_stable; exact W.
    + exact FS.
    + exact X.
    + eapply walk_ids_below; eauto.
  - auto.
  - intros; eapply normal_deterministic in H3; eauto; now subst.
  - intros y s NE LT W FS X T v a b A B.
    assert (Y : fst y < next_id s) by (apply T; simpl; auto).
    assert (LY : lookup y (store s) = None)
      by (eapply walk_variable_free; exact W).
    assert (LF : lookup (next_id s, snd x) (store s) = None).
    { eapply lookup_above_bound; [exact FS|simpl; lia]. }
    eapply (normal_root_rename_size (store s) y (next_id s, snd x)
      v a b); try exact LY; try exact LF; try exact A; try exact B.
    intro E; apply (f_equal fst) in E; simpl in E; lia.
  - intros; eapply normal_deterministic in H3; eauto; now subst.
  - auto.
  - intros; eapply normal_deterministic in H3; eauto; now subst.
  - auto.
  - auto.
  - intros a b s a' b' mid out LA IHA LB IHB W FS X T v p q P Q.
    apply ids_below_pair in T as [TA TB].
    destruct (lower_structure x a s a' mid LA FS X TA)
      as [FM [NM [_ [_ [_ [_ [_ Preserve]]]]]]].
    destruct (Preserve v (ex_intro _ p P)) as [m M].
    transitivity (term_size m).
    + eapply IHA; eauto.
    + eapply IHB; eauto using ids_below_mono; try lia.
Qed.

Theorem lower_normal_size : forall x t s u out,
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    forall v a b, normal (store s) v a -> normal (store out) v b ->
      term_size a = term_size b.
Proof.
  intros x t s u out L.
  exact (proj1 (lower_preserves_size_mutual x) t s _ L).
Qed.

Theorem lower_terminates : forall x t s,
    fresh_state s -> store_normalizes (store s) ->
    fst x < next_id s -> ids_below (next_id s) t ->
    exists r, lower x t s r.
Proof.
  intros x t s FS SN X T.
  destruct (store_normalizes_term _ SN t) as [u N].
  remember (term_size u) as n eqn:Size.
  revert x t s u FS SN X T N Size.
  induction n using lt_wf_ind.
  intros x t s u FS SN X T N Size.
  inversion N as [t0 y W | t0 y W | t0 c W |
                  t0 a b a' b' W A B]; subst.
  - destruct (variable_eq_dec y x) as [E|E].
    + subst y. exists None. eapply Lower_walk; [exact W|constructor].
    + destruct (le_gt_dec (snd y) (snd x)) as [LE|GT].
      * exists (Some (LVar y, s)). eapply Lower_walk; [exact W|].
        now apply Lower_variable.
      * exists (Some (LVar (next_id s, snd x),
                       put y (LVar (next_id s, snd x))
                         (snd (fresh (snd x) s)))).
        eapply Lower_walk; [exact W|]. apply Lower_younger; auto.
  - destruct (le_gt_dec (snd y) (snd x)) as [LE|GT].
    + exists (Some (EVar y, s)); eapply Lower_walk; [exact W|].
      now apply Lower_eigen.
    + exists None; eapply Lower_walk; [exact W|]. now apply Lower_escape.
  - exists (Some (Cst c, s)); eapply Lower_walk; [exact W|constructor].
  - assert (AB : ids_below (next_id s) (Con a b))
      by (eapply walk_ids_below; eauto).
    apply ids_below_pair in AB as [TA TB].
    assert (LA : term_size a' < term_size (Con a' b')) by (simpl; lia).
    destruct (H (term_size a') LA x a s a' FS SN X TA A eq_refl)
      as [ra Ra].
    destruct ra as [[v mid]|].
    + destruct (lower_structure x a s v mid Ra FS X TA)
        as [FM [NM [_ [_ [_ [_ [_ Preserve]]]]]]].
      assert (SM : store_normalizes (store mid)).
      { intros z q L. apply Preserve, store_normalizes_variable; exact SN. }
      destruct (Preserve b (ex_intro _ b' B)) as [b'' BM].
      assert (SZ : term_size b' = term_size b'')
        by (eapply lower_normal_size; eauto).
      assert (LB : term_size b'' < term_size (Con a' b')) by (simpl; lia).
      assert (XM : fst x < next_id mid) by lia.
      assert (TBM : ids_below (next_id mid) b)
        by (eapply (ids_below_mono (next_id s)); eauto).
      destruct (H (term_size b'') LB x b mid b'' FM SM XM TBM BM eq_refl)
        as [rb Rb].
      destruct rb as [[w out]|].
      * exists (Some (Con v w, out)); eapply Lower_walk; [exact W|].
        eapply Lower_pair_success; eauto.
      * exists None; eapply Lower_walk; [exact W|].
        eapply Lower_pair_right_failure; eauto.
    + exists None; eapply Lower_walk; [exact W|].
      now apply Lower_pair_left_failure.
Qed.


Definition lower_sound_property (x : variable) t s result : Prop :=
  match result with
  | None => True
  | Some (u, out) => forall rho, store_model rho (store out) ->
      store_model rho (store s) /\ instance rho t = instance rho u
  end.

Lemma lower_sound_mutual : forall x,
  (forall t s r, lower x t s r -> lower_sound_property x t s r) /\
  (forall t s r, lower_head x t s r -> lower_head_free s t ->
    lower_sound_property x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_sound_property; simpl; intros;
    try exact I; try (split; [assumption|reflexivity]).
  - destruct result as [[v out]|]; simpl in *; auto.
    assert (F : lower_head_free s u).
    { intros y E; subst; eapply walk_variable_free; eauto. }
    intros rho R; destruct (H F rho R) as [M E]; split; auto.
    transitivity (instance rho u); [eapply walk_instance; eauto|exact E].
  - split.
    + eapply store_model_restrict; [apply lookup_extends_cons | exact H0].
      apply H with (y := y); reflexivity.
    + change (rho y = instance rho (LVar (next_id s, snd x))).
      apply H0; apply lookup_cons_eq.
  - destruct (H0 rho H2) as [M2 E2].
    destruct (H rho M2) as [M1 E1].
    split; [exact M1|]. simpl; now rewrite E1, E2.
Qed.

Module Type LowerSearchInterface.
  Parameter search_lower : forall (x : variable) (t : runtime_term) (s : state),
    fresh_state s -> store_normalizes (store s) ->
    fst x < next_id s -> ids_below (next_id s) t ->
    {r : option (runtime_term * state) | lower x t s r}.
  Parameter search_lower_from_relation :
    forall (x : variable) (t : runtime_term) (s : state),
    (exists r, lower x t s r) ->
    {r : option (runtime_term * state) | lower x t s r}.
End LowerSearchInterface.

Module LowerSearch : LowerSearchInterface.

(** Timeout is deliberately not the same as a finite logical failure. *)
Inductive bounded_result (A : Type) : Type :=
| Timeout : bounded_result A
| Failure : bounded_result A
| Success : A -> bounded_result A.
Arguments Timeout {A}.
Arguments Failure {A}.
Arguments Success {A} _.

Fixpoint lower_fuel (fuel : nat) (x : variable) (t : runtime_term)
    (s : state) : bounded_result (runtime_term * state) :=
  match fuel with
  | 0 => Timeout
  | S n =>
      match walk_bounded (store s) t with
      | None => Timeout
      | Some h =>
          match h with
          | LVar y =>
              if variable_eq_dec y x then Failure
              else if le_dec (snd y) (snd x) then Success (LVar y, s)
              else let '(v, s') := fresh (snd x) s in
                   Success (v, put y v s')
          | EVar y =>
              if le_dec (snd y) (snd x) then Success (EVar y, s)
              else Failure
          | BVar z => match z with end
          | Cst c => Success (Cst c, s)
          | Con a b =>
              match lower_fuel n x a s with
              | Timeout => Timeout
              | Failure => Failure
              | Success (a', s') =>
                  match lower_fuel n x b s' with
                  | Timeout => Timeout
                  | Failure => Failure
                  | Success (b', s'') => Success (Con a' b', s'')
                  end
              end
          end
      end
  end.

Lemma lower_fuel_walk_timeout : forall n x t s,
    walk_bounded (store s) t = None -> lower_fuel (S n) x t s = Timeout.
Proof. intros; simpl; now rewrite H. Qed.

Definition result_option {A} (r : bounded_result A) : option (option A) :=
  match r with
  | Timeout => None
  | Failure => Some None
  | Success a => Some (Some a)
  end.

Theorem lower_fuel_sound : forall n x t s r,
    result_option (lower_fuel n x t s) = Some r -> lower x t s r.
Proof.
  induction n as [|n IH]; intros x t s r H; [discriminate|].
  simpl in H.
  destruct (walk_bounded (store s) t) as [h|] eqn:W; [|discriminate].
  apply walk_bounded_sound in W. eapply Lower_walk; [exact W|].
  destruct h as [y|y|z|c|a b].
  - destruct (variable_eq_dec y x) as [E|E].
    + subst; inversion H; constructor.
    + destruct (le_dec (snd y) (snd x)) as [L|L].
      * inversion H; subst; now constructor.
      * inversion H; subst; apply Lower_younger; [exact E|lia].
  - destruct (le_dec (snd y) (snd x)) as [L|L].
    + inversion H; subst; now constructor.
    + inversion H; subst; apply Lower_escape; lia.
  - destruct z.
  - inversion H; subst; constructor.
  - destruct (lower_fuel n x a s) as [| |[a' s']] eqn:A;
      try discriminate.
    + inversion H; subst; apply Lower_pair_left_failure.
      eapply IH; rewrite A; reflexivity.
    + destruct (lower_fuel n x b s') as [| |[b' s'']] eqn:B;
        try discriminate.
      * inversion H; subst; eapply Lower_pair_right_failure.
        -- eapply IH; rewrite A; reflexivity.
        -- eapply IH; rewrite B; reflexivity.
      * inversion H; subst; eapply Lower_pair_success.
        -- eapply IH; rewrite A; reflexivity.
        -- eapply IH; rewrite B; reflexivity.
Qed.

Lemma lower_fuel_monotone : forall n m x t s r,
    n <= m -> result_option (lower_fuel n x t s) = Some r ->
    lower_fuel m x t s = lower_fuel n x t s.
Proof.
  induction n as [|n IH]; intros m x t s r Le H; [discriminate|].
  destruct m as [|m]; [lia|]. simpl in *.
  destruct (walk_bounded (store s) t) as [h|] eqn:W; [|discriminate].
  destruct h as [y|y|z|c|a b]; try reflexivity.
  - destruct (lower_fuel n x a s) as [| |[a' s']] eqn:A;
      try discriminate.
    + rewrite (IH m x a s None) by (try lia; rewrite A; reflexivity).
      now rewrite A.
    + rewrite (IH m x a s (Some (a', s'))) by
        (try lia; rewrite A; reflexivity).
      rewrite A.
      destruct (lower_fuel n x b s') as [| |[b' s'']] eqn:B;
        try discriminate.
      * rewrite (IH m x b s' None) by (try lia; rewrite B; reflexivity).
        now rewrite B.
      * rewrite (IH m x b s' (Some (b', s''))) by
          (try lia; rewrite B; reflexivity).
        now rewrite B.
Qed.

Definition lower_head_fuel_complete (x : variable) (t : runtime_term)
    (s : state) (r : option (runtime_term * state)) : Prop :=
  exists n, forall m, n <= m -> walk_bounded (store s) t = Some t ->
    result_option (lower_fuel (S m) x t s) = Some r.

Lemma lower_fuel_complete_mutual : forall x,
    (forall t s r, lower x t s r ->
       exists n, result_option (lower_fuel n x t s) = Some r) /\
    (forall t s r, lower_head x t s r ->
       lower_head_fuel_complete x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_head_fuel_complete.
  - intros t s u r W H [n IH].
    pose proof (walk_bounded_complete _ _ _ W) as WK.
    pose proof (walk_bounded_complete _ _ _
      (walk_head_stable _ _ _ W)) as WJ.
    exists (S n). simpl.
    specialize (IH n (Nat.le_refl n) WJ).
    simpl in IH. rewrite WJ in IH. rewrite WK.
    exact IH.
  - intros s; exists 0; intros m _ W; simpl; rewrite W.
    destruct (variable_eq_dec x x) as [_|NE]; [reflexivity|].
    exfalso; apply NE; reflexivity.
  - intros y s NE LE; exists 0; intros m _ W; simpl; rewrite W.
    destruct (variable_eq_dec y x); [contradiction|].
    destruct (le_dec (snd y) (snd x)); [reflexivity|contradiction].
  - intros y s NE LT; exists 0; intros m _ W; simpl; rewrite W.
    destruct (variable_eq_dec y x); [contradiction|].
    destruct (le_dec (snd y) (snd x)); [lia|reflexivity].
  - intros y s LE; exists 0; intros m _ W; simpl; try rewrite W.
    destruct (le_dec (snd y) (snd x)); [reflexivity|contradiction].
  - intros y s LT; exists 0; intros m _ W; simpl; try rewrite W.
    destruct (le_dec (snd y) (snd x)); [lia|reflexivity].
  - intros c s; exists 0; intros m _ W; simpl; now rewrite W.
  - intros a b s H [n N]; exists n; intros m LE W; simpl; try rewrite W.
    rewrite (lower_fuel_monotone n m x a s None LE N).
    destruct (lower_fuel n x a s) as [| |[u st]]; simpl in N;
      try discriminate; reflexivity.
  - intros a b s a' s' H [n N] H' [k K].
    exists (Nat.max n k); intros m LE W; simpl; try rewrite W.
    rewrite (lower_fuel_monotone n m x a s (Some (a', s'))) by
      (try lia; exact N).
    destruct (lower_fuel n x a s) as [| |[u st]]; simpl in N;
      try discriminate.
    inversion N; subst u st.
    rewrite (lower_fuel_monotone k m x b s' None) by
      (try lia; exact K).
    destruct (lower_fuel k x b s') as [| |[u st]]; simpl in K;
      try discriminate; reflexivity.
  - intros a b s a' b' s' s'' H [n N] H' [k K].
    exists (Nat.max n k); intros m LE W; simpl; try rewrite W.
    rewrite (lower_fuel_monotone n m x a s (Some (a', s'))) by
      (try lia; exact N).
    destruct (lower_fuel n x a s) as [| |[u st]]; simpl in N;
      try discriminate.
    inversion N; subst u st.
    rewrite (lower_fuel_monotone k m x b s' (Some (b', s''))) by
      (try lia; exact K).
    destruct (lower_fuel k x b s') as [| |[v st]]; simpl in K;
      try discriminate.
    inversion K; subst v st; reflexivity.
Qed.

Theorem lower_fuel_complete : forall x t s r,
    lower x t s r ->
    exists n, result_option (lower_fuel n x t s) = Some r.
Proof. intros; eapply (proj1 (lower_fuel_complete_mutual x)); eauto. Qed.

(** The bound applies equally to successful derivations and finite failures. *)
Corollary lower_fuel_complete_above : forall x t s r,
    lower x t s r -> exists n, forall m, n <= m ->
      result_option (lower_fuel m x t s) = Some r.
Proof.
  intros x t s r H.
  destruct (lower_fuel_complete x t s r H) as [n N].
  exists n; intros m LE.
  rewrite (lower_fuel_monotone n m x t s r LE N); exact N.
Qed.

Corollary lower_fuel_complete_failure : forall x t s,
    lower x t s None -> exists n, forall m, n <= m ->
      lower_fuel m x t s = Failure.
Proof.
  intros x t s H.
  destruct (lower_fuel_complete_above x t s None H) as [n N].
  exists n; intros m LE; specialize (N m LE).
  destruct (lower_fuel m x t s) as [| |[u st]]; simpl in N;
    try discriminate; reflexivity.
Qed.

Corollary lower_fuel_terminates : forall x t s,
    fresh_state s -> store_normalizes (store s) ->
    fst x < next_id s -> ids_below (next_id s) t ->
    exists n r, result_option (lower_fuel n x t s) = Some r.
Proof.
  intros x t s FS SN X T.
  destruct (lower_terminates x t s FS SN X T) as [r R].
  destruct (lower_fuel_complete x t s r R) as [n N].
  exists n, r; exact N.
Qed.

(** Search only for a completed computation: Timeout is not failure. *)
Definition lower_fuel_done (n : nat) (x : variable) (t : runtime_term)
    (s : state) : Prop :=
  result_option (lower_fuel n x t s) <> None.

Definition lower_fuel_done_dec (x : variable) (t : runtime_term)
    (s : state) (n : nat) :
    {lower_fuel_done n x t s} + {~ lower_fuel_done n x t s}.
Proof.
  unfold lower_fuel_done.
  destruct (result_option (lower_fuel n x t s));
    [left; discriminate | right; auto].
Defined.

Lemma lower_fuel_done_exists : forall x t s,
    fresh_state s -> store_normalizes (store s) ->
    fst x < next_id s -> ids_below (next_id s) t ->
    exists n, lower_fuel_done n x t s.
Proof.
  intros x t s FS SN X T.
  destruct (lower_fuel_terminates x t s FS SN X T) as [n [r R]].
  exists n. unfold lower_fuel_done. rewrite R. discriminate.
Qed.

Definition search_lower_fuel (x : variable) (t : runtime_term) (s : state)
    (FS : fresh_state s) (SN : store_normalizes (store s))
    (X : fst x < next_id s) (T : ids_below (next_id s) t) :
    {n : nat | lower_fuel_done n x t s} :=
  constructive_indefinite_description_nat
    (fun n => lower_fuel_done n x t s) (lower_fuel_done_dec x t s)
    (lower_fuel_done_exists x t s FS SN X T).

Definition search_lower (x : variable) (t : runtime_term) (s : state)
    (FS : fresh_state s) (SN : store_normalizes (store s))
    (X : fst x < next_id s) (T : ids_below (next_id s) t) :
    {r : option (runtime_term * state) | lower x t s r}.
Proof.
  destruct (search_lower_fuel x t s FS SN X T) as [n Done].
  unfold lower_fuel_done in Done.
  destruct (result_option (lower_fuel n x t s)) as [r|] eqn:R.
  - exists r. eapply lower_fuel_sound; exact R.
  - exfalso; apply Done; reflexivity.
Defined.

(** A relational termination certificate is sufficient even without the
    stronger freshness and normalization hypotheses used by [search_lower]. *)
Definition search_lower_from_relation (x : variable) (t : runtime_term)
    (s : state) (H : exists r, lower x t s r) :
    {r : option (runtime_term * state) | lower x t s r}.
Proof.
  assert (Exists : exists n, lower_fuel_done n x t s).
  { destruct H as [r R].
    destruct (lower_fuel_complete x t s r R) as [n N].
    exists n. unfold lower_fuel_done. rewrite N. discriminate. }
  destruct (constructive_indefinite_description_nat
    (fun n => lower_fuel_done n x t s) (lower_fuel_done_dec x t s) Exists)
    as [n Done].
  unfold lower_fuel_done in Done.
  destruct (result_option (lower_fuel n x t s)) as [r|] eqn:R.
  - exists r. eapply lower_fuel_sound; exact R.
  - exfalso; apply Done; reflexivity.
Defined.

End LowerSearch.
Export LowerSearch.

Theorem lower_iff_search_lower : forall x t s FS SN X T r,
    lower x t s r <-> proj1_sig (search_lower x t s FS SN X T) = r.
Proof.
  intros x t s FS SN X T r; split.
  - intro H. eapply lower_deterministic;
      [exact (proj2_sig (search_lower x t s FS SN X T))|exact H].
  - intro E. rewrite <- E.
    exact (proj2_sig (search_lower x t s FS SN X T)).
Qed.
