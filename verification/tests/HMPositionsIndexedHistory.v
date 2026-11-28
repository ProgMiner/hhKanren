From Stdlib Require Import List Sorting.Permutation.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Positions.HMPositionsFresh
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

Require Import tests.HMPositionsIndexedFixedRule.
Require Import Substitution.SubstitutionCanonical.

(** * Специализации старого семейства с фиксированным корнем *)

(** Любое допустимое уточнение цели порождает переход [exists] к
    непосредственно вложенному [rule], причём вход [alpha] не изменяется.
    Новая переменная свежа относительно старых образов на всех уровнях. *)
Theorem hm_indexed_exists_direct_rule :
    forall B ctx (env : environment B) old level alpha rho rho'
      (q : RF.goal (option B)) n (a : RF.goal (RF.binders n (option B)))
      (d : RF.clause (RF.binders n (option B))) k,
    symbolic_canonical_shape old alpha ->
    scoped_instance rho' -> same_below old rho rho' ->
    (forall x, x <> (old, level) -> rho' x = rho x) ->
    guided_indexed_step
      (Guided_indexed_goal B ctx env old level alpha rho
        (RF.GExists (RF.GRule q n a d k)))
      (Guided_indexed_goal (option B) ctx
        (extend_environment (LVar (old, level)) env) (S old) level
        alpha rho' (RF.GRule q n a d k)) /\
    symbolic_canonical_shape (S old) alpha /\
    alpha (old, level) = LVar (old, level) /\
    (forall x, fst x < old -> ~ In old (term_ids (alpha x))).
Proof.
  intros B ctx env old level alpha rho rho' q n a d k C S Same Frame.
  split.
  - now apply GI_exists.
  - destruct (hm_canonical_exists_fresh old level alpha C) as [Fresh [Old _]].
    destruct (hm_canonical_exists_environment B env old level alpha C)
      as [Canonical _].
    auto.
Qed.

(** Исходная секвенция HM служит корнем минимального семейства. *)
Definition hm_indexed_family (e t : runtime_term) old level alpha rho :
    guided_indexed_family :=
  guided_indexed_reachable
    (Guided_indexed_goal Empty_set hm_context closed_environment old level
      alpha rho (hm_query e t)).

(** После eigen-квантора и непосредственно следующего существования
    настоящий узел [let] использует для типа RHS свежую логическую
    переменную. Эти два административных перехода не изменяют [alpha]. *)
Theorem hm_indexed_let_fresh_rhs :
    forall B ctx
      (env : environment (option (option (option (option B)))))
      old level alpha rho,
    symbolic_canonical_shape old alpha -> scoped_instance rho ->
    let env1 := extend_environment (EVar (old, S level)) env in
    let env2 := extend_environment (LVar (S old, S level)) env1 in
    guided_indexed_step
      (Guided_indexed_goal _ ctx env old level alpha rho hm_indexed_let_body)
      (Guided_indexed_goal _ ctx env1 (S old) (S level) alpha rho
        (RF.GExists
          (RF.GRule (typeof v5 v3 v0) 1
            (typeof v6 v4 v0) (binding_fact v2 v0)
            (typeof v4 (hcons v1 v3) v2)))) /\
    guided_indexed_step
      (Guided_indexed_goal _ ctx env1 (S old) (S level) alpha rho
        (RF.GExists
          (RF.GRule (typeof v5 v3 v0) 1
            (typeof v6 v4 v0) (binding_fact v2 v0)
            (typeof v4 (hcons v1 v3) v2))))
      (Guided_indexed_goal _ ctx env2 (S (S old)) (S level) alpha rho
        (RF.GRule (typeof v5 v3 v0) 1
          (typeof v6 v4 v0) (binding_fact v2 v0)
          (typeof v4 (hcons v1 v3) v2))) /\
    alpha (S old, S level) = LVar (S old, S level) /\
    (forall x, fst x < S old ->
      ~ In (S old) (term_ids (alpha x))).
Proof.
  intros B ctx env old level alpha rho Canon Scope. cbn zeta.
  assert (Canon1 : symbolic_canonical_shape (S old) alpha).
  { apply (symbolic_canonical_shape_bound_mono old (S old) alpha); auto. }
  split.
  - apply GI_forall.
  - split.
    + now apply hm_indexed_exists_direct_rule_identity_target.
    + destruct (hm_canonical_exists_fresh (S old) (S level) alpha Canon1)
        as [Fresh [Old _]].
      auto.
Qed.
