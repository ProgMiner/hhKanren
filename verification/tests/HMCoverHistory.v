From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Positions.HMPositionsFamily
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalTelescope
  HM.Constraints.HMConstraintsLocalPrincipal
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsObservation
  Unification.Unification Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.

Require Import HM.Cover.HMCover.
Require Import tests.HMPositionsFamilyHistory.
Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsIndexedFixedRule.
Require Import Substitution.SubstitutionCanonical.

(** * Специализации старого семейства с фиксированным корнем *)

(** Два административных шага настоящего [let] дают свежий типовой слот
    и новый eigen-ключ до входа в [rule]. Каноничность предъявляется на
    границе до выделения слота, а не только на последующей границе.
    Этот результат не утверждает свойств matcher или layout. *)
Theorem hm_cover_reachable_let_allocation :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment (option (option (option (option B)))))
      old level alpha rho,
    symbolic_canonical_shape root_old root_alpha ->
    scoped_instance rho ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env old level alpha rho hm_indexed_let_body) ->
    let slot := (S old, S level) in
    let key := (old, S level) in
    let env' := extend_environment (LVar slot)
      (extend_environment (EVar key) env) in
    exists names locals,
      ctx = locals ++ hm_context /\
      hm_family_origin_stack names locals /\ ~ In key names /\
      symbolic_canonical_shape (fst slot) alpha /\
      alpha slot = LVar slot /\
      (forall x, fst x < fst slot -> ~ occurs slot (alpha x)) /\
      apply_bound_env env' v0 = LVar slot /\ env' (Some None) = EVar key /\
      hm_indexed_family e t root_old root_level root_alpha root_rho
        (Guided_indexed_goal _ ctx env' (S (S old)) (S level) alpha rho
          (RF.GRule (typeof v5 v3 v0) 1 (typeof v6 v4 v0)
            (binding_fact v2 v0) (typeof v4 (hcons v1 v3) v2))).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level alpha rho
    Canon Scope Reach. cbn zeta.
  pose proof (hm_family_reachable_input_canonical e t root_old root_level
    root_alpha root_rho Canon _ Reach) as Input.
  cbn [hm_family_input_canonical] in Input.
  destruct (hm_indexed_let_fresh_rhs B ctx env old level alpha rho Input Scope)
    as [First [Second [Fixed Absent]]].
  destruct (hm_family_reachable_position_origin e t root_old root_level
    root_alpha root_rho _ Reach) as [names [locals [Context Origin]]].
  cbn [hm_family_position_context] in Context.
  assert (Fresh : ~ In (old, S level) names).
  { eapply hm_family_reachable_forall_fresh_raw_stack;
      [exact Reach|exact Context|now apply hm_family_origin_is_raw]. }
  exists names, locals. split; [exact Context|].
  split; [exact Origin|]. split; [exact Fresh|].
  split.
  - apply (symbolic_canonical_shape_bound_mono old (S old) alpha); [lia|exact Input].
  - split; [exact Fixed|]. split.
    + intros x X Occurs.
      eapply (Absent x X). now apply occurs_id_in_term_ids in Occurs.
    + split; [reflexivity|]. split; [reflexivity|].
      eapply guided_indexed_reachable_step; [|exact Second].
      eapply guided_indexed_reachable_step; eauto.
Qed.
