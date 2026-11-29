From Stdlib Require Import List.
Import ListNotations.
Require Import Terms HM.Program.HMProgram
  HM.Positions.HMPositionsFamily HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalTelescope HM.Positions.HMPositionsRulePayload
  HM.Positions.HMPositionsRulePhase
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

Require Import HM.Positions.HMPositionsRuleLiteral.
Require Import tests.HMPositionsFamilyHistory.
Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsRulePhaseHistory.
Require Import Substitution.SubstitutionCanonical.

(** * Специализации старого семейства с фиксированным корнем *)

(** Буквальная форма сохраняется для всего минимального семейства. *)
Theorem hm_complete_reachable_literal_position :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_literal_position p.
Proof.
  intros e t old level alpha rho p Reach.
  assert (Control : forall p,
    hm_indexed_family e t old level alpha rho p -> hm_family_position_control p).
  { intros. eapply hm_family_reachable_position_control; eauto. }
  unfold hm_indexed_family in Reach. induction Reach.
  - split; [apply hm_complete_literal_program|exact I].
  - eapply hm_complete_literal_step; eauto.
Qed.

(** Для любого достижимого правила предъявляется базовый тип, равенство
    типа шести связующих и буквальное равенство формулы после транспорта. *)
Corollary hm_complete_reachable_literal_rule :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    hm_complete_literal_package (RF.GRule q n a d k).
Proof.
  intros. pose proof (hm_complete_reachable_literal_position
    _ _ _ _ _ _ _ H) as Shape.
  exact (proj2 (proj2 Shape)).
Qed.

(** Полная достижимая позиция правила совпадает с буквальной позицией
    покрытия при некотором базовом типе и перенесённом окружении. *)
Corollary hm_complete_reachable_literal_rule_position :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    exists base
      (env' : environment
        (option (option (option (option (option (option base))))))),
      Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k) =
      Guided_indexed_goal _ ctx env' old level alpha rho
        (hm_complete_literal_rule base).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho q n a d k Reach.
  apply hm_complete_literal_position_unpack.
  eapply hm_complete_reachable_literal_rule; exact Reach.
Qed.

(** Буквальная позиция покрытия имеет того же достижимого непосредственного
    предшественника с сырой границей, каноничностью и двумя оценками. *)
Theorem hm_complete_reachable_literal_bounded_origin :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k,
    RF.goal_wf root_old root_level (hm_query e t) ->
    symbolic_canonical_shape root_old root_alpha ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    exists base
      (env' : environment
        (option (option (option (option (option (option base))))))) parent,
      Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k) =
      Guided_indexed_goal _ ctx env' old level alpha rho
        (hm_complete_literal_rule base) /\
      hm_indexed_family e t root_old root_level root_alpha root_rho parent /\
      hm_complete_bounded_exists_edge parent
        (Guided_indexed_goal _ ctx env' old level alpha rho
          (hm_complete_literal_rule base)).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho q n a d k RootWF RootCanon Reach.
  destruct (hm_complete_reachable_literal_rule_position
    e t root_old root_level root_alpha root_rho B ctx env old level alpha rho
    q n a d k Reach) as (base & env' & Position).
  destruct (hm_complete_reachable_rule_bounded_edge
    e t root_old root_level root_alpha root_rho _ RootWF RootCanon Reach I)
    as (parent & Parent & Edge).
  exists base, env', parent. split; [exact Position|].
  split; [exact Parent|]. now rewrite <- Position.
Qed.
