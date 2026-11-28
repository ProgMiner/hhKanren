From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Positions.HMPositionsRulePhase
  HM.Positions.HMPositionsRuleLiteral
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsRulePhaseHistory.
Require Import Substitution.SubstitutionCanonical.

(** * Граница буквального достижимого правила *)

(** Данные, не зависящие от типа окружения, извлекаются из ограниченного
    ребра непосредственно. Равенство исходной и новой целевых оценок
    при этом не требуется. *)
Lemma hm_complete_literal_edge_raw_boundary :
    forall base ctx
      (env : environment
        (option (option (option (option (option (option base)))))))
      old level alpha rho parent,
    hm_complete_bounded_exists_edge parent
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule base)) ->
    exists slot,
      old = S (fst slot) /\ snd slot = level /\
      RF.context_wf (fst slot) level ctx /\
      symbolic_canonical_shape (fst slot) alpha /\
      alpha slot = LVar slot /\
      (forall x, fst x < fst slot -> ~ In (fst slot) (term_ids (alpha x))).
Proof.
  intros base ctx env old level alpha rho parent Edge.
  inversion Edge; subst.
  exists (old0, level). simpl.
  split; [reflexivity|]. split; [reflexivity|].
  split; [assumption|]. split; [assumption|]. split; assumption.
Qed.

(** Для буквального правила те же границы следуют из достижимости при
    корректном исходном запросе, без требования его ground-формы. *)
Theorem hm_complete_reachable_literal_raw_boundary :
    forall e t root_old root_level root_alpha root_rho base ctx
      (env : environment
        (option (option (option (option (option (option base)))))))
      old level alpha rho,
    RF.goal_wf root_old root_level (hm_query e t) ->
    symbolic_canonical_shape root_old root_alpha ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule base)) ->
    exists slot,
      old = S (fst slot) /\ snd slot = level /\
      RF.context_wf (fst slot) level ctx /\
      symbolic_canonical_shape (fst slot) alpha /\
      alpha slot = LVar slot /\
      (forall x, fst x < fst slot -> ~ In (fst slot) (term_ids (alpha x))).
Proof.
  intros e t root_old root_level root_alpha root_rho base ctx env old level
    alpha rho RootWF RootCanon Reach.
  destruct (hm_complete_reachable_rule_bounded_edge
    e t root_old root_level root_alpha root_rho _ RootWF RootCanon Reach I)
    as (parent & Parent & Edge).
  eapply hm_complete_literal_edge_raw_boundary; exact Edge.
Qed.

(** Та же свежесть записывается в форме отношения вхождения, используемой
    контрактом покрытия; ограничения на образы целевой оценки не вводятся. *)
Corollary hm_complete_reachable_literal_cover_boundary :
    forall e t root_old root_level root_alpha root_rho base ctx
      (env : environment
        (option (option (option (option (option (option base)))))))
      old level alpha rho,
    RF.goal_wf root_old root_level (hm_query e t) ->
    symbolic_canonical_shape root_old root_alpha ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule base)) ->
    exists slot,
      old = S (fst slot) /\ snd slot = level /\
      RF.context_wf (fst slot) level ctx /\
      symbolic_canonical_shape (fst slot) alpha /\
      alpha slot = LVar slot /\
      (forall x, fst x < fst slot -> ~ occurs slot (alpha x)).
Proof.
  intros e t root_old root_level root_alpha root_rho base ctx env old level
    alpha rho RootWF RootCanon Reach.
  destruct (hm_complete_reachable_literal_raw_boundary
    e t root_old root_level root_alpha root_rho base ctx env old level
    alpha rho RootWF RootCanon Reach)
    as (slot & Old & Level & Context & Canon & Fixed & Avoid).
  exists slot. split; [exact Old|]. split; [exact Level|].
  split; [exact Context|]. split; [exact Canon|]. split; [exact Fixed|].
  intros x Below Occurs. apply (Avoid x Below).
  now apply occurs_id_in_term_ids in Occurs.
Qed.
