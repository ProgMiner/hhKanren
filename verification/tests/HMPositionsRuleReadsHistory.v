From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Positions.HMPositionsFamily
  HM.Positions.HMPositionsFresh HM.Positions.HMPositionsRawContext
  HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalTelescope
  HM.Positions.HMPositionsRulePayload HM.Positions.HMPositionsRulePhase
  HM.Positions.HMPositionsRuleLiteral
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

Require Import HM.Positions.HMPositionsRuleReads.
Require Import tests.HMPositionsFamilyHistory.
Require Import tests.HMPositionsIndexedHistory.

(** * Специализации старого семейства с фиксированным корнем *)

(** Свойство чтения выполняется для каждой достижимой позиции. *)
Theorem hm_complete_reachable_reads :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_reads_position p.
Proof.
  intros e t old level alpha rho p Reach.
  assert (Control : forall p,
    hm_indexed_family e t old level alpha rho p -> hm_family_position_control p).
  { intros. eapply hm_family_reachable_position_control; eauto. }
  unfold hm_indexed_family in Reach. induction Reach.
  - split; [apply hm_complete_reads_program|exact I].
  - eapply hm_complete_reads_step; eauto.
Qed.
