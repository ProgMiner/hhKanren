From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Positions.HMPositionsFamily
  HM.Lexical.HMLexicalEnvironment
  HM.Lexical.HMLexicalTelescope HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsLinear HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsObservation
  HM.Reconstruction.HMReconstructionRoot
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.
Module SG := RulePreparationSymbolicGeneralization.
Module RD := RulePreparationDerive.

Require Import HM.Reconstruction.HMReconstructionLinearFrameOrigin.
Require Import tests.HMPositionsFamilyHistory.
Require Import tests.HMPositionsIndexedHistory.

(** * Специализации старого семейства с фиксированным корнем *)

(** На любой достижимой позиции все локальные кадры имеют именно это
    линейное происхождение, независимо от успешности поиска. *)
Theorem hm_application_reachable_linear_origin :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_application_position_linear_origin p.
Proof.
  intros e t old level alpha rho p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - exists [], []. split; [reflexivity|constructor].
  - eapply hm_application_step_linear_origin; [exact H| |exact IHReach].
    eapply hm_family_reachable_position_fresh. exact Reach.
Qed.

(** Корень без внешних схем получает общие кадры из сырой истории. *)
Theorem hm_application_reachable_common_frames :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    exists names locals frames,
      hm_family_position_context p = locals ++ hm_context /\
      hm_application_linear_origin names locals /\
      hm_layout_stack_linear frames /\
      forall theta,
        hm_constraint_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_observed_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_lexical_stack names
          (marked_solution_context theta (marked_translate_context locals)).
Proof.
  intros. apply hm_application_origin_common_frames.
  eapply hm_application_reachable_linear_origin; eauto.
Qed.
