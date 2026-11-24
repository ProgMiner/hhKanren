From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSolution Pure.PureSemantics
  Pure.PureSemanticsContext Pure.PureSemanticsBounded
  Pure.Uniform.PureUniformTransport Pure.Herbrand.PureHerbrandOpenCompleteness
  HM.Program.HMProgram HM.Theorem.HMTheoremProgramKripke HM.Reconstruction.HMReconstructionRoot
  HM.Reconstruction.HMReconstructionRootResult
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.Search.RuleSearch Rule.Search.RuleSearchBridge Rule.Search.RuleSearchSoundness
  Rule.RuleTranslation.

Module RS := RuleSearch.
Module RB := RuleSearchBridge.
Module RT := RuleTranslation.
Module UR := RuleReductionSyntacticUniformReduction.
Module SB := RuleReductionSyntacticStreamBridge.

(** * Покрывающий ответ и открытая общезначимость HM

    Здесь собраны вспомогательные факты для связи ответов с открытой
    общезначимостью; условная полнота сформулирована в предыдущем модуле.
    Семантические сравнения окружений остаются поточечными; равенство
    функций и экстенсиональность не используются. Ни связь с Python,
    ни завершение поиска этими фактами не утверждаются. *)

(** Поточечно соответствующие замыкания истинны одновременно. *)
Lemma hm_kripke_pointwise_closure :
    forall (M : kripke_model) w (v : valuation M Empty_set) a b,
    lifting_closure_rel a b ->
    (forces_closure M w v a <-> forces_closure M w v b).
Proof.
  intros M w v a b Related. destruct Related as [B c e e' Agree].
  unfold forces_closure. simpl.
  apply (proj2 (open_forcing_pointwise M)); intros; simpl; auto.
  now rewrite Agree.
Qed.

(** Двустороннее соответствие контекстов сохраняет их истинность. *)
Lemma hm_kripke_pointwise_context :
    forall (M : kripke_model) w (v : valuation M Empty_set) a b,
    lifting_context_rel a b ->
    (forces_context M w v a <-> forces_context M w v b).
Proof.
  intros M w v a b [Forward Back]. split; intros All.
  - apply Forall_forall. intros c Member.
    destruct (Back c Member) as (d & InD & Related).
    apply (proj1 (hm_kripke_pointwise_closure M w v d c Related)).
    now apply Forall_forall with (x := d) in All.
  - apply Forall_forall. intros c Member.
    destruct (Forward c Member) as (d & InD & Related).
    apply (proj2 (hm_kripke_pointwise_closure M w v c d Related)).
    now apply Forall_forall with (x := d) in All.
Qed.

(** Решение не меняет истинность статической программы HM: все её
    замыкания имеют пустое окружение и замкнутые программные тела. *)
Lemma hm_kripke_program_solution :
    forall (M : kripke_model) w (v : valuation M Empty_set) rho,
    forces_context M w v (solution_context rho (RB.translate_context hm_context))
    <-> forces_context M w v (RB.translate_context hm_context).
Proof.
  intros M w v rho. apply hm_kripke_pointwise_context.
  pose proof (hm_root_positions_context _ _
    (hm_final_static_program_positions rho)) as Related.
  apply erase_marked_context_pointwise in Related.
  now rewrite erase_solution_context, !erase_marked_translate_context in Related.
Qed.

(** Фактически выданный ответ корректного корневого листа имеет
    нормализуемое и scoped хранилище без предположения о модели Крипке. *)
Lemma hm_kripke_answer_state_wf :
    forall e t level s out tr,
    RS.leaf_wf hm_context closed_environment level (hm_query e t) s ->
    RS.executes (RS.RRunning
      (RS.RLeaf hm_context closed_environment level (hm_query e t) s)) tr ->
    in_stream (RS.RAnswer out) tr -> RS.state_wf out.
Proof.
  intros e t level s out tr WF Exec Answer.
  pose proof (proj1 (SB.executes_answer_iff
    (RS.RLeaf hm_context closed_environment level (hm_query e t) s)
    out tr Exec) Answer) as Emits.
  destruct (UR.emits_has_bound _ _ Emits) as [fuel Bounded].
  destruct (UR.bounded_leaf_answer_safe _ _ _ _ _ _ _ _ WF Bounded)
    as [OutWF Bound].
  exact OutWF.
Qed.
