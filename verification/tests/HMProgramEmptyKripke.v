From Stdlib Require Import List Sorting.Permutation.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Positions.HMPositionsFresh Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant Kripke Store Streams
  Substitution.Substitution Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics Pure.PureSemanticsContext
  HM.Program.HMProgramMatchingControl Rule.Search.RuleSearch Rule.RuleTranslationContext
  Rule.Search.RuleSearchSoundness Rule.Search.Completeness.RuleSearchCompleteness
  Rule.RuleTranslation Pure.PureSemantics Pure.PureSemanticsBounded
  Pure.Uniform.PureUniformTransport HM.Reconstruction.HMReconstructionRoot
  HM.Reconstruction.HMReconstructionRootResult
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction.
Require Rule.RuleFormulas.
Import ListNotations.

Require Import tests.HMPositionsIndexedHistory.
Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RB := RuleTranslationContext.
Module RT := RuleTranslation.
Module UR := RuleReductionSyntacticUniformReduction.
Module SB := RuleReductionSyntacticStreamBridge.

(** * Семантические специализации HM с пустым префиксом *)

(** Корень принадлежит семейству без предположений о выводимости. *)
Lemma hm_indexed_family_root : forall e t old level alpha rho,
    guided_indexed_root (hm_indexed_family e t old level alpha rho)
      Empty_set hm_context closed_environment old level alpha rho (hm_query e t).
Proof. intros. constructor. Qed.

(** Минимальное семейство замкнуто по всем индексированным переходам,
    включая все допустимые символические уточнения. Это утверждение
    о форме путей, а не о достижимости соответствующих ответов поиска. *)
Lemma hm_indexed_family_closed : forall e t old level alpha rho,
    guided_indexed_closed (hm_indexed_family e t old level alpha rho).
Proof.
  unfold guided_indexed_closed. intros.
  eapply guided_indexed_reachable_step; eauto.
Qed.

(** При индексированном guiding-инварианте всякая трасса исполнения
    содержит ответ, представляющий заданное допустимое решение на всей
    старой границе и на всех уровнях. Существование ответа заранее не
    предполагается. *)
Theorem hm_program_guided_kripke_completeness :
    forall e t level s (N : store_normalizes (store s)) rho tr,
    guided_indexed_invariant
      (hm_indexed_family e t (next_id s) level
        (normal_substitution (store s) N) rho) ->
    RS.leaf_wf hm_context closed_environment level (hm_query e t) s ->
    store_model rho (store s) -> scoped_instance rho ->
    open_solution_valid (RB.translate_context hm_context) closed_environment
      (RT.translate_goal (hm_query e t)) rho ->
    RS.executes
      (RS.RRunning (RS.RLeaf hm_context closed_environment level
        (hm_query e t) s)) tr ->
    exists out, in_stream (RS.RAnswer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros e t level s N rho tr Invariant WF Model Scoped Valid Exec.
  eapply guided_indexed_kripke_completeness; eauto using
    guided_indexed_protocol_from_closed, hm_indexed_family_closed,
    hm_indexed_family_root.
  unfold hm_query in *.
  apply hm_matching_root_well_formed; [apply hm_matching_program_safe|exact WF].
Qed.

(** Каждый уже выданный ответ семантически корректен во всех моделях
    Крипке и при всех допустимых оценках, реализующих выходной store.
    Это отдельное направление не зависит от guiding-инварианта. *)
Theorem hm_program_answer_kripke_sound :
    forall e t level s out tr (M : kripke_model) w
      (valuation : valuation M Empty_set),
    RS.leaf_wf hm_context closed_environment level (hm_query e t) s ->
    RS.executes
      (RS.RRunning (RS.RLeaf hm_context closed_environment level
        (hm_query e t) s)) tr ->
    in_stream (RS.RAnswer out) tr ->
    valuation_in M w valuation -> realizes M valuation (store out) ->
    rule_forces_context M w valuation hm_context ->
    RS.state_wf out /\ realizes M valuation (store s) /\
    RT.rule_forces_goal M w
      (environment_valuation M valuation closed_environment) (hm_query e t).
Proof.
  intros e t level s out tr M w valuation WF Exec Answer In Model Context.
  eapply rule_execution_semantic_sound; eauto.
Qed.

(** Поточечно соответствующие замыкания истинны одновременно. *)
Lemma hm_kripke_pointwise_closure :
    forall (M : kripke_model) w (v : valuation M Empty_set) a b,
    lifting_closure_rel a b ->
    (forces_closure M w v a <-> forces_closure M w v b).
Proof.
  intros M w v a b Related. destruct Related as [B c e e' Agree].
  unfold forces_closure. simpl.
  apply (proj2 (forcing_pointwise M)); intros; simpl; auto.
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
