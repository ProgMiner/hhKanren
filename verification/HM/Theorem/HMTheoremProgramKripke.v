From Stdlib Require Import List.
Require Import Terms Kripke Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemanticsContext
  Pure.Herbrand.PureHerbrandOpenCompleteness
  HM.Program.HMProgram HM.Positions.HMPositionsIndexed HM.Program.HMProgramMatchingControl
  Rule.Search.RuleSearch Rule.Search.RuleSearchBridge Rule.Search.RuleSearchSoundness
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Search.Completeness.RuleSearchCompletenessGuidedCompleteness
  Rule.RuleTranslation.

Module RS := RuleSearch.
Module RB := RuleSearchBridge.
Module RT := RuleTranslation.

(** * Поиск HM и общезначимость в моделях Крипке

    Направление полноты ниже условно: оно принимает индексированный
    guiding-инвариант HM как явную предпосылку. Семантическая корректность
    фактических ответов этого инварианта не предполагает. Эти утверждения
    сами по себе не формулируют итоговую эквивалентность и не утверждают
    завершения поиска. *)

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
    hm_indexed_family_closed, hm_indexed_family_root,
    hm_matching_root_well_formed.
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
