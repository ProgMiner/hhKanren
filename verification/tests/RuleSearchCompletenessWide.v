From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Pure.PureSemanticsSolution.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureSolution
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.RuleTranslationContext Pure.Search.PureSearchCompleteness
  Rule.Reduction.Ranked.RuleReductionRankedSyntax.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RC := RuleReductionRankedSyntax.

Require Import Rule.Search.Completeness.RuleSearchCompletenessRankedTransport.
Require Export tests.RuleSearchCompletenessWideLifting.

(** * Условная полнота по широкому ранговому контракту

    Итог соединяет семантический источник конечного помеченного вывода с
    широким взаимным lifting. Граница вывода подбирается для данного решения
    и может превышать счётчик поиска; это существенно для решений, образы
    которых содержат новые имена. *)

(** Для корректного листа явно предполагаются [symbolic_invariant],
    [ranked_symbolic_invariant_wide] и операционное [matching_well_formed].
    Заданное [rho] должно быть [scoped_instance] и [store_model] исходного
    store; [open_solution_valid] требует истинности переведённой секвенции
    при этом решении во всех моделях Крипке и допустимых оценках.

    Для каждого такого [rho] и каждого заданного исполнения существует
    встречающийся в нём ответ [out], представляющий [rho] ниже исходного
    счётчика с некоторым scoped-остатком, моделирующим store ответа.
    И [out], и остаток могут зависеть от [rho]: один ответ для всех решений
    не утверждается. Это направление полноты не следует путать с покрытием
    решений отдельного ответа в теореме корректности. Завершение потока не
    утверждается. Дополнительная корректность преобразованной секвенции на
    [next_id] не предполагается; используется широкий взаимный lifting. *)
Theorem ranked_wide_kripke_completeness :
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s rho tr,
  RS.leaf_wf ctx env level g s ->
  symbolic_invariant g ctx ->
  ranked_symbolic_invariant_wide g ctx ->
  matching_well_formed (RS.RLeaf ctx env level g s) ->
  store_model rho (store s) -> scoped_instance rho ->
  PureSemanticsSolution.open_solution_valid
    (RuleTranslationContext.translate_context ctx) env
    (RuleTranslation.translate_goal g) rho ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level g s rho tr W Old Wide Match Model Scoped Valid Exec.
  destruct (ranked_wide_semantic_source B ctx env level g s rho W Scoped Valid)
    as [bound [h [rank [Bound U]]]].
  eapply (proj1 (ranked_wide_conditional_lifting_mutual B g ctx Old Wide rank h));
    try eassumption.
  - apply Reach_root.
  - intros c I. now apply Reach_program.
Qed.
