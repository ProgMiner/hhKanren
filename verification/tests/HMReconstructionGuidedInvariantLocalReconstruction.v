From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalReplay
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  Unification.Unification Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.

(** * Явная граница обратной реконструкции запроса *)

(** Контракт обратной реконструкции из одного фиксированного layout.
    Он является определением обязательства, а не доказательством его
    истинности или предпосылкой готового ответа поиска.

    [work] строится только по ground-выражению и сырому стеку кадров;
    его модель [pi] может иметь произвольные scoped first-order образы.
    Отдельно указаны точное совпадение раскрытого атома и сохранённой
    среды, лексическая интерпретация кадров при [pi] и исходный ранговый
    вывод при [rho]. Последний задаёт ограничение ранга результата, но
    не предполагает выводимость запроса при [pi].

    Сырые корректности контекста, окружения и цели, а также scoped-остаток
    с факторизацией обязательны. Без первых трёх образ контекста может
    содержать неограниченные идентификаторы даже для произвольного типа
    связующих. Без факторизации исходная и принципиальная оценки могут
    типизировать различные выражения разной ранговой сложности: при
    [old = 1] и тождественной [alpha] одна оценка может послать логическую
    переменную выражения в [hint], другая — в [hlet hint hint], несмотря на
    одинаковый целочисленный тип. Первая допускает нулевой ранг, тогда как
    для второй требуется ненулевой ранг. *)
Definition hm_single_layout_ranked_query_reconstruction : Prop :=
  forall B (env : environment B) ctx
    (expr ns typ : term B) old n level alpha rho pi delta
    names frames local value target start out bound hq rq rk,
    RF.context_wf old level ctx ->
    environment_wf old level env ->
    RF.goal_wf old level (RF.GAtom hm_typeof (args3 expr ns typ)) ->
    symbolic_canonical_shape old alpha ->
    old + n <= start ->
    scoped_instance rho -> guided_absorbs rho alpha ->
    scoped_instance pi -> guided_absorbs pi alpha ->
    scoped_instance delta -> SI.symbolic_factor (old + n) rho pi delta ->
    hm_ground_expression value ->
    hm_layout_expr frames value target start level out ->
    equations_model pi (hm_layout_work out) ->
    marked_solution_context pi (marked_translate_context ctx) =
      local ++ marked_solution_context pi (marked_translate_context hm_context) ->
    hm_constraint_stack pi names frames local ->
    hm_lexical_stack names local ->
    (forall key c, In (hm_cfact key c) frames ->
      hm_layout_linear_fact key (marked_env c) (marked_body c)) ->
    subst_logical pi (apply_bound_env env (args3 expr ns typ)) =
      args3 value (hm_names names) (subst_logical pi target) ->
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))) ->
    exists hpi rpi bpi,
      old + n <= bpi /\ start <= bpi /\ rpi < S (Nat.max rq rk) /\
      ranked_uniform hpi rpi bpi level
        (marked_solution_context pi (marked_translate_context ctx)) B
        (solution_environment pi env)
        (marked_solution_goal pi
          (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))).
