Require Rule.RuleTranslationContext.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Rule.RuleFormulas Rule.RuleTranslation
  Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction.
Require Rule.AnswerCoverage.PureUniformAnswerCoverage.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RT := RuleTranslation.

(** * Покрытие фактического Rule-ответа одним чистым ответом

    Локальный шаг [concrete_forward_uniform] сводит конечную цепочку
    ответа к равномерному выводу. Для заданного исполнения чистого
    перевода этот вывод даёт один ответ, выбранный до квантора по
    допустимым моделям хранилища Rule-ответа. Представление ограничено
    исходным [next_id s]. Это отдельный операционный результат, не шаг
    доказательства семантической корректности Rule. *)

(** Корректность конечного хранилища и расширение входа следуют из
    конечной цепочки; сборка равномерного вывода и покрытие применяются
    к той же канонической подстановке. *)
Theorem rule_chain_uniform_answer_coverage :
  concrete_forward_uniform ->
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s out (pure_trace : @stream PureSearch.label),
  RS.leaf_wf ctx env level g s ->
  answer_chain (RS.RLeaf ctx env level g s) out ->
  PureSearch.executes
    (PureSearch.Running
      (PureSearch.Leaf (RuleTranslationContext.translate_context ctx) env level
        (RT.translate_goal g) s)) pure_trace ->
  exists pure_out,
    in_stream (PureSearch.Answer pure_out) pure_trace /\
    forall rho, scoped_instance rho -> store_model rho (store out) ->
      represents_below (next_id s) rho pure_out.
Proof.
  intros Forward B ctx env level g s out pure_trace W Chain Ex.
  destruct (emits_has_bound _ _ (chain_sound _ _ Chain)) as [fuel E].
  destruct (bounded_leaf_answer_safe _ _ _ _ _ _ _ _ W E)
    as [[Fresh [Sout Scoped]] OutBound].
  pose proof (rule_chain_store_extends B ctx env level g s out Chain) as Ext.
  destruct (rule_answer_chain_uniform Forward B ctx env level g s out
    W Chain Sout) as [bound [Bound Uniform]].
  eapply PureUniformAnswerCoverage.uniform_answer_coverage;
    [apply RuleSearchBridge.rule_leaf_wf_translate; exact W
    |exact Scoped|exact Ext|exact Bound|exact Uniform|exact Ex].
Qed.

(** Если ответ наблюдён в данном фактическом Rule-исполнении, то для
    заданного исполнения чистого перевода выбирается один [pure_out]
    до квантора по всем подстановкам [rho], соблюдающим уровни и моделирующим
    хранилище Rule-ответа. Представление ограничено исходным [next_id s].
    Ни одно из двух исполнений данная теорема не строит. *)
Theorem rule_execution_uniform_answer_coverage :
  concrete_forward_uniform ->
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s out
    (rule_trace : @stream RS.label) (pure_trace : @stream PureSearch.label),
  RS.leaf_wf ctx env level g s ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) rule_trace ->
  in_stream (RS.RAnswer out) rule_trace ->
  PureSearch.executes
    (PureSearch.Running
      (PureSearch.Leaf (RuleTranslationContext.translate_context ctx) env level
        (RT.translate_goal g) s)) pure_trace ->
  exists pure_out,
    in_stream (PureSearch.Answer pure_out) pure_trace /\
    forall rho, scoped_instance rho -> store_model rho (store out) ->
      represents_below (next_id s) rho pure_out.
Proof.
  intros Forward B ctx env level g s out rule_trace pure_trace W RuleEx In Ex.
  eapply rule_chain_uniform_answer_coverage; [exact Forward|exact W| |exact Ex].
  apply (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_chain
    (RS.RLeaf ctx env level g s) out rule_trace RuleEx)). exact In.
Qed.
