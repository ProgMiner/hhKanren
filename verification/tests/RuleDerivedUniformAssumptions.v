Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.Search.PureSearch Rule.RuleFormulas Rule.RuleTranslation
  Rule.Search.RuleSearch Rule.RuleTranslationContext Rule.Derived.RuleDerivedUniform.

Require Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction.

(** Прямое применение полного покрытия без дополнительной гипотезы о
    равномерности производной клаузы. *)
Check (RuleReductionSyntacticUniformReduction.rule_execution_uniform_answer_coverage
  concrete_forward_uniform_complete :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (g : RuleFormulas.goal B) s out
    (rule_trace : @stream RuleSearch.label)
    (pure_trace : @stream PureSearch.label),
  RuleSearch.leaf_wf ctx env level g s ->
  RuleSearch.executes
    (RuleSearch.RRunning (RuleSearch.RLeaf ctx env level g s)) rule_trace ->
  in_stream (RuleSearch.RAnswer out) rule_trace ->
  PureSearch.executes
    (PureSearch.Running
      (PureSearch.Leaf (RuleTranslationContext.translate_context ctx) env level
        (RuleTranslation.translate_goal g) s)) pure_trace ->
  exists pure_out,
    in_stream (PureSearch.Answer pure_out) pure_trace /\
    forall rho, scoped_instance rho -> store_model rho (store out) ->
      represents_below (next_id s) rho pure_out).

(** Проверка типа и аксиоматических зависимостей полного покрытия ответа. *)
Print Assumptions
  RuleReductionSyntacticUniformReduction.rule_execution_uniform_answer_coverage.
Print Assumptions concrete_forward_uniform_complete.
