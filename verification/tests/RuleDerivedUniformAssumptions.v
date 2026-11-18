Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.Search.PureSearch Rule.RuleFormulas Rule.RuleTranslation
  Rule.Search.RuleSearch Rule.Search.RuleSearchSoundness Rule.Derived.RuleDerivedUniform.

(** Прямое применение полного покрытия без дополнительной гипотезы о
    равномерности производной клаузы. *)
Check (RuleDerivedUniform.rule_execution_uniform_answer_coverage_complete :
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
      (PureSearch.Leaf (RuleSearchSoundness.translate_context ctx) env level
        (RuleTranslation.translate_goal g) s)) pure_trace ->
  exists pure_out,
    in_stream (PureSearch.Answer pure_out) pure_trace /\
    forall rho, scoped_instance rho -> store_model rho (store out) ->
      represents_below (next_id s) rho pure_out).

(** Проверка типа и аксиоматических зависимостей полного покрытия ответа. *)
Check RuleDerivedUniform.rule_execution_uniform_answer_coverage_complete.
Print Assumptions
  RuleDerivedUniform.rule_execution_uniform_answer_coverage_complete.
