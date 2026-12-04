From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalStack HM.Positions.HMPositionsFamily
  HM.Lexical.HMLexicalGroundReflection HM.Cover.HMCoverResidual
  Unification.Unification Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.

Module SI := RulePreparationSymbolicInterface.
Module RF := RuleFormulas.

(** * Ground-выражение покрытия из фактического чистого запроса *)

(** Уравнение расширенной системы фиксирует значение выражения, но для
    переноса равенства нужна также его ground-форма при новой оценке.
    Она извлекается из данного чистого рангового вывода при условии на
    локальные замыкания; факторизация и модельность системы остаются
    отдельными предпосылками. *)

(** Чистый запрос при [mu] отражает ground-форму раскрытого выражения.
    При факторизации через [pi] и уравнении заморозки в расширенной системе
    тот же образ равен исходному ground-значению [value]. Ни выражение под
    входной [alpha], ни успешный операционный поиск не предполагаются. *)
Theorem hm_cover_query_ground_stability :
    forall h r n level source local B (env : environment B)
      expr names typ mu gamma pi bound value work,
    (forall c, In c local ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n level
      (local ++ marked_solution_context source (marked_translate_context hm_context))
      B (solution_environment mu env)
      (MGAtom hm_typeof
        (args3 (solution_term mu expr) (solution_term mu names)
          (solution_term mu typ))) ->
    ids_below bound (apply_bound_env env expr) ->
    SI.symbolic_factor bound pi mu gamma ->
    hm_ground_expression value ->
    equations_model pi ((apply_bound_env env expr, value) :: work) ->
    hm_ground_expression (subst_logical mu (apply_bound_env env expr)) /\
    subst_logical mu (apply_bound_env env expr) = value.
Proof.
  intros h r n level source local B env expr names typ mu gamma pi bound value
    work Local Derivation IDs Factor ValueGround Equations.
  assert (Ground : hm_ground_expression (subst_logical mu (apply_bound_env env expr))).
  { rewrite <- apply_bound_env_solution_term.
    eapply hm_ranked_typeof_ground_reflection; eauto. }
  split; [exact Ground|].
  eapply hm_cover_frozen_expression_stable; eauto.
Qed.

(** Специализация к фактическому запросу индексированного семейства:
    лексическая грамматика происхождения обеспечивает keyed-условие
    ground-reflection для локальных кадров после произвольной [mu].
    Раскрытое исходное выражение замораживается уравнением расширенной
    системы, а не предположением о значении [alpha]. *)
Theorem hm_cover_family_query_ground_stability :
    forall h r n level names locals B (env : environment B)
      (expr ns typ : term B) mu gamma pi bound value work,
    hm_family_origin_stack names locals ->
    ranked_uniform h r n level
      (marked_solution_context mu
        (marked_translate_context (locals ++ hm_context)))
      B (solution_environment mu env)
      (marked_solution_goal mu
        (marked_translate_goal (typeof expr ns typ))) ->
    ids_below bound (apply_bound_env env expr) ->
    SI.symbolic_factor bound pi mu gamma ->
    hm_ground_expression value ->
    equations_model pi ((apply_bound_env env expr, value) :: work) ->
    hm_ground_expression (subst_logical mu (apply_bound_env env expr)) /\
    subst_logical mu (apply_bound_env env expr) = value.
Proof.
  intros h r n level names locals B env expr ns typ mu gamma pi bound value work
    Origin Derivation IDs Factor Ground Equations.
  assert (Keyed : forall c,
    In c (marked_solution_context mu (marked_translate_context locals)) ->
    exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)).
  { intros c Used.
    pose proof (hm_family_origin_after_solution names locals Origin mu) as Stack.
    destruct (hm_lexical_incl_stack_keyed names _ Stack c Used) as [key [_ Key]].
    now exists key. }
  unfold marked_translate_context, marked_solution_context in Derivation.
  rewrite !map_app in Derivation.
  change (ranked_uniform h r n level
    (marked_solution_context mu (marked_translate_context locals) ++
      marked_solution_context mu (marked_translate_context hm_context))
    B (solution_environment mu env)
    (MGAtom hm_typeof
      (args3 (solution_term mu expr) (solution_term mu ns) (solution_term mu typ))))
    in Derivation.
  eapply hm_cover_query_ground_stability; eauto.
Qed.
