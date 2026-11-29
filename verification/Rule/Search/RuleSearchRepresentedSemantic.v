From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Rule.RuleTranslationContext.
Require Import Terms Kripke Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSolution Pure.PureSemantics Pure.PureSemanticsContext
  Pure.PureSemanticsBounded Pure.PureSemanticsSolution
  Rule.RuleTranslation Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Search.RuleSearchSoundness
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Completeness.RuleSearchCompletenessMatchingEligibility
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Search.Completeness.RuleSearchCompleteness
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RS := RuleSearch.
Module RB := RuleSearchBridge.
Module SB := RuleReductionSyntacticStreamBridge.
Module RSI := RuleSearchInvariants.
Module RSS := RuleSearchScheduling.
Module ME := RuleSearchCompletenessMatchingEligibility.

(** * Семантика представленного ответа

    Все результаты относятся к произвольной Rule-секвенции. В частности,
    тип связанных имён и окружения замыканий не ограничиваются конечностью.
    Сравнение оценок остаётся поточечным.

    Сначала корректность фактического представляющего ответа даёт открытую
    общезначимость без guided-инварианта. Затем это направление соединяется
    с индексированной условной полнотой: она получает представляющий ответ
    из общезначимости при заданных протоколе, корне и корректности
    сопоставления. Представляемая подстановка фиксируется до трассы.
    Обратная стрелка начинается с извлечения помеченного вывода из
    общезначимости; такой вывод здесь не заменяет операционный ответ. *)

(** Любой фактический ответ корректного листа имеет корректное состояние;
    это следует из конечного префикса исполнения, а не из существования
    семантической оценки или успешности другой ветви. *)
Lemma represented_answer_state_wf :
    forall B (ctx : RF.context) (env : environment B) level g s out tr,
    RS.leaf_wf ctx env level g s ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
    in_stream (RS.RAnswer out) tr -> RS.state_wf out.
Proof.
  intros B ctx env level g s out tr WF Exec Answer.
  exact (proj1 (SB.leaf_stream_answer_wf B ctx env level g s out tr
    WF Exec Answer)).
Qed.

(** Если нормализуемый выданный ответ представляет [rho] на исходной границе,
    то экземпляр исходной Rule-секвенции общезначим во всех моделях
    Крипке. Остаточная модель интерпретируется в произвольной допустимой
    семантической оценке; совпадение используется на всех уровнях ниже
    границы, без ограничений на идентификаторы в образах решений. *)
Lemma rule_represented_normal_answer_open_valid :
    forall B (ctx : RF.context) (env : environment B) level g s out tr rho
      (Normal : store_normalizes (store out)),
    RS.leaf_wf ctx env level g s ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
    in_stream (RS.RAnswer out) tr ->
    represents_below (next_id s) rho out ->
    open_solution_valid (RuleTranslationContext.translate_context ctx) env (RT.translate_goal g) rho.
Proof.
  intros B ctx env level g s out tr rho Normal WF Exec Answer Represented.
  destruct (represents_below_residual (next_id s) rho out Normal Represented)
    as (beta & BetaScoped & BetaModel & Same).
  pose proof (RB.rule_leaf_wf_translate B ctx env level g s WF) as PureWF.
  unfold open_solution_valid, sequent_valid.
  intros M w valuation Admissible SolvedContext.
  assert (Agree : forall x, fst x < next_id s ->
    logical_value M (substituted_valuation M valuation rho) x =
    logical_value M (substituted_valuation M valuation beta) x).
  { intros x Old. simpl. now rewrite (Same x Old). }
  assert (Eigen : forall x,
    eigen_value M (substituted_valuation M valuation rho) x =
    eigen_value M (substituted_valuation M valuation beta) x).
  { reflexivity. }
  assert (OriginalContext : forces_context M w
    (substituted_valuation M valuation rho) (RuleTranslationContext.translate_context ctx)).
  { now apply (proj1 (solution_context_forcing M w valuation
      (RuleTranslationContext.translate_context ctx) rho)). }
  assert (BetaContext : forces_context M w
    (substituted_valuation M valuation beta) (RuleTranslationContext.translate_context ctx)).
  { apply (proj1 (bounded_context_semantics M _ w
      (substituted_valuation M valuation rho)
      (substituted_valuation M valuation beta) (next_id s) level
      (proj1 (proj2 PureWF)) Agree Eigen)). exact OriginalContext. }
  assert (BetaRuleContext : rule_forces_context M w
    (substituted_valuation M valuation beta) ctx).
  { now apply (proj1 (translate_context_semantics M w _ ctx)). }
  destruct (rule_execution_semantic_sound B ctx env level g s out tr M w
    (substituted_valuation M valuation beta) WF Exec Answer
    (substituted_valuation_admissible M Empty_set w valuation beta Admissible)
    (store_model_realizes M Empty_set valuation beta (store out) BetaModel)
    BetaRuleContext) as [_ [_ RuleGoal]].
  assert (BetaGoal : forces_goal M w
    (environment_valuation M (substituted_valuation M valuation beta) env)
    (RT.translate_goal g)).
  { now apply (proj2 (proj1 (RT.translate_semantics M) B g w _)). }
  assert (RhoGoal : forces_goal M w
    (environment_valuation M (substituted_valuation M valuation rho) env)
    (RT.translate_goal g)).
  { apply (proj2 (bounded_goal_semantics M B (RT.translate_goal g) env w
      (substituted_valuation M valuation rho)
      (substituted_valuation M valuation beta) (next_id s) level
      (proj2 (proj2 (proj2 PureWF))) (proj1 (proj2 (proj2 PureWF)))
      Agree Eigen)). exact BetaGoal. }
  apply (proj2 (proj1 (solution_forcing M) B (RT.translate_goal g)
    w (environment_valuation M valuation (solution_environment rho env)) rho)).
  apply (proj2 (forcing_goal_agrees M B (RT.translate_goal g) w _ _
    (environment_solution_agrees M B valuation env rho))).
  exact RhoGoal.
Qed.

(** Для фактически выданного ответа нормализуемость следует из
    корректности исходного листа. *)
Theorem rule_represented_answer_open_valid :
    forall B (ctx : RF.context) (env : environment B) level g s out tr rho,
    RS.leaf_wf ctx env level g s ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
    in_stream (RS.RAnswer out) tr ->
    represents_below (next_id s) rho out ->
    open_solution_valid (RuleTranslationContext.translate_context ctx) env (RT.translate_goal g) rho.
Proof.
  intros B ctx env level g s out tr rho WF Exec Answer Represented.
  pose proof (represented_answer_state_wf B ctx env level g s out tr
    WF Exec Answer) as [_ [Normal _]].
  exact (rule_represented_normal_answer_open_valid B ctx env level g s
    out tr rho Normal WF Exec Answer Represented).
Qed.

(** Открытая общезначимость равносильна наличию представляющего ответа
    в каждом исполнении при явном индексированном протоколе. Он требует
    замкнутости по обычным переходам и предъявления выбранной позиции
    запроса для [rule], а не замкнутости по всем его возможным выборам.
    Предъявляются также корень с нормальной подстановкой хранилища,
    корректность листа и [matching_well_formed]. Фиксированная синтаксическая
    подстановка [rho] должна быть scoped-моделью входного хранилища.

    Прямое направление использует индексированную guided-полноту. Обратное
    выбирает структурное исполнение, существующее для корректного листа,
    и применяет корректность к ответу в нём. Поэтому универсальное
    утверждение о трассах не используется пустым образом. Ответ может
    зависеть от исполнения; завершение потока не утверждается.

    В применении к HM отдельные результаты устанавливают необходимые
    свойства индексированного семейства и matching для HM-запроса. Это
    применение заменяет гипотезу протокола его доказательством для HM,
    но не устраняет её для произвольной Rule-секвенции. *)
Theorem rule_guided_open_valid_iff_represented_answer :
    forall A B (ctx : RF.context) (env : environment B) level g s
      (N : store_normalizes (store s)) rho,
    guided_indexed_protocol A ->
    guided_indexed_root A B ctx env (next_id s) level
      (normal_substitution (store s) N) rho g ->
    RS.leaf_wf ctx env level g s ->
    ME.matching_well_formed (RS.RLeaf ctx env level g s) ->
    store_model rho (store s) -> scoped_instance rho ->
    (open_solution_valid (RuleTranslationContext.translate_context ctx) env (RT.translate_goal g) rho
     <->
     forall tr, RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
       exists out, in_stream (RS.RAnswer out) tr /\
         represents_below (next_id s) rho out).
Proof.
  intros A B ctx env level g s N rho Protocol Root WF Match Model Scoped.
  split.
  - intros Valid tr Exec.
    eapply guided_indexed_kripke_completeness; eauto.
  - intro All.
    assert (Structural : RSI.tree_structural (next_id s)
      (RS.RLeaf ctx env level g s)).
    { simpl. split; [exact WF|apply Nat.le_refl]. }
    destruct (RSS.structural_execution_exists _ _ Structural) as [tr Exec].
    destruct (All tr Exec) as [out [Answer Represented]].
    eapply rule_represented_answer_open_valid; eauto.
Qed.
