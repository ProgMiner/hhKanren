From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Kripke Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSolution Pure.PureSemantics Pure.PureSemanticsContext
  Pure.PureSemanticsBounded Pure.Herbrand.PureHerbrandOpenCompleteness
  Rule.RuleTranslation Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Search.RuleSearchSoundness
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Completeness.RuleSearchCompletenessMatchingEligibility
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Search.Completeness.RuleSearchCompletenessGuidedCompleteness
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RS := RuleSearch.
Module RB := RuleSearchBridge.
Module UR := RuleReductionSyntacticUniformReduction.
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
    сопоставления. Представляемая подстановка фиксируется до трассы. *)

Section SubstitutionForcing.
  Context (M : kripke_model).

  (** Поднятый runtime-терм вычисляется независимо от связанных имён. *)
  Lemma represented_eval_lift : forall B (v : valuation M B) t,
      eval M v (lift_runtime t) = eval_runtime M v t.
  Proof.
    intros B v t; induction t as [x|x|x|c|a IHa b IHb]; simpl;
      try reflexivity.
    - destruct x.
    - now rewrite IHa, IHb.
  Qed.

  (** Применение решения к терму соответствует переоценке логических имён. *)
  Lemma represented_eval_solution : forall B (t : term B)
      (v : valuation M B) sigma,
      eval M v (solution_term sigma t) =
      eval M (substituted_valuation M v sigma) t.
  Proof.
    intros B t; induction t as [x|x|x|c|a IHa b IHb];
      intros v sigma; simpl; try reflexivity.
    - apply represented_eval_lift.
    - now rewrite IHa, IHb.
  Qed.

  (** Поточечное согласие всех трёх компонентов семантических оценок. *)
  Definition represented_valuation_agrees {B} (v q : valuation M B) : Prop :=
    (forall x, logical_value M v x = logical_value M q x) /\
    (forall x, eigen_value M v x = eigen_value M q x) /\
    (forall b, bound_value M v b = bound_value M q b).

  (** Поточечное согласие сохраняет истинность цели. *)
  Lemma represented_forcing_goal : forall B (g : goal B) w (v q : valuation M B),
      represented_valuation_agrees v q ->
      (forces_goal M w v g <-> forces_goal M w q g).
  Proof.
    intros B g w v q [L [E V]].
    exact (proj1 (open_forcing_pointwise M) B g w v q L E V).
  Qed.

  (** Поточечное согласие сохраняет истинность программной формулы. *)
  Lemma represented_forcing_clause : forall B (c : clause B) w
      (v q : valuation M B), represented_valuation_agrees v q ->
      (forces_clause M w v c <-> forces_clause M w q c).
  Proof.
    intros B c w v q [L [E V]].
    exact (proj2 (open_forcing_pointwise M) B c w v q L E V).
  Qed.

  (** Переоценка коммутирует с расширением связанного окружения поточечно. *)
  Lemma represented_agrees_extend : forall B (v : valuation M B) sigma x,
      represented_valuation_agrees
        (substituted_valuation M (extend M x v) sigma)
        (extend M x (substituted_valuation M v sigma)).
  Proof.
    intros B v sigma x; split; [|split].
    - intro y. simpl. rewrite eval_runtime_extend. reflexivity.
    - intro y. reflexivity.
    - intros [b|]; reflexivity.
  Qed.

  (** Подстановка свободных логических имён коммутирует с истинностью
      целей и программных формул во всех мирах. *)
  Lemma represented_solution_forcing :
    (forall B (g : goal B) w (v : valuation M B) sigma,
      forces_goal M w v (solution_goal sigma g) <->
      forces_goal M w (substituted_valuation M v sigma) g) /\
    (forall B (c : clause B) w (v : valuation M B) sigma,
      forces_clause M w v (solution_clause sigma c) <->
      forces_clause M w (substituted_valuation M v sigma) c).
  Proof.
    apply (PureFormulas.formula_mutual_ind
      (fun B (g : goal B) => forall w (v : valuation M B) sigma,
        forces_goal M w v (solution_goal sigma g) <->
        forces_goal M w (substituted_valuation M v sigma) g)
      (fun B (c : clause B) => forall w (v : valuation M B) sigma,
        forces_clause M w v (solution_clause sigma c) <->
        forces_clause M w (substituted_valuation M v sigma) c)).
    - intros B p t w v sigma. simpl. rewrite represented_eval_solution. tauto.
    - intros B a b w v sigma. simpl. rewrite !represented_eval_solution. tauto.
    - intros B w v sigma. simpl. tauto.
    - intros B w v sigma. simpl. tauto.
    - intros B a IA b IB w v sigma. simpl.
      rewrite IA, IB. tauto.
    - intros B a IA b IB w v sigma. simpl.
      rewrite IA, IB. tauto.
    - intros B a IH w v sigma. simpl. split.
      + intros [x [D H]]. exists x. split; [exact D|].
        apply (proj1 (represented_forcing_goal (option B) a w _ _
          (represented_agrees_extend B v sigma x))).
        exact (proj1 (IH w (extend M x v) sigma) H).
      + intros [x [D H]]. exists x. split; [exact D|].
        apply (proj2 (IH w (extend M x v) sigma)).
        apply (proj2 (represented_forcing_goal (option B) a w _ _
          (represented_agrees_extend B v sigma x)) H).
    - intros B a IH w v sigma. simpl. split; intros H u x R D.
      + apply (proj1 (represented_forcing_goal (option B) a u _ _
          (represented_agrees_extend B v sigma x))).
        exact (proj1 (IH u (extend M x v) sigma) (H u x R D)).
      + apply (proj2 (IH u (extend M x v) sigma)).
        apply (proj2 (represented_forcing_goal (option B) a u _ _
          (represented_agrees_extend B v sigma x)) (H u x R D)).
    - intros B d ID a IA w v sigma. simpl. split; intros H u R C.
      + apply (proj1 (IA u v sigma)), H; [exact R|].
        exact (proj2 (ID u v sigma) C).
      + apply (proj2 (IA u v sigma)), H; [exact R|].
        exact (proj1 (ID u v sigma) C).
    - intros B p t w v sigma. simpl. rewrite represented_eval_solution. tauto.
    - intros B a IA p t w v sigma. simpl. split; intros H u R G.
      + rewrite <- represented_eval_solution. apply H; [exact R|].
        exact (proj2 (IA u v sigma) G).
      + rewrite represented_eval_solution. apply H; [exact R|].
        exact (proj1 (IA u v sigma) G).
    - intros B a IH w v sigma. simpl. split; intros H u x R D.
      + apply (proj1 (represented_forcing_clause (option B) a u _ _
          (represented_agrees_extend B v sigma x))).
        exact (proj1 (IH u (extend M x v) sigma) (H u x R D)).
      + apply (proj2 (IH u (extend M x v) sigma)).
        apply (proj2 (represented_forcing_clause (option B) a u _ _
          (represented_agrees_extend B v sigma x)) (H u x R D)).
    - intros B a IA b IB w v sigma. simpl.
      rewrite IA, IB. tauto.
  Qed.

  (** Раскрытие сохранённого окружения коммутирует с переоценкой решения. *)
  Lemma represented_environment_solution : forall B
      (rho : valuation M Empty_set) (e : environment B) sigma,
      represented_valuation_agrees
        (substituted_valuation M
          (environment_valuation M rho (solution_environment sigma e)) sigma)
        (environment_valuation M (substituted_valuation M rho sigma) e).
  Proof.
    intros B rho e sigma; split; [|split].
    - intro x. simpl. apply eval_runtime_logical_agrees; reflexivity.
    - intro x. reflexivity.
    - intro b. simpl. apply eval_runtime_instance.
  Qed.

  (** Истинность решённого контекста равносильна истинности исходного
      контекста в переоценке; все ячейки окружений учитываются. *)
  Lemma represented_solution_context : forall w
      (rho : valuation M Empty_set) (d : context) sigma,
      forces_context M w rho (solution_context sigma d) <->
      forces_context M w (substituted_valuation M rho sigma) d.
  Proof.
    intros w rho d; induction d as [|c rest IH]; intro sigma.
    - simpl. split; constructor.
    - destruct c as [B cl e]. simpl.
      split; intro H; inversion H as [|? ? Hc Hr]; constructor.
      + unfold forces_closure in *. simpl in *.
        apply (proj1 (represented_forcing_clause B cl w _ _
          (represented_environment_solution B rho e sigma))).
        exact (proj1 (proj2 represented_solution_forcing B cl w _ sigma) Hc).
      + exact (proj1 (IH sigma) Hr).
      + unfold forces_closure in *. simpl in *.
        apply (proj2 (proj2 represented_solution_forcing B cl w _ sigma)).
        exact (proj2 (represented_forcing_clause B cl w _ _
          (represented_environment_solution B rho e sigma)) Hc).
      + exact (proj2 (IH sigma) Hr).
  Qed.
End SubstitutionForcing.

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
  pose proof (proj1 (SB.executes_answer_iff
    (RS.RLeaf ctx env level g s) out tr Exec) Answer) as Emits.
  destruct (UR.emits_has_bound _ _ Emits) as [fuel Bounded].
  destruct (UR.bounded_leaf_answer_safe _ _ _ _ _ _ _ _ WF Bounded)
    as [OutWF Bound]. exact OutWF.
Qed.

(** Если фактически выданный ответ представляет [rho] на исходной границе,
    то экземпляр исходной Rule-секвенции общезначим во всех моделях
    Крипке. Остаточная модель интерпретируется в произвольной допустимой
    семантической оценке; совпадение используется на всех уровнях ниже
    границы, без ограничений на идентификаторы в образах решений. *)
Theorem rule_represented_answer_open_valid :
    forall B (ctx : RF.context) (env : environment B) level g s out tr rho,
    RS.leaf_wf ctx env level g s ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
    in_stream (RS.RAnswer out) tr ->
    represents_below (next_id s) rho out ->
    open_solution_valid (RB.translate_context ctx) env (RT.translate_goal g) rho.
Proof.
  intros B ctx env level g s out tr rho WF Exec Answer Represented.
  pose proof (represented_answer_state_wf B ctx env level g s out tr
    WF Exec Answer) as [_ [Normal OutScoped]].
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
    (substituted_valuation M valuation rho) (RB.translate_context ctx)).
  { now apply (proj1 (represented_solution_context M w valuation
      (RB.translate_context ctx) rho)). }
  assert (BetaContext : forces_context M w
    (substituted_valuation M valuation beta) (RB.translate_context ctx)).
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
  apply (proj2 (proj1 (represented_solution_forcing M) B (RT.translate_goal g)
    w (environment_valuation M valuation (solution_environment rho env)) rho)).
  apply (proj2 (represented_forcing_goal M B (RT.translate_goal g) w _ _
    (represented_environment_solution M B valuation env rho))).
  exact RhoGoal.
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
    (open_solution_valid (RB.translate_context ctx) env (RT.translate_goal g) rho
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
