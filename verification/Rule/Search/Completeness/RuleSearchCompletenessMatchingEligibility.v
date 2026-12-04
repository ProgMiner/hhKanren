From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformTransport
  Pure.Uniform.PureUniformObservations
  Pure.Search.PureSearchPreparation Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleInstantiation
  Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.RuleTranslationContext
  Rule.Search.Scheduling.RuleSearchSchedulingFairness
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.Derived.RuleDerivedUniform
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.Search.RuleSearchSoundness Rule.Search.Invariants.RuleSearchInvariantsStore.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RS := RuleSearch.
Module RSound := RuleTranslationContext.
Module MS := RuleMatchingSyntax.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.
Module PF := PureFormulas.
Module RSI := RuleSearchInvariants.

(** * Операционная допустимость сопоставления

    Успех одного вызова matcher не описывает работу всего поиска: после
    выбора программной формулы, ответа запроса или возобновления продолжения
    могут возникнуть новые вызовы подготовки. Поэтому условие этой главы
    распространяется на активные вызовы во всех достижимых деревьях.
    Продолжение проверяется, когда оно действительно становится активным.
    Условия готовности планировщика ниже позволяют переносить эту проверку
    на ветви, не предполагая, что они когда-либо дадут ответ. *)

(** ** Активные узлы подготовки и достижимость *)

(** Узел является активным поддеревом планировщика. Сохранённые цели
    продолжений рассматриваются после их фактического возобновления. *)
Inductive active_subtree : RS.search_tree -> RS.search_tree -> Prop :=
| Active_here : forall t, active_subtree t t
| Active_sum_left : forall l r t,
    active_subtree l t -> active_subtree (RS.RSum l r) t
| Active_sum_right : forall l r t,
    active_subtree r t -> active_subtree (RS.RSum l r) t
| Active_product : forall l k t,
    active_subtree l t -> active_subtree (RS.RProduct l k) t
| Active_rule_product : forall l k t,
    active_subtree l t -> active_subtree (RS.RRuleProduct l k) t.

(** Для каждого достижимого дерева и каждого его активного узла подготовки
    условие рассматривает всякую подстановку [rho], которая удовлетворяет
    ограничениям областей видимости ([scoped_instance]), моделирует текущий
    store ([store_model]) и даёт равномерный вывод чистого перевода полного
    [GRule] на текущей границе имён. Для такого узла [prepare] обязан
    вернуть результат.

    Если такой подстановки с выводом нет, условие не запрещает отказа.
    Оно не выделяет конкретную ветвь, нужную для полноты: выбор позиции
    запроса относится к направляющему протоколу. Даже успешная подготовка
    сама по себе не гарантирует ответа. *)
Definition matching_well_formed (tree : RS.search_tree) : Prop :=
  forall u B ctx (env : environment B) level q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (S : store_normalizes (store s)),
  RS.tree_reaches tree u ->
  active_subtree u (RS.RPrepare ctx env level q n a d k s) ->
  forall rho, scoped_instance rho -> store_model rho (store s) ->
  uniform (next_id s) level
    (solution_context rho (RSound.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RT.translate_goal (RF.GRule q n a d k))) ->
  exists vs a' d' sigma prepared,
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared).

(** Корректность matching наследуется достижимым деревом целиком. *)
Lemma matching_well_formed_step : forall t lab u,
  matching_well_formed t -> RS.step t lab (RS.RRunning u) ->
  matching_well_formed u.
Proof.
  intros t lab u Good Step v B ctx env level q n a d k s S Reach Active
    rho Scoped Model Uniform.
  eapply Good; [|exact Active|exact Scoped|exact Model|exact Uniform].
  eapply RS.Reaches_step; eauto.
Qed.

(** Отношение активного поддерева транзитивно. *)
Lemma active_subtree_trans : forall a b c,
  active_subtree a b -> active_subtree b c -> active_subtree a c.
Proof.
  intros a b c H. induction H; intro K; eauto using active_subtree.
Qed.

(** ** Наследование допустимости ветвями суммы *)

(** Любой конечный префикс левой ветви суммы представляется достижимым
    активным поддеревом суммы. Готовность второй ветви нужна для каждого
    её такта при честном чередовании, но не предполагает ответа. *)
Lemma sum_left_reaches_active : forall left u,
  RS.tree_reaches left u -> forall right,
  RS.future_ready right ->
  exists v, RS.tree_reaches (RS.RSum left right) v /\ active_subtree v u.
Proof.
  intros left u R. induction R as [left|left lab left' u Step R IH];
    intros right Ready.
  - exists (RS.RSum left right). split; [constructor|].
    apply Active_sum_left. constructor.
  - destruct (RS.future_ready_progress right Ready) as [lab' [[|right'] [St _]]].
    + exists u. split; [|constructor].
      eapply RS.Reaches_step with (u := RS.RSum right left') (l := lab).
      * now apply RS.Step_sum_more.
      * eapply RS.Reaches_step with (u := left') (l := lab').
        -- now apply RS.Step_sum_stop.
        -- exact R.
    + destruct (IH right' (RS.future_ready_after _ _ _ Ready St))
        as [v [Tail Active]].
      exists v. split; [|exact Active].
      eapply RS.Reaches_step with (u := RS.RSum right left') (l := lab).
      * now apply RS.Step_sum_more.
      * eapply RS.Reaches_step with (u := RS.RSum left' right') (l := lab').
        -- now apply RS.Step_sum_more.
        -- exact Tail.
Qed.

(** Аналогичная атрибуция правой ветви начинает с такта левой ветви. *)
Lemma sum_right_reaches_active : forall left right u,
  RS.future_ready left -> RS.tree_reaches right u ->
  exists v, RS.tree_reaches (RS.RSum left right) v /\ active_subtree v u.
Proof.
  intros left right u Ready Reach.
  destruct (RS.future_ready_progress left Ready) as [lab [[|left'] [St _]]].
  - exists u. split; [|constructor].
    eapply RS.Reaches_step with (u := right) (l := lab);
      [now apply RS.Step_sum_stop|exact Reach].
  - destruct (sum_left_reaches_active _ _ Reach left'
      (RS.future_ready_after _ _ _ Ready St)) as [v [Tail Active]].
    exists v. split; [|exact Active].
    eapply RS.Reaches_step with (u := RS.RSum right left') (l := lab);
      [now apply RS.Step_sum_more|exact Tail].
Qed.

(** Проверка matching суммы переносится на левую ветвь при готовой правой. *)
Lemma matching_well_formed_sum_left : forall left right,
  RS.future_ready right -> matching_well_formed (RS.RSum left right) ->
  matching_well_formed left.
Proof.
  intros left right Ready Good u B ctx env level q n a d k s S
    Reach Active rho Scoped Model Uniform.
  destruct (sum_left_reaches_active left u Reach right Ready) as [v [R A]].
  eapply Good; [exact R| |exact Scoped|exact Model|exact Uniform].
  eapply active_subtree_trans; eassumption.
Qed.

(** Проверка matching суммы переносится и на правую ветвь. *)
Lemma matching_well_formed_sum_right : forall left right,
  RS.future_ready left -> matching_well_formed (RS.RSum left right) ->
  matching_well_formed right.
Proof.
  intros left right Ready Good u B ctx env level q n a d k s S
    Reach Active rho Scoped Model Uniform.
  destruct (sum_right_reaches_active left right u Ready Reach) as [v [R A]].
  eapply Good; [exact R| |exact Scoped|exact Model|exact Uniform].
  eapply active_subtree_trans; eassumption.
Qed.

(** ** Левая ветвь и возобновление обычного произведения *)

(** Любой конечный префикс левой ветви остаётся представлен активным
    произведением. Ранее полученные ответы могут создать новые ветви суммы;
    их будущая готовность берётся из планировочного контракта. *)
Lemma product_left_reaches_active : forall left u,
  RS.tree_reaches left u -> forall k,
  RuleSearchSchedulingFairness.product_fair_ready left k ->
  exists v, RS.tree_reaches (RS.RProduct left k) v /\
    active_subtree v (RS.RProduct u k).
Proof.
  intros left u Reach. induction Reach as [left|left lab left' u Step Reach IH];
    intros k Ready.
  - exists (RS.RProduct left k). split; constructor.
  - assert (Ready' : RuleSearchSchedulingFairness.product_fair_ready left' k).
    { eapply RuleSearchSchedulingFairness.product_fair_ready_after; eauto. }
    destruct lab as [| |mid|].
    + destruct (IH k Ready') as [v [Tail Active]].
      exists v. split; [|exact Active].
      eapply RS.Reaches_step with (u := RS.RProduct left' k) (l := RS.RTick).
      * eapply RS.Step_product_nonanswer_more with (l := RS.RTick);
          [exact I|exact Step].
      * exact Tail.
    + destruct (IH k Ready') as [v [Tail Active]].
      exists v. split; [|exact Active].
      eapply RS.Reaches_step with (u := RS.RProduct left' k) (l := RS.RTick).
      * eapply RS.Step_product_nonanswer_more with (l := RS.RDeadEnd);
          [exact I|exact Step].
      * exact Tail.
    + destruct (Ready left (RS.Reaches_refl left) mid (RS.RRunning left') Step)
        as [ResumeReady ProductReady].
      destruct (IH k Ready') as [v [Tail Active]].
      destruct (sum_right_reaches_active (RS.resume k mid) (RS.RProduct left' k)
        v ResumeReady Tail) as [w [Outer OuterActive]].
      exists w. split.
      * eapply RS.Reaches_step; [eapply RS.Step_product_answer_more; exact Step|].
        exact Outer.
      * eapply active_subtree_trans; eassumption.
    + destruct (IH k Ready') as [v [Tail Active]].
      exists v. split; [|exact Active].
      eapply RS.Reaches_step with (u := RS.RProduct left' k) (l := RS.RTick).
      * eapply RS.Step_product_nonanswer_more with (l := RS.RPrepareReject);
          [exact I|exact Step].
      * exact Tail.
Qed.

(** После заданного ответа левой ветви любой конечный префикс именно его
    продолжения появляется как активное поддерево общего произведения.
    Другие ветви обязаны быть готовы к шагу, но не обязаны отвечать. *)
Lemma product_resume_reaches_active : forall left u,
  RS.tree_reaches left u -> forall k mid next target,
  RuleSearchSchedulingFairness.product_fair_ready left k ->
  RS.step u (RS.RAnswer mid) next ->
  RS.tree_reaches (RS.resume k mid) target ->
  exists v, RS.tree_reaches (RS.RProduct left k) v /\ active_subtree v target.
Proof.
  intros left u Reach.
  induction Reach as [left|left lab left' u Step Reach IH];
    intros k mid next target Ready Answer Continue.
  - destruct next as [|left'].
    + exists target. split; [|constructor].
      eapply RS.Reaches_step; [eapply RS.Step_product_answer_stop; exact Answer|].
      exact Continue.
    + destruct (Ready left (RS.Reaches_refl left) mid (RS.RRunning left') Answer)
        as [ResumeReady ProductReady].
      destruct (sum_left_reaches_active _ _ Continue _ ProductReady)
        as [v [R A]].
      exists v. split; [|exact A].
      eapply RS.Reaches_step; [eapply RS.Step_product_answer_more; exact Answer|].
      exact R.
  - assert (Ready' : RuleSearchSchedulingFairness.product_fair_ready left' k).
    { eapply RuleSearchSchedulingFairness.product_fair_ready_after; eauto. }
    destruct lab as [| |earlier|].
    + destruct (IH k mid next target Ready' Answer Continue) as [v [R A]].
      exists v. split; [|exact A].
      eapply RS.Reaches_step with (u := RS.RProduct left' k) (l := RS.RTick).
      * eapply RS.Step_product_nonanswer_more with (l := RS.RTick);
          [exact I|exact Step].
      * exact R.
    + destruct (IH k mid next target Ready' Answer Continue) as [v [R A]].
      exists v. split; [|exact A].
      eapply RS.Reaches_step with (u := RS.RProduct left' k) (l := RS.RTick).
      * eapply RS.Step_product_nonanswer_more with (l := RS.RDeadEnd);
          [exact I|exact Step].
      * exact R.
    + destruct (Ready left (RS.Reaches_refl left) earlier (RS.RRunning left') Step)
        as [ResumeReady ProductReady].
      destruct (IH k mid next target Ready' Answer Continue) as [v [R A]].
      destruct (sum_right_reaches_active (RS.resume k earlier)
        (RS.RProduct left' k) v ResumeReady R) as [w [R' A']].
      exists w. split.
      * eapply RS.Reaches_step; [eapply RS.Step_product_answer_more; exact Step|].
        exact R'.
      * eapply active_subtree_trans; eassumption.
    + destruct (IH k mid next target Ready' Answer Continue) as [v [R A]].
      exists v. split; [|exact A].
      eapply RS.Reaches_step with (u := RS.RProduct left' k) (l := RS.RTick).
      * eapply RS.Step_product_nonanswer_more with (l := RS.RPrepareReject);
          [exact I|exact Step].
      * exact R.
Qed.

(** Проверка matching произведения наследуется левой ветвью. *)
Lemma matching_well_formed_product_left : forall left k,
  RuleSearchSchedulingFairness.product_fair_ready left k ->
  matching_well_formed (RS.RProduct left k) -> matching_well_formed left.
Proof.
  intros left k Ready Good u B ctx env level q n a d cont s S Reach Active
    rho Scoped Model Uniform.
  destruct (product_left_reaches_active left u Reach k Ready) as [v [R A]].
  eapply Good; [exact R| |exact Scoped|exact Model|exact Uniform].
  eapply active_subtree_trans; [exact A|].
  now apply Active_product.
Qed.

(** Проверка matching наследуется конкретным продолжением фактического
    ответа; ни ответа продолжения, ни успешности других ветвей не требуется. *)
Lemma matching_well_formed_product_resume :
  forall left k mid lt,
  RuleSearchSchedulingFairness.product_fair_ready left k ->
  matching_well_formed (RS.RProduct left k) ->
  RS.executes (RS.RRunning left) lt -> in_stream (RS.RAnswer mid) lt ->
  matching_well_formed (RS.resume k mid).
Proof.
  intros left k mid lt Ready Good Ex In target B ctx env level q n a d cont s S
    Reach Active rho Scoped Model Uniform.
  destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    left mid lt Ex) In) as [u [next [LeftReach Answer]]].
  destruct (product_resume_reaches_active left u LeftReach k mid next target
    Ready Answer Reach) as [v [R A]].
  eapply Good; [exact R| |exact Scoped|exact Model|exact Uniform].
  eapply active_subtree_trans; eassumption.
Qed.

(** ** Запрос и фактическое продолжение произведения [GRule] *)

(** Ответ активной левой ветви структурно корректного продукта правила
    имеет нормализуемый store. Это локальный факт о предъявленном ответе,
    а не предположение, что запрос выдаст ответ. *)
Lemma rule_product_answer_normalizes :
  forall bound left k u mid next,
  RSI.tree_structural bound (RS.RRuleProduct left k) ->
  RS.tree_reaches left u -> RS.step u (RS.RAnswer mid) next ->
  store_normalizes (store mid).
Proof.
  intros bound left k u mid next [inner [Le [Left Cont]]] Reach Step.
  pose proof (RuleSearchScheduling.tree_structural_reaches left inner u
    Left Reach) as W.
  destruct (RSI.structural_step u (RS.RAnswer mid) next inner W Step)
    as [_ [State _]].
  exact (proj1 (proj2 State)).
Qed.

(** Любой конечный префикс запроса продукта правила остаётся представлен
    активным продуктом. Если ранее пришёл ответ, продолжение обрабатывается
    суммой, а его готовность получается из структурного инварианта. *)
Lemma rule_product_left_reaches_active : forall left u,
  RS.tree_reaches left u -> forall k bound,
  RSI.tree_structural bound (RS.RRuleProduct left k) ->
  exists v, RS.tree_reaches (RS.RRuleProduct left k) v /\
    active_subtree v (RS.RRuleProduct u k).
Proof.
  intros left u Reach.
  induction Reach as [left|left lab left' u Step Reach IH]; intros k bound W.
  - exists (RS.RRuleProduct left k). split; constructor.
  - destruct lab as [| |mid|].
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RRuleProduct left' k))).
      { eapply RS.Step_rule_product_nonanswer_more with (l := RS.RTick);
          [exact I|exact Step]. }
      pose proof (proj1 (RSI.structural_step _ _ _ _ W Next)) as W'.
      destruct (IH k bound W') as [v [R A]].
      exists v. split; [eapply RS.Reaches_step; eauto|exact A].
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RRuleProduct left' k))).
      { eapply RS.Step_rule_product_nonanswer_more with (l := RS.RDeadEnd);
          [exact I|exact Step]. }
      pose proof (proj1 (RSI.structural_step _ _ _ _ W Next)) as W'.
      destruct (IH k bound W') as [v [R A]].
      exists v. split; [eapply RS.Reaches_step; eauto|exact A].
    + pose proof (rule_product_answer_normalizes bound left k left mid
        (RS.RRunning left') W (RS.Reaches_refl left) Step) as S.
      assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RSum (RS.resume_rule k mid S)
          (RS.RRuleProduct left' k)))).
      { eapply RS.Step_rule_product_answer_more with (S := S). exact Step. }
      pose proof (proj1 (RSI.structural_step _ _ _ _ W Next)) as W'.
      change (RSI.tree_structural bound (RS.resume_rule k mid S) /\
        RSI.tree_structural bound (RS.RRuleProduct left' k)) in W'.
      destruct W' as [Resume Product].
      destruct (IH k bound Product) as [v [R A]].
      destruct (sum_right_reaches_active (RS.resume_rule k mid S)
        (RS.RRuleProduct left' k) v
        (RSI.structural_future_ready _ _ Resume) R) as [w [R' A']].
      exists w. split.
      * eapply RS.Reaches_step; [exact Next|exact R'].
      * eapply active_subtree_trans; eassumption.
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RRuleProduct left' k))).
      { eapply RS.Step_rule_product_nonanswer_more with (l := RS.RPrepareReject);
          [exact I|exact Step]. }
      pose proof (proj1 (RSI.structural_step _ _ _ _ W Next)) as W'.
      destruct (IH k bound W') as [v [R A]].
      exists v. split; [eapply RS.Reaches_step; eauto|exact A].
Qed.

(** Проверка matching структурно корректного продукта правила наследуется
    запросом без предположения о наличии его ответа. *)
Lemma matching_well_formed_rule_product_left : forall bound left k,
  RSI.tree_structural bound (RS.RRuleProduct left k) ->
  matching_well_formed (RS.RRuleProduct left k) -> matching_well_formed left.
Proof.
  intros bound left k W Good u B ctx env level q n a d cont s S Reach Active
    rho Scoped Model Uniform.
  destruct (rule_product_left_reaches_active left u Reach k bound W)
    as [v [R A]].
  eapply Good; [exact R| |exact Scoped|exact Model|exact Uniform].
  eapply active_subtree_trans; [exact A|].
  now apply Active_rule_product.
Qed.

(** Достижимость конкретного продолжения продукта правила после заданного
    ответа запроса. Свидетель нормализации для целевого продолжения
    предъявляется явно; другие ответные ветви лишь структурно готовы. *)
Lemma rule_product_resume_reaches_active : forall left u,
  RS.tree_reaches left u -> forall k bound mid next
    (Smid : store_normalizes (store mid)) target,
  RSI.tree_structural bound (RS.RRuleProduct left k) ->
  RS.step u (RS.RAnswer mid) next ->
  RS.tree_reaches (RS.resume_rule k mid Smid) target ->
  exists v, RS.tree_reaches (RS.RRuleProduct left k) v /\ active_subtree v target.
Proof.
  intros left u Reach.
  induction Reach as [left|left lab left' u Step Reach IH];
    intros k bound mid next Smid target W Answer Continue.
  - destruct next as [|left'].
    + exists target. split; [|constructor].
      eapply RS.Reaches_step.
      * eapply RS.Step_rule_product_answer_stop with (S := Smid). exact Answer.
      * exact Continue.
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RSum (RS.resume_rule k mid Smid)
          (RS.RRuleProduct left' k)))).
      { eapply RS.Step_rule_product_answer_more with (S := Smid). exact Answer. }
      pose proof (proj1 (RSI.structural_step _ _ _ _ W Next)) as W'.
      change (RSI.tree_structural bound (RS.resume_rule k mid Smid) /\
        RSI.tree_structural bound (RS.RRuleProduct left' k)) in W'.
      destruct W' as [Resume Product].
      destruct (sum_left_reaches_active _ _ Continue _
        (RSI.structural_future_ready _ _ Product)) as [v [R A]].
      exists v. split; [eapply RS.Reaches_step; eauto|exact A].
  - destruct lab as [| |earlier|].
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RRuleProduct left' k))).
      { eapply RS.Step_rule_product_nonanswer_more with (l := RS.RTick);
          [exact I|exact Step]. }
      pose proof (proj1 (RSI.structural_step _ _ _ _ W Next)) as W'.
      destruct (IH k bound mid next Smid target W' Answer Continue) as [v [R A]].
      exists v. split; [eapply RS.Reaches_step; eauto|exact A].
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RRuleProduct left' k))).
      { eapply RS.Step_rule_product_nonanswer_more with (l := RS.RDeadEnd);
          [exact I|exact Step]. }
      pose proof (proj1 (RSI.structural_step _ _ _ _ W Next)) as W'.
      destruct (IH k bound mid next Smid target W' Answer Continue) as [v [R A]].
      exists v. split; [eapply RS.Reaches_step; eauto|exact A].
    + pose proof (rule_product_answer_normalizes bound left k left earlier
        (RS.RRunning left') W (RS.Reaches_refl left) Step) as S.
      assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RSum (RS.resume_rule k earlier S)
          (RS.RRuleProduct left' k)))).
      { eapply RS.Step_rule_product_answer_more with (S := S). exact Step. }
      pose proof (proj1 (RSI.structural_step _ _ _ _ W Next)) as W'.
      change (RSI.tree_structural bound (RS.resume_rule k earlier S) /\
        RSI.tree_structural bound (RS.RRuleProduct left' k)) in W'.
      destruct W' as [Resume Product].
      destruct (IH k bound mid next Smid target Product Answer Continue)
        as [v [R A]].
      destruct (sum_right_reaches_active (RS.resume_rule k earlier S)
        (RS.RRuleProduct left' k) v
        (RSI.structural_future_ready _ _ Resume) R) as [w [R' A']].
      exists w. split.
      * eapply RS.Reaches_step; [exact Next|exact R'].
      * eapply active_subtree_trans; eassumption.
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RRuleProduct left' k))).
      { eapply RS.Step_rule_product_nonanswer_more with (l := RS.RPrepareReject);
          [exact I|exact Step]. }
      pose proof (proj1 (RSI.structural_step _ _ _ _ W Next)) as W'.
      destruct (IH k bound mid next Smid target W' Answer Continue) as [v [R A]].
      exists v. split; [eapply RS.Reaches_step; eauto|exact A].
Qed.

(** Проверка matching наследуется продолжением конкретного ответа запроса
    продукта правила без обещания ответа самого продолжения. *)
Lemma matching_well_formed_rule_product_resume :
  forall bound left k mid (Smid : store_normalizes (store mid)) lt,
  RSI.tree_structural bound (RS.RRuleProduct left k) ->
  matching_well_formed (RS.RRuleProduct left k) ->
  RS.executes (RS.RRunning left) lt -> in_stream (RS.RAnswer mid) lt ->
  matching_well_formed (RS.resume_rule k mid Smid).
Proof.
  intros bound left k mid Smid lt W Good Ex In target B ctx env level q n a d
    cont s S Reach Active rho Scoped Model Uniform.
  destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    left mid lt Ex) In) as [u [next [LeftReach Answer]]].
  destruct (rule_product_resume_reaches_active left u LeftReach k bound mid next
    Smid target W Answer Reach) as [v [R A]].
  eapply Good; [exact R| |exact Scoped|exact Model|exact Uniform].
  eapply active_subtree_trans; eassumption.
Qed.

(** ** Доступность замыкания при выборе программной формулы *)

(** Конечный выбор замыкания не теряет наблюдение его обратной цепочки.
    Справедливость сумм и существование обеих структурных трасс уже
    доказаны независимо от полноты. *)
Lemma rule_select_member_fair :
  forall remaining ctx level p target s c bt tr r,
  In c remaining -> RS.select_wf ctx remaining level target s ->
  RS.executes (RS.RRunning (RS.RBackchain ctx (RF.closure_env c) level
    (RF.closure_clause c) p target s)) bt ->
  RS.executes (RS.RRunning (RS.RSelect ctx remaining level p target s)) tr ->
  in_stream r bt -> in_stream r tr.
Proof.
  induction remaining as [|[B clause env] tail IH];
    intros ctx level p target s c bt tr r Member W Back Sel In.
  - inversion Member.
  - destruct (RSI.select_cons_wf ctx B clause env tail level target s W)
      as [WB WT].
    destruct (RuleSearchScheduling.structural_execution_exists
      (RS.RBackchain ctx env level clause p target s) (next_id s)
      ltac:(simpl; auto)) as [left Left].
    destruct (RuleSearchScheduling.structural_execution_exists
      (RS.RSelect ctx tail level p target s) (next_id s)
      ltac:(simpl; auto)) as [right Right].
    inversion Sel; subst.
    match goal with
    | H : RS.step (RS.RSelect ctx _ level p target s) _ _ |- _ =>
        destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ H
          (RS.Step_select_cons B ctx clause env tail level p target s))
          as [E C]; subst
    end.
    constructor.
    apply (proj2 (RuleSearchSchedulingFairness.sum_executes_in _ _ _ _ _ r
      RuleSearchSchedulingStepDeterminism.step_unique Left Right H1)).
    destruct Member as [Equal|Member].
    + subst c. left. eapply in_equal_streams; [|exact In].
      eapply (RuleSearchSchedulingFairness.executes_unique
        RuleSearchSchedulingStepDeterminism.step_unique); eauto.
    + right. eapply IH; eauto.
Qed.

(** Проверка matching конечного выбора наследуется каждой выбранной
    обратной цепочкой; существование ответа при этом не требуется. *)
Lemma rule_select_member_matching :
  forall remaining ctx level p target s c,
  In c remaining -> RS.select_wf ctx remaining level target s ->
  matching_well_formed (RS.RSelect ctx remaining level p target s) ->
  matching_well_formed
    (RS.RBackchain ctx (RF.closure_env c) level (RF.closure_clause c) p target s).
Proof.
  induction remaining as [|[B clause env] tail IH];
    intros ctx level p target s c Member W Good.
  - inversion Member.
  - destruct (RSI.select_cons_wf ctx B clause env tail level target s W)
      as [WB WT].
    assert (Step : RS.step (RS.RSelect ctx
      ({| RF.closure_binders := B; RF.closure_clause := clause;
          RF.closure_env := env |} :: tail) level p target s)
      RS.RTick (RS.RRunning (RS.RSum
        (RS.RBackchain ctx env level clause p target s)
        (RS.RSelect ctx tail level p target s)))) by apply RS.Step_select_cons.
    pose proof (matching_well_formed_step _ _ _ Good Step) as SumGood.
    destruct Member as [Eq|Member].
    + subst c. simpl. eapply matching_well_formed_sum_left; [|exact SumGood].
      eapply RSI.structural_future_ready with (bound := next_id s).
      simpl. split; [exact WT|lia].
    + eapply IH; [exact Member|exact WT|].
      eapply matching_well_formed_sum_right; [|exact SumGood].
      eapply RSI.structural_future_ready with (bound := next_id s).
      simpl. split; [exact WB|lia].
Qed.
