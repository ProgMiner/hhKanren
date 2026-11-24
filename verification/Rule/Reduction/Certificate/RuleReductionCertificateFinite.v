From Stdlib Require Import List.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Rule.RuleFormulas Rule.Search.RuleSearch
  Rule.Preparation.RulePreparation
  Rule.Search.Scheduling.RuleSearchSchedulingFairness Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module Fair := RuleSearchSchedulingFairness.
Module Sched := RuleSearchScheduling.
Module Trace := RuleReductionSyntacticTrace.
Module Decomp := RuleReductionSyntacticAnswerDecomposition.
Module Bridge := RuleReductionSyntacticStreamBridge.

(** * Конечные продуктивные сертификаты

    Сертификат строится снизу вверх по выбранным целям и обратным цепочкам.
    Для произведения он хранит два конечных подсертификата: ответа запроса
    и ответа соответствующего продолжения. Для правила продолжение строится
    по фактическому промежуточному состоянию и конкретной производной.
    Конструкторы отдельных административных узлов используют один реальный
    шаг, но не требуют готовой трассы или готового ответа всего дерева.
    Листовые формулы и формулы программы не ограничиваются: в частности,
    вложенные [GRule] разрешены на любой глубине.

    Сертификат является достаточным свидетельством выдачи, но его
    существование из чистого uniform и символического инварианта здесь не
    выводится. Отдельный путь условной глобальной полноты использует
    ранговый контракт и допустимость matching; его нельзя считать следствием
    одной лишь этой конструкции. *)

(** Композиция конечных ответов обычного произведения. Индукция проходит по
    конечной выдаче левой ветви; при более раннем ответе готовность позволяет
    отложить его продолжение и вернуться к выбранной ветви. Справедливость
    обеспечивает готовность соседей, а не существование их ответов. *)
Lemma finite_product_emits : forall left mid,
  Trace.emits left mid -> forall k out,
  Fair.product_fair_ready left k ->
  Trace.emits (RS.resume k mid) out ->
  Trace.emits (RS.RProduct left k) out.
Proof.
  intros left mid E. induction E as
    [left mid next Step|left lab left' mid Step E IH];
    intros k out Ready Continue.
  - destruct next as [|left'].
    + eapply Decomp.emits_product_of_answer_stop; eauto.
    + eapply Decomp.emits_product_of_answer_more_ready; [exact Step| |exact Continue].
      exact (proj2 (Ready left (RS.Reaches_refl left) mid
        (RS.RRunning left') Step)).
  - destruct lab as [| |earlier|].
    + eapply Trace.Emits_step.
      * eapply RS.Step_product_nonanswer_more with (l := RS.RTick);
          [exact I|exact Step].
      * eapply IH; [eapply Fair.product_fair_ready_after; eauto|exact Continue].
    + eapply Trace.Emits_step.
      * eapply RS.Step_product_nonanswer_more with (l := RS.RDeadEnd);
          [exact I|exact Step].
      * eapply IH; [eapply Fair.product_fair_ready_after; eauto|exact Continue].
    + eapply Trace.Emits_step.
      * eapply RS.Step_product_answer_more; exact Step.
      * eapply Decomp.emits_sum_back_ready.
        -- exact (proj1 (Ready left (RS.Reaches_refl left) earlier
             (RS.RRunning left') Step)).
        -- eapply IH; [eapply Fair.product_fair_ready_after; eauto|exact Continue].
    + eapply Trace.Emits_step.
      * eapply RS.Step_product_nonanswer_more with (l := RS.RPrepareReject);
          [exact I|exact Step].
      * eapply IH; [eapply Fair.product_fair_ready_after; eauto|exact Continue].
Qed.

(** При промежуточных ответах правила нормализуемость берётся из
    структурной корректности, а не из аксиомы о каждом ответе. Инвариант
    переносится по шагам; готовность ранее порождённых продолжений позволяет
    применить ту же композиционную идею, что и для обычного произведения. *)
Lemma finite_rule_product_emits : forall left mid,
  Trace.emits left mid -> forall k out bound
    (S : store_normalizes (store mid)),
  RuleSearchInvariants.tree_structural bound (RS.RRuleProduct left k) ->
  Trace.emits (RS.resume_rule k mid S) out ->
  Trace.emits (RS.RRuleProduct left k) out.
Proof.
  intros left mid E. induction E as
    [left mid next Step|left lab left' mid Step E IH];
    intros k out bound S W Continue.
  - pose proof (Sched.rule_product_fair_ready_of_structural bound left k W)
      as Ready.
    destruct next as [|left'].
    + eapply Decomp.emits_rule_product_of_answer_stop; eauto.
    + eapply Decomp.emits_rule_product_of_answer_more_ready;
        [exact Step| |exact Continue].
      exact (proj2 (Ready left (RS.Reaches_refl left) mid
        (RS.RRunning left') Step S)).
  - destruct lab as [| |earlier|].
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RRuleProduct left' k))).
      { eapply RS.Step_rule_product_nonanswer_more with (l := RS.RTick);
          [exact I|exact Step]. }
      eapply Trace.Emits_step; [exact Next|].
      eapply IH; [exact (proj1 (RuleSearchInvariants.structural_step
        _ _ _ _ W Next))|exact Continue].
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RRuleProduct left' k))).
      { eapply RS.Step_rule_product_nonanswer_more with (l := RS.RDeadEnd);
          [exact I|exact Step]. }
      eapply Trace.Emits_step; [exact Next|].
      eapply IH; [exact (proj1 (RuleSearchInvariants.structural_step
        _ _ _ _ W Next))|exact Continue].
    + destruct W as [inner [Bound [Left Cont]]].
      destruct (RuleSearchInvariants.structural_step left (RS.RAnswer earlier)
        (RS.RRunning left') inner Left Step) as [Left' [Safe _]].
      pose proof (proj1 (proj2 Safe)) as Se.
      assert (W0 : RuleSearchInvariants.tree_structural bound
        (RS.RRuleProduct left k)).
      { exists inner. split; [exact Bound|]. split; assumption. }
      assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RSum (RS.resume_rule k earlier Se)
          (RS.RRuleProduct left' k)))).
      { eapply RS.Step_rule_product_answer_more; exact Step. }
      pose proof (proj1 (RuleSearchInvariants.structural_step _ _ _ _ W0 Next))
        as Wnext.
      change (RuleSearchInvariants.tree_structural bound
        (RS.resume_rule k earlier Se) /\
        RuleSearchInvariants.tree_structural bound (RS.RRuleProduct left' k))
        in Wnext.
      destruct Wnext as [Resume Product].
      eapply Trace.Emits_step; [exact Next|].
      eapply Decomp.emits_sum_back_ready.
      * eapply RuleSearchInvariants.structural_future_ready; exact Resume.
      * eapply IH; eauto.
    + assert (Next : RS.step (RS.RRuleProduct left k) RS.RTick
        (RS.RRunning (RS.RRuleProduct left' k))).
      { eapply RS.Step_rule_product_nonanswer_more with (l := RS.RPrepareReject);
          [exact I|exact Step]. }
      eapply Trace.Emits_step; [exact Next|].
      eapply IH; [exact (proj1 (RuleSearchInvariants.structural_step
        _ _ _ _ W Next))|exact Continue].
Qed.

(** Индуктивный сертификат выбранной конечной ветви. Одношаговые
    конструкторы ограничены листьями, выбором, обратной цепочкой и
    подготовкой; для сумм и произведений используются композиционные
    правила. В [Cert_rule_product] производная задаётся [resume_rule]
    на конкретном ответе запроса, не произвольной формулой. *)
Inductive finite_certificate : RS.search_tree -> state -> Prop :=
| Cert_leaf_answer : forall B ctx (env : environment B) level g s out next,
    RS.step (RS.RLeaf ctx env level g s) (RS.RAnswer out) next ->
    finite_certificate (RS.RLeaf ctx env level g s) out
| Cert_back_answer : forall B ctx (env : environment B) level d p t s out next,
    RS.step (RS.RBackchain ctx env level d p t s) (RS.RAnswer out) next ->
    finite_certificate (RS.RBackchain ctx env level d p t s) out
| Cert_leaf_step : forall B ctx (env : environment B) level g s lab u out,
    RS.step (RS.RLeaf ctx env level g s) lab (RS.RRunning u) ->
    finite_certificate u out ->
    finite_certificate (RS.RLeaf ctx env level g s) out
| Cert_back_step : forall B ctx (env : environment B) level d p t s lab u out,
    RS.step (RS.RBackchain ctx env level d p t s) lab (RS.RRunning u) ->
    finite_certificate u out ->
    finite_certificate (RS.RBackchain ctx env level d p t s) out
| Cert_select_step : forall ctx rem level p t s lab u out,
    RS.step (RS.RSelect ctx rem level p t s) lab (RS.RRunning u) ->
    finite_certificate u out ->
    finite_certificate (RS.RSelect ctx rem level p t s) out
| Cert_prepare_step : forall B ctx (env : environment B) level q n a d k s
    lab u out,
    RS.step (RS.RPrepare ctx env level q n a d k s) lab (RS.RRunning u) ->
    finite_certificate u out ->
    finite_certificate (RS.RPrepare ctx env level q n a d k s) out
| Cert_sum_left : forall left right out,
    RS.future_ready right -> finite_certificate left out ->
    finite_certificate (RS.RSum left right) out
| Cert_sum_right : forall left right out,
    RS.future_ready left -> finite_certificate right out ->
    finite_certificate (RS.RSum left right) out
| Cert_product : forall left k mid out bound,
    RuleSearchInvariants.tree_structural bound (RS.RProduct left k) ->
    finite_certificate left mid ->
    finite_certificate (RS.resume k mid) out ->
    finite_certificate (RS.RProduct left k) out
| Cert_rule_product : forall left k mid out bound
    (S : store_normalizes (store mid)),
    RuleSearchInvariants.tree_structural bound (RS.RRuleProduct left k) ->
    finite_certificate left mid ->
    finite_certificate (RS.resume_rule k mid S) out ->
    finite_certificate (RS.RRuleProduct left k) out.

(** Каждый заданный сертификат конструктивно реализуется конечной выдачей
    ответа: индукция по сертификату использует готовность соседей в суммах и
    две предыдущие композиционные леммы в произведениях. *)
Theorem finite_certificate_emits : forall t out,
  finite_certificate t out -> Trace.emits t out.
Proof.
  intros t out C. induction C.
  - eapply Trace.Emits_answer; eauto.
  - eapply Trace.Emits_answer; eauto.
  - eapply Trace.Emits_step; eauto.
  - eapply Trace.Emits_step; eauto.
  - eapply Trace.Emits_step; eauto.
  - eapply Trace.Emits_step; eauto.
  - eapply Decomp.emits_sum_front_ready; eauto.
  - eapply Decomp.emits_sum_back_ready; eauto.
  - eapply finite_product_emits; [exact IHC1| |exact IHC2].
    eapply Sched.product_fair_ready_of_structural; eauto.
  - eapply finite_rule_product_emits; eauto.
Qed.

(** Правило в форме [XForward]: успешная подготовка, конечный сертификат
    запроса и конечный сертификат продолжения с фактической производной.
    Структурная корректность произведения выводится из корректности листа
    и успешной подготовки; дополнительных планировочных гипотез нет.
    Это правило сборки не создаёт ни один из двух подсертификатов. *)
Lemma finite_certificate_forward :
  forall B ctx (env : environment B) level q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (S : store_normalizes (store s)) vs a' d' sigma prepared
    mid (Smid : store_normalizes (store mid)) out,
  RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
  RulePreparation.prepare level s S env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  finite_certificate (RS.RLeaf ctx env level q prepared) mid ->
  finite_certificate (RS.resume_rule
    (Sched.prepared_rule_continuation B ctx env level q a' d' vs sigma k)
    mid Smid) out ->
  finite_certificate (RS.RLeaf ctx env level (RF.GRule q n a d k) s) out.
Proof.
  intros B ctx env level q n a d k s S vs a' d' sigma prepared
    mid Smid out W Prep Query Continue.
  eapply Cert_leaf_step; [apply RS.Step_rule_enter|].
  eapply Cert_prepare_step.
  - eapply RS.Step_prepare_success; exact Prep.
  - eapply Cert_rule_product with (bound := next_id s) (S := Smid).
    + change (RuleSearchInvariants.tree_structural (next_id s)
        (Sched.prepared_rule_product B ctx env level q a' d' vs sigma k
          prepared)).
      eapply Sched.prepared_rule_product_structural; eauto.
    + exact Query.
    + exact Continue.
Qed.

(** Любое заданное исполнение дерева содержит ответ, выдаваемый сертификатом:
    мост [Bridge.emits_in_stream] переносит заданную выдачу в заданное
    исполнение и сам не доказывает честность планирования. Готовность
    используется ранее при доказательстве выдачи сертификата
    [finite_certificate_emits]. Существование исполнения отдельно следует
    из структурной корректности. *)
Theorem finite_certificate_answer : forall t out tr,
  finite_certificate t out -> RS.executes (RS.RRunning t) tr ->
  in_stream (RS.RAnswer out) tr.
Proof.
  intros t out tr C Ex.
  exact (Bridge.emits_in_stream t out (finite_certificate_emits t out C)
    tr Ex).
Qed.

(** Для структурно корректного дерева исполнение конструктивно существует. *)
Corollary finite_certificate_structural_answer : forall t out bound,
  RuleSearchInvariants.tree_structural bound t ->
  finite_certificate t out ->
  exists tr, RS.executes (RS.RRunning t) tr /\
    in_stream (RS.RAnswer out) tr.
Proof.
  intros t out bound W C.
  destruct (Sched.structural_execution_exists t bound W) as [tr Ex].
  exists tr. split; [exact Ex|].
  eapply finite_certificate_answer; eauto.
Qed.
