From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Streams
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchSchedulingFairness
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RSF := RuleSearchSchedulingFairness.
Module RSD := RuleSearchSchedulingStepDeterminism.

(** * Планировщик и структурный инвариант: сведение справедливости

    Этот файл связывает структурный инвариант [tree_structural] из
    [RuleSearchInvariants] с планировочными условиями
    [product_fair_ready] и [rule_product_fair_ready] из
    [RuleSearchSchedulingFairness], а также применяет теоремы о конечных наблюдениях
    [sum_executes_in], [product_executes_in] и [rule_product_executes_in]
    к конкретным начальным структурам, порождаемым переходами LTS.

    Ключевое содержание: справедливость произведения не нужно
    постулировать. Из [tree_structural] произведения выводится
    [product_fair_ready] (и аналогично для [RRuleProduct]); тем самым
    готовность фактических продолжений следует из уже доказанного
    [structural_step] и структурной корректности, а не из глобальной
    [future_ready] и не из предположения о наличии ответа.

    Никаких новых аксиом, функциональной экстенсиональности,
    [Eqdep] или [proof_irrelevance] здесь не используется. Речь идёт о
    конечном вхождении наблюдения в исполнение: ни ограничение времени
    ответа, ни семантическая полнота из планирования не следуют. *)

(** ** Перенос структурного инварианта по достижимости

    [tree_reaches] — индуктивное отношение конечных продолжающихся
    префиксов. Один такт сохраняет [tree_structural] ([structural_step]),
    поэтому инвариант выполняется и в каждом достижимом узле. Это
    утверждение не предполагает ни ответа, ни завершения трассы. *)

Lemma tree_structural_reaches : forall tree bound u,
  tree_structural bound tree -> tree_reaches tree u ->
  tree_structural bound u.
Proof.
  intros tree bound u W R. revert W.
  induction R as [t|t l u v Step R IH]; intros W.
  - exact W.
  - apply IH.
    destruct (structural_step t l (RRunning u) bound W Step) as [Next _].
    exact Next.
Qed.

(** ** Справедливость обычного произведения из структурного инварианта

    Для каждого достижимого ответа левой ветви возобновлённое продолжение
    структурно корректно (по [structural_resume]), а отложенное
    произведение — по сохранению инварианта. Никаких предположений об
    ответах или о будущей готовности на входе нет. *)

Lemma product_fair_ready_of_structural : forall bound lhs k,
  tree_structural bound (RProduct lhs k) ->
  product_fair_ready lhs k.
Proof.
  intros bound lhs k W u Reach s next Step.
  destruct W as [inner [Bound [Left Continue]]].
  assert (ReachW : tree_structural inner u).
  { eapply tree_structural_reaches; eauto. }
  destruct (structural_step u (RAnswer s) next inner ReachW Step)
    as [Next Safe].
  destruct Safe as [State AnswerBound].
  split.
  - apply (structural_future_ready (resume k s) inner).
    eapply structural_resume; eauto.
  - destruct next as [|u']; [exact I|].
    apply (structural_future_ready (RProduct u' k) inner).
    simpl in Next.
    exists inner; split; [lia|]; split; assumption.
Qed.

(** ** Справедливость [RRuleProduct] из структурного инварианта

    Аналогично, но возобновление использует [structural_resume_rule] и
    доказанное обязательство для производной программной формулы. Усиленный инвариант
    [rule_continuation_wf] несёт корректность свежих имён и хранилища
    образов, поэтому никаких дополнительных допущений о [derive_ctx] не
    требуется. *)

Lemma rule_product_fair_ready_of_structural : forall bound lhs k,
  tree_structural bound (RRuleProduct lhs k) ->
  rule_product_fair_ready lhs k.
Proof.
  intros bound lhs k W u Reach s next Step S.
  destruct W as [inner [Bound [Left Continue]]].
  assert (ReachW : tree_structural inner u).
  { eapply tree_structural_reaches; eauto. }
  destruct (structural_step u (RAnswer s) next inner ReachW Step)
    as [Next Safe].
  destruct Safe as [State AnswerBound].
  split.
  - apply (structural_future_ready (resume_rule k s S) inner).
    eapply structural_resume_rule;
      [exact derive_clause_wf_obligation_holds|exact Continue|
       exact State|exact AnswerBound].
  - destruct next as [|u']; [exact I|].
    apply (structural_future_ready (RRuleProduct u' k) inner).
    simpl in Next.
    exists inner; split; [lia|]; split; assumption.
Qed.

(** ** Готовность фактических продолжений

    Это прямые следствия выведенных условий справедливости: для
    конкретного достижимого ответа возобновлённое продолжение и (если
    ответ не последний) отложенное произведение действительно имеют
    будущую готовность. *)

Lemma product_answer_resume_future_ready : forall bound lhs k u s,
  tree_structural bound (RProduct lhs k) ->
  tree_reaches lhs u -> step u (RAnswer s) RStop ->
  future_ready (resume k s).
Proof.
  intros bound lhs k u s W Reach Step.
  exact (proj1 (product_fair_ready_of_structural bound lhs k W
    u Reach s RStop Step)).
Qed.

Lemma product_answer_product_future_ready : forall bound lhs k u s u',
  tree_structural bound (RProduct lhs k) ->
  tree_reaches lhs u -> step u (RAnswer s) (RRunning u') ->
  future_ready (RProduct u' k).
Proof.
  intros bound lhs k u s u' W Reach Step.
  exact (proj2 (product_fair_ready_of_structural bound lhs k W
    u Reach s (RRunning u') Step)).
Qed.

Lemma rule_product_answer_resume_future_ready : forall bound lhs k u s,
  tree_structural bound (RRuleProduct lhs k) ->
  tree_reaches lhs u -> step u (RAnswer s) RStop ->
  forall S : store_normalizes (store s),
  future_ready (resume_rule k s S).
Proof.
  intros bound lhs k u s W Reach Step S.
  exact (proj1 (rule_product_fair_ready_of_structural bound lhs k W
    u Reach s RStop Step S)).
Qed.

Lemma rule_product_answer_product_future_ready : forall bound lhs k u s u',
  tree_structural bound (RRuleProduct lhs k) ->
  tree_reaches lhs u -> step u (RAnswer s) (RRunning u') ->
  forall S : store_normalizes (store s),
  future_ready (RRuleProduct u' k).
Proof.
  intros bound lhs k u s u' W Reach Step S.
  exact (proj2 (rule_product_fair_ready_of_structural bound lhs k W
    u Reach s (RRunning u') Step S)).
Qed.

(** ** Существование исполнения у структурно корректного дерева

    Это сертификат конкретной трассы, а не утверждение о завершении:
    трасса может быть бесконечной и может не содержать ответов. *)

Lemma structural_execution_exists : forall tree bound,
  tree_structural bound tree ->
  exists tr, executes (RRunning tree) tr.
Proof.
  intros tree bound W.
  exists (ready_trace (RRunning tree) (structural_future_ready tree bound W)).
  apply ready_trace_executes.
Qed.

(** ** Конкретные начальные структуры

    Ниже фиксируются три вида деревьев, непосредственно порождаемых
    переходами LTS из корректного начального листа: произведение для
    конъюнкции, сумма для дизъюнкции и произведение правила после
    успешной подготовки [GRule]. Для каждого вида доказывается
    структурная корректность и, где нужно, условие справедливости. *)

(** Продолжение конъюнкции, сохраняемое произведением. *)
Definition and_continuation (B : Type) (ctx : RF.context)
    (env : environment B) (level : nat) (b : RF.goal B) : continuation :=
  {| rcont_context := ctx; rcont_binders := B; rcont_env := env;
     rcont_level := level; rcont_goal := b |}.

(** Произведение, в которое переходит лист [GAnd a b]. *)
Definition and_product (B : Type) (ctx : RF.context)
    (env : environment B) (level : nat) (a b : RF.goal B) (s : state)
    : search_tree :=
  RProduct (RLeaf ctx env level a s) (and_continuation B ctx env level b).

(** Сумма, в которую переходит лист [GOr a b]. *)
Definition or_sum (B : Type) (ctx : RF.context)
    (env : environment B) (level : nat) (a b : RF.goal B) (s : state)
    : search_tree :=
  RSum (RLeaf ctx env level a s) (RLeaf ctx env level b s).

(** Продолжение [GRule], построенное успешной подготовкой. *)
Definition prepared_rule_continuation (B : Type) (ctx : RF.context)
    (env : environment B) (level : nat) (q : RF.goal B)
    (a' : RF.goal B) (d' : RF.clause B) (vs : list variable)
    (sigma : StoreImpl.t) (k : RF.goal B) : rule_continuation :=
  {| rr_context := ctx; rr_binders := B; rr_env := env;
     rr_level := level; rr_query := q; rr_open_premise := a';
     rr_open_conclusion := d'; rr_fresh := vs;
     rr_match_store := sigma; rr_continuation := k |}.

(** Произведение правила, в которое переходит успешно подготовленный
    [RPrepare]. *)
Definition prepared_rule_product (B : Type) (ctx : RF.context)
    (env : environment B) (level : nat) (q : RF.goal B)
    (a' : RF.goal B) (d' : RF.clause B) (vs : list variable)
    (sigma : StoreImpl.t) (k : RF.goal B) (s' : state) : search_tree :=
  RRuleProduct (RLeaf ctx env level q s')
    (prepared_rule_continuation B ctx env level q a' d' vs sigma k).

(** Лист [GAnd a b] корректно переходит в [and_product]. *)
Lemma and_product_structural : forall B ctx env level a b s,
  leaf_wf ctx env level (RF.GAnd a b) s ->
  tree_structural (next_id s) (and_product B ctx env level a b s).
Proof.
  intros B ctx env level a b s W.
  unfold and_product, and_continuation.
  eapply structural_and_successor.
  apply leaf_structural_initial. exact W.
Qed.

(** Лист [GOr a b] корректно переходит в [or_sum]. *)
Lemma or_sum_structural : forall B ctx env level a b s,
  leaf_wf ctx env level (RF.GOr a b) s ->
  tree_structural (next_id s) (or_sum B ctx env level a b s).
Proof.
  intros B ctx env level a b s W.
  unfold or_sum.
  eapply structural_or_successor.
  apply leaf_structural_initial. exact W.
Qed.

(** Успешная подготовка даёт структурно корректное [prepared_rule_product]. *)
Lemma prepared_rule_product_structural :
  forall B ctx env level q n a d k s
    (S : store_normalizes (store s)) vs a' d' sigma s' bound,
  prepare_wf ctx env level q n a d k s ->
  bound <= next_id s ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  tree_structural bound
    (prepared_rule_product B ctx env level q a' d' vs sigma k s').
Proof.
  intros B ctx env level q n a d k s S vs a' d' sigma s' bound
    W Bound Prep.
  unfold prepared_rule_product, prepared_rule_continuation.
  eapply prepare_success_structural; eauto.
Qed.

(** Условие справедливости произведения для конкретной начальной
    конъюнкции. *)
Lemma and_product_fair_ready : forall B ctx env level a b s,
  leaf_wf ctx env level (RF.GAnd a b) s ->
  product_fair_ready (RLeaf ctx env level a s)
    (and_continuation B ctx env level b).
Proof.
  intros B ctx env level a b s W.
  eapply product_fair_ready_of_structural.
  eapply and_product_structural. exact W.
Qed.

(** Условие справедливости [RRuleProduct] для конкретного результата
    успешной подготовки. *)
Lemma prepared_rule_product_fair_ready :
  forall B ctx env level q n a d k s
    (S : store_normalizes (store s)) vs a' d' sigma s',
  prepare_wf ctx env level q n a d k s ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  rule_product_fair_ready (RLeaf ctx env level q s')
    (prepared_rule_continuation B ctx env level q a' d' vs sigma k).
Proof.
  intros B ctx env level q n a d k s S vs a' d' sigma s' W Prep.
  eapply rule_product_fair_ready_of_structural with (bound := next_id s).
  eapply prepared_rule_product_structural with (bound := next_id s);
    [exact W|lia|exact Prep].
Qed.

(** ** Применения теорем о конечных наблюдениях

    Во всех применениях гипотезами остаются только предъявленные
    исполнения и принадлежность конкретного ответа трассе. Глобальная
    [future_ready], существование ответа и корректность [derive_ctx]
    на входе не предполагаются. *)

(** Наблюдения суммы: ровно объединение наблюдений её ветвей. Это
    применение [sum_executes_in] к сумме, порождённой корректным листом
    [GOr a b] (см. [or_sum_structural]); сама теорема о сумме
    структурной корректности не требует. *)
Theorem or_sum_executes_in : forall B ctx env level a b s
    lt rt out r,
  leaf_wf ctx env level (RF.GOr a b) s ->
  executes (RRunning (RLeaf ctx env level a s)) lt ->
  executes (RRunning (RLeaf ctx env level b s)) rt ->
  executes (RRunning (or_sum B ctx env level a b s)) out ->
  (in_stream r out <-> in_stream r lt \/ in_stream r rt).
Proof.
  intros B ctx env level a b s lt rt out r W L R O.
  unfold or_sum in O |- *.
  eapply RSF.sum_executes_in with
    (left := RLeaf ctx env level a s)
    (right := RLeaf ctx env level b s)
    (a := lt) (b := rt) (out := out) (r := r).
  - exact RSD.functional_step_relation.
  - exact L.
  - exact R.
  - exact O.
Qed.

(** Наблюдения произведения для начальной конъюнкции: каждое конечное
    наблюдение фактического продолжения после ответа левой ветви
    встречается в исполнении произведения. Используется выведенное
    [product_fair_ready] и однозначность шага. *)
Theorem and_product_executes_in : forall B ctx env level a b s
    mid lt ct out r,
  leaf_wf ctx env level (RF.GAnd a b) s ->
  executes (RRunning (RLeaf ctx env level a s)) lt ->
  executes (RRunning (resume (and_continuation B ctx env level b) mid)) ct ->
  executes (RRunning (and_product B ctx env level a b s)) out ->
  in_stream (RAnswer mid) lt ->
  in_stream r ct ->
  in_stream r out.
Proof.
  intros B ctx env level a b s mid lt ct out r W L C O I J.
  unfold and_product in O.
  eapply RSF.product_executes_in with
    (left := RLeaf ctx env level a s)
    (k := and_continuation B ctx env level b)
    (s := mid) (a := lt) (resumed := ct) (out := out) (r := r).
  - apply and_product_fair_ready. exact W.
  - exact RSD.functional_step_relation.
  - exact L.
  - exact C.
  - exact O.
  - exact I.
  - exact J.
Qed.

(** Наблюдения произведения правила: каждое конечное наблюдение
    продолжения, возобновлённого после ответа запроса, встречается в
    исполнении произведения. Структурная корректность и обязательство
    для производной программной формулы уже доказаны, поэтому [rule_product_fair_ready]
    выводится, а не предполагается. *)
Theorem prepared_rule_product_executes_in : forall B ctx env level
    q n a d k s (S : store_normalizes (store s)) vs a' d' sigma s'
    mid (S_mid : store_normalizes (store mid)) lt ct out r,
  prepare_wf ctx env level q n a d k s ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  executes (RRunning (RLeaf ctx env level q s')) lt ->
  executes (RRunning (resume_rule
    (prepared_rule_continuation B ctx env level q a' d' vs sigma k)
    mid S_mid)) ct ->
  executes (RRunning
    (prepared_rule_product B ctx env level q a' d' vs sigma k s')) out ->
  in_stream (RAnswer mid) lt ->
  in_stream r ct ->
  in_stream r out.
Proof.
  intros B ctx env level q n a d k s S vs a' d' sigma s'
    mid S_mid lt ct out r W Prep L C O I J.
  unfold prepared_rule_product in O.
  eapply RSF.rule_product_executes_in with
    (left := RLeaf ctx env level q s')
    (k := prepared_rule_continuation B ctx env level q a' d' vs sigma k)
    (s := mid) (a := lt) (resumed := ct) (out := out) (r := r)
    (S := S_mid).
  - eapply prepared_rule_product_fair_ready; eauto.
  - exact RSD.functional_step_relation.
  - exact L.
  - exact C.
  - exact O.
  - exact I.
  - exact J.
Qed.

(** ** Применения к исполнению начального листа

    Здесь начальная структура — сам корректный лист. Однозначность шага
    отождествляет его фактический первый переход с конструктором
    [Step_and], [Step_or] или [Step_rule_enter]; наблюдение продолжения
    переносится в трассу листа через [inTail]. *)

(** Наблюдения продолжения конъюнкции встречаются в трассе начального
    листа [GAnd a b]. *)
Theorem and_leaf_scheduling_fair : forall (B : Type) (ctx : RF.context)
    (env : environment B) (level : nat) (a b : RF.goal B) (s : state)
    mid lt ct out r,
  leaf_wf ctx env level (RF.GAnd a b) s ->
  executes (RRunning (RLeaf ctx env level a s)) lt ->
  executes (RRunning (resume (and_continuation B ctx env level b) mid)) ct ->
  executes (RRunning (RLeaf ctx env level (RF.GAnd a b) s)) out ->
  in_stream (RAnswer mid) lt ->
  in_stream r ct ->
  in_stream r out.
Proof.
  intros B ctx env level a b s mid lt ct out r W L C O I J.
  inversion O; subst.
  match goal with
  | Hstep : step (RLeaf _ _ _ (RF.GAnd a b) _) _ _,
    Hexec : executes _ _ |- _ =>
      destruct (RSD.step_unique _ _ _ _ _ Hstep
        (Step_and B ctx env level a b s)) as [E Cfg];
      subst
  end.
  constructor.
  eapply RSF.product_executes_in with
    (left := RLeaf ctx env level a s)
    (k := and_continuation B ctx env level b)
    (s := mid) (a := lt) (resumed := ct) (r := r).
  - apply and_product_fair_ready. exact W.
  - exact RSD.functional_step_relation.
  - exact L.
  - exact C.
  - match goal with H : executes (RRunning (RProduct _ _)) _ |- _ =>
      exact H end.
  - exact I.
  - exact J.
Qed.

(** Наблюдения ветви дизъюнкции встречаются в трассе начального листа
    [GOr a b]. Обратное включение для трассы листа неверно из-за
    собственной метки [RTick] первого шага (формальный контрпример в [tests.RuleSearchSchedulingExamples] —
    [or_leaf_reverse_inclusion_fails] ниже); поэтому формулируется только
    перенос наблюдений ветвей. *)
Theorem or_leaf_scheduling_fair : forall (B : Type) (ctx : RF.context)
    (env : environment B) (level : nat) (a b : RF.goal B) (s : state)
    lt rt out r,
  leaf_wf ctx env level (RF.GOr a b) s ->
  executes (RRunning (RLeaf ctx env level a s)) lt ->
  executes (RRunning (RLeaf ctx env level b s)) rt ->
  executes (RRunning (RLeaf ctx env level (RF.GOr a b) s)) out ->
  in_stream r lt \/ in_stream r rt ->
  in_stream r out.
Proof.
  intros B ctx env level a b s lt rt out r W L R O I.
  inversion O; subst.
  match goal with
  | Hstep : step (RLeaf _ _ _ (RF.GOr a b) _) _ _,
    Hexec : executes _ _ |- _ =>
      destruct (RSD.step_unique _ _ _ _ _ Hstep
        (Step_or B ctx env level a b s)) as [E Cfg];
      subst
  end.
  constructor.
  match goal with
  | Hexec : executes (RRunning (RSum (RLeaf _ _ _ a s)
        (RLeaf _ _ _ b s))) _ |- _ =>
      apply (proj2 (RSF.sum_executes_in (RLeaf ctx env level a s)
        (RLeaf ctx env level b s) lt rt _ r
        RSD.functional_step_relation L R Hexec))
  end.
  exact I.
Qed.

(** Наблюдения продолжения правила встречаются в трассе начального листа
    [GRule q n a d k]. Фактическая трасса проходит два такта: вход в
    [RPrepare] и успешную подготовку; оба перехода отождествляются
    однозначностью шага. *)
Theorem rule_leaf_scheduling_fair : forall (B : Type) (ctx : RF.context)
    (env : environment B) (level : nat)
    q n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) (s : state)
    (S : store_normalizes (store s)) vs a' d' sigma s'
    mid (S_mid : store_normalizes (store mid)) lt ct out r,
  leaf_wf ctx env level (RF.GRule q n a d k) s ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  executes (RRunning (RLeaf ctx env level q s')) lt ->
  executes (RRunning (resume_rule
    (prepared_rule_continuation B ctx env level q a' d' vs sigma k)
    mid S_mid)) ct ->
  executes (RRunning (RLeaf ctx env level (RF.GRule q n a d k) s)) out ->
  in_stream (RAnswer mid) lt ->
  in_stream r ct ->
  in_stream r out.
Proof.
  intros B ctx env level q n a d k s S vs a' d' sigma s'
    mid S_mid lt ct out r W Prep L C O I J.
  inversion O; subst.
  match goal with
  | Hstep : step (RLeaf _ _ _ (RF.GRule q n a d k) _) _ _,
    Hexec : executes _ _ |- _ =>
      destruct (RSD.step_unique _ _ _ _ _ Hstep
        (Step_rule_enter B ctx env level q n a d k s)) as [E Cfg];
      subst
  end.
  match goal with
  | Hexec : executes (RRunning (RPrepare ctx env level q n a d k s)) _ |- _ =>
      inversion Hexec; subst
  end.
  match goal with
  | Hstep : step (RPrepare ctx env level q n a d k s) _ _,
    Hexec : executes _ _ |- _ =>
      destruct (RSD.step_unique _ _ _ _ _ Hstep
        (Step_prepare_success B ctx env level q n a d k s vs a' d'
          sigma s' S Prep)) as [E Cfg];
      subst
  end.
  constructor. constructor.
  eapply RSF.rule_product_executes_in with
    (left := RLeaf ctx env level q s')
    (k := prepared_rule_continuation B ctx env level q a' d' vs sigma k)
    (s := mid) (a := lt) (resumed := ct) (r := r) (S := S_mid).
  - eapply prepared_rule_product_fair_ready; eauto.
  - exact RSD.functional_step_relation.
  - exact L.
  - exact C.
  - match goal with H : executes (RRunning (RRuleProduct _ _)) _ |- _ =>
      exact H end.
  - exact I.
  - exact J.
Qed.

(** ** Проверка оснований

    Все результаты опираются на доказанные [structural_step] и
    [derive_clause_wf_obligation_holds] и на однозначность шага
    [RSD.step_unique] (её следствие [RSD.functional_step_relation]);
    новых аксиом в этих рассуждениях не вводится. *)
