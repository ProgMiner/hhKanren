From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Streams Rule.Search.RuleSearch Unification.Unification
  Terms Store Substitution.SubstitutionNormal Rule.Preparation.RulePreparationDerive Rule.Preparation.RulePreparation
  Rule.RuleFormulas.

(** * Свидетели нормализуемости и справедливое планирование

    Само доказательство [store_normalizes] не отождествляется. Вместо этого
    доказывается равенство вычисляемых результатов: нормальные формы
    определяются однозначно, а это равенство переносится через конечные
    обходы формул, список имён контекста и производную программную формулу.
    В рассуждениях о принадлежности списку повторения имён несущественны.

    Далее справедливость означает перенос каждого заданного конечного
    наблюдения, а не обязательное появление ответа или завершение поиска.
    Для произведений явно требуется готовность фактически возникающих
    продолжений; структурное обоснование этой готовности дано в
    [RuleSearchScheduling]. *)

(** Нормальная форма не зависит от выбора доказательства нормализуемости. *)
Lemma normal_form_witness_independent : forall s
    (S S' : store_normalizes s) t,
    normal_form s S t = normal_form s S' t.
Proof.
  intros s S S' t.
  eapply normal_deterministic; apply normal_form_correct.
Qed.

(** Список встречающихся имён нормализованного терма не зависит от свидетеля. *)
Lemma term_free_norm_witness_independent : forall s
    (S S' : store_normalizes s) {B} (env : environment B) (t : term B),
    RulePreparationDerive.term_free_norm s S env t =
    RulePreparationDerive.term_free_norm s S' env t.
Proof.
  intros s S S' B env t.
  induction t as [x|x|b|c|a IHa b IHb]; simpl.
  - rewrite (normal_form_witness_independent s S S' (LVar x)).
    reflexivity.
  - reflexivity.
  - rewrite (normal_form_witness_independent s S S' (env b)).
    reflexivity.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Списки встречающихся имён целей и программных формул совпадают при
    разных свидетелях. *)
Theorem normalized_support_witness_independent :
  (forall B (g : RuleFormulas.goal B), forall s
      (S S' : store_normalizes s) (env : environment B),
    RulePreparationDerive.goal_free_norm s S env g =
    RulePreparationDerive.goal_free_norm s S' env g) /\
  (forall B (d : RuleFormulas.clause B), forall s
      (S S' : store_normalizes s) (env : environment B),
    RulePreparationDerive.clause_free_norm s S env d =
    RulePreparationDerive.clause_free_norm s S' env d).
Proof.
  apply RuleFormulas.formula_mutual_ind.
  - intros B p t s S S' env; simpl.
    apply term_free_norm_witness_independent.
  - intros B a b s S S' env; simpl.
    rewrite (term_free_norm_witness_independent s S S' env a),
      (term_free_norm_witness_independent s S S' env b).
    reflexivity.
  - intros B s S S' env; reflexivity.
  - intros B s S S' env; reflexivity.
  - intros B a Ha b Hb s S S' env; simpl.
    rewrite (Ha s S S' env), (Hb s S S' env). reflexivity.
  - intros B a Ha b Hb s S S' env; simpl.
    rewrite (Ha s S S' env), (Hb s S S' env). reflexivity.
  - intros B a Ha s S S' env; simpl.
    rewrite (Ha s S S' (fun x =>
      match x with None => Cst 0 | Some b => env b end)).
    reflexivity.
  - intros B a Ha s S S' env; simpl.
    rewrite (Ha s S S' (fun x =>
      match x with None => Cst 0 | Some b => env b end)).
    reflexivity.
  - intros B d Hd a Ha s S S' env; simpl.
    rewrite (Hd s S S' env), (Ha s S S' env). reflexivity.
  - intros B q Hq n a Ha d Hd k Hk s S S' env; simpl.
    rewrite (Hq s S S' env),
      (Ha s S S' (RulePreparationDerive.env_binders n env)),
      (Hd s S S' (RulePreparationDerive.env_binders n env)),
      (Hk s S S' env).
    reflexivity.
  - intros B p t s S S' env; simpl.
    apply term_free_norm_witness_independent.
  - intros B g Hg p t s S S' env; simpl.
    rewrite (Hg s S S' env),
      (term_free_norm_witness_independent s S S' env t).
    reflexivity.
  - intros B d Hd s S S' env; simpl.
    rewrite (Hd s S S' (fun x =>
      match x with None => Cst 0 | Some b => env b end)).
    reflexivity.
  - intros B d Hd e He s S S' env; simpl.
    rewrite (Hd s S S' env), (He s S S' env). reflexivity.
Qed.

(** Нормализация термов RulePreparation также не зависит от свидетеля. *)
Lemma rule_norm_term_witness_independent : forall s
    (S S' : store_normalizes s) {B} (t : term B),
    RulePreparation.norm_term s S t = RulePreparation.norm_term s S' t.
Proof.
  intros s S S' B t.
  induction t as [x|x|b|c|a IHa b IHb].
  - change (@lift_runtime B (normal_form s S (LVar x)) =
      @lift_runtime B (normal_form s S' (LVar x))).
    rewrite (normal_form_witness_independent s S S' (LVar x)).
    reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - simpl. now rewrite IHa, IHb.
Qed.

(** Нормализация целей и программных формул RulePreparation не зависит от свидетеля. *)
Theorem rule_norm_witness_independent :
  (forall B (g : RuleFormulas.goal B), forall s
      (S S' : store_normalizes s),
    RulePreparation.norm_goal s S g = RulePreparation.norm_goal s S' g) /\
  (forall B (d : RuleFormulas.clause B), forall s
      (S S' : store_normalizes s),
    RulePreparation.norm_clause s S d = RulePreparation.norm_clause s S' d).
Proof.
  apply RuleFormulas.formula_mutual_ind.
  - intros B p t s S S'; simpl.
    rewrite (rule_norm_term_witness_independent s S S' t). reflexivity.
  - intros B a b s S S'; simpl.
    rewrite (rule_norm_term_witness_independent s S S' a),
      (rule_norm_term_witness_independent s S S' b).
    reflexivity.
  - intros B s S S'; reflexivity.
  - intros B s S S'; reflexivity.
  - intros B a Ha b Hb s S S'; simpl.
    rewrite (Ha s S S'), (Hb s S S'). reflexivity.
  - intros B a Ha b Hb s S S'; simpl.
    rewrite (Ha s S S'), (Hb s S S'). reflexivity.
  - intros B a Ha s S S'; simpl. rewrite (Ha s S S'). reflexivity.
  - intros B a Ha s S S'; simpl. rewrite (Ha s S S'). reflexivity.
  - intros B d Hd a Ha s S S'; simpl.
    rewrite (Hd s S S'), (Ha s S S'). reflexivity.
  - intros B q Hq n a Ha d Hd k Hk s S S'; simpl.
    rewrite (Hq s S S'), (Ha s S S'), (Hd s S S'), (Hk s S S').
    reflexivity.
  - intros B p t s S S'; simpl.
    rewrite (rule_norm_term_witness_independent s S S' t). reflexivity.
  - intros B g Hg p t s S S'; simpl.
    rewrite (Hg s S S'),
      (rule_norm_term_witness_independent s S S' t).
    reflexivity.
  - intros B d Hd s S S'; simpl. rewrite (Hd s S S'). reflexivity.
  - intros B d Hd e He s S S'; simpl.
    rewrite (Hd s S S'), (He s S S'). reflexivity.
Qed.

(** Список встречающихся имён замыкания не зависит от свидетеля. *)
Lemma closure_free_support_witness_independent : forall s
    (S S' : store_normalizes s) c,
    RulePreparationDerive.closure_free_support s S c =
    RulePreparationDerive.closure_free_support s S' c.
Proof.
  intros s S S' [B d env]. unfold RulePreparationDerive.closure_free_support.
  apply (proj2 normalized_support_witness_independent B d s S S' env).
Qed.

(** Список встречающихся имён контекста замыканий не зависит от свидетеля. *)
Lemma context_free_support_witness_independent : forall s
    (S S' : store_normalizes s) ctx,
    RulePreparationDerive.context_free_support s S ctx =
    RulePreparationDerive.context_free_support s S' ctx.
Proof.
  intros s S S' ctx. unfold RulePreparationDerive.context_free_support.
  induction ctx as [|c ctx IH]; simpl; [reflexivity|].
  rewrite (closure_free_support_witness_independent s S S' c), IH.
  reflexivity.
Qed.

(** Производная по контексту и нормализованному состоянию — та же формула
    при любом предъявленном свидетеле нормализуемости. *)
Lemma derive_ctx_witness_independent : forall B (s : state)
    (S S' : store_normalizes (store s)) (env : environment B)
    (q a : RuleFormulas.goal B) (d : RuleFormulas.clause B)
    vs sigma ctx,
    RulePreparationDerive.derive_ctx s S env q a d vs sigma ctx =
    RulePreparationDerive.derive_ctx s S' env q a d vs sigma ctx.
Proof.
  intros B s S S' env q a d vs sigma ctx.
  unfold RulePreparationDerive.derive_ctx.
  rewrite (context_free_support_witness_independent (store s) S S' ctx).
  unfold RulePreparationDerive.derive, store_lookup_instance.
  rewrite (proj1 normalized_support_witness_independent B q
    (store s) S S' env).
  rewrite (proj1 normalized_support_witness_independent B a
    (store s) S S' env).
  rewrite (proj2 normalized_support_witness_independent B d
    (store s) S S' env).
  rewrite (proj2 rule_norm_witness_independent B
    (RulePreparationDerive.sigma_subst_clause
      (fun x => match StoreImpl.lookup x sigma with
                | Some t => t | None => LVar x end) d)
    (store s) S S').
  reflexivity.
Qed.

(** Возобновлённое дерево содержит только вычисленные данные, и потому его
    результат не зависит от свидетельства, переданного нормализации. *)
Lemma resume_rule_witness_independent : forall k s
    (S S' : store_normalizes (store s)),
    resume_rule k s S = resume_rule k s S'.
Proof.
  intros k s S S'. unfold resume_rule.
  rewrite (derive_ctx_witness_independent
    (rr_binders k) s S S' (rr_env k) (rr_query k)
    (rr_open_premise k) (rr_open_conclusion k) (rr_fresh k)
    (rr_match_store k) (rr_context k)).
  reflexivity.
Qed.

(** * Справедливость планировщика поиска с [GRule]

    Здесь доказывается только перенос конечных наблюдений в составной
    поток. В применении к полноте индукция даёт наблюдение ответа
    продолжения, а планировщик переносит его в исходное исполнение.
    Справедливость не строит ответ продолжения и не доказывает свойств
    [RulePreparationDerive.derive_ctx]; для произведений предъявляется
    готовность всех фактически возникающих продолжений. *)

(** Функциональность шага — явное структурное условие синхронизации двух
    независимо заданных исполнений одного поддерева. Она не предполагает
    появления какого-либо ответа или конечного наблюдения. *)
Definition functional_step_relation : Prop :=
  forall t l1 c1 l2 c2, step t l1 c1 -> step t l2 c2 ->
    l1 = l2 /\ c1 = c2.

(** При функциональном шаге два исполнения одной конфигурации
    поэлементно совпадают. Сравниваются метки и переходы, но не равенство
    потенциально бесконечных потоков. *)
Lemma executes_unique : forall (Functional : functional_step_relation) c a b,
    executes c a -> executes c b -> equal_streams a b.
Proof.
  cofix CIH. intros Functional c a b A B.
  inversion A; inversion B; subst; try discriminate.
  - constructor.
  - injection H5 as E; subst tree0.
    match goal with
    | X : step ?t ?l ?c, Y : step ?t ?l' ?c' |- _ =>
        destruct (Functional _ _ _ _ _ X Y) as [E C]; subst
    end.
    constructor; [reflexivity|]. eapply CIH; eassumption.
Qed.

(** Чередование с пустым вторым потоком совпадает с первым по наблюдениям. *)
Lemma interleave_right_nil : forall (a b : @stream label),
    equal_streams a b -> interleave a Nil b.
Proof.
  intros a b E. inversion E; subst.
  - constructor. constructor.
  - constructor. constructor. assumption.
Qed.

(** У исполнения суммы наблюдаемые метки образуют чередование исполнений
    обеих ветвей. Уникальность шага синхронизирует предъявленные исполнения
    с теми переходами, которые реально выбирает сумма. *)
Lemma sum_executes_interleave : forall left right a b out,
    functional_step_relation ->
    executes (RRunning left) a -> executes (RRunning right) b ->
    executes (RRunning (RSum left right)) out -> interleave a b out.
Proof.
  cofix CIH. intros left right a b out Functional A B O.
  inversion A; subst. inversion O; subst.
  inversion H2; subst;
    match goal with
    | X : step left ?l ?c, Y : step left ?l' ?c' |- _ =>
        destruct (Functional _ _ _ _ _ X Y) as [E C]; subst
    end; constructor.
  - match goal with X : executes RStop _ |- _ => inversion X; subst end.
    apply interleave_right_nil.
    eapply executes_unique; eassumption.
  - eapply CIH; eassumption.
Qed.

(** Сумма сохраняет в точности конечные наблюдения обеих исполненных
    альтернатив; этот факт не требует готовности дерева или корректности
    [derive_ctx]. *)
Theorem sum_executes_in : forall left right a b out r,
    functional_step_relation ->
    executes (RRunning left) a -> executes (RRunning right) b ->
    executes (RRunning (RSum left right)) out ->
    (in_stream r out <-> in_stream r a \/ in_stream r b).
Proof.
  intros left right a b out r Functional A B O.
  apply interleave_in. eapply sum_executes_interleave; eauto.
Qed.

(** Достижимость транзитивна: конечные продолжающиеся префиксы можно
    склеить. *)
Lemma tree_reaches_trans : forall a b c,
    tree_reaches a b -> tree_reaches b c -> tree_reaches a c.
Proof.
  intros a b c H. revert c.
  induction H; intros c Hbc.
  - exact Hbc.
  - eapply Reaches_step; [exact H|]. eapply IHtree_reaches; exact Hbc.
Qed.

(** Условие обслуживания обычного произведения касается только его
    планировщика: каждое достижимое состояние левой query-ветви, выдающее
    ответ, должно иметь готовое продолжение; если query остаётся живой, должна
    быть готова и отложенная product-ветвь. Условие ничего не говорит о том,
    какие ответы эти деревья обязаны выдавать. *)
Definition product_fair_ready (left : search_tree) (k : continuation) : Prop :=
  forall u, tree_reaches left u ->
    forall s next, step u (RAnswer s) next ->
      future_ready (resume k s) /\
      match next with
      | RStop => True
      | RRunning u' => future_ready (RProduct u' k)
      end.

(** Условие справедливого обслуживания [RRuleProduct]. Для каждого ответа
    query и каждого предъявленного доказательства нормализуемости его
    хранилища производная continuation-ветвь должна быть готова; при живом
    остатке query готовым должен быть и отложенный [RRuleProduct]. Это
    планировочная гипотеза, а не предположение о soundness или корректности
    [derive_ctx]. *)
Definition rule_product_fair_ready (left : search_tree)
    (k : rule_continuation) : Prop :=
  forall u, tree_reaches left u ->
    forall s next, step u (RAnswer s) next ->
      forall S : store_normalizes (store s),
        future_ready (resume_rule k s S) /\
        match next with
        | RStop => True
        | RRunning u' => future_ready (RRuleProduct u' k)
        end.

(** Продолжающийся шаг query-дерева сохраняет все обязательства
    [product_fair_ready] для его преемника. *)
Lemma product_fair_ready_after : forall left k l left',
    product_fair_ready left k -> step left l (RRunning left') ->
    product_fair_ready left' k.
Proof.
  intros left k l left' Hready Hstep u Hreach s next Hanswer.
  eapply Hready; [|exact Hanswer].
  eapply Reaches_step; eauto.
Qed.

(** Продолжающийся шаг query-дерева сохраняет все обязательства
    [rule_product_fair_ready] для его преемника. *)
Lemma rule_product_fair_ready_after : forall left k l left',
    rule_product_fair_ready left k -> step left l (RRunning left') ->
    rule_product_fair_ready left' k.
Proof.
  intros left k l left' Hready Hstep u Hreach s next Hanswer S.
  eapply Hready; [|exact Hanswer].
  eapply Reaches_step; eauto.
Qed.

(** Справедливость одного ответа произведения: все конечные наблюдения
    исполнения соответствующего continuation сохраняются. Если query
    продолжает работу, требование [product_fair_ready] обеспечивает
    вспомогательное исполнение отложенной ветви суммы, которое может быть
    бесконечным; переносится заданное конечное наблюдение. *)
Lemma product_first_answer_in : forall left k s next out resumed r,
    product_fair_ready left k ->
    functional_step_relation ->
    step left (RAnswer s) next ->
    executes (RRunning (RProduct left k)) out ->
    executes (RRunning (resume k s)) resumed ->
    in_stream r resumed -> in_stream r out.
Proof.
  intros left k s next out resumed r Ready Functional S O R I.
  inversion O; subst.
  inversion H0; subst.
  - destruct (Functional _ _ _ _ _ S H6) as [E C].
    destruct l0; simpl in H3; try contradiction; discriminate.
  - destruct (Functional _ _ _ _ _ S H6) as [E C].
    destruct l0; simpl in H3; try contradiction; discriminate.
  - destruct (Functional _ _ _ _ _ S H5) as [E C].
    inversion E; subst. right.
    eapply in_equal_streams; [|exact I].
    exact (executes_unique Functional _ _ _ R H1).
  - destruct (Functional _ _ _ _ _ S H5) as [E C].
    inversion E; subst. right.
    destruct (Ready left (Reaches_refl left) s0 (RRunning left') S)
      as [ResumeReady ProductReady].
    destruct (ready_trace (RRunning (resume k s0)) ResumeReady)
      as [|h resumed_tail]
      eqn:ResumeTrace.
    + assert (Impossible : executes (RRunning (resume k s0)) Nil).
      { rewrite <- ResumeTrace. apply ready_trace_executes. }
      inversion Impossible.
    + assert (ResumeExec : executes (RRunning (resume k s0))
          (Cons h resumed_tail)) by
          (rewrite <- ResumeTrace; apply ready_trace_executes).
      destruct (ready_trace (RRunning (RProduct left' k)) ProductReady)
        as [|h' rest'] eqn:ProductTrace.
      * assert (Impossible : executes (RRunning (RProduct left' k)) Nil).
        { rewrite <- ProductTrace. apply ready_trace_executes. }
        inversion Impossible.
      * assert (ProductExec : executes (RRunning (RProduct left' k))
            (Cons h' rest')) by
          (rewrite <- ProductTrace; apply ready_trace_executes).
        apply (proj2 (sum_executes_in _ _ _ _ _ r Functional
          ResumeExec ProductExec H1)).
        left. eapply in_equal_streams.
        -- exact (executes_unique Functional _ _ _ R ResumeExec).
        -- exact I.
Qed.

(** Всякое конечное наблюдение продолжения ответа, появляющегося на
    конечной позиции левой query-трассы, встречается и в трассе произведения.
    Предпосылка [product_fair_ready] нужна для порождения исполнений ветвей,
    между которыми чередует scheduler; она не предполагает целевого
    наблюдения. *)
Theorem product_executes_in : forall left k s a resumed out r,
    product_fair_ready left k ->
    functional_step_relation ->
    executes (RRunning left) a ->
    executes (RRunning (resume k s)) resumed ->
    executes (RRunning (RProduct left k)) out ->
    in_stream (RAnswer s) a -> in_stream r resumed -> in_stream r out.
Proof.
  intros left k s a resumed out r Ready Functional A R O I J.
  remember (RAnswer s) as target eqn:E.
  revert left out Ready A O E.
  induction I; intros left out Ready A O E; subst.
  - inversion A; subst; try discriminate.
    eapply product_first_answer_in; eauto.
  - inversion A; subst; try discriminate.
    inversion O; subst; try discriminate.
    match goal with H : step (RProduct _ _) _ _ |- _ => inversion H; subst end;
      match goal with
      | X : step left ?l ?c, Y : step left ?l' ?c' |- _ =>
          destruct (Functional _ _ _ _ _ X Y) as [Eq C]; subst
      end.
    + match goal with H : executes RStop ?tr, J : in_stream _ ?tr |- _ =>
        inversion H; subst; inversion J end.
    + right. eapply IHI with (left := left') (out := rest).
      * eapply product_fair_ready_after; eauto.
      * exact H3.
      * exact H1.
      * reflexivity.
    + match goal with H : executes RStop ?tr, J : in_stream _ ?tr |- _ =>
        inversion H; subst; inversion J end.
    + constructor.
      destruct (Ready left (Reaches_refl left) s0
        (RRunning left') H2) as [ResumeReady ProductReady].
      destruct (ready_trace (RRunning (resume k s0)) ResumeReady)
        as [|h resumed_tail] eqn:ResumeTrace.
      * assert (Impossible : executes (RRunning (resume k s0)) Nil).
        { rewrite <- ResumeTrace. apply ready_trace_executes. }
        inversion Impossible.
      * assert (ResumeExec : executes (RRunning (resume k s0))
          (Cons h resumed_tail)) by
          (rewrite <- ResumeTrace; apply ready_trace_executes).
        destruct (ready_trace (RRunning (RProduct left' k)) ProductReady)
          as [|h' product_tail] eqn:ProductTrace.
        -- assert (Impossible : executes (RRunning (RProduct left' k)) Nil).
           { rewrite <- ProductTrace. apply ready_trace_executes. }
           inversion Impossible.
        -- assert (ProductExec : executes (RRunning (RProduct left' k))
             (Cons h' product_tail)) by
             (rewrite <- ProductTrace; apply ready_trace_executes).
           assert (Ready' : product_fair_ready left' k).
           { eapply product_fair_ready_after; eauto. }
           apply (proj2 (sum_executes_in _ _ _ _ _ r Functional
             ResumeExec ProductExec H1)).
           right. eapply IHI with (left := left')
             (out := Cons h' product_tail).
           ++ exact Ready'.
           ++ exact H3.
           ++ exact ProductExec.
           ++ reflexivity.
Qed.

(** Справедливость одного ответа query внутри [RRuleProduct]. Конкретная
    производная программная формула — лишь часть фактической continuation-ветви;
    утверждение о семантической корректности производной не делается. *)
Lemma rule_product_first_answer_in : forall left k s next out resumed r S,
    rule_product_fair_ready left k ->
    functional_step_relation ->
    step left (RAnswer s) next ->
    executes (RRunning (RRuleProduct left k)) out ->
    executes (RRunning (resume_rule k s S)) resumed ->
    in_stream r resumed -> in_stream r out.
Proof.
  intros left k s next out resumed r S Ready Functional Hstep O R I.
  inversion O; subst.
  inversion H0; subst.
  - destruct (Functional _ _ _ _ _ Hstep H6) as [E C].
    destruct l0; simpl in H3; try contradiction; discriminate.
  - destruct (Functional _ _ _ _ _ Hstep H6) as [E C].
    destruct l0; simpl in H3; try contradiction; discriminate.
  - destruct (Functional _ _ _ _ _ Hstep H5) as [E C].
    inversion E; subst.
    assert (ResumeEq : resume_rule k s0 S0 = resume_rule k s0 S).
    { apply resume_rule_witness_independent. }
    rewrite <- ResumeEq in R.
    right. eapply in_equal_streams; [|exact I].
    exact (executes_unique Functional _ _ _ R H1).
  - destruct (Functional _ _ _ _ _ Hstep H5) as [E C].
    inversion E; subst.
    assert (ResumeEq : resume_rule k s0 S0 = resume_rule k s0 S).
    { apply resume_rule_witness_independent. }
    rewrite <- ResumeEq in R.
    right.
    destruct (Ready left (Reaches_refl left) s0 (RRunning left') H5 S0)
      as [ResumeReady ProductReady].
    destruct (ready_trace (RRunning (resume_rule k s0 S0)) ResumeReady)
      as [|h resumed_tail] eqn:ResumeTrace.
    + assert (Impossible : executes (RRunning (resume_rule k s0 S0)) Nil).
      { rewrite <- ResumeTrace. apply ready_trace_executes. }
      inversion Impossible.
    + assert (ResumeExec : executes (RRunning (resume_rule k s0 S0))
          (Cons h resumed_tail)) by
           (rewrite <- ResumeTrace; apply ready_trace_executes).
      destruct (ready_trace (RRunning (RRuleProduct left' k)) ProductReady)
        as [|h' product_tail] eqn:ProductTrace.
      * assert (Impossible : executes (RRunning (RRuleProduct left' k)) Nil).
        { rewrite <- ProductTrace. apply ready_trace_executes. }
        inversion Impossible.
      * assert (ProductExec : executes (RRunning (RRuleProduct left' k))
            (Cons h' product_tail)) by
          (rewrite <- ProductTrace; apply ready_trace_executes).
        apply (proj2 (sum_executes_in _ _ _ _ _ r Functional
          ResumeExec ProductExec H1)).
        left. eapply in_equal_streams.
        -- exact (executes_unique Functional _ _ _ R ResumeExec).
        -- exact I.
Qed.

(** Полная формулировка для каждого конечного наблюдения продолжения,
    соответствующего ответу query на конечной позиции: оно сохраняется
    планировщиком [RRuleProduct] при явном условии готовности возникающих
    продолжений. Это не полнота или soundness [derive_ctx]. *)
Theorem rule_product_executes_in : forall left k s a resumed out r S,
    rule_product_fair_ready left k ->
    functional_step_relation ->
    executes (RRunning left) a ->
    executes (RRunning (resume_rule k s S)) resumed ->
    executes (RRunning (RRuleProduct left k)) out ->
    in_stream (RAnswer s) a -> in_stream r resumed -> in_stream r out.
Proof.
  intros left k s a resumed out r S Ready Functional A R O I J.
  remember (RAnswer s) as target eqn:E.
  revert left out Ready A O E.
  induction I; intros left out Ready A O E; subst.
  - inversion A; subst; try discriminate.
    eapply rule_product_first_answer_in; eauto.
  - inversion A; subst; try discriminate.
    inversion O; subst; try discriminate.
    inversion H0; subst;
      match goal with
      | X : step left ?l ?c, Y : step left ?l' ?c' |- _ =>
          destruct (Functional _ _ _ _ _ X Y) as [Eq C]; subst
      end.
    + match goal with H : executes RStop ?tr, J : in_stream _ ?tr |- _ =>
        inversion H; subst; inversion J end.
    + right. eapply IHI with (left := left') (out := rest).
      * eapply rule_product_fair_ready_after; eauto.
      * exact H3.
      * exact H1.
      * reflexivity.
     + match goal with H : executes RStop ?tr, J : in_stream _ ?tr |- _ =>
         inversion H; subst; inversion J end.
     + constructor.
       destruct (Ready left (Reaches_refl left) s0
         (RRunning left') H2 S0) as [ResumeReady ProductReady].
      destruct (ready_trace (RRunning (resume_rule k s0 S0)) ResumeReady)
        as [|h resumed_tail] eqn:ResumeTrace.
      * assert (Impossible : executes (RRunning (resume_rule k s0 S0)) Nil).
        { rewrite <- ResumeTrace. apply ready_trace_executes. }
        inversion Impossible.
      * assert (ResumeExec : executes (RRunning (resume_rule k s0 S0))
          (Cons h resumed_tail)) by
          (rewrite <- ResumeTrace; apply ready_trace_executes).
        destruct (ready_trace (RRunning (RRuleProduct left' k)) ProductReady)
          as [|h' product_tail] eqn:ProductTrace.
        -- assert (Impossible : executes (RRunning (RRuleProduct left' k)) Nil).
           { rewrite <- ProductTrace. apply ready_trace_executes. }
           inversion Impossible.
        -- assert (ProductExec : executes (RRunning (RRuleProduct left' k))
             (Cons h' product_tail)) by
             (rewrite <- ProductTrace; apply ready_trace_executes).
           assert (Ready' : rule_product_fair_ready left' k).
           { eapply rule_product_fair_ready_after; eauto. }
           apply (proj2 (sum_executes_in _ _ _ _ _ r Functional
             ResumeExec ProductExec H1)).
           right. eapply IHI with (left := left')
             (out := Cons h' product_tail).
           ++ exact Ready'.
           ++ exact H3.
           ++ exact ProductExec.
           ++ reflexivity.
Qed.

(** Функциональность перехода предъявляется явно. Леммы
    [RulePreparationDerive.close_body_open] и [RulePreparationDerive.derive_wf]
    доказаны и завершены [Qed]. Независимость вычисленного дерева выводится
    из детерминированности нормальной формы. *)
