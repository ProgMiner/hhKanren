From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  HM.Program.HMProgram HM.Program.HMProgramMatching.
Require Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Completeness.RuleSearchCompletenessMatchingEligibility.
Require Import HM.Lexical.HMLexicalSuppliedFrames.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RD := RulePreparationDerive.
Module RP := RulePreparation.
Module RS := RuleSearch.
Module RSI := RuleSearchInvariants.
Module ME := RuleSearchCompletenessMatchingEligibility.

(** * Синтаксический контроль операционного поиска HM

    Инвариант рассматривает все программные ветви, а не только выбранный
    чистый вывод. Сохранение переходами обеспечивает операционную
    предпосылку сопоставления для структурно корректного корневого листа.
    Предоставленные одноатомные схемы безопасны и при произвольном порядке
    клауз. Это свойство подготовки сопоставления, а не существования
    ответа; направляющий протокол HM доказывается отдельно. *)

(** Фактная клауза не содержит тел правил; конъюнкция сохраняется,
    поскольку её ветви могут быть отдельно выбраны при обратном поиске. *)
Fixpoint hm_matching_fact_clause {B} (c : RF.clause B) : Prop :=
  match c with
  | RF.DAtom _ _ => True
  | RF.DForall body => hm_matching_fact_clause body
  | RF.DAnd x y =>
      hm_matching_fact_clause x /\ hm_matching_fact_clause y
  | RF.DImplies _ _ _ => False
  end.

(** Допустимые цели содержат [rule] только в форме [type_let].
    Заключение [rule] является фактом, чтобы производная не создавала
    новых тел правил. Проверяются также отложенные продолжения. *)
Fixpoint hm_matching_safe_goal {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAnd x y | RF.GOr x y =>
      hm_matching_safe_goal x /\ hm_matching_safe_goal y
  | RF.GExists body | RF.GForall body => hm_matching_safe_goal body
  | RF.GImplies clause body =>
      hm_matching_safe_clause clause /\ hm_matching_safe_goal body
  | RF.GRule q n premise conclusion body =>
      hm_matching_rule_shape q n premise /\
      hm_matching_fact_clause conclusion /\
      hm_matching_safe_goal q /\ hm_matching_safe_goal body
  | _ => True
  end
with hm_matching_safe_clause {B} (c : RF.clause B) : Prop :=
  match c with
  | RF.DAtom _ _ => True
  | RF.DImplies body _ _ => hm_matching_safe_goal body
  | RF.DForall body => hm_matching_safe_clause body
  | RF.DAnd x y =>
      hm_matching_safe_clause x /\ hm_matching_safe_clause y
  end.

(** Фактная клауза безопасна как обратный фокус независимо от окружения. *)
Lemma hm_matching_fact_safe :
    forall B (c : RF.clause B),
    hm_matching_fact_clause c -> hm_matching_safe_clause c.
Proof.
  intros B c. induction c; simpl; intros Shape; auto; try contradiction.
  destruct Shape. split; auto.
Qed.

(** Открытие связанных имён не создаёт тел в фактной клаузе. *)
Lemma hm_matching_fact_rename_open :
    forall B (c : RF.clause B), hm_matching_fact_clause c ->
    forall C (pm : B -> option C) witness,
      hm_matching_fact_clause (RI.rename_open_clause pm witness c).
Proof.
  intros B c. induction c; intros Shape C pm witness; simpl in *;
    try contradiction; auto.
  destruct Shape. split; auto.
Qed.

(** Открытие телескопа сохраняет фактную форму заключения. *)
Lemma hm_matching_fact_open_telescope :
    forall n B (c : RF.clause (RF.binders n B)),
    hm_matching_fact_clause c -> forall dflt ts,
    hm_matching_fact_clause (RI.open_telescope_clause dflt ts n c).
Proof.
  induction n as [|n IH]; intros B c Shape dflt ts; simpl.
  - exact Shape.
  - apply IH. apply hm_matching_fact_rename_open. exact Shape.
Qed.

(** Свободная подстановка и нормализация сохраняют фактную грамматику. *)
Lemma hm_matching_fact_substitution :
    forall B (c : RF.clause B), hm_matching_fact_clause c ->
    forall sigma, hm_matching_fact_clause (RD.sigma_subst_clause sigma c).
Proof.
  intros B c. induction c; intros Shape sigma; simpl in *;
    try contradiction; auto.
  destruct Shape. split; auto.
Qed.

(** Нормализация не добавляет в программную формулу тела правил. *)
Lemma hm_matching_fact_normal :
    forall B (c : RF.clause B), hm_matching_fact_clause c ->
    forall s S, hm_matching_fact_clause (RP.norm_clause s S c).
Proof.
  unfold RP.norm_clause.
  intros B c. induction c; intros Shape s S; simpl in *;
    try contradiction; auto.
  destruct Shape. split; auto.
Qed.

(** Одно закрытие связанного имени не меняет грамматику фактов. *)
Lemma hm_matching_fact_close :
    forall B (c : RF.clause B), hm_matching_fact_clause c ->
    forall x (sh : B -> option B) markers,
    hm_matching_fact_clause (RD.closeCen x sh markers c).
Proof.
  intros B c. induction c; intros Shape x sh markers; simpl in *;
    try contradiction; auto.
  destruct Shape. split; auto.
Qed.

(** Закрытие конечного списка сохраняет фактную форму целиком. *)
Lemma hm_matching_fact_close_many :
    forall vars B (c : RF.clause B), hm_matching_fact_clause c ->
    hm_matching_fact_clause (RD.close_many vars c).
Proof.
  induction vars as [|x xs IH]; intros B c Shape; simpl.
  - exact Shape.
  - unfold RD.close_body. apply hm_matching_fact_close. now apply IH.
Qed.

(** Производная из любого фактного заключения остаётся фактом при
    произвольных состоянии, матчинге и полном захваченном контексте. *)
Theorem hm_matching_derive_fact :
    forall B s (S : store_normalizes (store s)) (env : environment B)
      q a (d : RF.clause B) vs sigma ctx,
    hm_matching_fact_clause d ->
    hm_matching_fact_clause (RD.derive_ctx s S env q a d vs sigma ctx).
Proof.
  intros. unfold RD.derive_ctx, RD.derive, store_lookup_instance.
  apply hm_matching_fact_close_many.
  apply hm_matching_fact_normal.
  now apply hm_matching_fact_substitution.
Qed.

(** Успешная подготовка сохраняет фактную форму открытого заключения,
    независимо от результата сопоставления. *)
Lemma hm_matching_prepare_fact :
    forall B level s (S : store_normalizes (store s)) (env : environment B)
      q n a (d : RF.clause (RF.binders n B)) vs a' d' sigma prepared,
    hm_matching_fact_clause d ->
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared) ->
    hm_matching_fact_clause d'.
Proof.
  intros B level s S env q n a d vs a' d' sigma prepared Fact Prepare.
  unfold RP.prepare in Prepare.
  destruct (RP.allocate_fresh level n s) as [fresh new] eqn:Alloc.
  destruct (RP.match_closed_goals (store s) S env fresh
    (RI.open_telescope_goal (Cst 0) (map LVar fresh) n a) q)
    eqn:Match; try discriminate.
  inversion Prepare; subst. now apply hm_matching_fact_open_telescope.
Qed.

(** Контекст безопасен, когда безопасно тело каждого замыкания. *)
Definition hm_matching_safe_context (ctx : RF.context) : Prop :=
  Forall (fun c => hm_matching_safe_clause (RF.closure_clause c)) ctx.

(** Обычное отложенное продолжение хранит безопасные контекст и цель. *)
Definition hm_matching_safe_continuation (k : RS.continuation) : Prop :=
  hm_matching_safe_context (RS.rcont_context k) /\
  hm_matching_safe_goal (RS.rcont_goal k).

(** Отложенное продолжение [rule] дополнительно хранит фактное открытое
    заключение, из которого позднее строится локальная производная. *)
Definition hm_matching_safe_rule_continuation
    (k : RS.rule_continuation) : Prop :=
  hm_matching_safe_context (RS.rr_context k) /\
  hm_matching_fact_clause (RS.rr_open_conclusion k) /\
  hm_matching_safe_goal (RS.rr_continuation k).

(** Синтаксическая безопасность всех активных узлов и сохранённых
    продолжений дерева; никакая ветвь не считается заведомо успешной. *)
Fixpoint hm_matching_safe_tree (tree : RS.search_tree) : Prop :=
  match tree with
  | RS.RLeaf ctx _ _ goal _ =>
      hm_matching_safe_context ctx /\ hm_matching_safe_goal goal
  | RS.RSelect ctx rest _ _ _ _ =>
      hm_matching_safe_context ctx /\ hm_matching_safe_context rest
  | RS.RBackchain ctx _ _ clause _ _ _ =>
      hm_matching_safe_context ctx /\ hm_matching_safe_clause clause
  | RS.RPrepare ctx _ _ q n a d k _ =>
      hm_matching_safe_context ctx /\ hm_matching_rule_shape q n a /\
      hm_matching_fact_clause d /\ hm_matching_safe_goal q /\
      hm_matching_safe_goal k
  | RS.RSum x y => hm_matching_safe_tree x /\ hm_matching_safe_tree y
  | RS.RProduct x k =>
      hm_matching_safe_tree x /\ hm_matching_safe_continuation k
  | RS.RRuleProduct x k =>
      hm_matching_safe_tree x /\ hm_matching_safe_rule_continuation k
  end.

(** Обычное возобновление сохраняет безопасную цель и контекст. *)
Lemma hm_matching_resume_safe :
    forall k s, hm_matching_safe_continuation k ->
    hm_matching_safe_tree (RS.resume k s).
Proof. intros [ctx B env level goal] s Safe. exact Safe. Qed.

(** Возобновление [rule] добавляет только безопасную фактную производную;
    её вычисление использует настоящий полный старый контекст. *)
Lemma hm_matching_resume_rule_safe :
    forall k s S, hm_matching_safe_rule_continuation k ->
    hm_matching_safe_tree (RS.resume_rule k s S).
Proof.
  intros [ctx B env level q a d vs sigma body] s S [Context [Fact Goal]].
  simpl in *. split; [|exact Goal]. constructor; [|exact Context].
  apply hm_matching_fact_safe. now apply hm_matching_derive_fact.
Qed.

(** Один реальный такт сохраняет синтаксическую безопасность всех
    продолжающихся ветвей, включая отложенные продолжения планировщика. *)
Theorem hm_matching_safe_step :
    forall tree label next,
    RS.step tree label next ->
    hm_matching_safe_tree tree ->
    match next with
    | RS.RStop => True
    | RS.RRunning result => hm_matching_safe_tree result
    end.
Proof.
  intros tree label next Step. induction Step;
    cbn [hm_matching_safe_tree hm_matching_safe_goal hm_matching_safe_clause
      hm_matching_safe_context hm_matching_safe_continuation
      hm_matching_safe_rule_continuation] in *;
    intros Safe; try tauto.
  all: try solve [destruct Safe as [Context [Clause Goal]];
    split; [constructor; assumption|assumption]].
  all: try solve [destruct Safe as [Context [Shape [Fact [Query Goal]]]];
    split; [split; assumption|];
    repeat split; auto;
    eapply hm_matching_prepare_fact; eauto].
  all: try solve [destruct Safe as [Context Rest]; inversion Rest; subst; tauto].
  all: try solve [apply hm_matching_resume_safe; tauto].
  all: try solve [apply hm_matching_resume_rule_safe; tauto].
  all: try solve [destruct Safe as [Left Right]; split;
    [apply hm_matching_resume_safe; exact Right|split; auto]].
  all: try solve [destruct Safe as [Left Right]; split;
    [apply hm_matching_resume_rule_safe; exact Right|split; auto]].
  all: unfold hm_matching_safe_continuation; simpl; tauto.
Qed.

(** Безопасность сохраняется на любом конечном операционно достижимом
    дереве; ответа и завершения поиска это не предполагает. *)
Theorem hm_matching_safe_reachable :
    forall initial reached,
    RS.tree_reaches initial reached ->
    hm_matching_safe_tree initial -> hm_matching_safe_tree reached.
Proof.
  intros initial reached Reach. induction Reach; intro Safe; auto.
  apply IHReach. exact (hm_matching_safe_step _ _ _ H Safe).
Qed.

(** В любом активном узле подготовки безопасного дерева запрос и
    открываемая посылка имеют точную форму программы [type_let]. *)
Lemma hm_matching_safe_active_prepare :
    forall tree active, ME.active_subtree tree active ->
    hm_matching_safe_tree tree ->
    forall B ctx (env : environment B) level q n a d k s,
    active = @RS.RPrepare B ctx env level q n a d k s ->
    hm_matching_rule_shape q n a.
Proof.
  intros tree active Active. induction Active; intros Safe
    B ctx env level q n a d goalK s Eq.
  - subst t. simpl in Safe. tauto.
  - simpl in Safe. eapply IHActive; [tauto|exact Eq].
  - simpl in Safe. eapply IHActive; [tauto|exact Eq].
  - simpl in Safe. eapply IHActive; [tauto|exact Eq].
  - simpl in Safe. eapply IHActive; [tauto|exact Eq].
Qed.

(** Каждая из девяти статических клауз удовлетворяет синтаксическому
    контролю; единственный [rule] имеет конкретную форму [type_let]. *)
Lemma hm_matching_program_safe :
    Forall (fun c => hm_matching_safe_clause (RF.closure_clause c)) hm_context.
Proof.
  unfold hm_context, hm_program.
  cbn [hm_matching_safe_clause hm_matching_safe_goal hm_matching_fact_clause
    lookup_zero lookup_succ type_int type_bool type_var type_lam
    type_app type_pair type_let].
  repeat constructor; simpl; try exact I; repeat split; try exact I.
Qed.

(** Телескоп предоставленного связывания не содержит тел правил. *)
Lemma hm_matching_supplied_fact :
    forall B (d : RF.clause B) key,
    hm_supplied_binding key d -> hm_matching_fact_clause d.
Proof.
  intros B d. induction d; intros key Shape; simpl in *;
    try contradiction; eauto.
Qed.

(** Добавление предоставленных схем не меняет безопасность программы. *)
Lemma hm_matching_supplied_safe :
    forall keys local, hm_supplied_stack keys local ->
    hm_matching_safe_context (local ++ hm_context).
Proof.
  intros keys local Stack.
  unfold hm_matching_safe_context. apply Forall_app.
  split; [|apply hm_matching_program_safe].
  induction Stack; constructor; auto.
  apply hm_matching_fact_safe. eapply hm_matching_supplied_fact; eauto.
Qed.

(** Синтаксическая безопасность контекста и структурная корректность
    атомарного листа вместе дают [matching_well_formed] для всего
    достижимого дерева. Три аргумента [typeof] могут быть открытыми
    runtime-термами; ни типизация экземпляра, ни наличие ответа
    не требуются. *)
Theorem hm_matching_root_well_formed :
    forall ctx e ns t level s,
    hm_matching_safe_context ctx ->
    RS.leaf_wf ctx closed_environment level (typeof e ns t) s ->
    ME.matching_well_formed
      (RS.RLeaf ctx closed_environment level (typeof e ns t) s).
Proof.
  intros ctx e ns t level s Safe LeafWF.
  eapply hm_matching_well_formed_from_operational_shape
    with (bound := next_id s).
  - simpl. split; [exact LeafWF|apply Nat.le_refl].
  - intros u B current env world q n a d k state Reach Active.
    eapply hm_matching_safe_active_prepare; [exact Active| |reflexivity].
    eapply hm_matching_safe_reachable; [exact Reach|].
    split; [exact Safe|exact I].
Qed.
