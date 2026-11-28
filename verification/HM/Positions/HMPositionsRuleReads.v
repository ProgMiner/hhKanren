From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Positions.HMPositionsIndexed HM.Positions.HMPositionsFamily
  HM.Positions.HMPositionsFresh HM.Positions.HMPositionsRawContext
  HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalTelescope
  HM.Positions.HMPositionsRulePayload HM.Positions.HMPositionsRulePhase
  HM.Positions.HMPositionsRuleLiteral
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Чтение запроса до выделения типового слота

    Выражение и список имён читаются из прежнего окружения, а типовой
    аргумент — из нового слота. Это разделение нужно и при открытой
    среде: входное хранилище не обязано раскрывать её исходный терм. *)

(** Наблюдаются три аргумента атома типизации; тип связанных имён не
    входит в результат наблюдения. *)
Definition hm_complete_read_query {B} (env : environment B) (q : RF.goal B) :
    option (runtime_term * runtime_term * runtime_term) :=
  match q in RF.goal C return environment C ->
      option (runtime_term * runtime_term * runtime_term) with
  | RF.GAtom p t => fun env' =>
      if Nat.eqb p hm_typeof then
        match instantiate env' t with
         | Con expr (Con ns typ) => Some (expr, ns, typ)
        | _ => None
        end
      else None
  | _ => fun _ => None
  end env.

(** Чтение запроса непосредственно вложенного правила. *)
Definition hm_complete_read_rule {B} (env : environment B) (g : RF.goal B) :
    option (runtime_term * runtime_term * runtime_term) :=
  match g in RF.goal C return environment C ->
      option (runtime_term * runtime_term * runtime_term) with
  | RF.GRule q _ _ _ _ => fun env' => hm_complete_read_query env' q
  | _ => fun _ => None
  end env.

(** Наблюдение позиции не зависит от её типа окружения. *)
Definition hm_complete_read_position (p : guided_indexed_position) :
    option (runtime_term * runtime_term * runtime_term) :=
  match p with
  | Guided_indexed_goal _ _ env _ _ _ _ g => hm_complete_read_rule env g
  | _ => None
  end.

(** Условие верхнего конструктора цели. *)
Definition hm_complete_is_rule_goal {B} (g : RF.goal B) : Prop :=
  match g with RF.GRule _ _ _ _ _ => True | _ => False end.

(** Если [exists] непосредственно открывает правило, его запрос читает
    выражение и список имён из предшествующего окружения, а тип из [None]. *)
Definition hm_complete_allocation_reads {B} (g : RF.goal (option B)) : Prop :=
  hm_complete_is_rule_goal g ->
  exists b ns : B, forall (env : environment B) w,
    hm_complete_read_rule (extend_environment w env) g =
      Some (env b, env ns, w).

(** Рекурсивное свойство всех синтаксических фаз и полей правила. *)
Fixpoint hm_complete_reads_goal {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAnd a b | RF.GOr a b =>
      hm_complete_reads_goal a /\ hm_complete_reads_goal b
  | RF.GExists a => hm_complete_allocation_reads a /\ hm_complete_reads_goal a
  | RF.GForall a => hm_complete_reads_goal a
  | RF.GImplies _ a => hm_complete_reads_goal a
  | RF.GRule q n a d k => hm_complete_let_payload q n a d k
  | _ => True
  end.

(** Аналогичное свойство клаузы сохраняет тела под кванторами и ветвями. *)
Fixpoint hm_complete_reads_clause {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies g _ _ => hm_complete_reads_goal g
  | RF.DForall d => hm_complete_reads_clause d
  | RF.DAnd a b => hm_complete_reads_clause a /\ hm_complete_reads_clause b
  end.

(** Фактное дерево не вводит целей и не нарушает свойство чтения. *)
Lemma hm_complete_reads_fact :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d -> hm_complete_reads_clause d.
Proof.
  intros B d. induction d; intros b Fact; simpl in *; auto.
  - contradiction.
  - eapply IHd. exact Fact.
  - destruct Fact. split; eauto.
Qed.

(** Контекст и текущая цель одновременно удовлетворяют свойству чтения. *)
Definition hm_complete_reads_position (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx _ _ _ _ _ g =>
      Forall (fun c => hm_complete_reads_clause (RF.closure_clause c)) ctx /\
      hm_complete_reads_goal g
  | Guided_indexed_back _ ctx _ _ _ _ _ d _ _ =>
      Forall (fun c => hm_complete_reads_clause (RF.closure_clause c)) ctx /\
      hm_complete_reads_clause d
  end.

(** В программе единственное нетривиальное открытие правила находится
    в [type_let]; его выражение читает четвёртое внешнее имя. *)
Lemma hm_complete_reads_program :
    Forall (fun c => hm_complete_reads_clause (RF.closure_clause c)) hm_context.
Proof.
  unfold hm_context, hm_program.
  cbn [hm_complete_reads_clause hm_complete_reads_goal
    hm_complete_allocation_reads hm_complete_is_rule_goal
    hm_complete_let_payload lookup_zero lookup_succ type_int type_bool
    type_var type_lam type_app type_pair type_let].
  repeat constructor; simpl; try exact I;
    repeat split; try exact I; try (intros H; contradiction);
    try (repeat eexists; reflexivity).
Qed.

(** Все индексированные переходы сохраняют свойство чтения. *)
Theorem hm_complete_reads_step :
    forall parent child,
    guided_indexed_step parent child ->
    hm_family_position_control parent ->
    hm_complete_reads_position parent ->
    hm_complete_reads_position child.
Proof.
  intros parent child Step. destruct Step;
    cbn [hm_family_position_control hm_complete_reads_position];
    intros [Context Control] [All Focus]; simpl in *; try tauto.
  - destruct Control as [[b [typ Shape]] Goal]. subst d.
    split; [constructor; simpl; auto|exact Focus].
  - split; [exact All|].
    apply Forall_forall with
      (x := {| RF.closure_binders := C; RF.closure_clause := d;
               RF.closure_env := ce |}) in All; auto.
  - destruct (hm_complete_payload_query _ _ _ _ _ _ Focus) as [arg Q].
    subst q. split; [exact All|exact I].
  - destruct (hm_complete_payload_continuation _ _ _ _ _ _ Focus) as [arg K].
    subst k.
    destruct Control as [Query [Continue [b [typ Shape]]]]. subst d.
    destruct (hm_prepare_open_binding B env old l alpha q n a b typ
      vs a' d' matching H0) as [typ' Prepared].
    subst d'. split; [|exact I].
    constructor; [|exact All]. simpl.
    apply hm_complete_reads_fact with (b := b).
    apply hm_family_raw_derived_fact.
    apply hm_binding_fact_is_binder_tree.
Qed.

(** Свойство чтения выполняется для каждой достижимой позиции. *)
Theorem hm_complete_reachable_reads :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_reads_position p.
Proof.
  intros e t old level alpha rho p Reach.
  assert (Control : forall p,
    hm_indexed_family e t old level alpha rho p -> hm_family_position_control p).
  { intros. eapply hm_family_reachable_position_control; eauto. }
  unfold hm_indexed_family in Reach. induction Reach.
  - split; [apply hm_complete_reads_program|exact I].
  - eapply hm_complete_reads_step; eauto.
Qed.

(** Буквальный запрос читает выражение [v5], среду [v3] и слот [v0]. *)
Lemma hm_complete_literal_read :
    forall B (env : environment
      (option (option (option (option (option (option B))))))),
    hm_complete_read_rule env (hm_complete_literal_rule B) =
      Some (instantiate env v5, instantiate env v3, instantiate env v0).
Proof. reflexivity. Qed.

(** Сырая граница записана для позиции независимо от типа её окружения. *)
Definition hm_complete_read_boundary (p : guided_indexed_position)
    (slot : variable) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx _ old level alpha _ _ =>
      old = S (fst slot) /\ snd slot = level /\
      RF.context_wf (fst slot) level ctx /\
      symbolic_canonical_shape (fst slot) alpha /\
      alpha slot = LVar slot /\
      (forall x, fst x < fst slot -> ~ occurs slot (alpha x))
  | _ => False
  end.

(** Чтение любой достижимой позиции правила предъявляет старое выражение
    и свежую ячейку с одной и той же границей до выделения. Разбор ребра
    выполняется до специализации типа окружения. *)
Theorem hm_complete_reachable_rule_read_boundary :
    forall root p,
    ~ hm_complete_position_is_rule root ->
    (forall parent, hm_indexed_reachable root parent ->
      hm_complete_phase_position parent /\
      hm_raw_position_wf parent /\ hm_family_input_canonical parent /\
      hm_complete_reads_position parent) ->
    hm_indexed_reachable root p ->
    hm_complete_position_is_rule p ->
    exists slot expr ns,
      hm_complete_read_position p = Some (expr, ns, LVar slot) /\
      ids_below (fst slot) expr /\ ids_below (fst slot) ns /\
      hm_complete_read_boundary p slot.
Proof.
  intros root p NotRule Path Reach Rule.
  destruct Reach as [|parent p Parent Step]; [contradiction|].
  destruct (Path parent Parent) as (Phase & Raw & Input & Reads).
  assert (Exists : hm_complete_position_is_exists parent).
  { eapply hm_complete_rule_step_from_exists; eauto. }
  destruct (hm_complete_exists_parent_edge _ _ Step Exists)
    as [B ctx env slot lev input target target' g Scoped Same Frame].
  cbn [hm_raw_position_wf hm_family_input_canonical] in Raw, Input.
  destruct Raw as (Context & Env & Goal).
  destruct (hm_canonical_exists_fresh slot lev input Input)
    as [Fixed [Avoid _]].
  destruct Reads as [_ [Allocation Shape]].
  cbn [hm_complete_position_is_rule] in Rule.
  assert (IsRule : hm_complete_is_rule_goal g).
  { exact Rule. }
  destruct (Allocation IsRule) as [b [ns Read]].
  exists (slot, lev), (env b), (env ns). split.
  - exact (Read env (LVar (slot, lev))).
  - split; [exact (proj1 (Env b))|]. split; [exact (proj1 (Env ns))|].
    cbn [hm_complete_read_boundary]. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Context|].
    split; [exact Input|]. split; [exact Fixed|].
    intros x Below Occ. apply (Avoid x Below).
    now apply occurs_id_in_term_ids in Occ.
Qed.

(** Для буквального правила синтаксическое чтение связывает [v0]
    со свежим слотом, а [v5] и [v3] — со старыми термами. Это даёт
    границу, на которой открытый контракт специализирует аргумент
    среды, не затрагивая только что выделенный типовой слот. *)
Theorem hm_complete_reachable_literal_environment_boundary :
    forall root base ctx
      (env : environment
        (option (option (option (option (option (option base)))))))
      old level alpha rho,
    ~ hm_complete_position_is_rule root ->
    (forall parent, hm_indexed_reachable root parent ->
      hm_complete_phase_position parent /\
      hm_raw_position_wf parent /\ hm_family_input_canonical parent /\
      hm_complete_reads_position parent) ->
    hm_indexed_reachable root
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule base)) ->
    exists slot,
      old = S (fst slot) /\ snd slot = level /\
      RF.context_wf (fst slot) level ctx /\
      symbolic_canonical_shape (fst slot) alpha /\
      alpha slot = LVar slot /\
      (forall x, fst x < fst slot -> ~ occurs slot (alpha x)) /\
      instantiate env v0 = LVar slot /\
      ids_below (fst slot) (instantiate env v5) /\
      ids_below (fst slot) (instantiate env v3).
Proof.
  intros root base ctx env old level alpha rho NotRule Path Reach.
  destruct (hm_complete_reachable_rule_read_boundary
    root _ NotRule Path Reach I)
    as (slot & expr & ns & Read & Below & NsBelow & Boundary).
  cbn [hm_complete_read_position] in Read.
  rewrite hm_complete_literal_read in Read.
  inversion Read; subst expr ns.
  cbn [hm_complete_read_boundary] in Boundary.
  destruct Boundary as (Old & Level & Context & Canon & Fixed & Avoid).
  exists slot. split; [exact Old|]. split; [exact Level|].
  split; [exact Context|]. split; [exact Canon|]. split; [exact Fixed|].
  split; [exact Avoid|]. split; [assumption|]. now split.
Qed.
