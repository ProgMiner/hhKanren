From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Positions.HMPositionsFamily HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalTelescope HM.Positions.HMPositionsRulePayload
  HM.Positions.HMPositionsFresh HM.Positions.HMPositionsRawContext
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Фазы непосредственного входа в правило *)

(** ** Фазовый инвариант целей, клауз и контекста *)

(** Наблюдается только верхний конструктор, без условий на поля цели. *)
Definition hm_complete_is_rule_goal {B} (g : RF.goal B) : Prop :=
  match g with RF.GRule _ _ _ _ _ => True | _ => False end.

(** На любой сырой цели отрицание исключает ровно верхний [GRule]. *)
Lemma hm_complete_not_rule_cases :
    forall B (g : RF.goal B),
    (~ hm_complete_is_rule_goal g) <->
      match g with RF.GRule _ _ _ _ _ => False | _ => True end.
Proof. intros B g; destruct g; cbn [hm_complete_is_rule_goal]; tauto. Qed.

(** При этом фазовом ограничении только [exists] может непосредственно
    открыть [GRule]. Остальные рассматриваемые синтаксические переходы
    открывают цель с другим верхним конструктором. Само правило сохраняет
    синхронизированную форму своих полей. *)
Fixpoint hm_complete_phase_goal {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAnd a b | RF.GOr a b =>
      ~ hm_complete_is_rule_goal a /\ ~ hm_complete_is_rule_goal b /\
      hm_complete_phase_goal a /\ hm_complete_phase_goal b
  | RF.GExists a => hm_complete_phase_goal a
  | RF.GForall a => ~ hm_complete_is_rule_goal a /\ hm_complete_phase_goal a
  | RF.GImplies _ a => ~ hm_complete_is_rule_goal a /\ hm_complete_phase_goal a
  | RF.GRule q n a d k => hm_complete_let_payload q n a d k
  | _ => True
  end.

(** Тело клаузы также не может непосредственно начинаться правилом. *)
Fixpoint hm_complete_phase_clause {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies g _ _ => ~ hm_complete_is_rule_goal g /\ hm_complete_phase_goal g
  | RF.DForall body => hm_complete_phase_clause body
  | RF.DAnd a b => hm_complete_phase_clause a /\ hm_complete_phase_clause b
  end.

(** Дерево локальных фактов не содержит тел и не нарушает фазовое условие. *)
Lemma hm_complete_phase_fact :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d -> hm_complete_phase_clause d.
Proof.
  intros B d. induction d; intros b Fact; simpl in *; auto.
  - contradiction.
  - eapply IHd. exact Fact.
  - destruct Fact. split; eauto.
Qed.

(** Фазовое условие одновременно охватывает контекст и текущий фокус. *)
Definition hm_complete_phase_position (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx _ _ _ _ _ g =>
      Forall (fun c => hm_complete_phase_clause (RF.closure_clause c)) ctx /\
      hm_complete_phase_goal g
  | Guided_indexed_back _ ctx _ _ _ _ _ d _ _ =>
      Forall (fun c => hm_complete_phase_clause (RF.closure_clause c)) ctx /\
      hm_complete_phase_clause d
  end.

(** Статическая программа удовлетворяет фазовому условию. *)
Lemma hm_complete_phase_program :
    Forall (fun c => hm_complete_phase_clause (RF.closure_clause c)) hm_context.
Proof.
  unfold hm_context, hm_program.
  cbn [hm_complete_phase_clause hm_complete_phase_goal hm_complete_is_rule_goal
    hm_complete_let_payload lookup_zero lookup_succ type_int type_bool
    type_var type_lam type_app type_pair type_let].
  repeat constructor; simpl; try exact I;
    repeat split; try exact I; try (intros H; contradiction);
    repeat eexists; reflexivity.
Qed.

(** Индексированный переход сохраняет фазовое условие. *)
Theorem hm_complete_phase_step :
    forall parent child,
    guided_indexed_step parent child ->
    hm_family_position_control parent ->
    hm_complete_phase_position parent ->
    hm_complete_phase_position child.
Proof.
  intros parent child Step. destruct Step;
    cbn [hm_family_position_control hm_complete_phase_position];
    intros [Context Control] [All Focus]; simpl in *; try tauto.
  - destruct Control as [[b [typ Shape]] Goal]. subst d.
    split; [constructor; simpl; auto|tauto].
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
    apply hm_complete_phase_fact with (b := b).
    apply hm_family_raw_derived_fact.
    apply hm_binding_fact_is_binder_tree.
Qed.

(** ** Непосредственный предшественник входа в правило *)

(** Наблюдение верхнего конструктора текущей прямой цели. *)
Definition hm_complete_position_is_rule (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ _ _ _ _ _ _ g => hm_complete_is_rule_goal g
  | _ => False
  end.

(** Наблюдение непосредственного предшественника выделения переменной. *)
Definition hm_complete_position_is_exists (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ _ _ _ _ _ _ (RF.GExists _) => True
  | _ => False
  end.

(** При фазовом ограничении непосредственный переход к правилу исходит
    только из [exists]. Здесь не требуется равенство типов окружений. *)
Theorem hm_complete_rule_step_from_exists :
    forall parent child,
    guided_indexed_step parent child ->
    hm_complete_phase_position parent ->
    hm_complete_position_is_rule child ->
    hm_complete_position_is_exists parent.
Proof.
  intros parent child Step. destruct Step;
    cbn [hm_complete_phase_position hm_complete_position_is_rule
      hm_complete_is_rule_goal
      hm_complete_position_is_exists];
    intros [_ Focus] Child; try contradiction; try exact I.
  all: cbn [hm_complete_phase_goal hm_complete_phase_clause] in Focus.
  all: try (destruct a; simpl in *; tauto).
  all: try (destruct b; simpl in *; tauto).
  all: try (destruct g; simpl in *; tauto).
  - destruct (hm_complete_payload_query _ _ _ _ _ _ Focus) as [arg Q].
    subst q. contradiction.
  - destruct (hm_complete_payload_continuation _ _ _ _ _ _ Focus) as [arg K].
    subst k. contradiction.
Qed.

(** ** Ребро выделения и чтение расширенного окружения *)

(** Явная форма ребра выделения хранит обе оценки и все условия рамки;
    равенство оценок в ней не требуется. *)
Inductive hm_complete_exists_edge :
    guided_indexed_position -> guided_indexed_position -> Prop :=
| hm_complete_exists_edge_intro :
    forall B ctx (env : environment B) old level alpha rho rho'
      (g : RF.goal (option B)),
    scoped_instance rho' -> same_below old rho rho' ->
    (forall x, x <> (old, level) -> rho' x = rho x) ->
    hm_complete_exists_edge
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GExists g))
      (Guided_indexed_goal (option B) ctx
        (extend_environment (LVar (old, level)) env) (S old) level
        alpha rho' g).

(** Всякий переход из позиции [exists] является именно ребром выделения. *)
Lemma hm_complete_exists_parent_edge :
    forall parent child,
    guided_indexed_step parent child ->
    hm_complete_position_is_exists parent ->
    hm_complete_exists_edge parent child.
Proof.
  intros parent child Step. destruct Step;
    cbn [hm_complete_position_is_exists]; intros Exists;
    try contradiction.
  constructor; assumption.
Qed.

(** После расширения старые имена читаются с прежней границей, а новое
    имя обозначает ровно выделенную логическую переменную. *)
Lemma hm_complete_bounded_edge_environment :
    forall B (env : environment B) old level,
    environment_wf old level env ->
    extend_environment (LVar (old, level)) env None = LVar (old, level) /\
    forall b, ids_below old
      (extend_environment (LVar (old, level)) env (Some b)).
Proof.
  intros B env old level Env. split; [reflexivity|].
  intros b. exact (proj1 (Env b)).
Qed.

(** Если тип предшествующего окружения уже имеет пять вложенных связующих,
    то требуемая покрытием граница сырого правого выражения следует прямо
    из корректности этого окружения; выражение не обязано быть ground. *)
Lemma hm_complete_bounded_let_rhs :
    forall B (env : environment
      (option (option (option (option (option B)))))) old level,
    environment_wf old level env ->
    ids_below old (apply_bound_env
      (extend_environment (LVar (old, level)) env) v5) /\
    apply_bound_env (extend_environment (LVar (old, level)) env) v0 =
      LVar (old, level).
Proof.
  intros B env old level Env. split.
  - exact (proj1 (Env (Some (Some (Some (Some None)))))).
  - reflexivity.
Qed.
