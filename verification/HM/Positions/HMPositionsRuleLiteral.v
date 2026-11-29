From Stdlib Require Import List.
Import ListNotations.
Require Import Terms HM.Program.HMProgram
  HM.Positions.HMPositionsFamily HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalTelescope HM.Positions.HMPositionsRulePayload
  HM.Positions.HMPositionsRulePhase
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Буквальный синтаксис достижимого правила

    Форма статической клаузы [type_let] сохраняется по индексированным
    переходам. Это позволяет проверять локальный направляющий контракт
    на одной буквальной форме правила. Сам контракт для HM доказывается
    в [HMInvariantFinal] и, для открытого аргумента среды, в
    [HMInvariantOpenEnv]. *)

(** Точное тело статического правила после шести открытий. *)
Definition hm_complete_literal_rule (B : Type) :
    RF.goal (option (option (option (option (option (option B)))))) :=
  RF.GRule (typeof v5 v3 v0) 1
    (typeof v6 v4 v0) (binding_fact v2 v0)
    (typeof v4 (hcons v1 v3) v2).

(** Упаковка сохраняет тип связующих и формулу вместе: равенство типов
    используется лишь для обычного транспорта формулы. *)
Definition hm_complete_literal_package {B} (g : RF.goal B) : Prop :=
  exists (base : Type) (shape : B =
    option (option (option (option (option (option base)))))),
    eq_rect B RF.goal g _ shape = hm_complete_literal_rule base.

(** В каждой подцели правила имеют буквальную статическую форму;
    отдельно сохраняется синхронизация полей для переходов правила. *)
Fixpoint hm_complete_literal_goal {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAnd a b | RF.GOr a b =>
      hm_complete_literal_goal a /\ hm_complete_literal_goal b
  | RF.GExists a | RF.GForall a => hm_complete_literal_goal a
  | RF.GImplies _ a => hm_complete_literal_goal a
  | RF.GRule q n a d k =>
      hm_complete_let_payload q n a d k /\
      hm_complete_literal_package (RF.GRule q n a d k)
  | _ => True
  end.

(** В обратной фазе проверяются тела и все ветви клаузы. *)
Fixpoint hm_complete_literal_clause {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies g _ _ => hm_complete_literal_goal g
  | RF.DForall d => hm_complete_literal_clause d
  | RF.DAnd a b => hm_complete_literal_clause a /\ hm_complete_literal_clause b
  end.

(** Деревья фактов не содержат тел правил. *)
Lemma hm_complete_literal_fact :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d -> hm_complete_literal_clause d.
Proof.
  intros B d. induction d; intros b Fact; simpl in *; auto.
  - contradiction.
  - eapply IHd. exact Fact.
  - destruct Fact. split; eauto.
Qed.

(** Свойство охватывает контекст и текущую прямую либо обратную цель. *)
Definition hm_complete_literal_position (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx _ _ _ _ _ g =>
      Forall (fun c => hm_complete_literal_clause (RF.closure_clause c)) ctx /\
      hm_complete_literal_goal g
  | Guided_indexed_back _ ctx _ _ _ _ _ d _ _ =>
      Forall (fun c => hm_complete_literal_clause (RF.closure_clause c)) ctx /\
      hm_complete_literal_clause d
  end.

(** В статической программе буквальное правило встречается в [type_let]. *)
Lemma hm_complete_literal_program :
    Forall (fun c => hm_complete_literal_clause (RF.closure_clause c))
      hm_context.
Proof.
  unfold hm_context, hm_program.
  cbn [hm_complete_literal_clause hm_complete_literal_goal
    hm_complete_let_payload lookup_zero lookup_succ type_int type_bool
    type_var type_lam type_app type_pair type_let].
  repeat constructor; simpl; try exact I.
  repeat split; try exact I; repeat eexists; reflexivity.
  unfold hm_complete_literal_package.
  exists Empty_set, eq_refl. reflexivity.
Qed.

(** Индексированные переходы сохраняют буквальное происхождение;
    добавляемые динамические клаузы являются фактными деревьями. *)
Theorem hm_complete_literal_step :
    forall parent child,
    guided_indexed_step parent child ->
    hm_family_position_control parent ->
    hm_complete_literal_position parent ->
    hm_complete_literal_position child.
Proof.
  intros parent child Step. destruct Step;
    cbn [hm_family_position_control hm_complete_literal_position];
    intros [Context Control] [All Focus]; simpl in *; try tauto.
  - destruct Control as [[b [typ Shape]] Goal]. subst d.
    split; [constructor; simpl; auto|exact Focus].
  - split; [exact All|].
    apply Forall_forall with
      (x := {| RF.closure_binders := C; RF.closure_clause := d;
               RF.closure_env := ce |}) in All; auto.
  - destruct Focus as [Payload Literal].
    destruct (hm_complete_payload_query _ _ _ _ _ _ Payload) as [arg Q].
    subst q. split; [exact All|exact I].
  - destruct Focus as [Payload Literal].
    destruct (hm_complete_payload_continuation _ _ _ _ _ _ Payload) as [arg K].
    subst k.
    destruct Control as [Query [Continue [b [typ Shape]]]]. subst d.
    destruct (hm_prepare_open_binding B env old l alpha q n a b typ
      vs a' d' matching H0) as [typ' Prepared].
    subst d'. split; [|exact I].
    constructor; [|exact All]. simpl.
    apply hm_complete_literal_fact with (b := b).
    apply hm_family_raw_derived_fact.
    apply hm_binding_fact_is_binder_tree.
Qed.

(** Транспорт типа одновременно переносит цель и её окружение. *)
Lemma hm_complete_transport_position :
    forall B C (shape : B = C) ctx (env : environment B)
      old level alpha rho (g : RF.goal B),
    Guided_indexed_goal B ctx env old level alpha rho g =
    Guided_indexed_goal C ctx (eq_rect B environment env C shape)
      old level alpha rho (eq_rect B RF.goal g C shape).
Proof.
  intros B C shape. destruct shape. reflexivity.
Qed.

(** Упакованное равенство разворачивается в равенство полной позиции,
    включая её окружение, обычной индукцией по равенству типов. *)
Lemma hm_complete_literal_position_unpack :
    forall B ctx (env : environment B) old level alpha rho (g : RF.goal B),
    hm_complete_literal_package g ->
    exists base
      (env' : environment
        (option (option (option (option (option (option base))))))),
      Guided_indexed_goal B ctx env old level alpha rho g =
      Guided_indexed_goal _ ctx env' old level alpha rho
        (hm_complete_literal_rule base).
Proof.
  intros B ctx env old level alpha rho g [base [Shape Literal]].
  exists base, (eq_rect B environment env _ Shape).
  rewrite <- Literal. apply hm_complete_transport_position.
Qed.
