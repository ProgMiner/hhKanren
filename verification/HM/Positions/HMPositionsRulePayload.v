From Stdlib Require Import List.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Positions.HMPositionsIndexed
  HM.Positions.HMPositionsFamily HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalTelescope
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Синхронизированный синтаксис достижимого [let]-правила *)

(** Поля открытого правила используют общие связанные имена:
    выражение и среда запроса повторяются в посылке, а продолжение добавляет
    ключ к той же среде. Типовой слот запроса и связанный параметр посылки
    и заключения синтаксически различны; их связь устанавливается при
    сопоставлении, а не задаётся буквальным совпадением.
    Число связующих проверяется зависимым сопоставлением, без отождествления
    типов связующих и без равенства окружений. *)
Definition hm_complete_let_payload {B}
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) : Prop :=
  match n as count return RF.goal (RF.binders count B) ->
      RF.clause (RF.binders count B) -> Prop with
  | 1 => fun premise conclusion =>
      exists expr names slot key body result : B,
        q = typeof (BVar expr) (BVar names) (BVar slot) /\
        premise = typeof (BVar (Some expr)) (BVar (Some names)) (BVar None) /\
        conclusion = binding_fact (BVar (Some key)) (BVar None) /\
        k = typeof (BVar body) (hcons (BVar key) (BVar names)) (BVar result)
  | _ => fun _ _ => False
  end a d.

(** Запрос синхронизированного правила является атомом типизации. *)
Lemma hm_complete_payload_query :
    forall B (q : RF.goal B) n a d k,
    hm_complete_let_payload q n a d k ->
    exists x, q = RF.GAtom hm_typeof x.
Proof.
  intros B q [|[|n]] a d k Payload; cbn [hm_complete_let_payload] in Payload;
    try contradiction.
  destruct Payload as (expr & names & slot & key & body & result & Q & _).
  subst q. eexists. reflexivity.
Qed.

(** Продолжение синхронизированного правила также является атомом. *)
Lemma hm_complete_payload_continuation :
    forall B (q : RF.goal B) n a d k,
    hm_complete_let_payload q n a d k ->
    exists x, k = RF.GAtom hm_typeof x.
Proof.
  intros B q [|[|n]] a d k Payload; cbn [hm_complete_let_payload] in Payload;
    try contradiction.
  destruct Payload as (expr & names & slot & key & body & result & _ & _ & _ & K).
  subst k. eexists. reflexivity.
Qed.

(** Цели проверяются рекурсивно; для [GRule] задаётся точное совместное
    строение всех четырёх полей вместо четырёх независимых атомных форм. *)
Fixpoint hm_complete_payload_goal {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAnd a b | RF.GOr a b =>
      hm_complete_payload_goal a /\ hm_complete_payload_goal b
  | RF.GExists a | RF.GForall a => hm_complete_payload_goal a
  | RF.GImplies _ body => hm_complete_payload_goal body
  | RF.GRule q n a d k => hm_complete_let_payload q n a d k
  | _ => True
  end.

(** В обратной фазе проверяется синтаксис всех тел и ветвей клаузы. *)
Fixpoint hm_complete_payload_clause {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies g _ _ => hm_complete_payload_goal g
  | RF.DForall body => hm_complete_payload_clause body
  | RF.DAnd a b => hm_complete_payload_clause a /\ hm_complete_payload_clause b
  end.

(** Локальное фактное дерево не содержит нового синтаксиса правил. *)
Lemma hm_complete_payload_fact :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d -> hm_complete_payload_clause d.
Proof.
  intros B d. induction d; intros b Fact; simpl in *; auto.
  - contradiction.
  - eapply IHd. exact Fact.
  - destruct Fact. split; eauto.
Qed.

(** Синхронизированное свойство распространяется на контекст и фокус. *)
Definition hm_complete_payload_position (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx _ _ _ _ _ g =>
      Forall (fun c => hm_complete_payload_clause (RF.closure_clause c)) ctx /\
      hm_complete_payload_goal g
  | Guided_indexed_back _ ctx _ _ _ _ _ d _ _ =>
      Forall (fun c => hm_complete_payload_clause (RF.closure_clause c)) ctx /\
      hm_complete_payload_clause d
  end.

(** Статическая программа непосредственно содержит единственную форму
    [let] с указанными общими связанными именами. *)
Lemma hm_complete_payload_program :
    Forall (fun c => hm_complete_payload_clause (RF.closure_clause c)) hm_context.
Proof.
  unfold hm_context, hm_program.
  cbn [hm_complete_payload_clause hm_complete_payload_goal
    hm_complete_let_payload lookup_zero lookup_succ type_int type_bool
    type_var type_lam type_app type_pair type_let].
  repeat constructor; simpl; try exact I;
    repeat split; try exact I; repeat eexists; reflexivity.
Qed.

(** Фактические переходы сохраняют синхронизированное строение; вставляемая
    производная разбирается через форму факта исходного заключения. *)
Theorem hm_complete_payload_step :
    forall parent child,
    guided_indexed_step parent child ->
    hm_family_position_control parent ->
    hm_complete_payload_position parent ->
    hm_complete_payload_position child.
Proof.
  intros parent child Step. destruct Step;
    cbn [hm_family_position_control hm_complete_payload_position];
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
    apply hm_complete_payload_fact with (b := b).
    apply hm_family_raw_derived_fact.
    apply hm_binding_fact_is_binder_tree.
Qed.

(** Все достижимые позиции минимального семейства имеют синхронизированное
    строение полей правила. *)
Theorem hm_complete_reachable_payload :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_payload_position p.
Proof.
  intros e t old level alpha rho p Reach.
  assert (Control : forall p,
    hm_indexed_family e t old level alpha rho p -> hm_family_position_control p).
  { intros. eapply hm_family_reachable_position_control; eauto. }
  unfold hm_indexed_family in Reach. induction Reach.
  - split; [apply hm_complete_payload_program|exact I].
  - eapply hm_complete_payload_step; eauto.
Qed.

(** Конкретное достижимое правило имеет одну общую шестёрку связанных
    имён для всех его полей; это ещё не инверсия истории распределения
    самих связующих и их значений в окружении. *)
Corollary hm_complete_reachable_rule_payload :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    hm_complete_let_payload q n a d k.
Proof.
  intros. pose proof (hm_complete_reachable_payload _ _ _ _ _ _ _ H) as Shape.
  exact (proj2 Shape).
Qed.

(** После известного одноарного открытия равенства полей предъявляются
    непосредственно в общем типе связанных имён, без транспортировки по
    равенству типов и без предположения о попарном различии имён. *)
Corollary hm_complete_reachable_unary_rule_fields :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) (a : RF.goal (option B))
      (d : RF.clause (option B)) k,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q 1 a d k)) ->
    exists expr names slot key body result : B,
      q = typeof (BVar expr) (BVar names) (BVar slot) /\
      a = typeof (BVar (Some expr)) (BVar (Some names)) (BVar None) /\
      d = binding_fact (BVar (Some key)) (BVar None) /\
      k = typeof (BVar body) (hcons (BVar key) (BVar names)) (BVar result).
Proof.
  intros. pose proof (hm_complete_reachable_rule_payload _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ H) as Payload.
  exact Payload.
Qed.
