From Stdlib Require Import List Setoid.
Require Rule.RuleFormulas Rule.RuleGuard.

Module RF := RuleFormulas.
Module RG := RuleGuard.

(** * Структурная компиляция формул с rule в чистый фрагмент

    Формулы расширенного синтаксиса [RuleFormulas] переводятся в формулы
    чистого фрагмента [PureFormulas] без потери связанных имён: тип [B]
    связанных имён сохраняется, поэтому перевод согласован с типизированными
    окружениями и инстанцированием. Единственная нетривиальная конструкция —
    [GRule query n premise conclusion continuation]: она компилируется в
    чистую цель [query /\ (law => continuation)], где [law] — это [n]
    всеобщих кванторов, связывающих типизированные имена посылки и
    заключения, обобщённых через охрану [RuleGuard.pure_guard]. Имена
    запроса и продолжения остаются вне области этих кванторов. Компиляция
    структурна, поэтому вложенные [GRule] обрабатываются естественной
    рекурсией. *)

(** ** Сборка закона из посылки и заключения *)

(** Обернуть охранённую формулу [n] кванторами общности: каждый квантор
    снимает внешний слой [option] типа [binders n B], поэтому внутри
    [pure_guard] имена посылки и заключения оказываются связанными ровно
    [n] раз. Тип [B] и типы запроса с продолжением при этом не меняются. *)
Fixpoint guard_close {B} (n : nat)
    : PureFormulas.clause (RF.binders n B) -> PureFormulas.clause B :=
  match n with
  | O => fun d => d
  | S n' => fun d => guard_close n' (PureFormulas.DForall d)
  end.

(** Закон rule-конструкции: охрана произвольного заключения условием
    [pure_guard] и связывание всех [n] имён посылки и заключения. Запрос и
    продолжение в закон не входят. *)
Definition law {B} (n : nat) (a : PureFormulas.goal (RF.binders n B))
    (d : PureFormulas.clause (RF.binders n B)) : PureFormulas.clause B :=
  guard_close n (RG.pure_guard a d).

(** ** Перевод целей и программных формул

    Все конструкторы, кроме [GRule], переводятся конструктор в конструктор.
    [GRule] переводится в конъюнкцию запроса с локальной импликацией:
    закон добавляется в программу на время продолжения. Вложенные rule
    лежат внутри подформул и переводятся той же рекурсией. *)
Fixpoint translate_goal {B} (g : RF.goal B) : PureFormulas.goal B :=
  match g with
  | RF.GAtom p t => PureFormulas.GAtom p t
  | RF.GEq a b => PureFormulas.GEq a b
  | RF.GTrue => PureFormulas.GTrue
  | RF.GFalse => PureFormulas.GFalse
  | RF.GAnd a b => PureFormulas.GAnd (translate_goal a) (translate_goal b)
  | RF.GOr a b => PureFormulas.GOr (translate_goal a) (translate_goal b)
  | RF.GExists a => PureFormulas.GExists (translate_goal a)
  | RF.GForall a => PureFormulas.GForall (translate_goal a)
  | RF.GImplies d a =>
      PureFormulas.GImplies (translate_clause d) (translate_goal a)
  | RF.GRule q n a d k =>
      PureFormulas.GAnd (translate_goal q)
        (PureFormulas.GImplies
          (law n (translate_goal a) (translate_clause d))
          (translate_goal k))
  end
(** Перевод программных формул идёт взаимно с переводом целей. *)
with translate_clause {B} (d : RF.clause B) : PureFormulas.clause B :=
  match d with
  | RF.DAtom p t => PureFormulas.DAtom p t
  | RF.DImplies g p t =>
      PureFormulas.DImplies (translate_goal g) p t
  | RF.DForall d => PureFormulas.DForall (translate_clause d)
  | RF.DAnd d e => PureFormulas.DAnd (translate_clause d) (translate_clause e)
  end.

(** ** Сохранение корректности формул *)

(** Каждый добавленный квантор общности не меняет условий корректности:
    проверка [clause_wf] под [DForall] совпадает с проверкой тела. *)
Lemma guard_close_wf : forall B n (c : PureFormulas.clause (RF.binders n B))
    bound level,
  PureFormulas.clause_wf bound level (guard_close n c) <->
  PureFormulas.clause_wf bound level c.
Proof.
  intros B n. induction n as [|n IHn]; intros c bound level;
    cbn [guard_close].
  - reflexivity.
  - exact (IHn (PureFormulas.DForall c) bound level).
Qed.

(** Корректность охранённой формулы равносильна корректности обеих частей:
    в случае [DForall] используется инвариантность корректности от
    переименования связанных имён из [RuleGuard]. *)
Lemma pure_guard_wf_iff : forall B (d : PureFormulas.clause B)
    (a : PureFormulas.goal B) bound level,
  PureFormulas.clause_wf bound level (RG.pure_guard a d) <->
  (PureFormulas.goal_wf bound level a /\
   PureFormulas.clause_wf bound level d).
Proof.
  intros B d. induction d as [B0 p t|B0 g p t|B0 body IHbody
    |B0 d1 IHd1 d2 IHd2]; intros a bound level; cbn [RG.pure_guard
      PureFormulas.clause_wf PureFormulas.goal_wf].
  - tauto.
  - tauto.
  - rewrite (IHbody (RG.guard_rename_goal Some a) bound level).
    rewrite (proj1 RG.guard_rename_formulas_wf B0 a (option B0)
      (@Some B0) bound level).
    tauto.
  - rewrite (IHd1 a bound level), (IHd2 a bound level). tauto.
Qed.

(** Закон корректен ровно тогда, когда корректны посылка и заключение:
    раскрываем закон и применяем эквивалентности для охраны и кванторов. *)
Lemma law_wf : forall B n (a : PureFormulas.goal (RF.binders n B))
    (d : PureFormulas.clause (RF.binders n B)) bound level,
  PureFormulas.clause_wf bound level (law n a d) <->
  (PureFormulas.goal_wf bound level a /\
   PureFormulas.clause_wf bound level d).
Proof.
  intros B n a d bound level. unfold law.
  rewrite (guard_close_wf B n (RG.pure_guard a d) bound level).
  apply pure_guard_wf_iff.
Qed.

(** Перевод сохраняет корректность в обе стороны: расширенная формула
    корректна тогда и только тогда, когда корректен её образ в чистом
    фрагменте при тех же границе идентификаторов и уровне. *)
Theorem translate_wf :
  (forall B (g : RF.goal B) bound level,
    PureFormulas.goal_wf bound level (translate_goal g) <->
    RF.goal_wf bound level g) /\
  (forall B (d : RF.clause B) bound level,
    PureFormulas.clause_wf bound level (translate_clause d) <->
    RF.clause_wf bound level d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p t bound level. reflexivity.
  - intros B a b bound level. reflexivity.
  - intros B bound level. reflexivity.
  - intros B bound level. reflexivity.
  - intros B a IHa b IHb bound level.
    cbn [translate_goal PureFormulas.goal_wf RF.goal_wf].
    rewrite (IHa bound level), (IHb bound level). reflexivity.
  - intros B a IHa b IHb bound level.
    cbn [translate_goal PureFormulas.goal_wf RF.goal_wf].
    rewrite (IHa bound level), (IHb bound level). reflexivity.
  - intros B a IHa bound level.
    cbn [translate_goal PureFormulas.goal_wf RF.goal_wf].
    rewrite (IHa bound level). reflexivity.
  - intros B a IHa bound level.
    cbn [translate_goal PureFormulas.goal_wf RF.goal_wf].
    rewrite (IHa bound level). reflexivity.
  - intros B d IHd a IHa bound level.
    cbn [translate_goal translate_clause
      PureFormulas.goal_wf PureFormulas.clause_wf RF.goal_wf RF.clause_wf].
    rewrite (IHd bound level), (IHa bound level). reflexivity.
  - intros B q IHq n a IHa d IHd k IHk bound level.
    cbn [translate_goal PureFormulas.goal_wf PureFormulas.clause_wf
      RF.goal_wf RF.clause_wf].
    rewrite (law_wf B n (translate_goal a) (translate_clause d) bound level).
    rewrite (IHq bound level), (IHa bound level),
      (IHd bound level), (IHk bound level). tauto.
  - intros B p t bound level. reflexivity.
  - intros B g IHg p t bound level.
    cbn [translate_goal translate_clause
      PureFormulas.goal_wf PureFormulas.clause_wf RF.goal_wf RF.clause_wf].
    rewrite (IHg bound level). reflexivity.
  - intros B d IHd bound level.
    cbn [translate_clause PureFormulas.clause_wf RF.clause_wf].
    rewrite (IHd bound level). reflexivity.
  - intros B d IHd e IHe bound level.
    cbn [translate_clause PureFormulas.clause_wf RF.clause_wf].
    rewrite (IHd bound level), (IHe bound level). reflexivity.
Qed.

(** ** Перевод взаимно с вложением чистого фрагмента *)

(** На чистых формулах перевод обратен вложению [RuleFormulas.embed_goal]:
    компиляция не меняет формулы без rule, поэтому чистый фрагмент является
    ретрактом расширенного синтаксиса. *)
Theorem translate_embed :
  (forall B (g : PureFormulas.goal B),
    translate_goal (RF.embed_goal g) = g) /\
  (forall B (d : PureFormulas.clause B),
    translate_clause (RF.embed_clause d) = d).
Proof.
  apply PureFormulas.formula_mutual_ind;
    intros; cbn [RF.embed_goal RF.embed_clause
      translate_goal translate_clause]; congruence.
Qed.

(** ** Перевод лексических контекстов *)

(** Замыкание переводится с сохранением окружения и типа связанных имён. *)
Definition translate_closure (c : RF.closure) : PureFormulas.closure :=
  {| PureFormulas.closure_binders := RF.closure_binders c;
     PureFormulas.closure_clause := translate_clause (RF.closure_clause c);
     PureFormulas.closure_env := RF.closure_env c |}.

(** Контекст переводится поточечно. *)
Definition translate_context (d : RF.context) : PureFormulas.context :=
  map translate_closure d.

(** Перевод замыкания сохраняет его корректность. *)
Lemma translate_closure_wf : forall bound level (c : RF.closure),
  RF.closure_wf bound level c ->
  PureFormulas.closure_wf bound level (translate_closure c).
Proof.
  intros bound level c [EW CW]. split.
  - exact EW.
  - exact (proj2 ((proj2 translate_wf) (RF.closure_binders c)
      (RF.closure_clause c) bound level) CW).
Qed.

(** Перевод контекста сохраняет его корректность. *)
Lemma translate_context_wf : forall bound level (d : RF.context),
  RF.context_wf bound level d ->
  PureFormulas.context_wf bound level (translate_context d).
Proof.
  intros bound level d. induction d as [|c rest IH]; intros H.
  - constructor.
  - simpl. unfold RF.context_wf in H. simpl in H.
    inversion H as [|? ? Hc Hr]; subst. constructor.
    + exact (translate_closure_wf bound level c Hc).
    + exact (IH Hr).
Qed.
