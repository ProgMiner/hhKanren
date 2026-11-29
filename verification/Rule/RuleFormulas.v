From Stdlib Require Import List.
Require Import Terms Pure.PureFormulas.

(** * От чистого FOHH к формулам с rule

    Главный вопрос этой части: как соотносятся ответы поиска с локальным
    прямым правилом и общезначимость экземпляров чистого перевода?
    У этого вопроса две разные стрелки. От наблюдённого Rule-ответа идём
    к корректности и, если ответ представляет заданную подстановку, к
    открытой общезначимости. От общезначимости идём к ответу, представляющему
    заданную модель исходного хранилища в каждом заданном исполнении:
    для этого нужны дополнительные условия на протокол и сопоставление.

    Первая стрелка начинается с [prepare] и фактического шага поиска.
    Конечная цепочка выделяет ответ запроса и продолжение с вычисленной
    производной. В чистом выводе продолжения производную заменяем законом;
    из результирующего вывода получаем покрытие одним чистым ответом, а из
    покрытия — семантическую корректность. Для обратной стрелки
    общезначимость даёт помеченный вывод; индексированный выбор запроса
    и перенос к продолжению уменьшают ранг, а планировщик доставляет
    ответ продолжения в исходную трассу.

    Чистый фрагмент различает цели и программные формулы. Здесь обе
    категории расширяются взаимно, чтобы rule мог встречаться и внутри
    тела программной формулы. [BVar] обозначает связанное имя; логические
    и eigen-переменные остаются отдельными свободными листьями термов.
    Этот модуль задаёт синтаксис и его корректность, а не поиск. *)

(** [binders n B] добавляет ровно [n] различных связанных имён к [B].
    Каждое новое имя представлено своим слоем [None]. *)
Fixpoint binders (n : nat) (B : Type) : Type :=
  match n with
  | O => B
  | S n' => option (binders n' B)
  end.

(** Внешнее имя проходит под [n] связующих, получая по слою [Some]
    на каждый квантор. Базовый тип имени может сам быть [option]. *)
Fixpoint binders_outer (n : nat) {B : Type} (b : B) : binders n B :=
  match n with
  | O => b
  | S k => Some (binders_outer k b)
  end.

(** Цели и программные формулы определяются взаимно. *)
Inductive goal : Type -> Type :=
(** Атом предиката. *)
| GAtom : forall {B}, nat -> term B -> goal B
(** Равенство термов. *)
| GEq : forall {B}, term B -> term B -> goal B
(** Истинная цель. *)
| GTrue : forall {B}, goal B
(** Ложная цель. *)
| GFalse : forall {B}, goal B
(** Конъюнкция целей. *)
| GAnd : forall {B}, goal B -> goal B -> goal B
(** Дизъюнкция целей. *)
| GOr : forall {B}, goal B -> goal B -> goal B
(** Существующий квантор связывает [None]. *)
| GExists : forall {B}, goal (option B) -> goal B
(** Всеобщий квантор связывает [None]. *)
| GForall : forall {B}, goal (option B) -> goal B
(** Локальное предположение программной формулы. *)
| GImplies : forall {B}, clause B -> goal B -> goal B
(** Запрос и продолжение находятся вне области новых имён; посылка и
    заключение находятся внутри неё. В каждой части допустимы вложенные rule. *)
| GRule : forall {B} (query : goal B) (n : nat),
    goal (binders n B) -> clause (binders n B) -> goal B -> goal B
(** Программные формулы для обратного вывода. *)
with clause : Type -> Type :=
(** Атомарный факт. *)
| DAtom : forall {B}, nat -> term B -> clause B
(** Правило с телом-целью и атомарной головой. *)
| DImplies : forall {B}, goal B -> nat -> term B -> clause B
(** Всеобщая программная формула. *)
| DForall : forall {B}, clause (option B) -> clause B
(** Конъюнкция программных формул. *)
| DAnd : forall {B}, clause B -> clause B -> clause B.

(** Взаимная индукция учитывает все четыре подформулы [GRule]. *)
Scheme goal_mutual_ind := Induction for goal Sort Prop
with clause_mutual_ind := Induction for clause Sort Prop.
(** Совместный принцип индукции для обеих категорий формул. *)
Combined Scheme formula_mutual_ind from goal_mutual_ind, clause_mutual_ind.

(** Проверка свободных переменных цели при заданных границе и уровне. *)
Fixpoint goal_wf {B} (bound level : nat) (g : goal B) : Prop :=
  match g with
  | GAtom _ t => PureFormulas.formula_term_wf bound level t
  | GEq a b => PureFormulas.formula_term_wf bound level a /\
                PureFormulas.formula_term_wf bound level b
  | GTrue | GFalse => True
  | GAnd a b | GOr a b => goal_wf bound level a /\ goal_wf bound level b
  | GExists a | GForall a => goal_wf bound level a
  | GImplies d a => clause_wf bound level d /\ goal_wf bound level a
  | GRule q _ a d k => goal_wf bound level q /\ goal_wf bound level a /\
                          clause_wf bound level d /\ goal_wf bound level k
  end
(** Проверка программной формулы рекурсивно включает тела и головы. *)
with clause_wf {B} (bound level : nat) (d : clause B) : Prop :=
  match d with
  | DAtom _ t => PureFormulas.formula_term_wf bound level t
  | DImplies g _ t =>
      goal_wf bound level g /\ PureFormulas.formula_term_wf bound level t
  | DForall a => clause_wf bound level a
  | DAnd a b => clause_wf bound level a /\ clause_wf bound level b
  end.

(** Закрытая цель не содержит свободных логических и eigen-переменных. *)
Definition closed_goal (g : goal Empty_set) : Prop := goal_wf 0 0 g.

(** Замыкание хранит собственную программную формулу и окружение её имён. *)
Record closure := {
  (** Тип связанных имён. *)
  closure_binders : Type;
  (** Формула расширенного языка. *)
  closure_clause : clause closure_binders;
  (** Значения связанных имён. *)
  closure_env : environment closure_binders
}.

(** Контекст состоит из замыканий расширенного языка. *)
Definition context := list closure.

(** Корректность окружения и формулы замыкания. *)
Definition closure_wf bound level (c : closure) :=
  PureFormulas.environment_wf bound level (closure_env c) /\
  clause_wf bound level (closure_clause c).
(** Все замыкания контекста корректны. *)
Definition context_wf bound level (ctx : context) :=
  Forall (closure_wf bound level) ctx.

(** Структурное вложение чистой цели сохраняет её термы и связующие. *)
Fixpoint embed_goal {B} (g : PureFormulas.goal B) : goal B :=
  match g with
  | PureFormulas.GAtom p t => GAtom p t
  | PureFormulas.GEq a b => GEq a b
  | PureFormulas.GTrue => GTrue
  | PureFormulas.GFalse => GFalse
  | PureFormulas.GAnd a b => GAnd (embed_goal a) (embed_goal b)
  | PureFormulas.GOr a b => GOr (embed_goal a) (embed_goal b)
  | PureFormulas.GExists a => GExists (embed_goal a)
  | PureFormulas.GForall a => GForall (embed_goal a)
  | PureFormulas.GImplies d a => GImplies (embed_clause d) (embed_goal a)
  end
(** Вложение чистой программной формулы взаимно с вложением цели. *)
with embed_clause {B} (d : PureFormulas.clause B) : clause B :=
  match d with
  | PureFormulas.DAtom p t => DAtom p t
  | PureFormulas.DImplies g p t => DImplies (embed_goal g) p t
  | PureFormulas.DForall a => DForall (embed_clause a)
  | PureFormulas.DAnd a b => DAnd (embed_clause a) (embed_clause b)
  end.

(** Вложение в точности сохраняет проверку корректности формул.
    Взаимная индукция сопоставляет одноимённые конструкторы и термы. *)
Lemma embed_wf :
  (forall B (g : PureFormulas.goal B) n l,
      goal_wf n l (embed_goal g) <-> PureFormulas.goal_wf n l g) /\
  (forall B (d : PureFormulas.clause B) n l,
      clause_wf n l (embed_clause d) <-> PureFormulas.clause_wf n l d).
Proof.
  apply PureFormulas.formula_mutual_ind; simpl; intros;
    unfold formula_term_wf in *;
    repeat match goal with
    | H : forall n l : nat, _ <-> _ |- _ => progress rewrite H
    end; tauto.
Qed.

(** Корректность формул монотонна при увеличении границы и уровня.
    Взаимная индукция сводит листовые случаи к монотонности термов. *)
Lemma formulas_wf_mono :
  (forall B (g : goal B) n m k l, n <= m -> k <= l ->
    goal_wf n k g -> goal_wf m l g) /\
  (forall B (d : clause B) n m k l, n <= m -> k <= l ->
    clause_wf n k d -> clause_wf m l d).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using PureFormulas.formula_term_wf_mono.
Qed.
