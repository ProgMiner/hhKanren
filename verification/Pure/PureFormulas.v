From Stdlib Require Import List.
Import ListNotations.
Require Import Terms.

(** * Синтаксис чистого фрагмента

    Перейдём от термов к запросам и доступным для их решения правилам.
    Связанные имена представлены типом [B]; логические переменные и
    эйгенпеременные (собственные имена) остаются свободными. Сам синтаксис
    ещё не выбирает способ поиска: переходы определены в [PureSearch],
    а вынуждение в модели Крипке — в [PureSemantics]. *)

(** Цели и программные формулы [clause] определяются одновременно:
    импликация цели содержит программную формулу, а тело правила — цель.
    Квантор добавляет связанное имя [None], прежние имена обозначаются
    через [Some]. *)
Inductive goal : Type -> Type :=
(** Атом предиката с одним термовым аргументом. *)
| GAtom : forall {B}, nat -> term B -> goal B
(** Унифицируемое равенство двух термов. *)
| GEq : forall {B}, term B -> term B -> goal B
(** Успех без дополнительных условий. *)
| GTrue : forall {B}, goal B
(** Неуспешная цель. *)
| GFalse : forall {B}, goal B
(** Последовательная конъюнкция целей. *)
| GAnd : forall {B}, goal B -> goal B -> goal B
(** Альтернативы поиска. *)
| GOr : forall {B}, goal B -> goal B -> goal B
(** Существование связывает новое имя [None]. *)
| GExists : forall {B}, goal (option B) -> goal B
(** Всеобщая цель связывает новое имя [None]. *)
| GForall : forall {B}, goal (option B) -> goal B
(** Временное добавление программной формулы при решении цели. *)
| GImplies : forall {B}, clause B -> goal B -> goal B
(** Программная формула: факт, правило с телом-целью, всеобщность или
    конъюнкция программных формул. Это не обязательно дизъюнкт. *)
with clause : Type -> Type :=
(** Факт с головой-предикатом. *)
| DAtom : forall {B}, nat -> term B -> clause B
(** Правило: цель-тело влечёт указанный головной атом. *)
| DImplies : forall {B}, goal B -> nat -> term B -> clause B
(** Всеобщая программная формула со связанным именем [None]. *)
| DForall : forall {B}, clause (option B) -> clause B
(** Обе программные формулы доступны для обратного вывода. *)
| DAnd : forall {B}, clause B -> clause B -> clause B.

(** Взаимные принципы индукции позволяют доказывать свойства целей и
    программных формул с гипотезами для формул обоих видов. *)
Scheme goal_mutual_ind := Induction for goal Sort Prop
with clause_mutual_ind := Induction for clause Sort Prop.
(** Объединённый принцип выдаёт оба утверждения как одну конъюнкцию. *)
Combined Scheme formula_mutual_ind from goal_mutual_ind, clause_mutual_ind.

(** При выходе из-под квантора отбрасываем его [None] и снимаем [Some]
    с индексов внешних связанных переменных. *)
Definition outer_binder_support {B} (xs : list (option B)) : list B :=
  flat_map (fun x => match x with Some b => [b] | None => [] end) xs.

(** Используя опору терма из [Terms], взаимно собираем встречающиеся
    внешние связанные имена цели и программной формулы. Под квантором
    удаляется его собственное имя; повторы в списках сохраняются.
    Название [program_binder_support] относится к формуле типа [clause]. *)
Fixpoint goal_binder_support {B} (g : goal B) : list B :=
  match g with
  | GAtom _ t => term_binder_support t
  | GEq t u => term_binder_support t ++ term_binder_support u
  | GTrue | GFalse => []
  | GAnd a b | GOr a b => goal_binder_support a ++ goal_binder_support b
  | GExists a | GForall a => outer_binder_support (goal_binder_support a)
  | GImplies d a => program_binder_support d ++ goal_binder_support a
  end
(** Внешние связанные имена программной формулы вычисляются аналогично. *)
with program_binder_support {B} (d : clause B) : list B :=
  match d with
  | DAtom _ t => term_binder_support t
  | DImplies g _ t => goal_binder_support g ++ term_binder_support t
  | DForall a => outer_binder_support (program_binder_support a)
  | DAnd a b => program_binder_support a ++ program_binder_support b
  end.

(** Вхождение [Some b] под квантором даёт вхождение [b] во внешней опоре.
    Доказательство выбирает [Some b] в определении [flat_map]. *)
Lemma outer_binder_support_some : forall B (xs : list (option B)) b,
    In (Some b) xs -> In b (outer_binder_support xs).
Proof.
  intros B xs b H. unfold outer_binder_support.
  apply in_flat_map. exists (Some b); simpl; auto.
Qed.

(** Взаимная рекурсия собирает логические переменные цели и программы,
    включая формулы под кванторами и в импликациях. *)
Fixpoint goal_logical_support {B} (g : goal B) : list variable :=
  match g with
  | GAtom _ t => term_logical_support t
  | GEq t u => term_logical_support t ++ term_logical_support u
  | GTrue | GFalse => []
  | GAnd a b | GOr a b => goal_logical_support a ++ goal_logical_support b
  | GExists a | GForall a => goal_logical_support a
  | GImplies d a => clause_logical_support d ++ goal_logical_support a
  end
(** Часть взаимной рекурсии для программных формул собирает переменные голов, тел,
    квантифицированных формул и обеих частей конъюнкции. *)
with clause_logical_support {B} (d : clause B) : list variable :=
  match d with
  | DAtom _ t => term_logical_support t
  | DImplies g _ t => goal_logical_support g ++ term_logical_support t
  | DForall a => clause_logical_support a
  | DAnd a b => clause_logical_support a ++ clause_logical_support b
  end.
