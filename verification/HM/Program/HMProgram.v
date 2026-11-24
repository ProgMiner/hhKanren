From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Rule.RuleFormulas.

(** * Программа HM в языке FOHH с [rule]

    Это first-order представление программы [python/hm_example.py], а не
    формализация Python-интерпретатора. Аргументы предикатов упакованы в
    бинарные пары, теги Python-кортежей и строк заменены различными
    натуральными константами. Выражения используют индексы де Брейна;
    список окружения содержит имена, а не типы. Конструкторы выражений и
    типов используют разные теги, хотя обе группы представлены одной
    алгеброй термов; отдельной проверки сортов здесь не вводится.

    Связывания лямбды остаются мономорфными локальными фактами. При [let]
    [GRule] обобщает результат запроса и добавляет локальную схему. Как и
    в Python, её forward-параметр явно связан; это важно для безопасного
    исключения свободных переменных локальной формулы из обобщения.
    Это соответствие объясняет математический смысл примера, но не является
    формальным мостом к исполнению Python. Само описание программы не
    утверждает её эквивалентность декларативной системе HM. *)

Module RF := RuleFormulas.

(** Предикат типизации выражения в окружении. *)
Definition hm_typeof : nat := 0.
(** Предикат локального сопоставления имени и типа. *)
Definition hm_binding : nat := 1.
(** Предикат поиска имени по индексу де Брейна. *)
Definition hm_lookup : nat := 2.

(** Новейшее связанное имя формулы. *)
Definition v0 {B} : term (option B) := BVar None.
(** Следующее внешнее связанное имя. *)
Definition v1 {B} : term (option (option B)) := BVar (Some None).
(** Второе внешнее связанное имя. *)
Definition v2 {B} : term (option (option (option B))) :=
  BVar (Some (Some None)).
(** Третье внешнее связанное имя. *)
Definition v3 {B} : term (option (option (option (option B)))) :=
  BVar (Some (Some (Some None))).
(** Четвёртое внешнее связанное имя. *)
Definition v4 {B} : term (option (option (option (option (option B))))) :=
  BVar (Some (Some (Some (Some None)))).
(** Пятое внешнее связанное имя. *)
Definition v5 {B} :
    term (option (option (option (option (option (option B)))))) :=
  BVar (Some (Some (Some (Some (Some None))))).
(** Шестое внешнее связанное имя. *)
Definition v6 {B} :
    term (option (option (option (option (option (option (option B))))))) :=
  BVar (Some (Some (Some (Some (Some (Some None)))))).

(** Код нуля индекса. *)
Definition hzero {B} : term B := Cst 0.
(** Код следующего индекса. *)
Definition hsucc {B} (i : term B) := Con (Cst 1) i.
(** Код пустого окружения. *)
Definition hnil {B} : term B := Cst 2.
(** Код непустого окружения. *)
Definition hcons {B} (x xs : term B) := Con (Cst 3) (Con x xs).
(** Код целочисленного выражения. *)
Definition hint {B} : term B := Cst 4.
(** Код булева выражения. *)
Definition hbool {B} : term B := Cst 5.
(** Код переменной выражения. *)
Definition hvar {B} (i : term B) := Con (Cst 6) i.
(** Код лямбда-абстракции. *)
Definition hlam {B} (e : term B) := Con (Cst 7) e.
(** Код применения. *)
Definition happ {B} (f x : term B) := Con (Cst 8) (Con f x).
(** Код выражения-пары. *)
Definition hpair {B} (x y : term B) := Con (Cst 9) (Con x y).
(** Код нерекурсивного [let]. *)
Definition hlet {B} (x y : term B) := Con (Cst 10) (Con x y).
(** Код целочисленного типа. *)
Definition tint {B} : term B := Cst 11.
(** Код булева типа. *)
Definition tbool {B} : term B := Cst 12.
(** Код стрелочного типа. *)
Definition tarrow {B} (x y : term B) := Con (Cst 13) (Con x y).
(** Код типа произведения. *)
Definition tpair {B} (x y : term B) := Con (Cst 14) (Con x y).

(** Упаковка трёх аргументов предиката. *)
Definition args3 {B} (x y z : term B) := Con x (Con y z).
(** Цель типизации. *)
Definition typeof {B} e env t : RF.goal B :=
  RF.GAtom hm_typeof (args3 e env t).
(** Цель поиска имени. *)
Definition lookup {B} i env n : RF.goal B :=
  RF.GAtom hm_lookup (args3 i env n).
(** Цель получения типа локального имени. *)
Definition binding {B} n t : RF.goal B :=
  RF.GAtom hm_binding (Con n t).
(** Локальный факт о типе имени. *)
Definition binding_fact {B} n t : RF.clause B :=
  RF.DAtom hm_binding (Con n t).

(** Поиск нулевого индекса выбирает первый элемент окружения. *)
Definition lookup_zero : RF.clause Empty_set :=
  RF.DForall (RF.DForall
    (RF.DAtom hm_lookup (args3 hzero (hcons v1 v0) v1))).
(** Поиск следующего индекса рекурсивно пропускает первый элемент. *)
Definition lookup_succ : RF.clause Empty_set :=
  RF.DForall (RF.DForall (RF.DForall (RF.DForall
    (RF.DImplies (lookup v3 v1 v0)
      hm_lookup (args3 (hsucc v3) (hcons v2 v1) v0))))).
(** Константа [int] типизируется в любом окружении. *)
Definition type_int : RF.clause Empty_set :=
  RF.DForall (RF.DAtom hm_typeof (args3 hint v0 tint)).
(** Константа [bool] типизируется в любом окружении. *)
Definition type_bool : RF.clause Empty_set :=
  RF.DForall (RF.DAtom hm_typeof (args3 hbool v0 tbool)).
(** Тип переменной получают поиском имени и применением его схемы. *)
Definition type_var : RF.clause Empty_set :=
  RF.DForall (RF.DForall (RF.DForall
    (RF.DImplies
      (RF.GExists (RF.GAnd (lookup v3 v2 v0) (binding v0 v1)))
      hm_typeof (args3 (hvar v2) v1 v0)))).
(** Параметр лямбды связывается свежим eigen-именем и мономорфным типом. *)
Definition type_lam : RF.clause Empty_set :=
  RF.DForall (RF.DForall (RF.DForall
    (RF.DImplies
      (RF.GExists (RF.GExists
        (RF.GAnd (RF.GEq v2 (tarrow v1 v0))
          (RF.GForall (RF.GImplies (binding_fact v0 v2)
            (typeof v5 (hcons v0 v4) v1))))))
      hm_typeof (args3 (hlam v2) v1 v0)))).
(** Тип применения: функция принимает тип аргумента и возвращает результат. *)
Definition type_app : RF.clause Empty_set :=
  RF.DForall (RF.DForall (RF.DForall (RF.DForall
    (RF.DImplies
      (RF.GExists (RF.GAnd (typeof v4 v2 (tarrow v0 v1))
                            (typeof v3 v2 v0)))
      hm_typeof (args3 (happ v3 v2) v1 v0))))).
(** Тип пары строится из типов её двух компонент. *)
Definition type_pair : RF.clause Empty_set :=
  RF.DForall (RF.DForall (RF.DForall (RF.DForall
    (RF.DImplies
      (RF.GExists (RF.GExists
        (RF.GAnd (RF.GEq v2 (tpair v1 v0))
          (RF.GAnd (typeof v5 v3 v1) (typeof v4 v3 v0)))))
      hm_typeof (args3 (hpair v3 v2) v1 v0))))).
(** [let] сначала выводит тип значения, затем [GRule] добавляет его
    обобщённое связывание только при выводе тела. Единственный параметр
    forward-формулы связан внутри [GRule], имя введено через [GForall]. *)
Definition type_let : RF.clause Empty_set :=
  RF.DForall (RF.DForall (RF.DForall (RF.DForall
    (RF.DImplies
      (RF.GForall (RF.GExists
        (RF.GRule (typeof v5 v3 v0) 1
          (typeof v6 v4 v0) (binding_fact v2 v0)
          (typeof v4 (hcons v1 v3) v2))))
      hm_typeof (args3 (hlet v3 v2) v1 v0))))).

(** Конечный список всех девяти клауз программы, в порядке Python-примера. *)
Definition hm_program : list (RF.clause Empty_set) :=
  [lookup_zero; lookup_succ; type_int; type_bool; type_var; type_lam;
   type_app; type_pair; type_let].

(** Контекст поиска содержит все программные формулы с пустым лексическим
    окружением; временные связывания добавляются самим поиском локально. *)
Definition hm_context : RF.context :=
  map (fun d =>
    {| RF.closure_binders := Empty_set;
       RF.closure_clause := d;
       RF.closure_env := closed_environment |}) hm_program.

(** Начальная цель вывода типа в пустом окружении HM. Аргументы здесь —
    произвольные runtime-термы; их принадлежность предполагаемым сортам
    выражений и типов в самом определении не проверяется. *)
Definition hm_query (e t : runtime_term) : RF.goal Empty_set :=
  typeof e hnil t.
