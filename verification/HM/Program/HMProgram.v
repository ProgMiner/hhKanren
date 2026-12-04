From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Rule.RuleFormulas.
Require Pure.PureFormulas.

(** * Программа HM в языке FOHH с [rule]

    Проверим общую теорию поиска с [rule] на программе вывода типов
    Хиндли — Милнера. Здесь задаём её клаузы первого порядка; независимое
    декларативное суждение появится позже. Программа соответствует примеру
    [python/hm_example.py], но интерпретатор Python не формализуется.

    Выражения используют индексы де Брейна. Окружение — список имён,
    а не типов: [lookup] читает имя по индексу, [binding] находит его
    тип. Аргументы предикатов упакованы в бинарные пары. Выражения и типы
    различаются тегами, но живут в общей алгебре термов. Запрос [typeof]
    сам по себе не проверяет сорт аргументов.

    Параметр λ получает локальный мономорфный факт с новым eigen-именем.
    В [let] правая часть типизируется в старом окружении. Конструкция
    [GRule] позволяет обобщить ответ на этот запрос и продолжить поиск
    с производным кадром. Именно перенос продолжения с исходного закона
    на такую производную потребует направляющего инварианта. *)

Module RF := RuleFormulas.

(** ** Предикаты программы и связанные имена *)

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

(** ** Коды индексов, окружений и выражений *)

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
(** Код натурального индекса точно использует конструкторы программы HM. *)
Fixpoint hm_index (i : nat) : runtime_term :=
  match i with
  | 0 => hzero
  | S j => hsucc (hm_index j)
  end.

(** Одновременное решение не меняет закрытый индекс де Брейна. *)
Lemma hm_index_instance : forall rho i,
    subst_logical rho (hm_index i) = hm_index i.
Proof. intros rho i. induction i; simpl; auto. now rewrite IHi. Qed.

(** Конечные ground-коды выражений программы HM не содержат термовых
    переменных. Однако индекс переменной выражения может быть любым
    натуральным числом: ground здесь не означает замкнутости выражения
    относительно лексических связываний или его типизируемости. *)
Inductive hm_ground_expression : runtime_term -> Prop :=
| hm_ground_int : hm_ground_expression hint
| hm_ground_bool : hm_ground_expression hbool
| hm_ground_var : forall i, hm_ground_expression (hvar (hm_index i))
| hm_ground_lam : forall body,
    hm_ground_expression body -> hm_ground_expression (hlam body)
| hm_ground_app : forall f x,
    hm_ground_expression f -> hm_ground_expression x ->
    hm_ground_expression (happ f x)
| hm_ground_pair : forall x y,
    hm_ground_expression x -> hm_ground_expression y ->
    hm_ground_expression (hpair x y)
| hm_ground_let : forall value body,
    hm_ground_expression value -> hm_ground_expression body ->
    hm_ground_expression (hlet value body).

(** Произвольное одновременное решение, без ограничения уровней и образов,
    не изменяет код фиксированного выражения HM. *)
Lemma hm_ground_expression_instance : forall e,
    hm_ground_expression e -> forall rho, subst_logical rho e = e.
Proof.
  intros e H. induction H; intros rho; simpl; try reflexivity.
  - unfold hvar. simpl. now rewrite hm_index_instance.
  - unfold hlam. simpl. now rewrite IHhm_ground_expression.
  - unfold happ. simpl.
    now rewrite IHhm_ground_expression1, IHhm_ground_expression2.
  - unfold hpair. simpl.
    now rewrite IHhm_ground_expression1, IHhm_ground_expression2.
  - unfold hlet. simpl.
    now rewrite IHhm_ground_expression1, IHhm_ground_expression2.
Qed.

(** Если ground-выражение имеет форму переменной, его аргумент обязательно
    является закодированным натуральным индексом де Брэйна. *)
Lemma hm_ground_variable_index : forall i,
    hm_ground_expression (hvar i) -> exists k, i = hm_index k.
Proof.
  intros i Ground. inversion Ground; subst; try discriminate.
  eexists. reflexivity.
Qed.

(** Ground-применение содержит два ground-подвыражения. *)
Lemma hm_ground_application_parts : forall f x,
    hm_ground_expression (happ f x) ->
    hm_ground_expression f /\ hm_ground_expression x.
Proof.
  intros f x Ground. inversion Ground; subst; try discriminate. auto.
Qed.

(** Ground-пара содержит два ground-подвыражения. *)
Lemma hm_ground_pair_parts : forall x y,
    hm_ground_expression (hpair x y) ->
    hm_ground_expression x /\ hm_ground_expression y.
Proof.
  intros x y Ground. inversion Ground; subst; try discriminate. auto.
Qed.

(** ** Коды типов и атомарные цели *)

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

(** ** Клаузы поиска и типизации *)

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
(** Внешний [GForall] вводит eigen-ключ нового связывания, а [GExists] —
    логический слот для типа RHS. Четыре формульных поля [GRule] таковы:

    - Запрос [typeof v5 v3 v0] типизирует RHS в старом списке имён;
      [v0] здесь обозначает новый логический слот.
    - Посылка [typeof v6 v4 v0] типизирует тот же RHS в том же списке,
      но под телескопом [GRule] с одним связанным именем: здесь [v0] —
      параметр типа, который подготовка сопоставляет со слотом запроса.
    - Заключение [binding_fact v2 v0] связывает внешний eigen-ключ
      с тем же связанным параметром типа.
    - Продолжение [typeof v4 (hcons v1 v3) v2] проверяет тело [let]
      с eigen-ключом в голове списка и с исходным типом результата.
      Производная из заключения доступна локально только здесь. *)
Definition type_let : RF.clause Empty_set :=
  RF.DForall (RF.DForall (RF.DForall (RF.DForall
    (RF.DImplies
      (RF.GForall (RF.GExists
        (RF.GRule (typeof v5 v3 v0) 1
          (typeof v6 v4 v0) (binding_fact v2 v0)
          (typeof v4 (hcons v1 v3) v2))))
      hm_typeof (args3 (hlet v3 v2) v1 v0))))).

(** ** Исходный контекст программы и входной запрос *)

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

(** Начальная программа корректна на любой границе и уровне: её свободные
    термы отсутствуют, а все окружения замыканий пусты. *)
Lemma hm_raw_program_wf : forall old level,
    RF.context_wf old level hm_context.
Proof.
  intros old level.
  unfold RF.context_wf, hm_context.
  apply Forall_forall. intros c Member.
  apply in_map_iff in Member. destruct Member as [d [Equal Member]].
  subst c. split; [intros []|]. simpl.
  unfold hm_program in Member. simpl in Member.
  repeat destruct Member as [Equal|Member]; try contradiction; subst d;
    cbn [type_int type_bool type_var type_lam type_app type_pair type_let
      lookup_zero lookup_succ RF.goal_wf RF.clause_wf
      TermBinders.formula_term_wf Terms.term_fold
      lookup binding typeof binding_fact
      args3 hzero hsucc hcons hint hbool hvar hlam happ hpair hlet
      tint tbool tarrow tpair v0 v1 v2 v3 v4 v5 v6]; intuition.
Qed.

(** Начальная цель вывода типа в пустом окружении HM. Аргументы здесь —
    произвольные runtime-термы; их принадлежность предполагаемым сортам
    выражений и типов в самом определении не проверяется. *)
Definition hm_query (e t : runtime_term) : RF.goal Empty_set :=
  typeof e hnil t.
