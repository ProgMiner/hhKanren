From Stdlib Require Import List Arith Lia Setoid.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleInstantiation Rule.RuleGuard
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.MatchingSyntax.RuleMatchingSyntaxFormulas
  Rule.MatchingSyntax.RuleMatchingSyntaxFullSpec.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module M := Matching.
Module MS := MatchingSoundness.

(** * Подготовка конструкции [GRule] к сопоставлению

    Этот слой реализует фазу сопоставления конструкции rule по
    первичному описанию: Dietzen и Pfenning, «A Declarative Alternative to
    assert in Logic Programming» (ILPS 1991), §3.1 ([sources/ilps91.pdf]) —
    операционная интерпретация [P ⊢ rule G (∀X. GX ⇒ DX) K]: найти подстановку
    [σX] с [dom σX ⊆ X] и [σX GX = G], иначе отказ с диагностикой; затем
    решить [G], обобщить [Y = free(θG) − free(θP)], [X′ = X − dom σX] и
    решить [{∀X′∀Y. σX θDX} ∪ θP ⊢ θK]. Исполняемый first-order ориентир
    проекта — интерпретатор [python/fohh] (см. [python/README.md], «Локальное
    forward-правило rule», и [_execute_rule] в [python/fohh/engine.py]):
    связываемые имена [X] раскрываются СВЕЖИМИ ЛОГИЧЕСКИМИ ПЕРЕМЕННЫМИ
    текущего уровня, обе стороны пропускаются через текущую подстановку
    состояния, и сопоставление идёт по формулам над first-order термами
    текущего состояния (логические переменные, eigen-параметры, константы,
    пары). Имена внешнего окружения раскрываются; имена под внутренними
    кванторами и вложенными правилами остаются связанными.

    Типизированный синтаксис [RuleFormulas] хранит значения окружающих
    связанных имён в замыканиях как лексические окружения [environment], и
    [prepare] получает такое окружение явно. Слой раскрывает связываемые
    имена логическими переменными и сопоставляет runtime-образы обеих сторон;
    это не устанавливает полного соответствия статье или интерпретатору.
    Промежуточная формализация
    [sources/verification-var2/Rule.v] (жёсткое сравнение листьев [B] и
    проверка [runtime_environment]) является историческим промежуточным
    вариантом и НЕ служит обязательством; отличия от него документированы
    ниже как таковые.

    Подготовка конструкции [GRule query n premise conclusion continuation]
    состоит из четырёх исполняемых шагов:

    - [allocate_fresh] выделяет ровно [n] свежих логических переменных
      [LVar (next_id s + i, level)] текущего уровня, сохраняя хранилище
      подстановки и сдвигая только счётчик выделения;
    - телескоп [RuleInstantiation.open_telescope_goal] открывает [n] слоёв
      посылки и заключения этими переменными; значение по умолчанию [dflt]
      явно и никогда не используется, поскольку длина списка строго равна
      [n] по построению;
    - запрос и открытая посылка раскрываются окружением [env] с сохранением
      всех внутренних связующих операторов, нормализуются текущим
      хранилищем и сопоставляются формульным matcher по всем конструкторам.

    Сопоставление выполняется между образами при текущей подстановке
    состояния: нормализация листьев через [normal_form] играет роль
    применения [θ] к обеим сторонам, а возвращаемое хранилище [sigma] —
    роль [σX] (шаг 1). Решение [G], обобщение [Y]/[X′] и замыкание
    [∀X′∀Y] — фазы поиска, а не подготовки; здесь доказываются только
    обязательства фазы сопоставления (см. [prepare_spec] и
    [prepare_match_image]). Инвариант вызывающего кода: [env] — лексическое окружение
    замыкания, то есть формулы уже раскрыты поиском, как в Python-ориентире. *)

(** ** Выделение свежих переменных

    [allocate_fresh level n s] выделяет [n] переменных с идентификаторами
    [next_id s], [next_id s + 1], …, [next_id s + n - 1] при заданном уровне;
    хранилище сохраняется, счётчик увеличивается ровно на [n]. Порядок
    внешних слоёв телескопа совпадает с порядком выделения: голова списка —
    внешний слой, что согласовано с [RuleTranslation.binders_valuation]. *)
Fixpoint allocate_fresh (level : nat) (n : nat) (s : state)
    : list variable * state :=
  match n with
  | O => ([], s)
  | S n' =>
      let r := allocate_fresh level n'
        {| store := store s; next_id := S (next_id s) |} in
      ((next_id s, level) :: fst r, snd r)
  end.

(** Число выделенных переменных в точности равно запрошенному. *)
Lemma allocate_fresh_length : forall level n s,
  length (fst (allocate_fresh level n s)) = n.
Proof.
  intros level n; induction n as [|n IHn]; intros s; simpl.
  - reflexivity.
  - f_equal. exact (IHn {| store := store s; next_id := S (next_id s) |}).
Qed.

(** Счётчик выделения увеличивается ровно на число выделенных переменных. *)
Lemma allocate_fresh_next : forall level n s,
  next_id (snd (allocate_fresh level n s)) = next_id s + n.
Proof.
  intros level n; induction n as [|n IHn]; intros s; simpl.
  - lia.
  - pose proof (IHn {| store := store s; next_id := S (next_id s) |}) as E.
    simpl in E. lia.
Qed.

(** Хранилище подстановки в ходе выделения не меняется. *)
Lemma allocate_fresh_store : forall level n s,
  store (snd (allocate_fresh level n s)) = store s.
Proof.
  intros level n; induction n as [|n IHn]; intros s; simpl.
  - reflexivity.
  - exact (IHn {| store := store s; next_id := S (next_id s) |}).
Qed.

(** [i]-й элемент списка — переменная с идентификатором [next_id s + i];
    равенство доказывается индукцией по числу выделений. *)
Lemma allocate_fresh_nth : forall level n s i,
  i < n ->
  nth i (fst (allocate_fresh level n s)) (0, 0)
  = (next_id s + i, level).
Proof.
  intros level n; induction n as [|n IHn]; intros s i Lt; simpl in *.
  - lia.
  - destruct i as [|i'].
    + f_equal; lia.
    + simpl. rewrite (IHn {| store := store s; next_id := S (next_id s) |} i'
        ltac:(lia)). simpl. f_equal; lia.
Qed.

(** Каждая выделенная переменная имеет уровень [level] и идентификатор
    не меньше [next_id s] и строго меньше [next_id s + n]. *)
Lemma allocate_fresh_bounds : forall level n s,
  Forall (fun v => next_id s <= fst v < next_id s + n /\ snd v = level)
    (fst (allocate_fresh level n s)).
Proof.
  intros level n; induction n as [|n IHn]; intros s; simpl.
  - constructor.
  - constructor.
    + split; simpl; [lia|reflexivity].
    + pose proof (IHn {| store := store s; next_id := S (next_id s) |})
        as H.
      eapply Forall_impl; [|exact H]. intros v [B1 E]. simpl in B1.
      split; lia.
Qed.

(** Выделенные переменные попарно различны: их идентификаторы строго
    возрастают относительно счётчика исходного состояния. *)
Lemma allocate_fresh_nodup : forall level n s,
  NoDup (fst (allocate_fresh level n s)).
Proof.
  intros level n; induction n as [|n IHn]; intros s; simpl.
  - constructor.
  - constructor.
    + intro In.
      pose proof (allocate_fresh_bounds level n
        {| store := store s; next_id := S (next_id s) |}) as B.
      rewrite Forall_forall in B.
      destruct (B _ In) as [B1 _]. simpl in B1. lia.
    + exact (IHn {| store := store s; next_id := S (next_id s) |}).
Qed.

(** Каждая выделенная переменная является корректным runtime-термом
    относительно новой границы [next_id s + n] и уровня [level]:
    идентификатор ниже границы, уровень не превосходит заданного. *)
Lemma allocate_fresh_wf : forall level n s,
  Forall (fun v => PureFormulas.runtime_wf (next_id s + n) level (LVar v))
    (fst (allocate_fresh level n s)).
Proof.
  intros level n s.
  apply Forall_impl with
    (P := fun v => next_id s <= fst v < next_id s + n /\ snd v = level).
  - intros v [B E]. destruct B as [B1 B2].
    unfold PureFormulas.runtime_wf; simpl. split.
    + intros i [<-|[]]. lia.
    + rewrite E. exact (Nat.le_refl level).
  - exact (allocate_fresh_bounds level n s).
Qed.

(** При корректном состоянии выделенные переменные свежи для хранилища:
    видимых связей с их идентификаторами нет. Следствие [store_below]. *)
Lemma allocate_fresh_store_fresh : forall level n s,
  fresh_state s ->
  forall v, In v (fst (allocate_fresh level n s)) ->
  StoreImpl.lookup v (store s) = None.
Proof.
  intros level n s FS v IN.
  unfold fresh_state, store_below in FS.
  destruct (StoreImpl.lookup v (store s)) as [t|] eqn:L; [|reflexivity].
  exfalso.
  pose proof (allocate_fresh_bounds level n s) as B.
  rewrite Forall_forall in B.
  destruct (FS _ _ L) as [K _].
  destruct (B _ IN) as [B1 _].
  lia.
Qed.

(** ** Формульная нормализация

    Нормализация формул отражает применение текущей подстановки состояния
    (в Python-ориентире — [_map_formula(·, s)]): каждая
    логическая переменная заменяется её нормальной формой относительно
    текущего хранилища (вычисляемой [normal_form] без fuel по предъявленному
    доказательству [store_normalizes]), eigen-переменные, связанные имена
    и константы сохраняются, пары нормализуются по компонентам. Связанные
    имена не трогаются: кванторы остаются на месте. *)
Section Norm.
  Context (s : StoreImpl.t) (S : store_normalizes s).

  (** Нормальная форма логической переменной как терма без связанных имён. *)
  Definition norm_var (x : variable) : runtime_term :=
    normal_form s S (LVar x).

  (** Нормализация термов с типизированными связанными именами:
      логические переменные разрешаются через хранилище, остальное
      сохраняется; рекурсия структурна по терму. *)
  Fixpoint norm_term {B} (t : term B) : term B :=
    match t with
    | LVar x => lift_runtime (norm_var x)
    | EVar x => EVar x
    | BVar b => BVar b
    | Cst c => Cst c
    | Con a b => Con (norm_term a) (norm_term b)
    end.

  (** Нормализация целей: конструктор в конструктор, термы — через
      [norm_term]; под кванторами рекурсия продолжается на подформуле
      того же типа имён. *)
  Fixpoint norm_goal {B} (g : RF.goal B) : RF.goal B :=
    match g with
    | RF.GAtom p t => RF.GAtom p (norm_term t)
    | RF.GEq a b => RF.GEq (norm_term a) (norm_term b)
    | RF.GTrue => RF.GTrue
    | RF.GFalse => RF.GFalse
    | RF.GAnd a b => RF.GAnd (norm_goal a) (norm_goal b)
    | RF.GOr a b => RF.GOr (norm_goal a) (norm_goal b)
    | RF.GExists a => RF.GExists (norm_goal a)
    | RF.GForall a => RF.GForall (norm_goal a)
    | RF.GImplies d a => RF.GImplies (norm_clause d) (norm_goal a)
    | RF.GRule q n a d k => RF.GRule (norm_goal q) n (norm_goal a)
        (norm_clause d) (norm_goal k)
    end
  (** Нормализация программных формул взаимна с нормализацией целей. *)
  with norm_clause {B} (d : RF.clause B) : RF.clause B :=
    match d with
    | RF.DAtom p t => RF.DAtom p (norm_term t)
    | RF.DImplies g p t => RF.DImplies (norm_goal g) p (norm_term t)
    | RF.DForall d => RF.DForall (norm_clause d)
    | RF.DAnd d e => RF.DAnd (norm_clause d) (norm_clause e)
    end.

  (** Нормализация сохраняет образ терма в любой модели хранилища:
      замена переменной её нормальной формой не меняет применения
      подстановки по [normal_instance]. Индукция по терму; случай связанного
      имени совпадает по определению инстанцирования. *)
  Lemma norm_term_instance : forall B (env : environment B) rho t,
    store_model rho s ->
    instance rho (instantiate env (norm_term t)) =
    instance rho (instantiate env t).
  Proof.
    intros B env rho t M; induction t as [x|x|b|c|a IHa b IHb]; simpl.
    - rewrite instantiate_lift_runtime. symmetry.
      exact (normal_instance _ _ _ _ (normal_form_correct s S (LVar x)) M).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - now rewrite IHa, IHb.
  Qed.

  (** Инстанцирование закрытым окружением тождественно: runtime-терм не
      содержит связанных листьев, а пустого разбора имён [Empty_set]
      достаточно на каждом листе. *)
  Lemma instantiate_closed_env : forall u : runtime_term,
    instantiate closed_environment u = u.
  Proof.
    intros u; induction u as [x|x|x|c|a IHa b IHb]; simpl;
      try reflexivity.
    - destruct x.
    - now rewrite IHa, IHb.
  Qed.

  (** Закрытый частный случай сохранения образа: для runtime-термов
      нормализация не меняет применения подстановки в модели хранилища. *)
  Lemma norm_term_instance_closed : forall rho t,
    store_model rho s ->
    instance rho (norm_term (t : runtime_term)) = instance rho t.
  Proof.
    intros rho t M.
    rewrite <- (instantiate_closed_env (norm_term t)).
    rewrite (norm_term_instance Empty_set closed_environment rho t M).
    exact (f_equal (instance rho) (instantiate_closed_env t)).
  Qed.

End Norm.

(** ** Раскрытие окружения под произвольными связующими операторами

    Отображение имён в термы поднимается под квантор: новое имя остаётся
    связанным, а прежние образы переименовываются с помощью [Some].
    Поэтому раскрытие не требует разрешимого равенства исходного типа имён
    и не захватывает внутренние связанные переменные. *)
Definition lift_term_env {B C} (env : B -> term C)
    : option B -> term (option C) :=
  fun b => match b with
           | None => BVar None
           | Some x => RuleGuard.guard_rename_term (@Some C) (env x)
           end.

(** Последовательное поднятие через телескоп вложенного [GRule]. *)
Fixpoint binders_term_env {B C} (n : nat) (env : B -> term C)
    : RF.binders n B -> term (RF.binders n C) :=
  match n with
  | O => env
  | S k => lift_term_env (binders_term_env k env)
  end.

(** Подстановка окружения в терм с сохранением остальных листьев. *)
Fixpoint subst_binders_term {B C} (env : B -> term C) (t : term B) : term C :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar b => env b
  | Cst c => Cst c
  | Con a b => Con (subst_binders_term env a) (subst_binders_term env b)
  end.

(** Раскрытие внешних имён цели под всеми внутренними связующими операторами. *)
Fixpoint subst_binders_goal {B C} (env : B -> term C) (g : RF.goal B)
    : RF.goal C :=
  (match g in RF.goal B0 return (B0 -> term C) -> RF.goal C with
   | RF.GAtom p t => fun e => RF.GAtom p (subst_binders_term e t)
   | RF.GEq a b => fun e =>
       RF.GEq (subst_binders_term e a) (subst_binders_term e b)
   | RF.GTrue => fun _ => RF.GTrue
   | RF.GFalse => fun _ => RF.GFalse
   | RF.GAnd a b => fun e =>
       RF.GAnd (subst_binders_goal e a) (subst_binders_goal e b)
   | RF.GOr a b => fun e =>
       RF.GOr (subst_binders_goal e a) (subst_binders_goal e b)
   | RF.GExists a => fun e => RF.GExists (subst_binders_goal (lift_term_env e) a)
   | RF.GForall a => fun e => RF.GForall (subst_binders_goal (lift_term_env e) a)
   | RF.GImplies d a => fun e =>
       RF.GImplies (subst_binders_clause e d) (subst_binders_goal e a)
   | RF.GRule q n a d k => fun e =>
       RF.GRule (subst_binders_goal e q) n
         (subst_binders_goal (binders_term_env n e) a)
         (subst_binders_clause (binders_term_env n e) d)
         (subst_binders_goal e k)
   end) env
(** Раскрытие программных формул взаимно с раскрытием целей. *)
with subst_binders_clause {B C} (env : B -> term C) (d : RF.clause B)
    : RF.clause C :=
  (match d in RF.clause B0 return (B0 -> term C) -> RF.clause C with
   | RF.DAtom p t => fun e => RF.DAtom p (subst_binders_term e t)
   | RF.DImplies g p t => fun e =>
       RF.DImplies (subst_binders_goal e g) p (subst_binders_term e t)
   | RF.DForall d => fun e => RF.DForall (subst_binders_clause (lift_term_env e) d)
   | RF.DAnd d e => fun f =>
       RF.DAnd (subst_binders_clause f d) (subst_binders_clause f e)
   end) env.

(** Окружение замыкания раскрывает все внешние имена в runtime-термы;
    связанные имена внутри формулы остаются типизированными. *)
Definition close_goal {B} (env : environment B) (g : RF.goal B)
    : RF.goal Empty_set :=
  subst_binders_goal env g.

(** Равенство пустого типа разрешимо без предположений о внешних именах. *)
Definition empty_binder_eq : RuleMatchingSyntax.eq_dec Empty_set :=
  fun x => match x with end.

(** Структурный сопоставитель закрытых и нормализованных целей охватывает
    все конструкторы формул, но его полнота и минимальность здесь не доказаны.
    Внутренние имена представлены типизированными индексами, поэтому
    сравнение поднимается под кванторы и телескопы без [Eqdep].
    Эта функция используется непосредственно в [prepare]. *)
Definition match_closed_goals {B} (s : StoreImpl.t)
    (S : store_normalizes s) (env : environment B) (vs : list variable)
    (pattern target : RF.goal B) : option StoreImpl.t :=
  RuleMatchingSyntax.match_goal_full closed_environment empty_binder_eq vs
    (norm_goal s S (close_goal env pattern))
    (norm_goal s S (close_goal env target)) StoreImpl.empty.

(** ** Используемые свойства сопоставления термов

    Свойства функции [Matching.match_term] здесь не дублируются: слой
    [Matching] поставляет синтаксическую звуковость
    [MatchingSoundness.match_term_sound] ([instance (match_image bindable out)
    a = b]), модельную звуковость [match_term_model_sound], сохранение
    хранилища [match_term_extends] и ограничение домена
    [match_term_domain]; ниже они используются при обходе дерева. *)

(** ** Дерево поддерживаемого фрагмента

    Элаборация сопоставлений с листьями-термами на конкретном типе имён
    [Empty_set] ветвится по параметру шаблонного типа [term], поэтому
    исполняемые обходы работают на дереве фрагмента: [goal_tree B]
    параметризован типом имён, листья несут термы того же типа, и
    сопоставление на [goal_tree Empty_set] — обычное сопоставление по
    индуктиву с параметром. Перевод формулы в дерево частичен: кванторы,
    импликации и вложенные [GRule] отклоняются. *)
Inductive goal_tree (B : Type) : Type :=
| GTAtom : nat -> term B -> goal_tree B
| GTEq : term B -> term B -> goal_tree B
| GTTrue : goal_tree B
| GTFalse : goal_tree B
| GTAnd : goal_tree B -> goal_tree B -> goal_tree B
| GTOr : goal_tree B -> goal_tree B -> goal_tree B.

Arguments GTAtom {B} _ _.
Arguments GTEq {B} _ _.
Arguments GTTrue {B}.
Arguments GTFalse {B}.
Arguments GTAnd {B} _ _.
Arguments GTOr {B} _ _.

(** ** Инстанциация лексическим окружением

    [inst_tree env g] инстанцирует связанные имена термами лексического
    окружения [env] и одновременно переводит формулу в дерево
    поддерживаемого фрагмента; кванторы, импликации и вложенные [GRule]
    отклоняются.
    Сопоставление
    с индексом проводится в зависимом стиле, как [RuleGuard.guard_rename_goal]. *)
Fixpoint inst_tree {B} (env : environment B) (g : RF.goal B)
    : option (goal_tree Empty_set) :=
  (match g in RF.goal B0
   return environment B0 -> option (goal_tree Empty_set) with
  | RF.GAtom p t => fun e => Some (GTAtom p (instantiate e t))
  | RF.GEq a b => fun e =>
      Some (GTEq (instantiate e a) (instantiate e b))
  | RF.GTrue => fun _ => Some GTTrue
  | RF.GFalse => fun _ => Some GTFalse
  | RF.GAnd a b => fun e =>
      match inst_tree e a, inst_tree e b with
      | Some ta, Some tb => Some (GTAnd ta tb)
      | _, _ => None
      end
  | RF.GOr a b => fun e =>
      match inst_tree e a, inst_tree e b with
      | Some ta, Some tb => Some (GTOr ta tb)
      | _, _ => None
      end
  | RF.GExists _ => fun _ => None
  | RF.GForall _ => fun _ => None
  | RF.GImplies _ _ => fun _ => None
  | RF.GRule _ _ _ _ _ => fun _ => None
  end) env.

(** Список встречающихся связанных имён поддерживаемого фрагмента содержит
    возможные повторы: списки частей соединяются конкатенацией.
    Для остальных конструкторов возвращается пустой список, поэтому его
    следует читать вместе с успешностью [inst_tree]. *)
Fixpoint rf_binders {B} (g : RF.goal B) : list B :=
  match g with
  | RF.GAtom _ t => term_binder_support t
  | RF.GEq a b => term_binder_support a ++ term_binder_support b
  | RF.GTrue | RF.GFalse => []
  | RF.GAnd a b | RF.GOr a b => rf_binders a ++ rf_binders b
  | RF.GExists _ | RF.GForall _ | RF.GImplies _ _ | RF.GRule _ _ _ _ _ => []
  end.

(** Инстанцирование терма без связанных имён не зависит от окружения:
    пустота списка встречающихся связанных имён позволяет доказать это
    индукцией по терму. *)
Lemma instantiate_binder_free : forall B (env env' : environment B)
    (t : term B),
  term_binder_support t = [] -> instantiate env t = instantiate env' t.
Proof.
  intros B env env' t; induction t as [x|x|b|c|a IHa b' IHb];
    simpl; intros E; try reflexivity.
  - simpl in E. discriminate.
  - apply app_eq_nil in E as [Ea Eb]. rewrite IHa, IHb; auto.
Qed.

(** Инстанциация формулы без связанных имён не зависит от лексического
    окружения: её дерево определяется однозначно при любом [env']. Это
    формальное ядро независимости результата от окружения для формул без
    собственных связанных имён — случая реального исполнения [GRule],
    где поиск уже раскрыл окружающие кванторы. *)
Lemma inst_tree_binder_free : forall B (env : environment B) (g : RF.goal B)
    (t : goal_tree Empty_set),
  inst_tree env g = Some t ->
  rf_binders g = [] ->
  forall env', inst_tree env' g = Some t.
Proof.
  intros B env g; induction g as
    [B0 p u|B0 u1 u2|B0|B0|B0 a IHa b IHb|B0 a IHa b IHb|
     B0 a IHa|B0 a IHa|B0 d a IHa|B0 q IHq n a IHa d k IHk];
    simpl; intros t Inst Free env';
    try discriminate.
  - rewrite <- Inst.
    rewrite (instantiate_binder_free B0 env env' _ Free). reflexivity.
  - apply app_eq_nil in Free as [Fa Fb].
    rewrite <- Inst.
    rewrite (instantiate_binder_free B0 env env' u1 Fa),
      (instantiate_binder_free B0 env env' u2 Fb). reflexivity.
  - rewrite <- Inst. reflexivity.
  - rewrite <- Inst. reflexivity.
  - apply app_eq_nil in Free as [Fa Fb].
    destruct (inst_tree env a) as [ta|] eqn:Ia; [|discriminate].
    destruct (inst_tree env b) as [tb|] eqn:Ib; [|discriminate].
    rewrite <- Inst.
    destruct (inst_tree env' a) as [ta'|] eqn:Ia';
      rewrite (IHa env ta Ia Fa env') in Ia'; [|discriminate].
    injection Ia' as <-.
    destruct (inst_tree env' b) as [tb'|] eqn:Ib';
      rewrite (IHb env tb Ib Fb env') in Ib'; [|discriminate].
    injection Ib' as <-. reflexivity.
  - apply app_eq_nil in Free as [Fa Fb].
    destruct (inst_tree env a) as [ta|] eqn:Ia; [|discriminate].
    destruct (inst_tree env b) as [tb|] eqn:Ib; [|discriminate].
    rewrite <- Inst.
    destruct (inst_tree env' a) as [ta'|] eqn:Ia';
      rewrite (IHa env ta Ia Fa env') in Ia'; [|discriminate].
    injection Ia' as <-.
    destruct (inst_tree env' b) as [tb'|] eqn:Ib';
      rewrite (IHb env tb Ib Fb env') in Ib'; [|discriminate].
    injection Ib' as <-. reflexivity.
Qed.

(** ** Обход дерева сопоставлением

    Исполняемый обход фазы сопоставления (шаг 1 первичного описания):
    деревья
    читаются конструктор в конструктор, листья-пары термов передаются в
    [Matching.match_term], а его результат — накопленное хранилище связей —
    последовательно подаётся дальше слева направо. Выделенными являются
    ровно переменные из [bindable]; отказ любого шага обрывает обход.
    Совпадающие константы [GTTrue] и [GTFalse] не изменяют хранилище. *)
Fixpoint match_tree (bindable : list variable)
    (x y : goal_tree Empty_set) (s : StoreImpl.t) : option StoreImpl.t :=
  match x, y with
  | GTAtom p t, GTAtom p' t' =>
      if Nat.eq_dec p p' then M.match_term bindable t t' s else None
  | GTEq a1 a2, GTEq b1 b2 =>
      match M.match_term bindable a1 b1 s with
      | Some s' => M.match_term bindable a2 b2 s'
      | None => None
      end
  | GTTrue, GTTrue => Some s
  | GTFalse, GTFalse => Some s
  | GTAnd x1 x2, GTAnd y1 y2 =>
      match match_tree bindable x1 y1 s with
      | Some s' => match_tree bindable x2 y2 s'
      | None => None
      end
  | GTOr x1 x2, GTOr y1 y2 =>
      match match_tree bindable x1 y1 s with
      | Some s' => match_tree bindable x2 y2 s'
      | None => None
      end
  | _, _ => None
  end.

(** ** Семантическое условие листьев

    [tree_pairs_hold rho x y] — условие, выражающее успешное сопоставление
    деревьев через образы термов: совпадение предикатов атомов и равенство
    образов листьев рекурсивно по конструкторам; несовпадение конструкторов
    делает условие ложным. *)
Fixpoint tree_pairs_hold (rho : variable -> runtime_term)
    (x y : goal_tree Empty_set) : Prop :=
  match x, y with
  | GTAtom p t, GTAtom p' t' =>
      p = p' /\ instance rho t = instance rho t'
  | GTEq a1 a2, GTEq b1 b2 =>
      instance rho a1 = instance rho b1 /\ instance rho a2 = instance rho b2
  | GTTrue, GTTrue => True
  | GTFalse, GTFalse => True
  | GTAnd x1 x2, GTAnd y1 y2 =>
      tree_pairs_hold rho x1 y1 /\ tree_pairs_hold rho x2 y2
  | GTOr x1 x2, GTOr y1 y2 =>
      tree_pairs_hold rho x1 y1 /\ tree_pairs_hold rho x2 y2
  | _, _ => False
  end.

(** Замена листьев дерева термов функцией: используется для нормализации
    вычисленной [normal_form] по текущему хранилищу. *)
Fixpoint tree_map_term (f : runtime_term -> runtime_term)
    (x : goal_tree Empty_set) : goal_tree Empty_set :=
  match x with
  | GTAtom p t => GTAtom p (f t)
  | GTEq a b => GTEq (f a) (f b)
  | GTTrue => GTTrue
  | GTFalse => GTFalse
  | GTAnd x1 x2 => GTAnd (tree_map_term f x1) (tree_map_term f x2)
  | GTOr x1 x2 => GTOr (tree_map_term f x1) (tree_map_term f x2)
  end.

(** Нормализация листьев не меняет выполнимости условия листьев: образы
    термов сохраняются в любой модели хранилища по [norm_term_instance].
    Индукция по дереву-посылке с разбором дерева-запроса. *)
Lemma tree_pairs_hold_map_norm : forall s (S : store_normalizes s) rho x y,
  store_model rho s ->
  (tree_pairs_hold rho (tree_map_term (norm_term s S) x)
     (tree_map_term (norm_term s S) y) <->
   tree_pairs_hold rho x y).
Proof.
  intros s S rho x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y M; destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2];
      simpl; try tauto.
  - rewrite (norm_term_instance_closed s S rho t M),
      (norm_term_instance_closed s S rho t' M). tauto.
  - rewrite (norm_term_instance_closed s S rho a1 M),
      (norm_term_instance_closed s S rho b1 M),
      (norm_term_instance_closed s S rho a2 M),
      (norm_term_instance_closed s S rho b2 M). tauto.
  - rewrite (IH1 y1 M), (IH2 y2 M). tauto.
  - rewrite (IH1 y1 M), (IH2 y2 M). tauto.
Qed.

(** Успешный обход дерева расширяет хранилище: всякая прежняя видимая
    запись сохраняется. Листы — [match_term_extends] слоя [Matching],
    промежуточные хранилища связываются [lookup_extends_trans]. *)
Lemma match_tree_extends : forall bindable x y s s',
  match_tree bindable x y s = Some s' -> lookup_extends s s'.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate;
    try solve [destruct (Nat.eq_dec p p') as [E|E]; try discriminate;
      exact (M.match_term_extends bindable t t' s s' H)];
    try solve [destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate;
      exact (lookup_extends_trans s mid s'
        (M.match_term_extends bindable a1 b1 s mid E1)
        (M.match_term_extends bindable a2 b2 mid s' H))];
    try solve [injection H as <-; unfold lookup_extends; auto];
    try solve [destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate;
      exact (lookup_extends_trans s mid s' (IH1 y1 s mid E1)
        (IH2 y2 mid s' H))].
Qed.

(** Успешный обход сохраняет модели исходного хранилища: модель результата
    ограничивается на исходное хранилище через расширение. *)
Lemma match_tree_store_restrict : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  forall rho, store_model rho s' -> store_model rho s.
Proof.
  intros bindable x y s s' H rho M.
  exact (store_model_restrict rho s s'
    (match_tree_extends bindable x y s s' H) M).
Qed.

(** Вхождения логических переменных в дерево: листья-термы и рекурсия
    по конъюнкциям и дизъюнкциям. *)
Fixpoint tree_occurs (v : variable) (x : goal_tree Empty_set) : Prop :=
  match x with
  | GTAtom _ t => occurs v t
  | GTEq a b => occurs v a \/ occurs v b
  | GTTrue | GTFalse => False
  | GTAnd x1 x2 | GTOr x1 x2 =>
      tree_occurs v x1 \/ tree_occurs v x2
  end.

(** Всякая выделенная переменная, встречающаяся в образце дерева, связана
    в результате: лист — [match_term_occurs_bound] слоя [Matching],
    составные случаи — индукция с протаскиванием хранилища. *)
Lemma match_tree_occurs_bound : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  forall v, In v bindable -> tree_occurs v x ->
  exists t, StoreImpl.lookup v s' = Some t.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H v X O;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate; try solve [simpl in O; contradiction].
  - destruct (Nat.eq_dec p p') as [E|E]; try discriminate.
    exact (M.match_term_occurs_bound bindable t t' s s' H v X O).
  - destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate.
    destruct O as [O|O].
    + destruct (M.match_term_occurs_bound bindable a1 b1 s mid E1 v X O)
        as [u Lu].
      exact (ex_intro _ u
        (M.match_term_extends bindable a2 b2 mid s' H v u Lu)).
    + exact (M.match_term_occurs_bound bindable a2 b2 mid s' H v X O).
  - destruct O as [O|O].
    + destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
        try discriminate.
      destruct (IH1 y1 s mid E1 v X O) as [u Lu].
      exact (ex_intro _ u
        (match_tree_extends bindable x2 y2 mid s' H v u Lu)).
    + destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
        try discriminate.
      exact (IH2 y2 mid s' H v X O).
  - destruct O as [O|O].
    + destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
        try discriminate.
      destruct (IH1 y1 s mid E1 v X O) as [u Lu].
      exact (ex_intro _ u
        (match_tree_extends bindable x2 y2 mid s' H v u Lu)).
    + destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
        try discriminate.
      exact (IH2 y2 mid s' H v X O).
Qed.

(** Считывающие подстановки двух хранилищ, связанных расширением,
    совпадают на связанной в меньшем переменной: расширение сохраняет
    связь, остальные выделенные и прочие имена читаются одинаково. *)
Lemma match_image_agree_bindable : forall bindable v mid out,
  lookup_extends mid out ->
  (exists u, StoreImpl.lookup v mid = Some u) ->
  M.match_image bindable out v = M.match_image bindable mid v.
Proof.
  intros bindable v mid out EXT [u Lu].
  unfold M.match_image.
  destruct (in_dec variable_eq_dec v bindable) as [X|X].
  - rewrite (EXT v u Lu), Lu. reflexivity.
  - reflexivity.
Qed.

(** Считывающие подстановки результата и промежуточного хранилища
    совпадают на терме, все выделенные вхождения которого связаны
    промежуточным хранилищем. Следствие для переноса образа с листа
    первого шага на результат всего обхода. *)
Lemma match_image_agree_occurs : forall bindable t mid out,
  lookup_extends mid out ->
  (forall v, occurs v t -> In v bindable ->
    exists u, StoreImpl.lookup v mid = Some u) ->
  instance (M.match_image bindable out) t =
  instance (M.match_image bindable mid) t.
Proof.
  intros bindable t mid out EXT BOUND.
  apply MS.instance_occurs_agree. intros v O.
  destruct (in_dec variable_eq_dec v bindable) as [X|X].
  - exact (match_image_agree_bindable bindable v mid out EXT
      (BOUND v O X)).
  - unfold M.match_image.
    destruct (in_dec variable_eq_dec v bindable) as [X'|X'];
      [contradiction|reflexivity].
Qed.

(** Применение подстановки к листьям дерева: конструктор в конструктор,
    термы — через [instance]. *)
Fixpoint tree_instance (f : variable -> runtime_term)
    (x : goal_tree Empty_set) : goal_tree Empty_set :=
  match x with
  | GTAtom p t => GTAtom p (instance f t)
  | GTEq a b => GTEq (instance f a) (instance f b)
  | GTTrue => GTTrue
  | GTFalse => GTFalse
  | GTAnd x1 x2 => GTAnd (tree_instance f x1) (tree_instance f x2)
  | GTOr x1 x2 => GTOr (tree_instance f x1) (tree_instance f x2)
  end.

(** Применения подстановок, совпадающих на вхождениях дерева, дают
    одинаковые образы дерева. Индукция по дереву; листья —
    [instance_occurs_agree] слоя [MatchingSoundness]. *)
Lemma tree_instance_agree : forall f g x,
  (forall v, tree_occurs v x -> f v = g v) ->
  tree_instance f x = tree_instance g x.
Proof.
  intros f g x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2]; intros A; simpl.
  - f_equal. apply MS.instance_occurs_agree. intros v O. exact (A v O).
  - f_equal;
      apply MS.instance_occurs_agree;
      intros v O; [exact (A v (or_introl O))|exact (A v (or_intror O))].
  - reflexivity.
  - reflexivity.
  - f_equal.
    + apply IH1. intros v O. apply A. left. exact O.
    + apply IH2. intros v O. apply A. right. exact O.
  - f_equal.
    + apply IH1. intros v O. apply A. left. exact O.
    + apply IH2. intros v O. apply A. right. exact O.
Qed.

(** Ключевая синтаксическая связь подготовки — аналог исполнения
    первичного описания (сопоставление [σX GX = G]): успешный обход
    дерева означает, что образ
    образца при считывающей подстановке результата в точности (синтаксически,
    без модельных посредников) совпадает с целью. Листья — синтаксическая
    звуковость [match_term_sound]; перенос считывающей подстановки через
    промежуточные хранилища — [match_image_agree_occurs] с
    [match_tree_occurs_bound] и [match_tree_extends]. *)
Lemma match_tree_image_component : forall bindable x1 x2 y1 y2 s mid s',
  match_tree bindable x1 y1 s = Some mid ->
  match_tree bindable x2 y2 mid = Some s' ->
  (forall y s0 s0', match_tree bindable x1 y s0 = Some s0' ->
     tree_instance (M.match_image bindable s0') x1 = y) ->
  tree_instance (M.match_image bindable s') x1 = y1.
Proof.
  intros bindable x1 x2 y1 y2 s mid s' E1 E2 IH1.
  rewrite <- (IH1 y1 s mid E1).
  apply (tree_instance_agree
    (M.match_image bindable s') (M.match_image bindable mid) x1).
  intros v O.
  destruct (in_dec variable_eq_dec v bindable) as [X|X].
  - exact (match_image_agree_bindable bindable v mid s'
      (match_tree_extends bindable x2 y2 mid s' E2)
      (match_tree_occurs_bound bindable x1 y1 s mid E1 v X O)).
  - unfold M.match_image.
    destruct (in_dec variable_eq_dec v bindable) as [X'|X'];
      [contradiction|reflexivity].
Qed.

(** Весь успешный обход даёт синтаксическое равенство образа первого дерева
    второму. Индукция использует предыдущий перенос результата первого
    прохода через хранилище, полученное на втором проходе. *)
Lemma match_tree_image : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  tree_instance (M.match_image bindable s') x = y.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate;
    try solve [destruct (Nat.eq_dec p p') as [E|E]; try discriminate;
      exact (f_equal2 (@GTAtom Empty_set) E
        (MS.match_term_sound bindable t t' s s' H))];
    try solve [destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate;
      simpl; f_equal;
      [rewrite <- (MS.match_term_sound bindable a1 b1 s mid E1);
       apply (match_image_agree_occurs bindable a1 mid s');
       [exact (M.match_term_extends bindable a2 b2 mid s' H)|
        intros v O X;
        exact (M.match_term_occurs_bound bindable a1 b1 s mid E1 v X O)]
      |exact (MS.match_term_sound bindable a2 b2 mid s' H)]];
    try solve [injection H as <-; reflexivity];
    try solve [destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate;
      simpl; f_equal;
      [exact (match_tree_image_component bindable x1 x2 y1 y2 s mid s'
         E1 H IH1)
      |exact (IH2 y2 mid s' H)]].
Qed.

(** Успешный обход сопоставляет посылку с запросом: в любой модели
    результата выполнено условие листьев. Шаги листьев —
    [match_term_model_sound] слоя [MatchingSoundness], дающая и сохранение
    модели, и равенство образов; промежуточные модели ограничиваются
    расширением обхода. *)
Lemma match_tree_hold : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  forall rho, store_model rho s' -> tree_pairs_hold rho x y.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H rho M;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate;
    try solve [destruct (Nat.eq_dec p p') as [E|E]; try discriminate;
      split; [exact E|];
      exact (proj2 (MS.match_term_model_sound bindable t t' s s' H rho M))];
    try solve [destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate;
      split;
      [exact (proj2 (MS.match_term_model_sound bindable a1 b1 s mid E1
          rho (store_model_restrict rho mid s'
            (M.match_term_extends bindable a2 b2 mid s' H) M)))
      |exact (proj2 (MS.match_term_model_sound bindable a2 b2 mid s'
          H rho M))]];
    try exact I;
    try solve [destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate;
      split;
      [exact (IH1 y1 s mid E1 rho
          (store_model_restrict rho mid s'
            (match_tree_extends bindable x2 y2 mid s' H) M))
      |exact (IH2 y2 mid s' H rho M)]].
Qed.

(** Новые связи успешного обхода касаются только выделенных переменных:
    свободный в исходном хранилище ключ, занятый в результате, обязан
    лежать в [bindable]. Шаги листьев — [match_term_domain] слоя
    [Matching]. *)
Lemma match_tree_domain : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  forall z t, StoreImpl.lookup z s = None ->
  StoreImpl.lookup z s' = Some t -> In z bindable.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H z0 w Ls Ls';
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate;
    try solve [destruct (Nat.eq_dec p p') as [E|E]; try discriminate;
      exact (M.match_term_domain bindable t t' s s' H z0 w Ls Ls')];
    try solve [destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate;
      destruct (StoreImpl.lookup z0 mid) as [u|] eqn:Lm;
      [exact (M.match_term_domain bindable a1 b1 s mid E1 z0 u Ls Lm)
      |exact (M.match_term_domain bindable a2 b2 mid s' H z0 w Lm Ls')]];
    try solve [injection H as <-; rewrite Ls in Ls'; discriminate];
    try solve [destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate;
      destruct (StoreImpl.lookup z0 mid) as [u|] eqn:Lm;
      [exact (IH1 y1 s mid E1 z0 u Ls Lm)
      |exact (IH2 y2 mid s' H z0 w Lm Ls')]].
Qed.

(** ** Исполняемая подготовка

    [prepare level s S env q n a d] выполняет фазу сопоставления (шаг 1)
    операционной интерпретации rule (§3.1 ilps91, см. заголовок файла):
    выделяет ровно [n] свежих переменных текущего уровня, телескопно
    открывает ими посылку и заключение, инстанцирует запрос и открытую
    посылку лексическим окружением в формулы с закрытыми внешними именами,
    нормализует их текущим хранилищем и выполняет формульное сопоставление,
    связывая только выделенные переменные. Значение по умолчанию [Cst 0]
    телескопа явно и строго не используется: длина списка свежих термов
    равна [n] по построению ([allocate_fresh_length]). Статическое условие
    [store_normalizes] заменяет fuel-ограниченную проверку [normalized]
    fuel-ограниченных проверок согласно дисциплине постановки задачи.
    Результат — выделенные переменные [vs] (роль [X]), открытая посылка
    [a'] и заключение [d'], хранилище сопоставления [sigma] (роль
    [σX]) и новое состояние. *)
Definition prepare {B} (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    : option (list variable * RF.goal B * RF.clause B
      * StoreImpl.t * state) :=
  match allocate_fresh level n s with
  | (vs, s') =>
      let ts := map (fun v => LVar v) vs in
      let a' := RI.open_telescope_goal (Cst 0) ts n a in
      let d' := RI.open_telescope_clause (Cst 0) ts n d in
      match match_closed_goals (store s) S env vs a' q with
      | None => None
      | Some sigma => Some (vs, a', d', sigma, s')
      end
  end.

(** Обёртка над готовой конструкцией [GRule]: извлекает её компоненты и
    подготавливает их; для любой другой цели отказывает. *)
Definition prepare_rule {B} (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (g : RF.goal B)
    : option (list variable * RF.goal B * RF.clause B
      * StoreImpl.t * state) :=
  (match g in RF.goal B0
   return (forall s0 : state, store_normalizes (store s0) ->
     environment B0 ->
     option (list variable * RF.goal B0 * RF.clause B0
       * StoreImpl.t * state)) with
   | RF.GRule q n a d _ => fun s0 S0 e0 => prepare level s0 S0 e0 q n a d
   | _ => fun _ _ _ => None
    end) s S env.

(** Домен результата формульного сопоставления ограничен разрешёнными
    переменными; точная характеристика домена доказана для полного matcher. *)
Lemma match_closed_goals_domain : forall B s (S : store_normalizes s)
    (env : environment B) vs (a q : RF.goal B) sigma,
  match_closed_goals s S env vs a q = Some sigma ->
  forall x t, StoreImpl.lookup x sigma = Some t -> In x vs.
Proof.
  intros B s S env vs a q sigma H x t L.
  unfold match_closed_goals in H.
  pose proof (proj1 RuleMatchingSyntaxFullSpec.matching_full_exact_new_domain
    Empty_set closed_environment empty_binder_eq vs
    (norm_goal s S (close_goal env a)) (norm_goal s S (close_goal env q))
    StoreImpl.empty sigma H x (StoreImpl.lookup_empty x)) as D.
  exact (proj1 (proj1 D (ex_intro _ t L))).
Qed.

(** Если раскрытие не заменяет имён, оно тождественно на термах. *)
Lemma reveal_term_none : forall B (op : RuleMatchingSyntax.opening B),
  (forall b, op b = None) ->
  forall t, RuleMatchingSyntax.reveal_term op t = t.
Proof.
  intros B op H t; induction t as [x|x|b|c|a IHa d IHd]; simpl;
    try reflexivity.
  - now rewrite H.
  - now rewrite IHa, IHd.
Qed.

(** Поднятие пустого раскрытия через телескоп остаётся пустым. *)
Lemma binders_opening_none : forall B (op : RuleMatchingSyntax.opening B) n,
  (forall b, op b = None) ->
  forall b, RuleMatchingSyntax.binders_opening op n b = None.
Proof.
  intros B op n; induction n as [|n IH]; intros H b; simpl.
  - apply H.
  - destruct b as [b|]; simpl; auto.
Qed.

(** Пустое раскрытие тождественно на всех целях и программных формулах,
    включая имена, введённые кванторами и телескопами. *)
Lemma reveal_formulas_none :
  (forall B (g : RF.goal B) op,
    (forall b, op b = None) ->
    RuleMatchingSyntaxFormulas.reveal_goal op g = g) /\
  (forall B (d : RF.clause B) op,
    (forall b, op b = None) ->
    RuleMatchingSyntaxFormulas.reveal_clause op d = d).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [RuleMatchingSyntaxFormulas.reveal_goal
      RuleMatchingSyntaxFormulas.reveal_clause];
    f_equal; eauto using reveal_term_none, binders_opening_none.
  all: try solve [eauto using reveal_term_none, binders_opening_none].
  all: apply H; intros [b|]; simpl; auto.
Qed.

(** Синтаксическая звуковость полного обхода после закрытия и нормализации. *)
Lemma match_closed_goals_image : forall B s (S : store_normalizes s)
    (env : environment B) vs (a q : RF.goal B) sigma,
  match_closed_goals s S env vs a q = Some sigma ->
  RuleMatchingSyntaxFormulas.sigma_subst_goal (M.match_image vs sigma)
    (norm_goal s S (close_goal env a)) = norm_goal s S (close_goal env q).
Proof.
  intros B s S env vs a q sigma H.
  unfold match_closed_goals in H.
  pose proof (proj1 RuleMatchingSyntaxFullSpec.matching_full_sound
    Empty_set closed_environment empty_binder_eq vs
    (norm_goal s S (close_goal env a)) (norm_goal s S (close_goal env q))
    StoreImpl.empty sigma H) as [_ E].
  rewrite !(proj1 reveal_formulas_none Empty_set _ _
    (fun b => match b with end)) in E.
  exact E.
Qed.

(** Обёртка на конструкции [GRule] совпадает с подготовкой компонентов. *)
Lemma prepare_rule_grule : forall B (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat) (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B),
  prepare_rule level s S env (RF.GRule q n a d k) =
  prepare level s S env q n a d.
Proof. reflexivity. Qed.

(** ** Спецификация успешной подготовки

    Успех [prepare] даёт: список выделенных переменных длины [n] без
    повторов; состояние с сохранённым хранилищем и счётчиком, увеличенным
    ровно на [n]; ограничение домена и синтаксическое равенство формул. *)
Theorem prepare_spec : forall B (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state),
  prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  length vs = n /\ NoDup vs /\
  next_id s' = next_id s + n /\ store s' = store s /\
  (forall x t, StoreImpl.lookup x sigma = Some t -> In x vs) /\
  RuleMatchingSyntaxFormulas.sigma_subst_goal (M.match_image vs sigma)
    (norm_goal (store s) S (close_goal env a')) =
    norm_goal (store s) S (close_goal env q).
Proof.
  intros B level s S env q n a d vs a' d' sigma s' H.
  unfold prepare in H.
  destruct (allocate_fresh level n s) as [vs0 s0] eqn:Ea.
  destruct (match_closed_goals (store s) S env vs0
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs0) n a) q)
    as [sig0|] eqn:Im; [|discriminate].
  injection H as Ev Ea' Ed' Es Es'.
  subst vs0 sig0 s0 a' d'.
  pose proof (allocate_fresh_length level n s) as L.
  pose proof (allocate_fresh_nodup level n s) as ND.
  pose proof (allocate_fresh_next level n s) as NXT.
  pose proof (allocate_fresh_store level n s) as ST.
  rewrite Ea in L, ND, NXT, ST. simpl in L, ND, NXT, ST.
  repeat split; try assumption.
  - eapply match_closed_goals_domain; exact Im.
  - eapply match_closed_goals_image; exact Im.
Qed.

(** ** Синтаксическая связь подготовки

    Ключевое следствие успеха [prepare] — точный аналог исполнения
    первичного описания: образ нормализованной закрытой посылки совпадает
    с нормализованным закрытым запросом. *)
Theorem prepare_match_image : forall B (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state),
  prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  RuleMatchingSyntaxFormulas.sigma_subst_goal (M.match_image vs sigma)
    (norm_goal (store s) S (close_goal env a')) =
    norm_goal (store s) S (close_goal env q).
Proof.
  intros B level s S env q n a d vs a' d' sigma s' H.
  exact (proj2 (proj2 (proj2 (proj2 (proj2
    (prepare_spec B level s S env q n a d vs a' d' sigma s' H)))))).
Qed.

(** ** Корректность открытых формул

    При корректном состоянии и корректных входных формулах открытые
    посылка и заключение корректны относительно новой границы
    [next_id s + n] и уровня выделения: выделенные переменные
    корректны по построению, а корректность формул монотонна. Длина
    списка свежих термов строго равна [n], поэтому значение по
    умолчанию телескопа не участвует. *)
Theorem prepare_opened_wf : forall B (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state),
  prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  RF.goal_wf (next_id s) level a -> RF.clause_wf (next_id s) level d ->
  RF.goal_wf (next_id s + n) level a' /\
  RF.clause_wf (next_id s + n) level d'.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' H Wa Wd.
  unfold prepare in H.
  destruct (allocate_fresh level n s) as [vs0 s0] eqn:Ea.
  destruct (match_closed_goals (store s) S env vs0
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs0) n a) q)
    as [sig0|] eqn:Im; [|discriminate].
  injection H as Ev Ea' Ed' Es Es'.
  subst vs0 sig0 s0 a' d'.
  pose proof (allocate_fresh_length level n s) as L.
  pose proof (allocate_fresh_wf level n s) as W.
  rewrite Ea in L, W. simpl in L, W.
  assert (Fwts : Forall (PureFormulas.runtime_wf (next_id s + n) level)
      (map (fun v => LVar v) vs)).
  { rewrite Forall_map. exact W. }
  split.
  - exact (RI.open_telescope_goal_wf B (Cst 0)
      (map (fun v => LVar v) vs) n a (next_id s + n) level
      ltac:(rewrite length_map; lia) (RI.runtime_wf_cst (next_id s + n) level 0) Fwts
      ((proj1 RF.formulas_wf_mono) (RF.binders n B) a (next_id s) (next_id s + n)
        level level ltac:(lia) ltac:(lia) Wa)).
  - exact (RI.open_telescope_clause_wf B (Cst 0)
      (map (fun v => LVar v) vs) n d (next_id s + n) level
      ltac:(rewrite length_map; lia) (RI.runtime_wf_cst (next_id s + n) level 0) Fwts
      ((proj2 RF.formulas_wf_mono) (RF.binders n B) d (next_id s) (next_id s + n)
        level level ltac:(lia) ltac:(lia) Wd)).
Qed.

(** ** Соответствие первичному описанию rule

    Устанавливаем, что считается формулой и переменной после раскрытия
    связываемых имён, и проверяем допустимость runtime-лексического
    сопоставления настоящего слоя.

    Первичное описание (Dietzen–Pfenning 1991, §3.1, [sources/ilps91.pdf]):
    [rule G (∀X. GX ⇒ DX) K], где [X] — подмножество переменных, свободных
    в [DX] или [GX]. Шаг 1: найти подстановку [σX] с [dom σX ⊆ X] и
    [σX GX = G]; при несуществовании — отказ с диагностикой. Шаг 2: решить
    [P ⊢ G] с ответом [θ]. Шаги 3–4: [Y = free(θG) − free(θP)],
    [X′ = X − dom σX]. Шаг 5: решить [{∀X′∀Y. θ(σX DX)} ∪ θP ⊢ θK].

    Что здесь формула и переменная после раскрытия binders. В §3.1 [G], [GX],
    [K] — цели, [DX] — программная формула, а все термы — обычные термы первого порядка
    состояния доказательства. В first-order ориентире проекта
    ([python/fohh/engine.py], [_execute_rule]) раскрытие binders — это
    подстановка СВЕЖИХ ЛОГИЧЕСКИХ ПЕРЕМЕННЫХ [xs = fresh_var(level)] вместо
    имён [X] в [GX] и [DX], а сопоставляются ОБРАЗЫ ПРИ ТЕКУЩЕЙ
    ПОДСТАНОВКЕ: [pattern = _map_formula(premise, s)] и
    [target = _map_formula(goal, s)] — то есть уравнение шага 1 реализуется
    как [σX(θ GX) = θ G] над термами текущего состояния (логические
    переменные, eigen-переменные, константы, пары). Внешние связанные
    переменные раскрываются своими значениями из окружения. Внутренние
    связанные листья [BVar] остаются под своими связывающими операторами:
    кванторы, импликации и вложенные правила обрабатываются формульным matcher.

    Сопоставление с ориентиром. [allocate_fresh] выделяет логические переменные текущего
    уровня (роль [fresh_var(level)] и счётчика состояния); телескопическое
    открытие — роль [_instantiate(premise/conclusion, renaming)];
    нормализация листьев текущим хранилищем — роль [_map_formula(·, s)] с
    той же текущей подстановкой на обеих сторонах; односторонний обход
    [match_closed_goals] — одностороннее сопоставление, связывающее
    только [xs]. Здесь [env] — лексическое окружение замыкания, а поиск
    раскрывает кванторы при спуске. В [RuleMatchingSyntaxFullSpec] доказаны
    общие звуковость и полнота синтаксического сопоставления относительно
    допустимых односторонних runtime-подстановок; минимальность носителя
    считывающей подстановки для целей требует пустого входного хранилища и
    свежести разрешённых имён относительно раскрытой правой цели. Это не
    доказывает полного соответствия операционной семантике. Свойства:

    - [prepare_spec]: [length vs = n] и [NoDup vs] описывают выделение
      ([vs] играет роль [xs]); свежесть относительно хранилища отдельно
      требует [fresh_state] в [allocate_fresh_store_fresh].
      [next_id s' = next_id s + n] и
      [store s' = store s] — состояние сдвинуто ровно на выделение;
      [dom σ ⊆ vs] и формульное равенство доказаны для полного matcher.
    - [prepare_match_image]: СИНТАКСИЧЕСКОЕ уравнение шага 1 на
      нормализованных образах:
      подстановка в нормализованную закрытую посылку даёт запрос, то есть
      [σX(θ GX) = θ G] буквально; считывающая подстановка
      [match_image] читает связи результата ровно на выделенных переменных.
    - [prepare_opened_wf]: открытые [GX] и [DX] корректны на новой границе —
      предпосылка для фаз поиска (шаги 2–5).

    Что настоящий слой НЕ утверждает (честная граница): обоснованность
    декларативного прочтения [G ∧ (∀X. GX ⇒ DX) ⇒ K] относительно
    операционной семантики (в статье доказывается индукцией по отношению
    вывода, см. сноску 7 о неэквивалентности операционного и декларативного
    прочтений), корректность обобщения [Y] и замыкания [∀X′∀Y], а также
    шаги 2 и 5 — это фазы поиска вне фазы подготовки. Соответствие статье
    на уровне ПОЛНОЙ операционной семантики rule здесь не выводится.

    Отличия от промежуточной формализации [sources/verification-var2/Rule.v]
    (исторический вариант, не обязательство): там связываемые имена
    раскрывались свежими переменными, но окружающие связанные листья [B]
    сравнивались ЖЁСТКО синтаксически, а образы выделенных переменных
    обязаны были оставаться термами без листьев [B] (проверка
    [runtime_environment]). Такой вариант отклонял бы корректные по
    первичной дисциплине случаи (коллизия образов окружения; гибкое
    связывание листа), что показано двумя вычислительными контрпримерами
    в [tests/RulePrepareExamples.v]: они документируют отличие дисциплин и не являются контрпримерами
    первичному описанию. *)

(** Утверждения этого модуля касаются успешной подготовки и её явных
    предпосылок; они не заменяют доказательство свойств последующего поиска. *)
