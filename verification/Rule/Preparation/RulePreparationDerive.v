From Stdlib Require Import List Arith Lia Setoid.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleInstantiation Rule.Preparation.RulePreparation
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module M := Matching.
Module MS := MatchingSoundness.
Module RP := RulePreparation.
Module FI := RuleMatchingSyntaxFullInvariant.

(** * Подготовка производной программной формулы после промежуточного ответа

    Этот слой реализует проектный вариант фаз 3–5 операционной интерпретации
    конструкции rule по первичному описанию: Dietzen и Pfenning, «A Declarative
    Alternative to assert in Logic Programming» (ILPS 1991), §3.1
    ([sources/ilps91.pdf]). После того как фаза сопоставления
    ([RulePreparation.prepare]) нашла [σX] и поиск решил запрос [G] с ответом
    [θ] (промежуточное состояние [s_mid] с хранилищем [θ]), статья задаёт:

    - [Y = free(θG) − free(θP)] — свободные переменные образа цели без
      свободных переменных образа программы (шаг 3 статьи);
    - [X′ = X − dom σX] — несвязанные сопоставлением выделенные переменные
      (шаг 4 статьи);
    - производная программная формула [θσX DX] с закрытием [∀X′∀Y] —
      добавляется к программе на время продолжения [K] (шаг 5 статьи).

    В реализации список закрытия равен [nodup (general ++ remain)],
    где [general] — проектный вариант [Y], а [remain] соответствует [X′].
    Голова полученного списка даёт внешний квантор. Если списки не
    пересекаются, это порядок [∀general.∀remain], то есть [∀Y∀X′]
    для соответствующих множеств имён. При пересечении [nodup] оставляет
    каждое имя лишь один раз; точный порядок задаётся полученным списком,
    а не двумя независимо закрываемыми блоками.

    Исключение захваченных переменных. Проектное исполняемое описание
    ([python/README.md], «Локальное forward-правило rule») уточняет шаг 3
    консервативным вычитанием свободных переменных образа локальной
    forward-формулы [L = ∀X. GX ⇒ DX] с сохранением связанных [X]:
    [general = free(θG) − free(θP) − free(θL)]. Это уточнение проекта,
    а не статьи (в §3.1 вычитается только [free(θP)]): оно даёт менее
    общие следствия для произвольного [rule], но не требует доказывать
    саму [L] и не меняет HM-пример. Здесь оно воспроизведено и в
    документации прямо обозначено как проектное.

    Что считается переменной после раскрытия binders — по первичному
    описанию и Python-ориентиру ([python/fohh/engine.py], [_execute_rule]):
    формулы над first-order термами текущего состояния (логические
    переменные, eigen-переменные, константы, пары); списки свободных имён
    вычисляются по образам при [θ], а выделенные [X] сохраняются связанными
    при вычислении [free(θL)]. Составление подстановок: [σX] (хранилище
    сопоставления) применяется к заключению первым, затем нормализация
    текущим хранилищем [θ]. Одно лишь непересечение областей не гарантирует
    совпадения этого порядка с одновременной подстановкой. Закрытие [∀]
    выполняется типизированными
    связанными именами ([RF.DForall]) и заведомо без захвата: слой
    связывает новое имя [None], а прежние имена сдвигаются под [Some]. *)

(** ** Равномерный обход формул с заменой листьев

    Закрытие добавляет вокруг программной формулы один слой [option] (имя нового
    [DForall]) и заменяет вхождения закрываемой логической переменной
    именем этого слоя. Обход — равномерный по типам имен, как
    [RuleGuard.guard_rename_goal]: под каждым квантором отображение имён
    поднимается через [Some], под телескопом [GRule] — через [binders_map].
    Дополнительный лист-обработчик заменяет [LVar x] именем нового слоя;
    он одинаков при любом типе имён, поэтому подъёма не требует.
    Типизированные связанные имена делают захват невозможным: новое имя
    [None] не совпадает со сдвинутыми прежними именами [Some b]. *)

(** Поднятие отображения имён под один квантор. *)
Definition lift_name_map {B C} (f : B -> C) : option B -> option C :=
  fun x => match x with None => None | Some b => Some (f b) end.

(** Поднятие отображения имён через [n] слоёв телескопа. *)
Fixpoint binders_map {B C} (n : nat) (f : B -> C)
    : RF.binders n B -> RF.binders n C :=
  match n with
  | O => f
  | S n' => fun x => match x with
                     | None => None
                     | Some b => Some (binders_map n' f b)
                     end
  end.

(** Выбирает [None] на внешнем слое непустого телескопа и в ядре
    пустого телескопа. Это вспомогательное имя для операции [peel]. *)
Definition fresh_nameD {B} (n : nat) : RF.binders n (option B) :=
  match n with
  | O => None
  | S n' => None
  end.

(** Имя маркера нового связанного слоя на глубине [k]: [k] слоёв
    [Some] поверх [None]. На глубине [k] ближайшие [k] связанных
    имён занимают значения [Some^j None] при [j < k], поэтому маркер
    [Some^k None] свободен от коллизий в кванторных рамках; под
    телескопом [GRule] глубина композируется с телескопом. *)
Fixpoint markerN {B} (k : nat) : RF.binders k (option B) :=
  match k with
  | O => None
  | S k' => Some (markerN k')
  end.

(** Структурное отображение
    [option (binders n B) -> binders n (option B)]: при [n = 0] оно
    тождественно; при [n = S n'] отправляет [None] в [None], а
    [Some b'] — в [Some (swapRep n' b')]. *)
Fixpoint swapRep {B} (n : nat) : option (RF.binders n B) -> RF.binders n (option B) :=
  match n with
  | O => fun b => b
  | S n' => fun b => match b with
                     | None => None
                     | Some b' => Some (swapRep n' b')
                     end
  end.

(** Сдвиг прежних имён на один новый внешний связанный слой. Под
    обычным слоем [option]: [None] (имя ближайшего связанного слоя)
    сохраняется, [Some b] поднимается в [Some (sh b)]. Под телескопом
    из [n] слоёв: слои телескопа сохраняются, к ядру применяется [sh];
    результат — с внешним слоем [option] (перестановка скобок
    выполняется переименованием [swapRep]). *)
Definition shLift {B} (sh : B -> option B) : option B -> option (option B) :=
  fun o => match o with
           | None => None
           | Some b => Some (sh b)
           end.

(** Сдвиг под телескопом в представлении с внешним слоем [option]. *)
Fixpoint shTele {B} (n : nat) (sh : B -> option B)
    : RF.binders n B -> option (RF.binders n B) :=
  match n with
  | O => sh
  | S n' => fun b => match b with
                     | None => None
                     | Some b' => Some (shTele n' sh b')
                     end
  end.

(** Поток маркеров: на каждой глубине [k] — имя нового связанного
    слоя [binders k (option B)] (значение [Some^k None]). Подъём через
    квантор: [ms ↦ fun k => Some (ms k)]; через телескоп [n] слоёв:
    [ms ↦ fun k => iterSome k (teleSome n (ms O))], где телескопные
    слои маркера лежат ближе к ядру, чем слои глубины. *)
Definition mstream (B : Type) := forall k : nat, RF.binders k (option B).

(** Поднимает поток маркеров под один квантор. *)
Definition ms_lift {B} (ms : mstream B) : mstream (option B) :=
  fun k => binders_map k (fun o : option B => Some o) (ms k).

(** Помещает значение за [k] слоёв [Some]. *)
Fixpoint iterSome {B} (k : nat) (x : option B) : RF.binders k (option B) :=
  match k with
  | O => x
  | S k' => Some (iterSome k' x)
  end.

(** Помещение телескопного маркера (значение [option (binders n B)])
    на ядро [k] слоёв глубины: [k] слоёв поверх [n] телескопных. *)
Fixpoint iterTele {B} (k : nat) {n : nat}
    : option (RF.binders n B) -> RF.binders k (option (RF.binders n B)) :=
  match k with
  | O => fun x => x
  | S k' => fun x => Some (iterTele k' x)
  end.

(** Маркер у ядра телескопа из [n] слоёв: [n] слоёв [Some] поверх
    данного значения ядра, сразу в типе [option (binders n B)]. *)
Fixpoint teleOpt {B} (n : nat) (x : option B) : option (RF.binders n B) :=
  match n with
  | O => x
  | S n' => Some (teleOpt n' x)
  end.

(** Подъём потока через телескоп из [n] слоёв: маркер на глубине [k]
    под телескопом — [k] слоёв глубины, затем [n] телескопных слоёв,
    затем ядро [ms O]. *)
Definition ms_tele {B} (n : nat) (ms : mstream B) : mstream (RF.binders n B) :=
  fun k => iterTele k (teleOpt n (ms O)).

(** Термовый обход закрытия: [LVar x] заменяется маркером текущей
    глубины [ms O]; прежние имена сдвигаются отображением [sh]
    (сохранение внутренних связанных имён, подъём свободных). Тип
    имён — произвольный [B] (обход индекс-общий, без переносов
    типов). *)
Fixpoint closeTerm {B} (x : variable) (sh : B -> option B)
    (ms : mstream B) (t : term B) : term (option B) :=
  match t with
  | LVar y => if variable_eq_dec y x then BVar (ms O) else LVar y
  | EVar y => EVar y
  | BVar b => BVar (sh b)
  | Cst c => Cst c
  | Con a b => Con (closeTerm x sh ms a) (closeTerm x sh ms b)
  end.

(** Обход целей закрытия: под кванторами поток поднимается [ms_lift];
    под телескопом [GRule] посылка и заключение обходятся потоком
    [ms_tele n ms], дающим маркер у ядра телескопа, а перенос нового
    слоя [option] с позиции сразу за телескопом на его ядро выполняет
    вычислимое переименование [swapB n] через общий [rename_open]
    (отображение нигде не [None], дефолт не используется). *)
Fixpoint closeGen {B} (x : variable) (sh : B -> option B)
    (ms : mstream B) (g : RF.goal B) : RF.goal (option B) :=
  (match g in RF.goal B0
   return (B0 -> option B0) * mstream B0 -> RF.goal (option B0) with
  | RF.GAtom p t => fun sm => RF.GAtom p (closeTerm x (fst sm) (snd sm) t)
  | RF.GEq a b => fun sm =>
      RF.GEq (closeTerm x (fst sm) (snd sm) a)
        (closeTerm x (fst sm) (snd sm) b)
  | RF.GTrue => fun _ => RF.GTrue
  | RF.GFalse => fun _ => RF.GFalse
  | RF.GAnd a b => fun sm => RF.GAnd (closeGen x (fst sm) (snd sm) a)
      (closeGen x (fst sm) (snd sm) b)
  | RF.GOr a b => fun sm => RF.GOr (closeGen x (fst sm) (snd sm) a)
      (closeGen x (fst sm) (snd sm) b)
  | RF.GExists a => fun sm =>
      RF.GExists (closeGen x (shLift (fst sm)) (ms_lift (snd sm)) a)
  | RF.GForall a => fun sm =>
      RF.GForall (closeGen x (shLift (fst sm)) (ms_lift (snd sm)) a)
  | RF.GImplies d a => fun sm =>
      RF.GImplies (closeCen x (fst sm) (snd sm) d)
        (closeGen x (fst sm) (snd sm) a)
  | RF.GRule q n a d k0 => fun sm =>
      RF.GRule (closeGen x (fst sm) (snd sm) q) n
        (RI.rename_open_goal (fun b => Some (swapRep n b)) (Cst 0)
          (closeGen x (shTele n (fst sm)) (ms_tele n (snd sm)) a))
        (RI.rename_open_clause (fun b => Some (swapRep n b)) (Cst 0)
          (closeCen x (shTele n (fst sm)) (ms_tele n (snd sm)) d))
        (closeGen x (fst sm) (snd sm) k0)
  end) (sh, ms)
(** Обход программных формул взаимен с обходом целей. *)
with closeCen {B} (x : variable) (sh : B -> option B)
    (ms : mstream B) (d : RF.clause B) : RF.clause (option B) :=
  (match d in RF.clause B0
   return (B0 -> option B0) * mstream B0 -> RF.clause (option B0) with
  | RF.DAtom p t => fun sm => RF.DAtom p (closeTerm x (fst sm) (snd sm) t)
  | RF.DImplies g p t => fun sm =>
      RF.DImplies (closeGen x (fst sm) (snd sm) g) p
        (closeTerm x (fst sm) (snd sm) t)
  | RF.DForall d => fun sm =>
      RF.DForall (closeCen x (shLift (fst sm)) (ms_lift (snd sm)) d)
  | RF.DAnd d e => fun sm => RF.DAnd (closeCen x (fst sm) (snd sm) d)
      (closeCen x (fst sm) (snd sm) e)
  end) (sh, ms).

(** Корневой поток выбирает маркер нового слоя на каждой глубине. *)
Definition ms_root {B} : mstream B := fun k => markerN k.

(** Обратный перенос: снятие слоёв телескопа до ядра с возвратом
    [option]: значение [Some^n None] (маркер) даёт [None], прочие
    имена — с восстановленными слоями. Вычислимо по [n]. *)
Fixpoint peelToOption {B} (n : nat) : RF.binders n (option B) -> option (RF.binders n B) :=
  match n with
  | O => fun b => b
  | S n' => fun b => match b with
                     | None => Some None
                     | Some b' => match peelToOption n' b' with
                                  | None => None
                                  | Some c => Some (Some c)
                                  end
                     end
  end.

(** Детектор распознаёт маркер; индукция снимает слои [Some]. *)
Lemma peelToOption_marker : forall n B, peelToOption n (@markerN B n) = None.
Proof.
  induction n as [|n IHn]; intros B; simpl.
  - reflexivity.
  - rewrite IHn. reflexivity.
Qed.

(** Детектор восстанавливает прежнее имя, сдвинутое под новый слой.
    Доказательство разбирает слои телескопа индукцией. *)
Lemma peelToOption_some : forall n B (b : RF.binders n B),
  peelToOption n (binders_map n (@Some B) b) = Some b.
Proof.
  induction n as [|n IHn]; intros B b; simpl.
  - reflexivity.
  - destruct b as [b'|]; simpl.
    + rewrite (IHn B b'). reflexivity.
    + reflexivity.
Qed.

(** ** Прямая подстановка маркера (открытие закрытия)

    Открытие тела единичного закрытия — структурная подстановка,
    равномерная на всех глубинах: на глубине [k] маркер [Some^k None]
    (новый связанный слой) заменяется на [lift_runtime v], прежние
    свободные имена теряют один слой [Some], внутренние связанные
    имена сохраняются. Это в точности общий [rename_open] с
    детектором [peelToOption k]: [None] детектора включает дефолт
    [v], [Some c] возвращает прежнее имя; под кванторами и
    телескопами действуют доказанные подъёмы [lift_pmap] и
    [binders_pmap]. На глубине [0] это convertible с [RI.open_clause]
    ([peelToOption 0] — тождество). *)
Definition subst0Gen {B} (k : nat) (v : runtime_term)
    (g : RF.goal (RF.binders k (option B))) : RF.goal (RF.binders k B) :=
  RI.rename_open_goal (peelToOption k) v g.

(** Тот же детектор открывает программную формулу на глубине [k]. *)
Definition subst0Cen {B} (k : nat) (v : runtime_term)
    (d : RF.clause (RF.binders k (option B))) : RF.clause (RF.binders k B) :=
  RI.rename_open_clause (peelToOption k) v d.

(** На нулевой глубине детектор вычисляется в единичное открытие. *)
Lemma subst0Cen_O : forall B (v : runtime_term) (d : RF.clause (option B)),
  subst0Cen O v d = RI.open_clause v d.
Proof.
  intros B v d. reflexivity.
Qed.

(** Перенос слоя [option] с ядра [k]-телескопа на ядро [n]-телескопа:
    телескопные [None] (связанные имена [GRule]) сохраняются, маркер
    на ядре [k] даёт [None]. Используется в фузии для вложенных
    телескопов. *)
Fixpoint unswapN {B} (n k : nat)
    : RF.binders n (RF.binders k (option B)) -> option (RF.binders n (RF.binders k B)) :=
  match n with
  | O => fun b => peelToOption k b
  | S n' => fun b => match b with
                     | None => Some None
                     | Some b' => match unswapN n' k b' with
                                  | None => None
                                  | Some c => Some (Some c)
                                  end
                     end
  end.

(** Закрытие одной логической переменной: обход [closeCen] с корневым
    носителем (сдвиг [Some], маркер [None]) заменяет вхождения [x]
    именем нового слоя, сдвигая прежние свободные имена; результат —
    тело [DForall]. Маркер глубины [k] равен [Some^k None] и не
    пересекается ни с одним прежним связанным именем, поэтому захват
    исключён. *)
Definition close_body {B} (x : variable) (d : RF.clause B)
    : RF.clause (option B) :=
  closeCen x (@Some B) ms_root d.

(** Закрытие списка переменных: голова списка получает внешний квантор,
    как в ориентире ([quantified[0]] — внешний в [close] Python-версии
    и в [close_vars] промежуточной формализации). *)
Definition close_many {B} (qs : list variable) (d : RF.clause B)
    : RF.clause B :=
  fold_right (fun x acc => RF.DForall (close_body x acc)) d qs.

(** Окружение для телескопа [binders n B]: чистое имя слоя получает
    безвредную константу (слой связан самим [GRule]), а имя с полезной
    нагрузкой [b : B] — значение [env b]: свободные внешние связанные
    имена сохраняют свои лексические значения и не заменяются фиктивной
    константой. *)
Fixpoint env_binders {B} (n : nat) (env : environment B)
    : environment (RF.binders n B) :=
  match n with
  | O => env
  | S n' => fun x => match x with
                     | None => Cst 0
                     | Some y => env_binders n' env y
                     end
  end.

(** ** Списки свободных логических переменных образов

    После раскрытия binders формулы над first-order термами состояния;
    списки свободных логических переменных вычисляются по образам при [θ] ([free(θG)],
    [free(θL)] шагов 3 и 3-проект). Обход складывает два прохода
    ориентира ([_map_formula(·, s)] и [_free(·, θ)] в
    [python/fohh/formula.py]): лист [LVar x] даёт список переменных нормальной
    формы [θ(x)], лист [BVar b] — список переменных образа лексического
    значения [env b], также нормализованного по [θ];
    под встречными кванторами окружение продолжается безвредной
    константой (связанные имена свободных переменных не дают), а имена
    телескопов вложенных [GRule] связаны этими телескопами и дают пустой
    вклад. Вложенные программные формулы и вложенные [GRule]
    учитываются целиком, как в [_free]. Списки могут содержать повторы
    и соединяются конкатенацией; проверка принадлежности не
    зависит от кратности. *)
(** Термовый лист: связанное имя даёт список переменных образа значения,
    логическая переменная — список переменных своей нормальной формы по [θ]. Обход
    самостоятелен (термы не содержат формул). *)
Fixpoint term_free_norm (s : StoreImpl.t) (S : store_normalizes s)
    {B} (env : environment B) (t : term B) {struct t} : list variable :=
  match t with
  | LVar x => term_logical_support (normal_form s S (LVar x))
  | EVar _ => []
  | BVar b => term_logical_support (normal_form s S (env b))
  | Cst _ => []
  | Con a b => term_free_norm s S env a ++ term_free_norm s S env b
  end.

(** Список переменных образа цели после нормализации учитывает окружение и все подформулы,
    скрывая связанные имена под кванторами и телескопами. *)
Fixpoint goal_free_norm (s : StoreImpl.t) (S : store_normalizes s)
    {B} (env : environment B) (g : RF.goal B) {struct g} : list variable :=
  (match g in RF.goal B0
   return environment B0 -> list variable with
  | RF.GAtom _ t => fun e => term_free_norm s S e t
  | RF.GEq a b => fun e =>
      term_free_norm s S e a ++ term_free_norm s S e b
  | RF.GTrue | RF.GFalse => fun _ => []
  | RF.GAnd a b | RF.GOr a b => fun e =>
      goal_free_norm s S e a ++ goal_free_norm s S e b
  | RF.GExists a | RF.GForall a => fun e =>
      goal_free_norm s S
        (fun x => match x with None => Cst 0 | Some b => e b end) a
  | RF.GImplies d a => fun e =>
      clause_free_norm s S e d ++ goal_free_norm s S e a
  | RF.GRule q n a d k => fun e =>
      goal_free_norm s S e q ++
      goal_free_norm s S (env_binders n e) a ++
      clause_free_norm s S (env_binders n e) d ++
      goal_free_norm s S e k
  end) env
(** Программные формулы обходятся взаимно с целями. *)
with clause_free_norm (s : StoreImpl.t) (S : store_normalizes s)
    {B} (env : environment B) (d : RF.clause B) {struct d} : list variable :=
  (match d in RF.clause B0
   return environment B0 -> list variable with
  | RF.DAtom _ t => fun e => term_free_norm s S e t
  | RF.DImplies g _ t => fun e =>
      goal_free_norm s S e g ++ term_free_norm s S e t
  | RF.DForall d => fun e =>
      clause_free_norm s S
        (fun x => match x with None => Cst 0 | Some b => e b end) d
  | RF.DAnd d e => fun e0 =>
      clause_free_norm s S e0 d ++ clause_free_norm s S e0 e
  end) env.

(** Вычитание списков по разрешимому равенству: результат — элементы
    первого списка, не входящие во второй; их порядок и повторы сохраняются. *)
Definition list_minus (xs ys : list variable) : list variable :=
  filter (fun x => if in_dec variable_eq_dec x ys then false else true) xs.

(** Применение подстановки образов сопоставления к заключению: каждый
    лист [LVar x] заменяется образом [sigma x] (свободные переменные
    сохраняются). Это первый шаг составления [{σX, θ}]. *)
Fixpoint sigma_subst_goal {B} (sigma : variable -> runtime_term)
    (g : RF.goal B) : RF.goal B :=
  match g with
  | RF.GAtom p t => RF.GAtom p (solution_term sigma t)
  | RF.GEq a b => RF.GEq (solution_term sigma a) (solution_term sigma b)
  | RF.GTrue => RF.GTrue
  | RF.GFalse => RF.GFalse
  | RF.GAnd a b => RF.GAnd (sigma_subst_goal sigma a) (sigma_subst_goal sigma b)
  | RF.GOr a b => RF.GOr (sigma_subst_goal sigma a) (sigma_subst_goal sigma b)
  | RF.GExists a => RF.GExists (sigma_subst_goal sigma a)
  | RF.GForall a => RF.GForall (sigma_subst_goal sigma a)
  | RF.GImplies d a =>
      RF.GImplies (sigma_subst_clause sigma d) (sigma_subst_goal sigma a)
  | RF.GRule q n a d k =>
      RF.GRule (sigma_subst_goal sigma q) n (sigma_subst_goal sigma a)
        (sigma_subst_clause sigma d) (sigma_subst_goal sigma k)
  end
(** Тот же обход подставляет образы в программную формулу. *)
with sigma_subst_clause {B} (sigma : variable -> runtime_term)
    (d : RF.clause B) : RF.clause B :=
  match d with
  | RF.DAtom p t => RF.DAtom p (solution_term sigma t)
  | RF.DImplies g p t =>
      RF.DImplies (sigma_subst_goal sigma g) p (solution_term sigma t)
  | RF.DForall d => RF.DForall (sigma_subst_clause sigma d)
  | RF.DAnd d e =>
      RF.DAnd (sigma_subst_clause sigma d) (sigma_subst_clause sigma e)
  end.

(** ** Производная программная формула

    [derive] по промежуточному состоянию [s_mid] (хранилище [θ]) и
    результатам фазы сопоставления [vs], [sigma] (и исходным открытым
    заключению [d']) вычисляет закрытие нормализованной производной:

    - [free(θG)] — список переменных нормализованного инстанцированного запроса;
    - [captured] — список переменных нормализованных образов открытых посылки и
      заключения без выделенных [vs] (проектное уточнение шага 3);
    - [general] — [(free(θG) − free(θP)) − captured] по [prog_support]
      — списку переменных образа программы [P], предъявляемому вызывающим кодом;
    - [remain] — [X′ = X − dom σX]: выделенные, не связанные сопоставлением;
    - [quantified] — [nodup (general ++ remain)];
    - производная программная формула: нормализация [θ] от [sigma_subst σX d'];
    - закрытие [∀] по [quantified] типизированными связанными именами.

    Голова [quantified] становится внешним квантором. При непересечении
    [general] и [remain] это закрытие сначала по [general], затем по
    [remain]; при пересечении общие имена после [nodup] встречаются лишь
    один раз, и порядок определяется полученным списком.

    Функция тотальна: все шаги вычислимы, нормализация — по предъявленному
    [store_normalizes]. *)
Definition derive {B} (s_mid : state)
    (S_mid : store_normalizes (store s_mid)) (env : environment B)
    (q : RF.goal B) (a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (sigma : StoreImpl.t)
    (prog_support : list variable) : RF.clause B :=
  let theta_g := goal_free_norm (store s_mid) S_mid env q in
  let captured := list_minus
    (goal_free_norm (store s_mid) S_mid env a' ++
     clause_free_norm (store s_mid) S_mid env d') vs in
  let general := list_minus (list_minus theta_g prog_support) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  let sigma_x := fun x => match StoreImpl.lookup x sigma with
                          | Some t => t | None => LVar x end in
  let derived := RP.norm_clause (store s_mid) S_mid
    (sigma_subst_clause sigma_x d') in
  close_many quantified derived
.

(** ** Свойства вычисления производной программной формулы *)

(** Характеристика вычитания списков: элемент результата лежит в первом
    списке и не лежит во втором. Раскрываем [filter] и разбор [in_dec]. *)
Lemma list_minus_spec : forall x xs ys,
  In x (list_minus xs ys) <-> In x xs /\ ~ In x ys.
Proof.
  intros x xs ys. unfold list_minus.
  rewrite filter_In. destruct (in_dec variable_eq_dec x ys) as [X|X];
    intuition congruence.
Qed.

(** Все переменные из остаточного списка [remain] — выделенные переменные
    [vs], не связанные сопоставлением [sigma] (шаг 4: [X′ = X − dom σX]). *)
Lemma derive_remain_spec : forall (vs : list variable) (sigma : StoreImpl.t) x,
  In x (filter (fun y => match StoreImpl.lookup y sigma with
                         | None => true | Some _ => false end) vs) ->
  In x vs /\ StoreImpl.lookup x sigma = None.
Proof.
  intros vs sigma x H. rewrite filter_In in H. destruct H as [X L].
  split; [exact X|]. destruct (StoreImpl.lookup x sigma) as [t|]; auto.
  discriminate.
Qed.

(** Структура результата [derive]: производная программная формула есть закрытие
    [∀] по списку [quantified], каждый элемент которого — либо обобщаемая
    переменная [general] (свободна в образе цели, не связана программой
    и не захвачена), либо несвязанная сопоставлением выделенная переменная
    [remain]; список без повторов. Это прямая расшифровка определения. *)
Lemma derive_structure : forall B (s_mid : state)
    (S_mid : store_normalizes (store s_mid)) (env : environment B)
    (q a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (sigma : StoreImpl.t) (prog_support : list variable),
  let theta_g := goal_free_norm (store s_mid) S_mid env q in
  let captured := list_minus
    (goal_free_norm (store s_mid) S_mid env a' ++
     clause_free_norm (store s_mid) S_mid env d') vs in
  let general := list_minus (list_minus theta_g prog_support) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  let sigma_x := fun x => match StoreImpl.lookup x sigma with
                          | Some t => t | None => LVar x end in
  let derived := RP.norm_clause (store s_mid) S_mid
    (sigma_subst_clause sigma_x d') in
  derive s_mid S_mid env q a' d' vs sigma prog_support =
    close_many quantified derived /\
  (forall x, In x quantified -> In x general \/ In x remain) /\
  NoDup quantified.
Proof.
  intros B s_mid S_mid env q a' d' vs sigma prog_support
    theta_g captured general remain quantified sigma_x derived.
  split; [reflexivity|]. split.
  - intros x X. apply nodup_In in X. apply in_app_or in X. auto.
  - apply NoDup_nodup.
Qed.

(** ** Достаточные свойства сопоставления для wf производной программной формулы

    Обязательство [RuleSearchInvariants.derive_clause_wf_obligation]
    квантифицирует произвольное [rr_match_store]: без гипотезы на
    образы [σ] оно ложно. Контрпример (проверен вычислением):
    граница [1], пустое нормализуемое охваченное хранилище,
    заключение [DAtom 0 (LVar (0,0))] (корректно на границе 1),
    [σ] ставит [(0,0) ↦ LVar (100,0)], [vs = []] — [derive_ctx]
    вычисляется в [DAtom 0 (LVar (100,0))], и [clause_wf 1 0] ложно.
    Достаточная для [derive_wf] гарантия — wf-инвариант
    хранилища образов ниже. Свежесть [vs] для [clause_wf] не требуется:
    закрываемые переменные связываются маркером и не проходят проверку
    идентификаторов. *)

(** Wf-инвариант хранилища: каждая видимая связь корректна на
    заданных границе и уровне. Ровно это условие образов [σ]
    отсутствует в формулировке обязательства. *)
Definition store_wf_invariant (bound level : nat) (s : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x s = Some t ->
              PureFormulas.runtime_wf bound level t.

(** Пустое хранилище удовлетворяет инварианту тривиально. *)
Lemma store_wf_invariant_empty : forall bound level,
  store_wf_invariant bound level StoreImpl.empty.
Proof.
  intros bound level x t L. rewrite StoreImpl.lookup_empty in L.
  discriminate.
Qed.

(** Сопоставление сохраняет wf-инвариант: каждая новая связь выхода
    есть либо наследованная связь входа, либо сам субъект [b] (при
    связывании листа-переменной), либо его часть (рекурсия [Con]); при
    корректном субъекте и корректном входе выход корректен. Доказательство
    зеркалит рекурсию [match_term] по образцу. *)
Lemma match_term_preserves_wf : forall bindable (a b : runtime_term)
    (s out : StoreImpl.t) n level,
  M.match_term bindable a b s = Some out ->
  PureFormulas.runtime_wf n level b ->
  store_wf_invariant n level s ->
  store_wf_invariant n level out.
Proof.
  induction a as [x|x|z|c|a1 IH1 a2 IH2]; intros b s out n level M Wb Ws;
    cbn [M.match_term] in M; try discriminate.
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c0|] eqn:E.
      * destruct (runtime_term_eq_dec c0 b) as [Ecb|Ecb]; try discriminate.
        subst c0. inversion M; subst. exact Ws.
      * inversion M; subst out; clear M.
        intros y t Ly. destruct (variable_eq_dec y x) as [->|N].
        -- rewrite StoreImpl.lookup_set_eq in Ly.
           inversion Ly; subst t. exact Wb.
        -- rewrite (StoreImpl.lookup_set_neq y x b s N) in Ly.
           exact (Ws y t Ly).
    + destruct (runtime_term_eq_dec (LVar x) b) as [E|E]; try discriminate.
      inversion M; subst. exact Ws.
  - destruct (runtime_term_eq_dec (EVar x) b) as [E|E]; try discriminate.
    inversion M; subst. exact Ws.
  - destruct z.
  - destruct (runtime_term_eq_dec (Cst c) b) as [E|E]; try discriminate.
    inversion M; subst. exact Ws.
  - destruct b as [x'|x'|z'|c'|b1 b2]; try discriminate.
    destruct (M.match_term bindable a1 b1 s) as [s'|] eqn:E1; try discriminate.
    destruct Wb as [Wb1 [Ws1 Ws2]].
    apply (IH2 b2 s').
    + exact M.
    + split.
      * intros i Hi. apply Wb1. apply in_or_app. right. exact Hi.
      * exact Ws2.
    + apply (IH1 b1 s).
      * exact E1.
      * split.
        -- intros i Hi. apply Wb1. apply in_or_app. left. exact Hi.
        -- exact Ws1.
      * exact Ws.
Qed.

(** Корректность листьев дерева целей: все его термы-атомы и обе
    стороны равенств корректны на заданных границе и уровне. *)
Fixpoint tree_wf_leaves (n l : nat) (y : RP.goal_tree Empty_set) : Prop :=
  match y with
  | RP.GTAtom _ t => PureFormulas.runtime_wf n l t
  | RP.GTEq a b => PureFormulas.runtime_wf n l a /\
                     PureFormulas.runtime_wf n l b
  | RP.GTTrue => True
  | RP.GTFalse => True
  | RP.GTAnd y1 y2 => tree_wf_leaves n l y1 /\ tree_wf_leaves n l y2
  | RP.GTOr y1 y2 => tree_wf_leaves n l y1 /\ tree_wf_leaves n l y2
  end.

(** Деревное сопоставление сохраняет wf-инвариант: на атомах и
    равенствах — по лемме для термов, на ветвях — по гипотезе индукции
    с корректными листьями противного дерева. *)
Lemma match_tree_preserves_wf : forall bindable (x y : RP.goal_tree Empty_set)
    (s out : StoreImpl.t) n level,
  RP.match_tree bindable x y s = Some out ->
  tree_wf_leaves n level y ->
  store_wf_invariant n level s ->
  store_wf_invariant n level out.
Proof.
  induction x as [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s out n level M Wy Ws; cbn [RP.match_tree] in M;
    destruct y; cbn [RP.match_tree] in M; try discriminate;
    try (destruct (Nat.eq_dec p _); try discriminate; cbn in M;
         apply (match_term_preserves_wf _ _ _ _ _ _ _ M); [exact Wy | exact Ws]);
    try (inversion M; subst; exact Ws);
    try destruct (M.match_term _ _ _ _) as [s'|] eqn:E1 in M;
    try destruct (RP.match_tree _ _ _ _) as [s'|] eqn:E1 in M;
    try discriminate;
    try (destruct Wy as [Wb1 Wb2];
         apply (match_term_preserves_wf _ _ _ _ _ _ _ M);
         [exact Wb2 |
          apply (match_term_preserves_wf _ _ _ _ _ _ _ E1);
          [exact Wb1 | exact Ws]]);
    try (destruct Wy as [Wy1 Wy2];
         apply (IH2 y2 s' out n level M Wy2);
         apply (IH1 y1 s s' n level E1 Wy1); exact Ws).
Qed.

(** ** Фузия закрытия и подстановки маркера

    Открытие закрытия есть [rename_open] с детектором [det], а закрытие
    — обход с носителями (сдвиг [sh], маркер [ms]). При инвариантах
    [det (sh b) = Some b] (сдвиг отменяется детектором) и [det (ms O) =
    None] (маркер детектируется) открытие закрытия в точности
    подставляет значение вместо связанной переменной. Подъёмы носителей
    сохраняют инварианты, поэтому индукция идёт по формуле с
    произвольными носителями — без переносов типов. *)

(** Подъём инварианта сдвига через квантор: [lift_pmap det] отменяет
    [shLift sh]. *)
Lemma shLift_pmap : forall B (det : option B -> option B)
    (sh : B -> option B),
  (forall b, det (sh b) = Some b) ->
  forall ob, RI.lift_pmap det (shLift sh ob) = Some ob.
Proof.
  intros B det sh H [b|]; simpl.
  - rewrite (H b). reflexivity.
  - reflexivity.
Qed.

(** Подъём инварианта маркера через квантор. *)
Lemma ms_lift_pmap : forall B (det : option B -> option B)
    (ms : mstream B),
  det (ms O) = None ->
  RI.lift_pmap det (ms_lift ms O) = None.
Proof.
  intros B det ms H. unfold ms_lift. simpl. rewrite H. reflexivity.
Qed.

(** Сдвиг под телескопом после реассоциации [swapRep] отменяется
    [binders_pmap n det]: телескопные связанные имена сохраняются,
    свободное ядро возвращается. *)
Lemma shTele_swapRep_pmap : forall n B (det : option B -> option B)
    (sh : B -> option B),
  (forall c, det (sh c) = Some c) ->
  forall b : RF.binders n B,
    RI.binders_pmap n det (swapRep n (shTele n sh b)) = Some b.
Proof.
  induction n as [|n IHn]; intros B det sh H b; simpl.
  - apply H.
  - destruct b as [b'|]; simpl.
    + rewrite IHn; auto.
    + reflexivity.
Qed.

(** Маркер у ядра телескопа после реассоциации детектируется
    [binders_pmap n det]: ядро [ms O] даёт [None], распространяясь
    наружу. *)
Lemma teleOpt_swapRep_pmap : forall n B (det : option B -> option B)
    (x : option B),
  det x = None ->
  RI.binders_pmap n det (swapRep n (teleOpt n x)) = None.
Proof.
  induction n as [|n IHn]; intros B det x H; simpl.
  - exact H.
  - rewrite IHn; auto.
Qed.



(** Вложение корректного runtime-терма сохраняет корректность терма
    формулы. Индукция разбирает листья и распределяет границу по паре. *)
Lemma lift_runtime_wf : forall n l B (u : runtime_term),
  PureFormulas.runtime_wf n l u ->
  PureFormulas.formula_term_wf n l (@lift_runtime B u).
Proof.
  intros n0 l0 B0 u; revert n0 l0 B0;
    induction u as [x|x|b|c|a IHa b IHb]; intros n l B [Hb Hs]; simpl in *.
  - split; [apply (Hb (fst x)); simpl; auto | exact Hs].
  - split; [apply (Hb (fst x)); simpl; auto | exact Hs].
  - destruct b.
  - exact I.
  - destruct Hs as [Hs1 Hs2].
    destruct (proj1 (ids_below_pair _ _ _) Hb) as [Hb1 Hb2].
    split.
    + apply IHa. split; auto.
    + apply IHb. split; auto.
Qed.

(** Подстановка [solution_term] сохраняет корректность терма, если
    каждый образ корректен, когда сама переменная корректна
    (свободные переменные — по корректности исходного листа). *)
Lemma solution_term_wf : forall n l (sig : variable -> runtime_term),
  (forall y, PureFormulas.formula_term_wf n l (@LVar Empty_set y) ->
             PureFormulas.runtime_wf n l (sig y)) ->
  forall B (t : term B),
    PureFormulas.formula_term_wf n l t ->
    PureFormulas.formula_term_wf n l (Terms.solution_term sig t).
Proof.
  intros n l sig Hsig B t.
  induction t; intros W; simpl in *;
    try (exact W); try (exact I);
    try (apply lift_runtime_wf; apply Hsig; exact W);
    try (destruct W as [Wa Wb]; split; auto).
Qed.

(** Подстановка образов сопоставления сохраняет корректность целей и
    программных формул. *)
Theorem sigma_subst_wf :
  (forall B (g : RF.goal B), forall n l (sig : variable -> runtime_term),
    (forall y, PureFormulas.formula_term_wf n l (@LVar Empty_set y) ->
               PureFormulas.runtime_wf n l (sig y)) ->
    RF.goal_wf n l g -> RF.goal_wf n l (sigma_subst_goal sig g)) /\
  (forall B (d : RF.clause B), forall n l (sig : variable -> runtime_term),
    (forall y, PureFormulas.formula_term_wf n l (@LVar Empty_set y) ->
               PureFormulas.runtime_wf n l (sig y)) ->
    RF.clause_wf n l d -> RF.clause_wf n l (sigma_subst_clause sig d)).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u n l sig Hs W. simpl. apply solution_term_wf; auto.
  - intros B a b n l sig Hs [Wa Wb]. simpl. split;
      apply solution_term_wf; auto.
  - intros B n l sig Hs _. exact I.
  - intros B n l sig Hs _. exact I.
  - intros B a Ha b Hb n l sig Hs [Wa Wb]. simpl. split; auto.
  - intros B a Ha b Hb n l sig Hs [Wa Wb]. simpl. split; auto.
  - intros B a Ha n l sig Hs W. simpl. auto.
  - intros B a Ha n l sig Hs W. simpl. auto.
  - intros B d Hd a Ha n l sig Hs [Wd Wa]. simpl. split; auto.
  - intros B q Hq n a Ha d Hd k0 Hk0 n0 l sig Hs [Wq [Wa [Wd Wk0]]].
    simpl. repeat split; auto.
  - intros B p u n l sig Hs W. simpl. apply solution_term_wf; auto.
  - intros B g Hg p u n l sig Hs [Wg Wu]. simpl. split.
    + auto.
    + apply solution_term_wf; auto.
  - intros B d Hd n l sig Hs W. simpl. auto.
  - intros B d Hd e He n l sig Hs [Wd We]. simpl. split; auto.
Qed.

(** Нормализация термов [θ] сохраняет корректность: образ логической
    переменной ограничен и охвачен по доказанным свойствам нормальной
    формы ([normal_ids_below], [normal_preserves_scope]). *)
Lemma norm_term_wf : forall s S n l B (t : term B),
  store_below n s -> scoped_store s ->
  PureFormulas.formula_term_wf n l t ->
  PureFormulas.formula_term_wf n l (RP.norm_term s S t).
Proof.
  intros s S n l B t;
    induction t as [x|x|b|c|a IHa b IHb]; intros SB SS W;
    simpl in W |- *.
  - apply lift_runtime_wf. split.
    + apply (normal_ids_below _ _ _ _ (normal_form_correct s S (LVar x)));
        auto.
      intros i Hi. simpl in Hi. destruct Hi as [E | []].
      rewrite <- E. exact (proj1 W).
    + apply (normal_preserves_scope _ _ _ (normal_form_correct s S (LVar x)));
        auto.
      exact (proj2 W).
  - exact W.
  - exact W.
  - exact W.
  - destruct W as [Wa Wb]. split; [apply IHa | apply IHb]; auto.
Qed.

(** Нормализация [θ] сохраняет корректность целей и программных формул:
    под кванторами — по гипотезе индукции, под телескопами [GRule] —
    теми же аргументами для типа [binders n B]. *)
Theorem norm_wf :
  (forall B (g : RF.goal B), forall s S n l,
    store_below n s -> scoped_store s ->
    RF.goal_wf n l g -> RF.goal_wf n l (RP.norm_goal s S g)) /\
  (forall B (d : RF.clause B), forall s S n l,
    store_below n s -> scoped_store s ->
    RF.clause_wf n l d -> RF.clause_wf n l (RP.norm_clause s S d)).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u s S n l SB SS W. simpl. apply norm_term_wf; auto.
  - intros B a b s S n l SB SS [Wa Wb]. simpl. split; apply norm_term_wf; auto.
  - intros B s S n l SB SS _. exact I.
  - intros B s S n l SB SS _. exact I.
  - intros B a Ha b Hb s S n l SB SS [Wa Wb]. simpl. split; auto.
  - intros B a Ha b Hb s S n l SB SS [Wa Wb]. simpl. split; auto.
  - intros B a Ha s S n l SB SS W. simpl. auto.
  - intros B a Ha s S n l SB SS W. simpl. auto.
  - intros B d Hd a Ha s S n l SB SS [Wd Wa]. simpl. split; auto.
  - intros B q Hq n a Ha d Hd k0 Hk0 s S n0 l SB SS [Wq [Wa [Wd Wk0]]].
    simpl. repeat split; auto.
  - intros B p u s S n l SB SS W. simpl. apply norm_term_wf; auto.
  - intros B g Hg p u s S n l SB SS [Wg Wu]. simpl. split.
    + auto.
    + apply norm_term_wf; auto.
  - intros B d Hd s S n l SB SS W. simpl. auto.
  - intros B d Hd e He s S n l SB SS [Wd We]. simpl. split; auto.
Qed.

(** Полный формульный matcher выдаёт корректные образы для произвольного
    типа внешних имён. Внутренние связующие операторы сохраняются при
    закрытии и не могут попасть в runtime-образы. *)
Lemma prepare_match_store_wf_any : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' sigma s',
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  store_below (next_id s) (store s) ->
  scoped_store (store s) ->
  RF.goal_wf (next_id s) level q ->
  PureFormulas.environment_wf (next_id s) level env ->
  store_wf_invariant (next_id s) level sigma.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' Prep SB SS W Env.
  assert (Query : RF.goal_wf (next_id s) level
    (RP.norm_goal (store s) S (RP.close_goal env q))).
  { apply (proj1 norm_wf Empty_set); auto.
    unfold RP.close_goal.
    eapply (proj1 FI.subst_binders_formulas_wf B q); eauto.
    intros b. apply (proj2 (FI.runtime_formula_wf _ _ (env b))).
    apply Env. }
  unfold RP.prepare in Prep.
  destruct (RP.allocate_fresh level n s) as [allocated state'] eqn:Alloc.
  destruct (RP.match_closed_goals (store s) S env allocated
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) allocated) n a) q)
    as [result|] eqn:Match; try discriminate.
  inversion Prep; subst.
  unfold RP.match_closed_goals in Match.
  assert (Good : FI.store_good
    (fun x => fst x < next_id s /\ snd x <= level)
    (fun x => fst x < next_id s /\ snd x <= level) sigma).
  { eapply FI.match_closed_goal_good; [exact Match| |].
    - apply (proj2 (proj1 FI.formula_good_wf _ _ _ _)). exact Query.
    - intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup.
      discriminate. }
  intros x t Lookup.
  apply (proj1 (FI.runtime_formula_wf _ _ t)).
  apply (proj1 (FI.term_good_wf _ t _ _)).
  eapply Good; exact Lookup.
Qed.

(** Частный случай корректности образов для замкнутой цели. *)
Lemma prepare_match_store_wf : forall level (s : state)
    (S : store_normalizes (store s)) (env : environment Empty_set)
    (q : RF.goal Empty_set) (n : nat)
    (a : RF.goal (RF.binders n Empty_set))
    (d : RF.clause (RF.binders n Empty_set)) vs a' d' sigma s',
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  store_below (next_id s) (store s) ->
  scoped_store (store s) ->
  RF.goal_wf (next_id s) level q ->
  PureFormulas.environment_wf (next_id s) level env ->
  store_wf_invariant (next_id s) level sigma.
Proof. intros; eapply prepare_match_store_wf_any; eassumption. Qed.

(** Обход закрытия сохраняет корректность: связанные листья
    ([BVar (ms O)], [BVar (sh b)]) корректны тривиально, прочие листья
    сохраняются, под кванторами и телескопами — по гипотезе индукции
    для поднятых носителей (сдвиг и маркер). *)
Lemma closeTerm_wf : forall n l B (x : variable)
    (sh : B -> option B) (ms : mstream B) (t : term B),
  PureFormulas.formula_term_wf n l t ->
  PureFormulas.formula_term_wf n l (closeTerm x sh ms t).
Proof.
  intros n l B x sh ms t; induction t as [y|y|b|c|a IHa b IHb]; intros W;
    simpl in *; try exact W; try exact I;
    try (destruct W as [Wa Wb]; split; auto);
    try (destruct (variable_eq_dec y x); [exact I | exact W]).
Qed.

(** Закрытие сохраняет корректность целей и программных формул.
    Взаимная индукция использует корректность термового обхода и
    переименования под телескопом. *)
Theorem close_wf :
  (forall B (g : RF.goal B), forall n l (x : variable)
      (sh : B -> option B) (ms : mstream B),
    RF.goal_wf n l g ->
    RF.goal_wf n l (closeGen x sh ms g)) /\
  (forall B (d : RF.clause B), forall n l (x : variable)
      (sh : B -> option B) (ms : mstream B),
    RF.clause_wf n l d ->
    RF.clause_wf n l (closeCen x sh ms d)).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u n l x sh ms W. simpl. apply closeTerm_wf. exact W.
  - intros B a b n l x sh ms [Wa Wb]. simpl.
    split; apply closeTerm_wf; auto.
  - intros B n l x sh ms _. exact I.
  - intros B n l x sh ms _. exact I.
  - intros B a Ha b Hb n l x sh ms [Wa Wb]. simpl. split; auto.
  - intros B a Ha b Hb n l x sh ms [Wa Wb]. simpl. split; auto.
  - intros B a Ha n l x sh ms W. simpl. auto.
  - intros B a Ha n l x sh ms W. simpl. auto.
  - intros B d Hd a Ha n l x sh ms [Wd Wa]. simpl. split; auto.
  - intros B q Hq n a Ha d Hd k0 Hk0 n0 l x sh ms
      [Wq [Wa [Wd Wk0]]]. simpl. repeat split.
    + auto.
    + apply RI.rename_open_wf.
      * split; [intros i Hi; simpl in Hi; contradiction | exact I].
      * apply Ha. exact Wa.
    + apply RI.rename_open_wf.
      * split; [intros i Hi; simpl in Hi; contradiction | exact I].
      * apply Hd. exact Wd.
    + auto.
  - intros B p u n l x sh ms W. simpl. apply closeTerm_wf. exact W.
  - intros B g Hg p u n l x sh ms [Wg Wu]. simpl. split.
    + auto.
    + apply closeTerm_wf. exact Wu.
  - intros B d Hd n l x sh ms W. simpl. auto.
  - intros B d Hd e He n l x sh ms [Wd We]. simpl. split; auto.
Qed.

(** Закрытие списка переменных сохраняет корректность. *)
Lemma close_many_wf : forall B (qs : list variable) (d : RF.clause B)
    n l,
  RF.clause_wf n l d ->
  RF.clause_wf n l (close_many qs d).
Proof.
  intros B qs d n l W. induction qs as [|x qs IH]; simpl; auto.
  apply (proj2 close_wf). exact IH.
Qed.

(** ** Корректность закрытия: сохранение корректности

    Производная программная формула корректна на тех же границе и уровне, что и
    открытое заключение: подстановка [σX] сохраняет корректность
    (образы выделенных переменных корректны по условию), нормализация
    [θ] сохраняет корректность при ограниченном охваченном хранилище,
    а закрытие [∀] не меняет условий корректности. *)
Lemma derive_wf : forall B (s_mid : state)
    (S_mid : store_normalizes (store s_mid)) (env : environment B)
    (q a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (sigma : StoreImpl.t) (prog_support : list variable)
    bound level,
  store_below bound (store s_mid) ->
  scoped_store (store s_mid) ->
  (forall x t, StoreImpl.lookup x sigma = Some t ->
               PureFormulas.runtime_wf bound level t) ->
  RF.clause_wf bound level d' ->
  RF.clause_wf bound level (derive s_mid S_mid env q a' d' vs sigma prog_support).
Proof.
  intros B s_mid S_mid env q a' d' vs sigma prog_support bound level
    SB SS HSigma W.
  unfold derive. apply close_many_wf.
  apply (proj2 norm_wf).
  - exact SB.
  - exact SS.
  - apply (proj2 sigma_subst_wf).
    + intros y Wy. destruct (StoreImpl.lookup y sigma) as [t | ] eqn:E.
      * eapply HSigma. exact E.
      * simpl. split.
        -- intros i Hi. simpl in Hi. destruct Hi as [E' | []].
           rewrite <- E'. exact (proj1 Wy).
        -- exact (proj2 Wy).
    + exact W.
Qed.

(** Лемма [derive_wf] доказана при явно указанных условиях на хранилища
    и исходное заключение; она не утверждает семантическую правильность
    производной программной формулы. *)

(** ** Список переменных программы по контексту замыканий

    [free(θP)] вычисляется реально — по контексту программы: для каждого
    замыкания список переменных его программной формулы вычисляется по образу при
    [θ] в его лексическом окружении [closure_env]; список переменных контекста —
    конкатенация списков замыканий с возможными повторами. Это снимает
    параметр: вызывающий код передаёт контекст, а не произвольный список. *)

(** Список переменных образа замыкания при [θ]: программная формула замыкания
    инстанцируется его лексическим окружением и нормализуется [θ]. *)
Definition closure_free_support (s : StoreImpl.t) (S : store_normalizes s)
    (c : RF.closure) : list variable :=
  clause_free_norm s S (RF.closure_env c) (RF.closure_clause c).

(** Список переменных образа контекста программы при [θ]. *)
Definition context_free_support (s : StoreImpl.t) (S : store_normalizes s)
    (ctx : list RF.closure) : list variable :=
  flat_map (closure_free_support s S) ctx.

(** Производная программная формула по контексту программы: [free(θP)] вычисляется по
    замыканиям контекста, а не предъявляется списком. *)
Definition derive_ctx {B} (s_mid : state)
    (S_mid : store_normalizes (store s_mid)) (env : environment B)
    (q a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (sigma : StoreImpl.t)
    (ctx : list RF.closure) : RF.clause B :=
  derive s_mid S_mid env q a' d' vs sigma
    (context_free_support (store s_mid) S_mid ctx).

(** Характеристика списка переменных замыкания: его элементы — логические
    переменные образа программной формулы замыкания при его окружении. *)
Lemma closure_free_support_spec : forall s (S : store_normalizes s)
    (c : RF.closure) x,
  In x (closure_free_support s S c) ->
  In x (clause_free_norm s S (RF.closure_env c) (RF.closure_clause c)).
Proof. intros s S c x H. exact H. Qed.

(** Характеристика списка переменных контекста: каждый его элемент принадлежит
    списку переменных образа одного из замыканий контекста. *)
Lemma context_free_support_spec : forall s (S : store_normalizes s)
    (ctx : list RF.closure) x,
  In x (context_free_support s S ctx) ->
  exists c, In c ctx /\
    In x (closure_free_support s S c).
Proof.
  intros s S ctx x H. unfold context_free_support in H.
  apply in_flat_map in H. exact H.
Qed.

(** Эти характеристики выражают принадлежность спискам переменных и не
    устанавливают семантической корректности обобщения. *)

(** ** Вспомогательные факты о [rename_open]

    Общий capture-free обход [RuleInstantiation.rename_open] используется
    закрытием под телескопами; нужны три его свойства: согласованность
    при поточечно равных отображениях имён, композиция двух обходов
    (вставленные образы не содержат связанных листьев, поэтому композиция
    безусловна) и термовый случай закрытия. *)

(** Поточечно равные отображения открывают терм одинаково: индукция
    использует равенство на каждом связанном листе. *)
Lemma rename_open_term_agree : forall B C (pm1 pm2 : B -> option C)
    (t : runtime_term) (u : term B),
  (forall b, pm1 b = pm2 b) ->
  RI.rename_open_term pm1 t u = RI.rename_open_term pm2 t u.
Proof.
  intros B C pm1 pm2 t u A; induction u as [x|x|b|c|a IHa b IHb]; simpl;
    auto.
  - rewrite (A b). reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** Поточечное равенство сохраняется при подъёме через телескоп;
    доказательство — индукция по числу его слоёв. *)
Lemma binders_pmap_agree : forall n B C (pm1 pm2 : B -> option C),
  (forall b, pm1 b = pm2 b) ->
  forall b : RF.binders n B,
    RI.binders_pmap n pm1 b = RI.binders_pmap n pm2 b.
Proof.
  intros n B C pm1 pm2 A.
  induction n as [|n IHn]; intros b; simpl; auto.
  destruct b as [b'|]; simpl; auto.
  rewrite IHn. reflexivity.
Qed.

(** Поточечно равные отображения дают одинаковое открытие формулы.
    Взаимная индукция поднимает равенство под кванторы и телескопы. *)
Theorem rename_open_agree :
  (forall B (g : RF.goal B), forall C (pm1 pm2 : B -> option C)
      (t : runtime_term),
    (forall b, pm1 b = pm2 b) ->
    RI.rename_open_goal pm1 t g = RI.rename_open_goal pm2 t g) /\
  (forall B (d : RF.clause B), forall C (pm1 pm2 : B -> option C)
      (t : runtime_term),
    (forall b, pm1 b = pm2 b) ->
    RI.rename_open_clause pm1 t d = RI.rename_open_clause pm2 t d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u C pm1 pm2 t A; simpl.
    f_equal. apply rename_open_term_agree; exact A.
  - intros B a b C pm1 pm2 t A; simpl.
    rewrite (rename_open_term_agree B C pm1 pm2 t a A),
      (rename_open_term_agree B C pm1 pm2 t b A); reflexivity.
  - intros B C pm1 pm2 t _; simpl. reflexivity.
  - intros B C pm1 pm2 t _; simpl. reflexivity.
  - intros B a Ha b Hb C pm1 pm2 t A; simpl.
    rewrite (Ha C pm1 pm2 t A), (Hb C pm1 pm2 t A); reflexivity.
  - intros B a Ha b Hb C pm1 pm2 t A; simpl.
    rewrite (Ha C pm1 pm2 t A), (Hb C pm1 pm2 t A); reflexivity.
  - intros B a Ha C pm1 pm2 t A; simpl.
    rewrite (Ha (option C) (RI.lift_pmap pm1) (RI.lift_pmap pm2) t);
      [|intros [b|]; simpl; [rewrite (A b)|]; reflexivity].
    reflexivity.
  - intros B a Ha C pm1 pm2 t A; simpl.
    rewrite (Ha (option C) (RI.lift_pmap pm1) (RI.lift_pmap pm2) t);
      [|intros [b|]; simpl; [rewrite (A b)|]; reflexivity].
    reflexivity.
  - intros B d Hd a Ha C pm1 pm2 t A; simpl.
    rewrite (Hd C pm1 pm2 t A), (Ha C pm1 pm2 t A); reflexivity.
  - intros B q Hq n a Ha d Hd k Hk C pm1 pm2 t A; simpl.
    rewrite (Hq C pm1 pm2 t A), (Hk C pm1 pm2 t A).
    rewrite (Ha (RF.binders n C) (RI.binders_pmap n pm1)
      (RI.binders_pmap n pm2) t);
      [|apply binders_pmap_agree; exact A].
    rewrite (Hd (RF.binders n C) (RI.binders_pmap n pm1)
      (RI.binders_pmap n pm2) t);
      [|apply binders_pmap_agree; exact A].
    reflexivity.
  - intros B p u C pm1 pm2 t A; simpl.
    f_equal. apply rename_open_term_agree; exact A.
  - intros B g Hg p u C pm1 pm2 t A; simpl.
    rewrite (Hg C pm1 pm2 t A).
    f_equal. apply rename_open_term_agree; exact A.
  - intros B d Hd C pm1 pm2 t A; simpl.
    rewrite (Hd (option C) (RI.lift_pmap pm1) (RI.lift_pmap pm2) t);
      [|intros [b|]; simpl; [rewrite (A b)|]; reflexivity].
    reflexivity.
  - intros B d Hd e He C pm1 pm2 t A; simpl.
    rewrite (Hd C pm1 pm2 t A), (He C pm1 pm2 t A); reflexivity.
Qed.

(** Повторное открытие не меняет вложенный runtime-терм, в котором нет
    связанных листьев. Это следует индукцией по терму. *)
Lemma rename_open_term_lift : forall B C (pm : B -> option C)
    (t : runtime_term) (u : runtime_term),
  RI.rename_open_term pm t (@lift_runtime B u) = lift_runtime u.
Proof.
  intros B C pm t u; induction u as [x|x|x|c|a IHa b IHb]; simpl;
    auto.
  - destruct x.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** Два открытия терма с одним вставляемым термом сводятся к композиции
    частичных отображений; вставленный терм не меняется вторым проходом. *)
Lemma rename_open_term_comp : forall B C (pm2 : B -> option C)
    D (pm1 : C -> option D) (t : runtime_term) (u : term B),
  RI.rename_open_term pm1 t (RI.rename_open_term pm2 t u) =
  RI.rename_open_term
    (fun b => match pm2 b with
              | None => None
              | Some c => pm1 c
              end) t u.
Proof.
  intros B C pm2 D pm1 t u; induction u as [x|x|b|c|a IHa b IHb];
    simpl; auto.
  - destruct (pm2 b) as [c'|]; simpl; auto.
    apply rename_open_term_lift.
  - rewrite IHa, IHb. reflexivity.
Qed.


(** Поднятие всюду определённого отображения через телескоп остаётся
    всюду определённым; доказательство разбирает слои индукцией. *)
Lemma binders_pmap_some : forall n B C (pm : B -> option C),
  (forall b, pm b <> None) ->
  forall b : RF.binders n B, RI.binders_pmap n pm b <> None.
Proof.
  intros n B C pm N.
  induction n as [|n IHn]; intros b.
  - exact (N b).
  - simpl in b. destruct b as [b'|] eqn:Eb; simpl in *;
      try (intro E; discriminate).
    destruct (RI.binders_pmap n pm b') as [c|] eqn:E.
    + intro H; discriminate.
    + intro H; exact (IHn b' E).
Qed.

(** Поднятие композиции частичных отображений совпадает с композицией
    поднятий. Индукция рассматривает сохранённое и заменяемое имя. *)
Lemma binders_pmap_comp : forall n B C D (pm1 : C -> option D)
    (pm2 : B -> option C) (b : RF.binders n B),
  (match RI.binders_pmap n pm2 b with
   | None => None
   | Some c => RI.binders_pmap n pm1 c
   end) =
  RI.binders_pmap n
    (fun b0 => match pm2 b0 with
               | None => None
               | Some c => pm1 c
               end) b.
Proof.
  induction n as [|n IHn]; intros B C D pm1 pm2 b; simpl.
  - reflexivity.
  - simpl in b. destruct b as [b'|] eqn:Eb; simpl in *; auto.
    rewrite <- (IHn B C D pm1 pm2 b').
    destruct (RI.binders_pmap n pm2 b') as [c|]; reflexivity.
Qed.

(** Если отображение имён нигде не отдаёт [None], вставляемый по умолчанию
    терм не используется и может быть произвольным. *)
Lemma rename_open_term_default_irrel : forall B C (pm : B -> option C)
    (t1 t2 : runtime_term) (u : term B),
  (forall b, pm b <> None) ->
  RI.rename_open_term pm t1 u = RI.rename_open_term pm t2 u.
Proof.
  intros B C pm t1 t2 u N; induction u as [x|x|b|c|a IHa b IHb];
    simpl; auto.
  - destruct (pm b) as [c'|] eqn:E; simpl; auto.
    exfalso. apply (N b). exact E.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** Если ни одно имя не заменяется, открытие не зависит от вставляемого
    runtime-терма. Взаимная индукция использует тот же факт для термов
    и сохранение условия под квантором и телескопом. *)
Theorem rename_open_default_irrel :
  (forall B (g : RF.goal B), forall C (pm : B -> option C)
      (t1 t2 : runtime_term),
    (forall b, pm b <> None) ->
    RI.rename_open_goal pm t1 g = RI.rename_open_goal pm t2 g) /\
  (forall B (d : RF.clause B), forall C (pm : B -> option C)
      (t1 t2 : runtime_term),
    (forall b, pm b <> None) ->
    RI.rename_open_clause pm t1 d = RI.rename_open_clause pm t2 d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u C pm t1 t2 N; simpl.
    f_equal. apply rename_open_term_default_irrel; exact N.
  - intros B a b C pm t1 t2 N; simpl.
    rewrite !(rename_open_term_default_irrel B C pm t1 t2 _ N); reflexivity.
  - intros B C pm t1 t2 N; simpl. reflexivity.
  - intros B C pm t1 t2 N; simpl. reflexivity.
  - intros B a Ha b Hb C pm t1 t2 N; simpl.
    rewrite (Ha C pm t1 t2 N), (Hb C pm t1 t2 N); reflexivity.
  - intros B a Ha b Hb C pm t1 t2 N; simpl.
    rewrite (Ha C pm t1 t2 N), (Hb C pm t1 t2 N); reflexivity.
  - intros B a Ha C pm t1 t2 N; simpl.
    rewrite (Ha (option C) (RI.lift_pmap pm) t1 t2).
    + reflexivity.
    + intros [b|] E; simpl in E.
      * destruct (pm b) as [c'|] eqn:Eb.
        -- discriminate E.
        -- exfalso. exact (N b Eb).
      * discriminate E.
  - intros B a Ha C pm t1 t2 N; simpl.
    rewrite (Ha (option C) (RI.lift_pmap pm) t1 t2).
    + reflexivity.
    + intros [b|] E; simpl in E.
      * destruct (pm b) as [c'|] eqn:Eb.
        -- discriminate E.
        -- exfalso. exact (N b Eb).
      * discriminate E.
  - intros B d Hd a Ha C pm t1 t2 N; simpl.
    rewrite (Hd C pm t1 t2 N), (Ha C pm t1 t2 N); reflexivity.
  - intros B q Hq n a Ha d Hd k Hk C pm t1 t2 N; simpl.
    assert (Nn : forall b : RF.binders n B,
      RI.binders_pmap n pm b <> None).
    { exact (binders_pmap_some n B C pm N). }
    rewrite (Hq C pm t1 t2 N), (Hk C pm t1 t2 N).
    rewrite (Ha (RF.binders n C) (RI.binders_pmap n pm) t1 t2 Nn).
    rewrite (Hd (RF.binders n C) (RI.binders_pmap n pm) t1 t2 Nn).
    reflexivity.
  - intros B p u C pm t1 t2 N; simpl.
    f_equal. apply rename_open_term_default_irrel; exact N.
  - intros B g Hg p u C pm t1 t2 N; simpl.
    rewrite (Hg C pm t1 t2 N).
    f_equal. apply rename_open_term_default_irrel; exact N.
  - intros B d Hd C pm t1 t2 N; simpl.
    rewrite (Hd (option C) (RI.lift_pmap pm) t1 t2).
    + reflexivity.
    + intros [b|] E; simpl in E.
      * destruct (pm b) as [c'|] eqn:Eb.
        -- discriminate E.
        -- exfalso. exact (N b Eb).
      * discriminate E.
  - intros B d Hd e He C pm t1 t2 N; simpl.
    rewrite (Hd C pm t1 t2 N), (He C pm t1 t2 N); reflexivity.
Qed.

(** ** Вычислимые операции под телескопами для открытия закрытия

    Для доказательства фузии важно различать детекторы [peel] и
    [peelToOption]: первый может смешивать имена телескопа с маркером,
    тогда как второй сохраняет внутренние связанные имена. Равномерное
    открытие [rename_open] поднимает детектор под кванторы и телескопы.
    Далее композиция обходов позволяет доказать открытие закрытия. *)



(** Перестановка скобок телескопа [binders n' (binders n B)] в
    [binders (n' + n) B]: слои перекладываются один за другим.
    Вычислимо по [n']. *)
Fixpoint reassoc {B} (n' n : nat) : RF.binders n' (RF.binders n B) -> RF.binders (n' + n) B :=
  match n' with
  | O => fun b => b
  | S n'' => fun b => match b with
                      | None => None
                      | Some b' => Some (reassoc n'' n b')
                      end
  end.

(** Снятие [n] слоёв телескопа до ядра: имя, дошедшее до ядра
    без [Some]-нагрузки, возвращается как [None] (маркер), иначе —
    с восстановленными слоями. Вычислимо, без равенств типов. *)
Fixpoint peel {B} (n : nat) : RF.binders n (option B) -> option (RF.binders n B) :=
  match n with
  | O => fun b => b
  | S n' => fun b => match b with
                     | None => None
                     | Some b' => match peel n' b' with
                                  | None => None
                                  | Some c => Some (Some c)
                                  end
                     end
  end.





(** [peel] распознаёт выбранное вспомогательное имя; оба случая числа
    слоёв вычисляются непосредственно. *)
Lemma peel_fresh : forall n B, peel n (@fresh_nameD B n) = None.
Proof.
  induction n as [|n IHn]; intros B; reflexivity.
Qed.

(** Замечание: равенство [peel n (binders_map n Some b) = Some b] в общем
    виде ложно — при [b = None] (внешнее связанное имя телескопа) сдвиг
    [binders_map n Some] сохраняет все-None значение, и [peel] возвращает
    [None] (позиция маркера). Эта неразличимость — та же коллизия, что
    не относится к детектору [peelToOption] и не опровергает
    доказанную ниже фузию для [rename_open]. *)

(** Композиция двух [rename_open] с общим вставляемым термином [t]:
    вставленные образы не содержат связанных листьев, поэтому внешний
    обход их не трогает, а совпадение дефолтов на ветвях [None] делает
    композицию безусловной (единый дефолт [t] с обеих сторон). *)
Theorem rename_open_comp :
  (forall B (g : RF.goal B), forall C (pm2 : B -> option C)
      D (pm1 : C -> option D) (t : runtime_term),
    RI.rename_open_goal pm1 t (RI.rename_open_goal pm2 t g) =
    RI.rename_open_goal
      (fun b => match pm2 b with
                | None => None
                | Some c => pm1 c
                end) t g) /\
  (forall B (d : RF.clause B), forall C (pm2 : B -> option C)
      D (pm1 : C -> option D) (t : runtime_term),
    RI.rename_open_clause pm1 t (RI.rename_open_clause pm2 t d) =
    RI.rename_open_clause
      (fun b => match pm2 b with
                | None => None
                | Some c => pm1 c
                end) t d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u C pm2 D pm1 t; simpl.
    f_equal. apply rename_open_term_comp.
  - intros B a b C pm2 D pm1 t; simpl.
    rewrite !rename_open_term_comp; reflexivity.
  - intros B C pm2 D pm1 t; simpl. reflexivity.
  - intros B C pm2 D pm1 t; simpl. reflexivity.
  - intros B a Ha b Hb C pm2 D pm1 t; simpl.
    rewrite (Ha C pm2 D pm1 t), (Hb C pm2 D pm1 t); reflexivity.
  - intros B a Ha b Hb C pm2 D pm1 t; simpl.
    rewrite (Ha C pm2 D pm1 t), (Hb C pm2 D pm1 t); reflexivity.
  - intros B a Ha C pm2 D pm1 t; simpl.
    rewrite (Ha (option C) (RI.lift_pmap pm2) (option D)
      (RI.lift_pmap pm1) t).
    f_equal.
    apply (proj1 rename_open_agree).
    intros [b|]; simpl; try reflexivity.
    destruct (pm2 b) as [c|]; reflexivity.
  - intros B a Ha C pm2 D pm1 t; simpl.
    rewrite (Ha (option C) (RI.lift_pmap pm2) (option D)
      (RI.lift_pmap pm1) t).
    f_equal.
    apply (proj1 rename_open_agree).
    intros [b|]; simpl; try reflexivity.
    destruct (pm2 b) as [c|]; reflexivity.
  - intros B d Hd a Ha C pm2 D pm1 t; simpl.
    rewrite (Hd C pm2 D pm1 t), (Ha C pm2 D pm1 t); reflexivity.
  - intros B q Hq n a Ha d Hd k Hk C pm2 D pm1 t; simpl.
    rewrite (Hq C pm2 D pm1 t), (Hk C pm2 D pm1 t).
    rewrite (Ha (RF.binders n C) (RI.binders_pmap n pm2) (RF.binders n D)
      (RI.binders_pmap n pm1) t).
    rewrite (Hd (RF.binders n C) (RI.binders_pmap n pm2) (RF.binders n D)
      (RI.binders_pmap n pm1) t).
    f_equal.
    + apply (proj1 rename_open_agree).
      intros b. apply binders_pmap_comp.
    + apply (proj2 rename_open_agree).
      intros b. apply binders_pmap_comp.
  - intros B p u C pm2 D pm1 t; simpl.
    f_equal. apply rename_open_term_comp.
  - intros B g Hg p u C pm2 D pm1 t; simpl.
    rewrite (Hg C pm2 D pm1 t).
    f_equal. apply rename_open_term_comp.
  - intros B d Hd C pm2 D pm1 t; simpl.
    rewrite (Hd (option C) (RI.lift_pmap pm2) (option D)
      (RI.lift_pmap pm1) t).
    f_equal.
    apply (proj2 rename_open_agree).
    intros [b|]; simpl; try reflexivity.
    destruct (pm2 b) as [c|]; reflexivity.
  - intros B d Hd e He C pm2 D pm1 t; simpl.
    rewrite (Hd C pm2 D pm1 t), (He C pm2 D pm1 t); reflexivity.
Qed.

(** ** Открытие единичного закрытия

    Ключевая алгебраическая зависимость фазы derive: открытие тела
    единичного закрытия восстанавливает замену [x ↦ v] на исходной
    программной формуле. Фузия доказывается индукцией по формуле с произвольными
    носителями закрытия (сдвиг [sh], маркер [ms]) и детектором
    открытия [det : option X -> option X] при инвариантах
    [det (sh b) = Some b] (сдвиг отменяется) и [det (ms O) = None]
    (маркер детектируется). Под кванторами носители поднимаются
    ([shLift], [ms_lift], [lift_pmap det]), инварианты сохраняются;
    под телескопом [GRule] композиция [rename_open] через
    [rename_open_comp] сводит открытие к детектору на внутреннем
    типе, а [swapRep]/[shTele]/[ms_tele] переставляют слои option. *)

(** Термовая фузия: открытие закрытого терма подставляет [v] вместо
    [LVar x] и сохраняет прочие листья. *)
Lemma closeTerm_subst : forall B (sh : B -> option B) (ms : mstream B)
    (det : option B -> option B),
  (forall b, det (sh b) = Some b) ->
  det (ms O) = None ->
  forall (x : variable) (v : runtime_term) (t : term B),
    RI.rename_open_term det v (closeTerm x sh ms t) =
    Terms.solution_term (fun y => if variable_eq_dec y x then v else LVar y) t.
Proof.
  intros B sh ms det Hsh Hms x v t.
  induction t as [y|y|b|c|a IHa b0 IHb]; simpl; auto.
  - destruct (variable_eq_dec y x) as [->|N]; simpl.
    + rewrite Hms. reflexivity.
    + reflexivity.
  - rewrite Hsh. reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** Маркер [ms_tele n ms O] при открытии детектируется: после
    реассоциации [swapRep] образ [binders_pmap n det] даёт [None]. *)
Lemma ms_tele_marker : forall n B (det : option B -> option B)
    (ms : mstream B),
  det (ms O) = None ->
  RI.binders_pmap n det (swapRep n (ms_tele n ms O)) = None.
Proof.
  intros n B det ms H. unfold ms_tele.
  change (iterTele O (teleOpt n (ms O))) with (teleOpt n (ms O)).
  apply teleOpt_swapRep_pmap. exact H.
Qed.

(** Фузия для целей и программных формул: открытие закрытия совпадает
    с подстановкой при указанных условиях на сдвиг и маркер. *)
Theorem close_subst_fusion :
  (forall B (g : RF.goal B), forall (sh : B -> option B)
      (ms : mstream B) (det : option B -> option B),
    (forall b, det (sh b) = Some b) ->
    det (ms O) = None ->
    forall x v,
      RI.rename_open_goal det v (closeGen x sh ms g) =
      sigma_subst_goal (fun y => if variable_eq_dec y x then v else LVar y) g) /\
  (forall B (d : RF.clause B), forall (sh : B -> option B)
      (ms : mstream B) (det : option B -> option B),
    (forall b, det (sh b) = Some b) ->
    det (ms O) = None ->
    forall x v,
      RI.rename_open_clause det v (closeCen x sh ms d) =
      sigma_subst_clause (fun y => if variable_eq_dec y x then v else LVar y) d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u sh ms det Hsh Hms x v; simpl.
    rewrite closeTerm_subst; auto.
  - intros B a b sh ms det Hsh Hms x v; simpl.
    rewrite !closeTerm_subst; auto.
  - intros B sh ms det Hsh Hms x v. reflexivity.
  - intros B sh ms det Hsh Hms x v. reflexivity.
  - intros B a Ha b Hb sh ms det Hsh Hms x v; simpl.
    rewrite (Ha sh ms det), (Hb sh ms det); auto.
  - intros B a Ha b Hb sh ms det Hsh Hms x v; simpl.
    rewrite (Ha sh ms det), (Hb sh ms det); auto.
  - intros B a Ha sh ms det Hsh Hms x v; simpl.
    rewrite (Ha (shLift sh) (ms_lift ms) (RI.lift_pmap det));
      auto using shLift_pmap, ms_lift_pmap.
  - intros B a Ha sh ms det Hsh Hms x v; simpl.
    rewrite (Ha (shLift sh) (ms_lift ms) (RI.lift_pmap det));
      auto using shLift_pmap, ms_lift_pmap.
  - intros B d Hd a Ha sh ms det Hsh Hms x v; simpl.
    rewrite (Hd sh ms det), (Ha sh ms det); auto.
  - intros B q Hq n a Ha d Hd k0 Hk0 sh ms det Hsh Hms x v; simpl.
    rewrite (Hq sh ms det), (Hk0 sh ms det); auto.
    assert (E1 : forall (A' : RF.goal (option (RF.binders n B))),
      RI.rename_open_goal (fun b => Some (swapRep n b)) (Cst 0) A' =
      RI.rename_open_goal (fun b => Some (swapRep n b)) v A').
    { intros A'. apply (proj1 rename_open_default_irrel).
      intros b Hb. discriminate. }
    assert (E2 : forall (D' : RF.clause (option (RF.binders n B))),
      RI.rename_open_clause (fun b => Some (swapRep n b)) (Cst 0) D' =
      RI.rename_open_clause (fun b => Some (swapRep n b)) v D').
    { intros D'. apply (proj2 rename_open_default_irrel).
      intros b Hb. discriminate. }
    rewrite E1, E2, (proj1 rename_open_comp), (proj2 rename_open_comp).
    rewrite (Ha (shTele n sh) (ms_tele n ms)
      (fun b => RI.binders_pmap n det (swapRep n b))),
      (Hd (shTele n sh) (ms_tele n ms)
        (fun b => RI.binders_pmap n det (swapRep n b))); auto.
    + intros b; simpl. apply shTele_swapRep_pmap. exact Hsh.
    + apply ms_tele_marker. exact Hms.
    + intros b; simpl. apply shTele_swapRep_pmap. exact Hsh.
    + apply ms_tele_marker. exact Hms.
  - intros B p u sh ms det Hsh Hms x v; simpl.
    rewrite closeTerm_subst; auto.
  - intros B g Hg p u sh ms det Hsh Hms x v; simpl.
    rewrite (Hg sh ms det); auto.
    rewrite closeTerm_subst; auto.
  - intros B d Hd sh ms det Hsh Hms x v; simpl.
    rewrite (Hd (shLift sh) (ms_lift ms) (RI.lift_pmap det));
      auto using shLift_pmap, ms_lift_pmap.
  - intros B d Hd e He sh ms det Hsh Hms x v; simpl.
    rewrite (Hd sh ms det), (He sh ms det); auto.
Qed.


(** Открытие тела закрытия равно подстановке вместо логической переменной.
    Это корневой случай фузии с тождественным детектором и маркером [None]. *)
Lemma close_body_open : forall B (x : variable) (v : runtime_term)
    (d : RF.clause B),
  RI.open_clause v (close_body x d) =
  sigma_subst_clause (fun y => if variable_eq_dec y x then v else LVar y) d.
Proof.
  intros B x v d.
  exact (proj2 close_subst_fusion B d (@Some B) ms_root
    (fun b : option B => b) (fun b => eq_refl) (eq_refl : (fun b : option B => b) (@None B) = None)
    x v).
Qed.

(** Эта синтаксическая теорема не является теоремой звуковости или
    полноты операционного правила [rule]. *)
