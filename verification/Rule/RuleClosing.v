From Stdlib Require Import List.
Require Import Terms.
Require TermBinders Rule.RuleFormulas Rule.RuleInstantiation.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.

(** * Замыкание логических переменных формул Rule

    Новый слой добавляется без захвата прежних связанных имён. Под
    телескопом вложенной конструкции положение маркера учитывает также
    собственные связанные имена этого телескопа. *)

(** ** Равномерный обход формул с заменой листьев

    Закрытие добавляет вокруг программной формулы один слой [option] (имя нового
    [DForall]) и заменяет вхождения закрываемой логической переменной
    именем этого слоя. Обход — равномерный по типам имен, как
    [PureBinding.guard_rename_goal]: под каждым квантором отображение имён
    поднимается через [Some], под телескопом [GRule] — через [binders_map].
    Дополнительный лист-обработчик заменяет [LVar x] именем нового слоя;
    он одинаков при любом типе имён, поэтому подъёма не требует.
    Типизированные связанные имена делают захват невозможным: новое имя
    [None] не совпадает со сдвинутыми прежними именами [Some b]. *)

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

(** Обход закрытия сохраняет корректность: связанные листья
    сохраняются, под кванторами и телескопами — по гипотезе индукции
    для поднятых носителей (сдвиг и маркер). *)
Lemma closeTerm_wf : forall n l B (x : variable)
    (sh : B -> option B) (ms : mstream B) (t : term B),
  TermBinders.formula_term_wf n l t ->
  TermBinders.formula_term_wf n l (closeTerm x sh ms t).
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


(** ** Вычислимые операции под телескопами для открытия закрытия

    Для доказательства фузии важно различать детекторы [peel] и
    [peelToOption]: первый может смешивать имена телескопа с маркером,
    тогда как второй сохраняет внутренние связанные имена. Равномерное
    открытие [rename_open] поднимает детектор под кванторы и телескопы.
    Композиция обходов используется в [RuleClosingOpening]. *)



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
