From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution.

(** * Однонаправленное сопоставление термов

    Этот слой — общая вычислимая операция сопоставления одного образца с
    целью над runtime-термами ([Terms]) и конечным хранилищем связей
    ([Store]): односторонний аналог унификации из [Unification]. Контракт
    [match_term] относится к одной паре термов, а не к подготовке правила
    или нормализации. При обходе деревьев [RulePreparation.match_tree]
    передаёт сопоставителю пары листьев и переносит накопленное хранилище
    от одной пары к другой. Нормализация обеих сторон в фазе подготовки
    правила относится к вызывающему слою. Логика соответствует
    prepare/matching референса [sources/verification-var2/Rule.v] (функции
    [matchingF]/[matching_syntax] и [prepare]) и одноимённой функции
    Python-интерпретатора.

    Операция задана сразу вычислимой функцией [match_term] со структурной
    рекурсией по образцу: пара [Con] обрабатывает два непосредственных
    подтерма последовательно, передавая накопленное хранилище связей, поэтому
    никакой fuel или отдельное доказательство терминации не нужны: мерой
    является сам образец. В отличие от референсной [matchingF], нормализация
    обеих сторон — отдельная обязанность вызывающего кода, здесь она не
    выполняется и не предполагается.

    Сопоставление однонаправленно: выбор связываемых имён задаётся образцом
    [a] и списком [bindable], тогда как цель служит источником образов. Логическая
    переменная образца из заданного множества [bindable] связывается с точным
    подтермом цели; повторное вхождение той же переменной встречает уже
    стоящую связь и требует синтаксического равенства с сохранённым образом.
    Остальные переменные образца жёстки: они требуют точного синтаксического
    совпадения. Переменные цели никогда не связываются. Связи записываются в
    чистое отдельное хранилище подстановки и лишь добавляются к нему:
    сопоставление не разыменовывает и не изменяет прежние записи. В частности,
    счётчик выделения [next_id] состояния поиска здесь не нужен: слой работает
    на уровне хранилища [StoreImpl.t], а не полного состояния [state].

    Сопоставление намеренно не выполняет occurs-check: выделенная переменная
    связывается с точным подтермом цели, даже если она в него сама входит, —
    записи хранилища могут стать циклическими, как и у референсного
    [matchingF]. Это согласовано с [Store]: цикличность видимых записей
    допускается, а её разбор — отдельная обязанность вызывающего кода
    (нормализация и [walk] в [Substitution]). Уровни переменных сопоставление
    также не проверяет: их сохранение оформлено условием [match_pair_scoped]
    в [Matching.MatchingSoundness].

    Условия, при которых сопоставление гарантированно успешно, даны в
    [Matching.MatchingCompleteness]. Конечный отказ ([None]) — синтаксический
    вердикт сопоставителя, а не опровержение унификации той же пары. *)

(** ** Вычислимое сопоставление

    [match_term bindable a b s] сопоставляет образец [a] с целью [b] в
    хранилище [s], где связываться могут только переменные из [bindable].
    Выделенная ещё не записанная в хранилище переменная связывается с точным
    подтермом цели; для уже записанной допускается лишь равная цель
    (согласованность повторов); жёсткие головы требуют точного синтаксического
    совпадения. Успех возвращает расширенное хранилище, отказ — [None].
    Рекурсия структурна по образцу: пара обрабатывает два непосредственных
    подтерма последовательно, передавая накопленное хранилище. *)
Fixpoint match_term (bindable : list variable) (a b : runtime_term)
    (s : StoreImpl.t) : option StoreImpl.t :=
  match a with
  | LVar x =>
      if in_dec variable_eq_dec x bindable
      then match StoreImpl.lookup x s with
           | None => Some (StoreImpl.set x b s)
           | Some c => if runtime_term_eq_dec c b then Some s else None
           end
      else if runtime_term_eq_dec (LVar x) b then Some s else None
  | EVar x =>
      if runtime_term_eq_dec (EVar x) b then Some s else None
  | BVar z => match z with end
  | Cst c =>
      if runtime_term_eq_dec (Cst c) b then Some s else None
  | Con a1 a2 =>
      match b with
      | Con b1 b2 =>
          match match_term bindable a1 b1 s with
          | Some s' => match_term bindable a2 b2 s'
          | None => None
          end
      | _ => None
      end
  end.

(** Считывающая подстановка результата: читаются только выделенные ключи
    [bindable] — видимые связи таких переменных становятся образами, — а
    все прочие имена остаются тождественными, независимо от записей
    хранилища. Подстановка одношаговая: к прочитанным образам она повторно
    не применяется, поэтому циклические записи и вхождения связанных
    переменных в образы безвредны. Выборочное чтение принципиально: оно
    позволяет читать образец при любом входном хранилище, не требуя
    незанятости жёстких переменных. *)
Definition match_image (bindable : list variable) (out : StoreImpl.t)
    (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x bindable
  then match StoreImpl.lookup x out with
       | Some t => t
       | None => LVar x
       end
  else LVar x.

(** ** Сохранение хранилища и ограничение домена

    Успешное сопоставление лишь добавляет связи: всякая прежняя видимая
    запись сохраняется со своим значением. Доказательство — индукция по
    образцу с обобщением цели и входного хранилища. *)
Lemma match_term_extends : forall bindable a b s out,
    match_term bindable a b s = Some out ->
    lookup_extends s out.
Proof.
  intros bindable a; induction a as [x|x|z|c|a1 IH1 a2 IH2];
    intros b s out H; cbn [match_term] in H.
  - (* Образец — логическая переменная. *)
    destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c|] eqn:L.
      * (* Проверка повторного вхождения: хранилище не изменилось. *)
        destruct (runtime_term_eq_dec c b) as [E|E].
        -- injection H as H'; subst out.
           unfold lookup_extends; auto.
        -- discriminate.
      * (* Новая связь добавлена к свободному ключу. *)
        injection H as H'; subst out.
        apply lookup_extends_cons; exact L.
    + (* Жёсткая переменная: хранилище не изменилось. *)
      destruct (runtime_term_eq_dec (LVar x) b) as [E|E].
      * injection H as H'; subst out.
        unfold lookup_extends; auto.
      * discriminate.
  - (* eigen-переменная жёстка. *)
    destruct (runtime_term_eq_dec (EVar x) b) as [E|E].
    + injection H as H'; subst out.
      unfold lookup_extends; auto.
    + discriminate.
  - (* Связанных имён в runtime-термах нет. *)
    destruct z.
  - (* Константа жёстка. *)
    destruct (runtime_term_eq_dec (Cst c) b) as [E|E].
    + injection H as H'; subst out.
      unfold lookup_extends; auto.
    + discriminate.
  - (* Пара образца: расширения двух шагов компонуются. *)
    destruct b as [y|y|z'|d|b1 b2].
    + discriminate.
    + discriminate.
    + destruct z'.
    + discriminate.
    + destruct (match_term bindable a1 b1 s) as [mid|] eqn:M1.
      * eapply lookup_extends_trans.
        -- apply (IH1 b1 s mid M1).
        -- apply (IH2 b2 mid out H).
      * discriminate.
Qed.

(** Новые связи ставятся только выделенным переменным: если ключ был свободен
    во входном хранилище и занят в результате, он обязан лежать в [bindable].
    Переменные цели и жёсткие переменные образца домен не расширяют. *)
Lemma match_term_domain : forall bindable a b s out,
    match_term bindable a b s = Some out ->
    forall x t, StoreImpl.lookup x s = None ->
    StoreImpl.lookup x out = Some t -> In x bindable.
Proof.
  intros bindable a; induction a as [x|x|z|c|a1 IH1 a2 IH2];
    intros b s out H v u LS LO; cbn [match_term] in H.
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c|] eqn:L.
      * destruct (runtime_term_eq_dec c b) as [E|E].
        -- injection H as H'; subst out.
           rewrite LS in LO; discriminate LO.
        -- discriminate.
      * injection H as H'; subst out.
        destruct (variable_eq_dec v x) as [->|NE].
        { exact X. }
        rewrite StoreImpl.lookup_set_neq in LO by exact NE.
        rewrite LS in LO; discriminate LO.
    + destruct (runtime_term_eq_dec (LVar x) b) as [E|E].
      * injection H as H'; subst out.
        rewrite LS in LO; discriminate LO.
      * discriminate.
  - destruct (runtime_term_eq_dec (EVar x) b) as [E|E].
    + injection H as H'; subst out.
      rewrite LS in LO; discriminate LO.
    + discriminate.
  - destruct z.
  - destruct (runtime_term_eq_dec (Cst c) b) as [E|E].
    + injection H as H'; subst out.
      rewrite LS in LO; discriminate LO.
    + discriminate.
  - destruct b as [y|y|z'|d|b1 b2].
    + discriminate.
    + discriminate.
    + destruct z'.
    + discriminate.
    + destruct (match_term bindable a1 b1 s) as [mid|] eqn:M1.
      * destruct (StoreImpl.lookup v mid) as [w|] eqn:LM.
        { exact (IH1 b1 s mid M1 v w LS LM). }
        exact (IH2 b2 mid out H v u LM LO).
      * discriminate.
Qed.

(** Голова-переменная выделенного образца находит в результате именно свою
    цель: свежая связь ставится непосредственно, а при уже стоящей связи
    успех возможен лишь при синтаксическом совпадении сохранённого образа
    с целью. Это та форма согласованности повторов, которая видна на уровне
    одной пары; повторы между парами контролирует вызывающий свёртку код
    через протаскиваемое хранилище. *)
Lemma match_term_binds_head : forall bindable x b s out,
    match_term bindable (LVar x) b s = Some out ->
    In x bindable -> StoreImpl.lookup x out = Some b.
Proof.
  intros bindable x b s out H X; cbn [match_term] in H.
  destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
    [|contradiction]; clear X'.
  destruct (StoreImpl.lookup x s) as [c|] eqn:L.
  - destruct (runtime_term_eq_dec c b) as [E|E].
    + injection H as H'; subst out. rewrite L, E. reflexivity.
    + discriminate.
  - injection H as H'; subst out. apply StoreImpl.lookup_set_eq.
Qed.

(** Каждая выделенная переменная, входящая в успешно сопоставленный образец,
    связана в результате: обработка её вхождения либо ставит связь, либо
    сохраняет уже стоящую. Индукция по образцу с обобщением цели и хранилища;
    для второй компоненты пары уже стоящая связь входа сохраняется
    расширением. *)
Lemma match_term_occurs_bound : forall bindable a b s out,
    match_term bindable a b s = Some out ->
    forall x, In x bindable -> occurs x a ->
    exists c, StoreImpl.lookup x out = Some c.
Proof.
  intros bindable a; induction a as [x|x|z|c|a1 IH1 a2 IH2];
    intros b s out H v X O; cbn [match_term] in H.
  - inversion O; subst.
    destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
      [|contradiction]; clear X'.
    destruct (StoreImpl.lookup x s) as [c|] eqn:L.
    + destruct (runtime_term_eq_dec c b) as [E|E].
      * injection H as H'; subst out. exists c. exact L.
      * discriminate.
    + injection H as H'; subst out.
      exists b. apply StoreImpl.lookup_set_eq.
  - inversion O.
  - destruct z.
  - inversion O.
  - destruct b as [y|y|z'|d|b1 b2].
    + discriminate.
    + discriminate.
    + destruct z'.
    + discriminate.
    + destruct (match_term bindable a1 b1 s) as [mid|] eqn:M1.
      * inversion O as [|? ? O1|? ? O2]; subst.
        { destruct (IH1 b1 s mid M1 v X O1) as [c Lc].
          exists c. eapply match_term_extends; [exact H|exact Lc]. }
        destruct (StoreImpl.lookup v mid) as [c|] eqn:Lc.
        { exists c. eapply match_term_extends; [exact H|exact Lc]. }
        destruct (IH2 b2 mid out H v X O2) as [c Lc'].
        exists c. exact Lc'.
      * discriminate.
Qed.
