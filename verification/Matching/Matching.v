From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution.

(** * Однонаправленное сопоставление термов

    В отличие от унификации, сопоставление ищет буквальный образ одного
    терма — образца — в другом терме, цели. Только вхождение логической
    переменной в образец может породить связь, и лишь если имя входит
    в список [bindable]. Цель не обходится в поисках ключей: она поставляет
    термы для образов. Одно и то же имя может встречаться с обеих сторон.

    Ядро операции работает с одной парой термов и хранилищем, не выделяет
    новых имён и не требует счётчика. Оно не разыменовывает записи,
    не проверяет уровни и не выполняет проверку вхождения. Поэтому
    допустимо записать терм, содержащий собственный ключ, но успех сам
    по себе не обещает нормализуемости. Если вызывающему алгоритму нужны
    нормальные формы обеих сторон, он строит их до сопоставления. *)

(** ** Вычислимое сопоставление

    [match_term bindable a b s] сопоставляет образец [a] с целью [b] в
    хранилище [s], где связываться могут только переменные из [bindable].
    Для допускаемой к связыванию переменной записывается точный подтерм
    цели, если записи ещё нет; иначе требуется буквальное равенство
    с видимой записью. Жёсткий лист должен совпасть с целью. Образец-пара
    требует пары на стороне цели: сначала сопоставляются левые компоненты,
    затем правые с накопленным хранилищем. Рекурсия идёт по подтермам
    образца. Успех возвращает расширенное хранилище, отказ — [None]. *)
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

(** Считывающая подстановка берёт образ из видимой записи, если имя
    принадлежит [bindable] и такая запись существует. В остальных случаях
    имя переходит в себя: в частности, записи для жёстких имён игнорируются.
    Применение подстановки одновременно и не обращается к цепочкам связей;
    наличие циклов не мешает такому чтению. *)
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

(** Ключ, присутствующий в результате, но отсутствующий во входном
    хранилище, принадлежит [bindable]. Одно лишь появление имени в цели
    не приводит к его записи как ключа. *)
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
