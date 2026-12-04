(** * Потоки и чередование

    Коиндуктивный поток представляет последовательность наблюдений
    поиска, которая может быть бесконечной. Принадлежность потоку означает
    наличие элемента на конечной позиции и не требует завершения поиска.
    При чередовании принадлежность результату эквивалентна принадлежности
    одному из входов. Эта характеристика не описывает позиции или
    кратности наблюдений.

    Материал адаптирован из [https://github.com/dboulytchev/miniKanren-coq/];
    тип элементов обобщён с [Set] до [Type] для меток поиска. *)
Section Stream.

  Context {A : Type}.

  (** Поток может быть пустым или состоять из головы и потенциально
      бесконечного хвоста. *)
  CoInductive stream : Type :=
  | Nil : stream
  | Cons : A -> stream -> stream.

  (** Однократно раскрываем внешний конструктор потока, не меняя его. *)
  Definition helper (s : stream) : stream :=
    match s with
    | Nil => Nil
    | Cons h t => Cons h t
    end.

  (** Раскрытый поток равен исходному; достаточно разобрать его конструктор. *)
  Lemma helper_eq
        (s : stream) :
        s = helper s.
  Proof. destruct s; reflexivity. Qed.

(** Для бесконечных потоков сравниваем наблюдения по одному: пустые потоки
      эквивалентны, а у непустых должны совпасть головы и коиндуктивно —
      хвосты. Это отношение наблюдательной эквивалентности; здесь не требуется
      отождествлять его с равенством потоков в Rocq. *)
  CoInductive equal_streams : stream -> stream -> Prop :=
  | eqsNil  :                    equal_streams Nil Nil
  | eqsCons : forall h1 h2 t1 t2 (EQH : h1 = h2)
                                 (EQT : equal_streams t1 t2),
                                 equal_streams (Cons h1 t1) (Cons h2 t2).

  (** Поэлементное равенство симметрично: коиндукция переворачивает равенство
      голов и рекурсивно меняет местами хвосты. *)
  Lemma equal_streams_symmetry
        (s1 s2 : stream)
        (EQS : equal_streams s1 s2) :
        equal_streams s2 s1.
  Proof.
    revert EQS. revert s1 s2.
    cofix CIH. intros. inversion EQS; subst.
    { constructor. }
    { constructor. reflexivity. auto. }
  Qed.

  (** Элемент принадлежит потоку, если он находится в голове либо на конечной
      глубине в хвосте. *)
  Inductive in_stream : A -> stream -> Prop :=
  | inHead : forall x t,  in_stream x (Cons x t)
  | inTail : forall x h t (IN : in_stream x t),
                          in_stream x (Cons h t).

  #[local] Hint Constructors in_stream : core.

  (** В пустом потоке нет ни одного элемента. *)
  Lemma not_in_stream_nil : forall (x : A), ~ in_stream x Nil.
  Proof. intros x H; inversion H. Qed.

  (** Принадлежность переносится между поэлементно равными потоками; индукция
      по позиции элемента синхронно раскрывает оба потока. *)
  Lemma in_equal_streams
        (s1 s2 : stream)
        (EQS : equal_streams s1 s2)
        (x : A)
        (X_IN : in_stream x s1) :
        in_stream x s2.
  Proof.
    revert EQS. revert s2.
    induction X_IN; intros; inversion_clear EQS; subst.
    { constructor. }
    { constructor. eapply IHX_IN. assumption. }
  Qed.

  (** Конечный поток получается из пустого конечным добавлением голов. *)
  Inductive finite : stream -> Prop :=
  | fNil  :            finite Nil
  | fCons : forall h t (FIN : finite t),
                       finite (Cons h t).

  #[local] Hint Constructors finite : core.

  (** Чтобы одна бесконечная ветвь не заслонила другую, чередование выдаёт
      голову первого потока и меняет входы местами. Когда первый поток пуст,
      остаётся второй, с точностью до поэлементного равенства. *)
  CoInductive interleave : stream -> stream -> stream -> Prop :=
  | interNil  : forall s s'     (EQS : equal_streams s s'),
                                interleave Nil s s'
  | interCons : forall h t s rs (INTER : interleave s t rs),
                                interleave (Cons h t) s (Cons h rs).

  (** Чередование с пустым вторым потоком сохраняет наблюдения первого. *)
  Lemma interleave_right_nil : forall a b,
      equal_streams a b -> interleave a Nil b.
  Proof.
    intros a b E. inversion E; subst.
    - constructor. constructor.
    - constructor. constructor. assumption.
  Qed.

  (** Каждый элемент результата принадлежит одному из входов; индукция по
      его позиции отслеживает перестановку входов при каждом шаге. *)
  Lemma interleave_in_1
        (s1 s2 s : stream)
        (INTER : interleave s1 s2 s)
        (x : A)
        (X_IN : in_stream x s) :
        in_stream x s1 \/ in_stream x s2.
  Proof.
    revert INTER. revert s1 s2. induction X_IN; intros.
    { inversion INTER.
      { right. inversion EQS. subst. constructor. }
      { left. constructor. } }
    { inversion INTER; subst.
      { right. inversion EQS; subst. constructor.
        apply equal_streams_symmetry in EQT.
        eapply in_equal_streams; eauto. }
      { specialize (IHX_IN _ _ INTER0). destruct IHX_IN.
        { auto. }
        { left. constructor. auto. } } }
  Qed.

  (** Каждый элемент любого входа встречается в результате: индукция по его
      позиции раскрывает один или два шага чередования. *)
  Lemma interleave_in_2
        (s1 s2 s : stream)
        (INTER : interleave s1 s2 s)
        (x : A)
        (X_IN_12 : in_stream x s1 \/ in_stream x s2) :
        in_stream x s.
  Proof.
    destruct X_IN_12.
    { revert INTER. revert s2 s. induction H.
      { intros. inversion_clear INTER; subst. constructor. }
      { intros. inversion_clear INTER; subst. constructor.
        inversion_clear INTER0; subst.
        { eapply in_equal_streams; eauto. }
        { constructor. eauto. } } }
    { revert INTER. revert s1 s. induction H.
      { intros. inversion INTER; subst.
        { eapply in_equal_streams; eauto. }
        { constructor. inversion INTER0; subst. auto. } }
      { intros. inversion INTER; subst.
        { eapply in_equal_streams; eauto. }
        { inversion INTER0; subst. constructor. constructor. eapply IHin_stream. eauto. } } }
  Qed.

  (** Вместе два направления показывают, что ни один элемент входов не
      теряется и посторонних элементов не появляется. Речь идёт о конечной
      позиции элемента в потоке, а не о числе его повторений. *)
  Lemma interleave_in
        (s1 s2 s : stream)
        (INTER : interleave s1 s2 s)
        (x : A) :
        in_stream x s <-> in_stream x s1 \/ in_stream x s2.
  Proof.
    intros. split.
    { apply interleave_in_1. auto. }
    { apply interleave_in_2. auto. }
  Qed.

  (** После характеристики элементов исследуем завершение чередования.
      Поэлементное равенство сохраняет конечность: индукция по конечному потоку
      одновременно раскрывает равный ему поток. *)
  Lemma equal_streams_finite
        (s1 s2 : stream)
        (EQS : equal_streams s1 s2)
        (FIN_1 : finite s1) :
        finite s2.
  Proof.
    revert EQS. revert s2.
    induction FIN_1; intros; inversion EQS; subst; auto.
  Qed.

  (** Если результат чередования конечен, оба входа конечны: индукция по
      результату учитывает перестановку входов и случай пустого входа. *)
  Lemma interleave_finite_1
        (s s1 s2 : stream)
        (INTER : interleave s1 s2 s)
        (FIN : finite s) :
        finite s1 /\ finite s2.
  Proof.
    revert INTER. revert s1 s2. induction FIN.
    { intros. inversion INTER; subst. inversion EQS. auto. }
    { intros. inversion INTER; subst.
      { inversion EQS; subst. split; auto. constructor.
        apply equal_streams_symmetry in EQT. eapply equal_streams_finite; eauto. }
      { apply IHFIN in INTER0. destruct INTER0. auto. } }
  Qed.

  (** Чередование двух конечных потоков конечно: индукция по первому входу
      снимает по одному элементу с каждого непустого входа. *)
  Lemma interleave_finite_2
        (s s1 s2 : stream)
        (INTER : interleave s1 s2 s)
        (FIN_1 : finite s1)
        (FIN_2 : finite s2) :
        finite s.
  Proof.
    revert INTER FIN_2. revert s s2. induction FIN_1.
    { intros. inversion INTER. eapply equal_streams_finite; eauto. }
    { intros. inversion INTER; subst. constructor. inversion INTER0; subst.
      { eapply equal_streams_finite; eauto. }
      { inversion FIN_2; subst. constructor. eapply IHFIN_1; eauto. } }
  Qed.

  (** Результат конечен в точности тогда, когда конечны оба входа;
      соединяем два доказанных направления. *)
  Lemma interleave_finite
        (s1 s2 s : stream)
        (INTER : interleave s1 s2 s) :
        finite s <-> finite s1 /\ finite s2.
  Proof.
    intros. split.
    { intro. eapply interleave_finite_1; eauto. }
    { intro. destruct H. eapply interleave_finite_2; eauto. }
  Qed.

End Stream.
