From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Matching.Matching.

(** * Корректность сопоставления и допустимость уровней

    Успех сопоставления прежде всего даёт синтаксическое равенство:
    считывающая подстановка превращает образец в цель. Из этого следует
    условное утверждение о моделях результата: любая такая модель
    уравнивает образы двух термов. Существование модели из одного лишь
    успеха не следует. Допустимость уровней тоже не является условием
    успеха; для её сохранения понадобится отдельная гипотеза. *)

(** ** Синтаксическая корректность

    Для пары важно, что окончательное хранилище даёт на первой
    компоненте те же образы, что и промежуточное. К моменту перехода
    ко второй компоненте все связываемые имена первой уже имеют записи,
    а жёсткие имена остаются неизменными при любом хранилище. *)

(** Совпадение считывающих подстановок на терме: выделенные переменные либо
    сохранили связи расширением, либо свободны с обеих сторон; прочие имена
    читаются тождественно независимо от хранилища. Индукция по терму. *)
Lemma instance_lookup_agree : forall bindable t mid out,
    lookup_extends mid out ->
    (forall x, occurs x t -> In x bindable ->
      StoreImpl.lookup x mid = None -> StoreImpl.lookup x out = None) ->
    subst_logical (match_image bindable out) t = subst_logical (match_image bindable mid) t.
Proof.
  intros bindable t; induction t as [x|x|z|c|a1 IH1 a2 IH2];
    intros mid out EXT FREE; cbn [subst_logical].
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x mid) as [u|] eqn:L.
      * pose proof (EXT x u L) as L'.
        unfold match_image; simpl.
        destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
          [|contradiction]; clear X'.
        rewrite L, L'. reflexivity.
      * pose proof (FREE x (Occurs_variable x) X L) as L'.
        unfold match_image; simpl.
        destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
          [|contradiction]; clear X'.
        rewrite L, L'. reflexivity.
    + unfold match_image; simpl.
      destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
        [contradiction|reflexivity].
  - reflexivity.
  - destruct z.
  - reflexivity.
  - cbn [subst_logical]. f_equal.
    + apply IH1; [exact EXT|].
      intros x Xo X Lm. apply FREE; [|exact X|exact Lm].
      apply (Occurs_left _ _ _ Xo).
    + apply IH2; [exact EXT|].
      intros x Xo X Lm. apply FREE; [|exact X|exact Lm].
      apply (Occurs_right _ _ _ Xo).
Qed.

(** При успехе [match_image bindable out] переводит образец в цель
    одним применением, без условий на входное хранилище. *)
Lemma match_term_sound : forall bindable a b s out,
    match_term bindable a b s = Some out ->
    subst_logical (match_image bindable out) a = b.
Proof.
  intros bindable a; induction a as [x|x|z|c|a1 IH1 a2 IH2];
    intros b s out H; cbn [match_term] in H.
  - (* Образец — логическая переменная. *)
    destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c|] eqn:L.
      * (* Повтор: результат читает уже стоящую связь. *)
        destruct (runtime_term_eq_dec c b) as [E|E].
        -- injection H as H'; subst out.
           cbn [subst_logical]. unfold match_image; simpl.
           destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
             [|contradiction]; clear X'.
           rewrite L, E. reflexivity.
        -- discriminate.
      * (* Свежая связь: результат читает поставленный образ. *)
        injection H as H'; subst out.
        cbn [subst_logical]. unfold match_image; simpl.
        destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
          [|contradiction]; clear X'.
        rewrite StoreImpl.lookup_set_eq. reflexivity.
    + (* Жёсткая переменная: чтение тождественно по выбору ключей. *)
      destruct (runtime_term_eq_dec (LVar x) b) as [E|E].
      * injection H as H'; subst out.
        cbn [subst_logical]. unfold match_image; simpl.
        destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
          [contradiction|exact E].
      * discriminate.
  - (* eigen-переменная жёстка. *)
    destruct (runtime_term_eq_dec (EVar x) b) as [E|E].
    + injection H as H'; subst out. exact E.
    + discriminate.
  - (* Связанных имён в runtime-термах нет. *)
    destruct z.
  - (* Константа жёстка. *)
    destruct (runtime_term_eq_dec (Cst c) b) as [E|E].
    + injection H as H'; subst out. exact E.
    + discriminate.
  - (* Пара: компоненты читаются согласованно. *)
    destruct b as [y|y|z'|d|b1 b2].
    + discriminate.
    + discriminate.
    + destruct z'.
    + discriminate.
    + destruct (match_term bindable a1 b1 s) as [mid|] eqn:M1.
      * (* Чтение результата на переменных первой компоненты совпадает с
           чтением промежуточного хранилища: выделенные входящие связаны
           в нём, жёсткие новыми связами не становятся по доменному
           ограничению. *)
        assert (AGREE : subst_logical (match_image bindable out) a1
                        = subst_logical (match_image bindable mid) a1).
        { apply instance_lookup_agree.
          - exact (match_term_extends _ _ _ _ _ H).
          - intros v Vo X Lm.
            destruct (match_term_occurs_bound _ _ _ _ _ M1 v X Vo) as [c Lc].
            rewrite Lc in Lm; discriminate Lm. }
        assert (Ea2 : subst_logical (match_image bindable out) a2 = b2)
          by (exact (IH2 b2 mid out H)).
        cbn [subst_logical]. rewrite AGREE, Ea2. f_equal.
        exact (IH1 b1 s mid M1).
      * discriminate.
Qed.

(** ** Корректность относительно модели

    Синтаксическая модель результата поглощает считывающую подстановку
    на именах образца: для связываемых имён это уравнения видимых записей,
    а для жёстких — следствие тождественного чтения. Поэтому равенство
    образа образца и цели переносится в любую модель результата. *)

(** Совпадение применений подстановок, совпадающих на вхождениях терма.
    Индукция по терму. *)
Lemma instance_occurs_agree : forall t (rho tau : variable -> runtime_term),
    (forall x, occurs x t -> rho x = tau x) ->
    subst_logical rho t = subst_logical tau t.
Proof.
  intros t; induction t as [x|x|z|c|a1 IH1 a2 IH2];
    intros rho tau A; cbn [subst_logical].
  - apply A; constructor.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - f_equal.
    + apply IH1. intros x Xo. apply A. apply (Occurs_left _ _ _ Xo).
    + apply IH2. intros x Xo. apply A. apply (Occurs_right _ _ _ Xo).
Qed.

(** Любая модель успешного результата моделирует входное хранилище
    и уравнивает образы образца и цели. *)
Lemma match_term_model_sound : forall bindable a b s out,
    match_term bindable a b s = Some out ->
    forall rho, store_model rho out ->
    store_model rho s /\ subst_logical rho a = subst_logical rho b.
Proof.
  intros bindable a b s out H rho M.
  split.
  - (* Модель результата ограничивается на входное хранилище. *)
    eapply store_model_restrict; [|exact M].
    exact (match_term_extends _ _ _ _ _ H).
  - (* Считывающая подстановка совпадает с моделью на переменных образца. *)
    pose proof (match_term_sound _ _ _ _ _ H) as S.
    rewrite <- S. rewrite subst_logical_compose.
    apply instance_occurs_agree.
    intros x Xo.
    destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (match_term_occurs_bound _ _ _ _ _ H x X Xo) as [t Lt].
      unfold match_image; simpl.
      destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
        [|contradiction]; clear X'.
      rewrite Lt. apply M; exact Lt.
    + unfold match_image; simpl.
      destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
        [contradiction|reflexivity].
Qed.

(** ** Допустимость уровней

    Дополнительное условие проверяет уровни там, где сопоставление может
    породить запись. Для этого достаточно сравнивать соответствующие
    подтермы, спускаясь только в согласованные пары. *)

(** В каждой позиции, достижимой разложением двух пар, если в образце
    стоит переменная из [bindable], соответствующий терм цели должен
    быть допустим на её уровне. Условие относится и к корневой позиции
    и не проверяет синтаксическое совпадение жёстких листьев. *)
Fixpoint match_pair_scoped (bindable : list variable)
    (a b : runtime_term) : Prop :=
  match a with
  | LVar x => In x bindable -> scoped_term (snd x) b
  | Con a1 a2 =>
      match b with
      | Con b1 b2 =>
          match_pair_scoped bindable a1 b1 /\
            match_pair_scoped bindable a2 b2
      | _ => True
      end
  | _ => True
  end.

(** Успешное сопоставление сохраняет допустимость уровней: если входное
    хранилище удовлетворяет [scoped_store], а пара — условию
    [match_pair_scoped], то и результат удовлетворяет [scoped_store].
    Индукция по образцу с обобщением цели и хранилища; единственный шаг,
    добавляющий связь, — связывание свободной выделенной переменной, и его
    образ допустим по условию. *)
Lemma match_term_preserves_scoped_store : forall bindable a b s out,
    match_term bindable a b s = Some out ->
    scoped_store s -> match_pair_scoped bindable a b -> scoped_store out.
Proof.
  intros bindable a; induction a as [x|x|z|c|a1 IH1 a2 IH2];
    intros b s out H SS SC; cbn [match_term] in H.
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c|] eqn:L.
      * destruct (runtime_term_eq_dec c b) as [E|E].
        -- injection H as H'; subst out. exact SS.
        -- discriminate.
      * injection H as H'; subst out.
        apply scoped_store_cons; [exact SS|apply SC; exact X].
    + destruct (runtime_term_eq_dec (LVar x) b) as [E|E].
      * injection H as H'; subst out. exact SS.
      * discriminate.
  - destruct (runtime_term_eq_dec (EVar x) b) as [E|E].
    + injection H as H'; subst out. exact SS.
    + discriminate.
  - destruct z.
  - destruct (runtime_term_eq_dec (Cst c) b) as [E|E].
    + injection H as H'; subst out. exact SS.
    + discriminate.
  - destruct b as [y|y|z'|d|b1 b2].
    + discriminate.
    + discriminate.
    + destruct z'.
    + discriminate.
    + destruct SC as [SC1 SC2].
      destruct (match_term bindable a1 b1 s) as [mid|] eqn:M1.
      * apply (IH2 b2 mid out H).
        -- exact (IH1 b1 s mid M1 SS SC1).
        -- exact SC2.
      * discriminate.
Qed.
