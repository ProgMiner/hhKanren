From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Matching.Matching.

(** * Корректность сопоставления и допустимость уровней

    Основная корректность сопоставления — синтаксическая: успешный результат
    фиксирует одношаговую подстановку [match_image], которая читает только
    выделенные ключи результата, а все прочие имена оставляет тождественными;
    эта подстановка одновременно преобразует образец в точности в цель. Никаких
    предпосылок о входном хранилище не требуется: выборочное чтение само по
    себе отсекает записи жёстких переменных. Модель результата моделирует и
    вход, а также уравнивает образы образца и цели. Это следует из основной
    формы и сохранения хранилища: на переменных образца композиция модели
    со считывающей подстановкой совпадает с самой моделью. Затем вводится
    условие допустимости уровней для одной пары и показывается, что успешное
    сопоставление сохраняет [scoped_store]: новая связь допустима, если
    допустимы связи входного хранилища и образ выделенной переменной.
    Отказ ([None]) ничего не утверждает; его смысл разбирается отдельно в
    [Matching.MatchingCompleteness]. *)

(** ** Синтаксическая корректность

    Помимо самого успеха, дополнительных предпосылок не требуется.
    Успешное сопоставление фиксирует одношаговую подстановку
    [match_image bindable out], которая одновременно преобразует образец в
    точности в цель: читаются только выделенные ключи результата, прочие
    имена остаются тождественными, включая жёсткие переменные образца —
    даже заранее занятые во входном хранилище. Циклические записи и
    вхождения выделенных переменных в цель безвредны: подстановка
    одношаговая и разворачивает записи лишь в корне образца. Индукция по
    образцу с обобщением цели, входного хранилища и результата; чтение
    промежуточного хранилища первой компоненты пары совпадает с чтением
    результата на её переменных: выделенные связаны либо сохранены
    расширением, жёсткие читаются тождественно с обеих сторон. *)

(** Совпадение считывающих подстановок на терме: выделенные переменные либо
    сохранили связи расширением, либо свободны с обеих сторон; прочие имена
    читаются тождественно независимо от хранилища. Индукция по терму. *)
Lemma instance_lookup_agree : forall bindable t mid out,
    lookup_extends mid out ->
    (forall x, occurs x t -> In x bindable ->
      StoreImpl.lookup x mid = None -> StoreImpl.lookup x out = None) ->
    instance (match_image bindable out) t = instance (match_image bindable mid) t.
Proof.
  intros bindable t; induction t as [x|x|z|c|a1 IH1 a2 IH2];
    intros mid out EXT FREE; cbn [instance].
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
  - cbn [instance]. f_equal.
    + apply IH1; [exact EXT|].
      intros x Xo X Lm. apply FREE; [|exact X|exact Lm].
      apply (Occurs_left _ _ _ Xo).
    + apply IH2; [exact EXT|].
      intros x Xo X Lm. apply FREE; [|exact X|exact Lm].
      apply (Occurs_right _ _ _ Xo).
Qed.

(** Успешное сопоставление преобразует образец в цель одношаговой
    подстановкой, считывающей выделенные ключи результата. *)
Lemma match_term_sound : forall bindable a b s out,
    match_term bindable a b s = Some out ->
    instance (match_image bindable out) a = b.
Proof.
  intros bindable a; induction a as [x|x|z|c|a1 IH1 a2 IH2];
    intros b s out H; cbn [match_term] in H.
  - (* Образец — логическая переменная. *)
    destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c|] eqn:L.
      * (* Повтор: результат читает уже стоящую связь. *)
        destruct (runtime_term_eq_dec c b) as [E|E].
        -- injection H as H'; subst out.
           cbn [instance]. unfold match_image; simpl.
           destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
             [|contradiction]; clear X'.
           rewrite L, E. reflexivity.
        -- discriminate.
      * (* Свежая связь: результат читает поставленный образ. *)
        injection H as H'; subst out.
        cbn [instance]. unfold match_image; simpl.
        destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
          [|contradiction]; clear X'.
        rewrite StoreImpl.lookup_set_eq. reflexivity.
    + (* Жёсткая переменная: чтение тождественно по выбору ключей. *)
      destruct (runtime_term_eq_dec (LVar x) b) as [E|E].
      * injection H as H'; subst out.
        cbn [instance]. unfold match_image; simpl.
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
        assert (AGREE : instance (match_image bindable out) a1
                        = instance (match_image bindable mid) a1).
        { apply instance_lookup_agree.
          - exact (match_term_extends _ _ _ _ _ H).
          - intros v Vo X Lm.
            destruct (match_term_occurs_bound _ _ _ _ _ M1 v X Vo) as [c Lc].
            rewrite Lc in Lm; discriminate Lm. }
        assert (Ea2 : instance (match_image bindable out) a2 = b2)
          by (exact (IH2 b2 mid out H)).
        cbn [instance]. rewrite AGREE, Ea2. f_equal.
        exact (IH1 b1 s mid M1).
      * discriminate.
Qed.

(** ** Корректность относительно модели

    Модель успешного результата моделирует входное хранилище и уравнивает
    образы образца и цели. Предпосылок не требуется: даже заранее занятые
    ключи жёстких переменных не мешают модели. Выводится из основной
    синтаксической корректности [match_term_sound]: сохранение хранилища
    ограничивает модель результата на вход, а на переменных образца
    композиция модели со считывающей подстановкой совпадает с моделью:
    выделенные связи удовлетворяют модели, жёсткие читаются тождественно. *)

(** Совпадение применений подстановок, совпадающих на вхождениях терма.
    Индукция по терму. *)
Lemma instance_occurs_agree : forall t (rho tau : variable -> runtime_term),
    (forall x, occurs x t -> rho x = tau x) ->
    instance rho t = instance tau t.
Proof.
  intros t; induction t as [x|x|z|c|a1 IH1 a2 IH2];
    intros rho tau A; cbn [instance].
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
    store_model rho s /\ instance rho a = instance rho b.
Proof.
  intros bindable a b s out H rho M.
  split.
  - (* Модель результата ограничивается на входное хранилище. *)
    eapply store_model_restrict; [|exact M].
    exact (match_term_extends _ _ _ _ _ H).
  - (* Считывающая подстановка совпадает с моделью на переменных образца. *)
    pose proof (match_term_sound _ _ _ _ _ H) as S.
    rewrite <- S. rewrite instance_compose.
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

    Сопоставление само по себе уровни переменных не проверяет: оно лишь
    переносит условие допустимости с входа на выход. Условие формулируется
    структурной рекурсией по образцу, повторяя ветвление функции: каждая
    достижимая раскладкой выделенная переменная обязана получить образ,
    допустимый на её уровне. Жёсткие головы и пары без раскладки условий не
    вносят. *)

(** Условие допустимости уровней одной пары: для всякой достижимой связи
    выделенной переменной её образ допустим на уровне переменной; условие
    устойчиво к раскладке пар. *)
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
