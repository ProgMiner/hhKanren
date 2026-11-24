From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms HM.Cover.HMCoverEncoding
  Pure.PureFormulas HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsWitness HM.Cover.HMCoverLayoutLift
  Unification.Unification
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.

(** * Конечное расширение старой модели *)

(** Кодирование листьев применяется теперь к конечной таблице значений
    слотов. Расширение сохраняет старую оценку ниже границы и поглощение
    канонического входа при явно указанных условиях на ключи таблицы.
    Само по себе оно ещё не доказывает, что полученная оценка удовлетворяет
    уравнениям layout: для этого нужны происхождение таблицы и согласование
    читаемых портов. *)

(** Канонический вход поглощается любой оценкой, совпадающей со старой
    оценкой ниже границы на всех уровнях. Над границей вход тождественен;
    под ней его образы целиком лежат ниже границы. Никакая ограниченность
    значений старой оценки не требуется. *)
Lemma hm_cover_absorbs_same_below :
    forall bound alpha rho model,
    symbolic_canonical_shape bound alpha ->
    guided_absorbs rho alpha ->
    same_below bound model rho ->
    guided_absorbs model alpha.
Proof.
  intros bound alpha rho model [_ [Images [Fresh Idem]]] Abs Same x.
  unfold guided_absorbs in Abs |- *.
  destruct (lt_dec (fst x) bound) as [Old|New].
  - rewrite (instance_same_below bound model rho (alpha x)).
    + rewrite (Same x Old). apply Abs.
    + now apply Images.
    + exact Same.
  - rewrite Fresh by lia. reflexivity.
Qed.

(** Кодированная таблица определяет глобально допустимую модель, которая
    сохраняет все старые ID на всех уровнях и поглощает канонический
    pre-allocation вход. Равенства уравнений и происхождение таблицы из
    позднего вывода здесь не предполагаются и доказываются отдельно. *)
Theorem hm_cover_encoded_extension :
    forall bound level alpha rho base table,
    symbolic_canonical_shape bound alpha ->
    guided_absorbs rho alpha ->
    scoped_instance rho ->
    Forall (fun xt => bound <= fst (fst xt)) table ->
    Forall (fun xt => level <= snd (fst xt)) table ->
    let encoded := hm_cover_encode_table base
      (hm_cover_young_values level (map snd table)) table in
    let model := hm_constraint_extend encoded rho in
    scoped_instance model /\
    same_below bound model rho /\
    guided_absorbs model alpha /\
    (forall x, ~ In x (map fst table) -> model x = rho x) /\
    (NoDup (map fst table) ->
      forall x t, In (x, t) table ->
      model x = hm_cover_encode base
        (hm_cover_young_values level (map snd table)) t).
Proof.
  intros bound level alpha rho base table Canon Abs Scoped Above Levels.
  cbn zeta.
  set (encoded := hm_cover_encode_table base
    (hm_cover_young_values level (map snd table)) table).
  assert (Keys : map fst encoded = map fst table).
  { unfold encoded. apply hm_cover_encode_table_keys. }
  assert (Values : Forall (fun xt => scoped_term (snd (fst xt)) (snd xt))
    encoded).
  { unfold encoded. now apply hm_cover_encoded_table_scoped. }
  assert (EncodedAbove : Forall (fun xt => bound <= fst (fst xt)) encoded).
  { unfold encoded, hm_cover_encode_table.
    apply Forall_forall. intros [x t] Member.
    apply in_map_iff in Member. destruct Member as [[y u] [Equal Used]].
    simpl in Equal. inversion Equal; subst x t. simpl.
    apply Forall_forall with (x := (y, u)) in Above; auto. }
  assert (Same : same_below bound (hm_constraint_extend encoded rho) rho).
  { now apply hm_constraint_extend_same_below. }
  split.
  - now apply hm_constraint_extend_scoped.
  - split; [exact Same|]. split.
    + eapply hm_cover_absorbs_same_below; eauto.
    + split.
      * intros x Outside. apply hm_constraint_extend_outside.
        now rewrite Keys.
      * intros Unique x t Member. eapply hm_constraint_extend_lookup.
        -- now rewrite Keys.
        -- unfold encoded, hm_cover_encode_table.
           apply in_map_iff. exists (x, t). auto.
Qed.

(** Кодирование не меняет образ никакого сырого терма, допустимого на
    старом уровне, при любой допустимой исходной модели. *)
Lemma hm_cover_young_preserves_scoped_instance :
    forall t rho level base values,
    scoped_instance rho -> scoped_term level t ->
    hm_cover_encode base (hm_cover_young_values level values)
      (instance rho t) = instance rho t.
Proof.
  intros t rho level base values Scoped Term.
  apply hm_cover_encode_scoped_identity with (level := level).
  - now apply instance_scoped.
  - apply hm_cover_young_values_levels.
Qed.

(** В допустимом терме все логические и eigen-листья находятся не выше
    его уровня; это свойство относится к вхождениям, а не ко всем именам
    с некоторым ID. *)
Lemma hm_cover_scoped_leaf_level :
    forall t level x,
    scoped_term level t ->
    In x (hm_cover_term_leaves t) -> hm_cover_leaf_level x <= level.
Proof.
  induction t as [v|v|v|c|a IHa b IHb]; intros level x Scoped Used;
    simpl in *.
  - destruct Used as [Equal|[]]. subst x. exact Scoped.
  - destruct Used as [Equal|[]]. subst x. exact Scoped.
  - destruct v.
  - contradiction.
  - destruct Scoped as [Left Right]. apply in_app_or in Used.
    destruct Used as [Used|Used]; [eapply IHa|eapply IHb]; eauto.
Qed.

(** Корректный сырой терм и его образ при допустимой оценке не содержат
    молодых листьев; ограничение ID не используется для ограничения
    уровней произвольных других переменных. *)
Lemma hm_cover_wf_instance_leaves :
    forall bound level t rho x,
    runtime_wf bound level t -> scoped_instance rho ->
    In x (hm_cover_term_leaves (instance rho t)) ->
    hm_cover_leaf_level x <= level.
Proof.
  intros bound level t rho x [_ Term] Scoped Used.
  eapply hm_cover_scoped_leaf_level; [|exact Used].
  now apply instance_scoped.
Qed.

(** Корректный сырой терм, прочитанный из контекста или окружения, имеет
    неизменный образ в конечном кодировании молодых имён. *)
Corollary hm_cover_wf_instance_encoded_identity :
    forall bound level t rho base values,
    runtime_wf bound level t -> scoped_instance rho ->
    hm_cover_encode base (hm_cover_young_values level values)
      (instance rho t) = instance rho t.
Proof.
  intros bound level t rho base values [_ Term] Scoped.
  now apply hm_cover_young_preserves_scoped_instance.
Qed.

(** Мост оценки одного сырого терма. Согласование моделей требуется
    только на логических вхождениях, а не на всём пространстве имён.
    Сырые eigen-листья должны быть защищены от кодирования, поскольку
    логическая подстановка их не заменяет. *)
Lemma hm_cover_encoded_lift_eval :
    forall t rename late old base xs,
    (forall x, In x (term_logical_support t) ->
      old x = hm_cover_encode base xs (instance late (rename x))) ->
    (forall x, In (hm_cover_eigen x) (hm_cover_term_leaves t) ->
      ~ In (hm_cover_eigen x) xs) ->
    instance old t =
      hm_cover_encode base xs (instance late (instance rename t)).
Proof.
  intros t rename late old base xs Agree Eigen.
  rewrite instance_compose.
  rewrite hm_cover_encode_instance by exact Eigen.
  apply hm_fact_instance_support. exact Agree.
Qed.

(** Модель поздней системы переносится на старую систему, если два
    конечных условия моста проверены для каждой стороны каждого уравнения.
    Условия не предполагают ни существования модели позднего layout,
    ни готового покрытия продолжения. *)
Theorem hm_cover_encoded_lift_equations :
    forall work rename late old base xs,
    equations_model late (hm_cover_layout_rename_work rename work) ->
    (forall a b, In (a, b) work ->
      forall x, In x (term_logical_support a ++ term_logical_support b) ->
        old x = hm_cover_encode base xs (instance late (rename x))) ->
    (forall a b, In (a, b) work ->
      forall x, In (hm_cover_eigen x)
        (hm_cover_term_leaves a ++ hm_cover_term_leaves b) ->
        ~ In (hm_cover_eigen x) xs) ->
    equations_model old work.
Proof.
  intros work rename late old base xs Model Agree Eigen.
  unfold equations_model in *.
  apply Forall_forall. intros [a b] Member.
  assert (Late : instance late (instance rename a) =
    instance late (instance rename b)).
  { apply Forall_forall with
      (x := (instance rename a, instance rename b)) in Model.
    - exact Model.
    - unfold hm_cover_layout_rename_work.
      apply in_map_iff. exists (a, b). auto. }
  assert (A : instance old a =
    hm_cover_encode base xs (instance late (instance rename a))).
  { apply hm_cover_encoded_lift_eval.
    - intros x Used. apply (Agree a b Member x).
      apply in_or_app. now left.
    - intros x Used. apply (Eigen a b Member x).
      apply in_or_app. now left. }
  assert (B : instance old b =
    hm_cover_encode base xs (instance late (instance rename b))).
  { apply hm_cover_encoded_lift_eval.
    - intros x Used. apply (Agree a b Member x).
      apply in_or_app. now right.
    - intros x Used. apply (Eigen a b Member x).
      apply in_or_app. now right. }
  simpl. now rewrite A, B, Late.
Qed.

(** Таблица реально вычисляется по конечному списку старых ключей:
    значение каждого ключа берётся у поздней модели после переименования.
    В список можно включить выходной слот и все приватные слоты layout. *)
Definition hm_cover_late_value_table
    (keys : list variable) (rename late : variable -> runtime_term)
    : list (variable * runtime_term) :=
  map (fun x => (x, instance late (rename x))) keys.

(** Таблица не изменяет порядок и не создаёт новых ключей. *)
Lemma hm_cover_late_value_table_keys :
    forall keys rename late,
    map fst (hm_cover_late_value_table keys rename late) = keys.
Proof.
  intros. unfold hm_cover_late_value_table. rewrite map_map.
  change (map (fun x => x) keys = keys). apply map_id.
Qed.

(** Кодированное расширение по конечной таблице сохраняет старую модель,
    поглощает вход и на каждом выбранном ключе возвращает в точности
    кодированное значение поздней модели. *)
Theorem hm_cover_late_values_extension :
    forall bound level alpha rho base keys rename late,
    symbolic_canonical_shape bound alpha ->
    guided_absorbs rho alpha -> scoped_instance rho ->
    NoDup keys ->
    Forall (fun x => bound <= fst x /\ level <= snd x) keys ->
    let table := hm_cover_late_value_table keys rename late in
    let xs := hm_cover_young_values level (map snd table) in
    let model := hm_constraint_extend (hm_cover_encode_table base xs table) rho in
    scoped_instance model /\ same_below bound model rho /\
    guided_absorbs model alpha /\
    (forall x, ~ In x keys -> model x = rho x) /\
    (forall x, In x keys ->
      model x = hm_cover_encode base xs (instance late (rename x))).
Proof.
  intros bound level alpha rho base keys rename late Canon Abs Scoped Unique Range.
  cbn zeta.
  set (table := hm_cover_late_value_table keys rename late).
  assert (Keys : map fst table = keys).
  { unfold table. apply hm_cover_late_value_table_keys. }
  assert (Above : Forall (fun xt => bound <= fst (fst xt)) table).
  { unfold table, hm_cover_late_value_table. apply Forall_forall.
    intros [x t] Member. apply in_map_iff in Member.
    destruct Member as [y [Equal Used]]. simpl in Equal. inversion Equal; subst x t.
    apply Forall_forall with (x := y) in Range; [tauto|exact Used]. }
  assert (Levels : Forall (fun xt => level <= snd (fst xt)) table).
  { unfold table, hm_cover_late_value_table. apply Forall_forall.
    intros [x t] Member. apply in_map_iff in Member.
    destruct Member as [y [Equal Used]]. simpl in Equal. inversion Equal; subst x t.
    apply Forall_forall with (x := y) in Range; [tauto|exact Used]. }
  pose proof (hm_cover_encoded_extension bound level alpha rho base table
    Canon Abs Scoped Above Levels) as Result.
  cbn zeta in Result. destruct Result as (Scope & Same & AbsModel & Outside & At).
  split; [exact Scope|]. split; [exact Same|]. split; [exact AbsModel|].
  split.
  - intros x NotIn. apply Outside.
    intro InTable. apply NotIn. rewrite <- Keys. exact InTable.
  - intros x Used. apply At.
    + exact (eq_ind_r (fun ys => NoDup ys) Unique Keys).
    + unfold table, hm_cover_late_value_table.
      apply in_map_iff. exists x. auto.
Qed.

(** Конечная поздняя модель даёт scoped-модель исходных уравнений.
    Для каждого фактически прочитанного логического имени требуется
    либо принадлежность таблице, либо явное согласование сохранённого
    порта. Условие на eigen-листья касается только сырых уравнений.
    Эта теорема не подменяет извлечение указанных условий из HM-replay. *)
Theorem hm_cover_encoded_model_from_late :
    forall bound level alpha rho base keys rename late work,
    symbolic_canonical_shape bound alpha ->
    guided_absorbs rho alpha -> scoped_instance rho ->
    NoDup keys ->
    Forall (fun x => bound <= fst x /\ level <= snd x) keys ->
    equations_model late (hm_cover_layout_rename_work rename work) ->
    let table := hm_cover_late_value_table keys rename late in
    let xs := hm_cover_young_values level (map snd table) in
    (forall a b, In (a, b) work ->
      forall x, In x (term_logical_support a ++ term_logical_support b) ->
        In x keys \/
        rho x = hm_cover_encode base xs (instance late (rename x))) ->
    (forall a b, In (a, b) work ->
      forall x, In (hm_cover_eigen x)
        (hm_cover_term_leaves a ++ hm_cover_term_leaves b) ->
        ~ In (hm_cover_eigen x) xs) ->
    exists model,
      scoped_instance model /\ same_below bound model rho /\
      guided_absorbs model alpha /\ equations_model model work /\
      (forall x, ~ In x keys -> model x = rho x) /\
      (forall x, In x keys ->
        model x = hm_cover_encode base xs (instance late (rename x))).
Proof.
  intros bound level alpha rho base keys rename late work Canon Abs Scoped
    Unique Range LateModel. cbn zeta. intros Ports Eigen.
  set (table := hm_cover_late_value_table keys rename late).
  set (xs := hm_cover_young_values level (map snd table)).
  set (model := hm_constraint_extend (hm_cover_encode_table base xs table) rho).
  pose proof (hm_cover_late_values_extension bound level alpha rho base keys
    rename late Canon Abs Scoped Unique Range) as Extension.
  cbn zeta in Extension.
  change (scoped_instance model /\ same_below bound model rho /\
    guided_absorbs model alpha /\
    (forall x, ~ In x keys -> model x = rho x) /\
    (forall x, In x keys ->
      model x = hm_cover_encode base xs (instance late (rename x))))
    in Extension.
  destruct Extension as (ModelScoped & Same & ModelAbs & Outside & At).
  assert (Equations : equations_model model work).
  { eapply hm_cover_encoded_lift_equations; [exact LateModel| |exact Eigen].
    intros a b InWork x Used.
    destruct (Ports a b InWork x Used) as [InKeys|Captured].
    - now apply At.
    - destruct (in_dec variable_eq_dec x keys) as [InKeys|NotInKeys].
      + now apply At.
      + now rewrite Outside by exact NotInKeys. }
  exists model. repeat split; assumption.
Qed.

(** Для сохранённого порта конечное условие моста следует из совпадения
    поздней и исходной моделей на самом порту, неподвижности порта при
    переименовании и ограничения уровня этого конкретного порта.
    На остальные значения исходной модели ограничений не накладывается. *)
Lemma hm_cover_captured_port_agreement :
    forall level values base rho late rename x,
    scoped_instance rho -> snd x <= level ->
    rename x = LVar x -> late x = rho x ->
    rho x = hm_cover_encode base (hm_cover_young_values level values)
      (instance late (rename x)).
Proof.
  intros level values base rho late rename x Scoped Level Fixed Same.
  rewrite Fixed. cbn [instance]. rewrite Same. symmetry.
  now apply hm_cover_young_preserves_port.
Qed.

(** Защита сырых eigen-листьев следует из ограничения их уровней и не
    требует ограничивать уровни логических слотов в тех же термах. *)
Lemma hm_cover_old_eigen_protected :
    forall level values x,
    snd x <= level ->
    ~ In (hm_cover_eigen x) (hm_cover_young_values level values).
Proof.
  intros level values x Old Member.
  pose proof (hm_cover_young_values_levels level values) as Young.
  apply Forall_forall with (x := hm_cover_eigen x) in Young; [|exact Member].
  simpl in Young. lia.
Qed.

(** Одновременная подстановка не удаляет жёсткие eigen-листья исходного
    терма, даже если её образы содержат произвольные дополнительные имена. *)
Lemma hm_cover_raw_eigen_in_instance :
    forall t rho key,
    In (hm_cover_eigen key) (hm_cover_term_leaves t) ->
    In (hm_cover_eigen key) (hm_cover_term_leaves (instance rho t)).
Proof.
  induction t as [x|x|x|c|a IHa b IHb]; intros rho key Used; simpl in *.
  - destruct Used as [Equal|[]]. discriminate.
  - exact Used.
  - destruct x.
  - contradiction.
  - apply in_app_or in Used. apply in_or_app.
    destruct Used as [Left|Right]; [left; now apply IHa|right; now apply IHb].
Qed.

(** Из ограниченности конкретного прочитанного образа следует ограничение
    сырых eigen-листьев. Обратное утверждение для логических имён неверно:
    подстановка может их полностью заменить. *)
Lemma hm_cover_raw_eigen_scope_from_instance :
    forall t rho level key,
    scoped_term level (instance rho t) ->
    In (hm_cover_eigen key) (hm_cover_term_leaves t) ->
    snd key <= level.
Proof.
  intros t rho level key Scoped Used.
  pose proof (hm_cover_raw_eigen_in_instance t rho key Used) as InImage.
  pose proof (hm_cover_scoped_leaf_level (instance rho t) level
    (hm_cover_eigen key) Scoped InImage) as Bound.
  exact Bound.
Qed.

(** Образ любой действительно встречающейся логической переменной
    является подтермом одновременного образа. Поэтому его корректность
    следует из корректности всего образа без ограничений на сам ключ и
    без предположения о глобальной допустимости подстановки. *)
Lemma hm_cover_logical_image_runtime_wf :
    forall t theta bound level x,
    runtime_wf bound level (instance theta t) ->
    In x (term_logical_support t) ->
    runtime_wf bound level (theta x).
Proof.
  induction t as [y|y|y|c|a IHa b IHb];
    intros theta bound level x WF Used; simpl in Used.
  - destruct Used as [Equal|[]]. subst x. exact WF.
  - contradiction.
  - destruct y.
  - contradiction.
  - apply in_app_or in Used. unfold runtime_wf in WF.
    cbn [instance] in WF. destruct WF as [IDs Scope].
    apply ids_below_pair in IDs. simpl in Scope.
    destruct IDs as [IDsA IDsB]. destruct Scope as [ScopeA ScopeB].
    destruct Used as [Left|Right].
    + eapply IHa; [split; eauto|exact Left].
    + eapply IHb; [split; eauto|exact Right].
Qed.

(** Читаемый порт не меняется кодированием, если его образ входит в
    корректный наблюдаемый терм. Уровень самого сырого ключа и
    идентификаторы других образов здесь не ограничиваются. *)
Corollary hm_cover_read_port_encoded_identity :
    forall t theta bound level x base values,
    runtime_wf bound level (instance theta t) ->
    In x (term_logical_support t) ->
    hm_cover_encode base (hm_cover_young_values level values) (theta x) =
      theta x.
Proof.
  intros t theta bound level x base values WF Used.
  pose proof (hm_cover_logical_image_runtime_wf t theta bound level x WF Used)
    as [_ Scoped].
  apply hm_cover_encode_scoped_identity with (level := level);
    [exact Scoped|apply hm_cover_young_values_levels].
Qed.
