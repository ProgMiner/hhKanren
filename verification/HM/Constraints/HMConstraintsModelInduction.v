From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Utils.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  Unification.Unification HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalLookup
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Focus.HMFocusVariable HM.Focus.HMFocusApplication HM.Focus.HMFocusPair
  HM.Focus.HMFocusLambda HM.Focus.HMFocusLet
  HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsWitness
  HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsInduction
  HM.Constraints.HMConstraintsBinding
  HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsComposition
  HM.Constraints.HMConstraintsObservedComposition
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Derived.RuleDerivedGeneralization.

(** Совместимое имя общей тактики для последующих модулей реконструкции. *)
Ltac hm_model_refute_constant_head shape spine Back source :=
  hm_focus_refute_head shape spine Back source.

(** * Модель канонической системы ограничений

    Это обязательство отдельно от структурной связности. Фактический
    вывод остаётся в контексте исходной подстановки [source]; изменяемая
    модель [model] наблюдательно сопоставляется фиксированному стеку.
    При заданных раскладке, ground-выражении, согласованных стеках и
    границах фокусирование извлекает конкретные свидетели из рангового
    вывода. Индукция согласует значения для слотов, чтобы получить модель
    уравнений раскладки. Свидетель открытия квантора — терм, тогда как
    модель назначает термы слотам и удовлетворяет всем уравнениям.
    Безусловное существование модели здесь не утверждается. *)

(** ** Наблюдение типов констант и локальных связываний *)

(** Фокус на статическом факте целой константы возвращает в точности
    её тип. Свидетель квантора извлекается из настоящей обратной цепочки;
    подстановки в его образ не производится. *)
Lemma hm_model_int_focused_type :
    forall h r n level ctx source model names target,
    ranked_uniform_back h r n level ctx Empty_set
      (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_int))
      hm_typeof
      (apply_bound_env closed_environment
        (args3 hint (hm_names names) (subst_logical model target))) ->
    subst_logical model target = tint.
Proof.
  intros h r n level ctx source model names target Back.
  cbn [type_int marked_translate_clause marked_solution_clause] in Back.
  pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
    as View.
  simpl in View. destruct View as (k & w & _ & _ & Fact).
  pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
    as [_ Head].
  simpl in Head.
  rewrite Terms.apply_bound_env_runtime in Head.
  inversion Head. rewrite Terms.apply_bound_env_runtime in H1.
  symmetry. exact H1.
Qed.

(** Аналогичное наблюдение для статического факта булевой константы. *)
Lemma hm_model_bool_focused_type :
    forall h r n level ctx source model names target,
    ranked_uniform_back h r n level ctx Empty_set
      (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_bool))
      hm_typeof
      (apply_bound_env closed_environment
        (args3 hbool (hm_names names) (subst_logical model target))) ->
    subst_logical model target = tbool.
Proof.
  intros h r n level ctx source model names target Back.
  cbn [type_bool marked_translate_clause marked_solution_clause] in Back.
  pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
    as View.
  simpl in View. destruct View as (k & w & _ & _ & Fact).
  pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
    as [_ Head].
  simpl in Head.
  rewrite Terms.apply_bound_env_runtime in Head.
  inversion Head. rewrite Terms.apply_bound_env_runtime in H1.
  symmetry. exact H1.
Qed.

(** Фактная ветвь по заданной позиции получает таблицу из настоящей
    обратной цепочки [binding]. Выбранное фактическое замыкание и весь
    фактический контекст при этом остаются неизменными. *)
Theorem hm_model_binding_linear_fact :
    forall h r n level source model names frames old i key c target
      start stop slots typ,
    scoped_instance model ->
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    nth_error names i = Some key ->
    nth_error frames i = Some (hm_cfact key c) ->
    hm_layout_linear_fact key (marked_env c) (marked_body c) ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    ids_below start target ->
    hm_layout_fact (marked_body c) (marked_env c) key start level =
      Some (stop, slots, typ) ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar key) (subst_logical model target))) ->
    exists table,
      map fst table = slots /\
      Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) table /\
      scoped_instance (hm_constraint_extend table model) /\
      same_below start (hm_constraint_extend table model) model /\
      hm_observed_stack (hm_constraint_extend table model) names frames old /\
      equations_model (hm_constraint_extend table model) [(target, typ)].
Proof.
  intros h r n level source model names frames old i key c target
    start stop slots typ Scoped Stack Lexical NameAt FrameAt Linear Bound
    TargetBound Layout Binding.
  destruct (hm_observed_ranked_binding_origin h r n level source model
    names frames old i key (subst_logical model target) Stack Lexical NameAt Binding)
    as (hb & frame & actual & Height & Selected & Actual & Corresponds & Back).
  rewrite FrameAt in Selected. inversion Selected; subst frame.
  cbn [hm_observed_frame] in Corresponds.
  destruct Corresponds as [_ [_ Observed]].
  eapply hm_observed_linear_fact_model; eauto.
  eapply nth_error_In. exact FrameAt.
Qed.

(** Мономорфное связывание моделируется без новых назначений: точный
    тип извлекается из выбранного фактического атома [binding]. *)
Theorem hm_model_binding_mono :
    forall h r n level source model names frames old i key typ target,
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    nth_error names i = Some key ->
    nth_error frames i = Some (hm_cmono typ) ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar key) (subst_logical model target))) ->
    equations_model model [(target, typ)].
Proof.
  intros h r n level source model names frames old i key typ target
    Stack Lexical NameAt FrameAt Binding.
  destruct (hm_observed_ranked_binding_origin h r n level source model
    names frames old i key (subst_logical model target) Stack Lexical NameAt Binding)
    as (hb & frame & actual & Height & Selected & Actual & Corresponds & Back).
  rewrite FrameAt in Selected. inversion Selected; subst frame.
  cbn [hm_observed_frame] in Corresponds.
  pose proof (hm_layout_mono_back_type hb r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    actual key model typ (subst_logical model target) Corresponds Back) as Equal.
  unfold equations_model. constructor; [exact Equal|constructor].
Qed.

(** ** Граница логических идентификаторов в уравнениях раскладки *)

(** При раскрытии терма логическое имя может прийти только из исходного
    терма либо из значения реально встречающегося связанного имени. *)
Lemma hm_layout_instantiate_logical_bound :
    forall B (t : term B) (env : environment B) bound,
    (forall x, In x (term_logical_support t) -> fst x < bound) ->
    (forall b, In b (term_binder_support t) -> forall x,
      In x (term_logical_support (env b)) -> fst x < bound) ->
    forall x, In x (term_logical_support (apply_bound_env env t)) -> fst x < bound.
Proof.
  intros B t env bound Free Bound x Member.
  destruct (apply_bound_env_logical_origin B t env x Member)
    as [InTerm|[b [InBinders InImage]]].
  - exact (Free x InTerm).
  - exact (Bound b InBinders x InImage).
Qed.

(** Каждое свободное логическое имя в терме входит в общий список ID;
    обратное включение не требуется, поскольку он содержит и eigen-ID. *)
Lemma hm_layout_logical_id_in_term :
    forall (t : runtime_term) x,
    In x (term_logical_support t) -> In (fst x) (term_ids t).
Proof.
  intros t. induction t; intros x Used; simpl in *; try contradiction.
  - destruct Used as [Equal|Impossible]; [subst x; now left|contradiction].
  - apply in_app_or in Used. apply in_or_app.
    destruct Used as [Left|Right]; [left; now apply IHt1|right; now apply IHt2].
Qed.

(** Линейный телескоп факта сохраняет границу читаемых им логических
    имён; при открытии каждого квантора единственное новое имя — слот
    текущей позиции, строго меньшей следующей границы. *)
Lemma hm_layout_fact_logical_bound :
    forall B (c : marked_clause B) env key start level stop slots typ,
    hm_layout_fact c env key start level = Some (stop, slots, typ) ->
    (forall x, In x (hm_fact_closure_support c env) -> fst x < start) ->
    forall x, In x (term_logical_support typ) -> fst x < stop.
Proof.
  intros B c. induction c; intros env key start level stop slots typ Run Bound x Used;
    cbn [hm_layout_fact] in Run; try discriminate.
  - destruct (Nat.eq_dec n hm_binding); [|discriminate].
    destruct (apply_bound_env env t) as [v|v|v|v|a b] eqn:Head; try discriminate.
    destruct a as [v|v|v|v|a1 a2]; try discriminate.
    destruct (variable_eq_dec v key); [|discriminate].
    inversion Run; subst stop slots typ.
    assert (HeadBound : forall y, In y (term_logical_support (apply_bound_env env t)) ->
        fst y < start).
    { eapply hm_layout_instantiate_logical_bound.
      - intros y Y. apply Bound. unfold hm_fact_closure_support. simpl.
        apply in_or_app. now left.
      - intros name BMember y Y. apply Bound. unfold hm_fact_closure_support. simpl.
        apply in_or_app. right. apply in_flat_map. exists name. auto. }
    apply HeadBound. rewrite Head. simpl. exact Used.
  - destruct (hm_layout_fact c (extend_environment (LVar (start, level)) env)
      key (S start) level) as [[[next rest] result]|] eqn:Inner;
      try discriminate.
    inversion Run; subst stop slots typ.
    eapply IHc; [exact Inner| |exact Used].
    intros y Y. unfold hm_fact_closure_support in Y. apply in_app_or in Y.
    destruct Y as [Clause|Env].
    + assert (Old : In y (hm_fact_closure_support (MDForall c) env)).
      { unfold hm_fact_closure_support. simpl. apply in_or_app. now left. }
      specialize (Bound y Old). lia.
    + apply in_flat_map in Env. destruct Env as ([b|] & BMember & Y).
      * assert (Old : In y (hm_fact_closure_support (MDForall c) env)).
        { unfold hm_fact_closure_support. simpl. apply in_or_app. right.
          apply in_flat_map. exists b. split.
          - now apply Utils.outer_binder_support_some.
          - exact Y. }
        specialize (Bound y Old). simpl in Y. lia.
      * simpl in Y. destruct Y as [Equal|Impossible];
          [subst y; simpl; lia|contradiction].
Qed.

(** Логические имена сырых уравнений layout ограничены конечным
    диапазоном построения, если исходный порт и читаемые кадры ограничены
    начальной границей. Эта формулировка не ограничивает образы модели и
    не заявляет аналогичной границы для eigen-имён. *)
Theorem hm_layout_raw_logical_support_bound :
    forall frames expr target start level out,
    hm_layout_expr frames expr target start level out ->
    (forall x, In x (term_logical_support target) -> fst x < start) ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    forall x, In x (hm_equations_support (hm_layout_work out)) ->
      fst x < hm_layout_stop out.
Proof.
  intros frames expr target start level out Layout.
  induction Layout using hm_layout_expr_ind;
    intros TargetBound FrameBound z Member.
  - unfold hm_equations_support in Member. simpl in Member.
    repeat rewrite app_nil_r in Member. now apply TargetBound.
  - unfold hm_equations_support in Member. simpl in Member.
    repeat rewrite app_nil_r in Member. now apply TargetBound.
  - (* Мономорфный тип считывается из соответствующего кадра. *)
    assert (MonoSupport : forall fs j u z',
      nth_error fs j = Some (hm_cmono u) ->
      In z' (term_logical_support u) ->
      In z' (hm_observed_frames_support fs)).
    { induction fs as [|frame rest IH]; intros [|j] u' z' At Used;
        simpl in At; try discriminate.
      - inversion At; subst frame. simpl. apply in_or_app. now left.
      - destruct frame; simpl; try (apply in_or_app; right);
          eapply IH; eauto. }
    unfold hm_equations_support in Member. simpl in Member.
    rewrite app_nil_r in Member. apply in_app_or in Member.
    destruct Member as [Used|Used].
    + now apply TargetBound.
    + apply FrameBound. eapply MonoSupport; eauto.
  - (* Тело фактной схемы раскрывается свежими слотами телескопа. *)
    unfold hm_equations_support in Member. simpl in Member.
    rewrite app_nil_r in Member. apply in_app_or in Member.
    destruct Member as [Target|Fact].
    + pose proof (hm_layout_fact_slot_range _ _ _ _ _ _ _ _ _ H1)
        as (End & IDs & Levels).
      specialize (TargetBound z Target). simpl. lia.
    + eapply hm_layout_fact_logical_bound; [exact H1| |exact Fact].
      intros y Used. apply FrameBound.
      eapply hm_observed_fact_support_in_frames.
      * eapply nth_error_In. exact H.
      * exact Used.
  - (* Закон разворачивает точный RHS в сохранённом суффиксе. *)
    eapply IHLayout; [exact TargetBound| |exact Member].
    assert (Incl : forall pre y,
      In y (hm_observed_frames_support older) ->
      In y (hm_observed_frames_support (pre ++ hm_claw value :: older))).
    { induction pre as [|frame rest IH]; intros y Used; simpl; auto.
      destruct frame; simpl; try (apply in_or_app; right); now apply IH. }
    intros y Used. apply FrameBound. now apply Incl.
  - (* Оба порта λ предшествуют интервалу тела. *)
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout) as [EndInner IDsInner].
    assert (InnerPort : forall y,
      In y (term_logical_support (LVar (S start, level) : runtime_term)) ->
      fst y < S (S start)).
    { intros y Used. simpl in Used. destruct Used as [Equal|Impossible];
        [subst y; simpl; lia|contradiction]. }
    assert (InnerFrames : forall y,
      In y (hm_observed_frames_support
        (hm_cmono (LVar (start, level)) :: stack)) -> fst y < S (S start)).
    { intros y Used. simpl in Used. destruct Used as [Equal|Used].
      - subst y. simpl. lia.
      - specialize (FrameBound y Used). lia. }
    change (In z
      ((term_logical_support typ ++
        [(start, level); (S start, level)]) ++
        hm_equations_support (hm_layout_work inner))) in Member.
    apply in_app_or in Member. destruct Member as [Head|Inner].
    + apply in_app_or in Head. destruct Head as [Target|Slots].
      * specialize (TargetBound z Target). simpl. lia.
      * simpl in Slots. destruct Slots as [Equal|[Equal|Impossible]];
          [subst z; simpl; lia|subst z; simpl; lia|contradiction].
    + exact (IHLayout InnerPort InnerFrames z Inner).
  - (* Общий порт применения предшествует обоим интервалам. *)
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout1) as [EndLeft IDsLeft].
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout2) as [EndRight IDsRight].
    assert (LeftPort : forall y,
      In y (term_logical_support (tarrow (LVar (start, level)) typ)) ->
      fst y < S start).
    { intros y Used. cbn [tarrow term_logical_support term_fold] in Used.
      destruct Used as [Equal|Used].
      - subst y. simpl. lia.
      - specialize (TargetBound y Used). lia. }
    assert (LeftFrames : forall y,
      In y (hm_observed_frames_support stack) -> fst y < S start).
    { intros y Used. specialize (FrameBound y Used). lia. }
    assert (RightPort : forall y,
      In y (term_logical_support (LVar (start, level) : runtime_term)) ->
      fst y < hm_layout_stop left).
    { intros y Used. simpl in Used. destruct Used as [Equal|Impossible];
        [subst y; simpl; lia|contradiction]. }
    assert (RightFrames : forall y,
      In y (hm_observed_frames_support stack) ->
      fst y < hm_layout_stop left).
    { intros y Used. specialize (FrameBound y Used). lia. }
    change (In z (hm_equations_support
      (hm_layout_work left ++ hm_layout_work right))) in Member.
    unfold hm_equations_support in Member. rewrite flat_map_app in Member.
    apply in_app_or in Member. destruct Member as [Left|Right].
    + specialize (IHLayout1 LeftPort LeftFrames z Left). simpl. lia.
    + exact (IHLayout2 RightPort RightFrames z Right).
  - (* Два порта пары предшествуют обоим интервалам. *)
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout1) as [EndLeft IDsLeft].
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout2) as [EndRight IDsRight].
    assert (LeftPort : forall z',
      In z' (term_logical_support (LVar (start, level) : runtime_term)) ->
      fst z' < S (S start)).
    { intros z' Used. simpl in Used. destruct Used as [Equal|Impossible];
        [subst z'; simpl; lia|contradiction]. }
    assert (LeftFrames : forall z',
      In z' (hm_observed_frames_support stack) -> fst z' < S (S start)).
    { intros z' Used. specialize (FrameBound z' Used). lia. }
    assert (RightPort : forall z',
      In z' (term_logical_support (LVar (S start, level) : runtime_term)) ->
      fst z' < hm_layout_stop left).
    { intros z' Used. simpl in Used. destruct Used as [Equal|Impossible];
        [subst z'; simpl; lia|contradiction]. }
    assert (RightFrames : forall z',
      In z' (hm_observed_frames_support stack) -> fst z' < hm_layout_stop left).
    { intros z' Used. specialize (FrameBound z' Used). lia. }
    change (In z
      ((term_logical_support typ ++ [(start, level); (S start, level)]) ++
       hm_equations_support (hm_layout_work left ++ hm_layout_work right)))
      in Member.
    apply in_app_or in Member. destruct Member as [Head|Branches].
    + apply in_app_or in Head. destruct Head as [Target|Ports].
      * specialize (TargetBound z Target). simpl. lia.
      * simpl in Ports. destruct Ports as [Equal|[Equal|Impossible]];
          [subst z; simpl; lia|subst z; simpl; lia|contradiction].
    + unfold hm_equations_support in Branches.
      rewrite flat_map_app in Branches. apply in_app_or in Branches.
      destruct Branches as [Left|Right].
      * specialize (IHLayout1 LeftPort LeftFrames z Left). simpl. lia.
      * exact (IHLayout2 RightPort RightFrames z Right).
  - (* RHS и тело [let] получают последовательные интервалы. *)
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout1) as [EndFirst IDsFirst].
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout2) as [EndSecond IDsSecond].
    assert (FirstPort : forall y,
      In y (term_logical_support (LVar (start, S level) : runtime_term)) ->
      fst y < S start).
    { intros y Used. simpl in Used. destruct Used as [Equal|Impossible];
        [subst y; simpl; lia|contradiction]. }
    assert (FirstFrames : forall y,
      In y (hm_observed_frames_support stack) -> fst y < S start).
    { intros y Used. specialize (FrameBound y Used). lia. }
    assert (SecondPort : forall y,
      In y (term_logical_support typ) -> fst y < hm_layout_stop first).
    { intros y Used. specialize (TargetBound y Used). lia. }
    assert (SecondFrames : forall y,
      In y (hm_observed_frames_support (hm_claw value :: stack)) ->
      fst y < hm_layout_stop first).
    { intros y Used. simpl in Used. specialize (FrameBound y Used). lia. }
    change (In z (hm_equations_support
      (hm_layout_work first ++ hm_layout_work second))) in Member.
    unfold hm_equations_support in Member. rewrite flat_map_app in Member.
    apply in_app_or in Member. destruct Member as [First|Second].
    + specialize (IHLayout1 FirstPort FirstFrames z First). simpl. lia.
    + exact (IHLayout2 SecondPort SecondFrames z Second).
Qed.

(** ** Построение модели по индукции над раскладкой *)

(** Таблица содержит ровно слоты данного layout в их порядке.
    Каждое значение допустимо на уровне своего слота, а единая модель
    решает все уравнения и сохраняет старые ID и наблюдательный стек.
    Ограничиваются сырые целевой терм и поддержка чтения кадров, но не
    образы произвольной исходной модели. Доказательство рассматривает
    каждый конструктор layout и извлекает необходимые свидетели из
    фактического чистого рангового вывода. *)
Theorem hm_observed_canonical_layout_model :
    forall source h r n level model names frames old e target start out,
    scoped_instance model ->
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression e ->
    ids_below start target ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 e (hm_names names) (subst_logical model target))) ->
    hm_layout_expr frames e target start level out ->
    exists table,
      map fst table = hm_layout_slots out /\
      Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) table /\
      scoped_instance (hm_constraint_extend table model) /\
      same_below start (hm_constraint_extend table model) model /\
      hm_observed_stack (hm_constraint_extend table model) names frames old /\
      equations_model (hm_constraint_extend table model) (hm_layout_work out).
Proof.
  intros source h r n level model names frames old e target start out
    Scoped Stack Lexical Linear Ground TargetBound FrameBound Derivation Layout.
  revert source h r n model names old Scoped Stack Lexical Linear Ground
    TargetBound FrameBound Derivation.
  induction Layout using hm_layout_expr_ind;
    intros source h r n model names old Scoped Stack Lexical
    Linear Ground TargetBound FrameBound Derivation.
  - (* Целая константа и пустая таблица. *)
    pose proof (hm_ranked_constant_typing_observe false h r n level source
      names old (subst_logical model typ) Lexical Derivation) as Equal.
    simpl in Equal.
    exists []. simpl. repeat split; auto.
    unfold equations_model. constructor; [|constructor].
    simpl. exact Equal.
  - (* Булева константа и пустая таблица. *)
    pose proof (hm_ranked_constant_typing_observe true h r n level source
      names old (subst_logical model typ) Lexical Derivation) as Equal.
    simpl in Equal.
    exists []. simpl. repeat split; auto.
    unfold equations_model. constructor; [|constructor].
    simpl. exact Equal.
  - (* Мономорфный кадр: точный тип фактического связывания. *)
    destruct (hm_ranked_variable_typing_observe h r n level source
        names old (hm_index i) (subst_logical model typ) Lexical Derivation)
        as (hk & rl & rb & w & Less & Rank & Witness &
            LookupClosed & BindingClosed).
      assert (Spec : hm_lookup_context_spec
        (old ++ marked_solution_context source
          (marked_translate_context hm_context))).
      { apply hm_lexical_lookup_context. intros c Member.
        destruct (hm_lexical_stack_keyed names old Lexical c Member)
          as (key & InNames & Keyed). now exists key. }
      destruct (hm_ranked_lookup_nth hk rl n level _ names i w Spec LookupClosed)
        as (key & At & Name). subst w.
      pose proof (hm_model_binding_mono hk rb n level source model names stack
        old i key u typ Stack Lexical At H BindingClosed) as Equal.
      exists []. simpl. repeat split; auto.

  - (* Линейный факт: таблица реальных свидетелей всех кванторов. *)
    destruct (hm_ranked_variable_typing_observe h r n level source
        names old (hm_index i) (subst_logical model typ) Lexical Derivation)
        as (hk & rl & rb & w & Less & Rank & Witness &
            LookupClosed & BindingClosed).
      assert (Spec : hm_lookup_context_spec
        (old ++ marked_solution_context source
          (marked_translate_context hm_context))).
      { apply hm_lexical_lookup_context. intros d Member.
        destruct (hm_lexical_stack_keyed names old Lexical d Member)
          as (key' & InNames & Keyed). now exists key'. }
      destruct (hm_ranked_lookup_nth hk rl n level _ names i w Spec LookupClosed)
        as (key' & At & Name). subst w.
      assert (Keys : key' = key).
      { destruct (hm_observed_stack_position model names stack old Stack i key'
          At) as (frame & actual & Frame & Actual & Corresponds).
        rewrite H in Frame. inversion Frame; subst frame.
        cbn [hm_observed_frame] in Corresponds.
        destruct Corresponds as [Key _]. now symmetry. }
      subst key'.
      exact (hm_model_binding_linear_fact hk rb n level source model names
        stack old i key c typ start stop slots u Scoped Stack Lexical At H H0
        FrameBound TargetBound H1 BindingClosed).

  - (* Закон: replay точного RHS в сохранённом старом стеке. *)
    assert (LawPosition :
      nth_error (prefix ++ hm_claw value :: older) i = Some (hm_claw value)).
    { rewrite <- H. apply Utils.nth_error_after_prefix. }
    destruct (hm_observed_stack_law_origin model
      names (prefix ++ hm_claw value :: older) old Stack i value LawPosition)
      as (keys & saved & prefix' & suffix & later & tail & key & actual &
        Names & KeysLen & Frames & PrefixLen & Old & LaterLen & TailStack & Law).
    assert (Suffix : suffix = older).
    { destruct (Utils.list_split_unique hm_constraint_frame prefix prefix'
        (hm_claw value) (hm_claw value) older suffix ltac:(lia) Frames)
        as [_ Equal]. symmetry. exact Equal. }
    subst suffix.
    assert (TailLexical : hm_lexical_stack saved tail).
    { pose proof (hm_lexical_stack_split_tail keys later saved tail key actual
        ltac:(lia) ltac:(rewrite <- Names, <- Old; exact Lexical)) as Pair.
      exact (proj1 Pair). }
    assert (TailLinear : hm_layout_stack_linear older).
    { intros k c Member. apply Linear. apply in_or_app. right. simpl. auto. }
    assert (TailBound : forall x,
      In x (hm_observed_frames_support older) -> fst x < start).
    { assert (Incl : forall pre x,
        In x (hm_observed_frames_support older) ->
        In x (hm_observed_frames_support (pre ++ hm_claw value :: older))).
      { induction pre as [|frame rest IH]; intros x Member; simpl; auto.
        destruct frame; simpl; try (apply in_or_app; right); now apply IH. }
      intros x Member. apply FrameBound. now apply Incl. }
    assert (GroundRHS : hm_ground_expression value).
    { destruct actual as [B c env]. simpl in Law.
      unfold HMConstraintsExtraction.hm_lexical_law_at in Law.
      destruct c; simpl in Law; tauto. }
    assert (SavedRHS : exists hs rs,
      ranked_uniform hs rs n level
        (tail ++ marked_solution_context source
          (marked_translate_context hm_context)) Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names saved) (subst_logical model typ)))).
    {
      assert (KeyAt : nth_error names i = Some key).
      { rewrite Names, <- KeysLen. apply Utils.nth_error_after_prefix. }
      destruct (hm_ranked_variable_typing_observe h r n level source
        names old (hm_index i) (subst_logical model typ) Lexical Derivation)
        as (hk & rl & rb & w & Less & Rank & Witness &
            LookupClosed & BindingClosed).
      assert (Spec : hm_lookup_context_spec
          (old ++ marked_solution_context source
            (marked_translate_context hm_context))).
        { apply hm_lexical_lookup_context. intros d Member.
          destruct (hm_lexical_stack_keyed names old Lexical d Member)
            as (key' & InNames & Keyed). now exists key'. }
        destruct (hm_ranked_lookup_nth hk rl n level _ names i w Spec
          LookupClosed) as (found & FoundAt & Name). subst w.
        rewrite KeyAt in FoundAt. inversion FoundAt; subst found.
        destruct (hm_observed_ranked_binding_origin hk rb n level source model
          names (prefix ++ hm_claw value :: older) old i key
          (subst_logical model typ) Stack Lexical KeyAt BindingClosed)
          as (backheight & frame & selected & BH & FrameAt & ActualAt &
            Corresponds & SelectedBack).
        assert (ActualPosition : nth_error old i = Some actual).
        { rewrite Old, <- LaterLen. apply Utils.nth_error_after_prefix. }
        rewrite ActualPosition in ActualAt. inversion ActualAt; subst selected.
        destruct (hm_fixed_law_back_observe backheight rb n level _
          (marked_binders actual) (marked_env actual) (marked_body actual)
          hm_binding (Con (EVar key) (subst_logical model typ)) SelectedBack
          saved key value Law)
          as (w & subheight & GroundValue & LessHeight & Pred & Target & RHS).
        inversion Target; subst w.
        assert (KeyFresh : ~ In key saved).
        { pose proof (hm_lexical_stack_split_tail keys later saved tail key actual
            ltac:(lia) ltac:(rewrite <- Names, <- Old; exact Lexical)) as Pair.
          exact (proj2 Pair). }
        assert (LawShape : hm_lexical_law saved key
          (marked_env actual) (marked_body actual)).
        { now apply hm_lexical_law_at_lexical with (value := value). }
        assert (LaterFresh : forall d, In d (later ++ [actual]) ->
          exists k, ~ In k saved /\
            hm_environment_keyed_tree k (marked_env d) (marked_body d)).
        { intros d Member.
          eapply (hm_lexical_law_reclassify_later names old [] later keys saved
            tail actual key Lexical Names Old); [lia|exact KeyFresh|
              exact LawShape| |exact Member].
          intros d' Empty. contradiction. }
        assert (ContextEq :
          old ++ marked_solution_context source (marked_translate_context hm_context) =
          (later ++ [actual]) ++ tail ++
            marked_solution_context source (marked_translate_context hm_context)).
        { rewrite Old. repeat rewrite <- app_assoc. reflexivity. }
        rewrite ContextEq in RHS.
        exists subheight, rb.
        eapply hm_constraint_rhs_replay_verified; eauto.

    }
    destruct SavedRHS as (hs & rs & RHS).
    destruct (IHLayout source hs rs n model saved tail Scoped TailStack
      TailLexical TailLinear GroundRHS TargetBound TailBound RHS)
      as (table & Slots & Values & Extended & Same & Observed & Work).
    exists table. repeat split; auto.
    eapply hm_observed_stack_change_model; [exact Stack|].
    intros x Member. symmetry. apply Same. now apply FrameBound.
  - (* λ: два слота и мономорфный кадр для тела. *)
    destruct (hm_lexical_typeof_program_focus h r n level source [] names old
      Empty_set closed_environment
      (args3 (hlam body) (hm_names names) (subst_logical model typ))
      Lexical ltac:(intros d Member; contradiction) Derivation)
      as (hb & d & Height & Program & Back).
    simpl in Back. unfold hm_typing_clauses in Program. simpl in Program.
    destruct Program as [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
      try contradiction; subst d.
    + cbn [type_int marked_translate_clause marked_solution_clause] in Back.
      pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
        as View.
      simpl in View. destruct View as (k & w & _ & _ & Fact).
      pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
        as [_ Head]. simpl in Head. cbn [hlam] in Head. discriminate.
    + cbn [type_bool marked_translate_clause marked_solution_clause] in Back.
      pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
        as View.
      simpl in View. destruct View as (k & w & _ & _ & Fact).
      pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
        as [_ Head]. simpl in Head. cbn [hlam] in Head. discriminate.
    + hm_focus_refute_head (@hm_variable_rule_shape)
        hm_type_var_guarded_spine Back source.
    + destruct (hm_ranked_lambda_focus_observe hb r n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context)) source _ Back)
        as (B & env & bodyName & ns & result & w1 & w2 & h3 & h4 & h5 & re & rf &
            Head & Less & H4 & H5 & Rank & W1 & W2 & EqView & ContextWF &
            EnvWF & Forall & TypeProof).
      rewrite Terms.apply_bound_env_runtime in Head.
      cbn [args3 hlam apply_bound_env] in Head.
      repeat rewrite Terms.apply_bound_env_runtime in Head.
      assert (BodyValue : env bodyName = body).
      { unfold args3, hlam in Head. simpl in Head. now inversion Head. }
      assert (NamesEnv : env ns = hm_names names).
      { unfold args3 in Head. simpl in Head. now inversion Head. }
      assert (Result : env result = subst_logical model typ).
      { unfold args3 in Head. simpl in Head. now inversion Head. }
      rewrite Result in EqView.
      assert (OldWF : context_wf n level (erase_context old)).
      { unfold erase_context in *. rewrite map_app in ContextWF.
        apply Forall_app in ContextWF. tauto. }
      assert (FreshKey : ~ In (n, S level) names).
      { eapply hm_lexical_stack_fresh_eigen; eauto. }
      set (parent := [((start, level), w1); ((S start, level), w2)]).
      set (base := hm_constraint_extend parent model).
      assert (ParentUnique : NoDup (map fst parent)).
      { unfold parent. simpl. constructor.
        - intros [Equal|Impossible]; [inversion Equal; lia|contradiction].
        - constructor; [simpl; tauto|constructor]. }
      assert (BaseScoped : scoped_instance base).
      { unfold base, parent. apply hm_constraint_extend_scoped; [exact Scoped|].
        constructor; [exact (proj2 W1)|].
        constructor; [exact (proj2 W2)|constructor]. }
      assert (BaseStack : hm_observed_stack base names stack old).
      { unfold base, parent. apply hm_observed_stack_extend; [exact Stack|].
        intros z Member. simpl. intros [Equal|[Equal|Impossible]];
          [subst z|subst z|contradiction];
          specialize (FrameBound _ Member); simpl in FrameBound; lia. }
      assert (BaseTarget : subst_logical base typ = subst_logical model typ).
      { unfold base, parent.
        apply hm_constraint_extend_old_term with (n := start);
          [repeat constructor; simpl; lia|exact TargetBound]. }
      assert (BaseFirst : base (start, level) = w1).
      { unfold base. eapply hm_constraint_extend_lookup; [exact ParentUnique|].
        unfold parent. now left. }
      assert (BaseSecond : base (S start, level) = w2).
      { unfold base. eapply hm_constraint_extend_lookup; [exact ParentUnique|].
        unfold parent. right. now left. }
      set (localenv := extend_environment (EVar (n, S level))
        (extend_environment w2 (extend_environment w1 env))).
      set (local :=
        {| marked_binders := option (option (option B));
           marked_body := MDAtom hm_binding
             (Con (BVar None) (BVar (Some (Some None))));
           marked_env := localenv |}).
      assert (NextStack : hm_observed_stack base ((n, S level) :: names)
        (hm_cmono (LVar (start, level)) :: stack) (local :: old)).
      { eapply hm_observed_stack_mono; [exact BaseStack|exact FreshKey|].
        unfold local, localenv.
        eapply hm_constraint_lambda_mono with (b := None); [reflexivity|].
        simpl. now rewrite BaseFirst. }
      assert (NextLexical : hm_lexical_stack ((n, S level) :: names)
        (local :: old)).
      { unfold local, localenv. eapply hm_lexical_push_lambda with (b := None);
          [exact Lexical|exact FreshKey|reflexivity]. }
      assert (NextLinear : hm_layout_stack_linear
        (hm_cmono (LVar (start, level)) :: stack)).
      { intros key c Member. simpl in Member. destruct Member as [E|Member];
          [discriminate|now apply Linear]. }
      assert (GroundBody : hm_ground_expression body).
      { destruct (hm_lambda_head_decode B env bodyName ns result (hlam body)
          names (subst_logical model typ) Ground Head) as [GroundBody _].
        now rewrite BodyValue in GroundBody. }
      assert (BodyPort : ids_below (S (S start)) (LVar (S start, level))).
      { unfold ids_below. simpl. intros z [Equal|Impossible];
          [subst z; lia|contradiction]. }
      assert (BodyFrames : forall z,
        In z (hm_observed_frames_support
          (hm_cmono (LVar (start, level)) :: stack)) -> fst z < S (S start)).
      { intros z Used. simpl in Used. destruct Used as [Equal|Used].
        - subst z. simpl. lia.
        - specialize (FrameBound z Used). lia. }
      assert (BodyClosed : ranked_uniform h5 rf (S n) (S level)
        ((local :: old) ++
          marked_solution_context source (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 body (hm_names ((n, S level) :: names))
          (subst_logical base (LVar (S start, level)))))).
      { change (ranked_uniform h5 rf (S n) (S level)
          ((local :: old) ++
            marked_solution_context source (marked_translate_context hm_context))
          (option (option (option B))) localenv
          (MGAtom hm_typeof
            (args3 (BVar (Some (Some (Some bodyName))))
              (hcons (BVar None) (BVar (Some (Some (Some ns)))))
              (BVar (Some None))))) in TypeProof.
        eapply hm_ranked_atom_instantiate_transport; [|exact TypeProof].
        rewrite Terms.apply_bound_env_runtime. unfold localenv. simpl.
        now rewrite BodyValue, NamesEnv, BaseSecond. }
      destruct (IHLayout source h5 rf (S n) base ((n, S level) :: names)
        (local :: old) BaseScoped NextStack NextLexical NextLinear GroundBody
        BodyPort BodyFrames BodyClosed)
        as (child & ChildSlots & ChildValues & ChildScoped & ChildSame &
            ChildStack & ChildWork).
      pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout)
        as [ChildUnique ChildRange].
      assert (ParentBelow : forall z, In z (map fst parent) ->
        fst z < S (S start)).
      { unfold parent. simpl. intros z [Equal|[Equal|Impossible]];
          [subst z; simpl; lia|subst z; simpl; lia|contradiction]. }
      assert (ParentFresh : forall z, In z (map fst parent) ->
        ~ In z (map fst child)).
      { intros z InParent InChild. rewrite ChildSlots in InChild.
        apply Forall_forall with (x := z) in ChildRange; [|exact InChild].
        specialize (ParentBelow z InParent). lia. }
      assert (Pointwise : forall z,
        hm_constraint_extend (parent ++ child) model z =
        hm_constraint_extend child base z).
      { intros z. rewrite hm_extend_append.
        destruct (in_dec variable_eq_dec z (map fst parent)) as [InParent|Outside].
        - assert (Fresh : ~ In z (map fst child)) by now apply ParentFresh.
          apply in_map_iff in InParent.
          destruct InParent as ([slot val] & Equal & Member). simpl in Equal.
          subst slot.
          rewrite (hm_constraint_extend_lookup parent _ z val ParentUnique Member).
          rewrite hm_constraint_extend_outside by exact Fresh.
          unfold base. symmetry. now apply hm_constraint_extend_lookup.
        - rewrite hm_constraint_extend_outside by exact Outside.
          apply hm_extend_same_point. unfold base. symmetry.
          now apply hm_constraint_extend_outside. }
      assert (HeadModel : equations_model (hm_constraint_extend child base)
        [(typ, tarrow (LVar (start, level)) (LVar (S start, level)))]).
      { unfold equations_model. constructor; [|constructor]. simpl.
        change (subst_logical (hm_constraint_extend child base) typ =
          tarrow (hm_constraint_extend child base (start, level))
            (hm_constraint_extend child base (S start, level))).
        rewrite (ChildSame (start, level) ltac:(simpl; lia)).
        rewrite (ChildSame (S start, level) ltac:(simpl; lia)).
        rewrite BaseFirst, BaseSecond.
        rewrite (subst_logical_same_below (S (S start))
          (hm_constraint_extend child base) base typ
          (ids_below_mono start (S (S start)) typ ltac:(lia) TargetBound)
          ChildSame).
        now rewrite BaseTarget. }
      exists (parent ++ child). split.
      * unfold parent. simpl. now rewrite ChildSlots.
      * split.
        -- apply Forall_app. split.
           ++ unfold parent. constructor; [exact (proj2 W1)|].
              constructor; [exact (proj2 W2)|constructor].
           ++ exact ChildValues.
        -- split.
           ++ intros z. rewrite Pointwise. apply ChildScoped.
           ++ split.
              ** intros z Below. rewrite Pointwise.
                 rewrite (ChildSame z ltac:(lia)).
                 unfold base, parent. apply hm_constraint_extend_outside.
                 simpl. intros [Equal|[Equal|Impossible]];
                   [subst z; simpl in Below; lia|subst z; simpl in Below; lia|contradiction].
              ** split.
                 --- eapply hm_observed_stack_change_model; [exact BaseStack|].
                     intros z Used. rewrite Pointwise.
                     symmetry. apply ChildSame. specialize (FrameBound z Used). lia.
                 --- assert (ParentWork : equations_model
                       (hm_constraint_extend (parent ++ child) model)
                       [(typ, tarrow (LVar (start, level))
                         (LVar (S start, level)))]).
                     { eapply hm_equations_model_support; [|exact HeadModel].
                       intros z _. symmetry. apply Pointwise. }
                     unfold equations_model in ParentWork |- *. constructor.
                     +++ inversion ParentWork. assumption.
                     +++ eapply hm_equations_model_support; [|exact ChildWork].
                         intros z _. symmetry. apply Pointwise.
    + hm_focus_refute_head (@hm_application_rule_shape)
        hm_type_app_guarded_spine Back source.
    + hm_focus_refute_head (@hm_pair_rule_shape)
        hm_type_pair_guarded_spine Back source.
    + hm_focus_refute_head (@hm_let_rule_shape)
        hm_type_let_guarded_spine Back source.
  - (* Применение: один общий слот и последовательная композиция. *)
    destruct (hm_lexical_typeof_program_focus h r n level source [] names old
      Empty_set closed_environment
      (args3 (happ f x) (hm_names names) (subst_logical model typ))
      Lexical ltac:(intros d Member; contradiction) Derivation)
      as (hb & d & Height & Program & Back).
    simpl in Back. unfold hm_typing_clauses in Program. simpl in Program.
    destruct Program as [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
      try contradiction; subst d.
    + cbn [type_int marked_translate_clause marked_solution_clause] in Back.
      pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
        as View.
      simpl in View. destruct View as (k & w & _ & _ & Fact).
      pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
        as [_ Head]. simpl in Head. cbn [happ] in Head. discriminate.
    + cbn [type_bool marked_translate_clause marked_solution_clause] in Back.
      pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
        as View.
      simpl in View. destruct View as (k & w & _ & _ & Fact).
      pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
        as [_ Head]. simpl in Head. cbn [happ] in Head. discriminate.
    + hm_focus_refute_head (@hm_variable_rule_shape)
        hm_type_var_guarded_spine Back source.
    + hm_focus_refute_head (@hm_lambda_rule_shape)
        hm_type_lam_guarded_spine Back source.
    + destruct (hm_ranked_application_focus_observe hb r n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context)) source _ Back)
        as (f' & x' & names' & typ' & w & hc & rl & rr & Head & Less &
            Rank & Witness & LeftClosed & RightClosed).
      rewrite Terms.apply_bound_env_runtime in Head.
      unfold args3, happ in Head. simpl in Head.
      injection Head as Hf Hx Hnames Htyp.
      subst f' x' names' typ'.
      rewrite !Terms.apply_bound_env_runtime
        in LeftClosed, RightClosed.
      set (base := hm_constraint_extend [((start, level), w)] model).
      assert (BaseScoped : scoped_instance base).
      { unfold base. apply hm_constraint_extend_scoped; [exact Scoped|].
        constructor; [exact (proj2 Witness)|constructor]. }
      assert (BaseStack : hm_observed_stack base names stack old).
      { unfold base. apply hm_observed_stack_extend; [exact Stack|].
        intros z Member. simpl. intros [Equal|Impossible]; [|contradiction].
        subst z. specialize (FrameBound (start, level) Member). simpl in *.
        lia. }
      assert (BaseTarget : subst_logical base typ = subst_logical model typ).
      { unfold base. apply hm_constraint_extend_old_term with (n := start);
          [constructor; [simpl; lia|constructor]|exact TargetBound]. }
      assert (BaseSlot : base (start, level) = w).
      { unfold base. change
          ((if variable_eq_dec (start, level) (start, level)
            then w else model (start, level)) = w).
        destruct (variable_eq_dec (start, level) (start, level));
          [reflexivity|contradiction]. }
      destruct (hm_ground_application_parts f x Ground) as [GroundF GroundX].
      assert (LeftBase : ranked_uniform hc rl n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context)) Empty_set closed_environment
        (MGAtom hm_typeof
          (args3 f (hm_names names)
            (subst_logical base (tarrow (LVar (start, level)) typ))))).
      { change (ranked_uniform hc rl n level
          (old ++ marked_solution_context source
            (marked_translate_context hm_context)) Empty_set closed_environment
          (MGAtom hm_typeof
            (args3 f (hm_names names)
              (tarrow (base (start, level)) (subst_logical base typ))))).
        rewrite BaseSlot, BaseTarget. exact LeftClosed. }
      assert (ArrowBound :
        ids_below (S start) (tarrow (LVar (start, level)) typ)).
      { unfold ids_below, tarrow. simpl. intros j [Equal|Member].
        - subst j. lia.
        - specialize (TargetBound j Member). lia. }
      assert (BaseFrameBound : forall z,
        In z (hm_observed_frames_support stack) -> fst z < S start).
      { intros z Member. specialize (FrameBound z Member). lia. }
      destruct (IHLayout1 source hc rl n base names old BaseScoped BaseStack
        Lexical Linear GroundF ArrowBound BaseFrameBound LeftBase)
        as (first & FirstSlots & FirstValues & FirstScoped & FirstSame &
            FirstStack & FirstWork).
      pose proof (hm_layout_expr_segment _ _ _ _ _ _ Layout1) as Segment.
      destruct Segment as [LeftStop LeftIDs].
      assert (SlotBound : ids_below (hm_layout_stop left) (LVar (start, level))).
      { unfold ids_below. simpl. intros z [Equal|Impossible];
          [subst z; lia|contradiction]. }
      assert (NextFrameBound : forall z,
        In z (hm_observed_frames_support stack) ->
        fst z < hm_layout_stop left).
      { intros z Member. specialize (FrameBound z Member). lia. }
      assert (RightAfter : ranked_uniform hc rr n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context)) Empty_set closed_environment
        (MGAtom hm_typeof (args3 x (hm_names names)
          (subst_logical (hm_constraint_extend first base) (LVar (start, level)))))).
      { change (ranked_uniform hc rr n level
          (old ++ marked_solution_context source
            (marked_translate_context hm_context)) Empty_set closed_environment
          (MGAtom hm_typeof (args3 x (hm_names names)
            (hm_constraint_extend first base (start, level))))).
        rewrite (FirstSame (start, level) ltac:(simpl; lia)), BaseSlot.
        exact RightClosed. }
      destruct (IHLayout2 source hc rr n (hm_constraint_extend first base)
        names old FirstScoped FirstStack Lexical Linear GroundX SlotBound
        NextFrameBound RightAfter)
        as (second & SecondSlots & SecondValues & SecondScoped & SecondSame &
            SecondStack & SecondWork).
      pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout1)
        as [LeftUnique LeftRange].
      pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout2)
        as [RightUnique RightRange].
      assert (FirstIDs : hm_assign_ids first = map fst (hm_layout_slots left)).
      { unfold hm_assign_ids. rewrite <- FirstSlots, map_map. reflexivity. }
      assert (SecondIDs : hm_assign_ids second = map fst (hm_layout_slots right)).
      { unfold hm_assign_ids. rewrite <- SecondSlots, map_map. reflexivity. }
      assert (UniqueFirst : NoDup (hm_assign_ids first)).
      { now rewrite FirstIDs. }
      assert (UniqueSecond : NoDup (hm_assign_ids second)).
      { now rewrite SecondIDs. }
      assert (Disjoint : forall id, In id (hm_assign_ids second) ->
        ~ In id (hm_assign_ids first)).
      { intros id InSecond InFirst. rewrite FirstIDs in InFirst.
        rewrite SecondIDs in InSecond.
        apply in_map_iff in InFirst. destruct InFirst as (a & A & InA).
        apply in_map_iff in InSecond. destruct InSecond as (b & EqB & InB).
        apply Forall_forall with (x := a) in LeftRange; [|exact InA].
        apply Forall_forall with (x := b) in RightRange; [|exact InB].
        lia. }
      assert (ExactSlots :
        map fst (((start, level), w) :: first ++ second) =
          (start, level) :: hm_layout_slots left ++ hm_layout_slots right).
      { change ((start, level) :: map fst (first ++ second) =
          (start, level) :: hm_layout_slots left ++ hm_layout_slots right).
        now rewrite map_app, FirstSlots, SecondSlots. }
      assert (LeftRaw : forall z,
        In z (hm_equations_support (hm_layout_work left)) ->
        fst z < hm_layout_stop left).
      { eapply hm_layout_raw_logical_support_bound; [exact Layout1| |exact BaseFrameBound].
        intros z Used. apply ArrowBound.
        now apply hm_layout_logical_id_in_term. }
      assert (RightFresh : forall z,
        In z (hm_equations_support (hm_layout_work left)) ->
        ~ In (fst z) (hm_assign_ids second)).
      { intros z Used InSecond.
        specialize (LeftRaw z Used). rewrite SecondIDs in InSecond.
        apply in_map_iff in InSecond. destruct InSecond as (slot & Eq & Member).
        apply Forall_forall with (x := slot) in RightRange; [|exact Member].
        lia. }
      assert (ChildrenAbove : Forall
        (fun xt => S start <= fst (fst xt)) (second ++ first)).
      { apply Forall_forall. intros [slot value] Member.
        apply in_app_or in Member. destruct Member as [InSecond|InFirst].
        - assert (InSlot : In slot (hm_layout_slots right)).
          { rewrite <- SecondSlots. apply in_map_iff.
            exists (slot, value). split; [reflexivity|exact InSecond]. }
          apply Forall_forall with (x := slot) in RightRange; [|exact InSlot].
          simpl. lia.
        - assert (InSlot : In slot (hm_layout_slots left)).
          { rewrite <- FirstSlots. apply in_map_iff.
            exists (slot, value). split; [reflexivity|exact InFirst]. }
          apply Forall_forall with (x := slot) in LeftRange; [|exact InSlot].
          simpl. lia. }
      assert (ChildrenScoped : Forall
        (fun xt => scoped_term (snd (fst xt)) (snd xt)) (second ++ first)).
      { apply Forall_app. auto. }
      pose proof (hm_observed_compose_sequential base (S start) names stack old
        first second (hm_layout_work left) (hm_layout_work right) []
        BaseScoped BaseStack UniqueFirst UniqueSecond Disjoint ChildrenAbove
        ChildrenScoped RightFresh BaseFrameBound
        ltac:(intros z Impossible; contradiction) FirstWork SecondWork)
        as Combined.
      destruct Combined as (CombinedScoped & CombinedSame & CombinedStack &
        CombinedWork & CombinedUnique & CombinedPorts & CombinedPoint).
      assert (ParentFresh : ~ In (start, level) (map fst (second ++ first))).
      { intro InParent. apply in_map_iff in InParent.
        destruct InParent as ([slot value] & Equal & Member).
        simpl in Equal. subst slot.
        apply Forall_forall with (x := ((start, level), value))
          in ChildrenAbove; [simpl in ChildrenAbove; lia|exact Member]. }
      assert (Swap : forall z,
        hm_constraint_extend (first ++ second) model z =
        hm_constraint_extend (second ++ first) model z).
      { intros z. destruct (in_dec Nat.eq_dec (fst z) (hm_assign_ids second))
          as [InSecond|NotSecond].
        - assert (NotFirst : ~ In (fst z) (hm_assign_ids first)).
          { now apply Disjoint. }
           transitivity (hm_constraint_extend second model z).
           + now apply hm_extend_append_right_point.
           + symmetry. now apply hm_extend_append_left_point.
         - transitivity (hm_constraint_extend first model z).
           + now apply hm_extend_append_left_point.
           + symmetry. now apply hm_extend_append_right_point. }
      assert (Pointwise : forall z,
        hm_constraint_extend (((start, level), w) :: first ++ second) model z =
        hm_constraint_extend (second ++ first) base z).
      { intros z. change
          ((if variable_eq_dec z (start, level) then w
            else hm_constraint_extend (first ++ second) model z) =
            hm_constraint_extend (second ++ first) base z).
        destruct (variable_eq_dec z (start, level)) as [Equal|Different].
        - subst z. rewrite hm_constraint_extend_outside by exact ParentFresh.
          symmetry. exact BaseSlot.
        - rewrite Swap. apply hm_extend_same_point.
          unfold base. change (model z =
            if variable_eq_dec z (start, level) then w else model z).
          destruct (variable_eq_dec z (start, level)); [contradiction|reflexivity]. }
      exists (((start, level), w) :: first ++ second).
      split; [exact ExactSlots|]. split.
      * constructor; [exact (proj2 Witness)|]. apply Forall_app. auto.
      * split.
        -- intros z. rewrite Pointwise. apply CombinedScoped.
        -- split.
            ++ intros z Below. rewrite Pointwise.
               etransitivity; [exact (CombinedSame z ltac:(lia))|].
              unfold base. apply hm_constraint_extend_outside.
              simpl. intros [Equal|Impossible]; [|contradiction].
              subst z. simpl in Below. lia.
           ++ split.
              ** eapply hm_observed_stack_change_model; [exact CombinedStack|].
                 intros z _. symmetry. apply Pointwise.
              ** eapply hm_equations_model_support; [|exact CombinedWork].
                 intros z _. symmetry. apply Pointwise.
    + hm_focus_refute_head (@hm_pair_rule_shape)
        hm_type_pair_guarded_spine Back source.
    + hm_focus_refute_head (@hm_let_rule_shape)
        hm_type_let_guarded_spine Back source.
  - (* Пара: два порта и последовательная композиция. *)
    destruct (hm_lexical_typeof_program_focus h r n level source [] names old
      Empty_set closed_environment
      (args3 (hpair x y) (hm_names names) (subst_logical model typ))
      Lexical ltac:(intros d Member; contradiction) Derivation)
      as (hb & d & Height & Program & Back).
    simpl in Back. unfold hm_typing_clauses in Program. simpl in Program.
    destruct Program as [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
      try contradiction; subst d.
    + cbn [type_int marked_translate_clause marked_solution_clause] in Back.
      pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
        as View.
      simpl in View. destruct View as (k & w & _ & _ & Fact).
      pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
        as [_ Head]. simpl in Head. cbn [hpair] in Head. discriminate.
    + cbn [type_bool marked_translate_clause marked_solution_clause] in Back.
      pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
        as View.
      simpl in View. destruct View as (k & w & _ & _ & Fact).
      pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
        as [_ Head]. simpl in Head. cbn [hpair] in Head. discriminate.
    + hm_focus_refute_head (@hm_variable_rule_shape)
        hm_type_var_guarded_spine Back source.
    + hm_focus_refute_head (@hm_lambda_rule_shape)
        hm_type_lam_guarded_spine Back source.
    + hm_focus_refute_head (@hm_application_rule_shape)
        hm_type_app_guarded_spine Back source.
    + destruct (hm_ranked_pair_focus_observe hb r n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context)) source _ Back)
        as (lhs & rhs & ns & result & w1 & w2 & h3 & h4 & re & rp & rl & rr &
            Head & Less & H4 & Rank3 & Rank4 & W1 & W2 & EqView &
            LeftClosed & RightClosed).
      rewrite Terms.apply_bound_env_runtime in Head.
      unfold args3, hpair in Head. simpl in Head.
      injection Head as HL HR HN HT.
      subst lhs rhs ns result.
      rewrite !Terms.apply_bound_env_runtime
        in EqView, LeftClosed, RightClosed.
      rewrite !Terms.apply_bound_env_runtime in RightClosed.
      set (parent := [((start, level), w1); ((S start, level), w2)]).
      set (base := hm_constraint_extend parent model).
      assert (ParentUnique : NoDup (map fst parent)).
      { unfold parent. simpl. constructor.
        - intros [Equal|Impossible]; [inversion Equal; lia|contradiction].
        - constructor; [simpl; tauto|constructor]. }
      assert (BaseScoped : scoped_instance base).
      { unfold base, parent. apply hm_constraint_extend_scoped; [exact Scoped|].
        constructor; [exact (proj2 W1)|].
        constructor; [exact (proj2 W2)|constructor]. }
      assert (BaseStack : hm_observed_stack base names stack old).
      { unfold base, parent. apply hm_observed_stack_extend; [exact Stack|].
        intros z Member. simpl. intros [Equal|[Equal|Impossible]];
          [subst z|subst z|contradiction];
          specialize (FrameBound _ Member); simpl in FrameBound; lia. }
      assert (BaseTarget : subst_logical base typ = subst_logical model typ).
      { unfold base, parent.
        apply hm_constraint_extend_old_term with (n := start);
          [repeat constructor; simpl; lia|exact TargetBound]. }
      assert (BaseFirst : base (start, level) = w1).
      { unfold base. eapply hm_constraint_extend_lookup; [exact ParentUnique|].
        unfold parent. now left. }
      assert (BaseSecond : base (S start, level) = w2).
      { unfold base. eapply hm_constraint_extend_lookup; [exact ParentUnique|].
        unfold parent. right. now left. }
      destruct (hm_ground_pair_parts x y Ground) as [GroundX GroundY].
      assert (FirstPort : ids_below (S (S start)) (LVar (start, level))).
      { unfold ids_below. simpl. intros z [Equal|Impossible];
          [subst z; lia|contradiction]. }
      assert (FirstFrames : forall z,
        In z (hm_observed_frames_support stack) -> fst z < S (S start)).
      { intros z Member. specialize (FrameBound z Member). lia. }
      assert (FirstProof : ranked_uniform h4 rl n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context)) Empty_set closed_environment
        (MGAtom hm_typeof
          (args3 x (hm_names names) (subst_logical base (LVar (start, level)))))).
      { change (ranked_uniform h4 rl n level
          (old ++ marked_solution_context source
            (marked_translate_context hm_context)) Empty_set closed_environment
          (MGAtom hm_typeof (args3 x (hm_names names) (base (start, level))))).
        now rewrite BaseFirst. }
      destruct (IHLayout1 source h4 rl n base names old BaseScoped BaseStack
        Lexical Linear GroundX FirstPort FirstFrames FirstProof)
        as (first & FirstSlots & FirstValues & FirstScoped & FirstSame &
            FirstStack & FirstWork).
      pose proof (hm_layout_expr_segment _ _ _ _ _ _ Layout1) as Segment.
      destruct Segment as [LeftStop LeftIDs].
      assert (SecondPort : ids_below (hm_layout_stop left) (LVar (S start, level))).
      { unfold ids_below. simpl. intros z [Equal|Impossible];
          [subst z; lia|contradiction]. }
      assert (SecondFrames : forall z,
        In z (hm_observed_frames_support stack) -> fst z < hm_layout_stop left).
      { intros z Member. specialize (FrameBound z Member). lia. }
      assert (SecondProof : ranked_uniform h4 rr n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context)) Empty_set closed_environment
        (MGAtom hm_typeof (args3 y (hm_names names)
          (subst_logical (hm_constraint_extend first base) (LVar (S start, level)))))).
      { change (ranked_uniform h4 rr n level
          (old ++ marked_solution_context source
            (marked_translate_context hm_context)) Empty_set closed_environment
          (MGAtom hm_typeof (args3 y (hm_names names)
            (hm_constraint_extend first base (S start, level))))).
        rewrite (FirstSame (S start, level) ltac:(simpl; lia)), BaseSecond.
        exact RightClosed. }
      destruct (IHLayout2 source h4 rr n (hm_constraint_extend first base)
        names old FirstScoped FirstStack Lexical Linear GroundY SecondPort
        SecondFrames SecondProof)
        as (second & SecondSlots & SecondValues & SecondScoped & SecondSame &
            SecondStack & SecondWork).
      pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout1)
        as [LeftUnique LeftRange].
      pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout2)
        as [RightUnique RightRange].
      assert (FirstIDs : hm_assign_ids first = map fst (hm_layout_slots left)).
      { unfold hm_assign_ids. rewrite <- FirstSlots, map_map. reflexivity. }
      assert (SecondIDs : hm_assign_ids second = map fst (hm_layout_slots right)).
      { unfold hm_assign_ids. rewrite <- SecondSlots, map_map. reflexivity. }
      assert (UniqueFirst : NoDup (hm_assign_ids first)).
      { now rewrite FirstIDs. }
      assert (UniqueSecond : NoDup (hm_assign_ids second)).
      { now rewrite SecondIDs. }
      assert (Disjoint : forall id, In id (hm_assign_ids second) ->
        ~ In id (hm_assign_ids first)).
      { intros id InSecond InFirst. rewrite FirstIDs in InFirst.
        rewrite SecondIDs in InSecond.
        apply in_map_iff in InFirst. destruct InFirst as (a & EqA & InA).
        apply in_map_iff in InSecond. destruct InSecond as (b & EqB & InB).
        apply Forall_forall with (x := a) in LeftRange; [|exact InA].
        apply Forall_forall with (x := b) in RightRange; [|exact InB].
        lia. }
      assert (LeftRaw : forall z,
        In z (hm_equations_support (hm_layout_work left)) ->
        fst z < hm_layout_stop left).
      { eapply hm_layout_raw_logical_support_bound;
          [exact Layout1| |exact FirstFrames].
        intros z Used. apply FirstPort. now apply hm_layout_logical_id_in_term. }
      assert (RightFresh : forall z,
        In z (hm_equations_support (hm_layout_work left)) ->
        ~ In (fst z) (hm_assign_ids second)).
      { intros z Used InSecond. specialize (LeftRaw z Used).
        rewrite SecondIDs in InSecond. apply in_map_iff in InSecond.
        destruct InSecond as (slot & Equal & Member).
        apply Forall_forall with (x := slot) in RightRange; [|exact Member]. lia. }
      assert (ChildrenAbove : Forall
        (fun xt => S (S start) <= fst (fst xt)) (second ++ first)).
      { apply Forall_forall. intros [slot val] Member.
        apply in_app_or in Member. destruct Member as [InSecond|InFirst].
        - assert (InSlot : In slot (hm_layout_slots right)).
          { rewrite <- SecondSlots. apply in_map_iff.
            exists (slot, val). auto. }
          apply Forall_forall with (x := slot) in RightRange; [|exact InSlot].
          simpl. lia.
        - assert (InSlot : In slot (hm_layout_slots left)).
          { rewrite <- FirstSlots. apply in_map_iff.
            exists (slot, val). auto. }
          apply Forall_forall with (x := slot) in LeftRange; [|exact InSlot].
          simpl. lia. }
      assert (ChildrenScoped : Forall
        (fun xt => scoped_term (snd (fst xt)) (snd xt)) (second ++ first)).
      { apply Forall_app. auto. }
      pose proof (hm_observed_compose_sequential base (S (S start))
        names stack old first second (hm_layout_work left)
        (hm_layout_work right) [] BaseScoped BaseStack UniqueFirst UniqueSecond
        Disjoint ChildrenAbove ChildrenScoped RightFresh FirstFrames
        ltac:(intros z Impossible; contradiction) FirstWork SecondWork)
        as Combined.
      destruct Combined as (CombinedScoped & CombinedSame & CombinedStack &
        CombinedWork & CombinedUnique & CombinedPorts & CombinedPoint).
      assert (ParentBelow : forall z, In z (map fst parent) ->
        fst z < S (S start)).
      { unfold parent. simpl. intros z [Equal|[Equal|Impossible]];
          [subst z; simpl; lia|subst z; simpl; lia|contradiction]. }
      assert (ParentFresh : forall z, In z (map fst parent) ->
        ~ In z (map fst (second ++ first))).
      { intros z InParent InChildren. apply in_map_iff in InChildren.
        destruct InChildren as ([slot val] & Equal & Member). simpl in Equal.
        subst slot. apply Forall_forall with (x := (z, val)) in ChildrenAbove;
          [|exact Member]. specialize (ParentBelow z InParent). simpl in *. lia. }
      assert (Swap : forall z,
        hm_constraint_extend (first ++ second) model z =
        hm_constraint_extend (second ++ first) model z).
       { intros z. destruct (in_dec Nat.eq_dec (fst z) (hm_assign_ids second))
           as [InSecond|NotSecond].
         - assert (NotFirst : ~ In (fst z) (hm_assign_ids first)).
           { now apply Disjoint. }
           transitivity (hm_constraint_extend second model z).
           + now apply hm_extend_append_right_point.
           + symmetry. now apply hm_extend_append_left_point.
         - transitivity (hm_constraint_extend first model z).
           + now apply hm_extend_append_left_point.
           + symmetry. now apply hm_extend_append_right_point. }
      assert (Pointwise : forall z,
        hm_constraint_extend (parent ++ first ++ second) model z =
        hm_constraint_extend (second ++ first) base z).
      { intros z. rewrite hm_extend_append.
        destruct (in_dec variable_eq_dec z (map fst parent)) as [InParent|Outside].
        - assert (Fresh : ~ In z (map fst (second ++ first))).
          { now apply ParentFresh. }
          apply in_map_iff in InParent.
          destruct InParent as ([slot val] & Equal & Member). simpl in Equal.
          subst slot.
          rewrite (hm_constraint_extend_lookup parent _ z val ParentUnique Member).
          rewrite hm_constraint_extend_outside by exact Fresh.
          unfold base. symmetry.
          now apply hm_constraint_extend_lookup.
        - rewrite hm_constraint_extend_outside by exact Outside.
          rewrite Swap. apply hm_extend_same_point.
          unfold base. symmetry. now apply hm_constraint_extend_outside. }
      assert (HeadModel : equations_model
        (hm_constraint_extend (second ++ first) base)
        [(typ, tpair (LVar (start, level)) (LVar (S start, level)))]).
      { unfold equations_model. constructor; [|constructor]. simpl.
        change (subst_logical (hm_constraint_extend (second ++ first) base) typ =
          tpair (hm_constraint_extend (second ++ first) base (start, level))
            (hm_constraint_extend (second ++ first) base (S start, level))).
         assert (FirstPoint :
           hm_constraint_extend (second ++ first) base (start, level) =
           base (start, level)) by (apply CombinedSame; simpl; lia).
         assert (SecondPoint :
           hm_constraint_extend (second ++ first) base (S start, level) =
           base (S start, level)) by (apply CombinedSame; simpl; lia).
         rewrite FirstPoint, SecondPoint.
        rewrite BaseFirst, BaseSecond.
        rewrite (subst_logical_same_below start
          (hm_constraint_extend (second ++ first) base) model typ TargetBound).
        - exact EqView.
         - intros z Below.
           etransitivity; [exact (CombinedSame z ltac:(lia))|].
          unfold base. apply hm_constraint_extend_outside.
          unfold parent. simpl. intros [Equal|[Equal|Impossible]];
            [subst z; simpl in Below; lia|subst z; simpl in Below; lia|contradiction]. }
      exists (parent ++ first ++ second). split.
      * unfold parent. simpl. now rewrite map_app, FirstSlots, SecondSlots.
      * split.
        -- apply Forall_app. split.
           ++ unfold parent. constructor; [exact (proj2 W1)|].
              constructor; [exact (proj2 W2)|constructor].
           ++ apply Forall_app. auto.
        -- split.
           ++ intros z. rewrite Pointwise. apply CombinedScoped.
           ++ split.
              ** intros z Below. rewrite Pointwise.
                  etransitivity; [exact (CombinedSame z ltac:(lia))|].
                 unfold base. apply hm_constraint_extend_outside.
                 unfold parent. simpl. intros [Equal|[Equal|Impossible]];
                   [subst z; simpl in Below; lia|subst z; simpl in Below; lia|contradiction].
              ** split.
                 --- eapply hm_observed_stack_change_model;
                       [exact CombinedStack|].
                     intros z _. symmetry. apply Pointwise.
                 --- assert (ParentWork : equations_model
                       (hm_constraint_extend (parent ++ first ++ second) model)
                       [(typ, tpair (LVar (start, level))
                         (LVar (S start, level)))]).
                     { eapply hm_equations_model_support; [|exact HeadModel].
                       intros z _. symmetry. apply Pointwise. }
                     unfold equations_model in ParentWork |- *.
                     constructor.
                     +++ inversion ParentWork. assumption.
                     +++ eapply hm_equations_model_support; [|exact CombinedWork].
                         intros z _. symmetry. apply Pointwise.
    + hm_focus_refute_head (@hm_let_rule_shape)
        hm_type_let_guarded_spine Back source.
  - (* let: сохранённый RHS и контекст производной rule. *)
    destruct (hm_lexical_typeof_program_focus h r n level source [] names old
      Empty_set closed_environment
      (args3 (hlet value body) (hm_names names) (subst_logical model typ))
      Lexical ltac:(intros d Member; contradiction) Derivation)
      as (hb & d & Height & Program & Back).
    simpl in Back. unfold hm_typing_clauses in Program. simpl in Program.
    destruct Program as [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
      try contradiction; subst d.
    + cbn [type_int marked_translate_clause marked_solution_clause] in Back.
      pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
        as View.
      simpl in View. destruct View as (k & w & _ & _ & Fact).
      pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
        as [_ Head]. simpl in Head. cbn [hlet] in Head. discriminate.
    + cbn [type_bool marked_translate_clause marked_solution_clause] in Back.
      pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
        as View.
      simpl in View. destruct View as (k & w & _ & _ & Fact).
      pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
        as [_ Head]. simpl in Head. cbn [hlet] in Head. discriminate.
    + hm_focus_refute_head (@hm_variable_rule_shape)
        hm_type_var_guarded_spine Back source.
    + hm_focus_refute_head (@hm_lambda_rule_shape)
        hm_type_lam_guarded_spine Back source.
    + hm_focus_refute_head (@hm_application_rule_shape)
        hm_type_app_guarded_spine Back source.
    + hm_focus_refute_head (@hm_pair_rule_shape)
        hm_type_pair_guarded_spine Back source.
    + destruct (hm_ranked_let_focus_observe hb r n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context)) source _ Back)
        as (B & env & v & b & ns & result & k & h1 & h2 & hc & rq & rk & w &
            Head & Less & H1 & H2 & HeightRule & Rank & LessQ & LessK &
            ContextWF & EnvWF & Body & Witness & Query & Cont).
      rewrite Terms.apply_bound_env_runtime in Head.
      cbn [args3 hlet apply_bound_env] in Head.
      repeat rewrite Terms.apply_bound_env_runtime in Head.
      assert (ValueEnv : env v = value).
      { unfold args3, hlet in Head. simpl in Head. now inversion Head. }
      assert (BodyEnv : env b = body).
      { unfold args3, hlet in Head. simpl in Head. now inversion Head. }
      assert (NamesEnv : env ns = hm_names names).
      { unfold args3 in Head. simpl in Head. now inversion Head. }
      assert (Result : env result = subst_logical model typ).
      { unfold args3 in Head. simpl in Head. now inversion Head. }
      set (e2 := extend_environment w (extend_environment (EVar (n, S level)) env)).
      set (law := marked_law 1
        (MGAtom hm_typeof
          (args3 (BVar (Some (Some (Some v))))
            (BVar (Some (Some (Some ns)))) (BVar None)))
        (MDAtom hm_binding (Con (BVar (Some (Some None))) (BVar None)))).
      set (local := {| marked_binders := option (option B);
        marked_body := law; marked_env := e2 |}).
      assert (OldWF : context_wf n level (erase_context old)).
      { unfold erase_context in *. rewrite map_app in ContextWF.
        apply Forall_app in ContextWF. tauto. }
      assert (FreshKey : ~ In (n, S level) names).
      { eapply hm_lexical_stack_fresh_eigen; eauto. }
      assert (GroundValue : hm_ground_expression value).
      { destruct (hm_let_head_decode B env v b ns result (hlet value body)
          names (subst_logical model typ) Ground Head) as (GV & _ & _).
        now rewrite ValueEnv in GV. }
      assert (GroundBody : hm_ground_expression body).
      { destruct (hm_let_head_decode B env v b ns result (hlet value body)
          names (subst_logical model typ) Ground Head) as (_ & GB & _).
        now rewrite BodyEnv in GB. }
      assert (LawAt : HMConstraintsExtraction.hm_lexical_law_at
        names (n, S level) value (marked_env local) (marked_body local)).
       { unfold local, law, e2. cbn [marked_env marked_body].
        eapply hm_marked_rule_law_lexical_at
          with (value := BVar (Some (Some v)))
               (names := BVar (Some (Some ns))) (b := Some None) (F := value);
          simpl; eauto. }
      assert (LawShape : hm_lexical_law names (n, S level)
        (marked_env local) (marked_body local)).
      { eapply hm_lexical_law_at_lexical. exact LawAt. }
      assert (QueryClosed : ranked_uniform (S hc) rq (S n) (S level)
        (old ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names names) w))).
      { eapply hm_ranked_atom_instantiate_transport; [|exact Query].
        rewrite Terms.apply_bound_env_runtime. simpl.
        now rewrite ValueEnv, NamesEnv. }
      assert (BodyClosed : ranked_uniform hc rk (S n) (S level)
        ((local :: old) ++
          marked_solution_context source (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof
          (args3 body (hm_names ((n, S level) :: names)) (subst_logical model typ)))).
      { change (ranked_uniform hc rk (S n) (S level)
          ((local :: old) ++
            marked_solution_context source (marked_translate_context hm_context))
          (option (option B)) e2
          (MGAtom hm_typeof
            (args3 (BVar (Some (Some b)))
              (hcons (BVar (Some None)) (BVar (Some (Some ns))))
              (BVar (Some (Some result)))))) in Cont.
        eapply hm_ranked_atom_instantiate_transport; [|exact Cont].
        rewrite Terms.apply_bound_env_runtime. unfold e2. simpl.
        now rewrite BodyEnv, NamesEnv, Result. }
      set (parent := [((start, S level), w)]).
      set (base := hm_constraint_extend parent model).
      assert (BaseScoped : scoped_instance base).
      { unfold base, parent. apply hm_constraint_extend_scoped; [exact Scoped|].
        constructor; [exact (proj2 Witness)|constructor]. }
      assert (BaseStack : hm_observed_stack base names stack old).
      { unfold base, parent. apply hm_observed_stack_extend; [exact Stack|].
        intros z Member. simpl. intros [Equal|Impossible]; [|contradiction].
        subst z. specialize (FrameBound (start, S level) Member).
        simpl in FrameBound. lia. }
      assert (BaseTarget : subst_logical base typ = subst_logical model typ).
      { unfold base, parent. apply hm_constraint_extend_old_term with (n := start);
          [constructor; [simpl; lia|constructor]|exact TargetBound]. }
      assert (BaseSlot : base (start, S level) = w).
      { unfold base, parent. change
          ((if variable_eq_dec (start, S level) (start, S level)
            then w else model (start, S level)) = w).
        destruct (variable_eq_dec (start, S level) (start, S level));
          [reflexivity|contradiction]. }
      assert (FirstPort : ids_below (S start) (LVar (start, S level))).
      { unfold ids_below. simpl. intros z [Equal|Impossible];
          [subst z; lia|contradiction]. }
      assert (FirstFrames : forall z,
        In z (hm_observed_frames_support stack) -> fst z < S start).
      { intros z Used. specialize (FrameBound z Used). lia. }
      assert (FirstProof : ranked_uniform (S hc) rq (S n) (S level)
        (old ++ marked_solution_context source
          (marked_translate_context hm_context)) Empty_set closed_environment
        (MGAtom hm_typeof
          (args3 value (hm_names names) (subst_logical base (LVar (start, S level)))))).
      { change (ranked_uniform (S hc) rq (S n) (S level)
          (old ++ marked_solution_context source
            (marked_translate_context hm_context)) Empty_set closed_environment
          (MGAtom hm_typeof (args3 value (hm_names names) (base (start, S level))))).
        now rewrite BaseSlot. }
      destruct (IHLayout1 source (S hc) rq (S n) base names old BaseScoped
        BaseStack Lexical Linear GroundValue FirstPort FirstFrames FirstProof)
        as (firstTable & FirstSlots & FirstValues & FirstScoped & FirstSame &
            FirstStack & FirstWork).
      assert (NextStack : hm_observed_stack (hm_constraint_extend firstTable base)
        ((n, S level) :: names) (hm_claw value :: stack) (local :: old)).
      { now apply hm_observed_stack_law. }
      assert (NextLexical : hm_lexical_stack ((n, S level) :: names) (local :: old)).
      { apply hm_lexical_push; auto. }
      assert (NextLinear : hm_layout_stack_linear (hm_claw value :: stack)).
      { intros key c Member. simpl in Member. destruct Member as [E|Member];
          [discriminate|now apply Linear]. }
      pose proof (hm_layout_expr_segment _ _ _ _ _ _ Layout1) as Segment.
      destruct Segment as [FirstStop FirstIDs].
      assert (SecondPort : ids_below (hm_layout_stop first) typ).
      { eapply ids_below_mono; [|exact TargetBound]. lia. }
      assert (SecondFrames : forall z,
        In z (hm_observed_frames_support (hm_claw value :: stack)) ->
        fst z < hm_layout_stop first).
      { intros z Used. simpl in Used. specialize (FrameBound z Used). lia. }
      assert (FirstTarget :
        subst_logical (hm_constraint_extend firstTable base) typ = subst_logical model typ).
      { rewrite (subst_logical_same_below (S start)
          (hm_constraint_extend firstTable base) base typ
          (ids_below_mono start (S start) typ ltac:(lia) TargetBound) FirstSame).
        exact BaseTarget. }
      assert (SecondProof : ranked_uniform hc rk (S n) (S level)
        ((local :: old) ++
          marked_solution_context source (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 body (hm_names ((n, S level) :: names))
          (subst_logical (hm_constraint_extend firstTable base) typ)))).
      { now rewrite FirstTarget. }
      destruct (IHLayout2 source hc rk (S n) (hm_constraint_extend firstTable base)
        ((n, S level) :: names) (local :: old) FirstScoped NextStack NextLexical
        NextLinear GroundBody SecondPort SecondFrames SecondProof)
        as (secondTable & SecondSlots & SecondValues & SecondScoped & SecondSame &
            SecondStack & SecondWork).
      pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout1)
        as [FirstUnique FirstRange].
      pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout2)
        as [SecondUnique SecondRange].
      assert (FirstTableIDs :
        hm_assign_ids firstTable = map fst (hm_layout_slots first)).
      { unfold hm_assign_ids. rewrite <- FirstSlots, map_map. reflexivity. }
      assert (SecondTableIDs :
        hm_assign_ids secondTable = map fst (hm_layout_slots second)).
      { unfold hm_assign_ids. rewrite <- SecondSlots, map_map. reflexivity. }
      assert (UniqueFirst : NoDup (hm_assign_ids firstTable)).
      { now rewrite FirstTableIDs. }
      assert (UniqueSecond : NoDup (hm_assign_ids secondTable)).
      { now rewrite SecondTableIDs. }
      assert (Disjoint : forall id, In id (hm_assign_ids secondTable) ->
        ~ In id (hm_assign_ids firstTable)).
      { intros id InSecond InFirst. rewrite FirstTableIDs in InFirst.
        rewrite SecondTableIDs in InSecond.
        apply in_map_iff in InFirst. destruct InFirst as (a & EqA & InA).
        apply in_map_iff in InSecond. destruct InSecond as (b' & EqB & InB).
        apply Forall_forall with (x := a) in FirstRange; [|exact InA].
        apply Forall_forall with (x := b') in SecondRange; [|exact InB]. lia. }
      assert (FirstRaw : forall z,
        In z (hm_equations_support (hm_layout_work first)) ->
        fst z < hm_layout_stop first).
      { eapply hm_layout_raw_logical_support_bound; [exact Layout1| |exact FirstFrames].
        intros z Used. apply FirstPort. now apply hm_layout_logical_id_in_term. }
      assert (SecondFresh : forall z,
        In z (hm_equations_support (hm_layout_work first)) ->
        ~ In (fst z) (hm_assign_ids secondTable)).
      { intros z Used InSecond. specialize (FirstRaw z Used).
        rewrite SecondTableIDs in InSecond. apply in_map_iff in InSecond.
        destruct InSecond as (slot & Equal & Member).
        apply Forall_forall with (x := slot) in SecondRange; [|exact Member]. lia. }
      assert (ChildrenAbove : Forall
        (fun xt => S start <= fst (fst xt)) (secondTable ++ firstTable)).
      { apply Forall_forall. intros [slot val] Member.
        apply in_app_or in Member. destruct Member as [InSecond|InFirst].
        - assert (InSlot : In slot (hm_layout_slots second)).
          { rewrite <- SecondSlots. apply in_map_iff. exists (slot, val). auto. }
          apply Forall_forall with (x := slot) in SecondRange; [|exact InSlot].
          simpl. lia.
        - assert (InSlot : In slot (hm_layout_slots first)).
          { rewrite <- FirstSlots. apply in_map_iff. exists (slot, val). auto. }
          apply Forall_forall with (x := slot) in FirstRange; [|exact InSlot].
          simpl. lia. }
      assert (ChildrenScoped : Forall
        (fun xt => scoped_term (snd (fst xt)) (snd xt))
        (secondTable ++ firstTable)).
      { apply Forall_app. auto. }
      pose proof (hm_observed_compose_sequential base (S start) names stack old
        firstTable secondTable (hm_layout_work first) (hm_layout_work second) []
        BaseScoped BaseStack UniqueFirst UniqueSecond Disjoint ChildrenAbove
        ChildrenScoped SecondFresh FirstFrames
        ltac:(intros z Impossible; contradiction) FirstWork SecondWork)
        as Combined.
      destruct Combined as (CombinedScoped & CombinedSame & CombinedStack &
        CombinedWork & CombinedUnique & CombinedPorts & CombinedPoint).
      assert (ParentFresh :
        ~ In (start, S level) (map fst (secondTable ++ firstTable))).
      { intro InParent. apply in_map_iff in InParent.
        destruct InParent as ([slot val] & Equal & Member).
        simpl in Equal. subst slot.
        apply Forall_forall with (x := ((start, S level), val))
          in ChildrenAbove; [simpl in ChildrenAbove; lia|exact Member]. }
      assert (Swap : forall z,
        hm_constraint_extend (firstTable ++ secondTable) model z =
        hm_constraint_extend (secondTable ++ firstTable) model z).
      { intros z. destruct
          (in_dec Nat.eq_dec (fst z) (hm_assign_ids secondTable))
          as [InSecond|NotSecond].
        - assert (NotFirst : ~ In (fst z) (hm_assign_ids firstTable)).
          { now apply Disjoint. }
           transitivity (hm_constraint_extend secondTable model z).
           + now apply hm_extend_append_right_point.
           + symmetry. now apply hm_extend_append_left_point.
         - transitivity (hm_constraint_extend firstTable model z).
           + now apply hm_extend_append_left_point.
           + symmetry. now apply hm_extend_append_right_point. }
      assert (Pointwise : forall z,
        hm_constraint_extend
          (((start, S level), w) :: firstTable ++ secondTable) model z =
        hm_constraint_extend (secondTable ++ firstTable) base z).
      { intros z. change
          ((if variable_eq_dec z (start, S level) then w
            else hm_constraint_extend (firstTable ++ secondTable) model z) =
            hm_constraint_extend (secondTable ++ firstTable) base z).
        destruct (variable_eq_dec z (start, S level)) as [Equal|Different].
        - subst z. rewrite hm_constraint_extend_outside by exact ParentFresh.
          symmetry. exact BaseSlot.
        - rewrite Swap. apply hm_extend_same_point.
          unfold base, parent. change (model z =
            if variable_eq_dec z (start, S level) then w else model z).
          destruct (variable_eq_dec z (start, S level)); [contradiction|reflexivity]. }
      exists (((start, S level), w) :: firstTable ++ secondTable).
      split.
      * change ((start, S level) :: map fst (firstTable ++ secondTable) =
          (start, S level) :: hm_layout_slots first ++ hm_layout_slots second).
        now rewrite map_app, FirstSlots, SecondSlots.
      * split.
        -- constructor; [exact (proj2 Witness)|]. apply Forall_app. auto.
        -- split.
           ++ intros z. rewrite Pointwise. apply CombinedScoped.
           ++ split.
              ** intros z Below. rewrite Pointwise.
                  etransitivity; [exact (CombinedSame z ltac:(lia))|].
                 unfold base, parent. apply hm_constraint_extend_outside.
                 simpl. intros [Equal|Impossible]; [|contradiction].
                 subst z. simpl in Below. lia.
              ** split.
                 --- eapply hm_observed_stack_change_model; [exact CombinedStack|].
                     intros z _. symmetry. apply Pointwise.
                 --- eapply hm_equations_model_support; [|exact CombinedWork].
                     intros z _. symmetry. apply Pointwise.
Qed.
