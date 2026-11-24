From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalLookup
  HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsWitness HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsLinear HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsBinding HM.Constraints.HMConstraintsScope.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Derived.RuleDerivedGeneralization Unification.Unification
  Pure.Uniform.PureUniformStructural.

(** * Наблюдательное соответствие фактных замыканий

    Фактический контекст и исходный чистый вывод остаются фиксированными.
    Совпадение окружений требуется только для связанных имён формулы;
    перенос произвольной цели с [GForall] здесь не утверждается.
    Поддержка связанных имён формулы определяет, какие значения
    окружения сравниваются; список eigen-имён лексического стека служит
    другой цели — позиционному выбору кадра. *)

(** Замыкания имеют один и тот же тип связанных имён и буквально одну
    формулу; значения окружений сравниваются только на её поддержке. *)
Inductive hm_observed_closure : marked_closure -> marked_closure -> Prop :=
| hm_observed_closure_intro :
    forall B (d : marked_clause B) (e e' : environment B),
    (forall b, In b (clause_binder_support (erase_clause d)) -> e b = e' b) ->
    hm_observed_closure
      {| marked_binders := B; marked_body := d; marked_env := e |}
      {| marked_binders := B; marked_body := d; marked_env := e' |}.

(** Любое замыкание наблюдательно соответствует самому себе. *)
Lemma hm_observed_closure_refl : forall c, hm_observed_closure c c.
Proof.
  intros [B d e]. constructor. auto.
Qed.

(** Наблюдательное соответствие симметрично. *)
Lemma hm_observed_closure_sym :
    forall a b, hm_observed_closure a b -> hm_observed_closure b a.
Proof.
  intros a b H. destruct H. constructor. intros x InSupport.
  symmetry. now apply H.
Qed.

(** Чистая обратная цепочка по фактной грамматике переносится между
    окружениями, согласованными на поддержке. Высота, ранг, уровень,
    граница, цель и полный фактический контекст сохраняются точно.
    Случай тела правила исключён синтаксисом фактов; [RUB_forall]
    повторно использует исходный допустимый свидетель. *)
Lemma hm_fact_back_environment_observe :
    forall h r n level ctx B (env : environment B) c p target,
    ranked_uniform_back h r n level ctx B env c p target ->
    hm_fact_no_rules c ->
    forall env',
    (forall b, In b (clause_binder_support (erase_clause c)) ->
      env b = env' b) ->
    ranked_uniform_back h r n level ctx B env' c p target.
Proof.
  intros h r n level ctx B env c p target Back.
  induction Back; intros Shape env' Agree;
    cbn [hm_fact_no_rules] in Shape; try contradiction.
  - apply RUB_fact.
    rewrite <- H. symmetry.
    apply instantiate_binder_support_agree. exact Agree.
  - apply RUB_and_l. apply IHBack; [tauto|].
    intros z Member. apply Agree. simpl. apply in_or_app. now left.
  - apply RUB_and_r. apply IHBack; [tauto|].
    intros z Member. apply Agree. simpl. apply in_or_app. now right.
  - eapply RUB_forall; [exact H|].
    apply IHBack; [exact Shape|].
    intros [z|] Member; simpl; auto.
    apply Agree. simpl. now apply outer_binder_support_some.
Qed.

(** Упакованная версия предыдущей леммы: только выбранное фактное
    замыкание заменяется наблюдательно соответствующим; сам контекст
    вывода, включая любые неиспользуемые ячейки, не меняется. *)
Theorem hm_fact_back_observed_closure :
    forall h r n level ctx actual symbolic key p target,
    hm_observed_closure actual symbolic ->
    hm_lexical_fact_tree key (marked_env actual) (marked_body actual) ->
    ranked_uniform_back h r n level ctx (marked_binders actual)
      (marked_env actual) (marked_body actual) p target ->
    ranked_uniform_back h r n level ctx (marked_binders symbolic)
      (marked_env symbolic) (marked_body symbolic) p target.
Proof.
  intros h r n level ctx actual symbolic key p target Observed Fact Back.
  destruct Observed as [B d e e' Agree]. simpl in *.
  eapply hm_fact_back_environment_observe; [exact Back| |exact Agree].
  eapply hm_fact_lexical_no_rules; exact Fact.
Qed.

(** Вариант для случая, когда отсутствие тел правил известно у
    символического замыкания. Благодаря общей формуле это свойство
    относится и к фактическому; переноса обычных целей нет. *)
Theorem hm_no_rules_back_observed_closure :
    forall h r n level ctx actual symbolic p target,
    hm_observed_closure actual symbolic ->
    hm_fact_no_rules (marked_body symbolic) ->
    ranked_uniform_back h r n level ctx (marked_binders actual)
      (marked_env actual) (marked_body actual) p target ->
    ranked_uniform_back h r n level ctx (marked_binders symbolic)
      (marked_env symbolic) (marked_body symbolic) p target.
Proof.
  intros h r n level ctx actual symbolic p target Observed Shape Back.
  destruct Observed as [B d e e' Agree]. simpl in *.
  eapply hm_fact_back_environment_observe; eauto.
Qed.

(** Наблюдательный стек оставляет фактические клаузы неизменными при
    изменении модели. Законы хранят конкретный RHS и старый хвост имён. *)
Inductive hm_observed_stack (model : variable -> runtime_term) :
    list variable -> list hm_constraint_frame -> marked_context -> Prop :=
| hm_observed_stack_empty : hm_observed_stack model [] [] []
| hm_observed_stack_fact :
    forall names frames old key B (d : marked_clause B)
      (symbolic_env actual_env : environment B),
    hm_observed_stack model names frames old ->
    ~ In key names ->
    hm_lexical_fact_tree key symbolic_env d ->
    (forall b, In b (clause_binder_support
        (erase_clause (marked_solution_clause model d))) ->
      actual_env b = solution_environment model symbolic_env b) ->
    hm_observed_stack model (key :: names)
      (hm_cfact key
        {| marked_binders := B; marked_body := d; marked_env := symbolic_env |}
        :: frames)
      ({| marked_binders := B; marked_body := marked_solution_clause model d;
          marked_env := actual_env |} :: old)
| hm_observed_stack_mono : forall names frames old key actual typ,
    hm_observed_stack model names frames old ->
    ~ In key names ->
    hm_constraint_mono_closure model key typ actual ->
    hm_observed_stack model (key :: names) (hm_cmono typ :: frames)
      (actual :: old)
| hm_observed_stack_law : forall names frames old key actual value,
    hm_observed_stack model names frames old ->
    ~ In key names ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (marked_env actual) (marked_body actual) ->
    hm_observed_stack model (key :: names) (hm_claw value :: frames)
      (actual :: old).

(** Прежний стек с буквальным равенством является частным случаем
    наблюдательного стека; предположения о равенстве функций не нужны. *)
Lemma hm_constraint_stack_observed :
    forall model names frames old,
    hm_constraint_stack model names frames old ->
    hm_observed_stack model names frames old.
Proof.
  intros model names frames old Stack. induction Stack.
  - constructor.
  - destruct c as [B d env]. simpl in *.
    eapply hm_observed_stack_fact; eauto.
  - eapply hm_observed_stack_mono; eauto.
  - eapply hm_observed_stack_law; eauto.
Qed.

(** Наблюдательный фактный кадр действительно связывает фиксированное
    фактическое замыкание с результатом подстановки в символическое. *)
Lemma hm_observed_fact_pack :
    forall B (d : marked_clause B) (symbolic_env actual_env : environment B)
      model,
    (forall b, In b (clause_binder_support
        (erase_clause (marked_solution_clause model d))) ->
      actual_env b = solution_environment model symbolic_env b) ->
    hm_observed_closure
      {| marked_binders := B; marked_body := marked_solution_clause model d;
         marked_env := actual_env |}
      (marked_solution_closure model
        {| marked_binders := B; marked_body := d; marked_env := symbolic_env |}).
Proof. intros. simpl. now constructor. Qed.

(** Конечная поддержка чтения кадров: исходный тип мономорфного кадра,
    синтаксис факта и только используемые значения его окружения.
    Фактический закон [let] остаётся неизменным и не читает модель. *)
Fixpoint hm_observed_frames_support (frames : list hm_constraint_frame) :
    list variable :=
  match frames with
  | [] => []
  | hm_cfact _ c :: rest =>
      hm_fact_closure_support (marked_body c) (marked_env c) ++
        hm_observed_frames_support rest
  | hm_cmono typ :: rest =>
      term_logical_support typ ++ hm_observed_frames_support rest
  | hm_claw _ :: rest => hm_observed_frames_support rest
  end.

(** Применение модели к помеченной формуле не меняет её связанные имена.
    Это равенство списков, а не равенство функций окружений. *)
Lemma hm_marked_solution_binder_support :
    forall B (d : marked_clause B) model,
    clause_binder_support (erase_clause (marked_solution_clause model d)) =
      clause_binder_support (erase_clause d).
Proof.
  intros B d model. rewrite (proj2 erase_marked_solution B d model).
  apply (proj2 solution_formulas_binder_support).
Qed.

(** Если две модели совпадают на конечной поддержке чтения, тот же
    фактический стек наблюдательно соответствует обеим моделям.
    В частности, значения [rho] за этой поддержкой не ограничиваются. *)
Theorem hm_observed_stack_change_model :
    forall model names frames old,
    hm_observed_stack model names frames old ->
    forall model',
    (forall x, In x (hm_observed_frames_support frames) ->
      model x = model' x) ->
    hm_observed_stack model' names frames old.
Proof.
  intros model names frames old Stack.
  induction Stack as
    [|names frames old key B d symbolic_env actual_env Stack IH Fresh Shape Env
     |names frames old key actual typ Stack IH Fresh Mono
     |names frames old key actual value Stack IH Fresh Law];
    intros model' Agree.
  - constructor.
  - assert (Read : forall x, In x (hm_fact_closure_support d symbolic_env) ->
        model x = model' x).
    { intros x I. apply Agree. simpl. apply in_or_app. now left. }
    assert (Clause : marked_solution_clause model d = marked_solution_clause model' d).
    { eapply hm_fact_solution_clause_support; [exact Shape|].
      intros x I. apply Read. unfold hm_fact_closure_support.
      apply in_or_app. now left. }
    assert (Env' : forall b,
        In b (clause_binder_support
          (erase_clause (marked_solution_clause model' d))) ->
        actual_env b = solution_environment model' symbolic_env b).
    { intros b InBinder.
      rewrite hm_marked_solution_binder_support in InBinder.
      transitivity (solution_environment model symbolic_env b).
      - apply Env. now rewrite hm_marked_solution_binder_support.
      - unfold solution_environment. apply hm_fact_instance_support.
        intros x InTerm. apply Read. unfold hm_fact_closure_support.
        apply in_or_app. right. apply in_flat_map.
        exists b. auto. }
    rewrite Clause. eapply hm_observed_stack_fact.
    + apply IH. intros x I. apply Agree. simpl. apply in_or_app. now right.
    + exact Fresh.
    + exact Shape.
    + exact Env'.
  - apply hm_observed_stack_mono with (key := key).
    + apply IH. intros x I. apply Agree. simpl. apply in_or_app. now right.
    + exact Fresh.
    + destruct Mono as (head & Body & Head). exists head. split; [exact Body|].
      rewrite Head. f_equal. apply hm_fact_instance_support.
      intros x I. apply Agree. simpl. apply in_or_app. now left.
  - apply hm_observed_stack_law with (key := key); auto.
Qed.

(** Свежая таблица, не затрагивающая поддержку чтения, сохраняет
    наблюдательный стек без изменения фактических замыканий. *)
Corollary hm_observed_stack_extend :
    forall model names frames old assignments,
    hm_observed_stack model names frames old ->
    (forall x, In x (hm_observed_frames_support frames) ->
      ~ In x (map fst assignments)) ->
    hm_observed_stack (hm_constraint_extend assignments model) names frames old.
Proof.
  intros model names frames old assignments Stack Fresh.
  eapply hm_observed_stack_change_model; [exact Stack|].
  intros x Member. symmetry. apply hm_constraint_extend_outside.
  now apply Fresh.
Qed.

(** Вход в λ резервирует одну свежую мономорфную ячейку и оставляет
    фактические старые замыкания нетронутыми. Свидетель проверяется на
    уровне самого слота; образы старой модели повторно не подставляются. *)
Theorem hm_observed_lambda_push_fresh :
    forall model names frames old B (env : environment B) b key
      (argtype : term B) slot witness,
    scoped_instance model ->
    hm_observed_stack model names frames old ->
    ~ In key names ->
    env b = EVar key -> instantiate env argtype = witness ->
    scoped_term (snd slot) witness ->
    ~ In slot (hm_observed_frames_support frames) ->
    let extended := hm_constraint_extend [(slot, witness)] model in
    scoped_instance extended /\
    hm_observed_stack extended (key :: names) (hm_cmono (LVar slot) :: frames)
      ({| marked_binders := B;
          marked_body := MDAtom hm_binding (Con (BVar b) argtype);
          marked_env := env |} :: old).
Proof.
  intros model names frames old B env b key argtype slot witness
    Scoped Stack Fresh Key Arg Witness NotRead. cbn zeta.
  split.
  - apply hm_constraint_extend_scoped; [exact Scoped|].
    constructor; [exact Witness|constructor].
  - eapply hm_observed_stack_mono.
    + apply hm_observed_stack_extend; [exact Stack|].
      intros x Member. simpl. intros [E|[]]. subst x. contradiction.
    + exact Fresh.
    + apply hm_constraint_lambda_mono with (b := b); [exact Key|].
      rewrite Arg. simpl.
      destruct (variable_eq_dec slot slot); [reflexivity|contradiction].
Qed.

(** Наблюдательное соответствие отдельного кадра; у закона [older]
    означает точный список имён, сохранённый до его введения. *)
Definition hm_observed_frame (model : variable -> runtime_term)
    (older : list variable) (key : variable) (frame : hm_constraint_frame)
    (actual : marked_closure) : Prop :=
  match frame with
  | hm_cfact k symbolic =>
      k = key /\
      hm_lexical_fact_tree key (marked_env symbolic) (marked_body symbolic) /\
      hm_observed_closure actual (marked_solution_closure model symbolic)
  | hm_cmono typ => hm_constraint_mono_closure model key typ actual
  | hm_claw value =>
      HMConstraintsExtraction.hm_lexical_law_at older key value
        (marked_env actual) (marked_body actual)
  end.

(** Позиция имени одновременно определяет позицию кадра и фактического
    замыкания; для закона сохраняется точный хвост имён. *)
Lemma hm_observed_stack_position :
    forall model names frames old,
    hm_observed_stack model names frames old ->
    forall i key, nth_error names i = Some key ->
    exists frame actual,
      nth_error frames i = Some frame /\ nth_error old i = Some actual /\
      hm_observed_frame model (skipn (S i) names) key frame actual.
Proof.
  intros model names frames old Stack.
  induction Stack as
    [|names frames old key B d symbolic_env actual_env Stack IH Fresh Shape Env
     |names frames old key actual typ Stack IH Fresh Mono
     |names frames old key actual value Stack IH Fresh Law];
    intros i k At; destruct i as [|i]; simpl in At; try discriminate.
  - inversion At; subst k.
    exists (hm_cfact key
      {| marked_binders := B; marked_body := d; marked_env := symbolic_env |}),
      {| marked_binders := B; marked_body := marked_solution_clause model d;
         marked_env := actual_env |}.
    simpl. repeat split; auto.
  - destruct (IH i k At) as (frame & actual & Frame & Actual & Match).
    exists frame, actual. simpl. auto.
  - inversion At; subst k. exists (hm_cmono typ), actual. simpl. auto.
  - destruct (IH i k At) as (frame & actual' & Frame & Actual & Match).
    exists frame, actual'. simpl. auto.
  - inversion At; subst k. exists (hm_claw value), actual. simpl. auto.
  - destruct (IH i k At) as (frame & actual' & Frame & Actual & Match).
    exists frame, actual'. simpl. auto.
Qed.

(** Настоящий атом [binding] выбирает согласованное вхождение
    наблюдательного стека; программа HM не содержит статического
    определения [binding]. Фактический контекст вывода не заменяется. *)
Theorem hm_observed_ranked_binding_origin :
    forall h r n level source model names frames old i key typ,
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    nth_error names i = Some key ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar key) typ)) ->
    exists hb frame actual,
      h = S hb /\ nth_error frames i = Some frame /\
      nth_error old i = Some actual /\
      hm_observed_frame model (skipn (S i) names) key frame actual /\
      ranked_uniform_back hb r n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context))
        (marked_binders actual) (marked_env actual) (marked_body actual)
        hm_binding (Con (EVar key) typ).
Proof.
  intros h r n level source model names frames old i key typ Stack Lexical At Binding.
  pose proof (hm_ranked_atomic_focus h r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    Empty_set closed_environment _ Binding) as Focus.
  simpl in Focus. destruct Focus as (hb & selected & Height & Member & Back).
  rewrite instantiate_runtime in Back.
  apply in_app_or in Member. destruct Member as [Local|Static].
  - pose proof (hm_lexical_binding_selected_position names old Lexical
      i key selected hb r n level _ typ At Local Back) as Pos.
    destruct (hm_observed_stack_position model names frames old Stack i key At)
      as (frame & actual & Frame & Actual & Corresponds).
    rewrite Pos in Actual. inversion Actual; subst actual.
    exists hb, frame, selected. auto.
  - exfalso. exact (hm_static_no_binding_back source selected hb r n level _
      (Con (EVar key) typ) Static Back).
Qed.

(** Разрез наблюдательного стека на выбранном законе сохраняет исходный
    фактический контекст и точный RHS; модель остаётся параметром только
    символических фактных и мономорфных кадров. *)
Lemma hm_observed_stack_law_origin :
    forall model names frames old,
    hm_observed_stack model names frames old ->
    forall i value, nth_error frames i = Some (hm_claw value) ->
    exists keys older prefix suffix later tail key c,
      names = keys ++ key :: older /\ length keys = i /\
      frames = prefix ++ hm_claw value :: suffix /\ length prefix = i /\
      old = later ++ c :: tail /\ length later = i /\
      hm_observed_stack model older suffix tail /\
      HMConstraintsExtraction.hm_lexical_law_at older key value
        (marked_env c) (marked_body c).
Proof.
  intros model names frames old Stack.
  induction Stack as
    [|names frames old key B d symbolic_env actual_env Stack IH Fresh Shape Env
     |names frames old key c typ Stack IH Fresh Mono
     |names frames old key c value Stack IH Fresh Law];
    intros i v At; destruct i as [|i]; simpl in At; try discriminate.
  - destruct (IH i v At) as
      (keys & older & prefix & suffix & later & tail & k & d' &
       Names & Nlen & Frames & Flen & Old & Olen & Tail & L).
    exists (key :: keys), older,
      (hm_cfact key
        {| marked_binders := B; marked_body := d; marked_env := symbolic_env |}
        :: prefix), suffix,
      ({| marked_binders := B; marked_body := marked_solution_clause model d;
          marked_env := actual_env |} :: later), tail, k, d'.
    simpl. repeat split; auto.
    + now rewrite Names.
    + now rewrite Frames.
    + now rewrite Old.
  - destruct (IH i v At) as
      (keys & older & prefix & suffix & later & tail & k & d &
       Names & Nlen & Frames & Flen & Old & Olen & Tail & L).
    exists (key :: keys), older, (hm_cmono typ :: prefix), suffix,
      (c :: later), tail, k, d.
    simpl. repeat split; auto.
    + now rewrite Names.
    + now rewrite Frames.
    + now rewrite Old.
  - inversion At; subst v.
    exists [], names, [], frames, [], old, key, c.
    simpl. repeat split; auto.
  - destruct (IH i v At) as
      (keys & older & prefix & suffix & later & tail & k & d &
       Names & Nlen & Frames & Flen & Old & Olen & Tail & L).
    exists (key :: keys), older, (hm_claw value :: prefix), suffix,
      (c :: later), tail, k, d.
    simpl. repeat split; auto.
    + now rewrite Names.
    + now rewrite Frames.
    + now rewrite Old.
Qed.

(** Индукционный шаг [binding] для наблюдательного стека. Параметр
    [source] фиксирует фактический программный контекст чистого вывода,
    а [model] независимо задаёт текущую символическую модель. *)
Theorem hm_observed_binding_wellscoped_step :
    forall h r n level source model names frames old i key typ,
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    nth_error names i = Some key ->
    (forall h' r' names' frames' old' value' typ',
      h' < h ->
      hm_observed_stack model names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n level
        (old' ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar key) typ)) ->
    hm_layout_wellscoped frames (hvar (hm_index i)).
Proof.
  intros h r n level source model names frames old i key typ
    Stack Lexical Linear At IH Binding.
  destruct (hm_observed_ranked_binding_origin h r n level source model
    names frames old i key typ Stack Lexical At Binding) as
    (hb & frame & actual & Height & Frame & Actual & Corresponds & Back).
  destruct frame as [frameKey symbolic|mono|value].
  - cbn [hm_observed_frame] in Corresponds.
    destruct Corresponds as [Key [_ _]]. subst frameKey.
    eapply hm_ws_scheme; [exact Frame|]. apply Linear.
    eapply nth_error_In. exact Frame.
  - eapply hm_ws_mono. exact Frame.
  - destruct (hm_observed_stack_law_origin model names frames old Stack i value
      Frame) as
      (keys & older & prefix & suffix & later & tail & lawKey & selected &
       Names & KeysLen & Frames & PrefixLen & Old & LaterLen & TailStack & LawAt).
    assert (NameAt : nth_error names i = Some lawKey).
    { rewrite Names, <- KeysLen. apply hm_layout_nth_after_prefix. }
    rewrite At in NameAt. inversion NameAt; subst lawKey.
    assert (SelectedAt : nth_error old i = Some selected).
    { rewrite Old, <- LaterLen. apply hm_layout_nth_after_prefix. }
    rewrite Actual in SelectedAt. inversion SelectedAt; subst selected.
    assert (TailLexical : hm_lexical_stack older tail /\ ~ In key older).
    { apply (hm_lexical_stack_split_tail keys later older tail key actual).
      - lia.
      - now rewrite <- Names, <- Old. }
    destruct TailLexical as [TailLexical KeyFresh].
    assert (Law : hm_lexical_law older key
        (marked_env actual) (marked_body actual)).
    { eapply hm_lexical_law_at_lexical. exact LawAt. }
    destruct (hm_fixed_law_back_observe hb r n level _ (marked_binders actual)
      (marked_env actual) (marked_body actual) hm_binding
      (Con (EVar key) typ) Back older key value LawAt)
      as (w & subheight & Ground & Less & Pred & Target & RHS).
    assert (LaterFresh : forall c, In c (later ++ [actual]) ->
        exists k, ~ In k older /\
          hm_environment_keyed_tree k (marked_env c) (marked_body c)).
    { intros c Member.
      eapply (hm_lexical_law_reclassify_later names old [] later keys older
        tail actual key Lexical Names Old); [lia|exact KeyFresh|exact Law| |].
      - intros d Empty. contradiction.
      - exact Member. }
    assert (ContextEq :
        old ++ marked_solution_context source (marked_translate_context hm_context) =
        (later ++ [actual]) ++ tail ++
          marked_solution_context source (marked_translate_context hm_context)).
    { rewrite Old. repeat rewrite <- app_assoc. reflexivity. }
    rewrite ContextEq in RHS.
    assert (OldRHS : ranked_uniform subheight r n level
        (tail ++ marked_solution_context source (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))).
    { eapply hm_ranked_typing_delete_later; eauto. }
    assert (TailLinear : hm_layout_stack_linear suffix).
    { intros k c Member. apply Linear. rewrite Frames.
      apply in_or_app. right. simpl. now right. }
    rewrite Frames. eapply hm_ws_law; [exact PrefixLen|].
    exact (IH subheight r older suffix tail value w ltac:(lia)
      TailStack TailLexical TailLinear Ground OldRHS).
Qed.

(** Открытая клауза переменной для наблюдательного стека. Конкретный
    вывод поиска имени остаётся в контексте [source], даже если текущая
    модель [model] уже расширена новыми слотами. *)
Theorem hm_observed_open_variable_wellscoped_step :
    forall h r n level source model names frames old B (env : environment B)
      idx ns ty index,
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    env idx = hm_index index -> env ns = hm_names names ->
    (forall h' r' names' frames' old' value' typ',
      h' < h ->
      hm_observed_stack model names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n level
        (old' ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      B env (hm_open_variable_body idx ns ty) ->
    hm_layout_wellscoped frames (hvar (hm_index index)).
Proof.
  intros h r n level source model names frames old B env idx ns ty index
    Stack Lexical Linear Index Names IH Derivation.
  unfold hm_open_variable_body in Derivation.
  pose proof (hm_ranked_exists_view_valid h r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    B env _ Derivation) as Exists.
  simpl in Exists. destruct Exists as (he & w & Height & Witness & Body).
  pose proof (hm_ranked_and_view_valid he r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    (option B) (extend_environment w env) _ Body) as Both.
  simpl in Both. destruct Both as
    (hb & rl & rb & BranchHeight & Rank & Lookup & Binding).
  assert (LookupClosed : ranked_uniform hb rl n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_lookup (args3 (hm_index index) (hm_names names) w))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact Lookup].
    rewrite instantiate_runtime. simpl. now rewrite Index, Names. }
  assert (BindingClosed : ranked_uniform hb rb n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set closed_environment (MGAtom hm_binding (Con w (env ty)))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact Binding].
    rewrite instantiate_runtime. reflexivity. }
  assert (Spec : hm_lookup_context_spec
      (old ++ marked_solution_context source (marked_translate_context hm_context))).
  { apply hm_lexical_lookup_context. intros c Member.
    destruct (hm_lexical_stack_keyed names old Lexical c Member)
      as (key & InNames & Keyed). now exists key. }
  destruct (hm_ranked_lookup_nth hb rl n level _ names index w Spec LookupClosed)
    as (key & At & Name). subst w.
  eapply hm_observed_binding_wellscoped_step;
    [exact Stack|exact Lexical|exact Linear|exact At| |exact BindingClosed].
  intros h' r' names' frames' old' value' typ' Less Stack' Lexical' Linear'
    Ground Branch.
  exact (IH h' r' names' frames' old' value' typ' ltac:(lia)
    Stack' Lexical' Linear' Ground Branch).
Qed.

(** Сфокусированная программная клауза переменной в наблюдательной
    индукции. Исходный вывод и контекст используют [source], а кадры
    читаются относительно независимо меняющейся модели [model]. *)
Theorem hm_observed_type_var_focused_wellscoped :
    forall h r n level source model names frames old value typ,
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression value ->
    (forall h' r' names' frames' old' value' typ',
      h' < h ->
      hm_observed_stack model names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n level
        (old' ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform_back h r n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_var))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names names) typ)) ->
    hm_layout_wellscoped frames value.
Proof.
  intros h r n level source model names frames old value typ
    Stack Lexical Linear Ground IH Back.
  destruct (hm_guarded_spine_body_observe h r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    Empty_set (solution_environment source closed_environment)
    (marked_solution_clause source (marked_translate_clause type_var))
    hm_typeof (instantiate closed_environment
      (args3 value (hm_names names) typ)) Back
    (fun B e g p head => hm_variable_rule_shape g p head)
    (hm_type_var_guarded_spine source
      (solution_environment source closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body).
  destruct Shape as (idx & ns & ty & Predicate & Goal & HeadShape).
  subst g head. rewrite instantiate_runtime in Head.
  destruct (hm_variable_head_decode B env idx ns ty value names typ Ground Head)
    as (index & Index & Names).
  assert (Value : value = hvar (hm_index index)).
  { unfold args3, hvar in Head. simpl in Head. rewrite Index in Head.
    unfold hvar. now inversion Head. }
  subst value.
  eapply hm_observed_open_variable_wellscoped_step;
    [exact Stack|exact Lexical|exact Linear|exact Index|exact Names| |exact Body].
  intros h' r' names' frames' old' value' typ' Smaller Stack' Lexical' Linear'
    Ground' Branch.
  exact (IH h' r' names' frames' old' value' typ' ltac:(lia)
    Stack' Lexical' Linear' Ground' Branch).
Qed.

(** Индукционный шаг открытого тела λ при фиксированном фактическом
    контексте. Новая модель отличается от старой лишь конечной таблицей
    из одного слота; eigen-имя и исходный чистый вывод не меняются.
    Индукционная гипотеза явно квантифицирована по новой модели, границе
    и уровню мира. *)
Theorem hm_observed_open_lambda_wellscoped_step :
    forall h r n level source model names frames old B (env : environment B)
      body ns result F,
    scoped_instance model ->
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression F ->
    env body = F -> env ns = hm_names names ->
    (forall h', h' < h ->
      forall r' n' level' model' names' frames' old' value' typ',
      scoped_instance model' ->
      hm_observed_stack model' names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n' level'
        (old' ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      B env (hm_open_lambda_body body ns result) ->
    hm_layout_wellscoped frames (hlam F).
Proof.
  intros h r n level source model names frames old B env body ns result F
    Scoped Stack Lexical Linear Ground Value Names IH Derivation.
  unfold hm_open_lambda_body in Derivation.
  pose proof (hm_ranked_exists_view_valid h r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    B env _ Derivation) as Ex1.
  simpl in Ex1. destruct Ex1 as (h1 & w1 & Height1 & Witness1 & Body1).
  pose proof (hm_ranked_exists_view_valid h1 r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    (option B) (extend_environment w1 env) _ Body1) as Ex2.
  simpl in Ex2. destruct Ex2 as (h2 & w2 & Height2 & Witness2 & Body2).
  pose proof (hm_ranked_and_view_valid h2 r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Body2) as Both.
  simpl in Both. destruct Both as (h3 & re & rf & Height3 & Rank3 & Eq & Forall).
  pose proof (hm_ranked_forall_view_valid h3 rf n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Forall) as View.
  cbn [hm_ranked_forall_view] in View.
  destruct View as (ContextWF & EnvWF & GoalWF & h4 & Height4 & Implies).
  pose proof (ranked_implies_view_valid h4 rf (S n) (S level)
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    (option (option (option B)))
    (extend_environment (EVar (n, S level))
      (extend_environment w2 (extend_environment w1 env))) _ Implies) as IV.
  cbn [ranked_implies_view] in IV.
  destruct IV as (h5 & Height5 & TypeProof).
  assert (OldWF : context_wf n level (erase_context old)).
  { unfold erase_context in *. rewrite map_app in ContextWF.
    apply Forall_app in ContextWF. tauto. }
  assert (FreshKey : ~ In (n, S level) names).
  { eapply hm_lexical_stack_fresh_eigen; eauto. }
  set (slot := (S (hm_fact_support_ceiling 0 (hm_observed_frames_support frames)),
    level)).
  assert (SlotFresh : ~ In slot (hm_observed_frames_support frames)).
  { intro I. pose proof (hm_fact_support_ceiling_member
      (hm_observed_frames_support frames) 0 slot I).
    unfold slot in *. simpl in *. lia. }
  set (localenv := extend_environment (EVar (n, S level))
    (extend_environment w2 (extend_environment w1 env))).
  set (local :=
    {| marked_binders := option (option (option B));
       marked_body := MDAtom hm_binding
         (Con (BVar None) (BVar (Some (Some None))));
       marked_env := localenv |}).
  set (nextmodel := hm_constraint_extend [(slot, w1)] model).
  assert (Next : scoped_instance nextmodel /\
      hm_observed_stack nextmodel ((n, S level) :: names)
        (hm_cmono (LVar slot) :: frames) (local :: old)).
  { unfold nextmodel, local, localenv.
    eapply hm_observed_lambda_push_fresh; [exact Scoped|exact Stack|
      exact FreshKey|reflexivity|reflexivity| |exact SlotFresh].
    unfold slot. simpl. exact (proj2 Witness1). }
  destruct Next as [NextScoped NextStack].
  assert (NextLexical : hm_lexical_stack ((n, S level) :: names) (local :: old)).
  { unfold local, localenv. eapply hm_lexical_push_lambda with (b := None);
      [exact Lexical|exact FreshKey|reflexivity]. }
  assert (NextLinear : hm_layout_stack_linear (hm_cmono (LVar slot) :: frames)).
  { intros key c Member. simpl in Member. destruct Member as [E|Member];
      [discriminate|now apply Linear]. }
  assert (Closed : ranked_uniform h5 rf (S n) (S level)
      ((local :: old) ++
        marked_solution_context source (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names ((n, S level) :: names)) w2))).
  { change (ranked_uniform h5 rf (S n) (S level)
      ((local :: old) ++
        marked_solution_context source (marked_translate_context hm_context))
      (option (option (option B))) localenv
      (MGAtom hm_typeof
        (args3 (BVar (Some (Some (Some body))))
          (hcons (BVar None) (BVar (Some (Some (Some ns)))))
          (BVar (Some None))))) in TypeProof.
    eapply hm_ranked_atom_instantiate_transport; [|exact TypeProof].
    rewrite instantiate_runtime. unfold localenv. simpl.
    now rewrite Value, Names. }
  assert (BodyScope : hm_layout_wellscoped (hm_cmono (LVar slot) :: frames) F).
  { eapply (IH h5 ltac:(lia) rf (S n) (S level) nextmodel
      ((n, S level) :: names) (hm_cmono (LVar slot) :: frames) (local :: old)
      F w2); eauto. }
  apply hm_ws_lambda. intro arg.
  eapply hm_lambda_scope_all_mono_types. exact BodyScope.
Qed.

(** Запись фиксированного RHS из лексического слоя влечёт запись слоя
    ограничений для того же выражения. Формулировка этой леммы содержит
    только указанное направление переноса. *)
Lemma hm_observed_lexical_law_at_bridge :
    forall B (c : marked_clause B) env names key value,
    HMLexicalStack.hm_lexical_law_at names key value env c ->
    HMConstraintsExtraction.hm_lexical_law_at names key value env c.
Proof.
  intros B c env names key value Law.
  unfold HMLexicalStack.hm_lexical_law_at in Law.
  unfold HMConstraintsExtraction.hm_lexical_law_at.
  destruct c; simpl in *; tauto.
Qed.

(** Индукционный шаг открытого [let]. Запрос и тело извлекаются из
    настоящей помеченной конъюнкции, а тело получает наблюдательный
    закон с тем же RHS и ровно старым хвостом имён. Модель не меняется:
    для одной структурной связности слот типа значения не нужен. *)
Theorem hm_observed_open_let_wellscoped_step :
    forall h r n level source model names frames old B (env : environment B)
      value body ns result F X,
    scoped_instance model ->
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression F -> hm_ground_expression X ->
    env value = F -> env body = X -> env ns = hm_names names ->
    (forall h', h' < h ->
      forall r' n' level' model' names' frames' old' value' typ',
      scoped_instance model' ->
      hm_observed_stack model' names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n' level'
        (old' ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      B env (hm_open_let_body value body ns result) ->
    hm_layout_wellscoped frames (hlet F X).
Proof.
  intros h r n level source model names frames old B env value body ns result F X
    Scoped Stack Lexical Linear GF GX Value BodyValue Names IH Derivation.
  unfold hm_open_let_body in Derivation.
  pose proof (hm_ranked_forall_view_valid h r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    B env _ Derivation) as FV.
  cbn [hm_ranked_forall_view] in FV.
  destruct FV as (ContextWF & EnvWF & GoalWF & h1 & Height1 & Exists).
  pose proof (hm_ranked_exists_view_valid h1 r (S n) (S level)
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    (option B) (extend_environment (EVar (n, S level)) env) _ Exists) as EV.
  simpl in EV. destruct EV as (h2 & w & Height2 & Witness & Both).
  pose proof (ranked_rule_observation h2 r (S n) (S level)
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    (option (option B))
    (extend_environment w (extend_environment (EVar (n, S level)) env))
    _ _ _ Both) as RV.
  destruct RV as (hc & rq & rk & HeightRule & Rank & LessQ & LessK & Query & Body).
  set (e2 := extend_environment w (extend_environment (EVar (n, S level)) env)).
  set (law := marked_law 1
    (MGAtom hm_typeof
      (args3 (BVar (Some (Some (Some value))))
        (BVar (Some (Some (Some ns)))) (BVar None)))
    (MDAtom hm_binding (Con (BVar (Some (Some None))) (BVar None)))).
  set (local := {| marked_binders := option (option B);
    marked_body := law; marked_env := e2 |}).
  assert (OldWF : context_wf n level (erase_context old)).
  { unfold erase_context in *. rewrite map_app in ContextWF.
    apply Forall_app in ContextWF. tauto. }
  assert (FreshKey : ~ In (n, S level) names).
  { eapply hm_lexical_stack_fresh_eigen; eauto. }
  assert (LawAt : HMConstraintsExtraction.hm_lexical_law_at
      names (n, S level) F (marked_env local) (marked_body local)).
  { apply hm_observed_lexical_law_at_bridge. unfold local, law, e2. simpl.
    eapply hm_marked_rule_law_lexical_at
      with (value := BVar (Some (Some value)))
           (names := BVar (Some (Some ns))) (b := Some None) (F := F);
      simpl; eauto. }
  assert (Law : hm_lexical_law names (n, S level)
      (marked_env local) (marked_body local)).
  { eapply hm_lexical_law_at_lexical. exact LawAt. }
  assert (NextStack : hm_observed_stack model ((n, S level) :: names)
      (hm_claw F :: frames) (local :: old)).
  { now apply hm_observed_stack_law. }
  assert (NextLexical : hm_lexical_stack ((n, S level) :: names) (local :: old)).
  { apply hm_lexical_push; auto. }
  assert (NextLinear : hm_layout_stack_linear (hm_claw F :: frames)).
  { intros key c Member. simpl in Member. destruct Member as [E|Member];
      [discriminate|now apply Linear]. }
  assert (QueryClosed : ranked_uniform (S hc) rq (S n) (S level)
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names names) w))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact Query].
    rewrite instantiate_runtime. simpl. now rewrite Value, Names. }
  assert (BodyClosed : ranked_uniform hc rk (S n) (S level)
      ((local :: old) ++
        marked_solution_context source (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 X (hm_names ((n, S level) :: names)) (env result)))).
  { change (ranked_uniform hc rk (S n) (S level)
      ((local :: old) ++
        marked_solution_context source (marked_translate_context hm_context))
      (option (option B)) e2
      (MGAtom hm_typeof
        (args3 (BVar (Some (Some body)))
          (hcons (BVar (Some None)) (BVar (Some (Some ns))))
          (BVar (Some (Some result)))))) in Body.
    eapply hm_ranked_atom_instantiate_transport; [|exact Body].
    rewrite instantiate_runtime. unfold e2. simpl.
    now rewrite BodyValue, Names. }
  apply hm_ws_let.
  - eapply (IH (S hc) ltac:(lia) rq (S n) (S level) model names frames old F w);
      eauto.
  - eapply (IH hc ltac:(lia) rk (S n) (S level) model
      ((n, S level) :: names) (hm_claw F :: frames) (local :: old) X
      (env result)); eauto.
Qed.

(** Сфокусированная статическая λ-клауза передаёт открытое тело в
    индукционный шаг с фиксированным контекстом источника и допускает
    изменение символической модели только в явно выбранном слоте. *)
Theorem hm_observed_type_lam_focused_wellscoped :
    forall h r n level source model names frames old value typ,
    scoped_instance model ->
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression value ->
    (forall h', h' < h ->
      forall r' n' level' model' names' frames' old' value' typ',
      scoped_instance model' ->
      hm_observed_stack model' names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n' level'
        (old' ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform_back h r n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_lam))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names names) typ)) ->
    hm_layout_wellscoped frames value.
Proof.
  intros h r n level source model names frames old value typ
    Scoped Stack Lexical Linear Ground IH Back.
  destruct (hm_guarded_spine_body_observe h r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    Empty_set (solution_environment source closed_environment)
    (marked_solution_clause source (marked_translate_clause type_lam))
    hm_typeof (instantiate closed_environment
      (args3 value (hm_names names) typ)) Back
    (fun B e g p head => hm_lambda_rule_shape g p head)
    (hm_type_lam_guarded_spine source
      (solution_environment source closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body).
  destruct Shape as (body & ns & result & Predicate & Goal & HeadShape).
  subst g head. rewrite instantiate_runtime in Head.
  destruct (hm_lambda_head_decode B env body ns result value names typ Ground Head)
    as [BodyGround Names].
  assert (Value : value = hlam (env body)).
  { unfold args3, hlam in Head. simpl in Head. unfold hlam. now inversion Head. }
  subst value.
  eapply hm_observed_open_lambda_wellscoped_step;
    [exact Scoped|exact Stack|exact Lexical|exact Linear|exact BodyGround|
      reflexivity|exact Names| |exact Body].
  intros h' Smaller. apply IH. lia.
Qed.

(** Сфокусированная статическая клауза [let] сохраняет точное выражение
    RHS в наблюдательном законе и передаёт обе ветви в индукцию. *)
Theorem hm_observed_type_let_focused_wellscoped :
    forall h r n level source model names frames old value typ,
    scoped_instance model ->
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression value ->
    (forall h', h' < h ->
      forall r' n' level' model' names' frames' old' value' typ',
      scoped_instance model' ->
      hm_observed_stack model' names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n' level'
        (old' ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform_back h r n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_let))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names names) typ)) ->
    hm_layout_wellscoped frames value.
Proof.
  intros h r n level source model names frames old value typ
    Scoped Stack Lexical Linear Ground IH Back.
  destruct (hm_guarded_spine_body_observe h r n level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    Empty_set (solution_environment source closed_environment)
    (marked_solution_clause source (marked_translate_clause type_let))
    hm_typeof (instantiate closed_environment
      (args3 value (hm_names names) typ)) Back
    (fun B e g p head => hm_let_rule_shape g p head)
    (hm_type_let_guarded_spine source
      (solution_environment source closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body).
  destruct Shape as (v & b & ns & result & Predicate & Goal & HeadShape).
  subst g head. rewrite instantiate_runtime in Head.
  destruct (hm_let_head_decode B env v b ns result value names typ Ground Head)
    as (ValueGround & BodyGround & Names).
  assert (Value : value = hlet (env v) (env b)).
  { unfold args3, hlet in Head. simpl in Head. unfold hlet. now inversion Head. }
  subst value.
  eapply hm_observed_open_let_wellscoped_step;
    [exact Scoped|exact Stack|exact Lexical|exact Linear|exact ValueGround|
      exact BodyGround|reflexivity|reflexivity|exact Names| |exact Body].
  intros h' Smaller. apply IH. lia.
Qed.

(** Поддержка любого фактного кадра входит в общую поддержку чтения
    содержащего его списка кадров. *)
Lemma hm_observed_fact_support_in_frames :
    forall frames key c x,
    In (hm_cfact key c) frames ->
    In x (hm_fact_closure_support (marked_body c) (marked_env c)) ->
    In x (hm_observed_frames_support frames).
Proof.
  induction frames as [|frame rest IH]; intros key c x Member InFact;
    simpl in Member; [contradiction|].
  destruct Member as [E|Member].
  - subst frame. simpl. apply in_or_app. now left.
  - destruct frame; simpl; try (apply in_or_app; right);
      eapply IH; eauto.
Qed.

(** Шаг линейного факта для фиксированного фактического контекста.
    Обратная цепочка переносится только на выбранное наблюдательное
    замыкание; затем конкретные свидетели помещаются в заранее заданные
    слоты layout. Полученная таблица сохраняет наблюдательный стек и
    все старые ID на всех уровнях. *)
Theorem hm_observed_linear_fact_model :
    forall h r n level ctx model names frames old key symbolic actual
      target start stop slots typ,
    hm_observed_stack model names frames old ->
    scoped_instance model ->
    In (hm_cfact key symbolic) frames ->
    hm_layout_linear_fact key (marked_env symbolic) (marked_body symbolic) ->
    hm_observed_closure actual (marked_solution_closure model symbolic) ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    ids_below start target ->
    hm_layout_fact (marked_body symbolic) (marked_env symbolic) key start level =
      Some (stop, slots, typ) ->
    ranked_uniform_back h r n level ctx (marked_binders actual)
      (marked_env actual) (marked_body actual) hm_binding
      (Con (EVar key) (instance model target)) ->
    exists assignments,
      map fst assignments = slots /\
      Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) assignments /\
      scoped_instance (hm_constraint_extend assignments model) /\
      same_below start (hm_constraint_extend assignments model) model /\
      hm_observed_stack (hm_constraint_extend assignments model) names frames old /\
      equations_model (hm_constraint_extend assignments model) [(target, typ)].
Proof.
  intros h r n level ctx model names frames old key symbolic actual
    target start stop slots typ Stack Scoped Member Linear Observed Bound
    TargetBound Layout Back.
  assert (SymbolicFact : hm_lexical_fact_tree key
      (marked_env symbolic) (marked_body symbolic)).
  { now apply hm_layout_linear_is_fact. }
  assert (NoRules : hm_fact_no_rules
      (marked_body (marked_solution_closure model symbolic))).
  { simpl. apply hm_fact_no_rules_solution.
    eapply hm_fact_lexical_no_rules. exact SymbolicFact. }
  pose proof (hm_no_rules_back_observed_closure h r n level ctx actual
    (marked_solution_closure model symbolic) hm_binding
    (Con (EVar key) (instance model target)) Observed NoRules Back) as Back'.
  cbn [marked_solution_closure] in Back'.
  assert (FactBound : forall x,
      In x (hm_fact_closure_support (marked_body symbolic) (marked_env symbolic)) ->
      fst x < start).
  { intros x I. apply Bound.
    eapply hm_observed_fact_support_in_frames; eauto. }
  destruct (hm_linear_layout_ranked_model h r n level ctx
    (marked_binders symbolic) (marked_env symbolic) (marked_body symbolic)
    key model (instance model target) start start stop slots typ Linear Scoped
    (le_n start) FactBound Layout Back')
    as (assignments & Slots & Table & Extended & Same & Value & Preserved).
  exists assignments. split; [exact Slots|]. split; [exact Table|].
  split; [exact Extended|]. split; [exact Same|]. split.
  - eapply hm_observed_stack_change_model; [exact Stack|].
    intros x I. symmetry. apply Same, Bound. exact I.
  - unfold equations_model. constructor; [|constructor]. simpl.
    rewrite (instance_same_below start (hm_constraint_extend assignments model)
      model target TargetBound Same). now symmetry.
Qed.
