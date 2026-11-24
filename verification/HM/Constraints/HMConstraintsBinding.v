From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalReplay HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsWitness HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import Pure.Uniform.PureUniformStructural.

(** * Происхождение фактического связывания в согласованном стеке

    Этот слой восстанавливает кадр, выбранный настоящим чистым выводом,
    без предположения, что выбранный ответ [rule] уже существует.
    Список eigen-имён, список символических кадров и локальная часть
    секвенции сопоставляются по позициям; этот список имён не является
    синтаксической опорой формулы. Для закона фиксируется старый хвост,
    в котором затем повторно рассматривается его RHS. *)

(** Точная связь одного кадра с соответствующим фактическим замыканием.
    Для закона [older] — список имён после самого выбранного кадра. *)
Definition hm_frame_corresponds (rho : variable -> runtime_term)
    (older : list variable) (key : variable) (frame : hm_constraint_frame)
    (actual : marked_closure) : Prop :=
  match frame with
  | hm_cfact k symbolic =>
      k = key /\ actual = marked_solution_closure rho symbolic /\
      hm_lexical_fact_tree key (marked_env symbolic) (marked_body symbolic)
  | hm_cmono typ => hm_constraint_mono_closure rho key typ actual
  | hm_claw value =>
      HMConstraintsExtraction.hm_lexical_law_at older key value
        (marked_env actual) (marked_body actual)
  end.

(** Одно и то же вхождение одновременно выбирается в списке имён,
    символических кадров и фактических замыканий. В случае закона его
    сохранённые имена точно равны суффиксу после выбранной позиции. *)
Lemma hm_constraint_stack_position :
    forall rho names frames old,
    hm_constraint_stack rho names frames old ->
    forall i key, nth_error names i = Some key ->
    exists frame actual,
      nth_error frames i = Some frame /\ nth_error old i = Some actual /\
      hm_frame_corresponds rho (skipn (S i) names) key frame actual.
Proof.
  intros rho names frames old Stack.
  induction Stack as
    [|names frames old key c Stack IH Fresh Fact
     |names frames old key c typ Stack IH Fresh Mono
     |names frames old key c value Stack IH Fresh Law];
    intros i k At; destruct i as [|i]; simpl in At; try discriminate.
  - inversion At; subst k. exists (hm_cfact key c), (marked_solution_closure rho c).
    simpl. repeat split; auto.
  - destruct (IH i k At) as (frame & actual & Frame & Actual & Match).
    exists frame, actual. simpl. auto.
  - inversion At; subst k. exists (hm_cmono typ), c. simpl. auto.
  - destruct (IH i k At) as (frame & actual & Frame & Actual & Match).
    exists frame, actual. simpl. auto.
  - inversion At; subst k. exists (hm_claw value), c. simpl. auto.
  - destruct (IH i k At) as (frame & actual & Frame & Actual & Match).
    exists frame, actual. simpl. auto.
Qed.

(** Совпадение головы настоящей обратной цепочки с жёстким ключом схемы
    определяет этот ключ без сравнения функций окружений. *)
Lemma hm_binding_back_key :
    forall h r n level ctx B (env : environment B) c declared key typ,
    hm_environment_keyed_tree declared env c ->
    ranked_uniform_back h r n level ctx B env c hm_binding
      (Con (EVar key) typ) ->
    declared = key.
Proof.
  intros h r n level ctx B env c declared key typ Keyed Back.
  destruct (hm_environment_keyed_tree_back h r n level ctx B env c
    hm_binding (Con (EVar key) typ) declared Back Keyed) as [_ [u E]].
  now inversion E.
Qed.

(** В лексическом стеке выбранный обратной цепочкой факт или закон
    находится ровно на позиции найденного ключа. Доказательство различает
    вхождения по жёстким eigen-ключам, не по равенству окружений. *)
Lemma hm_lexical_binding_selected_position :
    forall names stack,
    hm_lexical_stack names stack ->
    forall i key selected h r n level ctx typ,
    nth_error names i = Some key -> In selected stack ->
    ranked_uniform_back h r n level ctx (marked_binders selected)
      (marked_env selected) (marked_body selected) hm_binding
      (Con (EVar key) typ) ->
    nth_error stack i = Some selected.
Proof.
  intros names stack Stack. induction Stack as
    [|older stack key c Stack IH Fresh Kind];
    intros i selectedKey selected h r n level ctx typ At Member Back;
    destruct i as [|i]; simpl in *; try contradiction; try discriminate.
  - inversion At; subst selectedKey.
    destruct Member as [<-|Member]; [reflexivity|].
    destruct (hm_lexical_stack_keyed older stack Stack selected Member)
      as (other & InOlder & Keyed).
    assert (E : other = key).
    { eapply hm_binding_back_key; eauto. }
    subst other. contradiction.
  - destruct Member as [<-|Member].
    + assert (Keyed : hm_environment_keyed_tree key
          (marked_env c) (marked_body c)).
      { destruct Kind as [Fact|Law].
        - now apply hm_lexical_fact_tree_keyed.
        - now apply hm_lexical_law_keyed with (older := older). }
      assert (E : key = selectedKey).
      { eapply hm_binding_back_key; eauto. }
      subst key. exfalso. apply Fresh. eapply nth_error_In; exact At.
    + eapply IH; eauto.
Qed.

(** Реальный атом [binding] выбирает согласованный символический кадр
    ровно на позиции найденного ключа. Статическая программа не может
    быть источником [binding]; возвращаются исходный обратный вывод,
    его точная высота и соответствие фактического замыкания кадру. *)
Theorem hm_ranked_binding_frame_origin :
    forall h r n level rho names frames old i key typ,
    hm_constraint_stack rho names frames old ->
    hm_lexical_stack names old ->
    nth_error names i = Some key ->
    ranked_uniform h r n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar key) typ)) ->
    exists hb frame actual,
      h = S hb /\ nth_error frames i = Some frame /\
      nth_error old i = Some actual /\
      hm_frame_corresponds rho (skipn (S i) names) key frame actual /\
      ranked_uniform_back hb r n level
        (old ++ marked_solution_context rho (marked_translate_context hm_context))
        (marked_binders actual) (marked_env actual) (marked_body actual)
        hm_binding (Con (EVar key) typ).
Proof.
  intros h r n level rho names frames old i key typ Stack Lexical At Binding.
  pose proof (hm_ranked_atomic_focus h r n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment _ Binding) as Focus.
  simpl in Focus. destruct Focus as (hb & selected & Height & Member & Back).
  rewrite instantiate_runtime in Back.
  apply in_app_or in Member. destruct Member as [Local|Static].
  - pose proof (hm_lexical_binding_selected_position names old Lexical
      i key selected hb r n level _ typ At Local Back) as Pos.
    destruct (hm_constraint_stack_position rho names frames old Stack i key At)
      as (frame & actual & Frame & Actual & Corresponds).
    rewrite Pos in Actual. inversion Actual; subst actual.
    exists hb, frame, selected. auto.
  - exfalso. exact (hm_static_no_binding_back rho selected hb r n level _
      (Con (EVar key) typ) Static Back).
Qed.

(** Синхронный разрез упорядоченного лексического стека сохраняет
    корректность его старого хвоста и свежесть ключа выбранного кадра. *)
Lemma hm_lexical_stack_split_tail :
    forall keys prefix older tail key selected,
    length keys = length prefix ->
    hm_lexical_stack (keys ++ key :: older) (prefix ++ selected :: tail) ->
    hm_lexical_stack older tail /\ ~ In key older.
Proof.
  induction keys as [|k keys IH]; intros [|c prefix] older tail key selected
    Length Stack; simpl in *; try discriminate.
  - inversion Stack; subst. auto.
  - inversion Stack; subst. eapply IH; eauto.
Qed.

(** При выборе закона с фиксированным RHS из реальной цепочки
    извлекается вывод именно этого RHS, а не некоторого другого
    экзистенциального значения. Высота подвывода строго уменьшается. *)
Lemma hm_fixed_law_back_observe :
    forall h r n level ctx B (env : environment B) c p target,
    ranked_uniform_back h r n level ctx B env c p target ->
    forall older key value,
    HMConstraintsExtraction.hm_lexical_law_at older key value env c ->
    exists w hb, hm_ground_expression value /\ hb < h /\
      p = hm_binding /\ target = Con (EVar key) w /\
      ranked_uniform hb r n level ctx Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)).
Proof.
  intros h r n level ctx B env c p target Back.
  induction Back; intros older key value Shape;
    cbn [HMConstraintsExtraction.hm_lexical_law_at] in Shape;
    try contradiction.
  destruct Shape as [Ground All].
  match goal with
  | D : ranked_uniform_back _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (hm_constraint_law_instance_observe _ _ _ _ _ _ _ _ _ _
        D older key value witness (All witness))
        as (hb & Less & Pred & Target & RHS)
  end.
  exists witness, hb. repeat split; auto; lia.
Qed.

(** Взаимный индукционный шаг переменной. Для факта и λ-кадра связность
    получается непосредственно; для закона фактический вывод его точного
    RHS переносится доказанным replay в сохранённый хвост и передаётся
    индукционной гипотезе на меньшей высоте. *)
Theorem hm_ranked_binding_wellscoped_step :
    forall h r n level rho names frames old i key typ,
    hm_constraint_stack rho names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    nth_error names i = Some key ->
    (forall h' r' names' frames' old' value' typ',
      h' < h ->
      hm_constraint_stack rho names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n level
        (old' ++ marked_solution_context rho
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform h r n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar key) typ)) ->
    hm_layout_wellscoped frames (hvar (hm_index i)).
Proof.
  intros h r n level rho names frames old i key typ Stack Lexical Linear At IH
    Binding.
  destruct (hm_ranked_binding_frame_origin h r n level rho names frames old
    i key typ Stack Lexical At Binding) as
    (hb & frame & actual & Height & Frame & Actual & Corresponds & Back).
  destruct frame as [frameKey symbolic|mono|value].
  - cbn [hm_frame_corresponds] in Corresponds.
    destruct Corresponds as [Key [_ _]]. subst frameKey.
    eapply hm_ws_scheme; [exact Frame|]. eapply Linear.
    eapply nth_error_In. exact Frame.
  - eapply hm_ws_mono. exact Frame.
  - destruct (hm_constraint_stack_law_origin rho names frames old Stack i value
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
        old ++ marked_solution_context rho (marked_translate_context hm_context) =
        (later ++ [actual]) ++ tail ++
          marked_solution_context rho (marked_translate_context hm_context)).
    { rewrite Old. repeat rewrite <- app_assoc. reflexivity. }
    rewrite ContextEq in RHS.
    assert (OldRHS : ranked_uniform subheight r n level
        (tail ++ marked_solution_context rho (marked_translate_context hm_context))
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

(** Взаимный шаг открытого тела программной клаузы переменной.
    Из реального [lookup] восстанавливается индекс в лексическом стеке,
    после чего ранее доказанный шаг [binding] обрабатывает точный кадр.
    Индукционная гипотеза используется лишь на строго меньшей высоте. *)
Theorem hm_open_variable_wellscoped_step :
    forall h r n level rho names frames old B (env : environment B)
      idx ns ty index,
    hm_constraint_stack rho names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    env idx = hm_index index -> env ns = hm_names names ->
    (forall h' r' names' frames' old' value' typ',
      h' < h ->
      hm_constraint_stack rho names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n level
        (old' ++ marked_solution_context rho
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform h r n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_variable_body idx ns ty) ->
    hm_layout_wellscoped frames (hvar (hm_index index)).
Proof.
  intros h r n level rho names frames old B env idx ns ty index
    Stack Lexical Linear Index Names IH Derivation.
  unfold hm_open_variable_body in Derivation.
  pose proof (hm_ranked_exists_view_valid h r n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    B env _ Derivation) as Exists.
  simpl in Exists. destruct Exists as (he & w & Height & Witness & Body).
  pose proof (hm_ranked_and_view_valid he r n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    (option B) (extend_environment w env) _ Body) as Both.
  simpl in Both. destruct Both as (hb & rl & rb & BranchHeight & Rank &
    Lookup & Binding).
  assert (LookupClosed : ranked_uniform hb rl n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_lookup (args3 (hm_index index) (hm_names names) w))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact Lookup].
    rewrite instantiate_runtime. simpl. now rewrite Index, Names. }
  assert (BindingClosed : ranked_uniform hb rb n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con w (env ty)))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact Binding].
    rewrite instantiate_runtime. reflexivity. }
  destruct (hm_constraint_ranked_lookup_frame rho names frames old hb rl n level
    index w Stack Lexical LookupClosed) as (key & frame & Name & At & Frame).
  subst w.
  eapply hm_ranked_binding_wellscoped_step; [exact Stack|exact Lexical|
    exact Linear|exact At| |exact BindingClosed].
  intros h' r' names' frames' old' value' typ' Less Stack' Lexical' Linear'
    Ground Branch.
  exact (IH h' r' names' frames' old' value' typ' ltac:(lia)
    Stack' Lexical' Linear' Ground Branch).
Qed.

(** Фокусировка универсального телескопа извлекает его конкретное тело
    на строго меньшей высоте. Условие [P] видит открытую голову и
    сохраняется без равенства зависимых окружений. *)
Lemma hm_guarded_spine_body_observe :
    forall h r n level ctx B (env : environment B) c p target,
    ranked_uniform_back h r n level ctx B env c p target ->
    forall P, hm_ranked_guarded_spine P env c ->
    exists k C (e : environment C) (g : marked_goal C) (head : term C),
      k < h /\ P C e g p head /\ instantiate e head = target /\
      ranked_uniform k r n level ctx C e g.
Proof.
  intros h r n level ctx B env c p target Back.
  induction Back; intros P Shape; simpl in Shape; try contradiction.
  - do 5 eexists. repeat split; eauto; lia.
  - destruct (IHBack P (Shape witness)) as
      (k & C & e0 & g0 & head0 & Less & Policy & Head & Body).
    exists k, C, e0, g0, head0. repeat split; auto; lia.
Qed.

(** Сфокусированная программная клауза переменной порождает структурно
    связный индекс. Никакого предположения о типе найденного значения
    и никакого готового операционного ответа здесь нет. *)
Theorem hm_type_var_focused_wellscoped :
    forall h r n level rho names frames old value typ,
    hm_constraint_stack rho names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression value ->
    (forall h' r' names' frames' old' value' typ',
      h' < h ->
      hm_constraint_stack rho names' frames' old' ->
      hm_lexical_stack names' old' ->
      hm_layout_stack_linear frames' ->
      hm_ground_expression value' ->
      ranked_uniform h' r' n level
        (old' ++ marked_solution_context rho
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names') typ')) ->
      hm_layout_wellscoped frames' value') ->
    ranked_uniform_back h r n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_var))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names names) typ)) ->
    hm_layout_wellscoped frames value.
Proof.
  intros h r n level rho names frames old value typ
    Stack Lexical Linear Ground IH Back.
  destruct (hm_guarded_spine_body_observe h r n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set (solution_environment rho closed_environment)
    (marked_solution_clause rho (marked_translate_clause type_var))
    hm_typeof (instantiate closed_environment
      (args3 value (hm_names names) typ)) Back
    (fun B e g p head => hm_variable_rule_shape g p head)
    (hm_type_var_guarded_spine rho (solution_environment rho closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body).
  destruct Shape as (idx & ns & ty & Predicate & Goal & HeadShape).
  subst g head.
  rewrite instantiate_runtime in Head.
  destruct (hm_variable_head_decode B env idx ns ty value names typ Ground Head)
    as (index & Index & Names).
  assert (Value : value = hvar (hm_index index)).
  { unfold args3, hvar in Head. simpl in Head. rewrite Index in Head.
    unfold hvar. now inversion Head. }
  subst value.
  eapply hm_open_variable_wellscoped_step;
    [exact Stack|exact Lexical|exact Linear|exact Index|exact Names| |exact Body].
  intros h' r' names' frames' old' value' typ' Smaller Stack' Lexical' Linear'
    Ground' Branch.
  exact (IH h' r' names' frames' old' value' typ' ltac:(lia)
    Stack' Lexical' Linear' Ground' Branch).
Qed.

(** Структурный индукционный шаг открытого тела применения. Две реальные
    ветви используют один и тот же конкретный аргументный свидетель;
    для связности его структура и кодировка типа не ограничиваются. *)
Theorem hm_open_application_wellscoped_step :
    forall h r n level rho names frames old B (env : environment B)
      fn arg ns result F X,
    env fn = F -> env arg = X -> env ns = hm_names names ->
    (forall h' r' value' typ', h' < h -> (value' = F \/ value' = X) ->
      ranked_uniform h' r' n level
        (old ++ marked_solution_context rho
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names) typ')) ->
      hm_layout_wellscoped frames value') ->
    ranked_uniform h r n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_application_body fn arg ns result) ->
    hm_layout_wellscoped frames (happ F X).
Proof.
  intros h r n level rho names frames old B env fn arg ns result F X
    EF EX EN IH Derivation.
  unfold hm_open_application_body in Derivation.
  pose proof (hm_ranked_exists_view_valid h r n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    B env _ Derivation) as Exists.
  simpl in Exists. destruct Exists as (he & w & Height & Witness & Body).
  pose proof (hm_ranked_and_view_valid he r n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    (option B) (extend_environment w env) _ Body) as Both.
  simpl in Both. destruct Both as (hb & rl & rr & BranchHeight & Rank &
    Left & Right).
  assert (LeftClosed : ranked_uniform hb rl n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names names) (tarrow w (env result))))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact Left].
    rewrite instantiate_runtime. simpl. now rewrite EF, EN. }
  assert (RightClosed : ranked_uniform hb rr n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 X (hm_names names) w))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact Right].
    rewrite instantiate_runtime. simpl. now rewrite EX, EN. }
  apply hm_ws_apply.
  - exact (IH hb rl F (tarrow w (env result)) ltac:(lia)
      (or_introl eq_refl) LeftClosed).
  - exact (IH hb rr X w ltac:(lia) (or_intror eq_refl) RightClosed).
Qed.

(** Структурный индукционный шаг открытого тела пары: из двух настоящих
    ветвей извлекаются оба подвыражения, а равенство результата и оба
    свидетеля типов остаются произвольными термами полной алгебры. *)
Theorem hm_open_pair_wellscoped_step :
    forall h r n level rho names frames old B (env : environment B)
      left right ns result F X,
    env left = F -> env right = X -> env ns = hm_names names ->
    (forall h' r' value' typ', h' < h -> (value' = F \/ value' = X) ->
      ranked_uniform h' r' n level
        (old ++ marked_solution_context rho
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value' (hm_names names) typ')) ->
      hm_layout_wellscoped frames value') ->
    ranked_uniform h r n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_pair_body left right ns result) ->
    hm_layout_wellscoped frames (hpair F X).
Proof.
  intros h r n level rho names frames old B env left right ns result F X
    EF EX EN IH Derivation.
  unfold hm_open_pair_body in Derivation.
  pose proof (hm_ranked_exists_view_valid h r n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    B env _ Derivation) as Ex1.
  simpl in Ex1. destruct Ex1 as (h1 & w1 & Height1 & Witness1 & Body1).
  pose proof (hm_ranked_exists_view_valid h1 r n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    (option B) (extend_environment w1 env) _ Body1) as Ex2.
  simpl in Ex2. destruct Ex2 as (h2 & w2 & Height2 & Witness2 & Body2).
  pose proof (hm_ranked_and_view_valid h2 r n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Body2) as Outer.
  simpl in Outer. destruct Outer as (h3 & re & rp & Height3 & Rank3 & Eq & Pair).
  pose proof (hm_ranked_and_view_valid h3 rp n level
    (old ++ marked_solution_context rho (marked_translate_context hm_context))
    (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Pair) as Inner.
  simpl in Inner. destruct Inner as (h4 & rl & rr & Height4 & Rank4 & L & R).
  assert (LeftClosed : ranked_uniform h4 rl n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names names) w1))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact L].
    rewrite instantiate_runtime. simpl. now rewrite EF, EN. }
  assert (RightClosed : ranked_uniform h4 rr n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 X (hm_names names) w2))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact R].
    rewrite instantiate_runtime. simpl. now rewrite EX, EN. }
  apply hm_ws_pair.
  - exact (IH h4 rl F w1 ltac:(lia) (or_introl eq_refl) LeftClosed).
  - exact (IH h4 rr X w2 ltac:(lia) (or_intror eq_refl) RightClosed).
Qed.
