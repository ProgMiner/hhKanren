From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Utils.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalLookup
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsBinding
  HM.Constraints.HMConstraintsInduction
  HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsModelInduction
  HM.Focus.HMFocusVariable HM.Focus.HMFocusApplication HM.Focus.HMFocusPair
  HM.Focus.HMFocusLambda HM.Focus.HMFocusLet
  HM.Constraints.HMConstraintsWitness
  HM.Reconstruction.HMReconstructionConstraints HM.Cover.HMCoverReplacement
  Unification.Unification Pure.Uniform.PureUniformStructural
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Стоимость структурного раскрытия

    Стоимость задана отношением в [Prop]: выбор вывода layout не
    устраняется в вычислимое число. Индексы сохраняют полные уравнения,
    уровни и точные списки выделенных слотов. При перечисленных ниже
    условиях стоимость одновременно ограничивает ранг заданного исходного
    вывода снизу и служит рангом синтезируемого вывода. Это утверждение
    о помеченных ранговых секвенциях, а не о завершении поиска. *)

(** ** Свидетельство стоимости и соответствие исходного стека *)

(** Каждое свидетельство стоимости забывается в тот же самый layout. *)
Lemma hm_layout_cost_layout :
    forall stack value typ start level out cost,
    hm_layout_cost stack value typ start level out cost ->
    hm_layout_expr stack value typ start level out.
Proof.
  intros stack value typ start level out cost Cost.
  exists cost. exact Cost.
Qed.

(** Для всякого структурного layout существует стоимость в [Prop].
    Здесь не требуется ни модель уравнений, ни вывод, ни выбор в [Type]. *)
Lemma hm_layout_has_cost :
    forall stack value typ start level out,
    hm_layout_expr stack value typ start level out ->
    exists cost, hm_layout_cost stack value typ start level out cost.
Proof.
  intros stack value typ start level out Layout. exact Layout.
Qed.

(** Скелет исходного стека не фиксирует типы мономорфных кадров и
    специализации схем. Однако положение каждого ключа и точный RHS
    каждого закона вместе с сохранённым старым хвостом имён фиксированы. *)
Inductive hm_cost_source_stack :
    list variable -> list hm_constraint_frame -> marked_context -> Prop :=
(** Пустому списку имён соответствует пустой локальный стек. *)
| hm_cost_source_empty : hm_cost_source_stack [] [] []
(** Исходный факт имеет тот же ключ, но его окружение и тип произвольны. *)
| hm_cost_source_scheme : forall names frames local key symbolic actual,
    hm_cost_source_stack names frames local ->
    ~ In key names ->
    hm_lexical_fact_tree key (marked_env actual) (marked_body actual) ->
    hm_cost_source_stack (key :: names) (hm_cfact key symbolic :: frames)
      (actual :: local)
(** Исходный мономорфный параметр наблюдается как факт того же ключа. *)
| hm_cost_source_mono : forall names frames local key typ actual,
    hm_cost_source_stack names frames local ->
    ~ In key names ->
    hm_lexical_fact_tree key (marked_env actual) (marked_body actual) ->
    hm_cost_source_stack (key :: names) (hm_cmono typ :: frames)
      (actual :: local)
(** Исходный закон хранит буквально тот же RHS и старый список имён. *)
| hm_cost_source_law : forall names frames local key value actual,
    hm_cost_source_stack names frames local ->
    ~ In key names ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (marked_env actual) (marked_body actual) ->
    hm_cost_source_stack (key :: names) (hm_claw value :: frames)
      (actual :: local).

(** Стертый скелет сохраняет лексическую корректность фактического стека,
    необходимую для фокусировки и удаления поздних связываний. *)
Lemma hm_cost_source_lexical :
    forall names frames local,
    hm_cost_source_stack names frames local ->
    hm_lexical_stack names local.
Proof.
  intros names frames local Stack. induction Stack.
  - constructor.
  - constructor; auto.
  - constructor; auto.
  - constructor; auto. right.
    eapply hm_lexical_law_at_lexical; eauto.
Qed.

(** Исходная цепочка связывания выбирает именно замыкание на позиции
    найденного ключа. Связь с какой-либо моделью слотов не требуется. *)
Lemma hm_cost_source_binding_position :
    forall source names frames local i key typ height rank bound level,
    hm_cost_source_stack names frames local ->
    nth_error names i = Some key ->
    ranked_uniform height rank bound level
      (local ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar key) typ)) ->
    exists hb selected,
      height = S hb /\ nth_error local i = Some selected /\
      ranked_uniform_back hb rank bound level
        (local ++ marked_solution_context source
          (marked_translate_context hm_context))
        (marked_binders selected) (marked_env selected) (marked_body selected)
        hm_binding (Con (EVar key) typ).
Proof.
  intros source names frames local i key typ height rank bound level
    Stack At Binding.
  pose proof (hm_ranked_atomic_focus height rank bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment _ Binding) as Focus.
  simpl in Focus.
  destruct Focus as (hb & selected & Height & Member & Back).
  rewrite apply_bound_env_runtime in Back.
  apply in_app_or in Member. destruct Member as [Local|Static].
  - exists hb, selected. split; [exact Height|]. split; [|exact Back].
    eapply (hm_lexical_binding_selected_position names local
      (hm_cost_source_lexical names frames local Stack)
      i key selected hb rank bound level _ typ); eauto.
  - exfalso. exact (hm_static_no_binding_back source selected hb rank bound
      level _ (Con (EVar key) typ) Static Back).
Qed.

(** Позиция закона в символическом стеке определяет синхронную позицию
    его настоящего замыкания и точный старый хвост исходного скелета. *)
Lemma hm_cost_source_law_origin :
    forall names frames local,
    hm_cost_source_stack names frames local ->
    forall i value, nth_error frames i = Some (hm_claw value) ->
    exists keys older prefix suffix later tail key c,
      names = keys ++ key :: older /\ length keys = i /\
      frames = prefix ++ hm_claw value :: suffix /\ length prefix = i /\
      local = later ++ c :: tail /\ length later = i /\
      hm_cost_source_stack older suffix tail /\
      HMConstraintsExtraction.hm_lexical_law_at older key value
        (marked_env c) (marked_body c).
Proof.
  intros names frames local Stack.
  induction Stack as
    [|names frames local key symbolic actual Stack IH Fresh Fact
     |names frames local key typ actual Stack IH Fresh Fact
     |names frames local key value actual Stack IH Fresh Law];
    intros i v At; destruct i as [|i]; simpl in At; try discriminate.
  - destruct (IH i v At) as
      (keys & older & prefix & suffix & later & tail & k & d &
       Names & Nlen & Frames & Flen & Local & Llen & Tail & L).
    exists (key :: keys), older, (hm_cfact key symbolic :: prefix), suffix,
      (actual :: later), tail, k, d.
    simpl. repeat split; auto; congruence.
  - destruct (IH i v At) as
      (keys & older & prefix & suffix & later & tail & k & d &
       Names & Nlen & Frames & Flen & Local & Llen & Tail & L).
    exists (key :: keys), older, (hm_cmono typ :: prefix), suffix,
      (actual :: later), tail, k, d.
    simpl. repeat split; auto; congruence.
  - inversion At; subst v.
    exists [], names, [], frames, [], local, key, actual.
    simpl. repeat split; auto.
  - destruct (IH i v At) as
      (keys & older & prefix & suffix & later & tail & k & d &
       Names & Nlen & Frames & Flen & Local & Llen & Tail & L).
    exists (key :: keys), older, (hm_claw value :: prefix), suffix,
      (actual :: later), tail, k, d.
    simpl. repeat split; auto; congruence.
Qed.

(** ** Допустимость свидетелей и поиск в списке имён *)

(** Код индекса содержит только программные константы и корректен
    в любом мире и при любой границе идентификаторов. *)
Lemma hm_synth_index_witness :
    forall i bound level, runtime_term_wf bound level (hm_index i).
Proof.
  intros i bound level. induction i as [|i [Ids Scope]].
  - split; simpl; [unfold ids_below; simpl; tauto|exact I].
  - split.
    + unfold hsucc. apply ids_below_pair. split.
      * unfold ids_below. simpl. tauto.
      * exact Ids.
    + simpl. split; [exact I|exact Scope].
Qed.

(** Допустимость пары сохраняется при построении runtime-конструктора. *)
Lemma hm_synth_con_witness :
    forall a b bound level,
    runtime_term_wf bound level a -> runtime_term_wf bound level b ->
    runtime_term_wf bound level (Con a b).
Proof.
  intros a b bound level [AI AS] [BI BS]. split.
  - apply ids_below_pair. auto.
  - simpl. auto.
Qed.

(** Ground-код выражения не содержит идентификаторов или переменных,
    поэтому он допустим как свидетель в любом мире. *)
Lemma hm_synth_ground_witness :
    forall value, hm_ground_expression value ->
    forall bound level, runtime_term_wf bound level value.
Proof.
  intros value Ground. induction Ground; intros bound level.
  - split; simpl; [unfold ids_below; simpl; tauto|exact I].
  - split; simpl; [unfold ids_below; simpl; tauto|exact I].
  - unfold hvar. apply hm_synth_con_witness.
    + split; simpl; [unfold ids_below; simpl; tauto|exact I].
    + apply hm_synth_index_witness.
  - unfold hlam. apply hm_synth_con_witness.
    + split; simpl; [unfold ids_below; simpl; tauto|exact I].
    + apply IHGround.
  - unfold happ. repeat apply hm_synth_con_witness;
      try (split; simpl; [unfold ids_below; simpl; tauto|exact I]); auto.
  - unfold hpair. repeat apply hm_synth_con_witness;
      try (split; simpl; [unfold ids_below; simpl; tauto|exact I]); auto.
  - unfold hlet. repeat apply hm_synth_con_witness;
      try (split; simpl; [unfold ids_below; simpl; tauto|exact I]); auto.
Qed.

(** Корректность кодированного непустого списка имён обеспечивает
    корректность и его первого eigen-имени, и всего оставшегося списка.
    Это даёт свидетелей обеих клауз [lookup] без ограничения длины списка. *)
Lemma hm_synth_names_cons_witness :
    forall key names bound level,
    runtime_term_wf bound level (hm_names (key :: names)) ->
    runtime_term_wf bound level (EVar key) /\
      runtime_term_wf bound level (hm_names names).
Proof.
  intros key names bound level [Ids Scope].
  cbn [hm_names hcons] in Ids, Scope.
  apply ids_below_pair in Ids as [_ Ids].
  apply ids_below_pair in Ids as [KeyIds TailIds].
   cbn [scoped_term Terms.term_fold] in Scope.
  destruct Scope as [_ [KeyScope TailScope]].
  split; split; assumption.
Qed.

(** Каждое имя, найденное в корректном списке, допустимо как свидетель
    в том же мире, независимо от его позиции. *)
Lemma hm_synth_nth_witness :
    forall names i key bound level,
    runtime_term_wf bound level (hm_names names) ->
    nth_error names i = Some key -> runtime_term_wf bound level (EVar key).
Proof.
  induction names as [|first rest IH]; intros [|i] key bound level WF At;
    simpl in At; try discriminate.
  - inversion At; subst key.
    now apply (proj1 (hm_synth_names_cons_witness first rest bound level WF)).
  - apply IH with (i := i); [|exact At].
    now apply (proj2 (hm_synth_names_cons_witness first rest bound level WF)).
Qed.

(** Добавление одного корректного значения сохраняет корректность
    полного окружения, независимо от мощности типа старых связующих. *)
Lemma hm_synth_extend_environment_wf :
    forall B (env : environment B) bound level value,
    environment_wf bound level env -> runtime_term_wf bound level value ->
    environment_wf bound level (extend_environment value env).
Proof.
  intros B env bound level value Env Value [b|]; simpl; auto.
Qed.

(** Граница корректного списка имён даёт свежесть нового eigen-ключа
    независимо от его нового уровня. *)
Lemma hm_synth_names_fresh :
    forall names bound level newlevel,
    runtime_term_wf bound level (hm_names names) ->
    ~ In (bound, newlevel) names.
Proof.
  intros names bound level newlevel [Ids _] Member.
  unfold ids_below in Ids. rewrite hm_names_ids in Ids.
  assert (InIds : In bound (map fst names)).
  { apply in_map_iff. exists (bound, newlevel). simpl. auto. }
  specialize (Ids bound InIds). lia.
Qed.

(** Статические клаузы HM конструктивно выводят поиск любой существующей
    позиции в корректном кодированном списке. Ранг поиска равен нулю. *)
Lemma hm_synth_lookup :
    forall names i key bound level pi local,
    runtime_term_wf bound level (hm_names names) ->
    nth_error names i = Some key ->
    exists h, ranked_uniform h 0 bound level
      (local ++ marked_solution_context pi (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_lookup (args3 (hm_index i) (hm_names names) (EVar key))).
Proof.
  induction names as [|first rest IH]; intros [|i] key bound level pi local
    Names At; simpl in At; try discriminate.
  - inversion At; subst key.
    destruct (hm_synth_names_cons_witness first rest bound level Names)
      as [First Rest].
    exists 3. eapply RU_atom with (c := hm_static_solved_closure pi lookup_zero).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. auto.
    + cbn [hm_static_solved_closure lookup_zero marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := EVar first); [exact First|].
      eapply RUB_forall with (witness := hm_names rest); [exact Rest|].
      apply RUB_fact. rewrite apply_bound_env_runtime.
      cbn [apply_bound_env extend_environment args3 hzero hm_index hm_names
        hcons v0 v1]. reflexivity.
  - destruct (hm_synth_names_cons_witness first rest bound level Names)
      as [First Rest].
    destruct (IH i key bound level pi local Rest At) as [h Previous].
    exists (S (S (S (S (S (S h)))))).
    eapply RU_atom with (c := hm_static_solved_closure pi lookup_succ).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. auto.
    + cbn [hm_static_solved_closure lookup_succ marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := hm_index i);
        [apply hm_synth_index_witness|].
      eapply RUB_forall with (witness := EVar first); [exact First|].
      eapply RUB_forall with (witness := hm_names rest); [exact Rest|].
      eapply RUB_forall with (witness := EVar key).
      * eapply hm_synth_nth_witness; eauto.
      * eapply RUB_rule.
        -- rewrite apply_bound_env_runtime.
           cbn [apply_bound_env extend_environment args3 hsucc hm_index hm_names
             hcons v0 v1 v2 v3]. reflexivity.
        -- eapply hm_ranked_atom_instantiate_transport; [|exact Previous].
           rewrite apply_bound_env_runtime.
           cbn [apply_bound_env extend_environment args3 v0 v1 v2 v3]. reflexivity.
Qed.

(** ** Синтез обратных цепочек для локальных связываний *)

(** Фиксированная фактная трасса строит обратную цепочку ранга ноль:
    каждый символический свидетель применяется ровно один раз, а
    согласование окружений предъявляется поточечно, без равенства функций. *)
Lemma hm_synth_fact_trace_back :
    forall B (c : marked_clause B) (env : environment B) key typ witnesses,
    hm_fact_witness_trace c env key typ witnesses ->
    forall pi actual bound level ctx,
    (forall b, actual b = subst_logical pi (env b)) ->
    Forall (fun w => runtime_term_wf bound level (subst_logical pi w)) witnesses ->
    exists h, ranked_uniform_back h 0 bound level ctx B actual
      (marked_solution_clause pi c) hm_binding
      (Con (EVar key) (subst_logical pi typ)).
Proof.
  intros B c. induction c; intros env key typ witnesses Trace
    pi actual bound level ctx Agree Witnesses;
    cbn [hm_fact_witness_trace] in Trace; try contradiction.
  - destruct Trace as [_ [Pred Head]]. subst n.
    exists 0. cbn [marked_solution_clause]. apply RUB_fact.
    assert (E : apply_bound_env actual (solution_term pi t) =
      subst_logical pi (apply_bound_env env t)).
    { rewrite <- apply_bound_env_solution_term.
      apply hm_fact_instantiate_environment. exact Agree. }
    rewrite E, Head. reflexivity.
  - destruct Trace as (w & tail & -> & Trace).
    inversion Witnesses as [|? ? Witness TailWitnesses]; subst.
    destruct (IHc (extend_environment w env) key typ tail Trace pi
      (extend_environment (subst_logical pi w) actual) bound level ctx)
      as (h & Back).
    + intros [b|]; simpl; [apply Agree|reflexivity].
    + exact TailWitnesses.
    + exists (S h). cbn [marked_solution_clause].
      eapply RUB_forall; eauto.
  - destruct Trace as [Left|Right].
    + destruct (IHc1 env key typ witnesses Left pi actual bound level ctx
        Agree Witnesses) as (h & Back).
      exists (S h). cbn [marked_solution_clause]. now apply RUB_and_l.
    + destruct (IHc2 env key typ witnesses Right pi actual bound level ctx
        Agree Witnesses) as (h & Back).
      exists (S h). cbn [marked_solution_clause]. now apply RUB_and_r.
Qed.

(** Статическая клауза переменной соединяет конструктивный [lookup]
    с произвольным уже построенным связыванием того же ключа.
    Высоты согласуются отдельно; ранг связывания сохраняется. *)
Lemma hm_synth_variable_from_binding :
    forall pi names local i key typ bound level hb rb,
    runtime_term_wf bound level (hm_names names) ->
    runtime_term_wf bound level typ ->
    nth_error names i = Some key ->
    ranked_uniform hb rb bound level
      (local ++ marked_solution_context pi (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar key) typ)) ->
    exists h, ranked_uniform h rb bound level
      (local ++ marked_solution_context pi (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 (hvar (hm_index i)) (hm_names names) typ)).
Proof.
  intros pi names local i key typ bound level hb rb NamesWF TypeWF KeyAt Binding.
  destruct (hm_synth_lookup names i key bound level pi local NamesWF KeyAt)
    as (hl & Lookup).
  assert (KeyWF : runtime_term_wf bound level (EVar key)).
  { eapply hm_synth_nth_witness; eauto. }
  set (common := Nat.max hl hb).
  exists (S (S (S (S (S (S (S common))))))).
  eapply RU_atom with (c := hm_static_solved_closure pi type_var).
  - apply in_or_app. right. apply hm_static_solved_closure_member.
    unfold hm_program. simpl. tauto.
  - cbn [hm_static_solved_closure type_var marked_translate_closure
      marked_solution_closure marked_translate_clause marked_solution_clause].
    eapply RUB_forall with (witness := hm_index i).
    + apply hm_synth_index_witness.
    + eapply RUB_forall with (witness := hm_names names).
      * exact NamesWF.
      * eapply RUB_forall with (witness := typ).
        -- exact TypeWF.
        -- eapply RUB_rule.
           ++ rewrite apply_bound_env_runtime.
              cbn [apply_bound_env extend_environment args3 hvar v0 v1 v2].
              reflexivity.
           ++ eapply RU_exists with (t := EVar key); [exact KeyWF|].
              replace rb with (conjunction_rank false 0 rb)
                by (unfold conjunction_rank; simpl; lia).
              eapply (RU_and common 0 rb bound level _ _ _ false).
              ** eapply hm_ranked_atom_instantiate_transport; [|].
                 --- rewrite apply_bound_env_runtime.
                     cbn [apply_bound_env extend_environment args3 v0 v1 v2 v3].
                     reflexivity.
                 --- eapply (proj1 hm_cover_ranked_height_monotone);
                       [exact Lookup|unfold common; apply Nat.le_max_l].
              ** eapply hm_ranked_atom_instantiate_transport; [|].
                 --- rewrite apply_bound_env_runtime.
                     cbn [apply_bound_env extend_environment v0 v1]. reflexivity.
                 --- eapply (proj1 hm_cover_ranked_height_monotone);
                       [exact Binding|unfold common; apply Nat.le_max_r].
Qed.

(** Открытый экземпляр закона строит обратную цепочку из вывода его
    фиксированной посылки, без равенства функций окружений. *)
Lemma hm_synth_law_instance_back :
    forall B (d : marked_clause B) (env : environment B)
      saved key value typ h cost bound level ctx,
    hm_lexical_law_instance saved key value typ env d ->
    ranked_uniform h cost bound level ctx Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names saved) typ)) ->
    ranked_uniform_back (S h) cost bound level ctx B env d hm_binding
      (Con (EVar key) typ).
Proof.
  intros B d. destruct d as [p hd|g p hd|inner|left right];
    intros env saved key value typ h cost bound level ctx Shape RHS;
    cbn [hm_lexical_law_instance] in Shape; try contradiction.
  destruct Shape as [Query [Pred Head]].
  subst hd.
  destruct p as [p query|a b| | |tag a b|a b|a|a|d a];
    cbn [hm_lexical_law_query] in Query; try contradiction.
  destruct Query as [Pred QueryHead].
  subst query.
  apply RUB_rule; [exact Head|].
  eapply hm_ranked_atom_instantiate_transport; [|exact RHS].
  rewrite apply_bound_env_runtime. symmetry. exact QueryHead.
Qed.

(** ** Синтез вывода точного ранга по модели раскладки *)

(** Синтез: один layout и его модель строят вывод ровно
    заданной стоимости. Полная корректность контекста предъявлена явно;
    уровень образа каждого слота проверяется в мире самого слота.
    Исходный вывод и факторизация отсутствуют в предпосылках. *)
Theorem hm_layout_cost_synth_pi :
    forall pi names frames local value typ start level out cost bound,
    scoped_instance pi ->
    hm_constraint_stack pi names frames local ->
    hm_lexical_stack names local ->
    hm_layout_stack_linear frames ->
    hm_ground_expression value ->
    hm_layout_cost frames value typ start level out cost ->
    equations_model pi (hm_layout_work out) ->
    context_wf bound level
      (erase_context
        (local ++ marked_solution_context pi
          (marked_translate_context hm_context))) ->
    runtime_term_wf bound level (hm_names names) ->
    runtime_term_wf bound level (subst_logical pi typ) ->
    (forall x, In x (hm_layout_slots out) ->
      runtime_term_wf bound (snd x) (pi x)) ->
    exists h, ranked_uniform h cost bound level
      (local ++ marked_solution_context pi (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) (subst_logical pi typ))).
Proof.
  intros pi names frames local value typ start level out cost bound
    Scoped Stack Lexical Linear Ground Cost Model ContextWF NamesWF TypeWF Slots.
  revert pi names local bound Scoped Stack Lexical Linear Ground Model
    ContextWF NamesWF TypeWF Slots.
  induction Cost; intros pi names local bound Scoped Stack Lexical Linear Ground
    Model ContextWF NamesWF TypeWF Slots.
  - (* Целая константа. *)
    assert (Equal : subst_logical pi typ = tint).
    { inversion Model as [|? ? Equation]; subst.
      cbn in Equation. exact Equation. }
    rewrite Equal. exists 2.
    eapply RU_atom with (c := hm_static_solved_closure pi type_int).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. auto.
    + cbn [hm_static_solved_closure type_int marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := hm_names names).
      * exact NamesWF.
      * apply RUB_fact. rewrite apply_bound_env_runtime.
        cbn [apply_bound_env extend_environment args3 v0 hint tint]. reflexivity.
  - (* Булева константа. *)
    assert (Equal : subst_logical pi typ = tbool).
    { inversion Model as [|? ? Equation]; subst.
      cbn in Equation. exact Equation. }
    rewrite Equal. exists 2.
    eapply RU_atom with (c := hm_static_solved_closure pi type_bool).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. auto.
    + cbn [hm_static_solved_closure type_bool marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := hm_names names).
      * exact NamesWF.
      * apply RUB_fact. rewrite apply_bound_env_runtime.
        cbn [apply_bound_env extend_environment args3 v0 hbool tbool]. reflexivity.
  - (* Мономорфный кадр. *)
    assert (Equal : subst_logical pi typ = subst_logical pi u).
    { inversion Model as [|? ? Equation]; subst.
      cbn in Equation. exact Equation. }
    rewrite Equal.
    destruct (hm_reconstruction_mono_binding pi names stack local i u
      bound level (marked_solution_context pi (marked_translate_context hm_context))
      Stack H) as (key & KeyAt & Binding).
    destruct (hm_synth_lookup names i key bound level pi local NamesWF KeyAt)
      as (h & Lookup).
    assert (KeyWF : runtime_term_wf bound level (EVar key)).
    { eapply hm_synth_nth_witness; eauto. }
    set (common := Nat.max h 1).
    exists (S (S (S (S (S (S (S common))))))).
    eapply RU_atom with (c := hm_static_solved_closure pi type_var).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. tauto.
    + cbn [hm_static_solved_closure type_var marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := hm_index i).
      * apply hm_synth_index_witness.
      * eapply RUB_forall with (witness := hm_names names).
        -- exact NamesWF.
        -- eapply RUB_forall with (witness := subst_logical pi u).
           ++ rewrite <- Equal. exact TypeWF.
           ++ eapply RUB_rule.
              ** rewrite apply_bound_env_runtime.
                 cbn [apply_bound_env extend_environment args3 hvar v0 v1 v2].
                 reflexivity.
              ** eapply RU_exists with (t := EVar key); [exact KeyWF|].
                 eapply (RU_and common 0 0 bound level _ _ _ false).
                 --- eapply hm_ranked_atom_instantiate_transport; [|].
                     +++ rewrite apply_bound_env_runtime.
                         cbn [apply_bound_env extend_environment args3 v0 v1 v2 v3].
                         reflexivity.
                     +++ eapply (proj1 hm_cover_ranked_height_monotone);
                           [exact Lookup|unfold common; apply Nat.le_max_l].
                 --- eapply hm_ranked_atom_instantiate_transport; [|].
                     +++ rewrite apply_bound_env_runtime.
                         cbn [apply_bound_env extend_environment v0 v1]. reflexivity.
                     +++ eapply (proj1 hm_cover_ranked_height_monotone);
                           [exact Binding|unfold common; apply Nat.le_max_r].
  - (* Линейный фактный телескоп. *)
    assert (Equal : subst_logical pi typ = subst_logical pi u).
    { inversion Model as [|? ? Equation]; subst.
      cbn in Equation. exact Equation. }
    destruct (hm_reconstruction_frame_name pi names stack local Stack i
      (hm_cfact key c) H) as (found & NameAt).
    destruct (hm_constraint_stack_position pi names stack local Stack i found
      NameAt) as (frame & actual & FrameAt & ActualAt & Corresponds).
    rewrite H in FrameAt. inversion FrameAt; subst frame.
    cbn [hm_frame_corresponds] in Corresponds.
    destruct Corresponds as [Key [Actual Fact]]. subst found actual.
    assert (Trace : hm_fact_witness_trace (marked_body c) (marked_env c)
      key u (map LVar slots)).
    { eapply hm_layout_fact_trace. exact H1. }
    assert (Levels : Forall (fun x => snd x = level) slots).
    { destruct (hm_layout_fact_slot_range (marked_binders c) (marked_body c)
        (marked_env c) key start level stop slots u H1) as (_ & _ & L).
      exact L. }
    assert (Witnesses : Forall
      (fun w => runtime_term_wf bound level (subst_logical pi w)) (map LVar slots)).
    { apply Forall_forall. intros w Member.
      apply in_map_iff in Member. destruct Member as [x [<- Member]].
      simpl. specialize (Slots x Member).
      apply Forall_forall with (x := x) in Levels; [|exact Member].
      now rewrite Levels in Slots. }
    destruct (hm_synth_fact_trace_back (marked_binders c) (marked_body c)
      (marked_env c) key u (map LVar slots) Trace pi
      (solution_environment pi (marked_env c)) bound level
      (local ++ marked_solution_context pi (marked_translate_context hm_context))
      ltac:(intros b; reflexivity) Witnesses)
      as (hb & Back).
    assert (Binding : ranked_uniform (S hb) 0 bound level
        (local ++ marked_solution_context pi (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_binding (Con (EVar key) (subst_logical pi u)))).
    { eapply RU_atom with (c := marked_solution_closure pi c).
      - apply in_or_app. left. eapply nth_error_In. exact ActualAt.
      - rewrite apply_bound_env_runtime. exact Back. }
    rewrite Equal.
    eapply hm_synth_variable_from_binding;
      [exact NamesWF| |exact NameAt|exact Binding].
    now rewrite <- Equal.
  - (* Точный сохранённый RHS закона. *)
    assert (LawPosition :
      nth_error (prefix ++ hm_claw value :: older) i = Some (hm_claw value)).
    { rewrite <- H. apply Utils.nth_error_after_prefix. }
    destruct (hm_constraint_stack_law_origin pi names
      (prefix ++ hm_claw value :: older) local Stack i value LawPosition)
      as (keys & saved & prefix' & suffix & later & tail & key & selected &
        Names & KeysLen & Frames & PrefixLen & Local & LaterLen & TailStack & Law).
    assert (Suffix : suffix = older).
    { destruct (Utils.list_split_unique hm_constraint_frame prefix prefix'
        (hm_claw value) (hm_claw value) older suffix ltac:(lia) Frames)
        as [_ Equal]. symmetry. exact Equal. }
    subst suffix.
    assert (KeyAt : nth_error names i = Some key).
    { rewrite Names, <- KeysLen. apply Utils.nth_error_after_prefix. }
    assert (TailLexical : hm_lexical_stack saved tail).
    { pose proof (hm_lexical_stack_split_tail keys later saved tail key selected
        ltac:(lia) ltac:(rewrite <- Names, <- Local; exact Lexical)) as Pair.
      exact (proj1 Pair). }
    assert (TailLinear : hm_layout_stack_linear older).
    { intros k c Member. apply Linear. apply in_or_app. right. simpl. auto. }
    assert (GroundRHS : hm_ground_expression value).
    { destruct selected as [B d env]. simpl in Law.
      unfold HMConstraintsExtraction.hm_lexical_law_at in Law.
      destruct d; simpl in Law; tauto. }
    assert (SavedNamesWF : runtime_term_wf bound level (hm_names saved)).
    { rewrite Names in NamesWF.
      clear Names KeysLen.
      revert NamesWF. induction keys as [|first rest IH]; intros NamesWF.
      - simpl in NamesWF.
        exact (proj2 (hm_synth_names_cons_witness key saved bound level NamesWF)).
      - simpl in NamesWF.
        apply IH.
        exact (proj2
          (hm_synth_names_cons_witness first (rest ++ key :: saved)
            bound level NamesWF)). }
    assert (TailWF : context_wf bound level
      (erase_context
        (tail ++ marked_solution_context pi (marked_translate_context hm_context)))).
    { unfold context_wf, erase_context in *.
      rewrite Local, !map_app in ContextWF.
      repeat rewrite Forall_app in ContextWF. simpl in ContextWF.
      rewrite map_app, Forall_app.
      destruct ContextWF as [[_ SelectedTail] ProgramWF].
      split; [inversion SelectedTail; assumption|exact ProgramWF]. }
    assert (LaterWF : context_wf bound level (erase_context (later ++ [selected]))).
    { unfold context_wf, erase_context in *.
      rewrite Local, !map_app in ContextWF.
      rewrite map_app. repeat rewrite Forall_app in *.
      simpl in ContextWF. destruct ContextWF as [[Later SelectedTail] _].
      split; [exact Later|]. inversion SelectedTail; subst.
      constructor; [assumption|constructor]. }
    destruct (IHCost pi saved tail bound Scoped TailStack TailLexical TailLinear
      GroundRHS Model TailWF SavedNamesWF TypeWF Slots) as (h & RHS).
    assert (ContextEq :
      local ++ marked_solution_context pi (marked_translate_context hm_context) =
      (later ++ [selected]) ++ tail ++
        marked_solution_context pi (marked_translate_context hm_context)).
    { rewrite Local. repeat rewrite <- app_assoc. reflexivity. }
    assert (WideRHS : ranked_uniform h cost bound level
      (local ++ marked_solution_context pi (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names saved) (subst_logical pi typ)))).
    { rewrite ContextEq. eapply hm_ranked_replay_to_later; eauto. }
    assert (Binding : exists hb, ranked_uniform hb cost bound level
      (local ++ marked_solution_context pi (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar key) (subst_logical pi typ)))).
    { destruct selected as [B d env]. simpl in *.
      destruct d as [p hd|g p hd|body2|d1 d2];
        cbn [HMConstraintsExtraction.hm_lexical_law_at] in Law;
        try contradiction.
      destruct Law as [GroundValue All].
      specialize (All (subst_logical pi typ)).
      exists (S (S (S h))).
      eapply RU_atom with
        (c := {| marked_binders := _; marked_body := MDForall d;
                 marked_env := env |}).
      - apply in_or_app. left. rewrite Local. apply in_or_app. right. simpl. auto.
      - rewrite apply_bound_env_runtime. simpl.
        eapply RUB_forall with (witness := subst_logical pi typ); [exact TypeWF|].
        eapply hm_synth_law_instance_back; eauto. }
    destruct Binding as [hb Binding].
    eapply hm_synth_variable_from_binding; eauto.
  - (* Открытое тело λ. *)
    cbn [hm_layout_work] in Model.
    inversion Model as [|? ? Equation BodyModel]; subst.
    assert (ArgWF : runtime_term_wf bound level (pi (start, level))).
    { specialize (Slots (start, level)).
      cbn [hm_layout_slots] in Slots. apply Slots. now left. }
    assert (BodyTypeWF : runtime_term_wf bound level (pi (S start, level))).
    { specialize (Slots (S start, level)).
      cbn [hm_layout_slots] in Slots. apply Slots. now right; left. }
    assert (FreshKey : ~ In (bound, S level) names).
    { eapply hm_synth_names_fresh. exact NamesWF. }
    assert (EigenWF : runtime_term_wf (S bound) (S level) (EVar (bound, S level))).
    { unfold runtime_term_wf, ids_below. simpl. split.
      - intros j [Equal|Impossible]; [subst j; lia|contradiction].
      - lia. }
    assert (OldNamesLift : runtime_term_wf (S bound) (S level) (hm_names names)).
    { eapply (runtime_wf_mono (hm_names names) bound (S bound)
        level (S level)); [lia|lia|exact NamesWF]. }
    assert (NewNamesWF : runtime_term_wf (S bound) (S level)
      (hm_names ((bound, S level) :: names))).
    { cbn [hm_names hcons]. repeat apply hm_synth_con_witness; auto.
      split; simpl; [unfold ids_below; simpl; tauto|exact I]. }
    assert (ContextLift : context_wf (S bound) (S level)
      (erase_context
        (local ++ marked_solution_context pi (marked_translate_context hm_context)))).
    { eapply (context_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact ContextWF]. }
    assert (BodySlots : forall z, In z (hm_layout_slots inner) ->
      runtime_term_wf (S bound) (snd z) (pi z)).
    { intros z Member. specialize (Slots z).
      assert (InParent : In z
        ((start, level) :: (S start, level) :: hm_layout_slots inner))
        by (right; right; exact Member).
      cbn [hm_layout_slots] in Slots.
      destruct (Slots InParent) as [Ids Scope].
      split; [exact (ids_below_mono bound (S bound) (pi z) ltac:(lia) Ids)
        |exact Scope]. }
    assert (BodyGround : hm_ground_expression body).
    { inversion Ground; subst; try discriminate; assumption. }
    assert (BodyWF : runtime_term_wf bound level body).
    { now apply hm_synth_ground_witness. }
    assert (ArrowEq : subst_logical pi typ =
      tarrow (pi (start, level)) (pi (S start, level))).
    { cbn [subst_logical tarrow] in Equation. exact Equation. }
    set (e0 := solution_environment pi closed_environment).
    set (e1 := extend_environment body e0).
    set (e2 := extend_environment (hm_names names) e1).
    set (e3 := extend_environment (subst_logical pi typ) e2).
    set (e4 := extend_environment (pi (start, level)) e3).
    set (e5 := extend_environment (pi (S start, level)) e4).
    set (e6 := extend_environment (EVar (bound, S level)) e5).
    set (newlocal :=
      {| marked_binders := option (option (option (option (option
          (option Empty_set)))));
         marked_body := MDAtom hm_binding
           (Con (BVar None) (BVar (Some (Some None))));
         marked_env := e6 |}).
    assert (Env5WF : environment_wf bound level e5).
    { unfold e5, e4, e3, e2, e1, e0.
      apply hm_synth_extend_environment_wf; [|exact BodyTypeWF].
      apply hm_synth_extend_environment_wf; [|exact ArgWF].
      apply hm_synth_extend_environment_wf; [|exact TypeWF].
      apply hm_synth_extend_environment_wf; [|exact NamesWF].
      apply hm_synth_extend_environment_wf; [|exact BodyWF].
      intros []. }
    assert (Env6WF : environment_wf (S bound) (S level) e6).
    { unfold e6. apply hm_synth_extend_environment_wf; [|exact EigenWF].
      intros z. eapply (runtime_wf_mono (e5 z) bound (S bound)
        level (S level)); [lia|lia|apply Env5WF]. }
    assert (NextStack : hm_constraint_stack pi ((bound, S level) :: names)
      (hm_cmono (LVar (start, level)) :: stack) (newlocal :: local)).
    { apply hm_cs_mono; [exact Stack|exact FreshKey|].
      unfold newlocal, e6, e5, e4.
      eapply hm_constraint_lambda_mono with (b := None); reflexivity. }
    assert (NextLexical : hm_lexical_stack ((bound, S level) :: names)
      (newlocal :: local)).
    { unfold newlocal. eapply hm_lexical_push_lambda with (b := None);
        [exact Lexical|exact FreshKey|reflexivity]. }
    assert (NextLinear : hm_layout_stack_linear
      (hm_cmono (LVar (start, level)) :: stack)).
    { intros key c Member. simpl in Member. destruct Member as [E|Member];
        [discriminate|now apply Linear]. }
    assert (NewContextWF : context_wf (S bound) (S level)
      (erase_context ((newlocal :: local) ++
        marked_solution_context pi (marked_translate_context hm_context)))).
    { simpl. constructor.
      - unfold newlocal. simpl. split; [exact Env6WF|].
        change (True /\ True). tauto.
      - exact ContextLift. }
    assert (BodyTypeLift :
      runtime_term_wf (S bound) (S level) (pi (S start, level))).
    { eapply (runtime_wf_mono (pi (S start, level)) bound (S bound)
        level (S level)); [lia|lia|exact BodyTypeWF]. }
    destruct (IHCost pi ((bound, S level) :: names) (newlocal :: local)
      (S bound) Scoped NextStack NextLexical NextLinear BodyGround BodyModel
      NewContextWF NewNamesWF BodyTypeLift BodySlots) as (h & BodyProof).
    exists (S (S (S (S (S (S (S (S (S (S h)))))))))).
    eapply RU_atom with (c := hm_static_solved_closure pi type_lam).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. tauto.
    + cbn [hm_static_solved_closure type_lam marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := body); [exact BodyWF|].
      eapply RUB_forall with (witness := hm_names names); [exact NamesWF|].
      eapply RUB_forall with (witness := subst_logical pi typ); [exact TypeWF|].
      eapply RUB_rule.
      * rewrite apply_bound_env_runtime.
        cbn [apply_bound_env extend_environment args3 hlam v0 v1 v2]. reflexivity.
      * eapply RU_exists with (t := pi (start, level)); [exact ArgWF|].
        eapply RU_exists with (t := pi (S start, level)); [exact BodyTypeWF|].
        replace cost with (conjunction_rank false 0 cost)
          by (unfold conjunction_rank; simpl; lia).
        eapply (RU_and (S (S h)) 0 cost bound level _ _ _ false).
        -- apply RU_eq. cbn [apply_bound_env extend_environment tarrow v0 v1 v2].
           exact ArrowEq.
        -- apply RU_forall.
           ++ exact ContextWF.
           ++ exact Env5WF.
           ++ cbn [erase_goal erase_clause marked_solution_goal
                marked_solution_clause marked_translate_goal marked_translate_clause
                 goal_wf clause_wf TermBinders.formula_term_wf Terms.term_fold
                 binding_fact typeof args3 hcons v0 v1 v2 v3 v4 v5
                 solution_term]. tauto.
           ++ apply RU_implies.
              eapply hm_ranked_atom_instantiate_transport; [|exact BodyProof].
              ** rewrite apply_bound_env_runtime.
                 cbn [apply_bound_env extend_environment args3 hcons v0 v1 v2 v3
                   v4 v5 e6 e5 e4 e3 e2 e1 e0].
                 reflexivity.
  - (* Применение и общий слот. *)
    cbn [hm_layout_work] in Model.
    apply Forall_app in Model as [LeftModel RightModel].
    assert (ArgWF : runtime_term_wf bound level (pi (start, level))).
    { specialize (Slots (start, level)).
      cbn [hm_layout_slots] in Slots. apply Slots. now left. }
    assert (ArrowWF :
      runtime_term_wf bound level (subst_logical pi (tarrow (LVar (start, level)) typ))).
    { cbn [subst_logical tarrow]. repeat apply hm_synth_con_witness; auto.
      split; simpl; [unfold ids_below; simpl; tauto|exact I]. }
    assert (LeftSlots : forall z, In z (hm_layout_slots left) ->
      runtime_term_wf bound (snd z) (pi z)).
    { intros z Member. apply Slots. cbn [hm_layout_slots].
      right. apply in_or_app. now left. }
    assert (RightSlots : forall z, In z (hm_layout_slots right) ->
      runtime_term_wf bound (snd z) (pi z)).
    { intros z Member. apply Slots. cbn [hm_layout_slots].
      right. apply in_or_app. now right. }
    destruct (hm_ground_application_parts f x Ground) as [GroundF GroundX].
    destruct (IHCost1 pi names local bound Scoped Stack Lexical Linear GroundF
      LeftModel ContextWF NamesWF ArrowWF LeftSlots) as (hl & LeftProof).
    destruct (IHCost2 pi names local bound Scoped Stack Lexical Linear GroundX
      RightModel ContextWF NamesWF ArgWF RightSlots) as (hr & RightProof).
    set (common := Nat.max hl hr).
    exists (S (S (S (S (S (S (S (S common)))))))).
    eapply RU_atom with (c := hm_static_solved_closure pi type_app).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. tauto.
    + cbn [hm_static_solved_closure type_app marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := f).
      * now apply hm_synth_ground_witness.
      * eapply RUB_forall with (witness := x).
        -- now apply hm_synth_ground_witness.
        -- eapply RUB_forall with (witness := hm_names names).
           ++ exact NamesWF.
           ++ eapply RUB_forall with (witness := subst_logical pi typ).
              ** exact TypeWF.
              ** eapply RUB_rule.
                 --- rewrite apply_bound_env_runtime.
                     cbn [apply_bound_env extend_environment args3 happ v0 v1 v2 v3].
                     reflexivity.
                 --- eapply RU_exists with (t := pi (start, level));
                       [exact ArgWF|].
                     eapply (RU_and common a b bound level _ _ _ false).
                     +++ eapply hm_ranked_atom_instantiate_transport; [|].
                         *** rewrite apply_bound_env_runtime.
                             cbn [apply_bound_env extend_environment args3 tarrow
                               v0 v1 v2 v3 v4]. reflexivity.
                         *** eapply (proj1 hm_cover_ranked_height_monotone);
                               [exact LeftProof|unfold common; apply Nat.le_max_l].
                     +++ eapply hm_ranked_atom_instantiate_transport; [|].
                         *** rewrite apply_bound_env_runtime.
                             cbn [apply_bound_env extend_environment args3
                               v0 v1 v2 v3]. reflexivity.
                         *** eapply (proj1 hm_cover_ranked_height_monotone);
                               [exact RightProof|unfold common; apply Nat.le_max_r].
  - (* Два слота пары. *)
    cbn [hm_layout_work] in Model.
    inversion Model as [|? ? Equation RestModel]; subst.
    apply Forall_app in RestModel as [LeftModel RightModel].
    assert (Equal : subst_logical pi typ =
      tpair (pi (start, level)) (pi (S start, level))).
    { cbn [subst_logical tpair] in Equation. exact Equation. }
    assert (FirstWF : runtime_term_wf bound level (pi (start, level))).
    { specialize (Slots (start, level)).
      cbn [hm_layout_slots] in Slots. apply Slots. now left. }
    assert (SecondWF : runtime_term_wf bound level (pi (S start, level))).
    { specialize (Slots (S start, level)).
      cbn [hm_layout_slots] in Slots. apply Slots. now right; left. }
    assert (LeftSlots : forall z, In z (hm_layout_slots left) ->
      runtime_term_wf bound (snd z) (pi z)).
    { intros z Member. apply Slots. cbn [hm_layout_slots].
      right. right. apply in_or_app. now left. }
    assert (RightSlots : forall z, In z (hm_layout_slots right) ->
      runtime_term_wf bound (snd z) (pi z)).
    { intros z Member. apply Slots. cbn [hm_layout_slots].
      right. right. apply in_or_app. now right. }
    destruct (hm_ground_pair_parts x y Ground) as [GroundX GroundY].
    destruct (IHCost1 pi names local bound Scoped Stack Lexical Linear GroundX
      LeftModel ContextWF NamesWF FirstWF LeftSlots) as (hl & LeftProof).
    destruct (IHCost2 pi names local bound Scoped Stack Lexical Linear GroundY
      RightModel ContextWF NamesWF SecondWF RightSlots) as (hr & RightProof).
    set (common := Nat.max hl hr).
    exists (S (S (S (S (S (S (S (S (S (S common)))))))))).
    eapply RU_atom with (c := hm_static_solved_closure pi type_pair).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. tauto.
    + cbn [hm_static_solved_closure type_pair marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := x).
      * now apply hm_synth_ground_witness.
      * eapply RUB_forall with (witness := y).
        -- now apply hm_synth_ground_witness.
        -- eapply RUB_forall with (witness := hm_names names).
           ++ exact NamesWF.
           ++ eapply RUB_forall with (witness := subst_logical pi typ).
              ** exact TypeWF.
              ** eapply RUB_rule.
                 --- rewrite apply_bound_env_runtime.
                     cbn [apply_bound_env extend_environment args3 hpair v0 v1 v2 v3].
                     reflexivity.
                 --- eapply RU_exists with (t := pi (start, level));
                       [exact FirstWF|].
                     eapply RU_exists with (t := pi (S start, level));
                       [exact SecondWF|].
                     change (Nat.max a b) with
                       (conjunction_rank false 0 (Nat.max a b)).
                     eapply (RU_and (S common) 0 (Nat.max a b)
                       bound level _ _ _ false).
                     +++ apply RU_eq. cbn [apply_bound_env extend_environment
                           tpair v0 v1 v2]. exact Equal.
                     +++ eapply (RU_and common a b bound level _ _ _ false).
                         *** eapply hm_ranked_atom_instantiate_transport; [|].
                             ---- rewrite apply_bound_env_runtime.
                                  cbn [apply_bound_env extend_environment args3
                                    v0 v1 v2 v3 v4 v5]. reflexivity.
                             ---- eapply (proj1 hm_cover_ranked_height_monotone);
                                    [exact LeftProof|unfold common; apply Nat.le_max_l].
                         *** eapply hm_ranked_atom_instantiate_transport; [|].
                             ---- rewrite apply_bound_env_runtime.
                                  cbn [apply_bound_env extend_environment args3
                                    v0 v1 v2 v3 v4]. reflexivity.
                             ---- eapply (proj1 hm_cover_ranked_height_monotone);
                                    [exact RightProof|unfold common; apply Nat.le_max_r].
  - (* Помеченное раскрытие let. *)
    cbn [hm_layout_work] in Model.
    apply Forall_app in Model as [FirstModel SecondModel].
    assert (ValueTypeWF : runtime_term_wf bound (S level) (pi (start, S level))).
    { specialize (Slots (start, S level)).
      cbn [hm_layout_slots] in Slots. apply Slots. now left. }
    assert (FreshKey : ~ In (bound, S level) names).
    { eapply hm_synth_names_fresh. exact NamesWF. }
    assert (EigenWF : runtime_term_wf (S bound) (S level) (EVar (bound, S level))).
    { unfold runtime_term_wf, ids_below. simpl. split.
      - intros j [Equal|Impossible]; [subst j; lia|contradiction].
      - lia. }
    assert (ContextLift : context_wf (S bound) (S level)
      (erase_context
        (local ++ marked_solution_context pi (marked_translate_context hm_context)))).
    { eapply (context_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact ContextWF]. }
    assert (FirstSlots : forall z, In z (hm_layout_slots first) ->
      runtime_term_wf (S bound) (snd z) (pi z)).
    { intros z Member. specialize (Slots z).
      cbn [hm_layout_slots] in Slots.
      destruct (Slots ltac:(right; apply in_or_app; now left)) as [Ids Scope].
      split; [exact (ids_below_mono bound (S bound) (pi z) ltac:(lia) Ids)
        |exact Scope]. }
    assert (SecondSlots : forall z, In z (hm_layout_slots second) ->
      runtime_term_wf (S bound) (snd z) (pi z)).
    { intros z Member. specialize (Slots z).
      cbn [hm_layout_slots] in Slots.
      destruct (Slots ltac:(right; apply in_or_app; now right)) as [Ids Scope].
      split; [exact (ids_below_mono bound (S bound) (pi z) ltac:(lia) Ids)
        |exact Scope]. }
    assert (GroundValue : hm_ground_expression value).
    { inversion Ground; subst; try discriminate; assumption. }
    assert (GroundBody : hm_ground_expression body).
    { inversion Ground; subst; try discriminate; assumption. }
    assert (ValueWF : runtime_term_wf bound level value).
    { now apply hm_synth_ground_witness. }
    assert (BodyWF : runtime_term_wf bound level body).
    { now apply hm_synth_ground_witness. }
    assert (NamesLift : runtime_term_wf (S bound) (S level) (hm_names names)).
    { eapply (runtime_wf_mono (hm_names names) bound (S bound)
        level (S level)); [lia|lia|exact NamesWF]. }
    assert (TypeLift : runtime_term_wf (S bound) (S level) (subst_logical pi typ)).
    { eapply (runtime_wf_mono (subst_logical pi typ) bound (S bound)
        level (S level)); [lia|lia|exact TypeWF]. }
    assert (ValueTypeLift :
      runtime_term_wf (S bound) (S level) (pi (start, S level))).
    { eapply (runtime_wf_mono (pi (start, S level)) bound (S bound)
        (S level) (S level)); [lia|lia|exact ValueTypeWF]. }
    assert (NewNamesWF : runtime_term_wf (S bound) (S level)
      (hm_names ((bound, S level) :: names))).
    { cbn [hm_names hcons]. repeat apply hm_synth_con_witness; auto.
      split; simpl; [unfold ids_below; simpl; tauto|exact I]. }
    set (e0 := solution_environment pi closed_environment).
    set (e1 := extend_environment value e0).
    set (e2 := extend_environment body e1).
    set (e3 := extend_environment (hm_names names) e2).
    set (e4 := extend_environment (subst_logical pi typ) e3).
    set (e5 := extend_environment (EVar (bound, S level)) e4).
    set (e6 := extend_environment (pi (start, S level)) e5).
    set (law := marked_law 1
      (MGAtom hm_typeof (args3 v6 v4 v0))
      (MDAtom hm_binding (Con v2 v0)) :
        marked_clause (option (option (option (option (option
          (option Empty_set))))))).
    set (newlocal :=
      {| marked_binders := option (option (option (option (option
          (option Empty_set)))));
         marked_body := law; marked_env := e6 |}).
    assert (Env4WF : environment_wf bound level e4).
    { unfold e4, e3, e2, e1, e0.
      apply hm_synth_extend_environment_wf; [|exact TypeWF].
      apply hm_synth_extend_environment_wf; [|exact NamesWF].
      apply hm_synth_extend_environment_wf; [|exact BodyWF].
      apply hm_synth_extend_environment_wf; [|exact ValueWF].
      intros []. }
    assert (Env6WF : environment_wf (S bound) (S level) e6).
    { unfold e6, e5.
      apply hm_synth_extend_environment_wf; [|exact ValueTypeLift].
      apply hm_synth_extend_environment_wf; [|exact EigenWF].
      intros z. eapply (runtime_wf_mono (e4 z) bound (S bound)
        level (S level)); [lia|lia|apply Env4WF]. }
    assert (LawAt : HMConstraintsExtraction.hm_lexical_law_at
      names (bound, S level) value (marked_env newlocal) (marked_body newlocal)).
    { unfold newlocal, law, e6, e5, e4, e3, e2, e1.
      cbn [marked_env marked_body].
      eapply hm_marked_rule_law_lexical_at
        with (value := v5) (names := v3) (b := Some None) (F := value);
        simpl; eauto. }
    assert (NextStack : hm_constraint_stack pi ((bound, S level) :: names)
      (hm_claw value :: stack) (newlocal :: local)).
    { now apply hm_cs_law. }
    assert (NextLexical : hm_lexical_stack ((bound, S level) :: names)
      (newlocal :: local)).
    { apply hm_lexical_push; [exact Lexical|exact FreshKey|].
      right. eapply hm_lexical_law_at_lexical. exact LawAt. }
    assert (NextLinear : hm_layout_stack_linear (hm_claw value :: stack)).
    { intros key c Member. simpl in Member. destruct Member as [E|Member];
        [discriminate|now apply Linear]. }
    assert (NewContextWF : context_wf (S bound) (S level)
      (erase_context ((newlocal :: local) ++
        marked_solution_context pi (marked_translate_context hm_context)))).
    { simpl. constructor.
      - unfold newlocal. simpl. split; [exact Env6WF|].
        unfold law.
        change ((True /\ (True /\ True)) /\ (True /\ True)). tauto.
      - exact ContextLift. }
    destruct (IHCost1 pi names local (S bound) Scoped Stack Lexical Linear
      GroundValue FirstModel ContextLift NamesLift ValueTypeLift FirstSlots)
      as (hq & QueryProof).
    destruct (IHCost2 pi ((bound, S level) :: names) (newlocal :: local)
      (S bound) Scoped NextStack NextLexical NextLinear GroundBody SecondModel
      NewContextWF NewNamesWF TypeLift SecondSlots) as (hk & BodyProof).
    set (common := Nat.max hq hk).
    exists (S (S (S (S (S (S (S (S (S (S common)))))))))).
    eapply RU_atom with (c := hm_static_solved_closure pi type_let).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. tauto.
    + cbn [hm_static_solved_closure type_let marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := value); [exact ValueWF|].
      eapply RUB_forall with (witness := body); [exact BodyWF|].
      eapply RUB_forall with (witness := hm_names names); [exact NamesWF|].
      eapply RUB_forall with (witness := subst_logical pi typ); [exact TypeWF|].
      eapply RUB_rule.
      * rewrite apply_bound_env_runtime.
        cbn [apply_bound_env extend_environment args3 hlet v0 v1 v2 v3]. reflexivity.
      * apply RU_forall.
        -- exact ContextWF.
        -- exact Env4WF.
        -- cbn [erase_goal erase_clause marked_solution_goal
             marked_solution_clause marked_translate_goal marked_translate_clause
              goal_wf clause_wf TermBinders.formula_term_wf Terms.term_fold
              marked_law marked_guard_close
             marked_guard typeof binding_fact args3 hcons
             v0 v1 v2 v3 v4 v5 v6 solution_term]. tauto.
        -- eapply RU_exists with (t := pi (start, S level)); [exact ValueTypeLift|].
           eapply ranked_rule_construct.
           ++ eapply hm_ranked_atom_instantiate_transport; [|].
              ** rewrite apply_bound_env_runtime.
                 cbn [apply_bound_env extend_environment args3 v0 v1 v2 v3 v4 v5].
                 reflexivity.
              ** eapply (proj1 hm_cover_ranked_height_monotone);
                   [exact QueryProof|unfold common; lia].
           ++ eapply hm_ranked_atom_instantiate_transport; [|].
              ** rewrite apply_bound_env_runtime.
                 cbn [apply_bound_env extend_environment args3 hcons v0 v1 v2 v3 v4
                   e6 e5 e4 e3 e2 e1 e0]. reflexivity.
              ** eapply (proj1 hm_cover_ranked_height_monotone);
                   [exact BodyProof|unfold common; apply Nat.le_max_r].
Qed.

(** ** Нижняя граница ранга исходного вывода *)

(** Нижняя оценка: любой исходный вывод той же ground-формы
    и того же скелета имеет ранг не меньше стоимости. Тип цели и свидетели
    исходного вывода произвольны; модель уравнений здесь не используется. *)
Theorem hm_layout_cost_source_lower_bound :
    forall source names frames local value typ start level out cost
      actual_type height rank bound,
    hm_cost_source_stack names frames local ->
    hm_ground_expression value ->
    hm_layout_cost frames value typ start level out cost ->
    ranked_uniform height rank bound level
      (local ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) actual_type)) ->
    cost <= rank.
Proof.
  intros source names frames local value typ start level out cost
    actual_type height rank bound Stack Ground Cost Source.
  revert source names local actual_type height rank bound
    Stack Ground Source.
  induction Cost; intros source names local actual_type height rank bound
    Stack Ground Source; try lia.
  all: pose proof (hm_cost_source_lexical _ _ _ Stack) as Lexical.
  - (* Закон: точный RHS выводится в сохранённом старом стеке. *)
    assert (At : nth_error (prefix ++ hm_claw value :: older) i =
      Some (hm_claw value)).
    { rewrite <- H. apply Utils.nth_error_after_prefix. }
    destruct (hm_cost_source_law_origin names
      (prefix ++ hm_claw value :: older) local Stack i value At)
      as (keys & saved & framesPrefix & framesSuffix & later & tail &
          key & selected & Names & KeysLength & Frames & PrefixLength &
          Local & LaterLength & SavedStack & SavedLaw).
    assert (Suffix : framesSuffix = older).
    { apply (f_equal (skipn (S i))) in Frames.
      rewrite !skipn_app in Frames.
      assert (P : skipn (S i) prefix = []).
      { apply skipn_all2. lia. }
      assert (Q : skipn (S i) framesPrefix = []).
      { apply skipn_all2. lia. }
      rewrite P, Q in Frames. simpl in Frames.
      rewrite H, PrefixLength in Frames.
      change (skipn (S i - i) (hm_claw value :: older) =
        skipn (S i - i) (hm_claw value :: framesSuffix)) in Frames.
      replace (S i - i) with 1 in Frames by lia.
      simpl in Frames. symmetry. exact Frames. }
    subst framesSuffix.
    assert (KeyAt : nth_error names i = Some key).
    { rewrite Names, <- KeysLength. apply Utils.nth_error_after_prefix. }
    assert (SelectedAt : nth_error local i = Some selected).
    { rewrite Local, <- LaterLength. apply Utils.nth_error_after_prefix. }
    assert (GroundRHS : hm_ground_expression value).
    { destruct selected as [C d env]. simpl in SavedLaw.
      unfold HMConstraintsExtraction.hm_lexical_law_at in SavedLaw.
      destruct d; simpl in SavedLaw; tauto. }
    assert (SavedLexical : hm_lexical_stack saved tail).
    { now apply hm_cost_source_lexical with (frames := older). }
    assert (Continue : forall hk rb,
      rb <= rank ->
      ranked_uniform hk rb bound level
        (local ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_binding (Con (EVar key) actual_type)) ->
      cost <= rank).
    { intros hk rb RankBound Binding.
      destruct (hm_cost_source_binding_position source names
        (prefix ++ hm_claw value :: older) local i key actual_type hk rb
        bound level Stack KeyAt Binding)
        as (bh & chosen & BindingHeight & ChosenAt & ChosenBack).
      rewrite SelectedAt in ChosenAt. inversion ChosenAt; subst chosen.
      destruct (hm_fixed_law_back_observe bh rb bound level _
        (marked_binders selected) (marked_env selected) (marked_body selected)
        hm_binding (Con (EVar key) actual_type) ChosenBack
        saved key value SavedLaw)
        as (w & subheight & LawGround & Less & Pred & Target & RHS).
      inversion Target; subst w.
      assert (KeyFresh : ~ In key saved).
      { pose proof (hm_lexical_stack_split_tail keys later saved tail key
          selected ltac:(lia)
          ltac:(rewrite <- Names, <- Local; exact Lexical)) as Pair.
        exact (proj2 Pair). }
      assert (LawShape : hm_lexical_law saved key
        (marked_env selected) (marked_body selected)).
      { now apply hm_lexical_law_at_lexical with (value := value). }
      assert (LaterFresh : forall d, In d (later ++ [selected]) ->
        exists k, ~ In k saved /\
          hm_environment_keyed_tree k (marked_env d) (marked_body d)).
      { intros d Member.
        eapply (hm_lexical_law_reclassify_later names local [] later keys
          saved tail selected key Lexical Names Local);
          [lia|exact KeyFresh|exact LawShape| |exact Member].
        intros d' Empty. contradiction. }
      assert (ContextEq :
        local ++ marked_solution_context source
          (marked_translate_context hm_context) =
        (later ++ [selected]) ++ tail ++ marked_solution_context source
          (marked_translate_context hm_context)).
      { rewrite Local. repeat rewrite <- app_assoc. reflexivity. }
      rewrite ContextEq in RHS.
      assert (OldRHS : ranked_uniform subheight rb bound level
        (tail ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names saved) actual_type))).
      { eapply hm_ranked_typing_delete_later; eauto. }
      pose proof (IHCost source saved tail actual_type subheight rb bound
        SavedStack GroundRHS OldRHS). lia. }
    destruct (hm_ranked_variable_typing_observe height rank bound level
      source names local (hm_index i) actual_type Lexical Source)
      as (hk & rl & rb & w & Less & Rank & Witness & Lookup & Binding).
    assert (Spec : hm_lookup_context_spec
      (local ++ marked_solution_context source
        (marked_translate_context hm_context))).
    { apply hm_lexical_lookup_context. intros d Member.
      destruct (hm_lexical_stack_keyed names local Lexical d Member)
        as (key' & InNames & Keyed). now exists key'. }
    destruct (hm_ranked_lookup_nth hk rl bound level _ names i w Spec Lookup)
      as (found & FoundAt & Name). subst w.
    rewrite KeyAt in FoundAt. inversion FoundAt; subst found.
    eapply Continue; [|exact Binding].
    cbn [conjunction_rank] in Rank. rewrite Rank. apply Nat.le_max_r.
  - (* Абстракция: исходный открытый факт образует новый кадр. *)
    destruct (hm_lexical_typeof_program_focus height rank bound level source
      [] names local Empty_set closed_environment _ Lexical
      ltac:(intros c Member; contradiction) Source)
      as (backHeight & clause & Height & Program & Back).
    simpl in Back. unfold hm_typing_clauses in Program. simpl in Program.
    destruct Program as
      [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
      try contradiction; subst clause.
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
    + hm_model_refute_constant_head (@hm_variable_rule_shape)
        hm_type_var_guarded_spine Back source.
    + destruct (hm_ranked_lambda_focus_observe backHeight rank bound level
        (local ++ marked_solution_context source
          (marked_translate_context hm_context)) source _ Back)
        as (B & env & bodyName & ns & result & w1 & w2 & h3 & h4 & h5 &
          re & rf & Head & Less & H4 & H5 & Rank & W1 & W2 & TypeEq &
          ContextWF & EnvWF & Forall & TypeProof).
      cbn [apply_bound_env] in Head. repeat rewrite apply_bound_env_runtime in Head.
      assert (BodyValue : env bodyName = body).
      { unfold args3, hlam in Head. simpl in Head. now inversion Head. }
      assert (NamesEnv : env ns = hm_names names).
      { unfold args3 in Head. simpl in Head. now inversion Head. }
      assert (OldWF : context_wf bound level (erase_context local)).
      { unfold erase_context in *. rewrite map_app in ContextWF.
        apply Forall_app in ContextWF. tauto. }
      assert (FreshKey : ~ In (bound, S level) names).
      { eapply hm_lexical_stack_fresh_eigen; eauto. }
      set (localenv := extend_environment (EVar (bound, S level))
        (extend_environment w2 (extend_environment w1 env))).
      set (newlocal :=
        {| marked_binders := option (option (option B));
           marked_body := MDAtom hm_binding
             (Con (BVar None) (BVar (Some (Some None))));
           marked_env := localenv |}).
      assert (NextStack : hm_cost_source_stack ((bound, S level) :: names)
        (hm_cmono (LVar (start, level)) :: stack) (newlocal :: local)).
      { apply hm_cost_source_mono; [exact Stack|exact FreshKey|].
        unfold newlocal, localenv. simpl.
        split; [reflexivity|]. exists w1. reflexivity. }
      assert (GroundBody : hm_ground_expression body).
      { destruct (hm_lambda_head_decode B env bodyName ns result (hlam body)
          names actual_type Ground Head) as [GroundBody _].
        now rewrite BodyValue in GroundBody. }
      assert (BodyClosed : ranked_uniform h5 rf (S bound) (S level)
        ((newlocal :: local) ++
          marked_solution_context source (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof
          (args3 body (hm_names ((bound, S level) :: names)) w2))).
      { change (ranked_uniform h5 rf (S bound) (S level)
          ((newlocal :: local) ++
            marked_solution_context source (marked_translate_context hm_context))
          (option (option (option B))) localenv
          (MGAtom hm_typeof
            (args3 (BVar (Some (Some (Some bodyName))))
              (hcons (BVar None) (BVar (Some (Some (Some ns)))))
              (BVar (Some None))))) in TypeProof.
        eapply hm_ranked_atom_instantiate_transport; [|exact TypeProof].
        rewrite apply_bound_env_runtime. unfold localenv. simpl.
        now rewrite BodyValue, NamesEnv. }
      pose proof (IHCost source ((bound, S level) :: names) (newlocal :: local)
        w2 h5 rf (S bound) NextStack GroundBody BodyClosed) as BodyBound.
      cbn [conjunction_rank] in Rank. rewrite Rank.
      eapply Nat.le_trans; [exact BodyBound|apply Nat.le_max_r].
    + hm_model_refute_constant_head (@hm_application_rule_shape)
        hm_type_app_guarded_spine Back source.
    + hm_model_refute_constant_head (@hm_pair_rule_shape)
        hm_type_pair_guarded_spine Back source.
    + hm_model_refute_constant_head (@hm_let_rule_shape)
        hm_type_let_guarded_spine Back source.
  - (* Применение: нижние оценки обеих исходных ветвей. *)
    destruct (hm_lexical_typeof_program_focus height rank bound level source
      [] names local Empty_set closed_environment _ Lexical
      ltac:(intros c Member; contradiction) Source)
      as (backHeight & clause & Height & Program & Back).
    simpl in Back. unfold hm_typing_clauses in Program. simpl in Program.
    destruct Program as
      [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
      try contradiction; subst clause.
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
    + hm_model_refute_constant_head (@hm_variable_rule_shape)
        hm_type_var_guarded_spine Back source.
    + hm_model_refute_constant_head (@hm_lambda_rule_shape)
        hm_type_lam_guarded_spine Back source.
    + destruct (hm_ranked_application_focus_observe backHeight rank bound level
        (local ++ marked_solution_context source
          (marked_translate_context hm_context)) source _ Back)
        as (fn & arg & ns & result & w & hc & rl & rr & Head & Less & Rank &
          Witness & LeftClosed & RightClosed).
      cbn [apply_bound_env] in Head. repeat rewrite apply_bound_env_runtime in Head.
      assert (Fn : fn = f).
      { unfold args3, happ in Head. simpl in Head. now inversion Head. }
      assert (Arg : arg = x).
      { unfold args3, happ in Head. simpl in Head. now inversion Head. }
      assert (NamesEnv : ns = hm_names names).
      { unfold args3, happ in Head. simpl in Head. now inversion Head. }
      assert (Result : result = actual_type).
      { unfold args3, happ in Head. simpl in Head. now inversion Head. }
      subst fn arg ns result.
      destruct (hm_ground_application_parts f x Ground) as [GroundF GroundX].
      pose proof (IHCost1 source names local (tarrow w actual_type) hc rl bound
        Stack GroundF LeftClosed) as LeftBound.
      pose proof (IHCost2 source names local w hc rr bound
        Stack GroundX RightClosed) as RightBound.
      cbn [conjunction_rank] in Rank. rewrite Rank.
      apply Nat.max_lub; lia.
    + hm_model_refute_constant_head (@hm_pair_rule_shape)
        hm_type_pair_guarded_spine Back source.
    + hm_model_refute_constant_head (@hm_let_rule_shape)
        hm_type_let_guarded_spine Back source.
  - (* Пара: нижние оценки двух исходных ветвей. *)
    destruct (hm_lexical_typeof_program_focus height rank bound level source
      [] names local Empty_set closed_environment _ Lexical
      ltac:(intros c Member; contradiction) Source)
      as (backHeight & clause & Height & Program & Back).
    simpl in Back. unfold hm_typing_clauses in Program. simpl in Program.
    destruct Program as
      [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
      try contradiction; subst clause.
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
    + hm_model_refute_constant_head (@hm_variable_rule_shape)
        hm_type_var_guarded_spine Back source.
    + hm_model_refute_constant_head (@hm_lambda_rule_shape)
        hm_type_lam_guarded_spine Back source.
    + hm_model_refute_constant_head (@hm_application_rule_shape)
        hm_type_app_guarded_spine Back source.
    + destruct (hm_ranked_pair_focus_observe backHeight rank bound level
        (local ++ marked_solution_context source
          (marked_translate_context hm_context)) source _ Back)
        as (lhs & rhs & ns & result & w1 & w2 & h3 & h4 & re & rp & rl & rr &
          Head & Less & H4 & Rank3 & Rank4 & W1 & W2 & TypeEq &
          LeftClosed & RightClosed).
      cbn [apply_bound_env] in Head. repeat rewrite apply_bound_env_runtime in Head.
      assert (Lhs : lhs = x).
      { unfold args3, hpair in Head. simpl in Head. now inversion Head. }
      assert (Rhs : rhs = y).
      { unfold args3, hpair in Head. simpl in Head. now inversion Head. }
      assert (NamesEnv : ns = hm_names names).
      { unfold args3, hpair in Head. simpl in Head. now inversion Head. }
      subst lhs rhs ns.
      destruct (hm_ground_pair_parts x y Ground) as [GroundX GroundY].
      pose proof (IHCost1 source names local w1 h4 rl bound
        Stack GroundX LeftClosed) as LeftBound.
      pose proof (IHCost2 source names local w2 h4 rr bound
        Stack GroundY RightClosed) as RightBound.
      cbn [conjunction_rank] in Rank3, Rank4. rewrite Rank3, Rank4.
      apply Nat.max_lub; lia.
    + hm_model_refute_constant_head (@hm_let_rule_shape)
        hm_type_let_guarded_spine Back source.
  - (* let: помеченная конъюнкция добавляет единицу. *)
    destruct (hm_lexical_typeof_program_focus height rank bound level source
      [] names local Empty_set closed_environment _ Lexical
      ltac:(intros c Member; contradiction) Source)
      as (backHeight & clause & Height & Program & Back).
    simpl in Back. unfold hm_typing_clauses in Program. simpl in Program.
    destruct Program as
      [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
      try contradiction; subst clause.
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
    + hm_model_refute_constant_head (@hm_variable_rule_shape)
        hm_type_var_guarded_spine Back source.
    + hm_model_refute_constant_head (@hm_lambda_rule_shape)
        hm_type_lam_guarded_spine Back source.
    + hm_model_refute_constant_head (@hm_application_rule_shape)
        hm_type_app_guarded_spine Back source.
    + hm_model_refute_constant_head (@hm_pair_rule_shape)
        hm_type_pair_guarded_spine Back source.
    + destruct (hm_ranked_let_focus_observe backHeight rank bound level
        (local ++ marked_solution_context source
          (marked_translate_context hm_context)) source _ Back)
        as (B & env & v & bodyName & ns & result & k & h1 & h2 & hc & rq &
          rk & w & Head & Less & H1 & H2 & HeightRule & Rank & LessQ &
          LessK & ContextWF & EnvWF & Body & Witness & Query & Cont).
      cbn [apply_bound_env] in Head. repeat rewrite apply_bound_env_runtime in Head.
      assert (ValueEnv : env v = value).
      { unfold args3, hlet in Head. simpl in Head. now inversion Head. }
      assert (BodyEnv : env bodyName = body).
      { unfold args3, hlet in Head. simpl in Head. now inversion Head. }
      assert (NamesEnv : env ns = hm_names names).
      { unfold args3 in Head. simpl in Head. now inversion Head. }
      assert (Result : env result = actual_type).
      { unfold args3 in Head. simpl in Head. now inversion Head. }
      set (e2 := extend_environment w
        (extend_environment (EVar (bound, S level)) env)).
      set (law := marked_law 1
        (MGAtom hm_typeof
          (args3 (BVar (Some (Some (Some v))))
            (BVar (Some (Some (Some ns)))) (BVar None)))
        (MDAtom hm_binding (Con (BVar (Some (Some None))) (BVar None)))).
      set (newlocal := {| marked_binders := option (option B);
        marked_body := law; marked_env := e2 |}).
      assert (OldWF : context_wf bound level (erase_context local)).
      { unfold erase_context in *. rewrite map_app in ContextWF.
        apply Forall_app in ContextWF. tauto. }
      assert (FreshKey : ~ In (bound, S level) names).
      { eapply hm_lexical_stack_fresh_eigen; eauto. }
      destruct (hm_let_head_decode B env v bodyName ns result (hlet value body)
        names actual_type Ground Head) as (GV & GB & _).
      rewrite ValueEnv in GV. rewrite BodyEnv in GB.
      assert (LawAt : HMConstraintsExtraction.hm_lexical_law_at
        names (bound, S level) value (marked_env newlocal)
        (marked_body newlocal)).
       { unfold newlocal, law, e2. cbn [marked_env marked_body].
        eapply hm_marked_rule_law_lexical_at
          with (value := BVar (Some (Some v)))
               (names := BVar (Some (Some ns))) (b := Some None) (F := value);
          simpl; eauto. }
      assert (QueryClosed : ranked_uniform (S hc) rq (S bound) (S level)
        (local ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names names) w))).
      { eapply hm_ranked_atom_instantiate_transport; [|exact Query].
        rewrite apply_bound_env_runtime. simpl. now rewrite ValueEnv, NamesEnv. }
      assert (BodyClosed : ranked_uniform hc rk (S bound) (S level)
        ((newlocal :: local) ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof
          (args3 body (hm_names ((bound, S level) :: names)) actual_type))).
      { change (ranked_uniform hc rk (S bound) (S level)
          ((newlocal :: local) ++ marked_solution_context source
            (marked_translate_context hm_context))
          (option (option B)) e2
          (MGAtom hm_typeof
            (args3 (BVar (Some (Some bodyName)))
              (hcons (BVar (Some None)) (BVar (Some (Some ns))))
              (BVar (Some (Some result)))))) in Cont.
        eapply hm_ranked_atom_instantiate_transport; [|exact Cont].
        rewrite apply_bound_env_runtime. unfold e2. simpl.
        now rewrite BodyEnv, NamesEnv, Result. }
      assert (NextStack : hm_cost_source_stack ((bound, S level) :: names)
        (hm_claw value :: stack) (newlocal :: local)).
      { now apply hm_cost_source_law. }
      pose proof (IHCost1 source names local w (S hc) rq (S bound)
        Stack GV QueryClosed) as QueryBound.
      pose proof (IHCost2 source ((bound, S level) :: names)
        (newlocal :: local) actual_type hc rk (S bound)
        NextStack GB BodyClosed) as BodyBound.
      rewrite Rank. apply le_n_S. apply Nat.max_lub; lia.
Qed.
