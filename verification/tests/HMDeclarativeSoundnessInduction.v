From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeContext
  HM.Declarative.HMDeclarativeSubstitutionBridge
  HM.Declarative.Soundness.HMDeclarativeSoundnessSemantic
  HM.Lexical.HMLexical HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalReplay
  HM.Reconstruction.HMReconstructionCost
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import HM.Declarative.Soundness.HMDeclarativeSoundness.

(** Замена одного замыкания относительно заданного нижнего мира требует
    сохранения корректности лишь в этом и во всех его продолжениях. *)
Definition hm_decl_world_replacement law base level0 source target :=
  (forall c, In c source -> c = law \/ In c target) /\
  (forall n level, base <= n -> level0 <= level ->
    context_wf n level (erase_context source) ->
    context_wf n level (erase_context target)).

(** Одинаковая локальная гипотеза сохраняет замену над нижним миром. *)
Lemma hm_decl_world_replacement_cons :
  forall law base level source target c,
  hm_decl_world_replacement law base level source target ->
  hm_decl_world_replacement law base level (c :: source) (c :: target).
Proof.
  intros law base level source target c [Members WF]. split.
  - intros d [E|InD]; [right; now left|].
    destruct (Members d InD); [now left|right; now right].
  - intros n l N L Context. cbn [erase_context] in Context |- *.
    inversion Context; subst. constructor; [assumption|].
    eapply WF; eauto.
Qed.

(** Локальный перенос обратного фокуса в допустимом продолжении нижнего
    мира поднимается до переноса всего помеченного равномерного вывода.
    Контракт относится только к реально выбранному замыканию. *)
Theorem hm_decl_world_replacement_mutual :
  forall law base level0,
  (forall source target,
    hm_decl_world_replacement law base level0 source target ->
    forall h r n level B (env : environment B) p arg,
    base <= n -> level0 <= level ->
    ranked_uniform_back h r n level source
      (marked_binders law) (marked_env law) (marked_body law)
      p (Terms.instantiate env arg) ->
    ranked_uniform (S h) r n level target B env (MGAtom p arg)) ->
  (forall h r n level source B (env : environment B) g,
    ranked_uniform h r n level source B env g ->
    forall target, base <= n -> level0 <= level ->
      hm_decl_world_replacement law base level0 source target ->
      ranked_uniform h r n level target B env g) /\
  (forall h r n level source B (env : environment B) d p t,
    ranked_uniform_back h r n level source B env d p t ->
    forall target, base <= n -> level0 <= level ->
      hm_decl_world_replacement law base level0 source target ->
      ranked_uniform_back h r n level target B env d p t).
Proof.
  intros law base level0 Focus. apply ranked_uniform_mutind; intros.
  - constructor.
  - now apply RU_eq.
  - apply RU_and; [eapply H|eapply H0]; eauto.
  - apply RU_or_l. eapply H; eauto.
  - apply RU_or_r. eapply H; eauto.
  - eapply RU_exists; [exact p|]. eapply H; eauto.
  - apply RU_forall.
    + eapply (proj2 H2); eauto.
    + exact e0.
    + exact g0.
    + eapply H; eauto; lia.
  - apply RU_implies. eapply H; eauto.
    now apply hm_decl_world_replacement_cons.
  - destruct (proj1 H2 c i) as [Equal|Present].
    + subst c. eapply Focus; eauto.
    + eapply RU_atom; [exact Present|]. eapply H; eauto.
  - now apply RUB_fact.
  - apply RUB_rule; [exact e0|]. eapply H; eauto.
  - apply RUB_and_l. eapply H; eauto.
  - apply RUB_and_r. eapply H; eauto.
  - eapply RUB_forall; [exact p0|]. eapply H; eauto.
Qed.

(** Наблюдение атомарного обратного фокуса не сравнивает зависимые пары
    и извлекает равенство головы обычной индукцией по выводу. *)
Lemma hm_decl_atomic_back_observe :
  forall h r n level ctx B (env : environment B) c p t,
  ranked_uniform_back h r n level ctx B env c p t ->
  (match c in marked_clause X return environment X -> Prop with
   | MDAtom q head => fun e =>
       r = 0 /\ p = q /\ Terms.instantiate e head = t
   | _ => fun _ => True
   end) env.
Proof. intros h r n level ctx B env c p t Back; induction Back; simpl; auto. Qed.

(** Фактическое обращение к атомарному кадру можно заменить другим
    атомарным кадром с той же инстанцированной головой, без аксиомы
    экстенсиональности окружений и без предположений о форме типа. *)
Lemma hm_decl_atomic_focus_replace :
  forall B C (old_env : environment B) (new_env : environment C)
    p (old_head : term B) (new_head : term C) source target h r n level
    D (env : environment D) q arg,
  Terms.instantiate old_env old_head = Terms.instantiate new_env new_head ->
  In {| marked_binders := C; marked_body := MDAtom p new_head;
        marked_env := new_env |} target ->
  ranked_uniform_back h r n level source B old_env (MDAtom p old_head)
    q (Terms.instantiate env arg) ->
  ranked_uniform (S h) r n level target D env (MGAtom q arg).
Proof.
  intros B C old_env new_env p old_head new_head source target h r n level
    D env q arg Same Member Back.
  pose proof (hm_decl_atomic_back_observe _ _ _ _ _ _ _ _ _ _ Back)
    as [Rank [Pred Head]].
  subst r q.
  eapply RU_atom; [exact Member|].
  apply RUB_fact. simpl. now rewrite <- Same.
Qed.

(** Политика замены допускает вложенные локальные предположения, при этом
    проверка корректности ограничена продолжениями исходного мира. *)
Theorem hm_decl_world_policy_mutual :
  forall law base level0 (policy : marked_context -> marked_context -> Prop),
  (forall source target, policy source target ->
    hm_decl_world_replacement law base level0 source target) ->
  (forall source target c, policy source target ->
    policy (c :: source) (c :: target)) ->
  (forall source target, policy source target ->
    forall h r n level B (env : environment B) p arg,
    base <= n -> level0 <= level ->
    ranked_uniform_back h r n level source
      (marked_binders law) (marked_env law) (marked_body law)
      p (Terms.instantiate env arg) ->
    ranked_uniform (S h) r n level target B env (MGAtom p arg)) ->
  (forall h r n level source B (env : environment B) g,
    ranked_uniform h r n level source B env g ->
    forall target, base <= n -> level0 <= level -> policy source target ->
      ranked_uniform h r n level target B env g) /\
  (forall h r n level source B (env : environment B) d p t,
    ranked_uniform_back h r n level source B env d p t ->
    forall target, base <= n -> level0 <= level -> policy source target ->
      ranked_uniform_back h r n level target B env d p t).
Proof.
  intros law base level0 policy Relation Extend Focus.
  apply ranked_uniform_mutind; intros.
  - constructor.
  - now apply RU_eq.
  - apply RU_and; [eapply H|eapply H0]; eauto.
  - apply RU_or_l. eapply H; eauto.
  - apply RU_or_r. eapply H; eauto.
  - eapply RU_exists; [exact p|]. eapply H; eauto.
  - apply RU_forall.
    + eapply (proj2 (Relation _ _ H2)); eauto.
    + exact e0.
    + exact g0.
    + eapply H; eauto; lia.
  - apply RU_implies. eapply H; eauto.
  - destruct (proj1 (Relation _ _ H2) c i) as [Equal|Present].
    + subst c. eapply Focus; eauto.
    + eapply RU_atom; [exact Present|]. eapply H; eauto.
  - now apply RUB_fact.
  - apply RUB_rule; [exact e0|]. eapply H; eauto.
  - apply RUB_and_l. eapply H; eauto.
  - apply RUB_and_r. eapply H; eauto.
  - eapply RUB_forall; [exact p0|]. eapply H; eauto.
Qed.

(** Атомарный кадр можно заменить равноценным атомарным кадром с
    произвольным типом связанных имён. Корректность нового окружения
    нужна только в нижнем мире; далее она сохраняется монотонно. *)
Theorem hm_decl_atomic_frame_replace :
  forall B C (old_env : environment B) (new_env : environment C)
    p (old_head : term B) (new_head : term C) base level0
    h r n level ctx D (env : environment D) goal,
  Terms.instantiate old_env old_head = Terms.instantiate new_env new_head ->
  closure_wf base level0 (erase_closure
    {| marked_binders := C; marked_body := MDAtom p new_head;
       marked_env := new_env |}) ->
  base <= n -> level0 <= level ->
  ranked_uniform h r n level
    ({| marked_binders := B; marked_body := MDAtom p old_head;
        marked_env := old_env |} :: ctx) D env goal ->
  ranked_uniform h r n level
    ({| marked_binders := C; marked_body := MDAtom p new_head;
        marked_env := new_env |} :: ctx) D env goal.
Proof.
  intros B C old_env new_env p old_head new_head base level0 h r n level
    ctx D env goal Same NewWF N L Derivation.
  set (old := {| marked_binders := B; marked_body := MDAtom p old_head;
                 marked_env := old_env |}).
  set (new := {| marked_binders := C; marked_body := MDAtom p new_head;
                 marked_env := new_env |}).
  set (policy := fun source target =>
    hm_decl_world_replacement old base level0 source target /\ In new target).
  assert (Relation : forall source target, policy source target ->
    hm_decl_world_replacement old base level0 source target).
  { intros source target [R _]. exact R. }
  assert (Extend : forall source target c, policy source target ->
    policy (c :: source) (c :: target)).
  { intros source target c [R I]. split.
    - now apply hm_decl_world_replacement_cons.
    - now right. }
  assert (Focus : forall source target, policy source target ->
    forall h' r' n' level' E (e : environment E) q arg,
    base <= n' -> level0 <= level' ->
    ranked_uniform_back h' r' n' level' source
      (marked_binders old) (marked_env old) (marked_body old)
      q (Terms.instantiate e arg) ->
    ranked_uniform (S h') r' n' level' target E e (MGAtom q arg)).
  { intros source target [_ InNew] h' r' n' level' E e q arg _ _ Back.
    unfold old in Back. unfold new in InNew.
    eapply hm_decl_atomic_focus_replace; eauto. }
  eapply (proj1 (hm_decl_world_policy_mutual old base level0 policy
    Relation Extend Focus)); [exact Derivation|exact N|exact L|].
  unfold policy. split; [|now left]. split.
  - intros c [Equal|InCtx]; [now left|right; now right].
  - intros n' level' N' L' Context.
    cbn [erase_context] in Context |- *.
    inversion Context; subst. constructor; [|assumption].
    eapply closure_wf_mono; eauto.
Qed.

(** Ограничение не нарушает scoped-свойство исходной оценки. *)
Lemma hm_decl_bounded_solution_scoped : forall bound level rho,
  scoped_instance rho -> scoped_instance (hm_decl_bounded_solution bound level rho).
Proof.
  intros bound level rho Scoped v. unfold hm_decl_bounded_solution.
  destruct (hm_decl_proof_term_dec (rho v) bound level); [apply Scoped|].
  unfold tint. simpl. exact I.
Qed.

(** Схема по индексу представлена кадром того же индекса и ключом из
    списка имён. Никакого выбора или обратной функции на именах типов
    это конечное извлечение не требует. *)
Lemma hm_decl_representation_lookup : forall names g keys local i s,
  hm_decl_context_representation names g keys local ->
  nth_error g i = Some s ->
  exists key, nth_error keys i = Some key /\
    In (hm_decl_scheme_frame names key s) local.
Proof.
  intros names g keys local i s [_ [Length Context]] Lookup.
  assert (Bound : i < length keys).
  { rewrite <- Length. apply nth_error_Some. rewrite Lookup. discriminate. }
  destruct (nth_error keys i) as [key|] eqn:Key.
  2: { apply nth_error_None in Key. lia. }
  exists key. split; [reflexivity|].
  rewrite Context. apply nth_error_In with (n := i).
  rewrite nth_error_map.
  assert (Pair : nth_error (combine g keys) i = Some (s, key)).
  { clear Bound Length Context. revert g keys Lookup Key.
    induction i as [|i IH];
      intros [|a g] [|b keys] Lookup Key; simpl in *; try discriminate.
    - inversion Lookup; inversion Key; reflexivity.
    - now apply IH. }
  now rewrite Pair.
Qed.

(** Решённый мономорфный кадр поточечно совпадает с обычным runtime-фактом;
    сравниваются только тела и реально определённые значения окружения. *)
Lemma hm_decl_mono_solved_pointwise : forall names key typ rho,
  marked_closure_pointwise
    (marked_solution_closure rho
      (marked_translate_closure (hm_decl_scheme_frame names key (mono typ))))
    {| marked_binders := Empty_set;
       marked_body := MDAtom hm_binding
         (Con (Terms.EVar key) (Terms.instance rho (encode_type names typ)));
       marked_env := closed_environment |}.
Proof.
  intros names key typ rho.
  change (marked_closure_pointwise
    {| marked_binders := Empty_set;
       marked_body := MDAtom hm_binding
         (Con (Terms.EVar key)
           (solution_term rho (lift_runtime (encode_type names typ))));
       marked_env := solution_environment rho closed_environment |}
    {| marked_binders := Empty_set;
       marked_body := MDAtom hm_binding
         (Con (Terms.EVar key) (Terms.instance rho (encode_type names typ)));
       marked_env := closed_environment |}).
  rewrite solution_term_lift_runtime, lift_runtime_runtime.
  constructor. intros [].
Qed.

(** Целочисленная константа выводится непосредственно из статической
    программной клаузы, независимо от дополнительных локальных кадров. *)
Lemma hm_decl_uniform_int : forall rho local keys bound level,
  proof_term bound level (hm_names keys) ->
  ranked_uniform 2 0 bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 hint (hm_names keys) tint)).
Proof.
  intros rho local keys bound level Names.
  eapply RU_atom with (c := hm_static_solved_closure rho type_int).
  - apply in_or_app. right. apply hm_static_solved_closure_member.
    unfold hm_program. simpl. auto.
  - cbn [hm_static_solved_closure type_int marked_translate_closure
      marked_solution_closure marked_translate_clause marked_solution_clause].
    eapply RUB_forall with (witness := hm_names keys).
    + exact Names.
    + apply RUB_fact. rewrite instantiate_runtime.
      cbn [instantiate extend_environment args3 v0 hint tint]. reflexivity.
Qed.

(** Булева константа аналогично выводится из своей статической клаузы. *)
Lemma hm_decl_uniform_bool : forall rho local keys bound level,
  proof_term bound level (hm_names keys) ->
  ranked_uniform 2 0 bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 hbool (hm_names keys) tbool)).
Proof.
  intros rho local keys bound level Names.
  eapply RU_atom with (c := hm_static_solved_closure rho type_bool).
  - apply in_or_app. right. apply hm_static_solved_closure_member.
    unfold hm_program. simpl. auto.
  - cbn [hm_static_solved_closure type_bool marked_translate_closure
      marked_solution_closure marked_translate_clause marked_solution_clause].
    eapply RUB_forall with (witness := hm_names keys).
    + exact Names.
    + apply RUB_fact. rewrite instantiate_runtime.
      cbn [instantiate extend_environment args3 v0 hbool tbool]. reflexivity.
Qed.

(** В случае переменной строится равномерный вывод поиска ключа по
    индексу, затем выбранный полиморфный кадр раскрывается конечным
    вектором допустимых свидетелей. Операционная трасса не строится. *)
Lemma hm_decl_uniform_variable : forall g x s t names keys local rho bound level,
  nth_error g x = Some s ->
  instance s t ->
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys local ->
  proof_term bound level (hm_names keys) ->
  proof_term bound level (Terms.instance rho (encode_type names t)) ->
  exists height,
    ranked_uniform height 0 bound level
      (marked_solution_context rho
        (marked_translate_context (local ++ hm_context)))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (hvar (hm_index x)) (hm_names keys)
          (Terms.instance rho (encode_type names t)))).
Proof.
  intros g x s t names keys local rho bound level Lookup Inst Inject Rep
    Names TypeValid.
  destruct (hm_decl_representation_lookup names g keys local x s Rep Lookup)
    as [key [KeyAt Member]].
  set (front := marked_solution_context rho (marked_translate_context local)).
  set (ctx := front ++ marked_solution_context rho
    (marked_translate_context hm_context)).
  destruct (hm_decl_instance_binding_back_injective names s t rho bound level
    ctx key Inject Inst TypeValid) as [ws [_ [_ Back]]].
  assert (Binding : ranked_uniform (S (length ws)) 0 bound level ctx
    Empty_set closed_environment
    (MGAtom hm_binding
      (Con (Terms.EVar key) (Terms.instance rho (encode_type names t))))).
  { eapply RU_atom with (c := marked_solution_closure rho
      (marked_translate_closure (hm_decl_scheme_frame names key s))).
    - unfold ctx, front, marked_solution_context, marked_translate_context.
      apply in_or_app. left. apply in_map. now apply in_map.
    - cbn [marked_solution_closure marked_translate_closure
        hm_decl_scheme_frame]. rewrite instantiate_runtime.
      eapply (proj2 ranked_uniform_pointwise_mutual); [exact Back| |].
      + apply marked_context_pointwise_refl.
      + intros []. }
  destruct (hm_synth_variable_from_binding rho keys front x key
    (Terms.instance rho (encode_type names t)) bound level
    (S (length ws)) 0 Names TypeValid KeyAt Binding) as [height Result].
  exists height. unfold ctx, front in Result.
  unfold marked_solution_context, marked_translate_context in *.
  now rewrite !map_app.
Qed.

(** Клауза применения соединяет два уже построенных вывода, используя
    один и тот же допустимый промежуточный тип аргумента. *)
Lemma hm_decl_uniform_application :
  forall rho local keys bound level f e a b hf rf he re,
  proof_term bound level (hm_names keys) ->
  proof_term bound level a -> proof_term bound level b ->
  ranked_uniform hf rf bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr f) (hm_names keys) (tarrow a b))) ->
  ranked_uniform he re bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr e) (hm_names keys) a)) ->
  exists h, ranked_uniform h (Nat.max rf re) bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (happ (encode_expr f) (encode_expr e)) (hm_names keys) b)).
Proof. exact hm_sem_uniform_app_rule. Qed.

(** Клауза пары объединяет независимые выводы компонент, сохраняя
    максимальный ранг и выбирая именно их допустимые типы. *)
Lemma hm_decl_uniform_pair :
  forall rho local keys bound level e1 e2 a b h1 r1 h2 r2,
  proof_term bound level (hm_names keys) ->
  proof_term bound level a -> proof_term bound level b ->
  ranked_uniform h1 r1 bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr e1) (hm_names keys) a)) ->
  ranked_uniform h2 r2 bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr e2) (hm_names keys) b)) ->
  exists h, ranked_uniform h (Nat.max r1 r2) bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (hpair (encode_expr e1) (encode_expr e2)) (hm_names keys)
        (tpair a b))).
Proof. exact hm_sem_uniform_pair_rule. Qed.

(** Любой декларативный вывод переводится в конечный ранговый
    равномерный вывод в полном контексте программы и лексических схем.
    Представление окружения задаёт различные eigen-ключи; инъективное
    кодирование имён исключает отождествление различных переменных HM.
    Корректность мира и допустимость образов заданы явно.

    В случае [let] строится охраняемый закон из вывода правой части,
    затем фокусы на схеме продолжения переносятся на этот закон. *)
Theorem hm_declarative_uniform_sound :
  forall g e t names keys local rho bound level,
  hm_has_type g e t ->
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys local ->
  scoped_instance rho ->
  context_wf bound level
    (erase_context
      (marked_solution_context rho
        (marked_translate_context (local ++ hm_context)))) ->
  proof_term bound level (hm_names keys) ->
  (forall x, In x (type_fv t) ->
    proof_term bound level (rho (names x))) ->
  exists height rank,
    ranked_uniform height rank bound level
      (marked_solution_context rho
        (marked_translate_context (local ++ hm_context)))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (encode_expr e) (hm_names keys)
          (Terms.instance rho (encode_type names t)))).
Proof.
  intros g e t names keys local rho bound level Typ.
  revert names keys local rho bound level.
  induction Typ; intros names keys local rho bound level Inject Rep Scoped WF
    Names TypeWF; simpl in *.
  - assert (TypeValid : proof_term bound level
        (Terms.instance rho (encode_type names t))).
    { apply hm_decl_type_proof_term. exact TypeWF. }
    destruct (hm_decl_uniform_variable g x s t names keys local rho bound level
      H H0 Inject Rep Names TypeValid) as [height Result].
    now exists height, 0.
  - exists 2, 0.
    unfold marked_translate_context, marked_solution_context.
    rewrite !map_app.
    apply hm_decl_uniform_int. exact Names.
  - exists 2, 0.
    unfold marked_translate_context, marked_solution_context.
    rewrite !map_app.
    apply hm_decl_uniform_bool. exact Names.
  - assert (A : proof_term bound level
        (Terms.instance rho (encode_type names a))).
    { apply hm_decl_type_proof_term. intros x X. apply TypeWF.
      apply in_or_app. now left. }
    assert (B : proof_term bound level
        (Terms.instance rho (encode_type names b))).
    { apply hm_decl_type_proof_term. intros x X. apply TypeWF.
      apply in_or_app. now right. }
    set (key := (bound, S level)).
    assert (Fresh : ~ In key keys).
    { unfold key. eapply hm_synth_names_fresh. exact Names. }
    assert (KeyWF : proof_term (S bound) (S level) (Terms.EVar key)).
    { unfold key, proof_term, ids_below. simpl. split.
      - intros i [E|[]]. subst. lia.
      - lia. }
    assert (NamesLift : proof_term (S bound) (S level) (hm_names keys)).
    { eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact Names]. }
    assert (NamesNew : proof_term (S bound) (S level) (hm_names (key :: keys))).
    { cbn [hm_names hcons]. repeat apply hm_synth_con_witness; auto.
      unfold proof_term, ids_below. simpl. firstorder. }
    assert (ALift : proof_term (S bound) (S level)
      (Terms.instance rho (encode_type names a))).
    { eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact A]. }
    assert (BLift : proof_term (S bound) (S level)
      (Terms.instance rho (encode_type names b))).
    { eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact B]. }
    assert (NextRep : hm_decl_context_representation names (mono a :: g)
      (key :: keys) (hm_decl_scheme_frame names key (mono a) :: local)).
    { now apply hm_decl_context_representation_cons. }
    assert (ContextLift : context_wf (S bound) (S level)
      (erase_context (marked_solution_context rho
        (marked_translate_context (local ++ hm_context))))).
    { eapply (context_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact WF]. }
    assert (FrameWF : closure_wf (S bound) (S level)
      (erase_closure (marked_solution_closure rho
        (marked_translate_closure (hm_decl_scheme_frame names key (mono a)))))).
    { change (environment_wf (S bound) (S level)
        (solution_environment rho closed_environment) /\
        @formula_term_wf Empty_set (S bound) (S level)
          (Con (Terms.EVar key)
            (solution_term rho (lift_runtime (encode_type names a))))).
      rewrite solution_term_lift_runtime, lift_runtime_runtime.
      split; [intros []|].
      cbn [formula_term_wf].
      destruct KeyWF as [KI KS]. simpl in KS.
      assert (KeyID : fst key < S bound).
      { apply KI. simpl. now left. }
      split; [now split|].
      destruct ALift as [AI AS].
      pose proof (lift_runtime_formula_wf (S bound) (S level) Empty_set
        _ AI AS) as W. now rewrite lift_runtime_runtime in W. }
    assert (NextWF : context_wf (S bound) (S level)
      (erase_context (marked_solution_context rho
        (marked_translate_context
          (hm_decl_scheme_frame names key (mono a) :: local ++ hm_context))))).
    { cbn [marked_translate_context marked_solution_context erase_context].
      constructor; assumption. }
    destruct (IHTyp names (key :: keys)
      (hm_decl_scheme_frame names key (mono a) :: local) rho
      (S bound) (S level) Inject NextRep Scoped NextWF NamesNew)
      as [height [rank Body]].
    { intros x X.
      eapply (runtime_wf_mono _ bound (S bound) level (S level)); [lia|lia|].
      apply TypeWF. apply in_or_app. now right. }
    set (tail := marked_solution_context rho
      (marked_translate_context (local ++ hm_context))).
    set (aval := Terms.instance rho (encode_type names a)).
    set (bval := Terms.instance rho (encode_type names b)).
    set (canonical := {| marked_binders := Empty_set;
      marked_body := MDAtom hm_binding (Con (Terms.EVar key) aval);
      marked_env := closed_environment |}).
    assert (BodyCanon : ranked_uniform height rank (S bound) (S level)
      (canonical :: tail) Empty_set closed_environment
      (MGAtom hm_typeof (args3 (encode_expr e) (hm_names (key :: keys)) bval))).
    { eapply (proj1 ranked_uniform_pointwise_mutual)
        with (e := closed_environment).
      - exact Body.
      - cbn [marked_translate_context marked_solution_context].
        apply hm_decl_context_pointwise_cons.
        + unfold canonical, aval. apply hm_decl_mono_solved_pointwise.
        + apply marked_context_pointwise_refl.
      - intros []. }
    assert (BodyWF : proof_term bound level (encode_expr e)).
    { apply hm_synth_ground_witness, encode_expr_ground. }
    assert (ArrowWF : proof_term bound level (tarrow aval bval)).
    { unfold tarrow. repeat apply hm_synth_con_witness; auto.
      unfold proof_term, ids_below. simpl. firstorder. }
    set (e0 := solution_environment rho closed_environment).
    set (e1 := extend_environment (encode_expr e) e0).
    set (e2 := extend_environment (hm_names keys) e1).
    set (e3 := extend_environment (tarrow aval bval) e2).
    set (e4 := extend_environment aval e3).
    set (e5 := extend_environment bval e4).
    set (e6 := extend_environment (Terms.EVar key) e5).
    set (dynamic := {| marked_binders := option (option (option (option
      (option (option Empty_set)))));
      marked_body := MDAtom hm_binding
        (Con (BVar None) (BVar (Some (Some None))));
      marked_env := e6 |}).
    assert (Env5WF : environment_wf bound level e5).
    { unfold e5, e4, e3, e2, e1, e0.
      apply hm_synth_extend_environment_wf; [|exact B].
      apply hm_synth_extend_environment_wf; [|exact A].
      apply hm_synth_extend_environment_wf; [|exact ArrowWF].
      apply hm_synth_extend_environment_wf; [|exact Names].
      apply hm_synth_extend_environment_wf; [|exact BodyWF].
      intros []. }
    assert (Env6WF : environment_wf (S bound) (S level) e6).
    { unfold e6. apply hm_synth_extend_environment_wf; [|exact KeyWF].
      intros x. eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|apply Env5WF]. }
    assert (DynamicWF : closure_wf (S bound) (S level) (erase_closure dynamic)).
    { unfold dynamic, erase_closure, closure_wf. simpl.
      split; [exact Env6WF|]. simpl. tauto. }
    assert (BodyDynamic : ranked_uniform height rank (S bound) (S level)
      (dynamic :: tail) Empty_set closed_environment
      (MGAtom hm_typeof (args3 (encode_expr e) (hm_names (key :: keys)) bval))).
    { unfold canonical, dynamic in *.
      eapply hm_decl_atomic_frame_replace with
        (base := S bound) (level0 := S level).
      - rewrite instantiate_runtime. unfold e6, e5, e4.
        cbn [instantiate extend_environment]. reflexivity.
      - exact DynamicWF.
      - lia.
      - lia.
      - exact BodyCanon. }
    exists (S (S (S (S (S (S (S (S (S (S height)))))))))), rank.
    eapply RU_atom with (c := hm_static_solved_closure rho type_lam).
    + unfold tail, marked_solution_context, marked_translate_context.
      rewrite !map_app. apply in_or_app. right.
      apply hm_static_solved_closure_member. unfold hm_program. simpl. tauto.
    + cbn [hm_static_solved_closure type_lam marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := encode_expr e); [exact BodyWF|].
      eapply RUB_forall with (witness := hm_names keys); [exact Names|].
      eapply RUB_forall with (witness := tarrow aval bval); [exact ArrowWF|].
      eapply RUB_rule.
      * rewrite instantiate_runtime.
        cbn [instantiate extend_environment args3 hlam tarrow v0 v1 v2].
        reflexivity.
      * eapply RU_exists with (t := aval); [exact A|].
        eapply RU_exists with (t := bval); [exact B|].
        replace rank with (conjunction_rank false 0 rank)
          by (unfold conjunction_rank; simpl; lia).
        eapply (RU_and (S (S height)) 0 rank bound level _ _ _ false).
        -- apply RU_eq. cbn [instantiate extend_environment tarrow v0 v1 v2].
           reflexivity.
        -- apply RU_forall.
           ++ exact WF.
           ++ exact Env5WF.
           ++ cbn [erase_goal erase_clause marked_solution_goal
                marked_solution_clause marked_translate_goal marked_translate_clause
                goal_wf clause_wf formula_term_wf binding_fact typeof args3 hcons
                v0 v1 v2 v3 v4 v5 solution_term]. tauto.
           ++ apply RU_implies.
              eapply hm_ranked_atom_instantiate_transport; [|exact BodyDynamic].
              rewrite instantiate_runtime.
              cbn [instantiate extend_environment args3 hcons v0 v1 v2 v3
                v4 v5 e6 e5 e4 e3 e2 e1 e0 key].
              reflexivity.
  - set (rho' := hm_decl_bounded_solution bound level rho).
    assert (Rel : marked_context_pointwise
      (marked_solution_context rho'
        (marked_translate_context (local ++ hm_context)))
      (marked_solution_context rho
        (marked_translate_context (local ++ hm_context)))).
    { unfold rho'. now apply hm_decl_bounded_context with
        (names := names) (g := g) (keys := keys). }
    assert (WF' : context_wf bound level
      (erase_context (marked_solution_context rho'
        (marked_translate_context (local ++ hm_context))))).
    { eapply lifting_context_rel_wf; [|exact WF].
      apply erase_marked_context_pointwise, hm_decl_context_pointwise_sym.
      exact Rel. }
    assert (Scoped' : scoped_instance rho').
    { unfold rho'. now apply hm_decl_bounded_solution_scoped. }
    assert (All : forall x, proof_term bound level (rho' (names x))).
    { intros x. unfold rho'. apply hm_decl_bounded_solution_wf. }
    assert (A : proof_term bound level
      (Terms.instance rho' (encode_type names a))).
    { apply hm_decl_type_proof_term. auto. }
    assert (B : proof_term bound level
      (Terms.instance rho' (encode_type names b))).
    { apply hm_decl_type_proof_term. auto. }
    assert (EqualB : Terms.instance rho' (encode_type names b) =
      Terms.instance rho (encode_type names b)).
    { apply hm_decl_encode_type_instance_ext. intros x X.
      unfold rho'. apply hm_decl_bounded_solution_fixed. now apply TypeWF. }
    destruct (IHTyp1 names keys local rho' bound level Inject Rep Scoped' WF'
      Names) as [hf [rf Left]]; [intros; apply All|].
    destruct (IHTyp2 names keys local rho' bound level Inject Rep Scoped' WF'
      Names) as [he [re Right]]; [intros; apply All|].
    unfold marked_solution_context, marked_translate_context in Left, Right.
    rewrite !map_app in Left, Right.
    destruct (hm_decl_uniform_application rho'
      (marked_solution_context rho' (marked_translate_context local))
      keys bound level f e
      (Terms.instance rho' (encode_type names a))
      (Terms.instance rho' (encode_type names b))
      hf rf he re Names A B Left Right) as [height Result].
    exists height, (Nat.max rf re).
    rewrite <- EqualB.
    eapply (proj1 ranked_uniform_pointwise_mutual)
      with (e := closed_environment); [|exact Rel|intros []].
    unfold marked_solution_context, marked_translate_context in Result |- *.
    now rewrite !map_app.
  - assert (WA : proof_term bound level
        (Terms.instance rho (encode_type names a))).
    { apply hm_decl_type_proof_term. intros x X. apply TypeWF.
      apply in_or_app. now left. }
    assert (WB : proof_term bound level
        (Terms.instance rho (encode_type names b))).
    { apply hm_decl_type_proof_term. intros x X. apply TypeWF.
      apply in_or_app. now right. }
    destruct (IHTyp1 names keys local rho bound level Inject Rep Scoped WF
      Names) as [ha [ra PA]].
    { intros x X. apply TypeWF. apply in_or_app. now left. }
    destruct (IHTyp2 names keys local rho bound level Inject Rep Scoped WF
      Names) as [hb [rb PB]].
    { intros x X. apply TypeWF. apply in_or_app. now right. }
    unfold marked_solution_context, marked_translate_context in PA, PB.
    rewrite !map_app in PA, PB.
    destruct (hm_decl_uniform_pair rho
      (marked_solution_context rho (marked_translate_context local))
      keys bound level e1 e2
      (Terms.instance rho (encode_type names a))
      (Terms.instance rho (encode_type names b))
      ha ra hb rb Names WA WB PA PB) as [height Result].
    exists height, (Nat.max ra rb).
    unfold marked_solution_context, marked_translate_context in Result |- *.
    now rewrite !map_app.
  - eapply (hm_decl_uniform_from_semantic g (ELet rhs body) b names keys local
      rho bound level); eauto using hm_has_type.
Qed.
