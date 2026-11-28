From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeContext
  HM.Declarative.HMDeclarativeContextPoly
  HM.Declarative.HMDeclarativeSubstitutionBridge
  HM.Declarative.Soundness.HMDeclarativeSoundnessSemantic
  HM.Lexical.HMLexical HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalReplay
  HM.Cover.HMCoverReplacement HM.Cover.HMCoverObservedWF
  HM.Constraints.HMConstraintsWitness
  HM.Reconstruction.HMReconstructionCost
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Декларативная типизация и помеченный равномерный вывод

    Декларативный вывод преобразуется в чистый вывод из программных
    клауз и представленных схем. Ни общезначимость, ни наличие ответа
    поиска не предполагаются. Для [let] вводится охраняемый закон, а не
    уже готовая полиморфная схема в чистом контексте. *)

(** Код типа допустим в мире в точности тогда, когда допустимы образы
    всех его свободных переменных. *)
Lemma hm_decl_type_proof_term : forall names rho t bound level,
  proof_term bound level (Terms.instance rho (encode_type names t)) <->
  (forall x, In x (type_fv t) ->
    proof_term bound level (rho (names x))).
Proof.
  intros names rho t. induction t; intros bound level; simpl.
  - split.
    + intros H x [E|[]]. now subst x.
    + intros H. apply H. now left.
  - unfold proof_term, tint. simpl. firstorder.
  - unfold proof_term, tbool. simpl. firstorder.
  - unfold tarrow. simpl. unfold proof_term in *; simpl in *.
    rewrite !ids_below_pair. simpl. setoid_rewrite in_app_iff.
    specialize (IHt1 bound level). specialize (IHt2 bound level).
    assert (C : ids_below bound (Cst 13)).
    { unfold ids_below. intros. inversion H. }
    firstorder.
  - unfold tpair. simpl. unfold proof_term in *; simpl in *.
    rewrite !ids_below_pair. simpl. setoid_rewrite in_app_iff.
    specialize (IHt1 bound level). specialize (IHt2 bound level).
    match goal with
    | |- (ids_below _ (Cst ?tag) /\ _) /\ _ <-> _ =>
        assert (C : ids_below bound (Cst tag))
          by (unfold ids_below; intros; inversion H)
    end.
    firstorder.
Qed.

(** Поточечное соответствие контекстов симметрично без равенства функций. *)
Lemma hm_decl_context_pointwise_sym : forall a b,
  marked_context_pointwise a b -> marked_context_pointwise b a.
Proof.
  intros a b [Forward Back]. split; intros c InC.
  - destruct (Back c InC) as [d [InD Rel]]. exists d. split; [exact InD|].
    destruct Rel. constructor. intros x. symmetry. auto.
  - destruct (Forward c InC) as [d [InD Rel]]. exists d. split; [exact InD|].
    destruct Rel. constructor. intros x. symmetry. auto.
Qed.

(** Поточечное соответствие кадров и хвостов сохраняется при добавлении
    ближайшего кадра к обоим контекстам. *)
Lemma hm_decl_context_pointwise_cons : forall a b xs ys,
  marked_closure_pointwise a b ->
  marked_context_pointwise xs ys ->
  marked_context_pointwise (a :: xs) (b :: ys).
Proof.
  intros a b xs ys Frame [Forward Back]. split; intros c [<-|InC].
  - exists b. split; [now left|exact Frame].
  - destruct (Forward c InC) as [d [D Rel]].
    exists d. split; [now right|exact Rel].
  - exists a. split; [now left|exact Frame].
  - destruct (Back c InC) as [d [D Rel]].
    exists d. split; [now right|exact Rel].
Qed.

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

(** Допустимость конечного runtime-терма разрешима структурной проверкой
    границ его идентификаторов и уровней. *)
Lemma hm_decl_proof_term_dec : forall t bound level,
  {proof_term bound level t} + {~ proof_term bound level t}.
Proof.
  induction t as [x|x|x|c|a IHa b IHb]; intros bound level.
  - unfold proof_term, ids_below. simpl.
    destruct (lt_dec (fst x) bound), (le_dec (snd x) level);
      [left|right|right|right]; firstorder; subst; auto.
  - unfold proof_term, ids_below. simpl.
    destruct (lt_dec (fst x) bound), (le_dec (snd x) level);
      [left|right|right|right]; firstorder; subst; auto.
  - destruct x.
  - left. unfold proof_term, ids_below. simpl. firstorder.
  - destruct (IHa bound level) as [A|A], (IHb bound level) as [B|B];
      [left|right|right|right]; unfold proof_term in *;
      rewrite ids_below_pair; simpl; tauto.
Qed.

(** Замена недопустимых образов целочисленным типом сохраняет все
    допустимые образы и делает каждый образ допустимым в заданном мире. *)
Definition hm_decl_bounded_solution bound level
    (rho : variable -> runtime_term) (v : variable) :=
  if hm_decl_proof_term_dec (rho v) bound level then rho v else tint.

(** Ограниченная оценка не изменяет уже допустимый образ. *)
Lemma hm_decl_bounded_solution_fixed : forall bound level rho v,
  proof_term bound level (rho v) ->
  hm_decl_bounded_solution bound level rho v = rho v.
Proof.
  intros bound level rho v W. unfold hm_decl_bounded_solution.
  destruct (hm_decl_proof_term_dec (rho v) bound level); congruence.
Qed.

(** Каждый образ ограниченной оценки допустим в заданном мире. *)
Lemma hm_decl_bounded_solution_wf : forall bound level rho v,
  proof_term bound level (hm_decl_bounded_solution bound level rho v).
Proof.
  intros bound level rho v. unfold hm_decl_bounded_solution.
  destruct (hm_decl_proof_term_dec (rho v) bound level); auto.
  unfold proof_term, ids_below, tint. simpl. firstorder.
Qed.

(** Ограничение не нарушает scoped-свойство исходной оценки. *)
Lemma hm_decl_bounded_solution_scoped : forall bound level rho,
  scoped_instance rho -> scoped_instance (hm_decl_bounded_solution bound level rho).
Proof.
  intros bound level rho Scoped v. unfold hm_decl_bounded_solution.
  destruct (hm_decl_proof_term_dec (rho v) bound level); [apply Scoped|].
  unfold tint. simpl. exact I.
Qed.

(** Ограничение оценки не меняет корректный решённый фактный телескоп:
    все читаемые им образы уже допустимы в текущем мире. *)
Lemma hm_decl_bounded_fact : forall B (d : RuleFormulas.clause B),
  hm_decl_fact B d -> forall rho bound level,
  clause_wf bound level
    (erase_clause (marked_solution_clause rho (marked_translate_clause d))) ->
  marked_solution_clause (hm_decl_bounded_solution bound level rho)
    (marked_translate_clause d) =
  marked_solution_clause rho (marked_translate_clause d).
Proof.
  intros B d Fact. induction Fact; intros rho bound level WF;
    cbn [marked_translate_clause marked_solution_clause erase_clause
      clause_wf] in *.
  - f_equal. apply hm_fact_solution_term_support.
    intros x X. apply hm_decl_bounded_solution_fixed.
    eapply hm_cover_solution_formula_read_wf; eauto.
  - f_equal. now apply IHFact.
Qed.

(** Ограничение оценки сохраняет решённый лексический кадр поточечно;
    тело сравнивается буквально, окружение — только на связанных именах. *)
Lemma hm_decl_bounded_frame : forall names key s rho bound level,
  closure_wf bound level
    (erase_closure (marked_solution_closure rho
      (marked_translate_closure (hm_decl_scheme_frame names key s)))) ->
  marked_closure_pointwise
    (marked_solution_closure (hm_decl_bounded_solution bound level rho)
      (marked_translate_closure (hm_decl_scheme_frame names key s)))
    (marked_solution_closure rho
      (marked_translate_closure (hm_decl_scheme_frame names key s))).
Proof.
  intros names key s rho bound level WF.
  cbn [hm_decl_scheme_frame marked_solution_closure marked_translate_closure
    erase_closure closure_wf] in *.
  destruct WF as [_ WF].
  assert (Body :
    marked_solution_clause (hm_decl_bounded_solution bound level rho)
      (marked_translate_clause
        (RulePreparationDerive.close_many (map names (scheme_bound s))
          (@binding_fact Empty_set (Terms.EVar key)
            (lift_runtime (encode_type names (scheme_body s))))))
    =
    marked_solution_clause rho
      (marked_translate_clause
        (RulePreparationDerive.close_many (map names (scheme_bound s))
          (@binding_fact Empty_set (Terms.EVar key)
            (lift_runtime (encode_type names (scheme_body s))))))).
  { apply hm_decl_bounded_fact; [|exact WF].
    apply hm_decl_fact_close_many. constructor. }
  unfold hm_decl_scheme_frame, marked_translate_closure,
    marked_solution_closure. simpl.
  rewrite Body. constructor. intros [].
Qed.

(** Статические программные клаузы HM не содержат свободных логических
    имён; любые две оценки дают им поточечно одинаковые замыкания. *)
Lemma hm_decl_static_solution_pointwise : forall d rho sigma,
  In d hm_program ->
  marked_closure_pointwise (hm_static_solved_closure rho d)
    (hm_static_solved_closure sigma d).
Proof.
  intros d rho sigma InProgram. unfold hm_program in InProgram.
  simpl in InProgram.
  repeat destruct InProgram as [<-|InProgram]; try contradiction;
    unfold hm_static_solved_closure, marked_solution_closure,
      marked_translate_closure;
    cbn [lookup_zero lookup_succ type_int type_bool type_var type_lam type_app
      type_pair type_let marked_translate_clause marked_translate_goal
      marked_solution_clause marked_solution_goal solution_term];
    constructor; intros [].
Qed.

(** Ограниченная и исходная оценки дают поточечно одинаковый полный
    представленный контекст, если исходный решённый контекст корректен. *)
Lemma hm_decl_bounded_context : forall names g keys local rho bound level,
  hm_decl_context_representation names g keys local ->
  context_wf bound level
    (erase_context (marked_solution_context rho
      (marked_translate_context (local ++ hm_context)))) ->
  marked_context_pointwise
    (marked_solution_context (hm_decl_bounded_solution bound level rho)
      (marked_translate_context (local ++ hm_context)))
    (marked_solution_context rho
      (marked_translate_context (local ++ hm_context))).
Proof.
  intros names g keys local rho bound level Rep WF.
  assert (Each : forall c, In c (local ++ hm_context) ->
    marked_closure_pointwise
      (marked_solution_closure (hm_decl_bounded_solution bound level rho)
        (marked_translate_closure c))
      (marked_solution_closure rho (marked_translate_closure c))).
  { intros c Member. apply in_app_or in Member as [Here|Base].
    - destruct Rep as [_ [_ Eq]]. rewrite Eq in Here.
      apply in_map_iff in Here as [[s key] [<- InPair]].
      apply hm_decl_bounded_frame.
      apply Forall_forall with
        (x := erase_closure (marked_solution_closure rho
          (marked_translate_closure (hm_decl_scheme_frame names key s)))) in WF.
      + exact WF.
      + unfold erase_context, marked_solution_context, marked_translate_context.
        apply in_map. apply in_map. apply in_map.
        apply in_or_app. left. rewrite Eq. apply in_map_iff.
        exists (s, key). split; [reflexivity|exact InPair].
    - unfold hm_context in Base.
      apply in_map_iff in Base as [d [<- InProgram]].
      change (marked_closure_pointwise
        (hm_static_solved_closure (hm_decl_bounded_solution bound level rho) d)
        (hm_static_solved_closure rho d)).
      now apply hm_decl_static_solution_pointwise. }
  unfold marked_context_pointwise, marked_solution_context,
    marked_translate_context.
  split; intros c Member; apply in_map_iff in Member as [d [<- Member]];
    apply in_map_iff in Member as [raw [<- Raw]].
  - exists (marked_solution_closure rho (marked_translate_closure raw)).
    split; [apply in_map; apply in_map; exact Raw|now apply Each].
  - exists (marked_solution_closure (hm_decl_bounded_solution bound level rho)
      (marked_translate_closure raw)).
    split; [apply in_map; apply in_map; exact Raw|].
    destruct (Each raw Raw). constructor. intros b. symmetry. auto.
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

(** Мономорфный кадр раскрывается непосредственно, без свидетелей
    кванторов и без каких-либо предположений о допустимости подстановки. *)
Lemma hm_decl_mono_binding_back : forall names key typ rho h bound level ctx,
  ranked_uniform_back h 0 bound level ctx Empty_set closed_environment
    (marked_solution_clause rho
      (marked_translate_clause
        (RuleFormulas.closure_clause
          (hm_decl_scheme_frame names key (mono typ)))))
    hm_binding
    (Con (Terms.EVar key) (Terms.instance rho (encode_type names typ))).
Proof.
  intros. cbn [hm_decl_scheme_frame mono RulePreparationDerive.close_many
    binding_fact marked_translate_clause marked_solution_clause].
  apply RUB_fact. rewrite instantiate_runtime.
  cbn [instantiate solution_term].
  now rewrite solution_term_lift_runtime, lift_runtime_runtime.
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
Proof.
  intros rho local keys bound level f e a b hf rf he re Names A B Left Right.
  set (common := Nat.max hf he).
  exists (S (S (S (S (S (S (S (S common)))))))).
  eapply RU_atom with (c := hm_static_solved_closure rho type_app).
  - apply in_or_app. right. apply hm_static_solved_closure_member.
    unfold hm_program. simpl. tauto.
  - cbn [hm_static_solved_closure type_app marked_translate_closure
      marked_solution_closure marked_translate_clause marked_solution_clause].
    eapply RUB_forall with (witness := encode_expr f).
    + apply hm_synth_ground_witness, encode_expr_ground.
    + eapply RUB_forall with (witness := encode_expr e).
      * apply hm_synth_ground_witness, encode_expr_ground.
      * eapply RUB_forall with (witness := hm_names keys); [exact Names|].
        eapply RUB_forall with (witness := b); [exact B|].
        eapply RUB_rule.
        -- rewrite instantiate_runtime.
           cbn [instantiate extend_environment args3 happ v0 v1 v2 v3].
           reflexivity.
        -- eapply RU_exists with (t := a); [exact A|].
           eapply (RU_and common rf re bound level _ _ _ false).
           ++ eapply hm_ranked_atom_instantiate_transport; [|].
              ** rewrite instantiate_runtime.
                 cbn [instantiate extend_environment args3 tarrow
                   v0 v1 v2 v3 v4]. reflexivity.
              ** eapply (proj1 hm_cover_ranked_height_monotone);
                   [exact Left|unfold common; apply Nat.le_max_l].
           ++ eapply hm_ranked_atom_instantiate_transport; [|].
              ** rewrite instantiate_runtime.
                 cbn [instantiate extend_environment args3 v0 v1 v2 v3].
                 reflexivity.
              ** eapply (proj1 hm_cover_ranked_height_monotone);
                   [exact Right|unfold common; apply Nat.le_max_r].
Qed.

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
Proof.
  intros rho local keys bound level e1 e2 a b h1 r1 h2 r2 Names A B Left Right.
  set (common := Nat.max h1 h2).
  exists (S (S (S (S (S (S (S (S (S (S common)))))))))).
  eapply RU_atom with (c := hm_static_solved_closure rho type_pair).
  - apply in_or_app. right. apply hm_static_solved_closure_member.
    unfold hm_program. simpl. tauto.
  - cbn [hm_static_solved_closure type_pair marked_translate_closure
      marked_solution_closure marked_translate_clause marked_solution_clause].
    eapply RUB_forall with (witness := encode_expr e1).
    + apply hm_synth_ground_witness, encode_expr_ground.
    + eapply RUB_forall with (witness := encode_expr e2).
      * apply hm_synth_ground_witness, encode_expr_ground.
      * eapply RUB_forall with (witness := hm_names keys); [exact Names|].
        eapply RUB_forall with (witness := tpair a b).
        -- unfold tpair. repeat apply hm_synth_con_witness; auto.
           split; simpl; [unfold ids_below; simpl; tauto|exact I].
        -- eapply RUB_rule.
           ++ rewrite instantiate_runtime.
              cbn [instantiate extend_environment args3 hpair tpair
                v0 v1 v2 v3]. reflexivity.
           ++ eapply RU_exists with (t := a); [exact A|].
              eapply RU_exists with (t := b); [exact B|].
              change (Nat.max r1 r2) with
                (conjunction_rank false 0 (Nat.max r1 r2)).
              eapply (RU_and (S common) 0 (Nat.max r1 r2)
                bound level _ _ _ false).
              ** apply RU_eq. cbn [instantiate extend_environment tpair
                   v0 v1 v2]. reflexivity.
              ** eapply (RU_and common r1 r2 bound level _ _ _ false).
                 --- eapply hm_ranked_atom_instantiate_transport; [|].
                     +++ rewrite instantiate_runtime.
                         cbn [instantiate extend_environment args3
                           v0 v1 v2 v3 v4 v5]. reflexivity.
                     +++ eapply (proj1 hm_cover_ranked_height_monotone);
                           [exact Left|unfold common; apply Nat.le_max_l].
                 --- eapply hm_ranked_atom_instantiate_transport; [|].
                     +++ rewrite instantiate_runtime.
                         cbn [instantiate extend_environment args3
                           v0 v1 v2 v3 v4]. reflexivity.
                     +++ eapply (proj1 hm_cover_ranked_height_monotone);
                           [exact Right|unfold common; apply Nat.le_max_r].
Qed.

(** Одна фактическая инстанция охраняемого [let]-закона предоставляет
    связывание лишь после настоящего вывода его посылки с тем же типом.
    Эта лемма не предполагает существования таких выводов для всех типов. *)
Lemma hm_decl_guarded_binding :
  forall ctx c saved key value typ h rank bound level,
  In c ctx ->
  hm_lexical_law_at saved key value (marked_env c) (marked_body c) ->
  proof_term bound level typ ->
  ranked_uniform h rank bound level ctx Empty_set closed_environment
    (MGAtom hm_typeof (args3 value (hm_names saved) typ)) ->
  ranked_uniform (S (S (S h))) rank bound level ctx Empty_set
    closed_environment (MGAtom hm_binding (Con (Terms.EVar key) typ)).
Proof.
  intros ctx [B d env] saved key value typ h rank bound level Member Shape
    TypeWF Query.
  cbn in Shape.
  destruct d as [p head|g p head|inner|left right];
    cbn [hm_lexical_law_at] in Shape;
    try (destruct Shape as [_ Contra]; contradiction).
  destruct Shape as [_ Instances].
  eapply RU_atom; [exact Member|].
  rewrite instantiate_runtime.
  eapply RUB_forall with (witness := typ); [exact TypeWF|].
  eapply hm_synth_law_instance_back; [apply Instances|exact Query].
Qed.

(** Усиленный результат о runtime-оценках применяется к оценке, у
    которой каждый образ допустим в данном мире. Её ограничение не
    меняет ни читаемые образы представленного Γ, ни код результата.
    Доступ к кадрам получается из представления Γ; замена оценки
    остаётся шагом доказательства, а не частью поиска. *)
Lemma hm_decl_uniform_from_semantic :
  forall g e t names keys local rho bound level,
  hm_has_type g e t ->
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys local ->
  context_wf bound level
    (erase_context (marked_solution_context rho
      (marked_translate_context (local ++ hm_context)))) ->
  proof_term bound level (hm_names keys) ->
  (forall x, In x (type_fv t) -> proof_term bound level (rho (names x))) ->
  exists height rank,
    ranked_uniform height rank bound level
      (marked_solution_context rho
        (marked_translate_context (local ++ hm_context)))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (encode_expr e) (hm_names keys)
          (Terms.instance rho (encode_type names t)))).
Proof.
  intros g e t names keys local rho bound level Typ Inject Rep WF Names TypeWF.
  set (rho' := hm_decl_bounded_solution bound level rho).
  set (nu := fun x => rho' (names x)).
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
  assert (Access : hm_sem_frame_access nu g keys
    (marked_solution_context rho'
      (marked_translate_context (local ++ hm_context))) bound level).
  { eapply hm_sem_represented_frame_access; [exact Inject| |exact Rep].
    intros x X. reflexivity. }
  assert (Valid : forall x, proof_term bound level (nu x)).
  { intros x. unfold nu, rho'. apply hm_decl_bounded_solution_wf. }
  assert (ResultEqual : hm_sem_type nu t =
    Terms.instance rho (encode_type names t)).
  { rewrite (hm_sem_type_encode t names nu rho').
    - apply hm_decl_encode_type_instance_ext. intros x X.
      unfold rho'. apply hm_decl_bounded_solution_fixed. now apply TypeWF.
    - intros x X. reflexivity. }
  unfold marked_solution_context, marked_translate_context in Access, WF'.
  rewrite !map_app in Access, WF'.
  destruct (hm_sem_uniform_sound g e t Typ nu keys
    (map (marked_solution_closure rho') (map marked_translate_closure local))
    rho' bound level Valid Access WF' Names) as [height [rank Result]].
  rewrite ResultEqual in Result. exists height, rank.
  eapply (proj1 ranked_uniform_pointwise_mutual)
    with (e := closed_environment); [|exact Rel|intros []].
  unfold marked_solution_context, marked_translate_context.
  rewrite !map_app. exact Result.
Qed.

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
