From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeContext
  HM.Declarative.HMDeclarativeContextPoly
  HM.Declarative.HMDeclarativeSubstitutionBridge
  HM.Declarative.HMDeclarativeTypeInterpretation
  HM.Declarative.Soundness.HMDeclarativeSoundnessSemantic
  HM.Lexical.HMLexical HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalReplay
  HM.Cover.HMCoverReplacement HM.Cover.HMCoverObservedWF
  HM.Constraints.HMConstraintsWitness
  HM.Reconstruction.HMReconstructionCost
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Равномерный вывод при представленном окружении

    Индукция [hm_sem_uniform_sound] требует доступа ко всем экземплярам
    схем и допустимости всех образов оценки в данном мире. Теперь
    выведем эти условия из представления Γ и корректности лишь тех
    образов, которые читает секвенция. Это форма, нужная для перехода
    от типизации к общезначимости. *)

(** ** Допустимость кода и ограничение оценки *)

(** Код типа допустим в мире в точности тогда, когда допустимы образы
    всех его свободных переменных. *)
Lemma hm_decl_type_proof_term : forall names rho t bound level,
  runtime_term_wf bound level (Terms.subst_logical rho (encode_type names t)) <->
  (forall x, In x (type_fv t) ->
    runtime_term_wf bound level (rho (names x))).
Proof.
  intros names rho t. induction t; intros bound level; simpl.
  - split.
    + intros H x [E|[]]. now subst x.
    + intros H. apply H. now left.
  - unfold runtime_term_wf, tint. simpl. firstorder.
  - unfold runtime_term_wf, tbool. simpl. firstorder.
  - unfold tarrow. simpl. unfold runtime_term_wf in *; simpl in *.
    rewrite !ids_below_pair. simpl. setoid_rewrite in_app_iff.
    specialize (IHt1 bound level). specialize (IHt2 bound level).
    assert (C : ids_below bound (Cst 13)).
    { unfold ids_below. intros. inversion H. }
    firstorder.
  - unfold tpair. simpl. unfold runtime_term_wf in *; simpl in *.
    rewrite !ids_below_pair. simpl. setoid_rewrite in_app_iff.
    specialize (IHt1 bound level). specialize (IHt2 bound level).
    match goal with
    | |- (ids_below _ (Cst ?tag) /\ _) /\ _ <-> _ =>
        assert (C : ids_below bound (Cst tag))
          by (unfold ids_below; intros; inversion H)
    end.
    firstorder.
Qed.

(** Совместимые имена операций над отношением контекстов. *)
Notation hm_decl_context_pointwise_sym := marked_context_pointwise_sym (only parsing).
Notation hm_decl_context_pointwise_cons := marked_context_pointwise_cons (only parsing).

(** Допустимость конечного runtime-терма разрешима структурной проверкой
    границ его идентификаторов и уровней. *)
Lemma hm_decl_proof_term_dec : forall t bound level,
  {runtime_term_wf bound level t} + {~ runtime_term_wf bound level t}.
Proof.
  induction t as [x|x|x|c|a IHa b IHb]; intros bound level.
  - unfold runtime_term_wf, ids_below. simpl.
    destruct (lt_dec (fst x) bound), (le_dec (snd x) level);
      [left|right|right|right]; firstorder; subst; auto.
  - unfold runtime_term_wf, ids_below. simpl.
    destruct (lt_dec (fst x) bound), (le_dec (snd x) level);
      [left|right|right|right]; firstorder; subst; auto.
  - destruct x.
  - left. unfold runtime_term_wf, ids_below. simpl. firstorder.
  - destruct (IHa bound level) as [A|A], (IHb bound level) as [B|B];
      [left|right|right|right]; unfold runtime_term_wf in *;
      rewrite ids_below_pair; simpl; tauto.
Qed.

(** Замена недопустимых образов целочисленным типом сохраняет все
    допустимые образы и делает каждый образ допустимым в заданном мире. *)
Definition hm_decl_bounded_solution bound level
    (rho : variable -> runtime_term) (v : variable) :=
  if hm_decl_proof_term_dec (rho v) bound level then rho v else tint.

(** Ограниченная оценка не изменяет уже допустимый образ. *)
Lemma hm_decl_bounded_solution_fixed : forall bound level rho v,
  runtime_term_wf bound level (rho v) ->
  hm_decl_bounded_solution bound level rho v = rho v.
Proof.
  intros bound level rho v W. unfold hm_decl_bounded_solution.
  destruct (hm_decl_proof_term_dec (rho v) bound level); congruence.
Qed.

(** Каждый образ ограниченной оценки допустим в заданном мире. *)
Lemma hm_decl_bounded_solution_wf : forall bound level rho v,
  runtime_term_wf bound level (hm_decl_bounded_solution bound level rho v).
Proof.
  intros bound level rho v. unfold hm_decl_bounded_solution.
  destruct (hm_decl_proof_term_dec (rho v) bound level); auto.
  unfold runtime_term_wf, ids_below, tint. simpl. firstorder.
Qed.

(** ** Неподвижность решённых кадров и полного контекста *)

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

(** ** Раскрытие кадра и построение равномерного вывода *)

(** Мономорфный кадр раскрывается непосредственно, без свидетелей
    кванторов и без каких-либо предположений о допустимости подстановки. *)
Lemma hm_decl_mono_binding_back : forall names key typ rho h bound level ctx,
  ranked_uniform_back h 0 bound level ctx Empty_set closed_environment
    (marked_solution_clause rho
      (marked_translate_clause
        (RuleFormulas.closure_clause
          (hm_decl_scheme_frame names key (mono typ)))))
    hm_binding
    (Con (Terms.EVar key) (Terms.subst_logical rho (encode_type names typ))).
Proof.
  intros. cbn [hm_decl_scheme_frame mono RulePreparationDerive.close_many
    binding_fact marked_translate_clause marked_solution_clause].
  apply RUB_fact. rewrite apply_bound_env_runtime.
  cbn [instantiate solution_term].
  now rewrite solution_term_lift_runtime, lift_runtime_runtime.
Qed.

(** Если [e] имеет тип [t] в Γ, инъективное кодирование с представленными
    кадрами даёт помеченный равномерный вывод экземпляра [typeof].
    Для исходной [rho] требуются корректность решённого контекста
    и допустимость читаемых кодов ключей и свободных имён [t],
    а не глобальная допустимость всех образов. Промежуточная оценка
    заменяет недопустимые образы, не меняя наблюдаемый контекст или
    результат; в заключении вновь стоит исходная [rho]. *)
Lemma hm_decl_uniform_from_semantic :
  forall g e t names keys local rho bound level,
  hm_has_type g e t ->
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys local ->
  context_wf bound level
    (erase_context (marked_solution_context rho
      (marked_translate_context (local ++ hm_context)))) ->
  runtime_term_wf bound level (hm_names keys) ->
  (forall x, In x (type_fv t) -> runtime_term_wf bound level (rho (names x))) ->
  exists height rank,
    ranked_uniform height rank bound level
      (marked_solution_context rho
        (marked_translate_context (local ++ hm_context)))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (encode_expr e) (hm_names keys)
          (Terms.subst_logical rho (encode_type names t)))).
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
  assert (Valid : forall x, runtime_term_wf bound level (nu x)).
  { intros x. unfold nu, rho'. apply hm_decl_bounded_solution_wf. }
  assert (ResultEqual : hm_sem_type nu t =
    Terms.subst_logical rho (encode_type names t)).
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
