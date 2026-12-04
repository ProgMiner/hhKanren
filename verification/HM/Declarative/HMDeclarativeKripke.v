From Stdlib Require Import List Lia.
From Stdlib Require Arith.Cantor.
Require Import Pure.PureSemanticsSolution.
Require TermBinders.
Require Import Terms Unification.Unification
  Pure.PureFormulas Pure.PureSolution
  Pure.PureGroundCoding
  Pure.Herbrand.PureHerbrandCompleteness
  Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Search.Completeness.RuleSearchCompletenessRankedTransport
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Ranked.RuleReductionRankedKripke
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalGroundReflection
  HM.Positions.HMPositionsRawContext
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsWitness
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsInduction
  HM.Constraints.HMConstraintsModelInduction
  HM.Reconstruction.HMReconstructionRoot
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeContext
  HM.Declarative.HMDeclarativeContextPoly
  HM.Declarative.Soundness.HMDeclarativeSoundness
  HM.Declarative.Completeness.HMDeclarativeCompletenessCertificate
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRepair
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeTypeCodec.
Require Export HM.Declarative.HMDeclarativeContextRepresentation.

Module SG := RulePreparationSymbolicGeneralization.

(** * Эквивалентность общезначимости в моделях Крипке и типизации HM

    Семантико-операционная полнота HM ещё ничего не говорит о сортах
    термов. Свяжем её семантическую сторону с независимым суждением HM.
    Из общезначимости получаем чистый вывод, из него — модель уравнений
    раскладки. Сортирующий ремонт сохраняет распознанные конструкторы
    типов и логические и eigen-листья в типовых позициях, а нетиповые
    подтермы заменяет на [tint]. После ремонта образов модель по-прежнему
    удовлетворяет уравнениям, и свёртка сертификата даёт декларативную
    типизацию. Программа и поиск не меняются; уже сортированный результат
    сохраняется буквально.

    В другом направлении строим помеченный равномерный вывод из
    типизации и применяем семантическую корректность чистого исчисления. *)

(** ** Символические кадры и восстановление сортированной модели *)

(** Код типа удовлетворяет контракту сертификата и различает два сорта
    одноимённых runtime-листьев. *)
Local Lemma open_context_eigen_cert_code :
  hm_decl_cert_type_code hm_open_eigen_encode_type.
Proof.
  constructor; try reflexivity. apply hm_open_eigen_encode_injective.
Qed.

(** Открытие символического фактного кадра не касается его ключа.
    Интерпретация свободных имён проверяется только в типовом порте. *)
Local Lemma open_context_fact_ready : forall pi key s,
  (forall x, In x (scheme_fv s) ->
    pi (Cantor.of_nat x) = hm_open_eigen_leaf (Cantor.of_nat x)) ->
  hm_decl_cert_fact_ready hm_open_eigen_encode_type pi key
    (marked_translate_closure (hm_decl_scheme_frame Cantor.of_nat key s)) s.
Proof.
  intros pi key s Fixed start level stop slots typ t Run Code.
  destruct (hm_decl_represented_fact_symbolic_open Cantor.of_nat key s
    start level stop slots typ Cantor.of_nat_inj Run)
    as [opened [OpenFree OpenType]].
  eapply open_context_factor_scheme with
    (mu := fun x => Terms.subst_logical pi (opened x)).
  - now rewrite <- subst_logical_compose, OpenType.
  - intros x X. rewrite (OpenFree x X). exact (Fixed x X).
Qed.

(** Тот же список ключей индексирует символические кадры и их экземпляры.
    Интерпретация свободных типовых листьев не меняет ни один ключ. *)
Local Lemma open_context_symbolic_stack : forall names g keys mu,
  NoDup keys -> length g = length keys ->
  let frames := map (fun p => hm_cfact (snd p) (marked_translate_closure
    (hm_decl_scheme_frame names (snd p) (fst p)))) (combine g keys) in
  let actual := map (fun p => marked_solution_closure mu
    (marked_translate_closure (hm_decl_scheme_frame names (snd p) (fst p))))
    (combine g keys) in
  hm_observed_stack mu keys frames actual /\ hm_lexical_stack keys actual.
Proof.
  intros names g. induction g as [|s rest IH];
    intros [|key keys] mu Unique Length; simpl in *; try discriminate.
  - split; constructor.
  - inversion Unique as [|? ? Fresh UniqueTail]; subst.
    destruct (IH keys mu UniqueTail ltac:(lia)) as [Observed Lexical].
    pose proof (hm_layout_linear_is_fact _ _ _ _
      (hm_decl_represented_frame_linear names key s)) as Fact.
    set (c := marked_translate_closure
      (hm_decl_scheme_frame names key s)) in *.
    split.
    + destruct c as [B d env].
      apply hm_observed_stack_fact; [exact Observed|exact Fresh|exact Fact|].
      reflexivity.
    + apply hm_lexical_push; [exact Lexical|exact Fresh|].
      left. now apply hm_root_fact_tree_solution.
Qed.

(** В символических типовых позициях сортировка коммутирует с моделью. *)
Local Lemma open_context_repair_instance : forall t,
  hm_type_code (fun _ => False) t -> forall mu,
  open_context_repair_type (Terms.subst_logical mu t) =
    Terms.subst_logical (fun x => open_context_repair_type (mu x)) t.
Proof.
  apply hm_type_model_repair_instance; reflexivity.
Qed.

(** Исправленная модель удовлетворяет тем же уравнениям layout. *)
Local Lemma open_context_repair_model : forall work mu,
  hm_decl_layout_work_sorted work ->
  equations_model mu work ->
  equations_model (fun x => open_context_repair_type (mu x)) work.
Proof.
  apply hm_type_model_repair_equations; reflexivity.
Qed.

(** Символические кадры, по которым layout читает предоставленные схемы. *)
Local Definition open_context_frames gamma keys :=
  map (fun p => hm_cfact (snd p) (marked_translate_closure
    (hm_decl_scheme_frame Cantor.of_nat (snd p) (fst p)))) (combine gamma keys).

(** Из фактического вывода извлекаются модель уравнений и сертификат.
    Свежие слоты выделяются после всех символических портов; старые
    наблюдения сохраняются до и после исправления модели. Список ключей
    не фигурирует ни в исправлении, ни в декодировании типа. *)
Local Theorem open_context_ranked_repair :
  forall gamma keys represented E target model bound level height rank,
  hm_decl_context_representation Cantor.of_nat gamma keys represented ->
  scoped_instance model ->
  (forall x, In x (hm_observed_frames_support
    (open_context_frames gamma keys)) -> hm_open_eigen_leaf x = model x) ->
  (forall x, In x (env_fv gamma) ->
    model (Cantor.of_nat x) = hm_open_eigen_leaf (Cantor.of_nat x)) ->
  hm_type_code (fun _ => False) target ->
  ranked_uniform height rank bound level
    (marked_solution_context hm_open_eigen_leaf
      (marked_translate_context represented) ++
      marked_solution_context hm_open_eigen_leaf
        (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (encode_expr E) (hm_names keys) (Terms.subst_logical model target))) ->
  exists T, open_context_repair_type (Terms.subst_logical model target) =
    hm_open_eigen_encode_type T /\ hm_has_type gamma E T.
Proof.
  intros gamma keys represented E target model bound level height rank
    Rep ModelScoped Reads Params TargetSort Derivation.
  set (names := Cantor.of_nat).
  set (mu := hm_open_eigen_leaf).
  set (frames := open_context_frames gamma keys).
  set (local := marked_solution_context mu (marked_translate_context represented)).
  change (hm_decl_context_representation names gamma keys represented) in Rep.
  change (ranked_uniform height rank bound level
    (local ++ marked_solution_context mu (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr E) (hm_names keys)
      (Terms.subst_logical model target)))) in Derivation.
  pose proof (hm_decl_represented_stack_context names gamma keys represented Rep)
    as Context.
  destruct Rep as [Unique [Length _]].
  destruct (open_context_symbolic_stack names gamma keys mu Unique Length)
    as [Observed Lexical].
  assert (Actual : local = map (fun p => marked_solution_closure mu
    (marked_translate_closure (hm_decl_scheme_frame names (snd p) (fst p))))
    (combine gamma keys)).
  { unfold local, marked_solution_context. rewrite <- Context, map_map.
    reflexivity. }
  rewrite <- Actual in Observed, Lexical.
  change (hm_observed_stack mu keys frames local) in Observed.
  pose proof (hm_observed_stack_change_model _ _ _ _ Observed model Reads)
    as ModelObserved.
  assert (Linear : hm_layout_stack_linear frames).
  { unfold frames, open_context_frames. apply hm_decl_represented_stack_linear. }
  assert (Scope : hm_layout_wellscoped frames (encode_expr E)).
  { eapply hm_observed_clean_layout_scope;
       [exact ModelScoped|exact ModelObserved|exact Lexical|
       exact Linear|apply encode_expr_ground|exact Derivation]. }
  set (ids := term_ids target ++ map fst (hm_observed_frames_support frames) ++
    map (fun x => fst (names x)) (env_fv gamma)).
  set (start := open_ids_bound ids).
  assert (TargetBound : ids_below start target).
  { intros i I. apply open_ids_bound_member. unfold ids. apply in_or_app.
    now left. }
  assert (FrameBound : forall x,
    In x (hm_observed_frames_support frames) -> fst x < start).
  { intros x X. apply open_ids_bound_member. unfold ids.
    apply in_or_app. right. apply in_or_app. left. now apply in_map. }
  assert (EnvBound : forall x, In x (env_fv gamma) -> fst (names x) < start).
  { intros x X. apply open_ids_bound_member. unfold ids.
    apply in_or_app. right. apply in_or_app. right.
    apply in_map_iff. now exists x. }
  destruct (hm_wellscoped_layout_exists frames (encode_expr E) Scope
    target start level) as [out Layout].
  destruct (hm_observed_canonical_layout_model mu height rank bound level
     model keys frames local (encode_expr E) target start out
     ModelScoped ModelObserved Lexical Linear (encode_expr_ground E)
    TargetBound FrameBound Derivation Layout)
    as (table & _ & _ & _ & Same & _ & Model).
  set (raw := hm_constraint_extend table model) in *.
  set (pi := fun x => open_context_repair_type (raw x)).
  assert (Pi : equations_model pi (hm_layout_work out)).
  { apply open_context_repair_model; [|exact Model].
     eapply hm_decl_layout_sorted; [exact Layout| |exact TargetSort].
     unfold frames, open_context_frames. apply hm_decl_represented_stack_sorted. }
  assert (EnvSame : forall x, In x (env_fv gamma) ->
    pi (names x) = mu (names x)).
   { intros x X. unfold pi. rewrite Same by now apply EnvBound.
     rewrite Params by exact X.
     apply open_context_repair_fixed.
     exact (hm_open_eigen_encode_sorted (TVar x)). }
   destruct (hm_open_eigen_decode_type _
     (open_context_repair_sorted (Terms.subst_logical model target))) as [T Code].
   exists T. split; [exact Code|].
   assert (TypeSame : hm_open_eigen_encode_type T = Terms.subst_logical pi target).
   { rewrite <- Code. unfold pi.
     rewrite <- open_context_repair_instance by exact TargetSort.
     now rewrite (subst_logical_same_below start _ _ target TargetBound Same). }
  assert (OwnerStack : hm_decl_cost_owner_stack hm_open_eigen_encode_type pi
    frames (map hm_cert_owner_scheme gamma)).
   { unfold frames, open_context_frames.
     apply hm_decl_represented_owner_stack; [exact Length|].
    intros s key Member. apply open_context_fact_ready.
    intros x X. apply EnvSame. unfold env_fv. apply in_flat_map.
    exists s. split; [now apply in_combine_l in Member|exact X]. }
  destruct Layout as [cost Cost].
  eapply hm_decl_cost_initial_fold;
    [exact open_context_eigen_cert_code|exact OwnerStack|exact Cost|
     exact TypeSame|exact Pi|].
  intros x _. destruct (hm_open_eigen_decode_type _
    (open_context_repair_sorted (raw x))) as [A ECode].
  exists A. symmetry. exact ECode.
Qed.

(** Сортированный тип уже неподвижен при исправлении модели, поэтому
    отражение сохраняет именно заявленный тип. *)
Local Theorem open_context_ranked_complete :
  forall gamma keys represented E T bound level height rank,
  hm_decl_context_representation Cantor.of_nat gamma keys represented ->
  ranked_uniform height rank bound level
    (marked_solution_context hm_open_eigen_leaf
      (marked_translate_context represented) ++
      marked_solution_context hm_open_eigen_leaf
        (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (encode_expr E) (hm_names keys) (hm_open_eigen_encode_type T))) ->
  hm_has_type gamma E T.
Proof.
  intros gamma keys represented E T bound level height rank Rep Derivation.
  destruct (open_context_ranked_repair gamma keys represented E
    (encode_type Cantor.of_nat T) hm_open_eigen_leaf bound level height rank
    Rep hm_open_eigen_leaf_scoped (fun _ _ => eq_refl)
    (fun _ _ => eq_refl) (encode_type_sorted _ _ _) Derivation)
    as [U [Eq Typed]].
  change (open_context_repair_type (hm_open_eigen_encode_type T) =
    hm_open_eigen_encode_type U) in Eq.
  rewrite open_context_repair_fixed in Eq by apply hm_open_eigen_encode_sorted.
  apply hm_open_eigen_encode_injective in Eq. now subst U.
Qed.

(** ** Открытая секвенция с представленными кадрами

    Все три аргумента [typeof] могут быть открытыми термами. Один экземпляр
    секвенции одновременно подставляет их и предоставленные замыкания
    [local]. Терм окружения хранит только ключи; схемы по-прежнему хранятся
    в отдельных замыканиях. Поэтому результат не означает, что неизвестный
    терм окружения сам задаёт или порождает схемы. *)

(** Добавление статической программы сохраняет соответствие после решения:
    ни одна её клауза не содержит свободных логических переменных. *)
Local Lemma open_context_program_pointwise : forall rho local represented,
  marked_context_pointwise
    (marked_solution_context rho (marked_translate_context local))
    (marked_solution_context hm_open_eigen_leaf
      (marked_translate_context represented)) ->
  marked_context_pointwise
    (marked_solution_context rho
      (marked_translate_context (local ++ hm_context)))
    (marked_solution_context hm_open_eigen_leaf
      (marked_translate_context (represented ++ hm_context))).
Proof.
  intros rho local represented Rel.
  unfold marked_solution_context, marked_translate_context.
  rewrite !map_app. apply marked_context_pointwise_app; [exact Rel|].
  unfold hm_context. rewrite !map_map.
  split; intros c C; apply in_map_iff in C as [d [<- D]].
  - eexists. split; [apply in_map; exact D|].
    apply hm_decl_static_solution_pointwise. exact D.
  - eexists. split; [apply in_map; exact D|].
    apply hm_decl_static_solution_pointwise. exact D.
Qed.

(** Общезначимость преобразованного запроса в модели Крипке равносильна
    существованию декларативно типизируемого экземпляра выражения.
    Корректность границы и уровня относится только к уже преобразованной
    секвенции. Ни состояние поиска, ни неподвижность образов [rho] не нужны. *)
Local Lemma open_context_bounded_equivalence :
  forall local (env e t : runtime_term) rho gamma T keys bound level,
  hm_open_context_representation rho env local gamma keys ->
  Terms.subst_logical rho t = hm_open_eigen_encode_type T ->
  context_wf bound level
    (solution_context rho
      (RuleTranslationContext.translate_context (local ++ hm_context))) ->
  goal_wf bound level
    (solution_goal rho (RuleTranslation.translate_goal (typeof e env t))) ->
  (open_solution_valid
    (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment (RuleTranslation.translate_goal (typeof e env t))
    rho <-> exists E, Terms.subst_logical rho e = encode_expr E /\
      hm_has_type gamma E T).
Proof.
  intros local env e t rho gamma T keys bound level
    [Env [represented [Rep Rel]]] TypeEq CtxWF GoalWF.
  pose proof (open_context_program_pointwise rho local represented Rel)
    as ContextRel.
  assert (MarkGoal :
    marked_solution_goal rho (marked_translate_goal (typeof e env t)) =
    MGAtom hm_typeof
      (args3 (Terms.subst_logical rho e) (hm_names keys) (hm_open_eigen_encode_type T))).
  { cbn [typeof marked_translate_goal marked_solution_goal args3
      solution_term].
    now rewrite !solution_term_runtime, Env, TypeEq. }
  split.
  - intro Valid.
    pose proof (pure_logical_completeness Empty_set _
      (solution_environment rho closed_environment) _ bound level
      CtxWF ltac:(intros []) GoalWF Valid) as U.
    destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ U)
      as [height Bounded].
    assert (Marked : exists rank,
      ranked_uniform height rank bound level
        (marked_solution_context rho
          (marked_translate_context (local ++ hm_context)))
        Empty_set (solution_environment rho closed_environment)
        (marked_solution_goal rho (marked_translate_goal (typeof e env t)))).
    { eapply (proj1 bounded_uniform_marked_lift); [exact Bounded| |].
      - now rewrite erase_solution_context, erase_marked_translate_context.
      - now rewrite (proj1 erase_marked_solution),
          (proj1 erase_marked_translate). }
    destruct Marked as [rank Marked]. rewrite MarkGoal in Marked.
    assert (CanonicalFull : ranked_uniform height rank bound level
      (marked_solution_context hm_open_eigen_leaf
        (marked_translate_context (represented ++ hm_context)))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 (Terms.subst_logical rho e) (hm_names keys)
        (hm_open_eigen_encode_type T)))).
    { eapply (proj1 ranked_uniform_pointwise_mutual);
        [exact Marked|exact ContextRel|intros []]. }
    set (front := marked_solution_context hm_open_eigen_leaf
      (marked_translate_context represented)).
    assert (Canonical : ranked_uniform height rank bound level
      (front ++ marked_solution_context hm_open_eigen_leaf
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 (Terms.subst_logical rho e) (hm_names keys)
        (hm_open_eigen_encode_type T)))).
    { unfold front, marked_solution_context, marked_translate_context in *.
      now rewrite !map_app in CanonicalFull. }
    assert (Ground : hm_ground_expression (Terms.subst_logical rho e)).
    { assert (Keyed : forall c, In c front ->
        exists key,
          hm_environment_keyed_tree key (marked_env c) (marked_body c)).
      { assert (Stack : hm_lexical_stack keys front).
        { unfold front, marked_solution_context.
          rewrite <- (hm_decl_represented_stack_context _ _ _ _ Rep), map_map.
          destruct Rep as [Unique [Length _]].
          exact (proj2 (open_context_symbolic_stack Cantor.of_nat gamma keys
            hm_open_eigen_leaf Unique Length)). }
        intros c Member.
        destruct (hm_lexical_stack_keyed _ _ Stack c Member) as [key [_ K]].
        now exists key. }
      pose proof (hm_ranked_typeof_ground_reflection height rank bound level
        hm_open_eigen_leaf _ _ _ _ _ _ Keyed Canonical) as Syntactic.
      now rewrite Terms.apply_bound_env_runtime in Syntactic. }
    destruct (encode_expr_ground_complete _ Ground) as [E Expr].
    exists E. split; [symmetry; exact Expr|].
    rewrite <- Expr in Canonical.
    eapply open_context_ranked_complete; [exact Rep|exact Canonical].
  - intros [E [Expr Typing]].
    assert (NamesWF : runtime_term_wf bound level (hm_names keys)).
    { cbn [typeof RuleTranslation.translate_goal solution_goal args3
         solution_term goal_wf TermBinders.formula_term_wf Terms.term_fold]
         in GoalWF.
      rewrite !solution_term_runtime, Env in GoalWF.
      apply open_runtime_formula_wf_reverse. tauto. }
    assert (TypeWF : runtime_term_wf bound level (hm_open_eigen_encode_type T)).
    { cbn [typeof RuleTranslation.translate_goal solution_goal args3
         solution_term goal_wf TermBinders.formula_term_wf Terms.term_fold]
         in GoalWF.
      rewrite !solution_term_runtime, TypeEq in GoalWF.
      apply open_runtime_formula_wf_reverse. tauto. }
    assert (CanonicalWF : context_wf bound level
      (erase_context (marked_solution_context hm_open_eigen_leaf
        (marked_translate_context (represented ++ hm_context))))).
    { eapply lifting_context_rel_wf.
      - now apply erase_marked_context_pointwise, ContextRel.
      - now rewrite erase_solution_context, erase_marked_translate_context. }
    destruct (hm_decl_uniform_from_semantic gamma E T Cantor.of_nat keys represented
      hm_open_eigen_leaf bound level Typing Cantor.of_nat_inj Rep
      CanonicalWF NamesWF
      (proj1 (hm_decl_type_proof_term Cantor.of_nat hm_open_eigen_leaf
        T bound level) TypeWF))
      as [height [rank Marked]].
    apply ranked_open_valid with (n := bound) (level := level)
      (h := height) (rank := rank).
    rewrite MarkGoal, Expr.
    eapply (proj1 ranked_uniform_pointwise_mutual);
      [exact Marked|exact (hm_decl_context_pointwise_sym _ _ ContextRel)|intros []].
Qed.

(** ** Декларативный тип из сырого результата *)

(** Канонические кадры схем имеют пустые окружения, поэтому конечный
    список кадров вместе со статической программой имеет общую границу. *)
Local Lemma open_context_canonical_bound : forall names frames,
  exists n l, context_wf n l (RuleTranslationContext.translate_context
    (map (fun p => hm_decl_scheme_frame names (snd p) (fst p)) frames ++
      hm_context)).
Proof.
  intros names frames. induction frames as [|[s key] rest [n [l Tail]]].
  - exists 0, 0. apply RuleTranslationContext.translate_context_wf.
    apply hm_raw_program_wf.
  - destruct (TermBinders.open_context_term_bound Empty_set
      (Con (Terms.EVar key) (lift_runtime (encode_type names (scheme_body s)))))
      as [m [k Body]].
    exists (Nat.max n m), (Nat.max l k).
    constructor.
    + apply RuleTranslationContext.translate_closure_wf.
      split; [intros []|].
      apply RulePreparationDerive.close_many_wf.
      cbn [binding_fact RuleFormulas.clause_wf].
      eapply formula_term_wf_mono; [| |exact Body]; lia.
    + eapply PureFormulas.context_wf_mono; [| |exact Tail]; lia.
Qed.

(** Несортированный результат доказательства не мешает существованию
    типа. Для ремонта добавляется свежий символический порт: он читает
    результат, но не изменяет ни одного имени предоставленных схем. *)
Local Lemma open_context_ranked_typable :
  forall gamma keys represented E raw bound level height rank,
  hm_decl_context_representation Cantor.of_nat gamma keys represented ->
  scoped_term level raw ->
  ranked_uniform height rank bound level
    (marked_solution_context hm_open_eigen_leaf
      (marked_translate_context represented) ++
      marked_solution_context hm_open_eigen_leaf
        (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr E) (hm_names keys) raw)) ->
  exists T, open_context_repair_type raw = hm_open_eigen_encode_type T /\
    hm_has_type gamma E T.
Proof.
  intros gamma keys represented E raw bound level height rank Rep Scope D.
  set (ids := map fst (hm_observed_frames_support
    (open_context_frames gamma keys)) ++
    map (fun x => fst (Cantor.of_nat x)) (env_fv gamma)).
  set (slot := (open_ids_bound ids, level)).
  set (model := fun x =>
    if variable_eq_dec x slot then raw else hm_open_eigen_leaf x).
  assert (Model : scoped_instance model).
  { intros x. unfold model. destruct (variable_eq_dec x slot) as [->|Ne].
    - exact Scope.
    - apply hm_open_eigen_leaf_scoped. }
  assert (Fresh : forall x, In (fst x) ids -> x <> slot).
  { intros x H Eq. subst x.
    pose proof (open_ids_bound_member ids _ H). simpl in *. lia. }
  assert (Reads : forall x, In x (hm_observed_frames_support
    (open_context_frames gamma keys)) -> hm_open_eigen_leaf x = model x).
  { intros x X. unfold model. destruct (variable_eq_dec x slot); [|reflexivity].
    exfalso. eapply Fresh; [|eassumption].
    unfold ids. apply in_or_app. left. now apply in_map. }
  assert (Params : forall x, In x (env_fv gamma) ->
    model (Cantor.of_nat x) = hm_open_eigen_leaf (Cantor.of_nat x)).
  { intros x X. unfold model.
    destruct (variable_eq_dec (Cantor.of_nat x) slot); [|reflexivity].
    exfalso. eapply Fresh; [|eassumption].
    unfold ids. apply in_or_app. right. apply in_map_iff.
    exists x. auto. }
  assert (Read : Terms.subst_logical model (LVar slot) = raw).
  { change ((if variable_eq_dec slot slot then raw
      else hm_open_eigen_leaf slot) = raw).
    destruct (variable_eq_dec slot slot); congruence. }
  rewrite <- Read in D.
  destruct (open_context_ranked_repair gamma keys represented E (LVar slot)
    model bound level height rank Rep Model Reads Params ltac:(constructor) D)
    as [T [Code Typed]].
  rewrite Read in Code. now exists T.
Qed.

(** Общезначимый сырой результат уже свидетельствует о существовании
    декларативного типа. Сорт самого результата не является предпосылкой:
    исправление применяется только к типовым портам сертификата и не
    уточняет ни предоставленные схемы, ни выражение. *)
Theorem hm_open_context_raw_typable :
  forall local (env e t : runtime_term) rho gamma E keys level s,
  hm_open_context_representation rho env local gamma keys ->
  Terms.subst_logical rho e = encode_expr E ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  scoped_instance rho ->
  open_solution_valid
    (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment (RuleTranslation.translate_goal (typeof e env t)) rho ->
  exists T, open_context_repair_type (Terms.subst_logical rho t) =
    hm_open_eigen_encode_type T /\ hm_has_type gamma E T.
Proof.
  intros local env e t rho gamma E keys level s
    [Env [represented [Rep Rel]]] Expr Root Scoped Valid.
  destruct (ranked_wide_semantic_source Empty_set (local ++ hm_context)
    closed_environment level (typeof e env t) s rho Root Scoped Valid)
    as [bound [height [rank [_ D]]]].
  pose proof (RuleSearchBridge.rule_leaf_wf_translate _ _ _ _ _ _ Root)
    as [_ [_ [_ Goal]]].
  assert (Scope : scoped_term level (Terms.subst_logical rho t)).
  { apply subst_logical_scoped; [exact Scoped|].
    assert (WF : runtime_term_wf (next_id s) level t).
    { apply open_runtime_formula_wf_reverse.
       cbn [typeof RuleTranslation.translate_goal args3 goal_wf
         TermBinders.formula_term_wf Terms.term_fold]
        in Goal.
      tauto. }
    exact (proj2 WF). }
  cbn [typeof marked_translate_goal marked_solution_goal args3 solution_term]
    in D.
  rewrite !solution_term_runtime, Env, Expr in D.
  pose proof (open_context_program_pointwise rho local represented Rel)
    as ContextRel.
  assert (App : marked_solution_context rho
    (marked_translate_context (local ++ hm_context)) =
    marked_solution_context rho (marked_translate_context local) ++
    marked_solution_context rho (marked_translate_context hm_context)).
  { unfold marked_solution_context, marked_translate_context.
    now rewrite !map_app. }
  rewrite App in D.
  unfold marked_solution_context, marked_translate_context in ContextRel.
  rewrite !map_app in ContextRel.
  eapply open_context_ranked_typable; [exact Rep|exact Scope|].
  eapply (proj1 ranked_uniform_pointwise_mutual);
    [exact D|exact ContextRel|intros []].
Qed.

(** ** Общезначимость и декларативный экземпляр *)

(** Для произвольных трёх входных термов общезначимость единого экземпляра
    секвенции эквивалентна типизации декодированного выражения в
    предоставленном окружении. Синтаксис выражения не предпосылка:
    логическая переменная в исходном запросе может получить код выражения,
    использующего предоставленную схему. Представимость даёт подходящий
    мир без условий на хранилище и на неиспользуемые образы [rho].

    Схемы Γ и результат используют одну интерпретацию типовых листьев.
    Жёсткий лист может совпадать с лексическим ключом: декодирование читает
    только типовые порты, не меняя сам ключ. Общезначима вся решённая
    секвенция: её цель истинна при истинном переведённом контексте во
    всех моделях, мирах и допустимых семантических оценках. *)
Theorem hm_open_context_kripke_equivalence :
  forall local (env e t : runtime_term) rho gamma T keys,
  hm_open_context_representation rho env local gamma keys ->
  Terms.subst_logical rho t = hm_open_eigen_encode_type T ->
  (open_solution_valid
    (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment (RuleTranslation.translate_goal (typeof e env t))
    rho <-> exists E, Terms.subst_logical rho e = encode_expr E /\
      hm_has_type gamma E T).
Proof.
  intros local env e t rho gamma T keys Rep TypeEq.
  destruct Rep as [Env [represented [Rep Rel]]].
  pose proof (open_context_program_pointwise rho local represented Rel)
    as ContextRel.
  destruct Rep as [Unique [Len Represented]].
  destruct (open_context_canonical_bound Cantor.of_nat (combine gamma keys))
    as [n [l CanonicalWF]].
  rewrite <- Represented in CanonicalWF.
  pose proof (open_rectangle_solution_context_wf _ _ _ _
    hm_open_eigen_leaf_scoped CanonicalWF) as EigenWF.
  set (bound := open_rectangle_bound n l hm_open_eigen_leaf) in EigenWF.
  destruct (TermBinders.open_context_term_bound Empty_set
    (args3 (Terms.subst_logical rho e) (hm_names keys) (hm_open_eigen_encode_type T)))
    as [m [k GoalWF]].
  eapply (open_context_bounded_equivalence local env e t rho gamma T
    keys (Nat.max bound m) (Nat.max l k)); try eassumption.
  - split; [exact Env|]. exists represented. split; [|exact Rel].
    exact (conj Unique (conj Len Represented)).
  - rewrite <- erase_marked_translate_context, <- erase_solution_context.
    eapply lifting_context_rel_wf.
    + apply erase_marked_context_pointwise, hm_decl_context_pointwise_sym.
      exact ContextRel.
    + rewrite erase_solution_context, erase_marked_translate_context.
      eapply PureFormulas.context_wf_mono; [| |exact EigenWF]; lia.
  - cbn [typeof RuleTranslation.translate_goal solution_goal args3
      solution_term goal_wf].
    rewrite !solution_term_runtime, Env, TypeEq.
    eapply formula_term_wf_mono; [| |exact GoalWF]; lia.
Qed.

(** При представленном Γ сортированность экземпляра [t] вместе
    с общезначимостью экземпляра секвенции равносильна существованию
    декларативных [E] и [T], коды которых получаются из [e] и [t] той же
    подстановкой и для которых выполняется [hm_has_type gamma E T].
    Кодек различает логические и eigen-листья;
    декодирование типа не переименовывает ключи кадров. *)
Theorem hm_open_context_kripke_iff_declarative_instance :
  forall local (env e t : runtime_term) rho gamma keys,
  hm_open_context_representation rho env local gamma keys ->
  (hm_type_code (fun _ => True) (Terms.subst_logical rho t) /\
    open_solution_valid
      (RuleTranslationContext.translate_context (local ++ hm_context))
      closed_environment (RuleTranslation.translate_goal (typeof e env t)) rho
  <-> exists E T, Terms.subst_logical rho e = encode_expr E /\
    Terms.subst_logical rho t = hm_open_eigen_encode_type T /\ hm_has_type gamma E T).
Proof.
  intros local env e t rho gamma keys Rep. split.
  - intros [Sorted Valid].
    destruct (hm_open_eigen_decode_type _ Sorted) as [T TypeEq].
    destruct (proj1 (hm_open_context_kripke_equivalence local env e t rho
      gamma T keys Rep TypeEq) Valid) as [E [Expr Typed]].
    now exists E, T.
  - intros [E [T [Expr [TypeEq Typed]]]]. split.
    + rewrite TypeEq. apply hm_open_eigen_encode_sorted.
    + apply (proj2 (hm_open_context_kripke_equivalence local env e t rho
        gamma T keys Rep TypeEq)). now exists E.
Qed.
