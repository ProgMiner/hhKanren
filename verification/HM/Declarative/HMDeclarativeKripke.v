From Stdlib Require Import List Lia.
From Stdlib Require Arith.Cantor.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Unification.Unification
  Pure.PureFormulas Pure.PureSolution
  Pure.PureGroundCoding
  Pure.Herbrand.PureHerbrandCompleteness
  Rule.RuleTranslation Rule.RuleTranslationContext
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
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeInstance
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeTypeCodec.
Require Export HM.Declarative.HMDeclarativeContextRepresentation.

Module SG := RulePreparationSymbolicGeneralization.

(** * Семантическая эквивалентность с предоставленным окружением

    В обратном направлении исправляются образы ограничений, а не
    программа или поиск. Оба сорта листьев сохраняются, чтобы одна
    интерпретация обслуживала тип результата и свободные имена схем Γ.
    Эквивалентность для атомарной цели используется и после раскрытия
    внешнего телескопа [forall]. *)

(** Код типа удовлетворяет контракту сертификата и различает два сорта
    одноимённых runtime-листьев. *)
Local Lemma open_context_eigen_cert_code :
  hm_decl_cert_type_code hm_open_eigen_encode_type.
Proof.
  constructor; try reflexivity. apply hm_open_eigen_encode_injective.
Qed.

(** Локальная проверка схемы: только связанные имена получают декодированные
    свидетели. Свободные имена трактуются одинаково во всех кадрах и типах. *)
Local Lemma open_context_factor_scheme : forall s result mu,
  Terms.instance mu (encode_type Cantor.of_nat (scheme_body s)) =
    hm_open_eigen_encode_type result ->
  (forall x, In x (scheme_fv s) ->
    mu (Cantor.of_nat x) = hm_open_eigen_leaf (Cantor.of_nat x)) ->
  HMDeclarativeSyntax.instance s result.
Proof.
  intros s result mu Equal Fixed.
  set (used := filter (fun x => existsb (Nat.eqb x) (scheme_bound s))
    (type_fv (scheme_body s))).
  destruct (hm_decl_finite_decoded_substitution hm_open_eigen_encode_type
    (fun x => mu (Cantor.of_nat x)) used) as [theta [Present _]].
  { intros x X. unfold used in X. apply filter_In in X as [InBody _].
    assert (Sorted : hm_type_code (fun _ => True) (mu (Cantor.of_nat x))).
    { eapply hm_type_code_instance_reflect with
        (t := encode_type Cantor.of_nat (scheme_body s)).
      - apply encode_type_sorted.
      - rewrite Equal. apply hm_open_eigen_encode_sorted.
      - apply encode_type_occurs; [apply hm_open_names_injective|exact InBody]. }
    destruct (hm_open_eigen_decode_type _ Sorted) as [T E].
    exists T. symmetry. exact E. }
  assert (Agree : forall x, In x (type_fv (scheme_body s)) ->
    mu (Cantor.of_nat x) =
      hm_open_eigen_encode_type
        (instantiate_type (scheme_bound s) theta (TVar x))).
  { intros x X. simpl.
    destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E.
    - assert (Member : In x used) by (unfold used; apply filter_In; auto).
      destruct (Present x Member) as [a [Lookup Code]]. now rewrite Lookup.
    - assert (Free : In x (scheme_fv s)).
      { apply scheme_fv_spec. split; [exact X|].
        intro B. apply hm_mem_spec in B. congruence. }
      exact (Fixed x Free). }
  assert (Code : forall t,
    (forall x, In x (type_fv t) ->
      mu (Cantor.of_nat x) =
        hm_open_eigen_encode_type
          (instantiate_type (scheme_bound s) theta (TVar x))) ->
    Terms.instance mu (encode_type Cantor.of_nat t) =
      hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t)).
  { induction t; intros A.
    - apply A. simpl. now left.
    - reflexivity.
    - reflexivity.
    - change (tarrow (Terms.instance mu (encode_type Cantor.of_nat t1))
          (Terms.instance mu (encode_type Cantor.of_nat t2)) =
        tarrow
          (hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t1))
          (hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t2))).
      rewrite IHt1, IHt2 by
        (intros x X; apply A; simpl; apply in_or_app; auto).
      reflexivity.
    - change (tpair (Terms.instance mu (encode_type Cantor.of_nat t1))
          (Terms.instance mu (encode_type Cantor.of_nat t2)) =
        tpair
          (hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t1))
          (hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t2))).
      rewrite IHt1, IHt2 by
        (intros x X; apply A; simpl; apply in_or_app; auto).
      reflexivity. }
  exists theta. unfold HMDeclarativeSyntax.instantiate.
  apply hm_open_eigen_encode_injective.
  rewrite <- (Code (scheme_body s) Agree). exact Equal.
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
    start level stop slots typ hm_open_names_injective Run)
    as [opened [OpenFree OpenType]].
  eapply open_context_factor_scheme with
    (mu := fun x => Terms.instance pi (opened x)).
  - now rewrite <- instance_compose, OpenType.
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
  open_context_repair_type (Terms.instance mu t) =
    Terms.instance (fun x => open_context_repair_type (mu x)) t.
Proof.
  intros t H. induction H; intros mu; try contradiction; try reflexivity.
  - change (tarrow (open_context_repair_type (Terms.instance mu a))
      (open_context_repair_type (Terms.instance mu b)) =
      tarrow (Terms.instance (fun x => open_context_repair_type (mu x)) a)
        (Terms.instance (fun x => open_context_repair_type (mu x)) b)).
    now rewrite IHhm_type_code1, IHhm_type_code2.
  - change (tpair (open_context_repair_type (Terms.instance mu a))
      (open_context_repair_type (Terms.instance mu b)) =
      tpair (Terms.instance (fun x => open_context_repair_type (mu x)) a)
        (Terms.instance (fun x => open_context_repair_type (mu x)) b)).
    now rewrite IHhm_type_code1, IHhm_type_code2.
Qed.

(** Исправленная модель удовлетворяет тем же уравнениям layout. *)
Local Lemma open_context_repair_model : forall work mu,
  hm_decl_layout_work_sorted work ->
  equations_model mu work ->
  equations_model (fun x => open_context_repair_type (mu x)) work.
Proof.
  intros work mu Sort Model. unfold hm_decl_layout_work_sorted in Sort.
  unfold equations_model in *.
  induction Sort as [|[a b] rest [A B] Sort IH];
    inversion Model as [|? ? Equal Tail]; subst; constructor.
  - simpl in *. rewrite <- (open_context_repair_instance a A mu),
      <- (open_context_repair_instance b B mu). now rewrite Equal.
  - now apply IH.
Qed.

(** Из фактического вывода извлекаются модель уравнений и сертификат.
    Свежие слоты выделяются после всех символических портов; старые
    наблюдения сохраняются до и после исправления модели. Список ключей
    не фигурирует ни в исправлении, ни в декодировании типа. *)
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
  set (names := Cantor.of_nat).
  set (mu := hm_open_eigen_leaf).
  set (frames := map (fun p => hm_cfact (snd p) (marked_translate_closure
    (hm_decl_scheme_frame names (snd p) (fst p)))) (combine gamma keys)).
  set (local := marked_solution_context mu (marked_translate_context represented)).
  set (target := encode_type names T).
  change (hm_decl_context_representation names gamma keys represented) in Rep.
  change (ranked_uniform height rank bound level
    (local ++ marked_solution_context mu (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr E) (hm_names keys)
      (Terms.instance mu target)))) in Derivation.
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
  assert (Linear : hm_layout_stack_linear frames).
  { unfold frames. apply hm_decl_represented_stack_linear. }
  assert (Scope : hm_layout_wellscoped frames (encode_expr E)).
  { eapply hm_observed_clean_layout_scope;
      [apply hm_open_eigen_leaf_scoped|exact Observed|exact Lexical|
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
    mu keys frames local (encode_expr E) target start out
    hm_open_eigen_leaf_scoped Observed Lexical Linear (encode_expr_ground E)
    TargetBound FrameBound Derivation Layout)
    as (table & _ & _ & _ & Same & _ & Model).
  set (raw := hm_constraint_extend table mu) in *.
  set (pi := fun x => open_context_repair_type (raw x)).
  assert (Pi : equations_model pi (hm_layout_work out)).
  { apply open_context_repair_model; [|exact Model].
    eapply hm_decl_layout_sorted; [exact Layout| |apply encode_type_sorted].
    unfold frames. apply hm_decl_represented_stack_sorted. }
  assert (EnvSame : forall x, In x (env_fv gamma) ->
    pi (names x) = mu (names x)).
  { intros x X. unfold pi. rewrite Same by now apply EnvBound.
    apply open_context_repair_fixed.
    exact (hm_open_eigen_encode_sorted (TVar x)). }
  assert (TypeSame : hm_open_eigen_encode_type T = Terms.instance pi target).
  { change (Terms.instance mu target = Terms.instance pi target).
    unfold pi. rewrite <- open_context_repair_instance
      by apply encode_type_sorted.
    rewrite (instance_same_below start _ _ target TargetBound Same).
    symmetry. apply open_context_repair_fixed, hm_open_eigen_encode_sorted. }
  assert (OwnerStack : hm_decl_cost_owner_stack hm_open_eigen_encode_type pi
    frames (map hm_cert_owner_scheme gamma)).
  { unfold frames. apply hm_decl_represented_owner_stack; [exact Length|].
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

(** * Семантический мост для предоставленного лексического контекста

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
  Terms.instance rho t = hm_open_eigen_encode_type T ->
  context_wf bound level
    (solution_context rho
      (RuleTranslationContext.translate_context (local ++ hm_context))) ->
  goal_wf bound level
    (solution_goal rho (RuleTranslation.translate_goal (typeof e env t))) ->
  (open_solution_valid
    (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment (RuleTranslation.translate_goal (typeof e env t))
    rho <-> exists E, Terms.instance rho e = encode_expr E /\
      hm_has_type gamma E T).
Proof.
  intros local env e t rho gamma T keys bound level
    [Env [represented [Rep Rel]]] TypeEq CtxWF GoalWF.
  pose proof (open_context_program_pointwise rho local represented Rel)
    as ContextRel.
  assert (MarkGoal :
    marked_solution_goal rho (marked_translate_goal (typeof e env t)) =
    MGAtom hm_typeof
      (args3 (Terms.instance rho e) (hm_names keys) (hm_open_eigen_encode_type T))).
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
      (MGAtom hm_typeof (args3 (Terms.instance rho e) (hm_names keys)
        (hm_open_eigen_encode_type T)))).
    { eapply (proj1 ranked_uniform_pointwise_mutual);
        [exact Marked|exact ContextRel|intros []]. }
    set (front := marked_solution_context hm_open_eigen_leaf
      (marked_translate_context represented)).
    assert (Canonical : ranked_uniform height rank bound level
      (front ++ marked_solution_context hm_open_eigen_leaf
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 (Terms.instance rho e) (hm_names keys)
        (hm_open_eigen_encode_type T)))).
    { unfold front, marked_solution_context, marked_translate_context in *.
      now rewrite !map_app in CanonicalFull. }
    assert (Ground : hm_ground_expression (Terms.instance rho e)).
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
      now rewrite Terms.instantiate_runtime in Syntactic. }
    destruct (encode_expr_ground_complete _ Ground) as [E Expr].
    exists E. split; [symmetry; exact Expr|].
    rewrite <- Expr in Canonical.
    eapply open_context_ranked_complete; [exact Rep|exact Canonical].
  - intros [E [Expr Typing]].
    assert (NamesWF : proof_term bound level (hm_names keys)).
    { cbn [typeof RuleTranslation.translate_goal solution_goal args3
        solution_term goal_wf formula_term_wf] in GoalWF.
      rewrite !solution_term_runtime, Env in GoalWF.
      apply open_runtime_formula_wf_reverse. tauto. }
    assert (TypeWF : proof_term bound level (hm_open_eigen_encode_type T)).
    { cbn [typeof RuleTranslation.translate_goal solution_goal args3
        solution_term goal_wf formula_term_wf] in GoalWF.
      rewrite !solution_term_runtime, TypeEq in GoalWF.
      apply open_runtime_formula_wf_reverse. tauto. }
    assert (CanonicalWF : context_wf bound level
      (erase_context (marked_solution_context hm_open_eigen_leaf
        (marked_translate_context (represented ++ hm_context))))).
    { eapply lifting_context_rel_wf.
      - now apply erase_marked_context_pointwise, ContextRel.
      - now rewrite erase_solution_context, erase_marked_translate_context. }
    destruct (hm_declarative_uniform_sound gamma E T Cantor.of_nat keys represented
      hm_open_eigen_leaf bound level Typing hm_open_names_injective Rep
      hm_open_eigen_leaf_scoped CanonicalWF NamesWF
      (proj1 (hm_decl_type_proof_term Cantor.of_nat hm_open_eigen_leaf
        T bound level) TypeWF))
      as [height [rank Marked]].
    apply ranked_open_valid with (n := bound) (level := level)
      (h := height) (rank := rank).
    rewrite MarkGoal, Expr.
    eapply (proj1 ranked_uniform_pointwise_mutual);
      [exact Marked|exact (hm_decl_context_pointwise_sym _ _ ContextRel)|intros []].
Qed.

(** Для синтаксического терма всегда можно выбрать границу и уровень,
    охватывающие все его свободные имена. *)
Local Lemma open_context_term_bound : forall B (t : term B),
  exists n l, formula_term_wf n l t.
Proof.
  intros B t. induction t as [x|x|x|c|a [n [l A]] b [m [k D]]].
  - exists (S (fst x)), (snd x). simpl. lia.
  - exists (S (fst x)), (snd x). simpl. lia.
  - exists 0, 0. exact I.
  - exists 0, 0. exact I.
  - exists (Nat.max n m), (Nat.max l k). simpl. split.
    + eapply formula_term_wf_mono; [| |exact A]; lia.
    + eapply formula_term_wf_mono; [| |exact D]; lia.
Qed.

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
  - destruct (open_context_term_bound Empty_set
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
  Terms.instance rho t = hm_open_eigen_encode_type T ->
  (open_solution_valid
    (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment (RuleTranslation.translate_goal (typeof e env t))
    rho <-> exists E, Terms.instance rho e = encode_expr E /\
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
  destruct (open_context_term_bound Empty_set
    (args3 (Terms.instance rho e) (hm_names keys) (hm_open_eigen_encode_type T)))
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

(** Сорт результата достаточен для декодирования. Оба сорта листьев
    получают различные имена, а выражение извлекается из общезначимости. *)
Theorem hm_open_context_kripke_iff_declarative_instance :
  forall local (env e t : runtime_term) rho gamma keys,
  hm_open_context_representation rho env local gamma keys ->
  (hm_type_code (fun _ => True) (Terms.instance rho t) /\
    open_solution_valid
      (RuleTranslationContext.translate_context (local ++ hm_context))
      closed_environment (RuleTranslation.translate_goal (typeof e env t)) rho
  <-> exists E T, Terms.instance rho e = encode_expr E /\
    Terms.instance rho t = hm_open_eigen_encode_type T /\ hm_has_type gamma E T).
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
