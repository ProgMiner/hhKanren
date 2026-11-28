From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.Unification
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsModelInduction
  HM.Constraints.HMConstraintsComposition
  HM.Reconstruction.HMReconstructionCost HM.Reconstruction.HMReconstructionRoot
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.HMDeclarativeContextPoly
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsContext
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRelative
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeReindex
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import HM.Declarative.Completeness.HMDeclarativeCompletenessNormalization.
Require Rule.Preparation.RulePreparationSymbolicGeneralization.

Module SG := RulePreparationSymbolicGeneralization.

(** * Общая сортированная модель для нормализации вывода *)

(** Защищаются исходные свободные имена Γ и целевого типа. Дубликаты не
    меняют смысла фиксации и не требуют отдельной нормализации списка. *)
Definition hm_decl_normalization_ports names g target : list variable :=
  map names (env_fv g ++ type_fv target).

(** Реконструкция из уже согласованного целевого стека не увеличивает
    ранг и сохраняет сорт всех слотов данного layout. Корректность
    контекста и соответствие кадров предъявлены структурно, а не как
    предположение о существовании целевого вывода.

    Сорт слотов здесь является свойством модели layout; обычный предикат
    [ranked_uniform] не хранит отдельной аннотации сорта каждого свидетеля
    внутри построенного дерева. *)
Theorem hm_decl_sorted_model_ranked_reconstruction :
  forall rho pi names frames source_local target_local value typ
    start level out source_type height rank source_bound target_bound,
  scoped_instance pi ->
  hm_constraint_stack pi names frames target_local ->
  hm_lexical_stack names target_local ->
  hm_layout_stack_linear frames ->
  hm_cost_source_stack names frames source_local ->
  hm_ground_expression value ->
  hm_layout_expr frames value typ start level out ->
  equations_model pi (hm_layout_work out) ->
  (forall x, In x (hm_layout_slots out) ->
    hm_type_code (fun _ => False) (pi x)) ->
  context_wf target_bound level
    (erase_context
      (target_local ++ marked_solution_context pi
        (marked_translate_context hm_context))) ->
  proof_term target_bound level (hm_names names) ->
  proof_term target_bound level (Terms.instance pi typ) ->
  (forall x, In x (hm_layout_slots out) ->
    proof_term target_bound (snd x) (pi x)) ->
  ranked_uniform height rank source_bound level
    (source_local ++ marked_solution_context rho
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 value (hm_names names) source_type)) ->
  exists h r, r <= rank /\
    ranked_uniform h r target_bound level
      (target_local ++ marked_solution_context pi
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 value (hm_names names) (Terms.instance pi typ))) /\
    (forall x, In x (hm_layout_slots out) ->
      hm_type_code (fun _ => False) (pi x)).
Proof.
  intros rho pi names frames source_local target_local value typ start level out
    source_type height rank source_bound target_bound Scoped Stack Lexical Linear
    SourceStack Ground Layout Model Sorted ContextWF NamesWF TypeWF Slots Source.
  destruct (hm_root_cost_reconstruction rho pi names frames source_local
    target_local value typ start level out source_type height rank source_bound
    target_bound Scoped Stack Lexical Linear SourceStack Ground Layout Model
    ContextWF NamesWF TypeWF Slots Source) as [h [r [Rank Proof]]].
  exists h, r. auto.
Qed.

(** Из исходного чистого вывода извлекается одна scoped-модель всей
    конечной системы layout. Затем строится относительное принципиальное
    решение, которое фиксирует Γ и целевой тип и сортирует образы всех
    слотов layout. Свидетели исходного вывода могут быть несортированными.

    Это теорема о модели, не о синтезе нормализованного вывода: переход к
    фактическому целевому стеку и его корректности не скрыт в утверждении. *)
Theorem hm_decl_ranked_normalization_model :
  forall names g keys ctx target source h r proof_bound level stack_names
    frames local e start out,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  hm_observed_stack symbolic_identity stack_names frames local ->
  hm_lexical_stack stack_names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  ids_below start (encode_type names target) ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  (forall x, In x (env_fv g ++ type_fv target) -> fst (names x) < start) ->
  ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names stack_names) (encode_type names target))) ->
  hm_layout_expr frames e (encode_type names target) start level out ->
  exists bound pi,
    scoped_instance pi /\ equations_model pi (hm_layout_work out) /\
    (forall x, In x (env_fv g ++ type_fv target) ->
      fst (names x) < bound /\ pi (names x) = LVar (names x)) /\
    Terms.instance pi (encode_type names target) = encode_type names target /\
    SG.symbolic_context_support pi ctx =
      SG.symbolic_context_support symbolic_identity ctx /\
    (forall x, In x (hm_layout_slots out) ->
      fst x < bound /\ hm_type_code (fun _ => False) (pi x)) /\
    (forall model, scoped_instance model ->
      equations_model model (hm_layout_work out) ->
      (forall x, In x (env_fv g ++ type_fv target) ->
        model (names x) = LVar (names x)) ->
      exists delta, scoped_instance delta /\
        forall x, fst x < bound ->
          model x = Terms.instance delta (pi x)).
Proof.
  intros names g keys ctx target source h r proof_bound level stack_names
    frames local e start out Inject Rep Observed Lexical Linear Frames Ground
    TargetBound FrameBound PortBound Derivation Layout.
  assert (D : ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names stack_names)
        (Terms.instance symbolic_identity (encode_type names target))))).
  { rewrite instance_identity. exact Derivation. }
  destruct (hm_observed_canonical_layout_model source h r proof_bound level
    symbolic_identity stack_names frames local e (encode_type names target)
    start out symbolic_identity_scoped Observed Lexical Linear Ground TargetBound
    FrameBound D Layout)
    as [table [_ [_ [FixedScoped [Same [_ FixedModel]]]]]].
  set (fixed := hm_constraint_extend table symbolic_identity).
  set (ports := hm_decl_normalization_ports names g target).
  assert (PortOld : forall x, In x ports -> fst x < start).
  { intros v V. unfold ports, hm_decl_normalization_ports in V.
    apply in_map_iff in V as [x [<- X]]. now apply PortBound. }
  assert (FixedPort : forall v, In v ports -> fixed v = LVar v).
  { intros v V. unfold fixed. rewrite Same by now apply PortOld. reflexivity. }
  assert (Work : Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) (hm_layout_work out)).
  { eapply hm_decl_layout_sorted; [exact Layout|exact Frames|].
    apply encode_type_sorted. }
  destruct (hm_relative_ports_bound (hm_layout_slots out)) as [base SlotsBound].
  destruct (hm_decl_relative_empty_above (hm_layout_work out) ports fixed base
    Work FixedScoped FixedModel
    ltac:(intros x X; rewrite (FixedPort x X); constructor))
    as [bound [pi [Above [PiScoped [PiModel [Ports [Types Relative]]]]]]].
  assert (Names : forall x, In x (env_fv g ++ type_fv target) ->
    fst (names x) < bound /\ pi (names x) = LVar (names x)).
  { intros x X. assert (V : In (names x) ports).
    { unfold ports, hm_decl_normalization_ports. now apply in_map. }
    destruct (Ports _ V) as [Below Equal].
    rewrite Equal, (FixedPort _ V). auto. }
  exists bound, pi. split; [exact PiScoped|]. split; [exact PiModel|].
  split; [exact Names|]. split.
  - apply hm_decl_normalization_type_fixed. intros x X.
    apply (proj2 (Names x ltac:(apply in_or_app; now right))).
  - split.
    + eapply hm_decl_context_ports_preserve_support; [exact Inject|exact Rep|].
      intros x X. change (pi (names x) = LVar (names x)).
      apply (proj2 (Names x ltac:(apply in_or_app; now left))).
    + split.
      * intros x X. assert (Below : fst x < bound).
        { specialize (SlotsBound x X). lia. }
        split; [exact Below|now apply Types].
      * intros model S M Agree. apply Relative; auto.
        intros v V. unfold ports, hm_decl_normalization_ports in V.
        apply in_map_iff in V as [x [<- X]].
        rewrite (FixedPort _ ltac:(unfold ports, hm_decl_normalization_ports;
          apply in_map; exact X)).
        now apply Agree.
Qed.
