From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.Unification
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsObservation HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsModelInduction
  HM.Reconstruction.HMReconstructionConditionalPrincipalInputCombined
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.Preparation.RulePreparationSymbolicInterface.

Module SI := RulePreparationSymbolicInterface.

(** * Извлечение сортированной модели непосредственно из чистого вывода

    При извлечении модели не используется канонический вход [alpha]:
    сначала берутся фактические свидетели рангового вывода, затем их
    образы исправляются с сохранением наблюдений. Исправленная модель
    не обязана быть принципиальной. Для тождественного входа отдельно
    доказывается её факторизация через принципиальное решение. *)

(** Старые наблюдаемые типовые порты сохраняются буквально. Свежие слоты
    layout назначаются существующей теоремой извлечения, затем сортирующее
    преобразование устраняет несортированные свидетельства и сохраняет
    выбранный ground-образ выражения. *)
Theorem hm_decl_observed_ranked_sorted_model :
  forall source h r bound level rho names frames local e target start out
    observations,
  scoped_instance rho ->
  hm_observed_stack rho names frames local ->
  hm_lexical_stack names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  ids_below start target ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  ranked_uniform h r bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names names) (Terms.instance rho target))) ->
  hm_layout_expr frames e target start level out ->
  hm_type_code (fun _ => False) target ->
  Forall (ids_below start) observations ->
  Forall (hm_type_code (fun _ => False)) observations ->
  Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.instance rho t)) observations ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    equations_model sigma ((e, e) :: hm_layout_work out) /\
    (forall t, In t observations ->
      Terms.instance sigma t = Terms.instance rho t).
Proof.
  intros source h r bound level rho names frames local e target start out
    observations Scoped Stack Lexical Linear Frames Ground TargetBound
    FrameBound Derivation Layout TargetSorted ObsBound ObsSorted ObsImages.
  destruct (hm_observed_canonical_layout_model source h r bound level rho names
    frames local e target start out Scoped Stack Lexical Linear Ground
    TargetBound FrameBound Derivation Layout)
    as [table [_ [_ [ExtendedScoped [Same [_ Model]]]]]].
  assert (Images : Forall (fun t =>
    hm_type_code (fun _ => False)
      (Terms.instance (hm_constraint_extend table rho) t)) observations).
  { apply Forall_forall. intros t InObs.
    apply Forall_forall with (x := t) in ObsBound as Below; [|exact InObs].
    apply Forall_forall with (x := t) in ObsImages as Sorted; [|exact InObs].
    rewrite (instance_same_below start _ _ t Below Same). exact Sorted. }
  destruct (hm_decl_layout_repair_ground_model frames e target start level out
    e e (hm_constraint_extend table rho) observations Layout Frames TargetSorted
    Ground (hm_ground_expression_instance e Ground _) ObsSorted Images
    Model ExtendedScoped) as [sigma [S [Sorted [_ [Equations Preserved]]]]].
  exists sigma. split; [exact S|]. split; [exact Sorted|].
  split; [exact Equations|].
  intros t InObs. rewrite (Preserved t InObs).
  apply instance_same_below with (n := start); [|exact Same].
  now apply Forall_forall with (x := t) in ObsBound.
Qed.

(** Для тождественного начального входа принципиальность существующей
    empty-store конструкции применима к исправленной сортированной модели:
    её факторизация через [pi] выводится, а не предполагается. Это не
    утверждение о произвольном промежуточном каноническом входе. *)
Theorem hm_decl_identity_input_sorted_principal_model :
  forall source h r bound level rho old n names frames local e target start out
    observations,
  old + n <= start ->
  scoped_instance rho ->
  hm_observed_stack rho names frames local ->
  hm_lexical_stack names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  ids_below start e ->
  ids_below start target ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  ranked_uniform h r bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names names) (Terms.instance rho target))) ->
  hm_layout_expr frames e target start level out ->
  hm_type_code (fun _ => False) target ->
  Forall (ids_below start) observations ->
  Forall (hm_type_code (fun _ => False)) observations ->
  Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.instance rho t)) observations ->
  exists pi sigma residual,
    scoped_instance pi /\ scoped_instance sigma /\ scoped_instance residual /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    equations_model pi (hm_layout_work out) /\
    equations_model sigma ((e, e) :: hm_layout_work out) /\
    SI.symbolic_factor (old + n) sigma pi residual /\
    (forall t, In t observations ->
      Terms.instance sigma t = Terms.instance rho t).
Proof.
  intros source h r bound level rho old n names frames local e target start out
    observations Start Scoped Stack Lexical Linear Frames Ground ExprBound
    TargetBound FrameBound Derivation Layout TargetSorted ObsBound ObsSorted
    ObsImages.
  destruct (hm_decl_observed_ranked_sorted_model source h r bound level rho
    names frames local e target start out observations Scoped Stack Lexical
    Linear Frames Ground TargetBound FrameBound Derivation Layout TargetSorted
    ObsBound ObsSorted ObsImages)
    as [sigma [SigmaScoped [SigmaSorted [SigmaModel Same]]]].
  assert (AbsRho : guided_absorbs rho symbolic_identity).
  { intros x. reflexivity. }
  destruct (hm_application_principal_ground_image_empty_store
    source h r bound level rho symbolic_identity old n names frames local
    e e target start out Start (symbolic_identity_canonical_shape old) AbsRho
    Scoped Stack Lexical Linear Ground (hm_ground_expression_instance e Ground rho)
    ExprBound TargetBound FrameBound Derivation Layout)
    as [pi [delta [PiScoped [_ [_ [_ [_ [PiModel Principal]]]]]]]].
  assert (AbsSigma : guided_absorbs sigma symbolic_identity).
  { intros x. reflexivity. }
  destruct (Principal sigma SigmaScoped AbsSigma SigmaModel)
    as [residual [ResidualScoped Factor]].
  exists pi, sigma, residual.
  split; [exact PiScoped|].
  split; [exact SigmaScoped|].
  split; [exact ResidualScoped|].
  split; [exact SigmaSorted|].
  split; [exact PiModel|].
  split; [exact SigmaModel|].
  split; [exact Factor|exact Same].
Qed.
