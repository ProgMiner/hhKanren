From Stdlib Require Import List Arith Lia.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationPrincipalSolution
  HM.Program.HMProgram
  HM.Constraints.HMConstraintsLocalPrincipal Pure.PureFormulas HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsModelInduction
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRepair
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  Rule.Reduction.Ranked.RuleReductionRankedUniform HM.Constraints.HMConstraintsWitness
  Rule.Search.Freshness.RuleSearchFreshness
  tests.HMDeclarativeCompletenessConstraintsPrincipal
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.HMDeclarativeContextPoly
  tests.HMDeclarativeCompletenessConstraintsRelative
  HM.Reconstruction.HMReconstructionConditionalPrincipalInputCombined
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface.
Require Import Substitution.SubstitutionCanonical.
Import ListNotations.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.

(** * Типовые ограничения для рангового вывода с буквальным кодированием *)

(** Из чистого рангового вывода извлекается совместная модель layout,
    даже если его свидетели не сортированы. Унификация из пустого
    хранилища даёт принципиальное решение, сортированное ниже выбранной
    границы; остаток каждой факторизации моделирует итоговое хранилище.
    Это результат только для типовых уравнений [W]: уравнение выражения
    и поглощение промежуточного входа [alpha] сюда не входят. *)
Theorem hm_decl_ranked_layout_empty_store_principal :
  forall source h r proof_bound level rho names frames local e target start out
    base,
  scoped_instance rho ->
  hm_observed_stack rho names frames local ->
  hm_lexical_stack names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  ids_below start target ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names names) (Terms.subst_logical rho target))) ->
  hm_layout_expr frames e target start level out ->
  hm_type_code (fun _ => False) target ->
  exists bound result sigma,
    base <= bound /\
    unify (hm_layout_work out)
      {| store := StoreImpl.empty; next_id := bound |} (Some result) /\
    scoped_instance sigma /\ equations_model sigma (hm_layout_work out) /\
    (forall x, fst x < bound -> hm_type_code (fun _ => False) (sigma x)) /\
    (forall model, scoped_instance model ->
      equations_model model (hm_layout_work out) ->
      exists residual, scoped_instance residual /\
        store_model residual (store result) /\
        forall x, fst x < bound ->
          model x = Terms.subst_logical residual (sigma x)).
Proof.
  intros source h r proof_bound level rho names frames local e target start out
    base Scoped Stack Lexical Linear Frames Ground TargetBound FrameBound
    Derivation Layout TargetSorted.
  destruct (hm_observed_canonical_layout_model source h r proof_bound level rho
    names frames local e target start out Scoped Stack Lexical Linear Ground
    TargetBound FrameBound Derivation Layout)
    as [table [_ [_ [ExtendedScoped [_ [_ Model]]]]]].
  eapply hm_decl_empty_store_sorted_principal.
  - eapply hm_decl_layout_sorted; eauto.
  - exists (hm_constraint_extend table rho). auto.
Qed.

(** Для любой совместной системы сортированных уравнений и любых конечных
    сортированных захваченных значений строится относительное
    принципиальное решение непосредственно из пустого хранилища.
    Другим моделям не навязывается сортировка вне захваченных портов. *)
Theorem hm_relative_empty_store_principal :
  forall work ports fixed,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  scoped_instance fixed -> equations_model fixed work ->
  (forall x, In x ports -> hm_type_code (fun _ => False) (fixed x)) ->
  exists bound pi,
    scoped_instance pi /\ equations_model pi work /\
    (forall x, In x ports -> fst x < bound /\ pi x = fixed x) /\
    (forall x, fst x < bound -> hm_type_code (fun _ => False) (pi x)) /\
    (forall model, scoped_instance model -> equations_model model work ->
      (forall x, In x ports -> model x = fixed x) ->
      exists epsilon, scoped_instance epsilon /\
        forall x, fst x < bound ->
          model x = Terms.subst_logical epsilon (pi x)).
Proof.
  intros work ports fixed Work Scoped Model FixedSorted.
  destruct (hm_relative_ports_bound ports) as [base Below].
  destruct (hm_decl_empty_store_sorted_principal work base Work
    ltac:(exists fixed; auto))
    as [bound [out [sigma [Above [_ [SigmaScoped [SigmaModel
      [SigmaSorted Principal]]]]]]]].
  assert (Old : forall x, In x ports -> fst x < bound).
  { intros x X. specialize (Below x X). lia. }
  assert (Factor : forall model, scoped_instance model ->
    equations_model model work -> exists delta, scoped_instance delta /\
      forall x, fst x < bound ->
        model x = Terms.subst_logical delta (sigma x)).
  { intros model S M. destruct (Principal model S M) as [d [D [_ F]]].
    exists d. auto. }
  destruct (hm_relative_equations_principal work ports sigma fixed bound
    SigmaScoped SigmaModel SigmaSorted Old Scoped Model FixedSorted Factor)
    as [pi [PiScoped [PiModel [PiSorted [PiFixed Relative]]]]].
  exists bound, pi. split; [exact PiScoped|]. split; [exact PiModel|].
  split.
  - intros x X. split; [now apply Old|now apply PiFixed].
  - split; assumption.
Qed.

(** Действительный ранговый вывод даёт совместную модель [W] и поэтому
    относительное принципиальное решение, фиксирующее старые захваченные
    порты исходной оценки. Модель и свежие свидетели извлекаются из вывода,
    а не постулируются как декларативное свидетельство. *)
Theorem hm_relative_ranked_layout_principal :
  forall source h r proof_bound level rho names frames local e target start out
    ports,
  scoped_instance rho ->
  hm_observed_stack rho names frames local ->
  hm_lexical_stack names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  ids_below start target ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names names) (Terms.subst_logical rho target))) ->
  hm_layout_expr frames e target start level out ->
  hm_type_code (fun _ => False) target ->
  (forall x, In x ports -> fst x < start) ->
  (forall x, In x ports -> hm_type_code (fun _ => False) (rho x)) ->
  exists bound pi,
    scoped_instance pi /\ equations_model pi (hm_layout_work out) /\
    (forall x, In x ports -> fst x < bound /\ pi x = rho x) /\
    (forall x, fst x < bound -> hm_type_code (fun _ => False) (pi x)) /\
    (forall model, scoped_instance model ->
      equations_model model (hm_layout_work out) ->
      (forall x, In x ports -> model x = rho x) ->
      exists epsilon, scoped_instance epsilon /\
        forall x, fst x < bound ->
          model x = Terms.subst_logical epsilon (pi x)).
Proof.
  intros source h r proof_bound level rho names frames local e target start out
    ports Scoped Stack Lexical Linear Frames Ground TargetBound FrameBound
    Derivation Layout TargetSorted Old Sorted.
  destruct (hm_observed_canonical_layout_model source h r proof_bound level rho
    names frames local e target start out Scoped Stack Lexical Linear Ground
    TargetBound FrameBound Derivation Layout)
    as [table [_ [_ [ExtendedScoped [Same [_ Model]]]]]].
  assert (Agree : forall x, In x ports ->
    hm_constraint_extend table rho x = rho x).
  { intros x X. apply Same, Old, X. }
  assert (Work : Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) (hm_layout_work out)).
  { eapply hm_decl_layout_sorted; eauto. }
  destruct (hm_relative_empty_store_principal (hm_layout_work out) ports
    (hm_constraint_extend table rho) Work ExtendedScoped Model
    ltac:(intros x X; rewrite (Agree x X); now apply Sorted))
    as [bound [pi [S [P [Ports [Types Relative]]]]]].
  exists bound, pi. split; [exact S|]. split; [exact P|].
  split.
  - intros x X. destruct (Ports x X) as [B E].
    split; [exact B|]. now rewrite E, Agree.
  - split; [exact Types|].
    intros model MScoped MModel Matches.
    apply Relative; auto. intros x X. rewrite Agree by exact X.
    now apply Matches.
Qed.

(** Порты — исходные коды свободных имён схем; связанные имена схем не
    включаются. Образы портов могут быть произвольными термами FOHH. *)
Definition hm_decl_context_ports (names : nat -> variable) (g : hm_env) :=
  map names (env_fv g).

(** Символическая поддержка представленного контекста совпадает буквально
    с конкатенацией поддержек образов этих портов, без предположения о
    переименовании или сортированности оценки. *)
Theorem hm_decl_context_ports_support :
  forall names g keys ctx rho,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  SG.symbolic_context_support rho ctx =
    hm_relative_support rho (hm_decl_context_ports names g).
Proof.
  intros names g keys ctx rho Inject Rep.
  rewrite (hm_decl_context_support_images names rho g keys ctx Inject Rep).
  unfold hm_relative_support, hm_decl_context_ports.
  induction (env_fv g) as [|x xs IH]; simpl; [reflexivity|].
  now rewrite IH.
Qed.

(** Совпадение оценок на кодах свободных имён сохраняет полную поддержку
    полиморфного контекста, в том числе при составных образах типов. *)
Lemma hm_decl_context_ports_preserve_support :
  forall names g keys ctx rho sigma,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  (forall x, In x (env_fv g) -> sigma (names x) = rho (names x)) ->
  SG.symbolic_context_support sigma ctx =
    SG.symbolic_context_support rho ctx.
Proof.
  intros names g keys ctx rho sigma Inject Rep Agree.
  rewrite (hm_decl_context_support_images names sigma g keys ctx Inject Rep).
  rewrite (hm_decl_context_support_images names rho g keys ctx Inject Rep).
  generalize (env_fv g) Agree. clear Agree g Rep Inject.
  intros xs A. induction xs as [|x xs IH]; simpl; [reflexivity|].
  rewrite A by now left. f_equal. apply IH. intros y Y. apply A. now right.
Qed.

(** Относительная принципиальность фактического layout фиксирует все
    свободные порты представленного Γ и сохраняет его символическую
    поддержку. Условие на образы портов допускает произвольные сортированные
    составные типы, а не только переменные или переименования. *)
Theorem hm_decl_context_ranked_relative_principal :
  forall names g keys ctx source h r proof_bound level rho
    stack_names frames local e target start out,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  scoped_instance rho ->
  hm_observed_stack rho stack_names frames local ->
  hm_lexical_stack stack_names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  ids_below start target ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names stack_names) (Terms.subst_logical rho target))) ->
  hm_layout_expr frames e target start level out ->
  hm_type_code (fun _ => False) target ->
  (forall x, In x (env_fv g) -> fst (names x) < start) ->
  (forall x, In x (env_fv g) ->
    hm_type_code (fun _ => False) (rho (names x))) ->
  exists bound pi,
    scoped_instance pi /\ equations_model pi (hm_layout_work out) /\
    (forall x, In x (env_fv g) ->
      fst (names x) < bound /\ pi (names x) = rho (names x)) /\
    SG.symbolic_context_support pi ctx = SG.symbolic_context_support rho ctx /\
    (forall x, fst x < bound -> hm_type_code (fun _ => False) (pi x)) /\
    (forall model, scoped_instance model ->
      equations_model model (hm_layout_work out) ->
      (forall x, In x (env_fv g) -> model (names x) = rho (names x)) ->
      exists epsilon, scoped_instance epsilon /\
        forall x, fst x < bound ->
          model x = Terms.subst_logical epsilon (pi x)).
Proof.
  intros names g keys ctx source h r proof_bound level rho stack_names frames
    local e target start out Inject Rep Scoped Stack Lexical Linear Frames Ground
    TargetBound FrameBound Derivation Layout TargetSorted Old Sorted.
  destruct (hm_relative_ranked_layout_principal source h r proof_bound level
    rho stack_names frames local e target start out (hm_decl_context_ports names g)
    Scoped Stack Lexical Linear Frames Ground TargetBound FrameBound Derivation
    Layout TargetSorted) as [bound [pi [PScoped [PModel [Ports [Types Relative]]]]]].
  - intros v V. unfold hm_decl_context_ports in V.
    apply in_map_iff in V as [x [<- X]]. now apply Old.
  - intros v V. unfold hm_decl_context_ports in V.
    apply in_map_iff in V as [x [<- X]]. now apply Sorted.
  - exists bound, pi. split; [exact PScoped|]. split; [exact PModel|].
    assert (Port : forall x, In x (env_fv g) ->
      fst (names x) < bound /\ pi (names x) = rho (names x)).
    { intros x X. apply Ports. unfold hm_decl_context_ports. now apply in_map. }
    split; [exact Port|]. split.
    + eapply hm_decl_context_ports_preserve_support; eauto.
      intros x X. now apply (proj2 (Port x X)).
    + split; [exact Types|].
      intros model S M Agree. apply Relative; auto.
      intros v V. unfold hm_decl_context_ports in V.
      apply in_map_iff in V as [x [<- X]]. now apply Agree.
Qed.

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
      (args3 e (hm_names names) (Terms.subst_logical rho target))) ->
  hm_layout_expr frames e target start level out ->
  hm_type_code (fun _ => False) target ->
  Forall (ids_below start) observations ->
  Forall (hm_type_code (fun _ => False)) observations ->
  Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.subst_logical rho t)) observations ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    equations_model sigma ((e, e) :: hm_layout_work out) /\
    (forall t, In t observations ->
      Terms.subst_logical sigma t = Terms.subst_logical rho t).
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
      (Terms.subst_logical (hm_constraint_extend table rho) t)) observations).
  { apply Forall_forall. intros t InObs.
    apply Forall_forall with (x := t) in ObsBound as Below; [|exact InObs].
    apply Forall_forall with (x := t) in ObsImages as Sorted; [|exact InObs].
    rewrite (subst_logical_same_below start _ _ t Below Same). exact Sorted. }
  destruct (hm_decl_layout_repair_ground_model frames e target start level out
    e e (hm_constraint_extend table rho) observations Layout Frames TargetSorted
    Ground (hm_ground_expression_instance e Ground _) ObsSorted Images
    Model ExtendedScoped) as [sigma [S [Sorted [_ [Equations Preserved]]]]].
  exists sigma. split; [exact S|]. split; [exact Sorted|].
  split; [exact Equations|].
  intros t InObs. rewrite (Preserved t InObs).
  apply subst_logical_same_below with (n := start); [|exact Same].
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
      (args3 e (hm_names names) (Terms.subst_logical rho target))) ->
  hm_layout_expr frames e target start level out ->
  hm_type_code (fun _ => False) target ->
  Forall (ids_below start) observations ->
  Forall (hm_type_code (fun _ => False)) observations ->
  Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.subst_logical rho t)) observations ->
  exists pi sigma residual,
    scoped_instance pi /\ scoped_instance sigma /\ scoped_instance residual /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    equations_model pi (hm_layout_work out) /\
    equations_model sigma ((e, e) :: hm_layout_work out) /\
    SI.symbolic_factor (old + n) sigma pi residual /\
    (forall t, In t observations ->
      Terms.subst_logical sigma t = Terms.subst_logical rho t).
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
