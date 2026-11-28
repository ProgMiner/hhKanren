From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.Unification
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsCanonical
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.HMDeclarativeContextPoly
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRelative
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.Preparation.RulePreparationSymbolicGeneralization.

Module SG := RulePreparationSymbolicGeneralization.

(** * Захваченные порты представленного Γ

    Применяем относительную принципиальность к кодам свободных имён
    окружения. Тем самым фиксируются данные, доступные правой части
    [let] извне, а не все типовые слоты её вывода. *)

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
      (args3 e (hm_names stack_names) (Terms.instance rho target))) ->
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
          model x = Terms.instance epsilon (pi x)).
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
