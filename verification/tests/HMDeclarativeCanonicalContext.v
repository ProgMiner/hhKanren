From Stdlib Require Import List Lia.
From Stdlib Require Arith.Cantor.
Require Import Terms Unification.Unification Pure.PureFormulas Pure.PureSolution
  Rule.RuleTranslation Rule.Search.RuleSearchBridge
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Ranked.RuleReductionRankedKripke HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalGroundReflection HM.Positions.HMPositionsRawContext
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsWitness
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsInduction
  HM.Constraints.HMConstraintsModelInduction HM.Reconstruction.HMReconstructionRoot
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeSubstitution HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.HMDeclarativeContextPoly
  HM.Declarative.Soundness.HMDeclarativeSoundness
  HM.Declarative.Completeness.HMDeclarativeCompletenessCertificate
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRepair
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  HM.Declarative.HMDeclarativeTypeEncoding HM.Declarative.HMDeclarativeTypeCodec Store
  Streams Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Rule.Search.RuleSearch Rule.Search.RuleSearchSoundness
  Rule.Search.RuleSearchRepresentedSemantic
  HM.Program.HMProgramCompleteness
  HM.Declarative.HMDeclarativeContextRepresentation.
Require Import HM.Lexical.HMLexicalSuppliedFrames.
Module SG := RulePreparationSymbolicGeneralization.

(** * Канонические кадры из списка схем HM *)

(** Канонический кадр сначала закрывает переменные схемы и только затем
    интерпретирует её свободные типовые листья. Ключ факта не подставляется. *)
Definition hm_open_context_scheme_frame key s : RuleFormulas.closure :=
  let c := hm_decl_scheme_frame Cantor.of_nat key s in
  {| RuleFormulas.closure_binders := Empty_set;
     RuleFormulas.closure_clause := RulePreparationDerive.sigma_subst_clause
       hm_open_eigen_leaf (RuleFormulas.closure_clause c);
     RuleFormulas.closure_env := solution_environment hm_open_eigen_leaf
       closed_environment |}.

(** Каноническое окружение перечисляет кадры в порядке индексов HM. *)
Definition hm_open_context_canonical gamma keys : RuleFormulas.context :=
  map (fun p => hm_open_context_scheme_frame (snd p) (fst p))
    (combine gamma keys).

(** Подстановка в сырой фактный телескоп совпадает с подстановкой в
    помеченный перевод. У телескопа нет тел правил, меняющих метки. *)
Local Lemma open_context_fact_translation : forall B (d : RuleFormulas.clause B),
  hm_decl_fact B d -> forall mu,
  marked_translate_clause (RulePreparationDerive.sigma_subst_clause mu d) =
  marked_solution_clause mu (marked_translate_clause d).
Proof.
  intros B d F. induction F; intros mu; simpl; congruence.
Qed.

(** Помеченный канонический кадр есть решённый символический кадр. *)
Local Lemma open_context_frame_translation : forall key s,
  marked_translate_closure (hm_open_context_scheme_frame key s) =
  marked_solution_closure hm_open_eigen_leaf
    (marked_translate_closure (hm_decl_scheme_frame Cantor.of_nat key s)).
Proof.
  intros key s. unfold hm_open_context_scheme_frame, hm_decl_scheme_frame,
    marked_translate_closure, marked_solution_closure.
  cbn [RuleFormulas.closure_binders RuleFormulas.closure_clause
    RuleFormulas.closure_env marked_binders marked_body marked_env].
  f_equal. apply open_context_fact_translation.
  apply hm_decl_fact_close_many. constructor.
Qed.

(** Для фактного телескопа вычисление поддержки с тождественной
    подстановкой и пустыми значениями связанных имён перечисляет ровно
    его синтаксические свободные логические имена. *)
Local Lemma open_context_fact_support : forall B (d : RuleFormulas.clause B),
  hm_decl_fact B d -> forall (env : environment B),
  (forall b, env b = Cst 0) ->
  hm_fact_logical_support (marked_translate_clause d) =
  SG.symbolic_clause_support (fun x => LVar x) env d.
Proof.
  unfold SG.symbolic_clause_support.
  intros B d Fact. induction Fact; intros env Env; simpl.
  - unfold RuleSupport.term_support_by, term_logical_support.
    induction t; simpl; try reflexivity.
    + now rewrite Env.
    + now rewrite IHt1, IHt2.
  - apply IHFact. now intros [b|].
Qed.

(** Предоставленные канонические схемы не изменяются, когда решение
    фиксирует их свободные имена. Связанные переменные не требуется
    фиксировать: они уже закрыты кванторами каждой схемы. *)
Lemma hm_open_context_provided_representation :
  forall rho env gamma keys,
  NoDup keys -> length gamma = length keys ->
  Terms.subst_logical rho env = hm_names keys ->
  (forall x, In x (env_fv gamma) ->
    Terms.subst_logical rho (hm_open_eigen_leaf (Cantor.of_nat x)) =
      hm_open_eigen_leaf (Cantor.of_nat x)) ->
  hm_open_context_representation rho env
    (hm_open_context_canonical gamma keys) gamma keys.
Proof.
  intros rho env gamma keys Unique Length Env Fixed.
  split; [exact Env|].
  exists (map (fun p => hm_decl_scheme_frame Cantor.of_nat (snd p) (fst p))
    (combine gamma keys)).
  split; [exact (conj Unique (conj Length eq_refl))|].
  assert (Frame : forall s key, In (s, key) (combine gamma keys) ->
    marked_closure_pointwise
      (marked_solution_closure rho
        (marked_translate_closure (hm_open_context_scheme_frame key s)))
      (marked_solution_closure hm_open_eigen_leaf
        (marked_translate_closure (hm_decl_scheme_frame Cantor.of_nat key s)))).
  { intros s key Present.
    rewrite open_context_frame_translation.
    set (raw := hm_decl_scheme_frame Cantor.of_nat key s).
    set (d := marked_translate_clause (RuleFormulas.closure_clause raw)).
    assert (Fact := hm_layout_linear_is_fact _ _ _ _
      (hm_decl_represented_frame_linear Cantor.of_nat key s)).
    change (hm_lexical_fact_tree key closed_environment d) in Fact.
    assert (Body : marked_solution_clause rho (marked_solution_clause
        hm_open_eigen_leaf d) = marked_solution_clause hm_open_eigen_leaf d).
    { rewrite (proj2 marked_solution_formulas_compose).
      eapply (hm_fact_solution_clause_support _ _ _ _ Fact).
      assert (RawFact : hm_decl_fact Empty_set
        (RuleFormulas.closure_clause raw)).
      { unfold raw. apply hm_decl_fact_close_many. constructor. }
      intros x X.
      change (In x (hm_fact_logical_support
        (@marked_translate_clause Empty_set (RuleFormulas.closure_clause raw))))
        in X.
      rewrite (open_context_fact_support _ _ RawFact closed_environment
        ltac:(intros [])) in X.
      change (In x (SG.symbolic_clause_support (fun x => LVar x)
        (RuleFormulas.closure_env raw) (RuleFormulas.closure_clause raw))) in X.
      unfold raw in X.
      rewrite hm_decl_scheme_frame_support in X by apply Cantor.of_nat_inj.
      apply in_flat_map in X as [y [Y X]].
      simpl in X. destruct X as [<-|[]].
      apply Fixed. unfold env_fv. apply in_flat_map.
      exists s. split; [now apply in_combine_l in Present|exact Y]. }
    change (marked_closure_pointwise
      {| marked_binders := Empty_set;
         marked_body := marked_solution_clause rho
           (marked_solution_clause hm_open_eigen_leaf d);
         marked_env := solution_environment rho
           (solution_environment hm_open_eigen_leaf closed_environment) |}
      {| marked_binders := Empty_set;
         marked_body := marked_solution_clause hm_open_eigen_leaf d;
         marked_env := solution_environment hm_open_eigen_leaf
           closed_environment |}).
    rewrite Body. constructor. intros []. }
  unfold hm_open_context_canonical, marked_solution_context,
    marked_translate_context.
  rewrite !map_map.
  split; intros c Member; apply in_map_iff in Member as [[s key] [<- Present]].
  - exists (marked_solution_closure hm_open_eigen_leaf
      (marked_translate_closure (hm_decl_scheme_frame Cantor.of_nat key s))).
    split; [apply in_map_iff; exists (s, key); now split|now apply Frame].
  - exists (marked_solution_closure rho
      (marked_translate_closure (hm_open_context_scheme_frame key s))).
    split; [apply in_map_iff; exists (s, key); now split|now apply Frame].
Qed.

(** Решение свободных имён фактного телескопа оставляет его eigen-голову
    буквально неизменной. *)
Local Lemma open_context_supplied_binding : forall B
    (d : RuleFormulas.clause B) key mu,
  hm_supplied_binding key d ->
  hm_supplied_binding key (RulePreparationDerive.sigma_subst_clause mu d).
Proof.
  intros B d. induction d; intros key mu Shape; simpl in *;
    try contradiction.
  - destruct Shape as [-> [typ ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHd.
Qed.

(** Канонические схемы с жёсткими типовыми листьями дают предоставленные
    кадры в порядке ключей; требования свежести листьев нет. *)
Lemma hm_open_context_canonical_supplied_frames : forall gamma keys,
  NoDup keys -> length gamma = length keys ->
  hm_supplied_frames keys (hm_open_context_canonical gamma keys).
Proof.
  intros gamma keys Unique Length. apply hm_supplied_frames_of_stack.
  revert keys Unique Length.
  unfold hm_open_context_canonical.
  induction gamma as [|s rest IH]; intros [|key keys] Unique Length;
    simpl in *; try discriminate.
  - constructor.
  - inversion Unique as [|? ? Fresh Tail]; subst.
    constructor.
    + apply IH; [exact Tail|now injection Length].
    + exact Fresh.
    + apply open_context_supplied_binding, hm_supplied_binding_close_many.
      split; [reflexivity|eexists; reflexivity].
Qed.
