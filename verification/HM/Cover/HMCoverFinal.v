From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Positions.HMPositionsFamily
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalTelescope
  HM.Constraints.HMConstraintsLocalPrincipal
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsInduction
  HM.Cover.HMCover HM.Cover.HMCoverFinalRoot
  HM.Cover.HMCoverFinalBounds HM.Cover.Paired.HMCoverPairedInduction
  HM.Cover.HMCoverGroundBridge
  HM.Cover.HMCoverPrefix
  Pure.Uniform.PureUniformStructural
  Unification.Unification Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.RuleTranslationContext
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.
Module SU := RuleReductionSyntacticUniformReduction.
Module RB := RuleTranslationContext.

(** * Корневое покрытие продолжения [let]

    Реконструкция фиксирует решение [pi] и остаток [delta] для запроса
    правой части до выбора поздней подстановки ответа [mu] и её
    доинстанцирования [gamma]. Для каждой совместимой пары [mu], [gamma]
    вычисляем производную из этой [mu]. В данном переносимом выводе
    все использования исходного закона обращаются к одной и той же
    производной, каждое со своим вектором свидетелей. Парная индукция
    переносит эти замены через вложенные лексические кадры. *)

(** Двойная подстановка в общий старый контекст сравнивается с [rho]
    по исходной сырой границе. Связанные окружения сопоставляются
    поточечно; равенство функций и зависимая инъективность не нужны. *)
Lemma hm_cover_double_context_scoped_agree :
    forall raw n level rho mu beta,
    context_wf n level (erase_context raw) ->
    SU.scoped_agree n level rho (fun x => subst_logical beta (mu x)) ->
    marked_context_pointwise (marked_solution_context rho raw)
      (marked_solution_context beta (marked_solution_context mu raw)).
Proof.
  intros raw n level rho mu beta WF Agree.
  assert (Rel : forall c, In c raw ->
    marked_closure_pointwise (marked_solution_closure rho c)
      (marked_solution_closure beta (marked_solution_closure mu c))).
  { intros [C body e] Used.
    assert (CW : closure_wf n level
      (erase_closure {| marked_binders := C; marked_body := body; marked_env := e |})).
    { apply Forall_forall with (x := erase_closure
        {| marked_binders := C; marked_body := body; marked_env := e |}) in WF;
        [exact WF|]. now apply erase_context_member_forward. }
    unfold closure_wf, erase_closure in CW. cbn in CW. destruct CW as [EW BW].
    unfold marked_solution_closure. cbn.
    rewrite (proj2 marked_solution_formulas_compose).
    rewrite <- (proj2 marked_solution_formulas_scoped_agree C body n level rho
      (fun x => subst_logical beta (mu x)) BW Agree).
    constructor. intros x. unfold solution_environment.
    rewrite subst_logical_compose. eapply SU.instance_scoped_agree; eauto. }
  unfold marked_solution_context. rewrite map_map.
  split; intros c Used; apply in_map_iff in Used;
    destruct Used as [original [<- Member]].
  - exists (marked_solution_closure beta (marked_solution_closure mu original)).
    split; [apply in_map_iff; eauto|now apply Rel].
  - exists (marked_solution_closure rho original).
    split; [now apply in_map|now apply Rel].
Qed.

(** Условное корневое покрытие продолжения [let]: исходный локальный
    закон заменяется буквальной [symbolic_derived] из результата
    [symbolic_prepare] и решения [mu]. Продолжение переносится
    составной подстановкой [beta]. Производная вычисляется по указанным
    подготовке и [mu], а не выбирается по сходству голов. На трассе роль [mu]
    играет нормальная подстановка ответа; здесь наблюдение ответа
    не является предпосылкой.
    Ранги реконструированного запроса и перенесённого продолжения строго
    ниже [S (Nat.max rq rk)]: для запроса это предпосылка, для
    продолжения — заключение. Модельность и
    принципиальность расширенной системы, свежесть, корректность
    контекста и исходные ранговые выводы остаются предпосылками. *)
Theorem hm_cover_let_ranked_continuation_final :
    forall B (env : environment (hm_cover_let_binders B)) ctx locals
      old level alpha rho sigma delta names frames source_local
      value slot raw_type start layout bound hq hk rq rk
      vs a' d' matching s,
    ctx = locals ++ hm_context ->
    hm_family_origin_stack names locals ->
    RF.context_wf old level ctx ->
    RF.context_wf (fst slot) level ctx ->
    environment_wf old level env ->
    RF.goal_wf old level
      (RF.GRule (@hm_cover_let_query B) 1 (@hm_cover_let_premise B)
        (@hm_cover_let_binding B) (@hm_cover_let_continuation B)) ->
    symbolic_canonical_shape old alpha ->
    symbolic_canonical_shape (fst slot) alpha ->
    old = S (fst slot) -> snd slot = level ->
    alpha slot = LVar slot ->
    (forall x, fst x < fst slot -> ~ occurs slot (alpha x)) ->
    (exists key, env (Some None) = EVar key /\ ~ In key names) ->
    ids_below (fst slot) (apply_bound_env env v5) ->
    subst_logical rho (apply_bound_env env v5) = value ->
    subst_logical alpha (apply_bound_env env v3) = hm_names names ->
    raw_type = LVar slot -> apply_bound_env env v0 = LVar slot ->
    hm_ground_expression value ->
    source_local =
      marked_solution_context rho (marked_translate_context locals) ->
    hm_constraint_stack rho names frames source_local ->
    hm_lexical_stack names source_local ->
    (forall key c, In (hm_cfact key c) frames ->
      hm_layout_linear_fact key (marked_env c) (marked_body c)) ->
    hm_layout_expr frames value raw_type start level layout ->
    old + 1 <= start ->
    ~ In slot (hm_observed_frames_support frames) ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    store s = StoreImpl.empty ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    old <= bound ->
    scoped_instance rho -> guided_absorbs rho alpha ->
    scoped_instance sigma -> scoped_instance delta ->
    let pi := fun x => subst_logical sigma (alpha x) in
    guided_absorbs pi alpha ->
    SI.symbolic_factor (old + 1) rho pi delta ->
    equations_model pi ((apply_bound_env env v5, value) :: hm_layout_work layout) ->
    (forall model, scoped_instance model -> store_model model (store s) ->
      guided_absorbs model alpha ->
      equations_model model ((apply_bound_env env v5, value) :: hm_layout_work layout) ->
      exists residual, scoped_instance residual /\
        SI.symbolic_factor (old + 1) model pi residual) ->
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context ctx)) _
      (solution_environment rho env)
      (marked_solution_goal rho (marked_translate_goal (@hm_cover_let_query B))) ->
    ranked_uniform hk rk bound level
      (marked_solution_context rho
        ({| marked_binders := hm_cover_let_binders B;
            marked_body := marked_law 1
              (marked_translate_goal (@hm_cover_let_premise B))
              (marked_translate_clause (@hm_cover_let_binding B));
            marked_env := env |} :: marked_translate_context ctx)) _
      (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (@hm_cover_let_continuation B))) ->
    forall bpi hpi rpi,
    old + 1 <= bpi -> rpi < S (Nat.max rq rk) ->
    ranked_uniform hpi rpi bpi level
      (marked_solution_context pi (marked_translate_context ctx)) _
      (solution_environment pi env)
      (marked_solution_goal pi (marked_translate_goal (@hm_cover_let_query B))) ->
    forall m mu p gamma bmu hmu rmu,
    old + 1 <= m -> symbolic_canonical_shape m mu ->
    SI.symbolic_factor old mu alpha mu ->
    old + 1 <= p -> scoped_instance gamma ->
    SI.symbolic_factor p pi mu gamma ->
    guided_absorbs gamma mu -> guided_fresh_frame old 1 level mu ->
    ranked_uniform hmu rmu bmu level
      (marked_solution_context mu (marked_translate_context ctx)) _
      (solution_environment mu env)
      (marked_solution_goal mu (marked_translate_goal (@hm_cover_let_query B))) ->
    let beta := fun x => subst_logical delta (gamma x) in
    let derived := {| marked_binders := hm_cover_let_binders B;
      marked_body := marked_translate_clause
        (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching)
          env (@hm_cover_let_query B) a' d' vs ctx);
      marked_env := env |} in
    exists bound' hd rd,
      bound <= bound' /\ m <= bound' /\ rd < S (Nat.max rq rk) /\
      ranked_uniform hd rd bound' level
        (marked_solution_context beta
          (derived :: marked_solution_context mu (marked_translate_context ctx))) _
        (solution_environment beta (solution_environment mu env))
        (marked_solution_goal beta
          (marked_solution_goal mu
            (marked_translate_goal (@hm_cover_let_continuation B)))).
Proof.
  intros B env ctx locals old level alpha rho sigma delta names frames source_local
    value slot raw_type start layout bound hq hk rq rk vs a' d' matching s
    Context Origin RawWF PreWF EnvWF GoalWF Canon PreCanon Old SlotLevel Fixed
    Avoid [key [Key Fresh]] ExprBound RhoExpr Names RawType Slot Ground SourceLocal
    ConstraintStack LexStack Linear Layout Start SlotFresh Frames Empty Prepare
    Matcher Bound RhoScoped RhoAbs SigmaScoped DeltaScoped.
  cbn zeta.
  intros PiAbs FactorRho ModelPi Principal QueryRho ContinuationRho
    bpi hpi rpi Bpi RankPi QueryPi m mu p gamma bmu hmu rmu
    M MuCanon MuFactor P GammaScoped FactorGamma GammaAbs MuFresh QueryMu.
  cbn zeta.
  set (beta := fun x => subst_logical delta (gamma x)).
  assert (BetaScoped : scoped_instance beta).
  { unfold beta. now apply scoped_instance_compose. }
  pose proof (hm_cover_root_rho_names B env old level alpha rho names
    EnvWF RhoAbs Names) as RhoNames.
  pose proof (hm_cover_root_source_law_at B env old level alpha rho names key value
    EnvWF RhoAbs Names RhoExpr Ground Key) as LawAt.
  destruct (hm_cover_let_source_derived_bound B env old level alpha vs a' d'
    matching mu slot ctx m beta rho bound Prepare Matcher EnvWF RawWF
    ltac:(lia) ltac:(lia) SlotLevel MuCanon BetaScoped RhoScoped)
    as (b0 & BoundB & MB & SourceWF & DerivedWF).
  set (rawlaw := {| marked_binders := hm_cover_let_binders B;
    marked_body := marked_law 1
      (marked_translate_goal (@hm_cover_let_premise B))
      (marked_translate_clause (@hm_cover_let_binding B));
    marked_env := env |}).
  set (source_law := marked_solution_closure rho rawlaw).
  assert (Raised : ranked_uniform hk rk b0 level
    (marked_solution_context rho (rawlaw :: marked_translate_context ctx)) _
    (solution_environment rho env)
    (marked_solution_goal rho
      (marked_translate_goal (@hm_cover_let_continuation B)))).
  { eapply (proj1 ranked_bound_mutual); [exact ContinuationRho|exact BoundB]. }
  assert (Closed : ranked_uniform hk rk b0 level
    (marked_solution_context rho (rawlaw :: marked_translate_context ctx))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (subst_logical rho (apply_bound_env env v4)) (hm_names (key :: names))
        (subst_logical rho (apply_bound_env env v2))))).
  { eapply hm_cover_root_closed_continuation; eauto. }
  assert (PairedSource : ranked_uniform hk rk b0 level
    (source_law :: source_local ++
      marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (subst_logical rho (apply_bound_env env v4)) (hm_names (key :: names))
        (subst_logical rho (apply_bound_env env v2))))).
  { unfold source_law.
    unfold marked_solution_context, marked_translate_context in *.
    rewrite Context, !map_app in Closed.
    cbn [map] in Closed. rewrite map_app in Closed.
    unfold marked_solution_context, marked_translate_context in SourceLocal.
    rewrite SourceLocal. exact Closed. }
  assert (SourceLaw : HMConstraintsExtraction.hm_lexical_law_at names
    key value (marked_env source_law) (marked_body source_law)).
  { unfold source_law, rawlaw. exact LawAt. }
  assert (BodyGround : hm_ground_expression (subst_logical rho (apply_bound_env env v4))).
  { eapply hm_cover_root_continuation_ground; eauto. }
  assert (PairedWF : context_wf b0 level (erase_context
    (source_law :: source_local ++
      marked_solution_context rho (marked_translate_context hm_context)))).
  { unfold source_law.
    unfold marked_solution_context, marked_translate_context in *.
    rewrite Context, !map_app in SourceWF.
    cbn [map] in SourceWF. rewrite map_app in SourceWF.
    unfold marked_solution_context, marked_translate_context in SourceLocal.
    rewrite SourceLocal. exact SourceWF. }
  assert (Observed : hm_observed_stack rho names frames source_local).
  { now apply hm_constraint_stack_observed. }
  assert (QueryClosed : ranked_uniform hq rq bound level
    (source_local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 value (hm_names names) (subst_logical rho (apply_bound_env env v0))))).
  { assert (OpenQuery : ranked_uniform hq rq bound level
      (source_local ++ marked_solution_context rho (marked_translate_context hm_context))
      _ (solution_environment rho env)
      (MGAtom hm_typeof (solution_term rho (args3 v5 v3 v0)))).
    { cbn [hm_cover_let_query marked_translate_goal marked_solution_goal typeof]
        in QueryRho.
      unfold marked_solution_context, marked_translate_context in *.
      rewrite Context, !map_app in QueryRho.
      unfold marked_solution_context, marked_translate_context in SourceLocal.
      rewrite SourceLocal. exact QueryRho. }
    eapply hm_ranked_atom_instantiate_transport; [|exact OpenQuery].
    rewrite apply_bound_env_solution_term, apply_bound_env_runtime.
    cbn [args3 apply_bound_env subst_logical].
    change (Con (subst_logical rho (apply_bound_env env v5))
      (Con (subst_logical rho (apply_bound_env env v3)) (subst_logical rho (apply_bound_env env v0))) =
      Con value (Con (hm_names names) (subst_logical rho (apply_bound_env env v0)))).
    f_equal; [exact RhoExpr|]. now f_equal. }
  assert (Scope : hm_layout_wellscoped frames value).
  { eapply hm_observed_clean_layout_scope with (source := rho)
      (model := rho) (old := source_local); eauto. }
  assert (NamesBound : ids_below old (apply_bound_env env v3)).
  { cbn [apply_bound_env v3]. exact (proj1 (EnvWF _)). }
  assert (ObservedWF : exists b, context_wf b level (erase_context source_local)).
  { exists b0. unfold erase_context in PairedWF |- *.
    cbn [map] in PairedWF. inversion PairedWF; subst.
    rewrite map_app in H2. apply Forall_app in H2. tauto. }
  assert (FactorGammaOld :
    SI.symbolic_factor (old + 1) (fun x => subst_logical sigma (alpha x)) mu gamma).
  { intros x X. apply FactorGamma. lia. }
  assert (PrincipalClean : forall model, scoped_instance model ->
    guided_absorbs model alpha ->
    equations_model model ((apply_bound_env env v5, value) :: hm_layout_work layout) ->
    exists residual, scoped_instance residual /\
      SI.symbolic_factor (old + 1) model (fun x => subst_logical sigma (alpha x)) residual).
  { intros model ScopedModel AbsModel Equations.
    eapply Principal; [exact ScopedModel| |exact AbsModel|exact Equations].
    unfold store_model. rewrite Empty. intros x t Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  assert (MuExpr : subst_logical mu (apply_bound_env env v5) = value).
  { destruct (hm_cover_family_query_ground_stability hmu rmu bmu level names locals
      (hm_cover_let_binders B) env v5 v3 v0 mu gamma
      (fun x => subst_logical sigma (alpha x)) (old + 1) value (hm_layout_work layout))
      as [_ Stable].
    - exact Origin.
    - rewrite <- Context. exact QueryMu.
    - eapply (ids_below_mono (fst slot) (old + 1)); [lia|exact ExprBound].
    - exact FactorGammaOld.
    - exact Ground.
    - exact ModelPi.
    - exact Stable. }
  set (solved_derived := {| marked_binders := hm_cover_let_binders B;
    marked_body := marked_solution_clause beta
      (marked_translate_clause
        (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching)
          env (@hm_cover_let_query B) a' d' vs ctx));
    marked_env := solution_environment beta env |}).
  assert (PairedResult : exists hp rp, rp <= rk /\
    ranked_uniform hp rp b0 level
      (solved_derived :: source_local ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (subst_logical rho (apply_bound_env env v4)) (hm_names (key :: names))
          (subst_logical rho (apply_bound_env env v2))))).
  { assert (LayoutSlot : hm_layout_expr frames value (LVar slot) start level layout).
    { now rewrite <- RawType. }
    eapply (@hm_cover_paired_typing_induction B env ctx names source_local frames
      source_law key value old level alpha rho
      (fun x => subst_logical sigma (alpha x)) delta mu gamma slot start layout
      vs a' d' matching (old + 1) LexStack Fresh SourceLaw Scope LayoutSlot
      SlotLevel ltac:(lia) SlotFresh Frames RhoScoped PreCanon RhoAbs Observed
      ObservedWF Linear ExprBound RhoExpr Prepare Matcher MuFactor NamesBound Names
      MuExpr Key Slot PreWF ltac:(lia) FactorRho FactorGammaOld PrincipalClean
      hk rk b0 level [] [] (key :: names)
      (subst_logical rho (apply_bound_env env v4)) (subst_logical rho (apply_bound_env env v2))).
    - constructor.
    - unfold incl; auto.
    - lia.
    - exact MuFresh.
    - exact PairedWF.
    - exact DerivedWF.
    - exact BodyGround.
    - exact PairedSource. }
  destruct PairedResult as (hp & rp & Rank & Paired).
  assert (Agree : SU.scoped_agree old level rho (fun x => subst_logical beta (mu x))).
  { intros x X _. unfold beta. rewrite <- subst_logical_compose.
    rewrite (FactorGammaOld x ltac:(lia)).
    symmetry. apply FactorRho. lia. }
  assert (RawMarkedWF :
    context_wf old level (erase_context (marked_translate_context ctx))).
  { rewrite erase_marked_translate_context. now apply RB.translate_context_wf. }
  assert (Common :
    marked_context_pointwise
      (source_local ++ marked_solution_context rho (marked_translate_context hm_context))
      (marked_solution_context beta
        (marked_solution_context mu (marked_translate_context ctx)))).
  { assert (Eq : source_local ++
      marked_solution_context rho (marked_translate_context hm_context) =
      marked_solution_context rho (marked_translate_context ctx)).
    { rewrite SourceLocal, Context.
      unfold marked_solution_context, marked_translate_context.
      now rewrite !map_app. }
    rewrite Eq. now apply hm_cover_double_context_scoped_agree with
      (n := old) (level := level). }
  assert (Both : marked_context_pointwise
    (solved_derived :: source_local ++
      marked_solution_context rho (marked_translate_context hm_context))
    (solved_derived :: marked_solution_context beta
      (marked_solution_context mu (marked_translate_context ctx)))).
  { destruct Common as [Forward Backward]. split; intros c [Equal|Member].
    - subst c. exists solved_derived. split; [now left|].
      destruct solved_derived. constructor. reflexivity.
    - destruct (Forward c Member) as [c' [InC Rel]].
      exists c'. split; [now right|exact Rel].
    - subst c. exists solved_derived. split; [now left|].
      destruct solved_derived. constructor. reflexivity.
    - destruct (Backward c Member) as [c' [InC Rel]].
      exists c'. split; [now right|exact Rel]. }
  assert (Transferred : ranked_uniform hp rp b0 level
    (solved_derived :: marked_solution_context beta
      (marked_solution_context mu (marked_translate_context ctx)))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (subst_logical rho (apply_bound_env env v4)) (hm_names (key :: names))
        (subst_logical rho (apply_bound_env env v2))))).
  { eapply (proj1 ranked_uniform_pointwise_mutual); [exact Paired|exact Both|].
    intros []. }
  exists b0, hp, rp. split; [exact BoundB|]. split; [exact MB|].
  split; [lia|].
  change (ranked_uniform hp rp b0 level
    (solved_derived :: marked_solution_context beta
      (marked_solution_context mu (marked_translate_context ctx)))
    _ (solution_environment beta (solution_environment mu env))
    (MGAtom hm_typeof
      (solution_term beta
        (solution_term mu (args3 v4 (hcons v1 v3) v2))))).
  eapply hm_ranked_atom_instantiate_transport; [|exact Transferred].
  assert (TermWF : runtime_term_wf old level
    (apply_bound_env env (args3 v4 (hcons v1 v3) v2))).
  { eapply instantiate_wf; [|exact EnvWF|reflexivity].
    cbn [TermBinders.formula_term_wf Terms.term_fold
      args3 hcons v1 v2 v3 v4]. auto. }
  assert (Eq : subst_logical rho (apply_bound_env env (args3 v4 (hcons v1 v3) v2)) =
    subst_logical beta (subst_logical mu (apply_bound_env env (args3 v4 (hcons v1 v3) v2)))).
  { rewrite subst_logical_compose. eapply SU.instance_scoped_agree; eauto. }
  rewrite !apply_bound_env_solution_term.
  rewrite apply_bound_env_runtime.
  cbn [args3 hcons apply_bound_env subst_logical v1] in Eq.
  rewrite Key in Eq. cbn [subst_logical] in Eq.
  rewrite RhoNames in Eq.
  cbn [args3 hcons apply_bound_env subst_logical v1 hm_names].
  rewrite Key. cbn [subst_logical]. exact Eq.
Qed.
