From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniformStructural
  Unification.Unification
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalReplay
  HM.Positions.HMPositionsFamily
  HM.Positions.HMPositionsSaved HM.Positions.HMPositionsRawContext
  HM.Positions.HMPositionsRulePhase HM.Positions.HMPositionsRuleLiteral
  HM.Positions.HMPositionsRuleReads
  HM.Reconstruction.HMReconstructionLinearFrameOrigin
  HM.Reconstruction.HMReconstructionConditionalPrincipalInputCombined
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsLocalPrincipal
  HM.Invariant.HMInvariantFinal HM.Invariant.HMInvariantTargetNames
  HM.Invariant.HMInvariantPrincipal HM.Invariant.HMInvariantCompose
  HM.Invariant.HMInvariantFrameSupport HM.Invariant.HMInvariantMatcher
  HM.Cover.HMCover HM.Cover.HMCoverFinal HM.Cover.HMCoverCaptured
  HM.Invariant.HMInvariantOpenEnvGround
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.RuleTranslationContext Rule.RuleTranslation
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.
Module RB := RuleTranslationContext.
Module RT := RuleTranslation.

(** * Сборка направляющего протокола HM

    Достигнутая по символическим рёбрам позиция даёт форму запроса и кадров.
    К ней добавляется чтение списка ключей целевой подстановкой [rho]:
    канонический вход [alpha] может ещё не раскрывать список. Индексированный
    путь используется в доказательстве, а не как трасса исполнения.
    Жёсткое заполнение среды — лишь вспомогательное свидетельство:
    оно не меняет хранилище исполнения и не подменяет производную
    из ответа запроса.
    На ребре [let] реконструкция выбирает [pi] и остаток [delta] до
    наблюдения фактического ответа и его дальнейшей инстанциации.
    Она даёт позицию запроса и вывод ранга строго ниже ранга всего
    правила. Затем для каждой совместимой поздней пары [mu], [gamma]
    покрытие переносит продолжение на производную, вычисленную из [mu]:
    производная общая для всех обращений в этом выводе, а свидетели
    могут различаться. Протокол замыкает доказательство полноты
    в [HMProgramCompleteness]. *)

(** ** Границы ключей и перенос решённого контекста *)

(** Если сырые кадры корректны до выделения слота, все ключи их
    лексического списка также лежат до этого слота. *)
Local Lemma hm_open_env_names_bounded :
    forall ctx locals names old level,
    ctx = locals ++ hm_context ->
    hm_family_origin_stack names locals ->
    RF.context_wf old level ctx ->
    ids_below old (hm_names names).
Proof.
  intros ctx locals names old level -> Stack WF.
  pose proof (hm_family_context_eigen_bounded_of_wf _ _ _ WF) as Bound.
  apply Forall_app in Bound as [Local _].
  pose proof (hm_family_raw_stack_eigen_bounded _ _
    (hm_family_origin_is_raw _ _ Stack) _ _ Local) as Keys.
  unfold ids_below. rewrite hm_names_ids. intros i Member.
  apply in_map_iff in Member as [x [<- InX]].
  apply Forall_forall with (x := x) in Keys; tauto.
Qed.

(** Два последовательных применения решений к контексту согласуются
    при поточечном согласии их композиций. *)
Local Lemma hm_open_env_double_context :
    forall raw mu nu beta,
    (forall x, subst_logical beta (mu x) = subst_logical beta (nu x)) ->
    marked_context_pointwise
      (marked_solution_context beta (marked_solution_context mu raw))
      (marked_solution_context beta (marked_solution_context nu raw)).
Proof.
  intros raw mu nu beta Same.
  assert (Rel : forall c,
    marked_closure_pointwise
      (marked_solution_closure beta (marked_solution_closure mu c))
      (marked_solution_closure beta (marked_solution_closure nu c))).
  { intros [B body env]. unfold marked_solution_closure. cbn.
    rewrite !(proj2 marked_solution_formulas_compose).
    rewrite (proj2 marked_solution_formulas_pointwise B body _ _ Same).
    constructor. intros x. unfold solution_environment.
    rewrite !subst_logical_compose. now apply symbolic_runtime_instance_pointwise. }
  unfold marked_solution_context. rewrite !map_map.
  split; intros c Member; apply in_map_iff in Member as [d [<- InD]].
  - eexists. split; [apply in_map; exact InD|apply Rel].
  - eexists. split; [apply in_map; exact InD|].
    destruct (Rel d). constructor. now symmetry.
Qed.

(** Поглощаемое заполнение дыр не меняет уже решённый старый контекст,
    окружение остатка или его цель. Для нового кадра нужно буквальное
    равенство подставленной производной. *)
Local Lemma hm_open_env_continuation_transport :
    forall h r b l ctx B (env : environment B) k d d' mu nu beta,
    (forall x, subst_logical beta (mu x) = subst_logical beta (nu x)) ->
    marked_solution_clause beta (marked_translate_clause d) =
      marked_solution_clause beta (marked_translate_clause d') ->
    let frame (d : RF.clause B) :=
      {| marked_binders := B; marked_body := marked_translate_clause d;
         marked_env := env |} in
    ranked_uniform h r b l
      (marked_solution_context beta
        (frame d :: marked_solution_context mu (marked_translate_context ctx)))
      B (solution_environment beta (solution_environment mu env))
      (marked_solution_goal beta
        (marked_solution_goal mu (marked_translate_goal k))) ->
    ranked_uniform h r b l
      (marked_solution_context beta
        (frame d' :: marked_solution_context nu (marked_translate_context ctx)))
      B (solution_environment beta (solution_environment nu env))
      (marked_solution_goal beta
        (marked_solution_goal nu (marked_translate_goal k))).
Proof.
  intros h r b l ctx B env k d d' mu nu beta Same Fact.
  cbn beta zeta. intro Ranked.
  assert (Goals : marked_solution_goal beta
      (marked_solution_goal mu (marked_translate_goal k)) =
    marked_solution_goal beta
      (marked_solution_goal nu (marked_translate_goal k))).
  { rewrite !(proj1 marked_solution_formulas_compose).
    now apply (proj1 marked_solution_formulas_pointwise). }
  rewrite <- Goals.
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact Ranked| |].
  - pose proof (hm_open_env_double_context (marked_translate_context ctx)
      mu nu beta Same) as [LR RL].
    cbn [marked_solution_context] in *.
    split; intros c [Eq|Member].
    + subst c. eexists. split; [now left|].
      unfold marked_solution_closure. cbn. rewrite Fact.
      constructor. reflexivity.
    + destruct (LR _ Member) as [c' [InC Rel]].
      exists c'. split; [now right|exact Rel].
    + subst c. eexists. split; [now left|].
      unfold marked_solution_closure. cbn. rewrite Fact.
      constructor. reflexivity.
    + destruct (RL _ Member) as [c' [InC Rel]].
      exists c'. split; [now right|exact Rel].
  - intros x. unfold solution_environment.
    rewrite !subst_logical_compose. now apply symbolic_runtime_instance_pointwise.
Qed.

(** ** Локальное направление буквального правила *)

(** У буквального правила направляющий запрос сохраняет целевое чтение
    имён, а продолжение строится с реальным, неспециализированным [mu]. *)
Definition hm_open_env_literal_guidance
    B ctx (env : environment (hm_cover_let_binders B)) old level alpha rho :=
  guided_indexed_local_rule_for hm_target_origin (@hm_cover_let_query B)
    1 (@hm_cover_let_premise B) (@hm_cover_let_binding B)
    (@hm_cover_let_continuation B) ctx env old level alpha rho.

(** Выбор направляющей оценки делается при раскрытой среде. Покрытие
    продолжения сначала использует жёстко специализированный ответ, а
    затем возвращается к его неизменной фактической производной. *)
Theorem hm_open_env_literal_local :
    forall root B ctx (env : environment (hm_cover_let_binders B))
      old level alpha rho,
    ~ hm_complete_position_is_rule root ->
    (forall p, guided_indexed_reachable root p -> hm_complete_position_shape p) ->
    guided_indexed_reachable root (Guided_indexed_goal _ ctx env old level
      alpha rho (hm_complete_literal_rule B)) ->
    hm_target_origin (Guided_indexed_goal _ ctx env old level
      alpha rho (hm_complete_literal_rule B)) ->
    hm_open_env_literal_guidance B ctx env old level alpha rho.
Proof.
  intros root B ctx env old level alpha rho NotRule Path Reach
    (saved & savedLocals & SavedCtx & SavedStack & pending & Read).
  pose proof (Path _ Reach) as Shape.
  cbn [hm_family_position_context] in SavedCtx.
  pose proof (Read rho ltac:(intros x X; reflexivity)) as RhoRead.
  cbn [hm_saved_goal hm_complete_literal_rule] in RhoRead.
  destruct RhoRead as
    (key' & b & typ & Pending & Fact & Key' & RhoQuery & Body).
  cbn [typeof hm_saved_goal hm_saved_target] in RhoQuery.
  destruct (proj1 RhoQuery eq_refl) as (E & T & Args).
  assert (SavedNames : subst_logical rho (apply_bound_env env v3) = hm_names saved).
  { unfold args3 in Args. cbn [apply_bound_env subst_logical] in Args.
    now inversion Args. }
  unfold hm_open_env_literal_guidance.
  intros ContextWF EnvWF GoalWF Canon vs a' d' matching Prepare
    bound hq hk rq rk Bound Scoped Abs Query Continuation.
  destruct (hm_complete_reachable_literal_environment_boundary
    root B ctx env old level alpha rho NotRule
    ltac:(intros p P; destruct (Path p P); auto) Reach)
    as (slot & Old & SlotLevel & PreWF & PreCanon & Fixed & Avoid &
      Slot & ExprBound & NamesBound).
  destruct (hm_application_origin_common_frames _ (hm_shape_frames _ Shape))
    as (names & locals & frames & Context & Origin & Linear & Stacks).
  cbn [hm_family_position_context] in Context.
  assert (Locals : locals = savedLocals).
  { apply app_inv_tail with (l := hm_context). congruence. }
  subst savedLocals.
  assert (Keys : names = saved).
  { eapply hm_application_fact_stack_names_unique.
    - apply hm_application_raw_solution_fact_stack with (theta := rho).
      apply hm_family_origin_is_raw, hm_application_linear_origin_origin.
      exact Origin.
    - apply hm_application_raw_solution_fact_stack with (theta := rho).
      now apply hm_family_origin_is_raw. }
  subst saved.
  set (ns := apply_bound_env env v3) in *.
  assert (IDs : ids_below (fst slot) (hm_names names)).
  { eapply hm_open_env_names_bounded; eauto. }
  pose proof (hm_cover_names_logical_empty names) as Rigid.
  destruct (open_context_ground_canonical _ alpha rho ns (hm_names names)
    PreCanon Abs Scoped NamesBound IDs Rigid SavedNames)
    as (PreStrong & StrongWeak & RhoStrong & StrongNames).
  set (ga := open_context_ground_on (term_logical_support (subst_logical alpha ns))
    rho) in *.
  set (strong := fun x => subst_logical ga (alpha x)) in *.
  assert (Strong : symbolic_canonical_shape old strong).
  { eapply symbolic_canonical_shape_bound_mono; [|exact PreStrong]. lia. }
  assert (StrongFixed : strong slot = LVar slot).
  { apply (proj1 (proj2 (proj2 PreStrong))). reflexivity. }
  assert (StrongAvoid : forall x, fst x < fst slot -> ~ occurs slot (strong x)).
  { intros x X Occ. apply occurs_id_in_term_ids in Occ.
    pose proof (proj1 (proj2 PreStrong) x X _ Occ). lia. }
  assert (StrongPrepare :
    RulePreparationSymbolic.symbolic_prepare old level strong env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
      Some (vs, a', d', matching)).
  { rewrite <- (open_context_prepared_let_same_payload B env old level
      alpha strong slot EnvWF Canon Strong Slot Fixed StrongFixed).
    exact Prepare. }
  destruct (hm_complete_literal_prepare_exact_matcher B env old level alpha slot
    vs a' d' matching EnvWF Canon Slot Fixed Prepare)
    as (_ & _ & Matcher).
  assert (Ground : hm_ground_expression (subst_logical rho (apply_bound_env env v5))).
  { eapply hm_application_source_expression_ground; eauto.
    exact (proj2 (proj2 (Stacks rho))). }
  assert (QueryWF : RF.goal_wf old level (@hm_cover_let_query B)).
  { exact (proj1 GoalWF). }
  destruct (hm_complete_common_stack_principal_bounds _ env ctx locals
    v5 v3 v0 old 1 level strong rho names frames bound hq rq rk
    ContextWF EnvWF QueryWF Strong Scoped RhoStrong Context Linear
    (fun theta => proj1 (Stacks theta))
    (fun theta => proj1 (proj2 (Stacks theta)))
    (fun theta => proj2 (proj2 (Stacks theta))) StrongNames Ground Query)
    as (pi & delta & start & layout & hpi & rpi & bpi &
      Start & ExprStart & TypeStart & FramesBound & PiScoped & DeltaScoped &
      PiAbs & Factor & Layout & PiExpr & Model & Principal & PiBound &
      StartBound & RankPi & QueryPi).
  destruct (hm_complete_literal_fresh_key B ctx env old level alpha rho
    names locals (hm_shape_fresh _ Shape) Context Origin)
    as [key [Key KeyFresh]].
  assert (FrameFresh : ~ In slot (hm_observed_frames_support frames)).
  { eapply hm_complete_observed_slot_fresh; [exact Context|exact PreWF|].
    exact (proj1 (proj2 (Stacks (fun x => LVar x)))). }
  destruct (hm_complete_absorbing_principal_composition
    strong pi delta rho (hm_layout_work layout) (old + 1)
    (apply_bound_env env v5) (subst_logical rho (apply_bound_env env v5))
    PiScoped DeltaScoped PiAbs Factor PiExpr Model Principal)
    as (TauScoped & TauAbs & TauFactor & TauExpr & TauModel & TauPrincipal).
  set (tau := fun x => subst_logical pi (strong x)) in *.
  assert (TauNames : subst_logical tau ns = hm_names names).
  { rewrite <- (Terms.instance_absorbs_term tau strong TauAbs ns).
    now rewrite StrongNames, hm_names_instance. }
  assert (TauWeak : guided_absorbs tau alpha).
  { intros x.
    rewrite <- (Terms.instance_absorbs_term tau strong TauAbs (alpha x)).
    now rewrite StrongWeak, TauAbs. }
  assert (TauQuery : ranked_uniform hpi rpi bpi level
    (marked_solution_context tau (marked_translate_context ctx)) _
    (solution_environment tau env)
    (marked_solution_goal tau (marked_translate_goal (@hm_cover_let_query B)))).
  { eapply hm_complete_absorbing_ranked_composition;
      [exact PiAbs|exact QueryPi]. }
  assert (TauPlus : equations_model tau
    ((apply_bound_env env v5, subst_logical rho (apply_bound_env env v5)) ::
      hm_layout_work layout)).
  { constructor; [|exact TauModel].
    change (subst_logical tau (apply_bound_env env v5) =
      subst_logical tau (subst_logical rho (apply_bound_env env v5))).
    rewrite TauExpr, (hm_ground_expression_instance _ Ground tau).
    reflexivity. }
  exists tau, delta, bpi, hpi, rpi.
  split; [exact TauScoped|]. split; [exact DeltaScoped|].
  split; [exact PiBound|]. split; [exact RankPi|].
  split; [exact TauWeak|]. split; [exact TauFactor|].
  split; [exact TauQuery|].
  split.
  { exists names, locals. split; [exact Context|].
    split; [exact SavedStack|]. exists None. intros theta Same.
    cbn [hm_cover_let_query typeof hm_saved_goal hm_saved_target].
    split; [|discriminate]. intros _.
    exists (subst_logical theta (apply_bound_env env v5)),
      (subst_logical theta (apply_bound_env env v0)).
    change (args3 (subst_logical theta (apply_bound_env env v5)) (subst_logical theta ns)
        (subst_logical theta (apply_bound_env env v0)) =
      args3 (subst_logical theta (apply_bound_env env v5)) (hm_names names)
        (subst_logical theta (apply_bound_env env v0))).
    assert (ID : ids_below (old + 1) ns).
    { eapply ids_below_mono; [|exact NamesBound]. lia. }
    pose proof (subst_logical_same_below _ _ _ _ ID Same) as Eq.
    now rewrite <- Eq, TauNames. }
  intros m mu p gamma bmu hmu rmu M MuCanon MuFactor P GammaScoped
    GammaFactor GammaAbs MuFresh MuQuery.
  cbn zeta.
  assert (GammaNames : subst_logical gamma ns = hm_names names).
  { assert (Same : same_below p tau gamma).
    { intros x X. rewrite <- (GammaFactor x X). apply GammaAbs. }
    assert (ID : ids_below p ns).
    { eapply ids_below_mono; [|exact NamesBound]. lia. }
    rewrite <- (subst_logical_same_below _ _ _ _ ID Same). exact TauNames. }
  assert (MuImage : subst_logical gamma (subst_logical mu ns) = hm_names names).
  { rewrite (Terms.instance_absorbs_term gamma mu GammaAbs). exact GammaNames. }
  assert (IDsM : ids_below m (hm_names names)).
  { eapply ids_below_mono; [|exact IDs]. lia. }
  assert (NsM : ids_below m ns).
  { eapply ids_below_mono; [|exact NamesBound]. lia. }
  assert (NsOld : ids_below old ns).
  { eapply ids_below_mono; [|exact NamesBound]. lia. }
  destruct (open_context_ground_canonical _ mu gamma ns (hm_names names)
    MuCanon GammaAbs GammaScoped NsM IDsM Rigid GammaNames)
    as (StrongMuCanon & StrongMuAbs & GammaStrongMu & StrongMuNames).
  assert (AlphaImage : subst_logical rho (subst_logical alpha ns) = hm_names names).
  { rewrite (Terms.instance_absorbs_term rho alpha Abs). exact SavedNames. }
  destruct (open_context_ground_refinement old ns _ alpha mu rho gamma NsOld
    MuFactor AlphaImage MuImage Rigid) as [MuRefine FactorTransport].
  pose proof (open_context_ground_fresh_frame old 1 level mu gamma ns
    (hm_names names) MuFresh NsOld MuImage Rigid) as StrongMuFrame.
  set (gm := open_context_ground_on (term_logical_support (subst_logical mu ns))
    gamma) in *.
  set (mu' := fun x => subst_logical gm (mu x)) in *.
  assert (StrongGammaFactor : SI.symbolic_factor p tau mu' gamma).
  { now apply FactorTransport. }
  assert (FreshMuNames : ~ In (old, level)
    (term_logical_support (subst_logical mu ns))).
  { eapply open_context_frame_avoids_term; [exact MuFresh|exact NsOld|].
    unfold Terms.variable_block. simpl. rewrite Nat.add_0_r. now left. }
  pose proof (open_context_prepared_let_ground_names_solved_derived B env
    old level alpha vs a' d' matching slot mu gamma delta ctx names
    Prepare Matcher FreshMuNames MuImage) as SameDerived.
  set (bnew := Nat.max bmu
    (Nat.max m (open_rectangle_bound old level mu))).
  assert (MuRanked : ranked_uniform hmu rmu bnew level
    (marked_solution_context mu (marked_translate_context ctx)) _
    (solution_environment mu env)
    (marked_solution_goal mu (marked_translate_goal (@hm_cover_let_query B)))).
  { eapply (proj1 ranked_bound_mutual); [exact MuQuery|unfold bnew; lia]. }
  assert (StrongMuRanked : ranked_uniform hmu rmu bnew level
    (marked_solution_context mu' (marked_translate_context ctx)) _
    (solution_environment mu' env)
    (marked_solution_goal mu' (marked_translate_goal (@hm_cover_let_query B)))).
  { eapply (open_context_ground_ranked_transport _ _ _ _ _ _ _ _ mu gamma ns
      (hm_names names));
      [exact MuRanked| | | |exact GammaScoped| |exact MuImage].
    - rewrite erase_solution_context, erase_marked_translate_context.
      eapply (context_wf_mono _ (open_rectangle_bound old level mu));
        [unfold bnew; lia|apply le_n|].
      apply open_rectangle_solution_context_wf; [exact (proj1 MuCanon)|].
      now apply RB.translate_context_wf.
    - eapply (RuleSearchInvariants.environment_wf_mono _ _
        (open_rectangle_bound old level mu));
        [unfold bnew; lia|apply le_n|].
      apply open_rectangle_solution_environment_wf;
        [exact (proj1 MuCanon)|exact EnvWF].
    - rewrite (proj1 erase_marked_solution), (proj1 erase_marked_translate).
      eapply ((proj1 PureFormulas.formulas_wf_mono) _ _
        (open_rectangle_bound old level mu));
        [unfold bnew; lia|apply le_n|].
       apply (proj1 open_rectangle_solution_formulas_wf);
         [exact (proj1 MuCanon)|].
      exact (proj2 ((proj1 RT.translate_wf) _ _ _ _) QueryWF).
    - eapply ids_below_mono; [|exact IDsM]. unfold bnew. lia. }
  set (s := {| store := StoreImpl.empty; next_id := 0 |}).
  assert (StrongContinuation :
    let beta := fun x => subst_logical delta (gamma x) in
    let derived := {| marked_binders := hm_cover_let_binders B;
      marked_body := marked_translate_clause
        (SG.symbolic_derived mu' (fun x => StoreImpl.lookup x matching)
          env (@hm_cover_let_query B) a' d' vs ctx); marked_env := env |} in
    exists bound' hd rd,
      bound <= bound' /\ m <= bound' /\ rd < S (Nat.max rq rk) /\
      ranked_uniform hd rd bound' level
        (marked_solution_context beta
           (derived ::
             marked_solution_context mu' (marked_translate_context ctx))) _
        (solution_environment beta (solution_environment mu' env))
        (marked_solution_goal beta
          (marked_solution_goal mu'
            (marked_translate_goal (@hm_cover_let_continuation B))))).
  { eapply (hm_cover_let_ranked_continuation_final B env ctx locals
      old level strong rho pi delta names frames
      (marked_solution_context rho (marked_translate_context locals))
      (subst_logical rho (apply_bound_env env v5)) slot (LVar slot) start layout
      bound hq hk rq rk vs a' d' matching s)
      with (bpi := bpi) (hpi := hpi) (rpi := rpi) (p := p); eauto.
    all: try solve [now apply hm_application_linear_origin_origin |
        now rewrite <- Slot | exact (proj1 (Stacks rho)) |
        exact (proj2 (proj2 (Stacks rho)))]. }
  destruct StrongContinuation as (bfinal & hh & rr & OldB & MidB & Rank & U).
  exists bfinal, hh, rr. split; [exact OldB|]. split; [exact MidB|].
  split; [exact Rank|].
  eapply hm_open_env_continuation_transport; [|exact SameDerived|exact U].
  intros x. unfold mu'. rewrite subst_logical_compose.
  apply symbolic_runtime_instance_pointwise.
  apply open_context_ground_absorbs_compose.
  unfold gm. apply open_context_ground_on_absorbed.
  apply open_context_ground_image_support.
  now rewrite MuImage.
Qed.

(** ** Направляющий протокол для семейства позиций *)

(** Семейство хранит сырой путь от исходного атома и целевое чтение
    каждой выбранной позиции. Сырой путь нужен для синтаксических
    инвариантов, но не утверждает выполнимость всех его рёбер. *)
Definition hm_open_env_family (root p : guided_indexed_position) : Prop :=
  guided_indexed_reachable root p /\ hm_target_origin p.

(** Для буквального правила локальный выбор даёт не только чтение,
    но и символическое индексированное ребро, продолжающее сырой путь.
    Это не шаг конкретной операционной трассы. *)
Local Lemma hm_open_env_literal_protocol :
    forall root B ctx (env : environment (hm_cover_let_binders B))
      old level alpha rho,
    ~ hm_complete_position_is_rule root ->
    (forall p, guided_indexed_reachable root p -> hm_complete_position_shape p) ->
    hm_open_env_family root (Guided_indexed_goal _ ctx env old level alpha rho
      (hm_complete_literal_rule B)) ->
    guided_indexed_local_rule_for (hm_open_env_family root)
      (@hm_cover_let_query B) 1 (@hm_cover_let_premise B)
      (@hm_cover_let_binding B) (@hm_cover_let_continuation B)
      ctx env old level alpha rho.
Proof.
  intros root B ctx env old level alpha rho NotRule Path [Reach Read].
  unfold guided_indexed_local_rule_for.
  intros Ctx Env Goal Canon vs a' d' matching Prepare bound hq hk rq rk
    Bound Scoped Abs Query Cont.
  destruct (hm_open_env_literal_local root B ctx env old level alpha rho
    NotRule Path Reach Read Ctx Env Goal Canon vs a' d' matching Prepare
    bound hq hk rq rk Bound Scoped Abs Query Cont) as
    (pi & delta & bpi & hpi & rpi & Pi & Delta & Bpi & Rpi & PiAbs &
      Factor & PiQuery & ReadPi & Continue).
  exists pi, delta, bpi, hpi, rpi. split; [exact Pi|].
  split; [exact Delta|]. split; [exact Bpi|]. split; [exact Rpi|].
  split; [exact PiAbs|]. split; [exact Factor|]. split; [exact PiQuery|].
  split; [|exact Continue].
  split; [|exact ReadPi].
  eapply guided_indexed_reachable_step; [exact Reach|].
  change (hm_complete_literal_rule B) with
    (RF.GRule (@hm_cover_let_query B) 1 (@hm_cover_let_premise B)
      (@hm_cover_let_binding B) (@hm_cover_let_continuation B)).
  eapply GI_rule_query; eauto.
  pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ PiQuery) as U.
  rewrite erase_solution_context, erase_marked_translate_context,
    (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U.
  exact ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U).
Qed.

(** Контракт с выбранным запросом как предикат типизированной позиции. *)
Local Definition hm_open_env_guidance_at (root p : guided_indexed_position) :=
  match p with
  | Guided_indexed_goal _ ctx env old level alpha rho g =>
      (match g in RF.goal C return environment C -> Prop with
       | RF.GRule q n a d k => fun env' =>
           guided_indexed_local_rule_for (hm_open_env_family root)
             q n a d k ctx env' old level alpha rho
       | _ => fun _ => True
       end) env
  | _ => True
  end.

(** Полный протокол получается из сырой формы корня при отдельном
    условии: корень сам не является позицией [rule]. Обычные рёбра
    сохраняют чтение, а для буквального правила требуется лишь
    принадлежность позиции, предъявленной локальным выбором. *)
Theorem hm_open_env_family_protocol :
    forall root, ~ hm_complete_position_is_rule root ->
    hm_complete_position_shape root ->
    guided_indexed_protocol (hm_open_env_family root).
Proof.
  intros root NotRule Shape.
  pose proof (hm_complete_position_shape_path root Shape) as Path.
  constructor.
  - intros parent child [Reach Read] Step NotQuery. split.
    + eapply guided_indexed_reachable_step; eauto.
    + eapply hm_target_origin_step; [exact Step| | |exact Read|exact NotQuery].
      * exact (hm_shape_raw _ (Path _ Reach)).
      * exact (hm_shape_fresh _ (Path _ Reach)).
  - intros B ctx env old level alpha rho q n a d k [Reach Read].
    pose proof (hm_shape_literal _ (Path _ Reach)) as [_ [_ Package]].
    destruct (hm_complete_literal_position_unpack B ctx env old level alpha rho
      _ Package) as (base & env' & Position).
    assert (Local : hm_open_env_guidance_at root
      (Guided_indexed_goal _ ctx env' old level alpha rho
        (hm_complete_literal_rule base))).
    { cbn [hm_open_env_guidance_at hm_complete_literal_rule].
      apply hm_open_env_literal_protocol; [exact NotRule|exact Path|].
      change (hm_open_env_family root
        (Guided_indexed_goal _ ctx env' old level alpha rho
          (hm_complete_literal_rule base))).
      rewrite <- Position. now split. }
    rewrite <- Position in Local. exact Local.
Qed.
