From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  Unification.Unification HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Positions.HMPositionsFamily
  HM.Positions.HMPositionsIndexed HM.Lexical.HMLexicalTelescope
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsObservation
  HM.Reconstruction.HMReconstructionLinearFrameOrigin
   HM.Positions.HMPositionsRuleLiteral HM.Positions.HMPositionsRuleReads
   HM.Positions.HMPositionsRulePhase HM.Positions.HMPositionsSaved
   HM.Positions.HMPositionsRawContext
  HM.Invariant.HMInvariantPrincipal HM.Invariant.HMInvariantCompose
  HM.Invariant.HMInvariantFrameSupport HM.Invariant.HMInvariantMatcher
   HM.Cover.HMCover HM.Cover.HMCoverFinal
   Pure.Uniform.PureUniformStructural
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.

(** * Форма позиции и направляющий инвариант HM

    Сначала форма позиций доказывается также для корня с предоставленными
    кадрами. Для минимального семейства, в котором канонический вход
    уже раскрывает аргумент среды, форма используется вместе с
    принципиальным решением запроса и покрытием [let]. Если список
    раскрывает лишь целевая подстановка, вместо чтения во входе
    используется [HMInvariantTargetNames]. *)

(** Служебные синтаксические проверки внешнего телескопа выполняются
    одновременно: после снятия кванторов он не имеет тела. *)
Lemma hm_complete_supplied_syntax :
    forall B (d : RF.clause B) key,
    hm_supplied_binding key d ->
    hm_complete_phase_clause d /\ hm_complete_reads_clause d /\
    hm_complete_literal_clause d.
Proof.
  intros B d. induction d; intros key Scheme; simpl in *;
    try contradiction; eauto.
Qed.

(** Совместный инвариант сырой позиции. Он не постулирует существования
    какого-либо ответа; всё перечисленное сохраняется одним и тем же
    чистым индексированным переходом. *)
Record hm_complete_position_shape (p : guided_indexed_position) : Prop := {
  hm_shape_control : hm_family_position_control p;
  hm_shape_raw : hm_raw_position_wf p;
  hm_shape_canonical : hm_family_input_canonical p;
  hm_shape_eigen : hm_family_position_eigen_bounded p;
  hm_shape_fresh : hm_family_position_fresh p;
  hm_shape_phase : hm_complete_phase_position p;
  hm_shape_reads : hm_complete_reads_position p;
  hm_shape_literal : hm_complete_literal_position p;
  hm_shape_frames : hm_application_position_linear_origin p
}.

(** Внешний лексический префикс добавляет только фактные замыкания.
    Окружение самого корневого атома пусто; список имён кодируется в его
    втором терме, а не в окружении этого атома. *)
Lemma hm_complete_open_root_shape :
    forall local e ns t keys old level alpha rho,
    hm_supplied_stack keys local ->
    RF.context_wf old level (local ++ hm_context) ->
    RF.goal_wf old level (typeof e ns t) ->
    symbolic_canonical_shape old alpha ->
    hm_complete_position_shape
      (Guided_indexed_goal Empty_set (local ++ hm_context) closed_environment
        old level alpha rho (typeof e ns t)).
Proof.
  intros local e ns t keys old level alpha rho Stack Context Goal Canon.
  assert (LocalSyntax : forall c, In c local ->
    hm_complete_phase_clause (RF.closure_clause c) /\
    hm_complete_reads_clause (RF.closure_clause c) /\
    hm_complete_literal_clause (RF.closure_clause c)).
  { clear Context. induction Stack; intros selected Member; [contradiction|].
    destruct Member as [<-|Member].
    - eapply hm_complete_supplied_syntax; eauto.
    - now apply IHStack. }
  constructor; simpl.
  - split; [|exact I]. apply Forall_app.
    eauto using hm_family_supplied_stack_control, hm_family_program_control.
  - split; [exact Context|]. split; [intros []|exact Goal].
  - exact Canon.
  - split; [now apply hm_family_context_eigen_bounded_of_wf|intros []].
  - split; [|exact I]. apply Forall_app.
    eauto using hm_family_supplied_stack_fresh, hm_family_program_fresh.
  - split; [|exact I]. apply Forall_app. split; [|apply hm_complete_phase_program].
    apply Forall_forall. intros c Member. exact (proj1 (LocalSyntax c Member)).
  - split; [|exact I]. apply Forall_app. split; [|apply hm_complete_reads_program].
    apply Forall_forall. intros c Member. exact (proj1 (proj2 (LocalSyntax c Member))).
  - split; [|exact I]. apply Forall_app. split; [|apply hm_complete_literal_program].
    apply Forall_forall. intros c Member. exact (proj2 (proj2 (LocalSyntax c Member))).
  - exists keys, local. split; [reflexivity|].
    now apply hm_application_linear_origin_of_supplied.
Qed.

(** Одна индукция переносит форму на все чистые потомки, в том числе
    через ветви с произвольными допустимыми уточнениями. *)
Lemma hm_complete_position_shape_path :
    forall root, hm_complete_position_shape root ->
    forall p, hm_indexed_reachable root p -> hm_complete_position_shape p.
Proof.
  intros root Root p Reach. induction Reach; [exact Root|].
  destruct IHReach as [Control Raw Canon Eigen Fresh Phase Reads Literal Frames].
  constructor; eauto using hm_family_step_position_control, hm_raw_step_wf,
    hm_family_step_input_canonical, hm_family_step_eigen_bounded,
    hm_family_step_position_fresh, hm_complete_phase_step,
    hm_complete_reads_step, hm_complete_literal_step,
    hm_application_step_linear_origin.
Qed.

(** Начальный список ключей читается именно каноническим входом.
    Это допускает сырой alias, разрешённый исходным хранилищем. *)
Lemma hm_complete_open_saved_root :
    forall local e ns t keys old level alpha rho,
    hm_supplied_stack keys local ->
    instance alpha ns = hm_names keys ->
    hm_saved_origin
      (Guided_indexed_goal Empty_set (local ++ hm_context) closed_environment
        old level alpha rho (typeof e ns t)).
Proof.
  intros local e ns t keys old level alpha rho Stack Names.
  exists keys, local. split; [reflexivity|].
  split.
  - apply hm_application_linear_origin_origin.
    now apply hm_application_linear_origin_of_supplied.
  - exists None. simpl. split.
    + intros _. exists (instance alpha e), (instance alpha t).
      repeat rewrite instantiate_runtime. cbn [args3 instance].
      now rewrite Names.
    + intros Eq. discriminate Eq.
Qed.

(** Незакреплённый alias уже в корне опровергает инвариант сохранённой
    среды, даже если целевая оценка раскрывает его корректно. Это граница
    именно данного доказательства, а не опровержение полноты поиска. *)
Lemma hm_complete_unresolved_alias_not_saved :
    forall local e t x old level alpha rho,
    alpha x = LVar x ->
    ~ hm_saved_origin
      (Guided_indexed_goal Empty_set (local ++ hm_context) closed_environment
        old level alpha rho (typeof e (LVar x) t)).
Proof.
  intros local e t x old level alpha rho X
    (keys & locals & Context & Origin & pending & Focus).
  cbn [hm_saved_goal hm_saved_target typeof] in Focus.
  destruct (proj1 Focus eq_refl) as (value & result & At).
  repeat rewrite instantiate_runtime in At.
  cbn [args3 instance] in At. rewrite X in At.
  destruct keys; discriminate At.
Qed.

(** * Сборка локального инварианта минимального семейства

    Здесь соединяются результаты предыдущих глав: достижимость даёт
    корректное и каноническое окружение позиции, общие кадры и локальное
    принципиальное решение; отдельные леммы дают свежесть ключа и точный
    сопоставитель. Поточечный перенос позволяет использовать буквальную
    композицию решения со входом, а теорема о покрытии строит продолжение.

    Полученный локальный контракт для [let] относится к чтению ключей
    в каноническом входе. Предоставленные схемы допустимы, если этот вход
    уже раскрывает список; пустой список — частный случай. Здесь можно
    взять полностью замкнутое минимальное семейство. Когда нужный список
    раскрывается только в цели, применяется другой протокол. *)

(** Наблюдение связанного имени в первой компоненте атомарного факта. *)
Definition hm_complete_clause_binding_name {B} (d : RF.clause B) : option B :=
  match d in RF.clause C return option C with
  | RF.DAtom _ t =>
      match t with
      | Con h _ =>
          match h with
          | BVar b => Some b
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(** Ключ буквального [let] свеж относительно именно того сырого стека,
    который выбран для общих кадров принципиального запроса. *)
Lemma hm_complete_literal_fresh_key :
    forall B ctx (env : environment (hm_cover_let_binders B)) old level alpha rho
      names locals,
    hm_family_position_fresh
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule B)) ->
    ctx = locals ++ hm_context ->
    hm_application_linear_origin names locals ->
    exists key, env (Some None) = EVar key /\ ~ In key names.
Proof.
  intros B ctx env old level alpha rho names locals Position Context Origin.
  cbn [hm_family_position_fresh hm_complete_literal_rule hm_family_goal_fresh]
    in Position.
  destruct (proj2 (proj2 (proj2 Position)))
    as (b & typ & key & Shape & Key & Fresh).
  unfold hm_cover_let_binding, binding_fact, v2 in Shape.
  cbn [hm_telescope_outer] in Shape.
  pose proof (f_equal hm_complete_clause_binding_name Shape) as Name.
  cbn [hm_complete_clause_binding_name] in Name.
  inversion Name. subst b.
  exists key. split; [exact Key|].
  eapply hm_family_context_fresh_raw_stack; [|exact Context|exact Fresh].
  apply hm_family_origin_is_raw, hm_application_linear_origin_origin.
  exact Origin.
Qed.

(** Локальный контракт буквальной позиции собирается из одного набора
    кадров и одного принципиального решения исходного чистого запроса.
    Выбранные кадры остаются общими при переходе к композиции; свежесть
    слота относительно их поддержки нужна при построении продолжения. *)
Theorem hm_complete_literal_local :
    forall root,
    ~ hm_complete_position_is_rule root ->
    (forall p, hm_indexed_reachable root p -> hm_complete_position_shape p) ->
    (forall p, hm_indexed_reachable root p -> hm_saved_origin p) ->
    forall B ctx (env : environment (hm_cover_let_binders B)) old level alpha rho,
    hm_indexed_reachable root
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule B)) ->
    hm_complete_position_local
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule B)).
Proof.
  intros root NotRule Path SavedPath
    B ctx env old level alpha rho Reach.
  pose proof (Path _ Reach) as Shape.
  cbn [hm_complete_position_local hm_complete_literal_rule].
  unfold guided_indexed_local_rule.
  intros ContextWF EnvWF GoalWF Canon vs a' d' matching Prepare
    bound hq hk rq rk Bound Scoped Abs Query Continuation.
  destruct (hm_complete_reachable_literal_environment_boundary
    root B ctx env old level alpha rho NotRule
    ltac:(intros p P; destruct (Path p P); auto) Reach)
    as (slot & Old & SlotLevel & PreWF & PreCanon & Fixed & Avoid &
      Slot & ExprBound & NamesBound).
  destruct (hm_complete_literal_prepare_exact_matcher B env old level alpha slot
    vs a' d' matching EnvWF Canon Slot Fixed Prepare)
    as (Slots & MatchStore & Matcher).
  destruct (hm_complete_reachable_principal_bounds
    _ ctx env old level alpha rho
    v5 v3 v0 1 (@hm_cover_let_premise B) (@hm_cover_let_binding B)
    (@hm_cover_let_continuation B) bound hq rq rk
    (hm_shape_raw _ Shape) Canon (hm_shape_frames _ Shape)
    (SavedPath _ Reach) Scoped Abs Query)
    as (names & locals & frames & pi & delta & start & layout & hpi & rpi &
      bpi & Context & Origin & Linear & Stacks & Names & Ground & Start &
      ExprStart & TypeStart & FramesBound & PiScoped & DeltaScoped & PiAbs &
      Factor & Layout & PiExpr & Model & Principal & PiBound & StartBound &
      RankPi & QueryPi).
  destruct (hm_complete_literal_fresh_key B ctx env old level alpha rho
    names locals (hm_shape_fresh _ Shape) Context Origin)
    as [key [Key KeyFresh]].
  assert (FrameFresh : ~ In slot (hm_observed_frames_support frames)).
  { eapply hm_complete_observed_slot_fresh; [exact Context|exact PreWF|].
    exact (proj1 (proj2 (Stacks (fun x => LVar x)))). }
  destruct (hm_complete_absorbing_principal_composition
    alpha pi delta rho (hm_layout_work layout) (old + 1)
    (instantiate env v5) (instance rho (instantiate env v5))
    PiScoped DeltaScoped PiAbs Factor PiExpr Model Principal)
    as (TauScoped & TauAbs & TauFactor & TauExpr & TauModel & TauPrincipal).
  set (tau := fun x => instance pi (alpha x)) in *.
  assert (TauQuery : ranked_uniform hpi rpi bpi level
    (marked_solution_context tau (marked_translate_context ctx)) _
    (solution_environment tau env)
    (marked_solution_goal tau (marked_translate_goal (@hm_cover_let_query B)))).
  { eapply hm_complete_absorbing_ranked_composition; [exact PiAbs|exact QueryPi]. }
  assert (TauPlus : equations_model tau
    ((instantiate env v5, instance rho (instantiate env v5)) ::
      hm_layout_work layout)).
  { constructor; [|exact TauModel].
    change (instance tau (instantiate env v5) =
      instance tau (instance rho (instantiate env v5))).
    rewrite TauExpr, (hm_ground_expression_instance _ Ground tau). reflexivity. }
  exists tau, delta, bpi, hpi, rpi.
  split; [exact TauScoped|]. split; [exact DeltaScoped|].
  split; [exact PiBound|]. split; [exact RankPi|].
  split; [exact TauAbs|]. split; [exact TauFactor|].
  split; [exact TauQuery|].
  split; [exact I|].
  intros m mu p gamma bmu hmu rmu M MuCanon MuFactor P GammaScoped
    GammaFactor GammaAbs MuFresh MuQuery.
  set (s := {| store := StoreImpl.empty; next_id := 0 |}).
  eapply (hm_cover_let_ranked_continuation_final B env ctx locals
    old level alpha rho pi delta names frames
    (marked_solution_context rho (marked_translate_context locals))
    (instance rho (instantiate env v5)) slot (LVar slot) start layout
    bound hq hk rq rk vs a' d' matching s)
    with (bpi := bpi) (hpi := hpi) (rpi := rpi) (p := p); eauto.
  - now apply hm_application_linear_origin_origin.
  - exact (proj1 (Stacks rho)).
  - exact (proj2 (proj2 (Stacks rho))).
  - now rewrite <- Slot.
Qed.

(** Для исходного атома с упорядоченными предоставленными кадрами
    канонический вход должен раскрывать список ключей. Тогда минимальное
    семейство удовлетворяет направляющему инварианту без предпосылки
    о продуктивности. Совместно с полной замкнутостью это даёт протокол;
    теорема не требует, чтобы произвольный сырой аргумент среды уже
    был готовым кодом. *)
Theorem hm_complete_minimal_family_guided_indexed_invariant :
    forall local e ns t keys old level alpha rho,
    hm_supplied_stack keys local ->
    instance alpha ns = hm_names keys ->
    RF.context_wf old level (local ++ hm_context) ->
    RF.goal_wf old level (typeof e ns t) ->
    symbolic_canonical_shape old alpha ->
    guided_indexed_invariant
      (hm_open_indexed_family local e ns t old level alpha rho).
Proof.
  intros local e ns t keys old level alpha rho Stack Names Ctx Goal Canon.
  unfold hm_open_indexed_family.
  set (root := Guided_indexed_goal Empty_set (local ++ hm_context)
    closed_environment old level alpha rho (typeof e ns t)).
  assert (Root : hm_complete_position_shape root).
  { unfold root. eapply hm_complete_open_root_shape; eauto. }
  assert (Path : forall p, hm_indexed_reachable root p ->
    hm_complete_position_shape p).
  { now apply hm_complete_position_shape_path. }
  assert (Saved : forall p, hm_indexed_reachable root p -> hm_saved_origin p).
  { apply hm_saved_origin_path.
    - exact (hm_shape_canonical _ Root).
    - unfold root. eapply hm_complete_open_saved_root; eauto.
    - intros p P. exact (hm_shape_fresh _ (Path p P)). }
  apply hm_complete_literal_local_suffices.
  - intros p P. exact (hm_shape_literal _ (Path p P)).
  - intros. eapply hm_complete_literal_local; eauto. unfold root. exact (fun x => x).
Qed.
