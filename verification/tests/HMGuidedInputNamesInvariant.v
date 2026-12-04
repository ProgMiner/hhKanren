From Stdlib Require Import List Sorting.Permutation Arith Lia.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Positions.HMPositionsFresh Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  HM.Positions.HMPositionsFamily HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalTelescope HM.Positions.HMPositionsRulePayload
  HM.Positions.HMPositionsRulePhase Store Substitution.Substitution Unification.Unification
  HM.Lexical.HMLexical HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalReplay
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsInduction HM.Constraints.HMConstraintsLocalPrincipal
  HM.Positions.HMPositionsSaved HM.Positions.HMPositionsRawContext
  HM.Reconstruction.HMReconstructionLinearFrameOrigin
  HM.Reconstruction.HMReconstructionConditionalPrincipalInput
  HM.Reconstruction.HMReconstructionRootResult HM.Lexical.HMLexicalGroundReflection
  Pure.Uniform.PureUniformStructural
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  HM.Reconstruction.HMReconstructionConditionalPrincipalInputCombined
  tests.HMCoverPrincipalBridge HM.Positions.HMPositionsRuleLiteral
  HM.Positions.HMPositionsRuleReads HM.Invariant.HMInvariantPrincipal
  HM.Invariant.HMInvariantCompose HM.Invariant.HMInvariantFrameSupport
  HM.Invariant.HMInvariantMatcher HM.Invariant.HMInvariantFinal
  HM.Cover.HMCover HM.Cover.HMCoverFinal.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.
Import ListNotations.

Require Import tests.HMPositionsSavedHistory.
Require Import HM.Lexical.HMLexicalSuppliedFrames.
Require Import Substitution.SubstitutionCanonical.
Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.

(** * Индексированный инвариант при чтении имён каноническим входом *)

(** Минимальное семейство для атома с предоставленным контекстом.
    Оно само не проверяет форму стека и не требует, чтобы вход [alpha]
    раскрывал сырой [ns]. Открытый протокол дополнительно связывает его
    целевое чтение с ключами кадров. *)
Definition hm_open_indexed_family (local : RF.context)
    (e ns t : runtime_term) old level alpha rho : guided_indexed_family :=
  guided_indexed_reachable
    (Guided_indexed_goal Empty_set (local ++ hm_context) closed_environment
      old level alpha rho (typeof e ns t)).

(** Локальный контракт как свойство полной позиции; для остальных фаз
    дополнительного обязательства нет. *)
Definition hm_complete_position_local (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx env old level alpha rho g =>
      match g in RF.goal C return environment C -> Prop with
      | RF.GRule q n a d k => fun env' =>
          guided_indexed_local_rule q n a d k ctx env' old level alpha rho
      | _ => fun _ => True
      end env
  | _ => True
  end.

(** Для индексированного инварианта достаточно доказать локальный контракт
    на буквальной позиции [type_let]. Здесь используется только транспорт
    позиции по равенству; существование успешного ответа не предполагается. *)
Theorem hm_complete_literal_local_suffices :
    forall (A : guided_indexed_family),
    (forall p, A p -> hm_complete_literal_position p) ->
    (forall base ctx
      (env : environment
        (option (option (option (option (option (option base)))))))
      old level alpha rho,
      A
        (Guided_indexed_goal _ ctx env old level alpha rho
          (hm_complete_literal_rule base)) ->
      hm_complete_position_local
        (Guided_indexed_goal _ ctx env old level alpha rho
          (hm_complete_literal_rule base))) ->
    guided_indexed_invariant A.
Proof.
  intros A Shape LiteralLocal.
  unfold guided_indexed_invariant.
  intros B ctx env old level alpha rho q n a d k Reach.
  pose proof (Shape _ Reach) as [_ [_ Package]].
  destruct (hm_complete_literal_position_unpack B ctx env old level alpha rho
    _ Package) as (base & env' & Position).
  rewrite Position in Reach.
  pose proof (LiteralLocal base ctx env' old level alpha rho Reach)
    as Local.
  rewrite <- Position in Local. exact Local.
Qed.

(** Из сырой корректности, линейного происхождения и чтения в [alpha]
    извлекаются общие кадры и их список ключей. Лемма не предполагает
    достижимости отдельно: эти свойства поставляет инвариант позиции.
    Ground-форма образа выражения выводится из данного чистого вывода
    запроса, а не предполагается для исходного runtime-терма. *)
Theorem hm_complete_reachable_principal_bounds :
    forall B ctx (env : environment B) old level alpha rho
      (expr ns typ : term B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      k bound hq rq rk,
    let position :=
      (Guided_indexed_goal B ctx env old level alpha rho
        (RF.GRule (RF.GAtom hm_typeof (args3 expr ns typ)) n a d k)) in
    hm_raw_position_wf position ->
    symbolic_canonical_shape old alpha ->
    hm_application_position_linear_origin position ->
    hm_saved_origin position ->
    scoped_instance rho -> guided_absorbs rho alpha ->
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))) ->
    exists names locals frames pi delta start out hpi rpi bpi,
      ctx = locals ++ hm_context /\
      hm_application_linear_origin names locals /\
      hm_layout_stack_linear frames /\
      (forall theta,
        hm_constraint_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_observed_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_lexical_stack names
          (marked_solution_context theta (marked_translate_context locals))) /\
      subst_logical alpha (apply_bound_env env ns) = hm_names names /\
      hm_ground_expression (subst_logical rho (apply_bound_env env expr)) /\
      old + n <= start /\
      ids_below start (apply_bound_env env expr) /\
      ids_below start (apply_bound_env env typ) /\
      (forall x, In x (hm_observed_frames_support frames) -> fst x < start) /\
      scoped_instance pi /\ scoped_instance delta /\
      guided_absorbs pi alpha /\
      SI.symbolic_factor (old + n) rho pi delta /\
      hm_layout_expr frames (subst_logical rho (apply_bound_env env expr))
        (apply_bound_env env typ) start level out /\
      subst_logical pi (apply_bound_env env expr) = subst_logical rho (apply_bound_env env expr) /\
      equations_model pi (hm_layout_work out) /\
      (forall model, scoped_instance model -> guided_absorbs model alpha ->
        equations_model model
          ((apply_bound_env env expr, subst_logical rho (apply_bound_env env expr)) ::
            hm_layout_work out) ->
        exists residual, scoped_instance residual /\
          SI.symbolic_factor (old + n) model pi residual) /\
      old + n <= bpi /\ start <= bpi /\ rpi < S (Nat.max rq rk) /\
      ranked_uniform hpi rpi bpi level
        (marked_solution_context pi (marked_translate_context ctx)) B
        (solution_environment pi env)
        (marked_solution_goal pi
          (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))).
Proof.
  intros B ctx env old level alpha rho expr ns typ n a d k bound hq rq rk.
  cbn zeta. intros Raw Canon LinearOrigin SavedOrigin Scoped Abs Source.
  destruct (hm_application_origin_common_frames _ LinearOrigin)
    as (names & locals & frames & Context & Origin & Linear & Stacks).
  cbn [hm_family_position_context] in Context.
  destruct SavedOrigin as (savedNames & savedLocals & SavedContext &
    SavedOrigin & pending & Focus).
  cbn [hm_saved_goal hm_saved_target hm_family_position_context] in
    Focus, SavedContext.
  destruct Focus as (key & b & savedTyp & Pending & Shape & Key & Query & Cont).
  destruct (proj1 Query eq_refl) as (value & result & SavedHead).
  assert (Locals : locals = savedLocals).
  { apply app_inv_tail with (l := hm_context). congruence. }
  subst savedLocals.
  assert (NamesEqual : names = savedNames).
  { eapply hm_application_fact_stack_names_unique.
    - apply hm_application_raw_solution_fact_stack with (theta := rho).
      apply hm_family_origin_is_raw, hm_application_linear_origin_origin.
      exact Origin.
    - apply hm_application_raw_solution_fact_stack with (theta := rho).
      now apply hm_family_origin_is_raw. }
  subst savedNames.
  assert (Names : subst_logical alpha (apply_bound_env env ns) = hm_names names).
  { cbn [args3 apply_bound_env subst_logical] in SavedHead. now inversion SavedHead. }
  cbn [hm_raw_position_wf RF.goal_wf] in Raw.
  destruct Raw as (RawContext & RawEnv & RawGoal & _).
  assert (Ground : hm_ground_expression (subst_logical rho (apply_bound_env env expr))).
  { eapply hm_application_source_expression_ground; eauto.
    exact (proj2 (proj2 (Stacks rho))). }
  destruct (hm_complete_common_stack_principal_bounds B env ctx
    locals expr ns typ old n level alpha rho names frames bound hq rq rk
    RawContext RawEnv RawGoal Canon Scoped Abs Context Linear
    (fun theta => proj1 (Stacks theta))
    (fun theta => proj1 (proj2 (Stacks theta)))
    (fun theta => proj2 (proj2 (Stacks theta))) Names Ground Source)
    as (pi & delta & start & out & hpi & rpi & bpi & Rest).
  exists names, locals, frames, pi, delta, start, out, hpi, rpi, bpi.
  split; [exact Context|]. split; [exact Origin|]. split; [exact Linear|].
  split; [exact Stacks|]. split; [exact Names|]. split; [exact Ground|exact Rest].
Qed.

(** Начальный список ключей читается именно каноническим входом.
    Это допускает сырой alias, разрешённый исходным хранилищем. *)
Lemma hm_complete_open_saved_root :
    forall local e ns t keys old level alpha rho,
    hm_supplied_stack keys local ->
    subst_logical alpha ns = hm_names keys ->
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
    + intros _. exists (subst_logical alpha e), (subst_logical alpha t).
      repeat rewrite apply_bound_env_runtime. cbn [args3 subst_logical].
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
  repeat rewrite apply_bound_env_runtime in At.
  cbn [args3 subst_logical] in At. rewrite X in At.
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

(** Локальный контракт буквальной позиции собирается из одного набора
    кадров и одного принципиального решения исходного чистого запроса.
    Выбранные кадры остаются общими при переходе к композиции; свежесть
    слота относительно их поддержки нужна при построении продолжения. *)
Theorem hm_complete_literal_local :
    forall root,
    ~ hm_complete_position_is_rule root ->
    (forall p, guided_indexed_reachable root p -> hm_complete_position_shape p) ->
    (forall p, guided_indexed_reachable root p -> hm_saved_origin p) ->
    forall B ctx (env : environment (hm_cover_let_binders B)) old level alpha rho,
    guided_indexed_reachable root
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
    (apply_bound_env env v5) (subst_logical rho (apply_bound_env env v5))
    PiScoped DeltaScoped PiAbs Factor PiExpr Model Principal)
    as (TauScoped & TauAbs & TauFactor & TauExpr & TauModel & TauPrincipal).
  set (tau := fun x => subst_logical pi (alpha x)) in *.
  assert (TauQuery : ranked_uniform hpi rpi bpi level
    (marked_solution_context tau (marked_translate_context ctx)) _
    (solution_environment tau env)
    (marked_solution_goal tau (marked_translate_goal (@hm_cover_let_query B)))).
  { eapply hm_complete_absorbing_ranked_composition; [exact PiAbs|exact QueryPi]. }
  assert (TauPlus : equations_model tau
    ((apply_bound_env env v5, subst_logical rho (apply_bound_env env v5)) ::
      hm_layout_work layout)).
  { constructor; [|exact TauModel].
    change (subst_logical tau (apply_bound_env env v5) =
      subst_logical tau (subst_logical rho (apply_bound_env env v5))).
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
    (subst_logical rho (apply_bound_env env v5)) slot (LVar slot) start layout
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
    subst_logical alpha ns = hm_names keys ->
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
  assert (Path : forall p, guided_indexed_reachable root p ->
    hm_complete_position_shape p).
  { now apply hm_complete_position_shape_path. }
  assert (Saved : forall p, guided_indexed_reachable root p -> hm_saved_origin p).
  { apply hm_saved_origin_path.
    - exact (hm_shape_canonical _ Root).
    - unfold root. eapply hm_complete_open_saved_root; eauto.
    - intros p P. exact (hm_shape_fresh _ (Path p P)). }
  apply hm_complete_literal_local_suffices.
  - intros p P. exact (hm_shape_literal _ (Path p P)).
  - intros. eapply hm_complete_literal_local; eauto. unfold root. exact (fun x => x).
Qed.
