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
  HM.Invariant.HMInvariantPrincipal HM.Invariant.HMInvariantCompose
  HM.Invariant.HMInvariantFrameSupport HM.Invariant.HMInvariantMatcher
  HM.Cover.HMCover HM.Cover.HMCoverFinal
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.

(** * Сборка локального инварианта минимального семейства

    Здесь соединяются результаты предыдущих глав: достижимость даёт
    корректное и каноническое окружение позиции, общие кадры и локальное
    принципиальное решение; отдельные леммы дают свежесть ключа и точный
    сопоставитель. Поточечный перенос позволяет использовать буквальную
    композицию решения со входом, а теорема о покрытии строит продолжение.

    Полученный локальный контракт для позиции [let] завершает доказательство
    направляемого инварианта минимального индексированного семейства.
    Это внутреннее свойство семейства, а не дополнительная гипотеза
    итоговой HM-теоремы и не утверждение о завершении поиска. *)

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
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment (hm_cover_let_binders B)) old level alpha rho
      names locals,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule B)) ->
    ctx = locals ++ hm_context ->
    hm_application_linear_origin names locals ->
    exists key, env (Some None) = EVar key /\ ~ In key names.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho names locals Reach Context Origin.
  destruct (hm_family_reachable_rule_fresh e t root_old root_level root_alpha
    root_rho _ ctx env old level alpha rho
    (@hm_cover_let_query B) 1 (@hm_cover_let_premise B)
    (@hm_cover_let_binding B) (@hm_cover_let_continuation B) Reach)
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
    forall e t root_old root_level root_alpha root_rho,
    RF.goal_wf root_old root_level (hm_query e t) ->
    symbolic_canonical_shape root_old root_alpha ->
    forall B ctx (env : environment (hm_cover_let_binders B)) old level alpha rho,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule B)) ->
    hm_complete_position_local
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule B)).
Proof.
  intros e t root_old root_level root_alpha root_rho RootWF RootCanon
    B ctx env old level alpha rho Reach.
  cbn [hm_complete_position_local hm_complete_literal_rule].
  unfold guided_indexed_local_rule.
  intros ContextWF EnvWF GoalWF Canon vs a' d' matching Prepare
    bound hq hk rq rk Bound Scoped Abs Query Continuation.
  destruct (hm_complete_reachable_literal_environment_boundary
    e t root_old root_level root_alpha root_rho B ctx env old level alpha rho
    RootWF RootCanon Reach)
    as (slot & Old & SlotLevel & PreWF & PreCanon & Fixed & Avoid &
      Slot & ExprBound).
  destruct (hm_complete_literal_prepare_exact_matcher B env old level alpha slot
    vs a' d' matching EnvWF Canon Slot Fixed Prepare)
    as (Slots & MatchStore & Matcher).
  destruct (hm_complete_reachable_principal_bounds
    e t root_old root_level root_alpha root_rho _ ctx env old level alpha rho
    v5 v3 v0 1 (@hm_cover_let_premise B) (@hm_cover_let_binding B)
    (@hm_cover_let_continuation B) bound hq rq rk
    RootWF RootCanon Reach Scoped Abs Query)
    as (names & locals & frames & pi & delta & start & layout & hpi & rpi &
      bpi & Context & Origin & Linear & Stacks & Names & Ground & Start &
      ExprStart & TypeStart & FramesBound & PiScoped & DeltaScoped & PiAbs &
      Factor & Layout & PiExpr & Model & Principal & PiBound & StartBound &
      RankPi & QueryPi).
  destruct (hm_complete_literal_fresh_key e t root_old root_level root_alpha
    root_rho B ctx env old level alpha rho names locals Reach Context Origin)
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

(** Минимальное индексированное семейство корректного исходного HM-запроса
    удовлетворяет полному направляемому инварианту при канонической форме
    входной подстановки, независимо от того, завершится ли какой-либо
    операционный поиск ответа. Для исходного состояния каноничность далее
    получается из нормальной подстановки его хранилища. *)
Theorem hm_complete_minimal_family_guided_indexed_invariant :
    forall e t root_old root_level root_alpha root_rho,
    RF.goal_wf root_old root_level (hm_query e t) ->
    symbolic_canonical_shape root_old root_alpha ->
    guided_indexed_invariant
      (hm_indexed_family e t root_old root_level root_alpha root_rho).
Proof.
  intros e t root_old root_level root_alpha root_rho RootWF RootCanon.
  apply hm_complete_literal_local_suffices.
  intros base ctx env old level alpha rho Reach.
  eapply hm_complete_literal_local; eauto.
Qed.
