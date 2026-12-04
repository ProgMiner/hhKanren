From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsObservation
  HM.Cover.HMCover HM.Cover.HMCoverPerUse
  HM.Cover.HMCoverLawUse HM.Cover.HMCoverOpening
  HM.Cover.HMCoverGeneralization HM.Cover.HMCoverEncoding
  Unification.Unification Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.

(** * Замена одного реального использования HM-закона *)

(** Предыдущие построения собираются на одном фактическом обратном фокусе:
    извлекается модель соответствующего layout и открывается именно
    производная с данным matcher и полным контекстом. Принципиальность
    расширенной системы, корректность наблюдаемого стека и остальные
    перечисленные ниже условия остаются предпосылками этой сборки. *)

(** Каждый конкретный обратный вывод сохранённого [let]-закона заменяется
    обратным выводом буквальной производной ранга ноль с той же головой.
    Модель, граница кодирования, остаток и вектор свидетелей строятся в
    доказательстве; ни один из них не задаётся готовым ответом поиска.

    Условия лексического стека и удаления поздних кадров относятся к
    конкретному фокусу. Эта теорема не заявляет пока, что они сохраняются
    для каждого узла произвольного вывода продолжения. *)
Theorem hm_cover_real_law_use_replace :
    forall B C (env : environment (hm_cover_let_binders B))
      (law_env : environment C) ctx later names actual frames
      law key value p target h r n current source
      old old_level alpha rho pi delta mu gamma slot start layout
      vs a' d' matching factor_bound initial mctx,
    hm_lexical_stack names actual ->
    (forall c, In c later ->
      exists k, ~ In k names /\
        hm_environment_keyed_tree k (marked_env c) (marked_body c)) ->
    HMConstraintsExtraction.hm_lexical_law_at names key value law_env law ->
    ranked_uniform_back h r n current
      (later ++ actual ++
        marked_solution_context source (marked_translate_context hm_context))
      C law_env law p target ->
    hm_layout_wellscoped frames value ->
    hm_layout_expr frames value (LVar slot) start old_level layout ->
    old_level <= current -> snd slot = old_level ->
    fst slot < start ->
    ~ In slot (hm_observed_frames_support frames) ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    scoped_instance rho ->
    symbolic_canonical_shape (fst slot) alpha -> guided_absorbs rho alpha ->
    hm_observed_stack rho names frames actual ->
    (exists context_bound,
      context_wf context_bound old_level (erase_context actual)) ->
    hm_layout_stack_linear frames ->
    ids_below (fst slot) (apply_bound_env env v5) ->
    subst_logical rho (apply_bound_env env v5) = value ->
    RulePreparationSymbolic.symbolic_prepare old old_level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    guided_fresh_frame old 1 old_level mu ->
    SI.symbolic_factor old mu alpha mu ->
    ids_below old (apply_bound_env env v3) ->
    subst_logical alpha (apply_bound_env env v3) = hm_names names ->
    subst_logical mu (apply_bound_env env v5) = value ->
    env (Some None) = EVar key -> apply_bound_env env v0 = LVar slot ->
    RF.context_wf (fst slot) old_level ctx ->
    fst slot < factor_bound ->
    SI.symbolic_factor factor_bound rho pi delta ->
    SI.symbolic_factor factor_bound pi mu gamma ->
    (forall model, scoped_instance model -> guided_absorbs model alpha ->
      equations_model model
        ((apply_bound_env env v5, value) :: hm_layout_work layout) ->
      exists epsilon, scoped_instance epsilon /\
        SI.symbolic_factor factor_bound model pi epsilon) ->
    exists bound,
      initial <= bound /\
      ranked_uniform_back
        (length (hm_cover_quantified mu
          (fun y => StoreImpl.lookup y matching) env (@hm_cover_let_query B)
          a' d' vs ctx))
        0 bound current mctx _
        (solution_environment (fun x => subst_logical delta (gamma x)) env)
        (marked_solution_clause (fun x => subst_logical delta (gamma x))
          (marked_translate_clause
            (SG.symbolic_derived mu (fun y => StoreImpl.lookup y matching) env
              (@hm_cover_let_query B) a' d' vs ctx)))
        p target.
Proof.
  intros B C env law_env ctx later names actual frames law key value p target
    h r n current source old old_level alpha rho pi delta mu gamma slot start
    layout vs a' d' matching factor_bound initial mctx Stack Later Law Back Scope
    Layout Level SlotLevel SlotStart SlotFresh Frames Scoped Canon Abs Observed
    ObservedWF Linear ExprBound RhoExpr Prepare Matcher Fresh AlphaFactor NamesBound
    Names MuExpr Key Slot ContextWF FactorBound FactorRho FactorGamma Principal.
  destruct (hm_cover_fixed_law_rhs_replay h r n current source later names actual
    C law_env law key value p target Stack Later Law Back)
    as (witness & hb & Ground & Witness & Height & Pred & Head & RHS).
  destruct Witness as [WitnessIDs WitnessLevel].
  destruct (hm_cover_actual_derived_rank_zero_context B env old old_level alpha
    vs a' d' matching mu value names key slot ctx rho witness Prepare Matcher Fresh
    AlphaFactor NamesBound Names MuExpr Ground Key Slot ContextWF)
    as [base [FreshWitness RankZero]].
  set (new_slot := (start, current)).
  set (new_start := S start).
  assert (NewFresh : ~ In new_slot (hm_observed_frames_support frames)).
  { intro Used. specialize (Frames new_slot Used). unfold new_slot in Frames.
    simpl in Frames. lia. }
  assert (BothBounds : forall x, In x (hm_observed_frames_support frames) ->
    fst x < start /\ fst x < new_start).
  { intros x Used. specialize (Frames x Used). unfold new_start. lia. }
  destruct (hm_cover_per_use_encoded_model source hb r n current rho alpha names
    frames actual value witness slot start old_level layout new_slot new_start base
    Scope Ground Layout Level SlotLevel ltac:(reflexivity) SlotStart
    ltac:(unfold new_slot, new_start; simpl; lia) SlotFresh NewFresh BothBounds
    Scoped WitnessLevel Canon Abs Observed ObservedWF Stack Linear RHS)
    as (model & codes & ModelScoped & Same & ModelAbs & ModelW & Outside &
      Encoded & Decode).
  assert (Frozen : equations_model model
    ((apply_bound_env env v5, value) :: hm_layout_work layout)).
  { eapply hm_cover_model_preserves_ground_expression; eauto. }
  destruct (Principal model ModelScoped ModelAbs Frozen)
    as [epsilon [EpsilonScoped ModelFactor]].
  assert (Output :
    hm_cover_decode base codes (subst_logical epsilon (subst_logical gamma (mu slot))) =
      witness).
  { rewrite (FactorGamma slot FactorBound), (ModelFactor slot FactorBound).
    now apply Decode. }
  subst p target.
  eapply RankZero with (factor_bound := factor_bound)
    (model := model) (pi := pi) (epsilon := epsilon)
    (delta := delta) (gamma := gamma) (codes := codes).
  - lia.
  - exact Same.
  - exact ModelFactor.
  - exact FactorRho.
  - exact FactorGamma.
  - exact WitnessLevel.
  - exact Output.
Qed.
