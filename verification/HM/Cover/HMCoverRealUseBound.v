From Stdlib Require Import List Arith.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalLookup
  HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsObservation HM.Cover.HMCover
  HM.Cover.HMCoverGeneralization HM.Cover.HMCoverRealUse
  HM.Cover.HMCoverActualRebound HM.Cover.HMCoverLawUse
  Unification.Unification
  Rule.Reduction.Ranked.RuleReductionRankedUniform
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

(** * Реальное использование на исходной границе *)

(** Замена отдельного использования уже построена на некоторой конечной
    границе. Для включения её в парный вывод требуется вернуться к
    исходной границе: фактная форма производной позволяет это сделать,
    когда её конечная голова допустима. Допустимость ключа ниже задаётся
    явно, а остальные условия локальной замены сохраняются. *)

(** Фокус старого закона переносится в буквальную производную ранга ноль
    без увеличения границы исходного вывода. Допустимость типа берётся из
    реального фокуса, а допустимость eigen-ключа требуется отдельно. *)
Theorem hm_cover_real_use_at_source_bound :
    forall B C (env : environment (hm_cover_let_binders B))
      (law_env : environment C) ctx later names actual frames
      law key value p target h r n current source
      old old_level alpha rho pi delta mu gamma slot start layout
      vs a' d' matching factor_bound mctx,
    hm_lexical_stack names actual ->
    (forall c, In c later ->
      exists k, ~ In k names /\
        hm_environment_keyed_tree k (marked_env c) (marked_body c)) ->
    HMConstraintsExtraction.hm_lexical_law_at names key value law_env law ->
    ranked_uniform_back h r n current
      (later ++ actual ++
        marked_solution_context source (marked_translate_context hm_context))
      C law_env law p target ->
    runtime_term_wf n current (EVar key) ->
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
    ranked_uniform_back
      (length (hm_cover_quantified mu
        (fun y => StoreImpl.lookup y matching) env (@hm_cover_let_query B)
        a' d' vs ctx))
      0 n current mctx _
      (solution_environment (fun x => subst_logical delta (gamma x)) env)
      (marked_solution_clause (fun x => subst_logical delta (gamma x))
        (marked_translate_clause
          (SG.symbolic_derived mu (fun y => StoreImpl.lookup y matching) env
            (@hm_cover_let_query B) a' d' vs ctx)))
      p target.
Proof.
  intros B C env law_env ctx later names actual frames law key value p target
    h r n current source old old_level alpha rho pi delta mu gamma slot start
    layout vs a' d' matching factor_bound mctx Stack Later Law Back KeyValid Scope
    Layout Level SlotLevel SlotStart SlotFresh Frames Scoped Canon Abs Observed
    ObservedWF Linear ExprBound RhoExpr Prepare Matcher Fresh AlphaFactor NamesBound
    Names MuExpr Key Slot ContextWF FactorBound FactorRho FactorGamma Principal.
  assert (Target : runtime_term_wf n current target).
  { destruct (hm_cover_fixed_law_rhs_replay h r n current source later names
      actual C law_env law key value p target Stack Later Law Back)
      as (witness & hb & Ground & Witness & Height & Pred & Head & RHS).
    subst target. destruct KeyValid as [KeyIDs KeyScope].
    destruct Witness as [TypeIDs TypeScope].
    split; [apply ids_below_pair; auto|simpl; auto]. }
  destruct (hm_cover_real_law_use_replace B C env law_env ctx later names actual
    frames law key value p target h r n current source old old_level alpha rho pi
    delta mu gamma slot start layout vs a' d' matching factor_bound n mctx
    Stack Later Law Back Scope Layout Level SlotLevel SlotStart SlotFresh Frames
    Scoped Canon Abs Observed ObservedWF Linear ExprBound RhoExpr Prepare Matcher
    Fresh AlphaFactor NamesBound Names MuExpr Key Slot ContextWF FactorBound
    FactorRho FactorGamma Principal) as (bound & Above & Result).
  eapply hm_cover_actual_derived_rebound; eauto.
Qed.
