From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsObservation
  HM.Cover.HMCover HM.Cover.HMCoverPrefix
  HM.Cover.Paired.HMCoverPairedBinding HM.Cover.HMCoverRealUseBound
  Unification.Unification Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompleteness.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompleteness.

(** * Действительный фокус в парном стеке *)

(** Здесь абстрактная предпосылка замены связывания заполняется
    конструкцией для действительного использования. Парный стек связывает
    лексическую информацию с наблюдаемыми кадрами ограничений; его
    корректность, линейность, факторизации и принципиальность по-прежнему
    задаются явно. Рекурсивная гипотеза применяется только к меньшим
    выводам, а не к произвольному продолжению. *)

(** Единственная замена атома [binding] строится из действительного
    использования старого закона и принципиальности расширенной системы.
    Корректность исходного стека обеспечивает допустимость eigen-ключа;
    конечный вектор и кодированная модель не входят в предпосылки.

    Индукционная гипотеза касается только меньших выводов типизации RHS
    сохранённых законов и допускает произвольные захваченные подсреды. *)
Theorem hm_cover_paired_real_binding :
    forall B (env : environment (hm_cover_let_binders B))
      ctx prefix keys names actual frames law key value old old_level
      alpha rho pi delta mu gamma slot start layout vs a' d' matching
      factor_bound h r n current arg,
    hm_cover_lexical_prefix (key :: names) keys prefix ->
    hm_lexical_stack names actual -> ~ In key names ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (marked_env law) (marked_body law) ->
    context_wf n current (erase_context
      (prefix ++ law :: actual ++
        marked_solution_context rho (marked_translate_context hm_context))) ->
    hm_layout_wellscoped frames value ->
    hm_layout_expr frames value (LVar slot) start old_level layout ->
    old_level <= current -> snd slot = old_level -> fst slot < start ->
    ~ In slot (hm_observed_frames_support frames) ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    scoped_instance rho ->
    symbolic_canonical_shape (fst slot) alpha -> guided_absorbs rho alpha ->
    hm_observed_stack rho names frames actual ->
    (exists context_bound,
      context_wf context_bound old_level (erase_context actual)) ->
    hm_layout_stack_linear frames ->
    ids_below (fst slot) (instantiate env v5) ->
    instance rho (instantiate env v5) = value ->
    SC.symbolic_prepare old old_level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    guided_fresh_frame old 1 old_level mu ->
    SI.symbolic_factor old mu alpha mu ->
    ids_below old (instantiate env v3) ->
    instance alpha (instantiate env v3) = hm_names names ->
    instance mu (instantiate env v5) = value ->
    env (Some None) = EVar key -> instantiate env v0 = LVar slot ->
    RF.context_wf (fst slot) old_level ctx ->
    fst slot < factor_bound ->
    SI.symbolic_factor factor_bound rho pi delta ->
    SI.symbolic_factor factor_bound pi mu gamma ->
    (forall model, scoped_instance model -> guided_absorbs model alpha ->
      equations_model model
        ((instantiate env v5, value) :: hm_layout_work layout) ->
      exists epsilon, scoped_instance epsilon /\
        SI.symbolic_factor factor_bound model pi epsilon) ->
    let beta := fun x => instance delta (gamma x) in
    let derived := {| marked_binders := hm_cover_let_binders B;
      marked_body := marked_solution_clause beta
        (marked_translate_clause
          (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching) env
            (@hm_cover_let_query B) a' d' vs ctx));
      marked_env := solution_environment beta env |} in
    (forall captured, incl captured (keys ++ key :: names) ->
      forall F, hm_ground_expression F -> forall w k rank, k < h ->
      ranked_uniform k rank n current
        (prefix ++ law :: actual ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names captured) w)) ->
      exists k' rank', rank' <= rank /\
        ranked_uniform k' rank' n current
          (prefix ++ derived :: actual ++
            marked_solution_context rho (marked_translate_context hm_context))
          Empty_set closed_environment
          (MGAtom hm_typeof (args3 F (hm_names captured) w))) ->
    ranked_uniform h r n current
      (prefix ++ law :: actual ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment (MGAtom hm_binding arg) ->
    exists h' r', r' <= r /\
      ranked_uniform h' r' n current
        (prefix ++ derived :: actual ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment (MGAtom hm_binding arg).
Proof.
  intros B env ctx prefix keys names actual frames law key value old old_level
    alpha rho pi delta mu gamma slot start layout vs a' d' matching factor_bound
    h r n current arg Prefix Stack Fresh Law WF Scope Layout Level SlotLevel
    SlotStart SlotFresh Frames Scoped Canon Abs Observed ObservedWF Linear
    ExprBound RhoExpr Prepare Matcher MuFresh AlphaFactor NamesBound Names MuExpr
    Key Slot ContextWF FactorBound FactorRho FactorGamma Principal.
  cbn zeta. intros IH D.
  assert (LawAt : HMLexicalStack.hm_lexical_law_at names key value
    (marked_env law) (marked_body law)).
  { destruct law as [C body lawenv].
    destruct body; cbn [HMConstraintsExtraction.hm_lexical_law_at
      marked_env marked_body] in Law; try contradiction.
    change (hm_ground_expression value /\ forall w,
      hm_lexical_law_instance names key value w
        (extend_environment w lawenv) body).
    exact Law. }
  assert (LexLaw : hm_lexical_law names key (marked_env law) (marked_body law)).
  { eapply HMConstraintsExtraction.hm_lexical_law_at_lexical. exact Law. }
  assert (Keyed : hm_environment_keyed_tree key (marked_env law)
    (marked_body law)).
  { eapply hm_lexical_law_keyed. exact LexLaw. }
  assert (LawWF : closure_wf n current (erase_closure law)).
  { apply Forall_forall with (x := erase_closure law) in WF; [exact WF|].
    apply erase_context_member_forward. apply in_or_app. right. now left. }
  destruct LawWF as [EnvWF ClauseWF].
  assert (KeyValid : proof_term n current (EVar key)).
  { pose proof (hm_keyed_tree_wf_key _ _ _ _ _ _ EnvWF ClauseWF Keyed)
      as [Bound KeyLevel].
    split; [unfold ids_below; simpl; intros i [E|[]]; subst; exact Bound
           |exact KeyLevel]. }
  eapply hm_cover_paired_binding_step
    with (key := key) (value := value); [exact Prefix|exact Stack|exact Fresh|
      exact LawAt| |exact IH|exact D].
  intros hb t Back.
  assert (SourceBack : ranked_uniform_back hb r n current
    ((prefix ++ [law]) ++ actual ++
      marked_solution_context rho (marked_translate_context hm_context))
    (marked_binders law) (marked_env law) (marked_body law) hm_binding t).
  { rewrite <- app_assoc. exact Back. }
  pose proof (hm_cover_real_use_at_source_bound B (marked_binders law) env
    (marked_env law) ctx (prefix ++ [law]) names actual frames
    (marked_body law) key value hm_binding t hb r n current rho
    old old_level alpha rho pi delta mu gamma slot start layout vs a' d'
    matching factor_bound
    (prefix ++
      {| marked_binders := hm_cover_let_binders B;
         marked_body := marked_solution_clause
           (fun x => instance delta (gamma x))
           (marked_translate_clause
             (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching) env
               (@hm_cover_let_query B) a' d' vs ctx));
         marked_env := solution_environment
           (fun x => instance delta (gamma x)) env |}
      :: actual ++ marked_solution_context rho (marked_translate_context hm_context))
    Stack (hm_cover_prefix_later names keys prefix law key Prefix Fresh Keyed)
    Law SourceBack KeyValid Scope Layout Level SlotLevel SlotStart SlotFresh
    Frames Scoped Canon Abs Observed ObservedWF Linear ExprBound RhoExpr Prepare
    Matcher MuFresh AlphaFactor NamesBound Names MuExpr Key Slot ContextWF
    FactorBound FactorRho FactorGamma Principal) as Result.
  eexists. exact Result.
Qed.
