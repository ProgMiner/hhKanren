From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformTransport
  Pure.Uniform.PureUniformObservations Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.RuleTranslationContext
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Certificate.RuleReductionCertificateFinite
  Rule.Reduction.Demand.RuleReductionDemandAnnotations.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.
Module RSound := RuleTranslationContext.
Module RSI := RuleSearchInvariants.
Module Sched := RuleSearchScheduling.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.
Module Cert := RuleReductionCertificateFinite.
Module Trace := RuleReductionSyntacticTrace.
Module Demand := RuleReductionDemandAnnotations.

(** * Фактическая производная и аннотированная потребность

    Эта лемма не повторяет общую теорему полноты. Она изолирует следующий
    шаг её ветви [GRule]: по уже построенному сертификату запроса и исходному
    символическому инварианту строятся фактический контекст продолжения,
    согласованное решение и конечный размеченный чистый вывод.

    Сертификат запроса — локальная посылка этой леммы, которую при попытке
    общей индукции надлежало бы обосновать отдельно. Сертификат продолжения
    и его существование не предполагаются и не выводятся. Число обращений к
    производной не объявляется убывающим.
    Это локальный мост, отличный от условного глобального пути полноты по
    ранговому контракту и допустимости matching: ни одна из этих посылок не
    заменяется здесь простым существованием размеченного вывода. *)

(** Фактический ответ запроса индуцирует чистый вывод и аннотацию для ровно
    той производной, которую построит [resume_rule]. Полученная граница
    [proof_bound] может быть больше счётчика ответа; все старые имена
    факторизуются независимо от уровня. Доказательство превращает сертификат
    запроса в фактическую выдачу, получает корректность и факторизацию её
    состояния, применяет символический инвариант к производной и размечает
    полученный чистый вывод продолжения. Последний не является сертификатом
    поиска продолжения. *)
Theorem forward_query_to_annotated_continuation :
  forall B0 (root : RF.goal B0) program B (ctx : RF.context)
    (env : environment B) level (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) s rho h (S : store_normalizes (store s))
    vs a' d' sigma prepared mid,
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
  matching_well_formed (RS.RLeaf ctx env level (RF.GRule q n a d k) s) ->
  store_model rho (store s) -> scoped_instance rho ->
  bounded_uniform (Datatypes.S h) (next_id s) level
    (solution_context rho (RSound.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RT.translate_goal (RF.GRule q n a d k))) ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared) ->
  Cert.finite_certificate (RS.RLeaf ctx env level q prepared) mid ->
  represents_below (next_id prepared) rho mid ->
  exists (Smid : store_normalizes (store mid)) residual proof_bound height count,
  let dc := {| RF.closure_binders := B;
    RF.closure_clause := RD.derive_ctx mid Smid env q a' d' vs sigma ctx;
    RF.closure_env := env |} in
  next_id prepared = next_id s + n /\
  next_id prepared <= next_id mid /\
  next_id prepared <= proof_bound /\
  next_id s <= next_id mid /\
  scoped_instance residual /\ store_model residual (store mid) /\
  same_below (next_id s) rho residual /\
  RS.leaf_wf (dc :: ctx) env level k mid /\
  matching_well_formed (RS.RLeaf (dc :: ctx) env level k mid) /\
  symbolic_reachable root program (Symbolic_goal B k) /\
  symbolic_context_reachable root program (dc :: ctx) /\
  bounded_uniform height proof_bound level
    (solution_context residual (RSound.translate_context (dc :: ctx))) B
    (solution_environment residual env) (solution_goal residual (RT.translate_goal k)) /\
  Demand.demand_uniform proof_bound level
    ((true, solution_closure residual (RSound.translate_closure dc)) ::
      map (fun c => (false, c))
        (solution_context residual (RSound.translate_context ctx)))
    B (solution_environment residual env)
    (solution_goal residual (RT.translate_goal k)) count.
Proof.
  intros B0 root program B ctx env level q n a d k s rho h S
    vs a' d' sigma prepared mid Invariant Reach Ctx W Match M SC U Prepare
    QueryCert QueryRep.
  destruct (rule_prepared_query_bounded h _ ctx env level q n a d k s S
    vs a' d' sigma prepared rho W Prepare M U) as [QueryW [QueryM QueryU]].
  set (rc := Sched.prepared_rule_continuation B ctx env level q a' d' vs sigma k).
  assert (Enter : RS.step (RS.RLeaf ctx env level (RF.GRule q n a d k) s)
    RS.RTick (RS.RRunning (RS.RPrepare ctx env level q n a d k s))).
  { apply RS.Step_rule_enter. }
  pose proof (matching_well_formed_step _ _ _ Match Enter) as Ready.
  assert (PrepareStep : RS.step (RS.RPrepare ctx env level q n a d k s)
    RS.RTick (RS.RRunning (RS.RRuleProduct (RS.RLeaf ctx env level q prepared) rc))).
  { unfold rc, Sched.prepared_rule_continuation.
    eapply RS.Step_prepare_success; exact Prepare. }
  pose proof (matching_well_formed_step _ _ _ Ready PrepareStep) as ProductGood.
  assert (ProductW : RSI.tree_structural (next_id s)
    (RS.RRuleProduct (RS.RLeaf ctx env level q prepared) rc)).
  { unfold rc, Sched.prepared_rule_continuation.
    eapply RSI.prepare_success_structural; [exact W|lia|exact Prepare]. }
  pose proof (Cert.finite_certificate_emits _ _ QueryCert) as Emission.
  destruct (Trace.emits_reaches _ _ Emission) as [qu [qn [QueryPath QueryStep]]].
  pose proof (Sched.tree_structural_reaches _ _ _
    (RSI.leaf_structural_initial _ _ _ _ _ _ QueryW) QueryPath) as QueryStructural.
  destruct (RSI.structural_step qu (RS.RAnswer mid) qn (next_id prepared)
    QueryStructural QueryStep) as [_ [MidW MidBound]].
  pose proof (proj1 (proj2 MidW)) as Smid.
  destruct (RS.prepare_state_invariant _ level s S env q n a d vs a' d'
    sigma prepared (proj1 W) Prepare) as [_ [PreparedNext PreparedStore]].
  destruct (rule_query_answer_single_factor (next_id s) prepared mid rho Smid
    ltac:(lia) QueryRep) as [residual [ResidualScoped [ResidualModel Factor]]].
  destruct (Sched.structural_execution_exists _ _
    (RSI.leaf_structural_initial _ _ _ _ _ _ QueryW)) as [qt QueryExec].
  pose proof (Cert.finite_certificate_answer _ _ _ QueryCert QueryExec) as QueryIn.
  destruct (rule_query_answer_uniform _ ctx env level q prepared mid qt Smid
    QueryW QueryExec QueryIn) as [proof_bound [QueryBound QueryUniform]].
  pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends
    _ ctx env level q prepared qu mid qn QueryPath QueryStep) as ExtPrepared.
  assert (ExtInitial : lookup_extends (store s) (store mid)).
  { rewrite <- PreparedStore. exact ExtPrepared. }
  assert (InitialScoped : scoped_instance (normal_substitution (store s) S)).
  { apply SubstitutionNormal.normal_substitution_scoped.
    exact (proj2 (proj2 (proj1 W))). }
  assert (MidScoped : scoped_instance (normal_substitution (store mid) Smid)).
  { apply SubstitutionNormal.normal_substitution_scoped.
    exact (proj2 (proj2 MidW)). }
  pose proof (canonical_query_compatible (next_id s) s mid S Smid ExtInitial)
    as InitialFactor.
  pose proof (symbolic_prepare_prepare _ level s S env q n a d vs a' d'
    sigma prepared Prepare) as SymbolicPrepare.
  pose proof (Invariant _ q n a d k ctx env (next_id s) level Reach Ctx
    (proj1 (proj2 W)) (proj1 (proj2 (proj2 W))) (proj2 (proj2 (proj2 W))))
    as Local.
  pose proof ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U) as Source.
  pose proof (uniform_and_observation _ _ _ _ _ _ Source) as SrcAnd.
  simpl in SrcAnd. destruct SrcAnd as [_ SrcImplies].
  pose proof (uniform_implies_observation _ _ _ _ _ _ SrcImplies) as Law.
  simpl in Law.
  assert (LawRaised : uniform proof_bound level
    (solution_context rho
      ({| PF.closure_binders := B;
          PF.closure_clause := RT.law n (RT.translate_goal a)
            (RT.translate_clause d); PF.closure_env := env |} ::
        RSound.translate_context ctx)) B
    (solution_environment rho env) (solution_goal rho (RT.translate_goal k))).
  { eapply (proj1 lifting_uniform_bound_mutual); [exact Law|lia]. }
  pose proof (Local (normal_substitution (store s) S) vs a' d' sigma
    InitialScoped SymbolicPrepare proof_bound rho
    (normal_substitution (store mid) Smid) residual SC MidScoped
    ResidualScoped InitialFactor Factor QueryUniform LawRaised) as DerivedUniform.
  set (dc := {| RF.closure_binders := B;
    RF.closure_clause := RD.derive_ctx mid Smid env q a' d' vs sigma ctx;
    RF.closure_env := env |}).
  assert (KWF : PF.goal_wf (next_id s) level (RT.translate_goal k)).
  { apply (proj2 (proj1 RT.translate_wf _ k _ _)).
    destruct W as [State [CW [EW [QW [AW [DW KW]]]]]]. exact KW. }
  assert (ActualUniform : uniform proof_bound level
    (solution_context residual (RSound.translate_context (dc :: ctx))) B
    (solution_environment residual env) (solution_goal residual (RT.translate_goal k))).
  { unfold dc. cbn [RSound.translate_context RSound.translate_closure].
    rewrite <- (SG.symbolic_derived_derive_ctx _ mid Smid env q a' d' vs sigma ctx).
    eapply symbolic_continuation_absorb_store with
      (old := next_id s) (st := store mid) (S := Smid).
    - apply RSound.translate_context_wf. exact (proj1 (proj2 W)).
    - exact (proj1 (proj2 (proj2 W))).
    - exact KWF.
    - exact ResidualModel.
    - exact DerivedUniform. }
  destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ ActualUniform)
    as [height ActualBounded].
  assert (ContinuationReach : symbolic_reachable root program (Symbolic_goal B k)).
  { eapply Reach_child; [exact Reach|apply Child_rule_continuation]. }
  assert (DerivedReach : symbolic_reachable root program
    (Symbolic_clause B (RF.closure_clause dc))).
  { unfold dc; simpl. eapply symbolic_reachable_derive_ctx;
      [exact Reach|exact Ctx|exact (proj1 (proj2 W))
      |exact (proj1 (proj2 (proj2 W)))|exact (proj2 (proj2 (proj2 W)))
      |exact InitialScoped|exact MidScoped|exact InitialFactor|exact Prepare]. }
  assert (ContinuationCtx : symbolic_context_reachable root program (dc :: ctx)).
  { intros c [Eq|In]; [subst c; exact DerivedReach|now apply Ctx]. }
  assert (ContinuationGood : matching_well_formed
    (RS.RLeaf (dc :: ctx) env level k mid)).
  { change (matching_well_formed (RS.resume_rule rc mid Smid)).
    eapply matching_well_formed_rule_product_resume;
      [exact ProductW|exact ProductGood|exact QueryExec|exact QueryIn]. }
  pose proof (proj1 (Sched.rule_product_fair_ready_of_structural
    _ _ _ ProductW qu QueryPath mid qn QueryStep Smid)) as ContinuationReady.
  pose proof (ContinuationReady _ (RS.Reaches_refl _)) as ContinuationW.
  change (RS.leaf_wf (dc :: ctx) env level k mid) in ContinuationW.
  assert (SameOld : same_below (next_id s) rho residual).
  { eapply rule_query_factor_same_below; [exact ResidualModel|exact Factor]. }
  change (uniform proof_bound level
    (solution_closure residual (RSound.translate_closure dc) ::
      solution_context residual (RSound.translate_context ctx)) B
    (solution_environment residual env) (solution_goal residual (RT.translate_goal k)))
    in ActualUniform.
  destruct (Demand.derived_context_has_demand _ _ _ _ _ _ _ ActualUniform)
    as [count Annotated].
  exists Smid, residual, proof_bound, height, count.
  cbn zeta.
  split; [exact PreparedNext|]. split; [exact MidBound|].
  split; [exact QueryBound|]. split; [lia|].
  split; [exact ResidualScoped|].
  split; [exact ResidualModel|]. split; [exact SameOld|].
  split; [exact ContinuationW|]. split; [exact ContinuationGood|].
  split; [exact ContinuationReach|]. split; [exact ContinuationCtx|].
  split; [exact ActualBounded|exact Annotated].
Qed.

(** Композиция двух конкретных подсертификатов сохраняет представление
    исходного решения на всех старых идентификаторах независимо от уровня.
    Это правило сборки для взаимной индукции, а не предположение о том, что
    сертификаты существуют. Представление переносится транзитивно через
    согласие подстановок на старых идентификаторах; сертификат собирается
    правилом [finite_certificate_forward]. *)
Lemma forward_certificates_represent :
  forall B ctx (env : environment B) level (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) s rho (S : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    residual out,
  RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared) ->
  next_id s <= next_id mid ->
  same_below (next_id s) rho residual ->
  Cert.finite_certificate (RS.RLeaf ctx env level q prepared) mid ->
  Cert.finite_certificate
    (RS.resume_rule (Sched.prepared_rule_continuation
      B ctx env level q a' d' vs sigma k) mid Smid) out ->
  represents_below (next_id mid) residual out ->
  Cert.finite_certificate (RS.RLeaf ctx env level (RF.GRule q n a d k) s) out /\
  represents_below (next_id s) rho out.
Proof.
  intros B ctx env level q n a d k s rho S vs a' d' sigma prepared mid Smid
    residual out W Prep Bound Same Query Continue Rep.
  split.
  - eapply Cert.finite_certificate_forward; eauto.
  - eapply represents_below_same_trans; eauto.
Qed.
