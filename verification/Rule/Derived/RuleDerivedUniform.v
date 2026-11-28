From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge Rule.RuleTranslationContext
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Search.Invariants.RuleSearchInvariantsSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.Invariants.RuleSearchInvariants.
Require Pure.PureSolution.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

Require Export Rule.Derived.RuleDerivedActualWitnesses.

Require Export Rule.Derived.RuleDerivedMatchingBridge.

(** * Замена фактической производной исходным законом

    Здесь доказывается [concrete_forward_uniform], локальное обязательство
    индукции по конечному фактическому ответу. Направление замены важно:
    вывод с производной уже дан, нужен вывод с законом. Для полноты
    потребуется другая стрелка, от закона к производной на выбранном
    ответе запроса; настоящий результат не обеспечивает её. *)

(** Полное локальное обязательство конкретного forward-шага в соответствии
    с определением [concrete_forward_uniform] в разделе синтаксического
    сведения.
    Запрос действительно выдаёт [mid], его uniform-вывод на [mid]
    предоставляется индукционным предположением по меньшей фактической
    субтрассе; продолжение расширяет хранилище до [out]. Отдельный вывод
    запроса на [out] сохраняется для внешней конъюнкции. Формы посылки,
    заключения и вложенных [GRule] не ограничиваются.

    Связь раскрытия производной с исходным законом доказывается обратным
    переносом по телескопу. Свежие логические имена получаются из [prepare],
    а свидетели закрытия извлекаются из фактической обратной цепочки
    производной программной формулы.

    Идея доказательства: замена программной формулы сводится к переносу
    каждой обратной цепочки. Из неё извлекается список свидетелей закрытия;
    параллельная остаточная подстановка переносит вывод запроса с [mid],
    а свежесть и расширение хранилища согласуют контексты и окружения на
    используемых списках имён. Затем исходный закон применяется к
    восстановленным допустимым значениям телескопа. Это локальная теорема
    об одном шаге при явно данных выводах запроса, а не общая теорема о
    существовании конечного чистого ответа. *)
Theorem concrete_forward_uniform_complete :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid
    (Smid : store_normalizes (store mid)) out
    (Sout : store_normalizes (store out)) bound,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RP.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= bound ->
  let rho := normal_substitution (store out) Sout in
  let base := solution_context rho (RuleTranslationContext.translate_context ctx) in
  let ee := solution_environment rho env in
  let derived :=
    {| closure_binders := B;
       closure_clause :=
         RT.translate_clause (RD.derive_ctx mid Smid env q a' d' vs sigma ctx);
       closure_env := env |} in
  let law :=
    {| closure_binders := B;
       closure_clause := RT.law n (RT.translate_goal a) (RT.translate_clause d);
       closure_env := env |} in
  uniform bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleTranslationContext.translate_context ctx))
    B (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RT.translate_goal q)) ->
  uniform bound level base B ee (solution_goal rho (RT.translate_goal q)) ->
  uniform bound level (solution_closure rho derived :: base) B ee
    (solution_goal rho (RT.translate_goal k)) ->
  uniform bound level (solution_closure rho law :: base) B ee
    (solution_goal rho (RT.translate_goal k)).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound WF Prep Emits MidW OutW Ext Bs Bm Bo rho base ee derived law
    MidQuery Query Continue.
  pose proof WF as WF0.
  destruct WF0 as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct OutW as [FreshOut [NormOut ScopedOut]].
  assert (Env0 : environment_wf bound level env).
  { intros b. eapply (runtime_wf_mono (env b) (next_id s) bound level level);
      [exact Bs|lia|apply EW]. }
  assert (K0 : goal_wf bound level (RT.translate_goal k)).
  { apply (proj2 (proj1 RT.translate_wf _ _ _ _)).
    eapply (proj1 RF.formulas_wf_mono _ k (next_id s) bound level level);
      [exact Bs|lia|exact KW]. }
  assert (Law0 : clause_wf bound level
    (RT.law n (RT.translate_goal a) (RT.translate_clause d))).
  { apply (proj2 (RT.law_wf B n _ _ bound level)).
    split.
    - apply (proj2 (proj1 RT.translate_wf _ _ _ _)).
      eapply (proj1 RF.formulas_wf_mono _ a (next_id s) bound level level);
        [exact Bs|lia|exact AW].
    - apply (proj2 (proj2 RT.translate_wf _ _ _ _)).
      eapply (proj2 RF.formulas_wf_mono _ d (next_id s) bound level level);
        [exact Bs|lia|exact DW]. }
  assert (Context0 : context_wf bound level
    (RuleTranslationContext.translate_context ctx)).
  { apply RuleTranslationContext.translate_context_wf.
    eapply (RuleSearchInvariants.context_wf_mono ctx (next_id s) bound
      level level); [exact Bs|lia|exact CW]. }
  assert (BaseW : context_wf bound level base).
  { unfold base, solution_context.
    apply Forall_forall. intros c I.
    apply in_map_iff in I. destruct I as [c0 [<- I]].
    apply Forall_forall with (x := c0) in Context0; [|exact I].
    destruct c0 as [X cl ce]. destruct Context0 as [EC CC].
    unfold solution_closure. simpl in *.
    split.
    - unfold rho.
      pose proof (PureSearchAnswerUniform.answer_environment_wf X ce bound level
        out Sout FreshOut ScopedOut EC) as E.
      rewrite Nat.max_l in E by exact Bo. exact E.
    - unfold rho.
      pose proof (proj2 PureSearchAnswerUniform.solution_formulas_wf_both X cl
        bound level out Sout FreshOut ScopedOut CC) as C.
      rewrite Nat.max_l in C by exact Bo. exact C. }
  assert (Derived0 : RF.clause_wf bound level
    (RD.derive_ctx mid Smid env q a' d' vs sigma ctx)).
  { assert (NBound : next_id s + n <= bound).
    { destruct n as [|n].
      - lia.
      - assert (Len : length vs = S n).
        { destruct (RP.prepare_spec B level s Sin env q (S n) a d vs a' d'
            sigma prepared Prep) as [L _]. exact L. }
        assert (V : In (nth n vs (0, 0)) vs).
        { apply nth_In. lia. }
        pose proof (actual_prepare_answer_fresh_proof_term B ctx env level q
          (S n) a d k s Sin vs a' d' sigma prepared mid bound level
          WF Prep Emits Bm (le_n level) _ V) as T.
        pose proof (RuleSearchFreshness.prepare_vs_eq B level s Sin env q
          (S n) a d vs a' d' sigma prepared Prep) as Vs.
        pose proof (RP.allocate_fresh_nth level (S n) s n ltac:(lia)) as Nth.
        rewrite Vs, Nth in T.
        destruct T as [Ids _]. unfold ids_below in Ids. simpl in Ids.
        specialize (Ids (next_id s + n) (or_introl eq_refl)). lia. }
    assert (OpenedW : RF.clause_wf bound level d').
    { destruct (RuleSearch.prepare_opened_formulas_wf B ctx level s Sin env q n
        a d k vs a' d' sigma prepared WF Prep) as [_ Open].
      eapply (proj2 RF.formulas_wf_mono _ d' (next_id s + n) bound level level);
        [exact NBound|lia|exact Open]. }
    assert (MatchW : RuleSearchInvariantsSupport.match_store_wf bound level sigma).
    { eapply actual_prepare_match_store_wf; eauto. }
    destruct MidW as [FreshMid [NormMid ScopedMid]].
    assert (MidBound : store_below bound (store mid)).
    { unfold fresh_state, store_below in FreshMid.
      unfold store_below. intros x u L.
      destruct (FreshMid x u L) as [X U]. split; [lia|].
      eapply ids_below_mono; [exact Bm|exact U]. }
    unfold RD.derive_ctx. eapply RD.derive_wf; eauto. }
  eapply (uniform_replace_wf bound level (solution_closure rho derived)
    (solution_closure rho law) base).
  - unfold law, solution_closure. simpl. split.
    + unfold rho.
      pose proof (PureSearchAnswerUniform.answer_environment_wf B env bound level
        out Sout FreshOut ScopedOut Env0) as E.
      rewrite Nat.max_l in E by exact Bo. exact E.
    + unfold rho.
      pose proof (proj2 PureSearchAnswerUniform.solution_formulas_wf_both B
        (RT.law n (RT.translate_goal a) (RT.translate_clause d))
        bound level out Sout FreshOut ScopedOut Law0) as L.
      rewrite Nat.max_l in L by exact Bo. exact L.
  - intros nb ll Nb Ll prefix PrefixW B0 e0 p target Back.
    unfold derived, solution_closure in Back. simpl in Back.
    destruct (derive_ctx_back_witness_substitution B mid Smid env q a' d'
      vs sigma ctx nb ll (prefix ++ solution_closure rho law :: base)
      (solution_environment rho env) rho p (instantiate e0 target) Back)
      as [ws [Len [WitnessW [Opened [TauW Pairs]]]]].
    set (captured := RD.list_minus
      (RD.goal_free_norm (store mid) Smid env a' ++
       RD.clause_free_norm (store mid) Smid env d') vs) in *.
    set (general := RD.list_minus
      (RD.list_minus (RD.goal_free_norm (store mid) Smid env q)
        (RD.context_free_support (store mid) Smid ctx)) captured) in *.
    set (remain := filter
      (fun x => match StoreImpl.lookup x sigma with
                | None => true | Some _ => false end) vs) in *.
    set (quantified := nodup variable_eq_dec (general ++ remain)) in *.
    set (tau := generalization_substitution nb ll quantified
      (quantified_witness_assignment quantified ws)) in *.
    assert (OW : RuleSearch.state_wf out).
    { exact (conj FreshOut (conj NormOut ScopedOut)). }
    assert (MatchNb :
      RuleSearchInvariantsSupport.match_store_wf nb ll sigma).
    { eapply actual_prepare_match_store_wf; eauto; lia. }
    assert (VsLen : length vs = n).
    { destruct (RP.prepare_spec B level s Sin env q n a d vs a' d' sigma
        prepared Prep) as [E _]. exact E. }
    assert (ParallelWitnessW : forall i, i < n ->
      proof_term nb ll
        (instance
          (fun x => if in_dec variable_eq_dec x quantified
                    then quantified_witness_assignment quantified ws x
                    else rho x)
          (instance (normal_substitution (store mid) Smid)
            (match StoreImpl.lookup (nth i vs (0, 0)) sigma with
             | Some u => u | None => LVar (nth i vs (0, 0)) end)))).
    { intros i I. unfold rho.
      eapply parallel_final_witness_instance_wf; eauto; try lia.
      eapply final_normal_instance_proof_term; eauto; try lia.
      destruct (StoreImpl.lookup (nth i vs (0, 0)) sigma) as [u|] eqn:E.
      - eapply MatchNb. exact E.
      - eapply actual_prepare_answer_fresh_proof_term; eauto; try lia.
        apply nth_In. lia. }
    destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits)
      as [u [next [Reach Step]]].
    pose proof (query_answer_quantified_pure_context_fresh B level s Sin env
      ctx q n a d k vs a' d' sigma prepared u mid next Smid
      Prep (proj1 SW) QW EW CW Reach Step) as MidFresh.
    set (parallel := fun x =>
      if in_dec variable_eq_dec x quantified
      then quantified_witness_assignment quantified ws x else rho x).
    set (GqMid := RT.translate_goal (RP.close_goal env q)).
    set (GaMid := RT.translate_goal (RP.close_goal env a')).
    pose proof (prepare_answer_match_translated B ctx level s Sin env q n a d
      vs a' d' sigma prepared u mid next Smid parallel Prep (proj1 SW)
      Reach Step) as MatchMid.
    change (solution_goal
      (fun x => instance parallel (normal_substitution (store mid) Smid x))
      (solution_goal (Matching.Matching.match_image vs sigma) GaMid) =
      solution_goal
      (fun x => instance parallel (normal_substitution (store mid) Smid x))
      GqMid) in MatchMid.
    destruct (prepare_opened_telescope_exact B level s Sin env q n a d
      vs a' d' sigma prepared Prep) as [OpenedPremise OpenedConclusion].
    assert (SourcePremiseImage :
      full_env_goal
        (law_binders_environment n
          (fun i => nth i (map (fun v => LVar v) vs) (Cst 0)) env)
        (RT.translate_goal a) = GaMid).
    { unfold GaMid, RP.close_goal.
      rewrite (proj1 full_env_translate_formulas B a' Empty_set env).
      rewrite OpenedPremise. symmetry. apply full_env_law_telescope. }
    assert (ResidualClause : forall c, In c ctx ->
      solution_clause parallel
        (solution_clause (normal_substitution (store mid) Smid)
          (RT.translate_clause (RF.closure_clause c))) =
      solution_clause rho (RT.translate_clause (RF.closure_clause c))).
    { intros c Ic.
      transitivity (solution_clause rho
        (solution_clause (normal_substitution (store mid) Smid)
          (RT.translate_clause (RF.closure_clause c)))).
      - apply (proj2 solution_formulas_support_agree).
        intros x X. unfold parallel.
        destruct (in_dec variable_eq_dec x quantified) as [Q|Q];
          [|reflexivity].
        exfalso. exact (proj1 (MidFresh c Ic x Q) X).
      - rewrite (proj2 RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
        apply (proj2 solution_formulas_pointwise). intros x.
        symmetry. unfold rho.
        exact (normal_instance (store mid) (LVar x)
          (normal_substitution (store mid) Smid x)
          (normal_substitution (store out) Sout)
          (normal_form_correct (store mid) Smid (LVar x))
          (store_model_restrict _ _ _ Ext
            (normal_substitution_is_model (store out) Sout))). }
    assert (ResidualEnv : forall c, In c ctx ->
      forall b, In b (clause_binder_support
        (RT.translate_clause (RF.closure_clause c))) ->
      instance parallel
        (instance (normal_substitution (store mid) Smid)
          (RF.closure_env c b)) =
      instance rho (RF.closure_env c b)).
    { intros c Ic b Bc.
      transitivity (instance rho
        (instance (normal_substitution (store mid) Smid) (RF.closure_env c b))).
      - apply instance_logical_support_agree. intros x X.
        unfold parallel. destruct (in_dec variable_eq_dec x quantified) as [Q|Q];
          [|reflexivity].
        exfalso. exact (proj2 (MidFresh c Ic x Q) b Bc X).
      - rewrite instance_compose.
        apply instance_logical_support_agree. intros x _.
        symmetry. unfold rho.
        exact (normal_instance (store mid) (LVar x)
          (normal_substitution (store mid) Smid x)
          (normal_substitution (store out) Sout)
          (normal_form_correct (store mid) Smid (LVar x))
          (store_model_restrict _ _ _ Ext
            (normal_substitution_is_model (store out) Sout))). }
    destruct MidW as [FreshMidQ [NormMidQ ScopedMidQ]].
    assert (Q0 : goal_wf bound level (RT.translate_goal q)).
    { apply (proj2 (proj1 RT.translate_wf _ _ _ _)).
      eapply (proj1 RF.formulas_wf_mono _ q (next_id s) bound level level);
        [exact Bs|lia|exact QW]. }
    assert (MidBaseW : context_wf bound level
      (solution_context (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_context ctx))).
    { unfold solution_context.
      apply Forall_forall. intros c I.
      apply in_map_iff in I. destruct I as [c0 [<- I]].
      pose proof Context0 as C0.
      apply Forall_forall with (x := c0) in C0; [|exact I].
      destruct c0 as [X cl ce]. destruct C0 as [EC CC].
      unfold solution_closure. simpl in *.
      split.
      - pose proof (PureSearchAnswerUniform.answer_environment_wf X ce bound
          level mid Smid FreshMidQ ScopedMidQ EC) as E.
        rewrite Nat.max_l in E by exact Bm. exact E.
      - pose proof (proj2 PureSearchAnswerUniform.solution_formulas_wf_both X cl
          bound level mid Smid FreshMidQ ScopedMidQ CC) as C.
        rewrite Nat.max_l in C by exact Bm. exact C. }
    assert (MidEnvW : environment_wf bound level
      (solution_environment (normal_substitution (store mid) Smid) env)).
    { pose proof (PureSearchAnswerUniform.answer_environment_wf B env bound level
        mid Smid FreshMidQ ScopedMidQ Env0) as E.
      rewrite Nat.max_l in E by exact Bm. exact E. }
    assert (MidGoalW : goal_wf bound level
      (solution_goal (normal_substitution (store mid) Smid)
        (RT.translate_goal q))).
    { pose proof (PureSearchAnswerUniform.answer_goal_wf B (RT.translate_goal q)
        bound level mid Smid FreshMidQ ScopedMidQ Q0) as G.
      rewrite Nat.max_l in G by exact Bm. exact G. }
    assert (MidQueryRaised : uniform nb ll
      (solution_context (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_context ctx))
      B (solution_environment (normal_substitution (store mid) Smid) env)
      (solution_goal (normal_substitution (store mid) Smid)
        (RT.translate_goal q))).
    { eapply uniform_raise_wf; eauto. }
    pose proof (uniform_bounded_parallel_residual nb ll
      (solution_context (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_context ctx)) B
      (solution_environment (normal_substitution (store mid) Smid) env)
      (solution_goal (normal_substitution (store mid) Smid) (RT.translate_goal q))
      quantified ws out Sout OW ltac:(lia) WitnessW MidQueryRaised) as SubQuery.
    set (residual := bounded_parallel_residual nb ll quantified ws out Sout)
      in *.
    assert (MidBaseRaised : context_wf nb ll
      (solution_context (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_context ctx))).
    { eapply context_wf_mono; eauto. }
    assert (ResidualW : substitution_wf nb ll residual).
    { unfold residual. eapply bounded_parallel_residual_wf; eauto; lia. }
    assert (PairRel : forall c, In c ctx ->
      supported_closure_rel
        (solution_closure residual
          (solution_closure (normal_substitution (store mid) Smid)
            (RuleTranslationContext.translate_closure c)))
        (solution_closure rho (RuleTranslationContext.translate_closure c))).
    { intros c Ic.
      assert (MC : closure_wf nb ll
        (solution_closure (normal_substitution (store mid) Smid)
          (RuleTranslationContext.translate_closure c))).
      { apply Forall_forall with
          (x := solution_closure (normal_substitution (store mid) Smid)
            (RuleTranslationContext.translate_closure c)) in MidBaseRaised.
        - exact MidBaseRaised.
        - unfold solution_context, RuleTranslationContext.translate_context.
          apply in_map. apply in_map. exact Ic. }
      pose proof (ResidualClause c Ic) as CE.
      pose proof (ResidualEnv c Ic) as EE.
      destruct c as [X cl ec]. simpl in *.
      destruct MC as [ME MC].
      unfold solution_closure. cbn.
      assert (EqClause :
        solution_clause residual
          (solution_clause (normal_substitution (store mid) Smid)
            (RT.translate_clause cl)) =
        solution_clause rho (RT.translate_clause cl)).
      { transitivity (solution_clause parallel
          (solution_clause (normal_substitution (store mid) Smid)
            (RT.translate_clause cl))).
        - unfold residual, parallel, rho.
          apply (proj2 bounded_parallel_residual_formulas). exact MC.
        - exact CE. }
      rewrite EqClause. constructor.
      intros b Ib.
      rewrite (proj2 solution_formulas_binder_support) in Ib.
      unfold solution_environment.
      transitivity (instance parallel
        (instance (normal_substitution (store mid) Smid) (ec b))).
      - unfold residual, parallel, rho.
        apply bounded_parallel_residual_instance. apply ME.
      - apply EE. exact Ib. }
    assert (ResidualContext :
      supported_context_rel
        (solution_context residual
          (solution_context (normal_substitution (store mid) Smid)
            (RuleTranslationContext.translate_context ctx))) base).
    { split.
      - intros c I.
        unfold solution_context, RuleTranslationContext.translate_context in I.
        apply in_map_iff in I. destruct I as [c1 [<- I]].
        apply in_map_iff in I. destruct I as [c2 [<- I]].
        apply in_map_iff in I. destruct I as [rc [<- I]].
        exists (solution_closure rho (RuleTranslationContext.translate_closure rc)).
        split.
        + unfold base, solution_context, RuleTranslationContext.translate_context.
          apply in_map. apply in_map. exact I.
        + apply PairRel. exact I.
      - intros c I.
        unfold base, solution_context, RuleTranslationContext.translate_context in I.
        apply in_map_iff in I. destruct I as [c1 [<- I]].
        apply in_map_iff in I. destruct I as [rc [<- I]].
        exists (solution_closure residual
          (solution_closure (normal_substitution (store mid) Smid)
            (RuleTranslationContext.translate_closure rc))).
        split.
        + unfold solution_context, RuleTranslationContext.translate_context.
          apply in_map. apply in_map. apply in_map. exact I.
        + apply PairRel. exact I. }
    assert (MidEnvRaised : environment_wf nb ll
      (solution_environment (normal_substitution (store mid) Smid) env)).
    { intros b. eapply (runtime_wf_mono _ bound nb level ll); eauto. }
    assert (MidGoalRaised : goal_wf nb ll
      (solution_goal (normal_substitution (store mid) Smid)
        (RT.translate_goal q))).
    { eapply (proj1 formulas_wf_mono _ _ bound nb level ll); eauto. }
    assert (QueryAtBase : uniform nb ll base B
      (solution_environment residual
        (solution_environment (normal_substitution (store mid) Smid) env))
      (solution_goal residual
        (solution_goal (normal_substitution (store mid) Smid)
          (RT.translate_goal q)))).
    { destruct (proj1 uniform_has_bounded_height nb ll _ B _ _ SubQuery)
        as [h H].
      eapply (proj1 uniform_supported_transport_bounded); [exact H| | | | | | |].
      - apply solution_context_wf; assumption.
      - apply solution_environment_wf; assumption.
      - apply (proj1 solution_formulas_wf); assumption.
      - exact ResidualContext.
      - eapply context_wf_mono; eauto.
      - apply solution_environment_wf; assumption.
      - intros. reflexivity. }
    assert (QueryAtLaw : uniform nb ll
      (prefix ++ solution_closure rho law :: base) B
      (solution_environment residual
        (solution_environment (normal_substitution (store mid) Smid) env))
      (solution_goal residual
        (solution_goal (normal_substitution (store mid) Smid)
          (RT.translate_goal q)))).
    { eapply (proj1 uniform_context_weaken_mutual); [exact QueryAtBase|].
      split.
      - intros c I. apply in_or_app. right. simpl. auto.
      - intros c I. right. apply Forall_forall with
          (x := c) in PrefixW; assumption. }
    assert (QueryClosed : uniform nb ll
      (prefix ++ solution_closure rho law :: base) Empty_set closed_environment
      (solution_goal residual
        (solution_goal (normal_substitution (store mid) Smid) GqMid))).
    { assert (EnvW : environment_wf nb ll
        (solution_environment residual
          (solution_environment (normal_substitution (store mid) Smid) env))).
      { apply solution_environment_wf; assumption. }
      assert (GoalW : goal_wf nb ll
        (solution_goal residual
          (solution_goal (normal_substitution (store mid) Smid)
            (RT.translate_goal q)))).
      { apply (proj1 solution_formulas_wf); assumption. }
      pose proof (proj1 (proj1 full_env_close_uniform nb ll
        (prefix ++ solution_closure rho law :: base) B
        (solution_environment residual
          (solution_environment (normal_substitution (store mid) Smid) env))
        (solution_goal residual
          (solution_goal (normal_substitution (store mid) Smid)
            (RT.translate_goal q))) PrefixW EnvW GoalW) QueryAtLaw) as U.
      rewrite !((proj1 full_env_close_solution)) in U.
      unfold GqMid, RP.close_goal.
      rewrite (proj1 full_env_translate_formulas B q Empty_set env).
      exact U. }
    assert (GqW : goal_wf bound level GqMid).
    { unfold GqMid, RP.close_goal.
      rewrite (proj1 full_env_translate_formulas B q Empty_set env).
      apply (proj1 full_env_formulas_wf).
      - intros b. apply herbrand_runtime_formula_wf. apply Env0.
      - exact Q0. }
    assert (MidGqW : goal_wf nb ll
      (solution_goal (normal_substitution (store mid) Smid) GqMid)).
    { pose proof (PureSearchAnswerUniform.answer_goal_wf Empty_set GqMid bound
        level mid Smid FreshMidQ ScopedMidQ GqW) as G.
      rewrite Nat.max_l in G by exact Bm.
      eapply (proj1 formulas_wf_mono _ _ bound nb level ll); eauto. }
    assert (QueryResidualEq :
      solution_goal residual
        (solution_goal (normal_substitution (store mid) Smid) GqMid) =
      solution_goal
        (fun x => instance parallel (normal_substitution (store mid) Smid x))
        GqMid).
    { transitivity (solution_goal parallel
        (solution_goal (normal_substitution (store mid) Smid) GqMid)).
      - unfold residual, parallel, rho.
        apply (proj1 bounded_parallel_residual_formulas). exact MidGqW.
      - apply (proj1 RuleReductionSyntacticMatchTransport.solution_goal_compose_both). }
    rewrite QueryResidualEq, <- MatchMid in QueryClosed.
    assert (DerivedSolvedW : clause_wf nb ll
      (solution_clause rho
        (RT.translate_clause (RD.derive_ctx mid Smid env q a' d' vs sigma ctx)))).
    { unfold rho.
      pose proof (proj2 PureSearchAnswerUniform.solution_formulas_wf_both B
        (RT.translate_clause (RD.derive_ctx mid Smid env q a' d' vs sigma ctx))
        bound level out Sout FreshOut ScopedOut
        (proj2 (proj2 RT.translate_wf _ _ _ _) Derived0)) as W.
      rewrite Nat.max_l in W by exact Bo.
      eapply (proj2 formulas_wf_mono _ _ bound nb level ll); eauto. }
    assert (SolvedEnvW : environment_wf nb ll (solution_environment rho env)).
    { unfold rho.
      pose proof (PureSearchAnswerUniform.answer_environment_wf B env bound level
        out Sout FreshOut ScopedOut Env0) as E.
      rewrite Nat.max_l in E by exact Bo.
      intros b. eapply (runtime_wf_mono _ bound nb level ll); eauto. }
    change (backchain_open_many nb ll
      (prefix ++ solution_closure rho law :: base) p (instantiate e0 target) ws
      (solution_environment rho env)
      (solution_clause rho (RT.translate_clause
        (RD.close_many quantified
          (RP.norm_clause (store mid) Smid
            (RD.sigma_subst_clause
              (fun x => match StoreImpl.lookup x sigma with
                        | Some u => u | None => LVar x end) d')))))) in Opened.
    assert (ParallelBack : uniform_back nb ll
      (prefix ++ solution_closure rho law :: base) B
      (solution_environment rho env)
      (solution_clause parallel (RT.translate_clause
        (RP.norm_clause (store mid) Smid
          (RD.sigma_subst_clause
            (fun x => match StoreImpl.lookup x sigma with
                      | Some u => u | None => LVar x end) d'))))
      p (instantiate e0 target)).
    { unfold parallel.
      eapply close_many_back_parallel; eauto.
      unfold quantified. apply NoDup_nodup. }
    set (law_values := fun i =>
      instance parallel
        (instance (normal_substitution (store mid) Smid)
          (match StoreImpl.lookup (nth i vs (0, 0)) sigma with
           | Some u => u | None => LVar (nth i vs (0, 0)) end))).
    assert (LawValueEq : forall i, i < n ->
      law_values i =
      instance parallel
        (instance (normal_substitution (store mid) Smid)
          (instance (Matching.Matching.match_image vs sigma)
            (nth i (map (fun v => LVar v) vs) (Cst 0))))).
    { intros i I. unfold law_values.
      assert (N : nth i (map (fun v => @LVar Empty_set v) vs) (Cst 0) =
        LVar (nth i vs (0, 0))).
      { transitivity (nth i (map (fun v => @LVar Empty_set v) vs) (LVar (0, 0))).
        - apply nth_indep. rewrite length_map, VsLen. exact I.
        - apply map_nth. }
      rewrite N. simpl.
      unfold Matching.Matching.match_image.
      destruct (in_dec variable_eq_dec (nth i vs (0, 0)) vs) as [V|V].
      - reflexivity.
      - exfalso. apply V. apply nth_In. lia. }
    assert (BinderTransformed : forall b,
      law_binders_environment n law_values
        (solution_environment parallel
          (solution_environment (normal_substitution (store mid) Smid)
            (solution_environment (Matching.Matching.match_image vs sigma) env))) b =
      solution_environment parallel
        (solution_environment (normal_substitution (store mid) Smid)
          (solution_environment (Matching.Matching.match_image vs sigma)
            (law_binders_environment n
              (fun i => nth i (map (fun v => LVar v) vs) (Cst 0)) env))) b).
    { intro b.
      transitivity (law_binders_environment n
        (fun i => instance parallel
          (instance (normal_substitution (store mid) Smid)
            (instance (Matching.Matching.match_image vs sigma)
              (nth i (map (fun v => LVar v) vs) (Cst 0)))))
        (solution_environment parallel
          (solution_environment (normal_substitution (store mid) Smid)
            (solution_environment (Matching.Matching.match_image vs sigma) env))) b).
      - apply law_binders_environment_pointwise. exact LawValueEq.
      - symmetry. apply law_binders_environment_solution3. }
    assert (MatchBelow : same_below (next_id s)
      (Matching.Matching.match_image vs sigma) (fun x => LVar x)).
    { intros x X. apply RuleReductionSyntacticMatching.match_image_outside.
      intro V.
      pose proof (RuleSearchFreshness.prepare_vs_above B level s Sin env q n a d
        vs a' d' sigma prepared Prep x V). lia. }
    assert (OriginalPremiseMatch :
      solution_goal (Matching.Matching.match_image vs sigma) (RT.translate_goal a) =
      RT.translate_goal a).
    { transitivity (solution_goal (fun x => LVar x) (RT.translate_goal a)).
      - apply (proj1 solution_formulas_same_below _ _ (next_id s) level).
        + apply (proj2 (proj1 RT.translate_wf _ _ _ _)). exact AW.
        + exact MatchBelow.
      - apply (proj1 PureSolution.solution_formula_identity). }
    assert (OriginalConclusionMatch :
      solution_clause (Matching.Matching.match_image vs sigma)
        (RT.translate_clause d) = RT.translate_clause d).
    { transitivity (solution_clause (fun x => LVar x) (RT.translate_clause d)).
      - apply (proj2 solution_formulas_same_below _ _ (next_id s) level).
        + apply (proj2 (proj2 RT.translate_wf _ _ _ _)). exact DW.
        + exact MatchBelow.
      - apply (proj2 PureSolution.solution_formula_identity). }
    assert (SigmaMatchPointwise : forall x,
      (match StoreImpl.lookup x sigma with
       | Some u => u | None => LVar x end) =
      Matching.Matching.match_image vs sigma x).
    { intro x. unfold Matching.Matching.match_image.
      destruct (in_dec variable_eq_dec x vs) as [I|I]; [reflexivity|].
      destruct (StoreImpl.lookup x sigma) as [term|] eqn:L; [|reflexivity].
      exfalso. apply I.
      eapply RuleSearchFreshness.prepare_sigma_domain; eauto. }
    assert (OriginalEnvironmentMatch : forall b,
      solution_environment (Matching.Matching.match_image vs sigma) env b = env b).
    { intro b. unfold solution_environment.
      transitivity (instance (fun x => LVar x) (env b)).
      - apply instance_same_below with (n := next_id s).
        + exact (proj1 (EW b)).
        + exact MatchBelow.
      - apply instance_identity. }
    assert (MidStoreAbsent : store_absent vs (store mid)).
    { eapply RuleSearchFreshnessConnection.query_answer_store_absent; eauto.
      exact (proj1 SW). }
    assert (VsAbove : forall v, In v vs -> next_id s <= fst v).
    { eapply RuleSearchFreshness.prepare_vs_above; eauto. }
    assert (MidEnvVsFresh : forall b x, In x vs ->
      ~ In x (term_logical_support
        (instance (normal_substitution (store mid) Smid) (env b)))).
    { intros b x V X.
      assert (EF : RuleSearchFreshness.env_fresh vs env).
      { eapply RuleSearchFreshness.env_fresh_of_wf; eauto. }
      pose proof (term_free_norm_fresh (store mid) Smid B
        (BVar b) env vs ltac:(unfold RuleSearchFreshness.term_fresh;
          simpl; tauto) EF MidStoreAbsent x V) as F.
      apply F. apply (proj2 (term_norm_support_bridge (store mid) Smid
        B env (BVar b) x)).
      right. exists b. simpl. auto. }
    assert (OpenedEnvAgreement : forall b,
      In b (goal_binder_support (RT.translate_goal a')) \/
      In b (clause_binder_support (RT.translate_clause d')) ->
      instance parallel
        (instance (normal_substitution (store mid) Smid) (env b)) =
      instance rho (env b)).
    { intros b Support.
      transitivity (instance rho
        (instance (normal_substitution (store mid) Smid) (env b))).
      - apply instance_logical_support_agree. intros x X.
        unfold parallel.
        destruct (in_dec variable_eq_dec x quantified) as [Q|Q];
          [|reflexivity].
        exfalso.
        destruct (in_dec variable_eq_dec x vs) as [V|V].
        + exact (MidEnvVsFresh b x V X).
        + assert (Free : In x
            (RD.goal_free_norm (store mid) Smid env a' ++
             RD.clause_free_norm (store mid) Smid env d')).
          { apply in_or_app. destruct Support as [A|D].
            - left. apply (proj2 (proj1 formula_norm_support_bridge B a'
                (store mid) Smid env x)).
              right. exists b. auto.
            - right. apply (proj2 (proj2 formula_norm_support_bridge B d'
                (store mid) Smid env x)).
              right. exists b. auto. }
          unfold quantified in Q. apply nodup_In in Q.
          apply in_app_or in Q as [G|R].
          * unfold general in G.
            apply RD.list_minus_spec in G as [_ NotCaptured].
            apply NotCaptured. unfold captured.
            apply RD.list_minus_spec. auto.
          * pose proof (proj1 (RD.derive_remain_spec vs sigma x R)) as XV.
            contradiction.
      - rewrite instance_compose.
        apply instance_logical_support_agree. intros x _.
        symmetry. unfold rho.
        exact (normal_instance (store mid) (LVar x)
          (normal_substitution (store mid) Smid x)
          (normal_substitution (store out) Sout)
          (normal_form_correct (store mid) Smid (LVar x))
          (store_model_restrict _ _ _ Ext
            (normal_substitution_is_model (store out) Sout))). }
    assert (PremiseVsFresh : forall x, In x vs ->
      ~ In x (goal_logical_support
        (solution_goal (normal_substitution (store mid) Smid)
          (RT.translate_goal a)))).
    { intros x V X.
      assert (GF : RuleSearchFreshness.goal_fresh vs a).
      { eapply (proj1 (RuleSearchFreshness.goal_fresh_wf vs)); eauto. }
      assert (EF : RuleSearchFreshness.env_fresh vs (RD.env_binders n env)).
      { apply fresh_environment_binders.
        eapply RuleSearchFreshness.env_fresh_of_wf; eauto. }
      pose proof (proj1 (formula_free_norm_fresh vs) _ a GF
        (store mid) Smid (RD.env_binders n env) EF MidStoreAbsent x V) as F.
      apply F.
      apply (proj2 (proj1 formula_norm_support_bridge _ a
        (store mid) Smid (RD.env_binders n env) x)).
      left. exact X. }
    assert (PremiseSelectedFresh : forall x, In x quantified ->
      ~ In x (goal_logical_support
        (solution_goal (normal_substitution (store mid) Smid)
          (RT.translate_goal a)))).
    { intros x Xq X.
      destruct (in_dec variable_eq_dec x vs) as [V|V].
      - exact (PremiseVsFresh x V X).
      - assert (OpenSupport : In x
          (goal_logical_support
            (solution_goal (normal_substitution (store mid) Smid)
              (RT.translate_goal a')))).
        { rewrite OpenedPremise.
          eapply (proj1 (telescope_solution_support n)); eauto. }
        assert (Free : In x (RD.goal_free_norm (store mid) Smid env a')).
        { apply (proj2 (proj1 formula_norm_support_bridge B a'
            (store mid) Smid env x)). left. exact OpenSupport. }
        unfold quantified in Xq. apply nodup_In in Xq.
        apply in_app_or in Xq as [G|R].
        + unfold general in G.
          apply RD.list_minus_spec in G as [_ NotCaptured].
          apply NotCaptured. unfold captured.
          apply RD.list_minus_spec. split; [|exact V].
          apply in_or_app. left. exact Free.
        + pose proof (proj1 (RD.derive_remain_spec vs sigma x R)) as XV.
          contradiction. }
    assert (ConclusionVsFresh : forall x, In x vs ->
      ~ In x (clause_logical_support
        (solution_clause (normal_substitution (store mid) Smid)
          (RT.translate_clause d)))).
    { intros x V X.
      assert (DF : RuleSearchFreshness.clause_fresh vs d).
      { eapply (proj2 (RuleSearchFreshness.goal_fresh_wf vs)); eauto. }
      assert (EF : RuleSearchFreshness.env_fresh vs (RD.env_binders n env)).
      { apply fresh_environment_binders.
        eapply RuleSearchFreshness.env_fresh_of_wf; eauto. }
      pose proof (proj2 (formula_free_norm_fresh vs) _ d DF
        (store mid) Smid (RD.env_binders n env) EF MidStoreAbsent x V) as F.
      apply F.
      apply (proj2 (proj2 formula_norm_support_bridge _ d
        (store mid) Smid (RD.env_binders n env) x)).
      left. exact X. }
    assert (ConclusionSelectedFresh : forall x, In x quantified ->
      ~ In x (clause_logical_support
        (solution_clause (normal_substitution (store mid) Smid)
          (RT.translate_clause d)))).
    { intros x Xq X.
      destruct (in_dec variable_eq_dec x vs) as [V|V].
      - exact (ConclusionVsFresh x V X).
      - assert (OpenSupport : In x
          (clause_logical_support
            (solution_clause (normal_substitution (store mid) Smid)
              (RT.translate_clause d')))).
        { rewrite OpenedConclusion.
          eapply (proj2 (telescope_solution_support n)); eauto. }
        assert (Free : In x (RD.clause_free_norm (store mid) Smid env d')).
        { apply (proj2 (proj2 formula_norm_support_bridge B d'
            (store mid) Smid env x)). left. exact OpenSupport. }
        unfold quantified in Xq. apply nodup_In in Xq.
        apply in_app_or in Xq as [G|R].
        + unfold general in G.
          apply RD.list_minus_spec in G as [_ NotCaptured].
          apply NotCaptured. unfold captured.
          apply RD.list_minus_spec. split; [|exact V].
          apply in_or_app. right. exact Free.
        + pose proof (proj1 (RD.derive_remain_spec vs sigma x R)) as XV.
          contradiction. }
    assert (PremiseFormulaEq :
      solution_goal parallel
        (solution_goal (normal_substitution (store mid) Smid)
          (RT.translate_goal a)) =
      solution_goal rho (RT.translate_goal a)).
    { transitivity (solution_goal rho
        (solution_goal (normal_substitution (store mid) Smid)
          (RT.translate_goal a))).
      - apply (proj1 solution_formulas_support_agree).
        intros x X. unfold parallel.
        destruct (in_dec variable_eq_dec x quantified) as [Q|Q];
          [|reflexivity].
        exfalso. exact (PremiseSelectedFresh x Q X).
      - rewrite (proj1 RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
        apply (proj1 solution_formulas_pointwise). intros x.
        symmetry. unfold rho.
        exact (normal_instance (store mid) (LVar x)
          (normal_substitution (store mid) Smid x)
          (normal_substitution (store out) Sout)
          (normal_form_correct (store mid) Smid (LVar x))
          (store_model_restrict _ _ _ Ext
            (normal_substitution_is_model (store out) Sout))). }
    assert (ConclusionFormulaEq :
      solution_clause parallel
        (solution_clause (normal_substitution (store mid) Smid)
          (RT.translate_clause d)) =
      solution_clause rho (RT.translate_clause d)).
    { transitivity (solution_clause rho
        (solution_clause (normal_substitution (store mid) Smid)
          (RT.translate_clause d))).
      - apply (proj2 solution_formulas_support_agree).
        intros x X. unfold parallel.
        destruct (in_dec variable_eq_dec x quantified) as [Q|Q];
          [|reflexivity].
        exfalso. exact (ConclusionSelectedFresh x Q X).
      - rewrite (proj2 RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
        apply (proj2 solution_formulas_pointwise). intros x.
        symmetry. unfold rho.
        exact (normal_instance (store mid) (LVar x)
          (normal_substitution (store mid) Smid x)
          (normal_substitution (store out) Sout)
          (normal_form_correct (store mid) Smid (LVar x))
          (store_model_restrict _ _ _ Ext
            (normal_substitution_is_model (store out) Sout))). }
    assert (TransformedPremiseImage :
      full_env_goal
        (law_binders_environment n law_values
          (solution_environment parallel
            (solution_environment (normal_substitution (store mid) Smid)
              (solution_environment (Matching.Matching.match_image vs sigma) env))))
        (solution_goal parallel
          (solution_goal (normal_substitution (store mid) Smid)
            (solution_goal (Matching.Matching.match_image vs sigma)
              (RT.translate_goal a)))) =
      solution_goal parallel
        (solution_goal (normal_substitution (store mid) Smid)
          (solution_goal (Matching.Matching.match_image vs sigma) GaMid))).
    { transitivity (full_env_goal
        (solution_environment parallel
          (solution_environment (normal_substitution (store mid) Smid)
            (solution_environment (Matching.Matching.match_image vs sigma)
              (law_binders_environment n
                (fun i => nth i (map (fun v => LVar v) vs) (Cst 0)) env))))
        (solution_goal parallel
          (solution_goal (normal_substitution (store mid) Smid)
            (solution_goal (Matching.Matching.match_image vs sigma)
              (RT.translate_goal a))))).
      - apply (proj1 full_env_formulas_pointwise).
        intros b. apply BinderTransformed.
      - rewrite !((proj1 full_env_close_solution)).
        now rewrite SourcePremiseImage. }
    assert (TransformedPremise : uniform nb ll
      (prefix ++ solution_closure rho law :: base) (RF.binders n B)
      (law_binders_environment n law_values
        (solution_environment parallel
          (solution_environment (normal_substitution (store mid) Smid)
            (solution_environment (Matching.Matching.match_image vs sigma) env))))
      (solution_goal parallel
        (solution_goal (normal_substitution (store mid) Smid)
          (solution_goal (Matching.Matching.match_image vs sigma)
            (RT.translate_goal a))))).
    { assert (TE : environment_wf nb ll
        (law_binders_environment n law_values
          (solution_environment parallel
            (solution_environment (normal_substitution (store mid) Smid)
              (solution_environment (Matching.Matching.match_image vs sigma)
                env))))).
      { apply law_binders_environment_wf.
        - intros b. unfold solution_environment.
          pose proof (OriginalEnvironmentMatch b) as E.
          unfold solution_environment in E. rewrite E.
          change (proof_term nb ll
            (instance parallel
              (instance (normal_substitution (store mid) Smid) (env b)))).
          unfold parallel, rho.
          rewrite <- (bounded_parallel_residual_instance out Sout nb ll
            quantified ws (instance (normal_substitution (store mid) Smid)
              (env b)) (MidEnvRaised b)).
          exact (solution_environment_wf nb ll residual B
            (solution_environment (normal_substitution (store mid) Smid) env)
            MidEnvRaised ResidualW b).
        - intros i I. unfold law_values, parallel.
          apply ParallelWitnessW. exact I. }
      assert (TG : goal_wf nb ll
        (solution_goal parallel
          (solution_goal (normal_substitution (store mid) Smid)
            (solution_goal (Matching.Matching.match_image vs sigma)
              (RT.translate_goal a))))).
      { rewrite OriginalPremiseMatch, PremiseFormulaEq.
        unfold rho.
        pose proof (PureSearchAnswerUniform.answer_goal_wf
          (RF.binders n B) (RT.translate_goal a) bound level out Sout
          FreshOut ScopedOut
          ((proj2 (proj1 RT.translate_wf _ _ _ _))
            ((proj1 RF.formulas_wf_mono _ a (next_id s) bound level level)
              ltac:(lia) ltac:(lia) AW))) as W.
        rewrite Nat.max_l in W by exact Bo.
        eapply (proj1 formulas_wf_mono); eauto. }
      apply (proj2 (proj1 full_env_close_uniform nb ll
        (prefix ++ solution_closure rho law :: base)
        (RF.binders n B)
        (law_binders_environment n law_values
          (solution_environment parallel
            (solution_environment (normal_substitution (store mid) Smid)
              (solution_environment (Matching.Matching.match_image vs sigma)
                env))))
        (solution_goal parallel
          (solution_goal (normal_substitution (store mid) Smid)
            (solution_goal (Matching.Matching.match_image vs sigma)
              (RT.translate_goal a)))) PrefixW TE TG)).
      rewrite TransformedPremiseImage.
      rewrite (proj1 RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
      exact QueryClosed. }
    rewrite OriginalPremiseMatch in TransformedPremise.
    assert (MidPremise : uniform nb ll
      (prefix ++ solution_closure rho law :: base) (RF.binders n B)
      (law_binders_environment n law_values
        (solution_environment parallel
          (solution_environment (normal_substitution (store mid) Smid) env)))
      (solution_goal parallel
        (solution_goal (normal_substitution (store mid) Smid)
          (RT.translate_goal a)))).
    { eapply (proj1 lifting_uniform_pointwise_mutual); [exact TransformedPremise| |].
      - split; intros c I; exists c; split; try exact I;
          destruct c as [X cl ce]; constructor; reflexivity.
      - intro b. apply law_binders_environment_base_agree.
        intro b0. pose proof (OriginalEnvironmentMatch b0) as E.
        unfold solution_environment in E |- *. now rewrite E. }
    rewrite PremiseFormulaEq in MidPremise.
    assert (LawMember : In (solution_closure rho law)
      (prefix ++ solution_closure rho law :: base)).
    { apply in_or_app. right. simpl. auto. }
    assert (LawClosureW : closure_wf nb ll (solution_closure rho law)).
    { apply Forall_forall with (x := solution_closure rho law) in PrefixW;
        assumption. }
    destruct LawClosureW as [_ LawClauseW].
    change (clause_wf nb ll
      (solution_clause rho
        (RT.law n (RT.translate_goal a) (RT.translate_clause d))))
      in LawClauseW.
    rewrite RuleReductionSyntacticBridge.bridge_solution_law in LawClauseW.
    apply RT.law_wf in LawClauseW as [LawPremiseW LawConclusionW].
    assert (LawEnvW : environment_wf nb ll
      (law_binders_environment n law_values (solution_environment rho env))).
    { apply law_binders_environment_wf; [exact SolvedEnvW|].
      intros i I. unfold law_values, parallel.
      apply ParallelWitnessW. exact I. }
    assert (LawPremiseSupport : forall b,
      In b (goal_binder_support (solution_goal rho (RT.translate_goal a))) ->
      law_binders_environment n law_values
        (solution_environment parallel
          (solution_environment (normal_substitution (store mid) Smid) env)) b =
      law_binders_environment n law_values (solution_environment rho env) b).
    { intros b Support.
      rewrite (proj1 solution_formulas_binder_support) in Support.
      apply law_binders_environment_external_agree.
      intros x E. subst b. unfold solution_environment.
      apply OpenedEnvAgreement. left.
      rewrite OpenedPremise.
      eapply (proj1 (telescope_binder_support n)); eauto. }
    assert (LawConclusionSupport : forall b,
      In b (clause_binder_support
        (solution_clause rho (RT.translate_clause d))) ->
      law_binders_environment n law_values
        (solution_environment parallel
          (solution_environment (normal_substitution (store mid) Smid) env)) b =
      law_binders_environment n law_values (solution_environment rho env) b).
    { intros b Support.
      rewrite (proj2 solution_formulas_binder_support) in Support.
      apply law_binders_environment_external_agree.
      intros x E. subst b. unfold solution_environment.
      apply OpenedEnvAgreement. right.
      rewrite OpenedConclusion.
      eapply (proj2 (telescope_binder_support n)); eauto. }
    assert (ParallelEnvW : environment_wf nb ll
      (solution_environment parallel
        (solution_environment (normal_substitution (store mid) Smid) env))).
    { intros b. unfold solution_environment.
      unfold parallel, rho.
      rewrite <- (bounded_parallel_residual_instance out Sout nb ll quantified
        ws (instance (normal_substitution (store mid) Smid) (env b))).
      - assert (E : environment_wf nb ll
          (solution_environment residual
            (solution_environment (normal_substitution (store mid) Smid) env))).
        { apply solution_environment_wf; assumption. }
        exact (E b).
      - apply MidEnvRaised. }
    assert (MidLawEnvW : environment_wf nb ll
      (law_binders_environment n law_values
        (solution_environment parallel
          (solution_environment (normal_substitution (store mid) Smid) env)))).
    { apply law_binders_environment_wf; [exact ParallelEnvW|].
      intros i I. unfold law_values, parallel.
      apply ParallelWitnessW. exact I. }
    assert (ParallelBackTelescope : uniform_back nb ll
      (prefix ++ solution_closure rho law :: base) B
      (solution_environment rho env)
      (pure_telescope_open_clause n law_values
        (solution_clause rho (RT.translate_clause d)))
      p (instantiate e0 target)).
    { pose proof ParallelBack as PB.
      rewrite RuleReductionSyntacticBridge.bridge_translate_norm_clause in PB.
      rewrite (proj2 RuleReductionSyntacticBridge.bridge_translate_sigma_subst) in PB.
      assert (SigmaEq : forall X (cl : clause X),
        solution_clause (fun x =>
          match StoreImpl.lookup x sigma with
          | Some v => v | None => LVar x end) cl =
        solution_clause (Matching.Matching.match_image vs sigma) cl).
      { intros X cl. apply (proj2 solution_formulas_pointwise).
        exact SigmaMatchPointwise. }
      rewrite SigmaEq in PB.
      rewrite OpenedConclusion in PB.
      rewrite <- (@pure_telescope_open_translate n B d (Cst 0)
        (map (fun v => LVar v) vs) ltac:(rewrite length_map, VsLen; lia))
        in PB.
      rewrite pure_telescope_solution_three in PB.
      rewrite OriginalConclusionMatch, ConclusionFormulaEq in PB.
      assert (TE :
        pure_telescope_open_clause n law_values
          (solution_clause rho (RT.translate_clause d)) =
        pure_telescope_open_clause n
          (fun i => instance parallel
            (instance (normal_substitution (store mid) Smid)
              (instance (Matching.Matching.match_image vs sigma)
                (nth i (map (fun v => LVar v) vs) (Cst 0)))))
          (solution_clause rho (RT.translate_clause d))).
      { apply pure_telescope_open_pointwise. exact LawValueEq. }
      rewrite TE. exact PB. }
    assert (LawInstances :
      uniform nb ll (prefix ++ solution_closure rho law :: base)
        (RF.binders n B)
        (law_binders_environment n law_values (solution_environment rho env))
        (solution_goal rho (RT.translate_goal a)) /\
      uniform_back nb ll (prefix ++ solution_closure rho law :: base)
        (RF.binders n B)
        (law_binders_environment n law_values (solution_environment rho env))
        (solution_clause rho (RT.translate_clause d))
        p (instantiate e0 target)).
    { split.
      - destruct (proj1 uniform_has_bounded_height nb ll _ _ _ _ MidPremise)
          as [h H].
        eapply (proj1 uniform_supported_transport_bounded);
          [exact H|exact PrefixW|exact MidLawEnvW|exact LawPremiseW| | |
           exact LawEnvW|exact LawPremiseSupport].
        + split; intros c I; exists c; split; try exact I;
            destruct c as [X cl ce]; constructor; reflexivity.
        + exact PrefixW.
      - eapply pure_telescope_back_reverse; eauto. }
    destruct LawInstances as [LawPremise LawConclusion].
    eapply U_atom with (c := solution_closure rho law); [exact LawMember|].
    change (uniform_back nb ll (prefix ++ solution_closure rho law :: base) B
      (solution_environment rho env)
      (solution_clause rho
        (RT.law n (RT.translate_goal a) (RT.translate_clause d)))
      p (instantiate e0 target)).
    rewrite RuleReductionSyntacticBridge.bridge_solution_law.
    eapply uniform_back_law with (f := law_values); eauto.
  - constructor; [|exact BaseW].
    unfold derived, solution_closure. simpl. split.
    + unfold rho.
      pose proof (PureSearchAnswerUniform.answer_environment_wf B env bound level
        out Sout FreshOut ScopedOut Env0) as E.
      rewrite Nat.max_l in E by exact Bo. exact E.
    + unfold rho.
      pose proof (proj2 PureSearchAnswerUniform.solution_formulas_wf_both B
        (RT.translate_clause (RD.derive_ctx mid Smid env q a' d' vs sigma ctx))
        bound level out Sout FreshOut ScopedOut
        (proj2 (proj2 RT.translate_wf _ _ _ _) Derived0)) as W.
      rewrite Nat.max_l in W by exact Bo. exact W.
  - unfold ee, rho.
    pose proof (PureSearchAnswerUniform.answer_environment_wf B env bound level
      out Sout FreshOut ScopedOut Env0) as E.
    rewrite Nat.max_l in E by exact Bo. exact E.
  - unfold rho.
    pose proof (PureSearchAnswerUniform.answer_goal_wf B (RT.translate_goal k)
      bound level out Sout FreshOut ScopedOut K0) as K.
    rewrite Nat.max_l in K by exact Bo. exact K.
  - exact Continue.
Qed.

Require Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction.

(** Равномерный вывод каждого ответа цепочки Rule получается применением
    общей теоремы о цепочке к доказанному локальному обязательству шага.
    «Безусловный» здесь относится к устранению этого обязательства, а не к
    существованию произвольной цепочки или её ответа. *)
Definition rule_answer_chain_uniform_complete :=
  RuleReductionSyntacticUniformReduction.rule_answer_chain_uniform
    concrete_forward_uniform_complete.

(** Покрытие наблюдённого ответа: при заданных исполнениях Rule и чистого
    перевода существует один [pure_out] в чистом потоке, который
    представляет все допустимые по области действия подстановки [rho],
     моделирующие хранилище ответа Rule, ниже исходной границы. Порядок
     кванторов существенен: сначала выбирается один [pure_out], затем
     рассматриваются все такие [rho]. Это не порядок кванторов в полноте
     Rule, где [rho] — модель входа и она задана до выбора ответа.
     Определение применяет общую теорему
    покрытия к локальному обязательству выше. Существование потоков не
    выводится; сама эта теорема не утверждает семантической корректности.
    Корректность фактического ответа в произвольной модели Крипке отдельно
    выводится в [RuleSearchSoundness]. *)
Definition rule_execution_uniform_answer_coverage_complete :=
  RuleReductionSyntacticUniformReduction.rule_execution_uniform_answer_coverage
    concrete_forward_uniform_complete.
