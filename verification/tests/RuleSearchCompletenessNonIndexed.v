From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Pure.PureSemanticsSolution.
Require Rule.RuleTranslationContext.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniformObservations
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Search.Completeness.RuleSearchCompletenessGuidedFactor
  Rule.Search.Completeness.RuleSearchCompletenessRankedTransport
  Rule.Reduction.Ranked.RuleReductionRankedSyntax.
Require
  Pure.Search.PureSearchInvariants Pure.Search.PureSearchPreparation
  Unification.Unification
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.Search.RuleSearchBridge Rule.Search.RuleSearchSoundness
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Scheduling.RuleSearchSchedulingFairness
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module Factor := RuleSearchCompletenessGuidedFactor.
Module RC := RuleReductionRankedSyntax.

Require Import Rule.Search.Completeness.RuleSearchCompleteness
  tests.RuleSearchCompletenessNonIndexedInvariant.
Require Import Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

(** * Условная полнота без индекса входа

    Корень, замкнутость и локальный инвариант семейства предъявляются
    отдельно. Доказательство использует общие ранговые переносы,
    но не выводит эту теорему из индексированного результата. *)

(** Прямое индуктивное утверждение для фиксированных ранга и высоты. *)
Definition guided_goal_lifting (A : guided_family) rank h : Prop :=
  forall B (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s rho tr bound,
  A (Guided_goal B ctx env (next_id s) level rho g) ->
  RS.leaf_wf ctx env level g s ->
  matching_well_formed (RS.RLeaf ctx env level g s) ->
  store_model rho (store s) -> scoped_instance rho -> next_id s <= bound ->
  ranked_uniform h rank bound level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal g)) ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.

(** Взаимный lifting для полной грамматики. Граница помеченного вывода
    независима от счётчика поиска; в случае правила границы направляющего
    и фактического выводов запроса также независимы. Одна остаточная
    подстановка представляет исходное решение на всех старых уровнях;
    её единственность не утверждается.

    Доказательство использует лексикографическую индукцию по рангу и высоте
    и символические переходы [guided_lexical_step]. *)
Theorem guided_conditional_lifting_mutual :
  forall A, guided_family_closed A -> guided_family_invariant A ->
  forall rank h,
  (forall B (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s rho tr bound,
    A (Guided_goal B ctx env (next_id s) level rho g) ->
    RS.leaf_wf ctx env level g s ->
    matching_well_formed (RS.RLeaf ctx env level g s) ->
    store_model rho (store s) -> scoped_instance rho -> next_id s <= bound ->
    ranked_uniform h rank bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho (marked_translate_goal g)) ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
    exists out, in_stream (RS.RAnswer out) tr /\
      represents_below (next_id s) rho out) /\
  (forall B (ctx : RF.context) (env : environment B) level
    (d : RF.clause B) p target s rho tr bound,
    A (Guided_back B ctx env (next_id s) level rho d p target) ->
    RS.backchain_wf ctx env level d target s ->
    matching_well_formed (RS.RBackchain ctx env level d p target s) ->
    store_model rho (store s) -> scoped_instance rho -> next_id s <= bound ->
    ranked_uniform_back h rank bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_clause rho (marked_translate_clause d)) p
      (subst_logical rho target) ->
    RS.executes (RS.RRunning (RS.RBackchain ctx env level d p target s)) tr ->
    exists out, in_stream (RS.RAnswer out) tr /\
      represents_below (next_id s) rho out).
Proof.
  intros A Closed Invariant rank.
  induction rank as [rank RankIH] using lt_wf_ind.
  intro h. induction h as [h HeightIH] using lt_wf_ind.
  split.
  - intros B ctx env level g s rho tr bound Reach W Match Model Scoped Bound U Ex.
    destruct h as [|h].
    + pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ U) as U0.
      rewrite erase_solution_context, erase_marked_translate_context,
        (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U0.
      pose proof (bounded_uniform_zero_observation _ _ _ _ _ _ _ U0 eq_refl)
        as Obs.
      destruct g; simpl in Obs; try contradiction.
      * eapply rule_search_equality_complete; try eassumption.
        simpl. apply U_eq.
        exact (uniform_equality_observation _ _ _ _ _ _
          ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U0)).
      * eapply rule_search_true_complete; eassumption.
    + destruct g as [p t|a b| | |a b|a b|a|a|d a|q n a d k].
      * rename p into B. rename t into pred. rename t0 into term.
        pose proof (RC.ranked_atom_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_atom_view marked_translate_goal marked_solution_goal] in Obs.
        destruct Obs as [h' [selected [Height [In Der]]]].
        inversion Height; subst h'.
        unfold marked_solution_context, marked_translate_context in In.
        apply in_map_iff in In.
        destruct In as [translated [Eq In]].
        apply in_map_iff in In.
        destruct In as [[C clause e] [EqT Member]].
        subst selected translated. simpl in Der.
        rewrite apply_bound_env_solution_term in Der.
        set (cl := {| RF.closure_binders := C; RF.closure_clause := clause;
          RF.closure_env := e |}).
        assert (ClauseReach : A (Guided_back C ctx e (next_id s) level rho clause
          pred (apply_bound_env env term))).
        { eapply Closed; [exact Reach|].
          eapply Guided_select. exact Member. }
        assert (BW : RS.backchain_wf ctx e level clause (apply_bound_env env term) s).
        { destruct W as [SW [DW [EW TW]]].
          pose proof DW as CW. apply Forall_forall with (x := cl) in CW;
            [|exact Member].
          unfold cl in CW. simpl in CW. destruct CW as [CE CP].
          unfold RS.backchain_wf. split; [exact SW|]. split; [exact DW|].
          split; [exact CE|]. split; [exact CP|].
          eapply instantiate_wf; eauto. }
        assert (SelectW : RS.select_wf ctx ctx level (apply_bound_env env term) s).
        { eapply RuleSearchInvariants.atom_select_wf; [exact W|reflexivity]. }
        assert (Step : RS.step (RS.RLeaf ctx env level (RF.GAtom pred term) s)
          RS.RTick (RS.RRunning (RS.RSelect ctx ctx level pred
            (apply_bound_env env term) s))).
        { eapply RS.Step_atom; reflexivity. }
        pose proof (matching_well_formed_step _ _ _ Match Step) as SelectGood.
        assert (BackGood : matching_well_formed
          (RS.RBackchain ctx e level clause pred (apply_bound_env env term) s)).
        { change (matching_well_formed
            (RS.RBackchain ctx (RF.closure_env cl) level
              (RF.closure_clause cl) pred (apply_bound_env env term) s)).
          eapply rule_select_member_matching; eassumption. }
        destruct (RuleSearchScheduling.structural_execution_exists
          (RS.RBackchain ctx e level clause pred (apply_bound_env env term) s)
          (next_id s) ltac:(simpl; auto)) as [bt BT].
        destruct ((proj2 (HeightIH h ltac:(lia))) C ctx e level clause pred
          (apply_bound_env env term) s rho bt bound ClauseReach BW BackGood Model Scoped
          Bound Der BT) as [out [Answer Rep]].
        inversion Ex; subst.
        match goal with
        | Other : RS.step (RS.RLeaf ctx env level (RF.GAtom pred term) s) _ _ |- _ =>
            destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
              as [L K]; subst
        end.
        exists out; split; [|exact Rep]. constructor.
        eapply rule_select_member_fair with (c := cl) (bt := bt); simpl; eauto.
      * eapply rule_search_equality_complete; try eassumption.
        pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ U) as U0.
        rewrite erase_solution_context, erase_marked_translate_context,
          (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U0.
        simpl. apply U_eq.
        exact (uniform_equality_observation _ _ _ _ _ _
          ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U0)).
      * eapply rule_search_true_complete; eassumption.
      * exfalso.
        pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ U) as U0.
        rewrite erase_solution_context, erase_marked_translate_context,
          (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U0.
        eapply (uniform_not_false _ _ _ _ _ _
          ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U0)).
      * rename a into B. rename b into a. rename g1 into b.
        pose proof (RC.ranked_and_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_and_view marked_translate_goal marked_solution_goal] in Obs.
        destruct Obs as [h' [ra [rb [Heq [Re [UA UB]]]]]].
        inversion Heq; subst h'.
        assert (ALe : ra <= rank) by (rewrite Re; apply Nat.le_max_l).
        assert (BLe : rb <= rank) by (rewrite Re; apply Nat.le_max_r).
        assert (AIH : guided_goal_lifting A ra h).
        { destruct (Nat.eq_dec ra rank) as [E|E].
          - subst ra. exact (proj1 (HeightIH h ltac:(lia))).
          - exact (proj1 (RankIH ra ltac:(lia) h)). }
        assert (BIH : guided_goal_lifting A rb h).
        { destruct (Nat.eq_dec rb rank) as [E|E].
          - subst rb. exact (proj1 (HeightIH h ltac:(lia))).
          - exact (proj1 (RankIH rb ltac:(lia) h)). }
        assert (WA : RS.leaf_wf ctx env level a s) by
          (unfold RS.leaf_wf in *; simpl in *; tauto).
        set (kont := RuleSearchScheduling.and_continuation B ctx env level b).
        assert (Step : RS.step (RS.RLeaf ctx env level (RF.GAnd a b) s)
          RS.RTick (RS.RRunning (RS.RProduct (RS.RLeaf ctx env level a s) kont))).
        { unfold kont, RuleSearchScheduling.and_continuation. apply RS.Step_and. }
        pose proof (matching_well_formed_step _ _ _ Match Step) as ProductGood.
        assert (Ready : RuleSearchSchedulingFairness.product_fair_ready
          (RS.RLeaf ctx env level a s) kont).
        { unfold kont. apply RuleSearchScheduling.and_product_fair_ready. exact W. }
        assert (MA : matching_well_formed (RS.RLeaf ctx env level a s)).
        { eapply matching_well_formed_product_left; eassumption. }
        assert (RA : A (Guided_goal B ctx env (next_id s) level rho a)).
        { eapply Closed; [exact Reach|apply Guided_and_l]. }
        assert (RB : A (Guided_goal B ctx env (next_id s) level rho b)).
        { eapply Closed; [exact Reach|apply Guided_and_r]. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WA)) as [lt L].
        destruct (AIH _ ctx env level a s rho lt bound RA WA MA Model Scoped Bound UA L)
          as [mid [In Rep]].
        destruct (guided_conjunction_transport h rb bound B a b ctx env level
          s rho lt mid W UB L In Rep)
          as [residual [WB [MR [SR [Same [UR Preserve]]]]]].
        assert (RB' : A (Guided_goal B ctx env (next_id mid) level residual b)).
        { eapply Closed; [exact RB|]. eapply Guided_goal_rebase; eauto.
          destruct (proj1
            (RuleReductionSyntacticStreamBridge.executes_answer_reaches
              (RS.RLeaf ctx env level a s) mid lt L) In)
            as [u [next [Path AnswerStep]]].
          pose proof (RuleSearchScheduling.tree_structural_reaches _ _ _
            (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WA) Path)
            as Structural.
          destruct (RuleSearchInvariants.structural_step u (RS.RAnswer mid) next
            (next_id s) Structural AnswerStep) as [_ [_ Counter]].
          exact Counter. }
        assert (MB : matching_well_formed (RS.RLeaf ctx env level b mid)).
        { change (matching_well_formed (RS.resume kont mid)).
          eapply matching_well_formed_product_resume; eassumption. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WB)) as [rt R].
        destruct (BIH _ ctx env level b mid residual rt (Nat.max bound (next_id mid))
          RB' WB MB MR SR (Nat.le_max_r _ _) UR R) as [out [InR RepR]].
        inversion Ex; subst.
        match goal with
        | Other : RS.step (RS.RLeaf ctx env level (RF.GAnd a b) s) _ _ |- _ =>
            destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
              as [E C]; subst
        end.
        exists out. split.
        -- constructor.
           eapply (RuleSearchScheduling.and_product_executes_in B ctx env level
             a b s mid lt rt rest (RS.RAnswer out)); eauto.
        -- now apply Preserve.
      * rename a into B. rename b into a. rename g1 into b.
        assert (WA : RS.leaf_wf ctx env level a s) by
          (unfold RS.leaf_wf in *; simpl in *; tauto).
        assert (WB : RS.leaf_wf ctx env level b s) by
          (unfold RS.leaf_wf in *; simpl in *; tauto).
        assert (Step : RS.step (RS.RLeaf ctx env level (RF.GOr a b) s)
          RS.RTick (RS.RRunning (RS.RSum (RS.RLeaf ctx env level a s)
            (RS.RLeaf ctx env level b s)))) by apply RS.Step_or.
        pose proof (matching_well_formed_step _ _ _ Match Step) as MSum.
        assert (MA : matching_well_formed (RS.RLeaf ctx env level a s)).
        { eapply matching_well_formed_sum_left;
            [eapply RuleSearchInvariants.leaf_future_ready; exact WB|exact MSum]. }
        assert (MB : matching_well_formed (RS.RLeaf ctx env level b s)).
        { eapply matching_well_formed_sum_right;
            [eapply RuleSearchInvariants.leaf_future_ready; exact WA|exact MSum]. }
        assert (RA : A (Guided_goal B ctx env (next_id s) level rho a)).
        { eapply Closed; [exact Reach|apply Guided_or_l]. }
        assert (RB : A (Guided_goal B ctx env (next_id s) level rho b)).
        { eapply Closed; [exact Reach|apply Guided_or_r]. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WA)) as [lt L].
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WB)) as [rt R].
        pose proof (RC.ranked_or_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_or_view marked_translate_goal marked_solution_goal] in Obs.
        destruct Obs as [h' [Heq [UA|UB]]]; inversion Heq; subst h'.
        -- destruct ((proj1 (HeightIH h ltac:(lia))) _ ctx env level a s rho lt
             bound RA WA MA Model Scoped Bound UA L) as [out [In Rep]].
           inversion Ex; subst.
           match goal with
           | Other : RS.step (RS.RLeaf ctx env level (RF.GOr a b) s) _ _ |- _ =>
               destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
                 as [E C]; subst
           end.
           exists out; split; [|exact Rep]. constructor.
           eapply (proj2 (RuleSearchScheduling.or_sum_executes_in
             _ ctx env level a b s lt rt rest (RS.RAnswer out) W L R H1)).
           now left.
        -- destruct ((proj1 (HeightIH h ltac:(lia))) _ ctx env level b s rho rt
             bound RB WB MB Model Scoped Bound UB R) as [out [In Rep]].
           inversion Ex; subst.
           match goal with
           | Other : RS.step (RS.RLeaf ctx env level (RF.GOr a b) s) _ _ |- _ =>
               destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
                 as [E C]; subst
           end.
           exists out; split; [|exact Rep]. constructor.
           eapply (proj2 (RuleSearchScheduling.or_sum_executes_in
             _ ctx env level a b s lt rt rest (RS.RAnswer out) W L R H1)).
           now right.
      * rename a into B. rename g into a.
        pose proof (RC.ranked_exists_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_exists_view marked_translate_goal marked_solution_goal] in Obs.
        destruct Obs as [h' [w [Eq [Witness Body]]]]. inversion Eq; subst h'.
        set (theta := fun x =>
          if variable_eq_dec x (next_id s, level) then w else rho x).
        assert (Same : same_below (next_id s) rho theta).
        { intros x X. unfold theta.
          destruct (variable_eq_dec x (next_id s, level));
            [subst; simpl in X; lia|reflexivity]. }
        assert (ThetaW : theta (next_id s, level) = w).
        { unfold theta. destruct (variable_eq_dec (next_id s, level)
            (next_id s, level)); congruence. }
        assert (ThetaScoped : scoped_instance theta).
        { intros x. unfold theta.
          destruct (variable_eq_dec x (next_id s, level));
            [subst x; exact (proj2 Witness)|apply Scoped]. }
        assert (ThetaModel : store_model theta (store s)).
        { eapply store_model_transport;
            [exact (proj1 (proj1 W))|exact Same|exact Model]. }
        pose proof (RuleSearchBridge.rule_leaf_wf_translate B ctx env level
          (RF.GExists a) s W) as PW.
        destruct PW as [PSW [PDW [PEW PAW]]]. simpl in PAW.
        assert (MarkedCtxW : context_wf (next_id s) level
          (erase_context (marked_translate_context ctx))).
        { now rewrite erase_marked_translate_context. }
        assert (MarkedGoalW : goal_wf (next_id s) level
          (erase_goal (marked_translate_goal a))).
        { now rewrite (proj1 erase_marked_translate). }
        assert (BQ : ranked_uniform h rank bound level
          (marked_solution_context theta (marked_translate_context ctx)) (option B)
          (solution_environment theta (extend_environment (fst (fresh level s)) env))
          (marked_solution_goal theta (marked_translate_goal a))).
        { rewrite <- (proj1 marked_solution_formulas_same_below _
            (marked_translate_goal a) (next_id s) level rho theta MarkedGoalW Same).
          eapply (proj1 ranked_uniform_pointwise_mutual); [exact Body| |].
          - eapply marked_solution_context_same_below; eauto.
          - intros [x|]; simpl.
            + eapply subst_logical_same_below; [exact (proj1 (PEW x))|exact Same].
            + symmetry. exact ThetaW. }
        assert (Sub : A (Guided_goal _ ctx
          (extend_environment (LVar (next_id s, level)) env)
          (S (next_id s)) level theta a)).
        { eapply Closed; [exact Reach|]. now apply Guided_exists. }
        assert (Step : RS.step (RS.RLeaf ctx env level (RF.GExists a) s)
          RS.RTick (RS.RRunning (RS.RLeaf ctx
            (extend_environment (fst (fresh level s)) env) level a
            (snd (fresh level s))))).
        { constructor. }
        pose proof (matching_well_formed_step _ _ _ Match Step) as Match'.
        clear ThetaW.
        inversion Ex; subst.
        match goal with
        | Other : RS.step (RS.RLeaf ctx env level (RF.GExists a) s) _ _ |- _ =>
            destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
              as [L C]; subst
        end.
        destruct ((proj1 (HeightIH h ltac:(lia))) _ ctx
          (extend_environment (fst (fresh level s)) env) level a
          (snd (fresh level s)) theta rest (Nat.max bound (S (next_id s))) Sub
          (RuleSearchInvariants.exists_leaf_wf _ _ _ _ _ _ W) Match'
          ThetaModel ThetaScoped ltac:(simpl; apply Nat.le_max_r)) as [out [In Rep]].
        -- simpl. eapply (proj1 ranked_bound_mutual); [exact BQ|apply Nat.le_max_l].
        -- exact H1.
        -- exists out; split; [now constructor|].
           eapply (represents_below_same_trans (next_id s) (S (next_id s)));
             [lia|exact Same|exact Rep].
      * rename a into B. rename g into a.
        pose proof (ranked_wide_forall_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_wide_forall_view marked_translate_goal
          marked_solution_goal] in Obs.
        destruct Obs as [CW [EW [GW [h' [Eq Body]]]]]. inversion Eq; subst h'.
        pose proof (ranked_wide_forall_eigen_bridge h rank (next_id s) bound
          level (marked_solution_context rho (marked_translate_context ctx)) B
          (solution_environment rho env)
          (marked_solution_goal rho (marked_translate_goal a))
          Bound CW EW GW Body) as Swapped.
        assert (Sub : A (Guided_goal _ ctx
          (extend_environment (EVar (next_id s, S level)) env)
          (S (next_id s)) (S level) rho a)).
        { eapply Closed; [exact Reach|apply Guided_forall]. }
        assert (Step : RS.step (RS.RLeaf ctx env level (RF.GForall a) s)
          RS.RTick (RS.RRunning (RS.RLeaf ctx
            (extend_environment (EVar (next_id s, S level)) env) (S level) a
            {| store := store s; next_id := S (next_id s) |}))).
        { constructor. }
        pose proof (matching_well_formed_step _ _ _ Match Step) as Match'.
        inversion Ex; subst.
        match goal with
        | Other : RS.step (RS.RLeaf ctx env level (RF.GForall a) s) _ _ |- _ =>
            destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
              as [L C]; subst
        end.
        destruct ((proj1 (HeightIH h ltac:(lia))) _ ctx
          (extend_environment (EVar (next_id s, S level)) env) (S level) a
          {| store := store s; next_id := S (next_id s) |} rho rest (S bound)
          Sub (RuleSearchInvariants.forall_leaf_wf _ _ _ _ _ _ W)
          Match' Model Scoped ltac:(simpl; lia)) as [out [In Rep]].
        -- simpl. eapply (proj1 ranked_uniform_pointwise_mutual); [exact Swapped| |].
           ++ apply marked_context_pointwise_refl.
           ++ intros [x|]; reflexivity.
        -- exact H1.
        -- exists out; split; [now constructor|].
           eapply (represents_below_same_trans (next_id s) (S (next_id s)));
             [lia|unfold same_below; reflexivity|exact Rep].
      * rename d into B. rename a into d. rename g into a.
        pose proof (ranked_implies_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_implies_view marked_translate_goal marked_solution_goal] in Obs.
        destruct Obs as [h' [Eq Body]]. inversion Eq; subst h'.
        set (cl := {| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |}).
        assert (Sub : A (Guided_goal B (cl :: ctx) env (next_id s) level rho a)).
        { unfold cl. eapply Closed; [exact Reach|apply Guided_implies]. }
        assert (Step : RS.step (RS.RLeaf ctx env level (RF.GImplies d a) s)
          RS.RTick (RS.RRunning (RS.RLeaf (cl :: ctx) env level a s))).
        { unfold cl. constructor. }
        pose proof (matching_well_formed_step _ _ _ Match Step) as Match'.
        inversion Ex; subst.
        match goal with
        | Other : RS.step (RS.RLeaf ctx env level (RF.GImplies d a) s) _ _ |- _ =>
            destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
              as [L C]; subst
        end.
        destruct ((proj1 (HeightIH h ltac:(lia))) _ (cl :: ctx) env level a s rho
          rest bound Sub
          ltac:(unfold cl; eapply RuleSearchInvariants.implies_leaf_wf; exact W)
          Match' Model Scoped Bound ltac:(unfold cl; exact Body) H1)
          as [out [In Rep]].
        exists out; split; [now constructor|exact Rep].
      * pose proof U as FullRank.
        cbn [marked_translate_goal marked_solution_goal] in U.
        pose proof (ranked_rule_observation _ _ _ _ _ _ _ _ _ _ U) as Obs.
        destruct Obs as [hc [rq [rk [Height [Rank [Rq [Rk [Query Cont]]]]]]]].
        assert (Local : guided_local_rule n a d k g1 ctx env
          (next_id s) level rho).
        { eapply Invariant; exact Reach. }
        pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ FullRank)
          as SourceBounded.
        rewrite erase_solution_context, erase_marked_translate_context,
          (proj1 erase_marked_solution), (proj1 erase_marked_translate)
          in SourceBounded.
        pose proof ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ SourceBounded)
          as Source.
        destruct (ranked_wide_prepare_via_small_world _ ctx env level n a d k g1
          s rho bound W Match Model Scoped Source)
          as [vs [a' [d' [sigma [prepared Prepare]]]]].
        destruct (RS.prepare_state_invariant _ level s (proj1 (proj2 (proj1 W)))
          env n a d k vs a' d' sigma prepared (proj1 W) Prepare)
          as [PreparedW [PreparedNext PreparedStore]].
        assert (PreparedQueryW : RS.leaf_wf ctx env level n prepared).
        { pose proof (RuleSearchInvariants.prepare_success_structural q ctx env
            level n a d k g1 s (next_id s) (proj1 (proj2 (proj1 W)))
            vs a' d' sigma prepared W (le_n _) Prepare) as Structural.
          simpl in Structural. destruct Structural as [inner [_ [[Leaf _] _]]].
          exact Leaf. }
        set (alpha := normal_substitution (store s) (proj1 (proj2 (proj1 W)))).
        assert (Alpha : symbolic_canonical_shape (next_id s) alpha).
        { unfold alpha. apply symbolic_canonical_shape_from_store.
          - exact (proj1 (proj1 W)).
          - exact (proj2 (proj2 (proj1 W))). }
        assert (PrepareSymbolic :
          symbolic_prepare (next_id s) level alpha env n a d k =
            Some (vs, a', d', sigma)).
        { unfold alpha. eapply symbolic_prepare_prepare; exact Prepare. }
        assert (AbsRho : guided_absorbs rho alpha).
        { unfold guided_absorbs, alpha.
          now apply model_absorbs_normal_substitution. }
        change (ranked_uniform hc rk bound level
          (marked_solution_context rho
            ({| marked_binders := q;
                marked_body := marked_law a (marked_translate_goal d)
                  (marked_translate_clause k);
                marked_env := env |} :: marked_translate_context ctx)) q
          (solution_environment rho env)
          (marked_solution_goal rho (marked_translate_goal g1))) in Cont.
        destruct (Local (proj1 (proj2 W)) (proj1 (proj2 (proj2 W)))
          (proj2 (proj2 (proj2 W))) alpha vs a' d' sigma Alpha PrepareSymbolic
          bound (S hc) hc rq rk Bound Scoped AbsRho Query Cont)
          as [pi [delta [bpi [hpi [rpi
            [PiScoped [DeltaScoped [PiBound [PiRank [PiAbs [RhoFactor
              [PiQuery Guide]]]]]]]]]]]].
        assert (PiModel : store_model pi (store prepared)).
        { rewrite PreparedStore. unfold alpha in PiAbs.
          now apply Factor.guided_choice_models_input with
            (N := proj1 (proj2 (proj1 W))). }
        set (rc := RuleSearchScheduling.prepared_rule_continuation
          q ctx env level n a' d' vs sigma g1).
        assert (PrepareStep : RS.step
          (RS.RPrepare ctx env level n a d k g1 s) RS.RTick
          (RS.RRunning (RS.RRuleProduct (RS.RLeaf ctx env level n prepared) rc))).
        { unfold rc, RuleSearchScheduling.prepared_rule_continuation.
          eapply RS.Step_prepare_success; exact Prepare. }
        assert (Enter : RS.step
          (RS.RLeaf ctx env level (RF.GRule n a d k g1) s) RS.RTick
          (RS.RRunning (RS.RPrepare ctx env level n a d k g1 s))).
        { apply RS.Step_rule_enter. }
        pose proof (matching_well_formed_step _ _ _ Match Enter) as Ready.
        pose proof (matching_well_formed_step _ _ _ Ready PrepareStep)
          as ProductGood.
        assert (ProductW : RuleSearchInvariants.tree_structural (next_id s)
          (RS.RRuleProduct (RS.RLeaf ctx env level n prepared) rc)).
        { unfold rc, RuleSearchScheduling.prepared_rule_continuation.
          eapply RuleSearchInvariants.prepare_success_structural;
            [exact W|lia|exact Prepare]. }
        assert (QueryGood : matching_well_formed
          (RS.RLeaf ctx env level n prepared)).
        { eapply matching_well_formed_rule_product_left;
            [exact ProductW|exact ProductGood]. }
        assert (QueryReach : A
          (Guided_goal q ctx env (next_id prepared) level pi n)).
        { rewrite PreparedNext. eapply Closed; [exact Reach|].
          eapply Guided_rule_query; eauto. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _
            PreparedQueryW)) as [qt QueryExec].
        assert (PiLess : rpi < rank) by (rewrite Rank; exact PiRank).
        destruct (proj1 (RankIH rpi PiLess hpi) q ctx env level n prepared pi qt
          bpi QueryReach PreparedQueryW QueryGood PiModel PiScoped
          ltac:(rewrite PreparedNext; exact PiBound) PiQuery QueryExec)
          as [mid [QueryIn QueryRep]].
        destruct (proj1
          (RuleReductionSyntacticStreamBridge.executes_answer_reaches
            (RS.RLeaf ctx env level n prepared) mid qt QueryExec) QueryIn)
          as [qu [qn [QueryPath QueryStep]]].
        pose proof (RuleSearchScheduling.tree_structural_reaches _ _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _
            PreparedQueryW) QueryPath) as QueryStructural.
        destruct (RuleSearchInvariants.structural_step qu (RS.RAnswer mid) qn
          (next_id prepared) QueryStructural QueryStep) as [_ [MidW MidBound]].
        pose proof (proj1 (proj2 MidW)) as MidNormal.
        destruct (rule_query_answer_single_factor (next_id prepared) prepared mid
          pi MidNormal (le_n _) QueryRep)
          as [gamma [GammaScoped [GammaModel PiFactor]]].
        set (mu := normal_substitution (store mid) MidNormal).
        assert (MuShape : symbolic_canonical_shape (next_id mid) mu).
        { unfold mu. apply symbolic_canonical_shape_from_store.
          - exact (proj1 MidW).
          - exact (proj2 (proj2 MidW)). }
        assert (GammaAbs : guided_absorbs gamma mu).
        { unfold mu, guided_absorbs.
          now apply model_absorbs_normal_substitution. }
        assert (Frame : guided_fresh_frame (next_id s) a level mu).
        { unfold mu. eapply guided_actual_query_fresh_frame with
            (N := proj1 (proj2 (proj1 W)))
            (vs := vs) (a' := a') (d' := d') (matching := sigma)
            (prepared := prepared) (u := qu) (next := qn); try eassumption.
          - exact (proj1 (proj1 W)).
          - exact (proj1 (proj2 (proj2 (proj2 W)))).
          - exact (proj1 (proj2 (proj2 W))).
          - exact (proj1 (proj2 W)). }
        destruct (rule_query_answer_uniform _ ctx env level n prepared mid qt
          MidNormal PreparedQueryW QueryExec QueryIn)
          as [bmu [MuBound MuUniform]].
        destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ MuUniform)
          as [hmu MuBounded].
        assert (MuMarked : exists rmu, ranked_uniform hmu rmu bmu level
          (marked_solution_context mu (marked_translate_context ctx)) q
          (solution_environment mu env)
          (marked_solution_goal mu (marked_translate_goal n))).
        { eapply (proj1 bounded_uniform_marked_lift); [exact MuBounded| |].
          - now rewrite erase_solution_context, erase_marked_translate_context.
          - now rewrite (proj1 erase_marked_solution), (proj1 erase_marked_translate). }
        destruct MuMarked as [rmu MuMarked].
        pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends
          _ ctx env level n prepared qu mid qn QueryPath QueryStep) as ExtPrepared.
        assert (ExtInitial : lookup_extends (store s) (store mid)).
        { rewrite <- PreparedStore. exact ExtPrepared. }
        assert (InitialFactor : RulePreparationSymbolicInterface.symbolic_factor
          (next_id s) mu alpha mu).
        { unfold mu, alpha. now apply canonical_query_compatible. }
        assert (PiFactor' : RulePreparationSymbolicInterface.symbolic_factor
          (next_id s + a) pi mu gamma).
        { rewrite <- PreparedNext. exact PiFactor. }
        destruct (Guide (next_id mid) mu (next_id prepared) gamma
          bmu hmu rmu ltac:(lia) MuShape InitialFactor ltac:(lia) GammaScoped
          PiFactor GammaAbs Frame MuMarked)
          as [bound' [derived_h [derived_r
            [Bound' [MidBound' [DerivedRank Derived]]]]]].
         set (beta := compose_instance delta gamma).
        assert (BetaData : scoped_instance beta /\ same_below (next_id s) rho beta /\
          store_model beta (store mid)).
        { destruct (Factor.guided_answer_store_factor (next_id s + a)
            rho pi mu delta gamma (store mid) DeltaScoped GammaScoped
            RhoFactor PiFactor' GammaAbs GammaModel) as [S [F [Same [Abs M]]]].
          repeat split; try assumption.
          intros x X. apply Same. lia. }
        destruct BetaData as [BetaScoped [BetaSame BetaModel]].
        assert (DerivedLess : derived_r < rank) by (rewrite Rank; exact DerivedRank).
        set (dc := {| RF.closure_binders := q;
          RF.closure_clause :=
            RulePreparationDerive.derive_ctx mid MidNormal env n a' d'
              vs sigma ctx;
          RF.closure_env := env |}).
        assert (Actual : ranked_uniform derived_h derived_r bound' level
          (marked_solution_context beta (marked_translate_context (dc :: ctx)))
          q (solution_environment beta env)
          (marked_solution_goal beta (marked_translate_goal g1))).
        { unfold dc. cbn [marked_translate_context marked_translate_closure].
          rewrite <- RulePreparationSymbolicGeneralization.symbolic_derived_derive_ctx.
          eapply ranked_continuation_absorb_store; [exact BetaModel|exact Derived]. }
        assert (ContinuationReach :
          A (Guided_goal q (dc :: ctx) env (next_id mid) level beta g1)).
        { unfold dc. rewrite <-
            RulePreparationSymbolicGeneralization.symbolic_derived_derive_ctx.
          eapply Closed; [exact Reach|].
          eapply Guided_rule_continue; eauto; lia. }
        assert (ContinuationGood : matching_well_formed
          (RS.RLeaf (dc :: ctx) env level g1 mid)).
        { change (matching_well_formed (RS.resume_rule rc mid MidNormal)).
          eapply matching_well_formed_rule_product_resume;
            [exact ProductW|exact ProductGood|exact QueryExec|exact QueryIn]. }
        pose proof (proj1 (RuleSearchScheduling.rule_product_fair_ready_of_structural
          _ _ _ ProductW qu QueryPath mid qn QueryStep MidNormal))
          as ContinuationReady.
        pose proof (ContinuationReady _ (RS.Reaches_refl _)) as ContinuationW.
        change (RS.leaf_wf (dc :: ctx) env level g1 mid) in ContinuationW.
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ ContinuationW))
          as [ct ContinuationExec].
        destruct (proj1 (RankIH derived_r DerivedLess derived_h)
          q (dc :: ctx) env level g1 mid beta ct bound' ContinuationReach
          ContinuationW ContinuationGood BetaModel BetaScoped MidBound'
          Actual ContinuationExec) as [out [OutIn OutRep]].
        exists out. split.
        -- eapply (rule_rule_continuation_fair _ ctx env level n a d k g1 s
             (proj1 (proj2 (proj1 W))) vs a' d' sigma prepared
             mid MidNormal qt ct tr (RS.RAnswer out));
             [exact W|exact Prepare|exact QueryExec|exact ContinuationExec
             |exact Ex|exact QueryIn|exact OutIn].
        -- eapply (represents_below_same_trans (next_id s) (next_id mid));
             [lia|exact BetaSame|exact OutRep].
  - intros B ctx env level d p target s rho tr bound Reach W Match Model Scoped
      Bound U Ex.
    destruct h as [|h].
    + pose proof ((proj2 ranked_uniform_erase) _ _ _ _ _ _ _ _ _ _ U) as U0.
      rewrite erase_solution_context, erase_marked_translate_context,
        (proj2 erase_marked_solution), (proj2 erase_marked_translate) in U0.
      pose proof (bounded_uniform_back_zero_observation
        _ _ _ _ _ _ _ _ _ U0 eq_refl) as Obs.
      destruct d; simpl in Obs; try contradiction.
      destruct Obs as [P Eq]. subst p.
      rewrite apply_bound_env_solution_term in Eq.
      eapply rule_backchain_fact_complete; eassumption.
    + destruct d as [pred head|body pred head|body|a b].
      * pose proof ((proj2 ranked_uniform_erase) _ _ _ _ _ _ _ _ _ _ U) as U0.
        rewrite erase_solution_context, erase_marked_translate_context,
          (proj2 erase_marked_solution), (proj2 erase_marked_translate) in U0.
        pose proof (PureSearchLifting.uniform_back_fact_observation
          _ _ _ _ _ _ _ _
          ((proj2 bounded_uniform_forget) _ _ _ _ _ _ _ _ _ U0)) as Obs.
        simpl in Obs. destruct Obs as [P Eq]. subst p.
        rewrite apply_bound_env_solution_term in Eq.
        eapply rule_backchain_fact_complete; eassumption.
      * rename body into B. rename pred into body. rename head into pred.
        rename t into head.
        pose proof (RC.ranked_back_rule_view_valid _ _ _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_back_rule_view marked_translate_clause
          marked_solution_clause] in Obs.
        destruct Obs as [P [Eq [h' [Height Body]]]]. subst p.
        inversion Height; subst h'. rewrite apply_bound_env_solution_term in Eq.
        assert (PW : PureSearchInvariants.backchain_wf
          (erase_context (marked_translate_context ctx)) env level
          (DImplies (erase_goal (marked_translate_goal body)) pred head) target s).
        { destruct W as [SW [CW [EW [[BW HW] TW]]]].
          unfold PureSearchInvariants.backchain_wf. split; [exact SW|].
          split.
          - rewrite erase_marked_translate_context.
            now apply RuleTranslationContext.translate_context_wf.
          - split; [exact EW|]. split; [|exact TW].
            simpl. split; [|exact HW]. rewrite (proj1 erase_marked_translate).
            apply (proj2 (proj1 RuleTranslation.translate_wf _ body _ _)). exact BW. }
        destruct (guided_backchain_unifier h rank bound B
          (marked_translate_context ctx) env level (marked_translate_goal body)
          pred head target s rho PW Model Scoped Eq Body)
          as [mid [residual
            [Unify [PureW [Counter [MQ [SQ [Same [UQ Preserve]]]]]]]]].
        assert (Sub0 : A (Guided_goal B ctx env (next_id s) level rho body)).
        { eapply Closed; [exact Reach|]. now apply Guided_back_body. }
        assert (Sub : A (Guided_goal B ctx env (next_id mid) level residual body)).
        { eapply Closed; [exact Sub0|]. now apply Guided_goal_rebase. }
        assert (Step : RS.step (RS.RBackchain ctx env level
          (RF.DImplies body pred head) pred target s) RS.RTick
          (RS.RRunning (RS.RLeaf ctx env level body mid))).
        { eapply RS.Step_back_implies_success; [reflexivity|exact Unify]. }
        pose proof (matching_well_formed_step _ _ _ Match Step) as Match'.
        assert (WB : RS.leaf_wf ctx env level body mid).
        { eapply RuleSearchInvariants.back_implies_success_wf in W;
            [exact (proj1 W)| |]; [reflexivity|exact Unify]. }
        inversion Ex; subst.
        match goal with
        | Other : RS.step (RS.RBackchain ctx env level
            (RF.DImplies body pred head) pred target s) _ _ |- _ =>
            destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
              as [L C]; subst
        end.
        destruct ((proj1 (HeightIH h ltac:(lia))) B ctx env level body mid
          residual rest (Nat.max bound (next_id mid)) Sub WB Match' MQ SQ
          (Nat.le_max_r _ _) UQ H1) as [out [In Rep]].
        exists out; split; [now constructor|now apply Preserve].
      * rename body into B. rename d into body.
        pose proof (RC.ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_back_forall_view marked_translate_clause
          marked_solution_clause] in Obs.
        destruct Obs as [h' [w [Height [Witness Der]]]]. inversion Height; subst h'.
        set (theta := fun x =>
          if variable_eq_dec x (next_id s, level) then w else rho x).
        assert (Same : same_below (next_id s) rho theta).
        { intros x X. unfold theta.
          destruct (variable_eq_dec x (next_id s, level));
            [subst; simpl in X; lia|reflexivity]. }
        assert (ThetaW : theta (next_id s, level) = w).
        { unfold theta. destruct (variable_eq_dec (next_id s, level)
            (next_id s, level)); congruence. }
        assert (ThetaScoped : scoped_instance theta).
        { intros x. unfold theta.
          destruct (variable_eq_dec x (next_id s, level));
            [subst x; exact (proj2 Witness)|apply Scoped]. }
        assert (ThetaModel : store_model theta (store s)).
        { eapply store_model_transport;
            [exact (proj1 (proj1 W))|exact Same|exact Model]. }
        destruct W as [SW [DW [EW [CW TW]]]].
        assert (PC : clause_wf (next_id s) level
          (erase_clause (marked_translate_clause body))).
        { rewrite (proj2 erase_marked_translate).
          apply (proj2 (proj2 RuleTranslation.translate_wf _ body _ _)). exact CW. }
        assert (PD : context_wf (next_id s) level
          (erase_context (marked_translate_context ctx))).
        { rewrite erase_marked_translate_context.
          now apply RuleTranslationContext.translate_context_wf. }
        assert (BQ : ranked_uniform_back h rank bound level
          (marked_solution_context theta (marked_translate_context ctx)) (option B)
          (solution_environment theta (extend_environment (fst (fresh level s)) env))
          (marked_solution_clause theta (marked_translate_clause body)) p
          (subst_logical theta target)).
        { rewrite <- (proj2 marked_solution_formulas_same_below _
            (marked_translate_clause body) (next_id s) level rho theta PC Same).
          rewrite <- (subst_logical_same_below _ _ _ _ (proj1 TW) Same).
          eapply (proj2 ranked_uniform_pointwise_mutual); [exact Der| |].
          - eapply marked_solution_context_same_below; eauto.
          - intros [x|]; simpl.
            + eapply subst_logical_same_below; [exact (proj1 (EW x))|exact Same].
            + symmetry. exact ThetaW. }
        assert (Sub : A (Guided_back _ ctx
          (extend_environment (LVar (next_id s, level)) env)
          (S (next_id s)) level theta body p target)).
        { eapply Closed; [exact Reach|]. now apply Guided_back_forall. }
        assert (W : RS.backchain_wf ctx env level (RF.DForall body) target s).
        { unfold RS.backchain_wf; simpl; auto. }
        assert (Step : RS.step (RS.RBackchain ctx env level
          (RF.DForall body) p target s) RS.RTick
          (RS.RRunning (RS.RBackchain ctx
            (extend_environment (fst (fresh level s)) env) level body p target
            (snd (fresh level s))))).
        { constructor. }
        pose proof (matching_well_formed_step _ _ _ Match Step) as Match'.
        clear ThetaW.
        inversion Ex; subst.
        match goal with
        | Other : RS.step (RS.RBackchain ctx env level (RF.DForall body)
            p target s) _ _ |- _ =>
            destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
              as [L C]; subst
        end.
        destruct ((proj2 (HeightIH h ltac:(lia))) _ ctx
          (extend_environment (fst (fresh level s)) env) level body p target
          (snd (fresh level s)) theta rest (Nat.max bound (S (next_id s))) Sub
          ltac:(eapply RuleSearchInvariants.back_forall_wf; exact W)
          Match' ThetaModel ThetaScoped ltac:(simpl; apply Nat.le_max_r))
          as [out [In Rep]].
        -- simpl. eapply (proj2 ranked_bound_mutual); [exact BQ|apply Nat.le_max_l].
        -- exact H1.
        -- exists out; split; [now constructor|].
           eapply (represents_below_same_trans (next_id s) (S (next_id s)));
             [lia|exact Same|exact Rep].
      * rename a into B. rename b into a. rename d1 into b.
        assert (WA : RS.backchain_wf ctx env level a target s) by
          (unfold RS.backchain_wf in *; simpl in *; tauto).
        assert (WB : RS.backchain_wf ctx env level b target s) by
          (unfold RS.backchain_wf in *; simpl in *; tauto).
        assert (SA : RuleSearchInvariants.tree_structural (next_id s)
          (RS.RBackchain ctx env level a p target s)).
        { simpl. split; [exact WA|lia]. }
        assert (SB : RuleSearchInvariants.tree_structural (next_id s)
          (RS.RBackchain ctx env level b p target s)).
        { simpl. split; [exact WB|lia]. }
        assert (Step : RS.step (RS.RBackchain ctx env level (RF.DAnd a b)
          p target s) RS.RTick (RS.RRunning (RS.RSum
            (RS.RBackchain ctx env level a p target s)
            (RS.RBackchain ctx env level b p target s)))) by apply RS.Step_back_and.
        pose proof (matching_well_formed_step _ _ _ Match Step) as MSum.
        assert (MA : matching_well_formed (RS.RBackchain ctx env level a p target s)).
        { eapply matching_well_formed_sum_left;
            [eapply RuleSearchInvariants.structural_future_ready; exact SB|exact MSum]. }
        assert (MB : matching_well_formed (RS.RBackchain ctx env level b p target s)).
        { eapply matching_well_formed_sum_right;
            [eapply RuleSearchInvariants.structural_future_ready; exact SA|exact MSum]. }
        assert (RA : A (Guided_back B ctx env (next_id s) level rho a p target)).
        { eapply Closed; [exact Reach|apply Guided_back_and_l]. }
        assert (RB : A (Guided_back B ctx env (next_id s) level rho b p target)).
        { eapply Closed; [exact Reach|apply Guided_back_and_r]. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _ SA) as [lt L].
        destruct (RuleSearchScheduling.structural_execution_exists _ _ SB) as [rt R].
        pose proof (RC.ranked_back_and_view_valid _ _ _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_back_and_view marked_translate_clause marked_solution_clause] in Obs.
        destruct Obs as [h' [Height [UA|UB]]]; inversion Height; subst h'.
        -- destruct ((proj2 (HeightIH h ltac:(lia))) _ ctx env level a p target s
             rho lt bound RA WA MA Model Scoped Bound UA L) as [out [In Rep]].
           inversion Ex; subst.
           match goal with
           | Other : RS.step (RS.RBackchain ctx env level (RF.DAnd a b)
               p target s) _ _ |- _ =>
               destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
                 as [E C]; subst
           end.
           exists out; split; [|exact Rep]. constructor.
           eapply (proj2 (RuleSearchSchedulingFairness.sum_executes_in
             _ _ _ _ _ (RS.RAnswer out)
              RuleSearchSchedulingStepDeterminism.step_unique L R H1)).
           now left.
        -- destruct ((proj2 (HeightIH h ltac:(lia))) _ ctx env level b p target s
             rho rt bound RB WB MB Model Scoped Bound UB R) as [out [In Rep]].
           inversion Ex; subst.
           match goal with
           | Other : RS.step (RS.RBackchain ctx env level (RF.DAnd a b)
               p target s) _ _ |- _ =>
               destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
                 as [E C]; subst
           end.
           exists out; split; [|exact Rep]. constructor.
           eapply (proj2 (RuleSearchSchedulingFairness.sum_executes_in
             _ _ _ _ _ (RS.RAnswer out)
              RuleSearchSchedulingStepDeterminism.step_unique L R H1)).
           now right.
Qed.

(** Для каждой scoped-модели входного хранилища, удовлетворяющей открытой
    семантической секвенции во всех моделях Крипке, любое заданное исполнение
    содержит представляющий её ответ. Корневая принадлежность семейства
    предъявляется вместе с его замкнутостью и инвариантом; также требуются
    корректный лист и [matching_well_formed]. Ответ может зависеть от
    решения и исполнения, а существование семейства с этими свойствами
    данной теоремой не доказывается. *)
Theorem guided_kripke_completeness :
  forall A B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s rho tr,
  guided_family_closed A -> guided_family_invariant A ->
  guided_family_root A B ctx env (next_id s) level rho g ->
  RS.leaf_wf ctx env level g s ->
  matching_well_formed (RS.RLeaf ctx env level g s) ->
  store_model rho (store s) -> scoped_instance rho ->
  PureSemanticsSolution.open_solution_valid
    (RuleTranslationContext.translate_context ctx) env
    (RuleTranslation.translate_goal g) rho ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros A B ctx env level g s rho tr Closed Invariant Root W Match Model
    Scoped Valid Exec.
  destruct (ranked_wide_semantic_source B ctx env level g s rho W Scoped Valid)
    as [bound [h [rank [Bound U]]]].
  eapply (proj1 (guided_conditional_lifting_mutual A Closed Invariant rank h));
    eassumption.
Qed.
