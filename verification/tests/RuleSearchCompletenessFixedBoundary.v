From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Pure.PureSemanticsSolution.
Require Rule.RuleTranslationContext.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.Uniform.PureUniformTransport
  Pure.Uniform.PureUniformObservations Pure.Search.PureSearchLifting
  Kripke Pure.PureSemantics.
Require Import Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas Rule.Search.RuleSearch.
Require Pure.Herbrand.PureHerbrandCompleteness.

Module RF := RuleFormulas.
Module RS := RuleSearch.

Require Import Pure.PureSolution.
Require Rule.RuleTranslation Rule.Search.RuleSearchBridge
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Pure.Search.PureSearchInvariants Pure.Search.PureSearchPreparation
  Unification.Unification Unification.UnificationSoundness.
Require Import Rule.Preparation.RulePreparationSymbolic.

(** * Условная полнота на фиксированной границе

    Конечный равномерный вывод снабжается метками и рангом. Для обычных
    правил достаточно уменьшения высоты при неизменном ранге; в случае
    [GRule] локальный ранговый контракт даёт строго меньший ранг продолжения,
    хотя высота и ранг вспомогательного вывода фактического ответа запроса
    заранее не ограничены. Индукция идёт сначала по рангу, затем по высоте.

    Ранговое условие остаётся отдельной гипотезой: ниже не утверждается ни
    его истинность, ни следование из [symbolic_invariant]. Операционное
    [matching_well_formed] используется в неизменном виде. Справедливость
    и детерминированность шагов переносят найденное конечное наблюдение
    вспомогательной ветви в любое заданное исполнение исходного дерева;
    завершение всего потока не требуется и не следует. *)

(** Замена решения на совпадающее ниже границы сохраняет высоту и ранг
    прямого вывода; корректность требуется только исходным данным. *)
Theorem ranked_solution_same_below : forall h r B (g : marked_goal B) d
    (e : environment B) n l rho q,
  context_wf n l (erase_context d) -> environment_wf n l e ->
  goal_wf n l (erase_goal g) -> same_below n rho q ->
  ranked_uniform h r n l (marked_solution_context rho d) B
    (solution_environment rho e) (marked_solution_goal rho g) ->
  ranked_uniform h r n l (marked_solution_context q d) B
    (solution_environment q e) (marked_solution_goal q g).
Proof.
  intros h r B g d e n l rho q D E G S U.
  rewrite <- (proj1 marked_solution_formulas_same_below B g n l rho q G S).
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact U| |].
  - eapply marked_solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.

(** Для обратного вывода дополнительно ограничивается исходный терм цели;
    его образы, как и образы решений, не обязаны быть ограничены. *)
Theorem ranked_back_solution_same_below : forall h r B
    (c : marked_clause B) d (e : environment B) n l p target rho q,
  context_wf n l (erase_context d) -> environment_wf n l e ->
  clause_wf n l (erase_clause c) -> ids_below n target -> same_below n rho q ->
  ranked_uniform_back h r n l (marked_solution_context rho d) B
    (solution_environment rho e) (marked_solution_clause rho c) p
    (subst_logical rho target) ->
  ranked_uniform_back h r n l (marked_solution_context q d) B
    (solution_environment q e) (marked_solution_clause q c) p
    (subst_logical q target).
Proof.
  intros h r B c d e n l p target rho q D E C T S U.
  rewrite <- (proj2 marked_solution_formulas_same_below B c n l rho q C S).
  rewrite <- (subst_logical_same_below n rho q target T S).
  eapply (proj2 ranked_uniform_pointwise_mutual); [exact U| |].
  - eapply marked_solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.

(** Фактический ответ левой части конъюнкции переносит помеченный вывод
    правой части на остаточное решение и новую границу без изменения высоты
    или ранга. Ограничены лишь исходные данные листа, а не все образы [rho]. *)
Theorem ranked_rule_conjunction_transport :
  forall h rank B (a b : RuleFormulas.goal B)
    (ctx : RuleFormulas.context) (env : environment B) level s rho lt mid,
  RuleSearch.leaf_wf ctx env level (RuleFormulas.GAnd a b) s ->
  ranked_uniform h rank (next_id s) level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env) (marked_solution_goal rho
      (marked_translate_goal b)) ->
  RuleSearch.executes
    (RuleSearch.RRunning (RuleSearch.RLeaf ctx env level a s)) lt ->
  in_stream (RuleSearch.RAnswer mid) lt ->
  represents_below (next_id s) rho mid ->
  exists q, RuleSearch.leaf_wf ctx env level b mid /\
    store_model q (store mid) /\ scoped_instance q /\
    ranked_uniform h rank (next_id mid) level
      (marked_solution_context q (marked_translate_context ctx)) B
      (solution_environment q env) (marked_solution_goal q
        (marked_translate_goal b)) /\
    forall out, represents_below (next_id mid) q out ->
      represents_below (next_id s) rho out.
Proof.
  intros h rank B a b ctx env level s rho lt mid W U Ex In Rep.
  assert (WA : RuleSearch.leaf_wf ctx env level a s).
  { unfold RuleSearch.leaf_wf in *; simpl in *; tauto. }
  destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    (RuleSearch.RLeaf ctx env level a s) mid lt Ex) In)
    as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.tree_structural_reaches _ _ _
    (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WA) Reach)
    as Structural.
  destruct (RuleSearchInvariants.structural_step u (RuleSearch.RAnswer mid) next
    (next_id s) Structural Step) as [_ [SW Bound]].
  destruct (represents_below_residual _ _ _ (proj1 (proj2 SW)) Rep)
    as [q [SC [Model Same]]].
  destruct W as [_ [CW [EW [AW BW]]]].
  assert (PW : context_wf (next_id s) level
    (erase_context (marked_translate_context ctx))).
  { rewrite erase_marked_translate_context.
    now apply RuleTranslationContext.translate_context_wf. }
  assert (PB : goal_wf (next_id s) level
    (erase_goal (marked_translate_goal b))).
  { rewrite (proj1 erase_marked_translate).
    apply (proj2 (proj1 RuleTranslation.translate_wf _ b _ _)). exact BW. }
  exists q. split.
  - unfold RuleSearch.leaf_wf. split; [exact SW|]. split.
    + eapply RuleSearchInvariants.context_wf_mono;
        [exact Bound|apply le_n|exact CW].
    + split.
      * intros x. eapply runtime_wf_mono; [exact Bound|apply le_n|apply EW].
      * eapply (proj1 RuleFormulas.formulas_wf_mono);
          [exact Bound|apply le_n|exact BW].
  - split; [exact Model|]. split; [exact SC|]. split.
    + eapply (proj1 ranked_bound_mutual); [|exact Bound].
      eapply ranked_solution_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** Унификация головы помеченного правила переносит вывод его тела к
    остаточной модели, сохраняя высоту и ранг. Условие ограниченности
    относится к исходной секвенции; образы целевого решения не ограничены. *)
Theorem ranked_backchain_rule_unifier : forall h rank B d
    (env : environment B) level (body : marked_goal B) p head target s rho,
  PureSearchInvariants.backchain_wf (erase_context d) env level
    (DImplies (erase_goal body) p head) target s ->
  store_model rho (store s) -> scoped_instance rho ->
  subst_logical rho (apply_bound_env env head) = subst_logical rho target ->
  ranked_uniform h rank (next_id s) level (marked_solution_context rho d) B
    (solution_environment rho env) (marked_solution_goal rho body) ->
  exists mid q,
    Unification.unify [(apply_bound_env env head, target)] s (Some mid) /\
    PureSearchInvariants.leaf_wf (erase_context d) env level
      (erase_goal body) mid /\
    store_model q (store mid) /\ scoped_instance q /\
    ranked_uniform h rank (next_id mid) level (marked_solution_context q d) B
      (solution_environment q env) (marked_solution_goal q body) /\
    forall out, represents_below (next_id mid) q out ->
      represents_below (next_id s) rho out.
Proof.
  intros h rank B d env level body p head target s rho W M SC Eq U.
  destruct W as [SW [D [E [[Body Head] Target]]]].
  destruct (instantiate_wf head env (next_id s) level (apply_bound_env env head)
    Head E eq_refl) as [HB _].
  destruct (PureSearchPreparation.equation_has_representing_unifier
    _ _ _ _ SW HB (proj1 Target) M SC Eq) as [mid [Unify Rep]].
  destruct (UnificationSoundness.unification_state_wf
    _ _ _ _ SW HB (proj1 Target) Unify) as [MW Bound].
  destruct (represents_below_residual _ _ _ (proj1 (proj2 MW)) Rep)
    as [q [QS [QM Same]]].
  exists mid, q. split; [exact Unify|]. split.
  - unfold PureSearchInvariants.leaf_wf. split; [exact MW|]. split.
    + eapply context_wf_mono; [exact Bound|apply le_n|exact D].
    + split.
      * intros x. eapply runtime_wf_mono; [exact Bound|apply le_n|apply E].
      * eapply (proj1 formulas_wf_mono); [exact Bound|apply le_n|exact Body].
  - split; [exact QM|]. split; [exact QS|]. split.
    + eapply (proj1 ranked_bound_mutual); [|exact Bound].
      eapply ranked_solution_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** Кандидат локального рангового контракта сформулирован только через
    символическую подготовку, две факторизации и помеченные чистые выводы.
    Граница и ранг вывода запроса при [query_solution] независимы от рангов
    двух исходных ветвей при [target] и от выходной границы [m].
    Никакой ответ, исполнение или сертификат поиска не предполагаются.

    Выходной ранг не превосходит максимум рангов двух исходных ветвей;
    благодаря отмеченному корню это меньше ранга родительского вывода.
    Высота выходного вывода не оценивается.

    Это условное исследовательское свойство, а не доказанная продуктивность
    и не утверждение о следовании из прежнего инварианта. Для последующего
    широкого lifting используется отдельный вариант с независимой границей
    исходных ветвей, а не неявное уменьшение этой границы. *)
Definition ranked_symbolic_local {B} (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) (ctx : RuleFormulas.context)
    (env : environment B) old level : Prop :=
  RuleFormulas.context_wf old level ctx -> environment_wf old level env ->
  RuleFormulas.goal_wf old level (RuleFormulas.GRule q n a d k) ->
  forall initial vs a' d' matching,
  scoped_instance initial ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  forall b_theta m h_theta r_theta hq hk rq rk target query_solution residual,
  old + n <= m ->
  scoped_instance target -> scoped_instance query_solution ->
  scoped_instance residual ->
  RulePreparationSymbolicInterface.symbolic_factor old query_solution initial query_solution ->
  RulePreparationSymbolicInterface.symbolic_factor (old + n) target query_solution residual ->
  (forall x, subst_logical residual (query_solution x) = residual x) ->
  ranked_uniform h_theta r_theta b_theta level
    (marked_solution_context query_solution (marked_translate_context ctx)) B
    (solution_environment query_solution env)
    (marked_solution_goal query_solution (marked_translate_goal q)) ->
  ranked_uniform hq rq old level
    (marked_solution_context target (marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal q)) ->
  let law := {| marked_binders := B;
    marked_body := marked_law n (marked_translate_goal a)
      (marked_translate_clause d);
    marked_env := env |} in
  ranked_uniform hk rk old level
    (marked_solution_context target (law :: marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal k)) ->
  let derived := {| marked_binders := B;
    marked_body := marked_translate_clause
      (RulePreparationSymbolicGeneralization.symbolic_derived query_solution
        (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx);
    marked_env := env |} in
  exists h rank, rank <= Nat.max rq rk /\
    ranked_uniform h rank m level
      (marked_solution_context residual
        (derived :: marked_solution_context query_solution
          (marked_translate_context ctx))) B
      (solution_environment residual (solution_environment query_solution env))
      (marked_solution_goal residual
        (marked_solution_goal query_solution (marked_translate_goal k))).

(** Символическое замыкание проверяет локальный кандидат на каждой достижимой
    конструкции и каждом контексте достижимых программных формул. Само
    определение не утверждает, что это свойство выполнено. *)
Definition ranked_symbolic_invariant {B} (root : RuleFormulas.goal B)
    (program : RuleFormulas.context) : Prop :=
  forall C (q : RuleFormulas.goal C) n
    (a : RuleFormulas.goal (RuleFormulas.binders n C))
    (d : RuleFormulas.clause (RuleFormulas.binders n C)) k ctx
    (env : environment C) old level,
  symbolic_reachable root program
    (Symbolic_goal C (RuleFormulas.GRule q n a d k)) ->
  (forall c, In c ctx ->
    symbolic_reachable root program
      (Symbolic_clause (RuleFormulas.closure_binders c)
        (RuleFormulas.closure_clause c))) ->
  RuleFormulas.context_wf old level ctx -> environment_wf old level env ->
  RuleFormulas.goal_wf old level (RuleFormulas.GRule q n a d k) ->
  ranked_symbolic_local q n a d k ctx env old level.

(** Непомеченный ограниченный вывод фактического решения запроса поднимается
    над именно данным помеченным переводом. Полученный ранг существует в
    [Prop] и не ограничивается рангами исходных ветвей. *)
Lemma ranked_query_lift_unbounded_rank :
  forall h bound B (q : RF.goal B) (ctx : RF.context)
    (env : environment B) level theta,
  bounded_uniform h bound level
    (solution_context theta (RuleTranslationContext.translate_context ctx)) B
    (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  exists rank, ranked_uniform h rank bound level
    (marked_solution_context theta (marked_translate_context ctx)) B
    (solution_environment theta env)
    (marked_solution_goal theta (marked_translate_goal q)).
Proof.
  intros h bound B q ctx env level theta U.
  eapply (proj1 bounded_uniform_marked_lift); [exact U| |].
  - now rewrite erase_solution_context, erase_marked_translate_context.
  - now rewrite (proj1 erase_marked_solution), (proj1 erase_marked_translate).
Qed.

(** Локальный контракт даёт продолжение строго меньшего ранга относительно
    двух исходных ветвей при [target]. Ранг и граница фактического вывода
    запроса при [theta] произвольны и никак не сравниваются с исходными. *)
Lemma ranked_local_strict_transfer :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    ctx (env : environment B) old level initial vs a' d' matching
    b_theta m h_theta r_theta hq hk rq rk target theta residual,
  ranked_symbolic_local q n a d k ctx env old level ->
  RF.context_wf old level ctx -> environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  scoped_instance initial ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  old + n <= m ->
  scoped_instance target -> scoped_instance theta -> scoped_instance residual ->
  RulePreparationSymbolicInterface.symbolic_factor old theta initial theta ->
  RulePreparationSymbolicInterface.symbolic_factor (old + n) target theta residual ->
  (forall x, subst_logical residual (theta x) = residual x) ->
  ranked_uniform h_theta r_theta b_theta level
    (marked_solution_context theta (marked_translate_context ctx)) B
    (solution_environment theta env)
    (marked_solution_goal theta (marked_translate_goal q)) ->
  ranked_uniform hq rq old level
    (marked_solution_context target (marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal q)) ->
  let law := {| marked_binders := B;
    marked_body := marked_law n (marked_translate_goal a)
      (marked_translate_clause d); marked_env := env |} in
  ranked_uniform hk rk old level
    (marked_solution_context target (law :: marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal k)) ->
  let derived := {| marked_binders := B;
    marked_body := marked_translate_clause
      (RulePreparationSymbolicGeneralization.symbolic_derived theta
        (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx);
    marked_env := env |} in
  exists h rank, rank < S (Nat.max rq rk) /\
    ranked_uniform h rank m level
      (marked_solution_context residual
        (derived :: marked_solution_context theta
          (marked_translate_context ctx))) B
      (solution_environment residual (solution_environment theta env))
      (marked_solution_goal residual
        (marked_solution_goal theta (marked_translate_goal k))).
Proof.
  cbn zeta.
  intros B q n a d k ctx env old level initial vs a' d' matching
    b_theta m h_theta r_theta hq hk rq rk target theta residual
    Local CW EW GW Init Prep Bound T Q R F1 F2 Absorb QueryTheta Query Law.
  destruct (Local CW EW GW initial vs a' d' matching Init Prep
    b_theta m h_theta r_theta hq hk rq rk target theta residual Bound T Q R
    F1 F2 Absorb QueryTheta Query Law)
    as [h [rank [Le Der]]].
  exists h, rank. split; [|exact Der].
  lia.
Qed.

(** Предикат прямой части индукции отделяет выбор меньшего ранга от выбора
    меньшей высоты; он не меняет условий исходного утверждения. *)
Definition ranked_goal_lifting {B0} (root : RF.goal B0) program rank h : Prop :=
  forall B (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s rho tr,
  symbolic_reachable root program (Symbolic_goal B g) ->
  symbolic_context_reachable root program ctx ->
  RS.leaf_wf ctx env level g s ->
  matching_well_formed (RS.RLeaf ctx env level g s) ->
  store_model rho (store s) -> scoped_instance rho ->
  ranked_uniform h rank (next_id s) level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal g)) ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.

(** Наблюдение всеобщей цели сохраняет именно свежую eigen-переменную,
    используемую в исходном выводе. *)
Definition ranked_forall_view h rank n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal X return environment X -> Prop with
   | MGForall a => fun e =>
       exists h', h = S h' /\
         ranked_uniform h' rank (S n) (S l) ctx (option _)
           (extend_environment (EVar (n, S l)) e) a
   | _ => fun _ => True
   end) env.

(** Наблюдатель всеобщей цели выводится без зависимой инверсии. *)
Lemma ranked_forall_view_valid : forall h rank n l ctx B
    (env : environment B) g,
  ranked_uniform h rank n l ctx B env g ->
  ranked_forall_view h rank n l ctx B env g.
Proof.
  intros h rank n l ctx B env g U. destruct U; cbn [ranked_forall_view];
    try exact I. eauto.
Qed.

(** Условный совместный lifting для полного языка. Индукция должна быть
    лексикографической по рангу и высоте и использовать реальное отношение
    [matching_well_formed], а не усиленный вариант сопоставления.

    В случае [GRule] фактический ответ запроса даёт факторизации и отдельный
    помеченный вывод при нормальной подстановке. Локальный контракт оценивает
    продолжение по рангам исходных ветвей; справедливость переносит его ответ
    в исходное исполнение. Остальные правила уменьшают высоту, не увеличивая
    ранг. *)
Theorem ranked_conditional_lifting_mutual :
  forall B0 (root : RF.goal B0) program,
  symbolic_invariant root program ->
  ranked_symbolic_invariant root program ->
  forall rank h,
  (forall B (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s rho tr,
    symbolic_reachable root program (Symbolic_goal B g) ->
    symbolic_context_reachable root program ctx ->
    RS.leaf_wf ctx env level g s ->
    matching_well_formed (RS.RLeaf ctx env level g s) ->
    store_model rho (store s) -> scoped_instance rho ->
    ranked_uniform h rank (next_id s) level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho (marked_translate_goal g)) ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
    exists out, in_stream (RS.RAnswer out) tr /\
      represents_below (next_id s) rho out) /\
  (forall B (ctx : RF.context) (env : environment B) level
    (d : RF.clause B) p target s rho tr,
    symbolic_reachable root program (Symbolic_clause B d) ->
    symbolic_context_reachable root program ctx ->
    RS.backchain_wf ctx env level d target s ->
    matching_well_formed (RS.RBackchain ctx env level d p target s) ->
    store_model rho (store s) -> scoped_instance rho ->
    ranked_uniform_back h rank (next_id s) level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_clause rho (marked_translate_clause d)) p
      (subst_logical rho target) ->
    RS.executes (RS.RRunning (RS.RBackchain ctx env level d p target s)) tr ->
    exists out, in_stream (RS.RAnswer out) tr /\
      represents_below (next_id s) rho out).
Proof.
  intros B0 root program OldInvariant RankedInvariant rank.
  induction rank as [rank RankIH] using lt_wf_ind.
  intro h. induction h as [h HeightIH] using lt_wf_ind.
  split.
  - intros B ctx env level g s rho tr Reach Ctx W Match M SC U Ex.
    destruct h as [|h].
    + pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ U) as U0.
      rewrite erase_solution_context, erase_marked_translate_context,
        (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U0.
      pose proof (bounded_uniform_zero_observation _ _ _ _ _ _ _ U0 eq_refl)
        as Obs.
      destruct g; simpl in Obs; try contradiction.
      * eapply rule_search_equality_complete; try eassumption.
        eapply (proj1 bounded_uniform_forget); exact U0.
      * eapply rule_search_true_complete; eassumption.
    + destruct g as [p t|a b| | |a b|a b|a|a|d a|q n a d k].
      * rename p into B. rename t into pred. rename t0 into term.
        pose proof (ranked_atom_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_atom_view marked_translate_goal marked_solution_goal] in Obs.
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
        assert (ClauseReach : symbolic_reachable root program
          (Symbolic_clause C clause)).
        { exact (Ctx cl Member). }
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
          (apply_bound_env env term) s rho bt ClauseReach Ctx BW BackGood M SC Der BT)
          as [out [Answer Rep]].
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
        eapply (proj1 bounded_uniform_forget); exact U0.
      * eapply rule_search_true_complete; eassumption.
      * exfalso.
        pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ U) as U0.
        rewrite erase_solution_context, erase_marked_translate_context,
          (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U0.
        eapply (uniform_not_false _ _ _ _ _ _
          ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U0)).
      * rename a into B. rename b into a. rename g1 into b.
        pose proof (ranked_and_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_and_view marked_translate_goal marked_solution_goal] in Obs.
        destruct Obs as [h' [ra [rb [Heq [Re [UA UB]]]]]].
        inversion Heq; subst h'.
        assert (ALe : ra <= rank) by (rewrite Re; apply Nat.le_max_l).
        assert (BLe : rb <= rank) by (rewrite Re; apply Nat.le_max_r).
        assert (AIH : ranked_goal_lifting root program ra h).
        { destruct (Nat.eq_dec ra rank) as [E|E].
          - subst ra. exact (proj1 (HeightIH h ltac:(lia))).
          - exact (proj1 (RankIH ra ltac:(lia) h)). }
        assert (BIH : ranked_goal_lifting root program rb h).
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
        assert (RA : symbolic_reachable root program (Symbolic_goal _ a)).
        { eapply Reach_child; [exact Reach|apply Child_and_l]. }
        assert (RB : symbolic_reachable root program (Symbolic_goal _ b)).
        { eapply Reach_child; [exact Reach|apply Child_and_r]. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WA)) as [lt L].
        destruct (AIH _ ctx env level a s rho lt RA Ctx WA MA M SC UA L)
          as [mid [In Rep]].
        destruct (ranked_rule_conjunction_transport h rb B a b ctx env level s rho
          lt mid W UB L In Rep) as [residual [WB [MR [SR [UR Preserve]]]]].
        assert (MB : matching_well_formed (RS.RLeaf ctx env level b mid)).
        { change (matching_well_formed (RS.resume kont mid)).
          eapply matching_well_formed_product_resume; eassumption. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WB)) as [rt R].
        destruct (BIH _ ctx env level b mid residual rt RB Ctx WB MB MR SR UR R)
          as [out [InR RepR]].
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
        assert (RA : symbolic_reachable root program (Symbolic_goal _ a)).
        { eapply Reach_child; [exact Reach|apply Child_or_l]. }
        assert (RB : symbolic_reachable root program (Symbolic_goal _ b)).
        { eapply Reach_child; [exact Reach|apply Child_or_r]. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WA)) as [lt L].
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WB)) as [rt R].
        pose proof (ranked_or_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_or_view marked_translate_goal marked_solution_goal] in Obs.
        destruct Obs as [h' [Heq [UA|UB]]]; inversion Heq; subst h'.
        -- destruct ((proj1 (HeightIH h ltac:(lia))) _ ctx env level a s rho lt
             RA Ctx WA MA M SC UA L) as [out [In Rep]].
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
             RB Ctx WB MB M SC UB R) as [out [In Rep]].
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
        pose proof (ranked_exists_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_exists_view marked_translate_goal marked_solution_goal] in Obs.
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
            [subst x; exact (proj2 Witness)|apply SC]. }
        assert (ThetaModel : store_model theta (store s)).
        { eapply store_model_transport; [exact (proj1 (proj1 W))|exact Same|exact M]. }
        pose proof (RuleSearchBridge.rule_leaf_wf_translate B ctx env level
          (RF.GExists a) s W) as PW.
        destruct PW as [PSW [PDW [PEW PAW]]]. simpl in PAW.
        assert (MarkedCtxW : context_wf (next_id s) level
          (erase_context (marked_translate_context ctx))).
        { now rewrite erase_marked_translate_context. }
        assert (MarkedGoalW : goal_wf (next_id s) level
          (erase_goal (marked_translate_goal a))).
        { now rewrite (proj1 erase_marked_translate). }
        assert (BQ : ranked_uniform h rank (next_id s) level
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
        assert (Sub : symbolic_reachable root program (Symbolic_goal _ a)).
        { eapply Reach_child; [exact Reach|constructor]. }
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
          (snd (fresh level s)) theta rest Sub Ctx
          (RuleSearchInvariants.exists_leaf_wf _ _ _ _ _ _ W) Match'
          ThetaModel ThetaScoped) as [out [In Rep]].
        -- simpl. eapply (proj1 ranked_bound_mutual); [exact BQ|lia].
        -- exact H1.
        -- exists out; split; [now constructor|].
           eapply (represents_below_same_trans (next_id s) (S (next_id s)));
             [lia|exact Same|exact Rep].
      * rename a into B. rename g into a.
        pose proof (ranked_forall_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_forall_view marked_translate_goal marked_solution_goal] in Obs.
        destruct Obs as [h' [Eq Body]]. inversion Eq; subst h'.
        assert (Sub : symbolic_reachable root program (Symbolic_goal _ a)).
        { eapply Reach_child; [exact Reach|constructor]. }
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
          {| store := store s; next_id := S (next_id s) |} rho rest Sub Ctx
          (RuleSearchInvariants.forall_leaf_wf _ _ _ _ _ _ W) Match' M SC)
          as [out [In Rep]].
        -- simpl. eapply (proj1 ranked_uniform_pointwise_mutual); [exact Body| |].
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
        assert (Sub : symbolic_reachable root program (Symbolic_goal _ a)).
        { eapply Reach_child; [exact Reach|apply Child_implies_goal]. }
        assert (Ctx' : symbolic_context_reachable root program (cl :: ctx)).
        { intros c [E|I].
          - subst c. unfold cl. simpl.
            eapply Reach_child; [exact Reach|apply Child_implies_clause].
          - now apply Ctx. }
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
          rest Sub Ctx'
          ltac:(unfold cl; eapply RuleSearchInvariants.implies_leaf_wf; exact W)
          Match' M SC ltac:(unfold cl; exact Body) H1)
          as [out [In Rep]].
        exists out; split; [now constructor|exact Rep].
      * pose proof U as FullRank.
        cbn [marked_translate_goal marked_solution_goal] in U.
        pose proof (ranked_rule_observation _ _ _ _ _ _ _ _ _ _ U) as Obs.
        destruct Obs as [hc [rq [rk [Height [Rank [Rq [Rk [Query Cont]]]]]]]].
        assert (Local : ranked_symbolic_local n a d k g1 ctx env
          (next_id s) level).
        { eapply RankedInvariant; [exact Reach|exact Ctx| | |].
          - exact (proj1 (proj2 W)).
          - exact (proj1 (proj2 (proj2 W))).
          - exact (proj2 (proj2 (proj2 W))). }
        assert (QueryReach : symbolic_reachable root program (Symbolic_goal q n)).
        { eapply Reach_child; [exact Reach|apply Child_rule_query]. }
        assert (QueryW : RS.leaf_wf ctx env level n s).
        { unfold RS.leaf_wf in *. simpl in *. tauto. }
        pose proof (proj1 (RankIH rq Rq (S hc))) as QueryIH.
        assert (Enter : RS.step
          (RS.RLeaf ctx env level (RF.GRule n a d k g1) s) RS.RTick
          (RS.RRunning (RS.RPrepare ctx env level n a d k g1 s))).
        { apply RS.Step_rule_enter. }
        pose proof (matching_well_formed_step _ _ _ Match Enter) as Ready.
        pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ FullRank)
          as SourceBounded.
        rewrite erase_solution_context, erase_marked_translate_context,
          (proj1 erase_marked_solution), (proj1 erase_marked_translate)
          in SourceBounded.
        pose proof ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ SourceBounded)
          as Source.
        destruct (Ready _ _ ctx env level n a d k g1 s
          (proj1 (proj2 (proj1 W))) (RS.Reaches_refl _) (Active_here _)
          rho SC M Source) as [vs [a' [d' [sigma [prepared Prepare]]]]].
        destruct (RS.prepare_state_invariant _ level s (proj1 (proj2 (proj1 W)))
          env n a d k vs a' d' sigma prepared (proj1 W) Prepare)
          as [PreparedW [PreparedNext PreparedStore]].
        assert (PreparedQueryW : RS.leaf_wf ctx env level n prepared).
        { pose proof (RuleSearchInvariants.prepare_success_structural q ctx env
            level n a d k g1 s (next_id s) (proj1 (proj2 (proj1 W)))
            vs a' d' sigma prepared W (le_n _) Prepare) as Structural.
          simpl in Structural. destruct Structural as [inner [_ [[Leaf _] _]]].
          exact Leaf. }
        assert (PreparedQueryM : store_model rho (store prepared)).
        { now rewrite PreparedStore. }
        assert (PreparedQuery : ranked_uniform (S hc) rq (next_id prepared)
          level (marked_solution_context rho (marked_translate_context ctx)) q
          (solution_environment rho env)
          (marked_solution_goal rho (marked_translate_goal n))).
        { eapply (proj1 ranked_bound_mutual); [exact Query|lia]. }
        set (rc := RuleSearchScheduling.prepared_rule_continuation
          q ctx env level n a' d' vs sigma g1).
        assert (PrepareStep : RS.step
          (RS.RPrepare ctx env level n a d k g1 s) RS.RTick
          (RS.RRunning (RS.RRuleProduct (RS.RLeaf ctx env level n prepared) rc))).
        { unfold rc, RuleSearchScheduling.prepared_rule_continuation.
          eapply RS.Step_prepare_success; exact Prepare. }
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
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _
            PreparedQueryW)) as [qt QueryExec].
        destruct (QueryIH q ctx env level n prepared rho qt QueryReach Ctx
          PreparedQueryW QueryGood PreparedQueryM SC PreparedQuery QueryExec)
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
          rho MidNormal (le_n _) QueryRep)
          as [residual [ResidualScoped [ResidualModel TargetFactor]]].
        destruct (rule_query_answer_uniform _ ctx env level n prepared mid qt
          MidNormal PreparedQueryW QueryExec QueryIn)
          as [b_theta [QueryBound QueryUniform]].
        destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ QueryUniform)
          as [h_theta QueryBounded].
        destruct (ranked_query_lift_unbounded_rank _ _ _ _ _ _ _ _
          QueryBounded) as [r_theta QueryTheta].
        pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends
          _ ctx env level n prepared qu mid qn QueryPath QueryStep) as ExtPrepared.
        assert (ExtInitial : lookup_extends (store s) (store mid)).
        { rewrite <- PreparedStore. exact ExtPrepared. }
        assert (InitialScoped : scoped_instance
          (normal_substitution (store s) (proj1 (proj2 (proj1 W))))).
        { apply SubstitutionNormal.normal_substitution_scoped.
          exact (proj2 (proj2 (proj1 W))). }
        assert (MidScoped : scoped_instance
          (normal_substitution (store mid) MidNormal)).
        { apply SubstitutionNormal.normal_substitution_scoped.
          exact (proj2 (proj2 MidW)). }
        pose proof (canonical_query_compatible (next_id s) s mid
          (proj1 (proj2 (proj1 W))) MidNormal ExtInitial) as InitialFactor.
        pose proof (symbolic_prepare_prepare _ level s
          (proj1 (proj2 (proj1 W))) env n a d k vs a' d' sigma prepared Prepare)
          as SymbolicPrepare.
        assert (Factor : RulePreparationSymbolicInterface.symbolic_factor
          (next_id s + a) rho (normal_substitution (store mid) MidNormal) residual).
        { rewrite <- PreparedNext. exact TargetFactor. }
        assert (Absorb : forall x,
          subst_logical residual (normal_substitution (store mid) MidNormal x) =
          residual x).
        { now apply model_absorbs_normal_substitution. }
        change (ranked_uniform hc rk (next_id s) level
          (marked_solution_context rho
            ({| marked_binders := q;
                marked_body := marked_law a (marked_translate_goal d)
                  (marked_translate_clause k);
                marked_env := env |} :: marked_translate_context ctx)) q
          (solution_environment rho env)
          (marked_solution_goal rho (marked_translate_goal g1))) in Cont.
        destruct (Local (proj1 (proj2 W)) (proj1 (proj2 (proj2 W)))
          (proj2 (proj2 (proj2 W)))
          (normal_substitution (store s) (proj1 (proj2 (proj1 W))))
          vs a' d' sigma InitialScoped SymbolicPrepare
          b_theta (next_id mid) h_theta r_theta (S hc) hc rq rk
          rho (normal_substitution (store mid) MidNormal) residual
          ltac:(lia) SC MidScoped ResidualScoped InitialFactor Factor Absorb
          QueryTheta Query Cont) as [derived_h [derived_r [DerivedRank Derived]]].
        assert (DerivedLess : derived_r < rank) by (rewrite Rank; lia).
        set (dc := {| RF.closure_binders := q;
          RF.closure_clause :=
            RulePreparationDerive.derive_ctx mid MidNormal env n a' d'
              vs sigma ctx;
          RF.closure_env := env |}).
        assert (Actual : ranked_uniform derived_h derived_r (next_id mid) level
          (marked_solution_context residual (marked_translate_context (dc :: ctx)))
          q (solution_environment residual env)
          (marked_solution_goal residual (marked_translate_goal g1))).
        { unfold dc. cbn [marked_translate_context marked_translate_closure].
          rewrite <- RulePreparationSymbolicGeneralization.symbolic_derived_derive_ctx.
          eapply ranked_continuation_absorb_store; [exact ResidualModel|exact Derived]. }
        assert (ContinuationReach : symbolic_reachable root program
          (Symbolic_goal q g1)).
        { eapply Reach_child; [exact Reach|apply Child_rule_continuation]. }
        assert (DerivedReach : symbolic_reachable root program
          (Symbolic_clause q (RF.closure_clause dc))).
        { unfold dc; simpl. eapply symbolic_reachable_derive_ctx;
            [exact Reach|exact Ctx|exact (proj1 (proj2 W))
            |exact (proj1 (proj2 (proj2 W)))|exact (proj2 (proj2 (proj2 W)))
            |exact InitialScoped|exact MidScoped|exact InitialFactor|exact Prepare]. }
        assert (ContinuationCtx : symbolic_context_reachable root program (dc :: ctx)).
        { intros c [Eq|In]; [subst c; exact DerivedReach|now apply Ctx]. }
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
          q (dc :: ctx) env level g1 mid residual ct ContinuationReach
          ContinuationCtx ContinuationW ContinuationGood ResidualModel
          ResidualScoped Actual ContinuationExec) as [out [OutIn OutRep]].
        exists out. split.
        -- eapply (rule_rule_continuation_fair _ ctx env level n a d k g1 s
             (proj1 (proj2 (proj1 W))) vs a' d' sigma prepared
             mid MidNormal qt ct tr (RS.RAnswer out));
             [exact W|exact Prepare|exact QueryExec|exact ContinuationExec
             |exact Ex|exact QueryIn|exact OutIn].
        -- eapply (represents_below_same_trans (next_id s) (next_id mid)).
           ++ lia.
           ++ eapply rule_query_factor_same_below; [exact ResidualModel|].
              intros x Below. apply Factor. lia.
           ++ exact OutRep.
  - intros B ctx env level d p target s rho tr Reach Ctx W Match M SC U Ex.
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
        pose proof (ranked_back_rule_view_valid _ _ _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_back_rule_view marked_translate_clause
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
        destruct (ranked_backchain_rule_unifier h rank B
          (marked_translate_context ctx) env level (marked_translate_goal body)
          pred head target s rho PW M SC Eq Body)
          as [mid [residual [Unify [PureW [MQ [SQ [UQ Preserve]]]]]]].
        assert (Sub : symbolic_reachable root program (Symbolic_goal B body)).
        { eapply Reach_child; [exact Reach|constructor]. }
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
          residual rest Sub Ctx WB Match' MQ SQ UQ H1) as [out [In Rep]].
        exists out; split; [now constructor|now apply Preserve].
      * rename body into B. rename d into body.
        pose proof (ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_back_forall_view marked_translate_clause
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
            [subst x; exact (proj2 Witness)|apply SC]. }
        assert (ThetaModel : store_model theta (store s)).
        { eapply store_model_transport; [exact (proj1 (proj1 W))|exact Same|exact M]. }
        destruct W as [SW [DW [EW [CW TW]]]].
        assert (PC : clause_wf (next_id s) level
          (erase_clause (marked_translate_clause body))).
        { rewrite (proj2 erase_marked_translate).
          apply (proj2 (proj2 RuleTranslation.translate_wf _ body _ _)). exact CW. }
        assert (PD : context_wf (next_id s) level
          (erase_context (marked_translate_context ctx))).
        { rewrite erase_marked_translate_context.
          now apply RuleTranslationContext.translate_context_wf. }
        assert (BQ : ranked_uniform_back h rank (next_id s) level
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
        assert (Sub : symbolic_reachable root program (Symbolic_clause _ body)).
        { eapply Reach_child; [exact Reach|constructor]. }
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
          (snd (fresh level s)) theta rest Sub Ctx
          ltac:(eapply RuleSearchInvariants.back_forall_wf; exact W)
          Match' ThetaModel ThetaScoped) as [out [In Rep]].
        -- simpl. eapply (proj2 ranked_bound_mutual); [exact BQ|lia].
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
        assert (RA : symbolic_reachable root program (Symbolic_clause _ a)).
        { eapply Reach_child; [exact Reach|apply Child_clause_and_l]. }
        assert (RB : symbolic_reachable root program (Symbolic_clause _ b)).
        { eapply Reach_child; [exact Reach|apply Child_clause_and_r]. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _ SA) as [lt L].
        destruct (RuleSearchScheduling.structural_execution_exists _ _ SB) as [rt R].
        pose proof (ranked_back_and_view_valid _ _ _ _ _ _ _ _ _ _ U) as Obs.
        cbn [ranked_back_and_view marked_translate_clause marked_solution_clause] in Obs.
        destruct Obs as [h' [Height [UA|UB]]]; inversion Height; subst h'.
        -- destruct ((proj2 (HeightIH h ltac:(lia))) _ ctx env level a p target s
             rho lt RA Ctx WA MA M SC UA L) as [out [In Rep]].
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
             rho rt RB Ctx WB MB M SC UB R) as [out [In Rep]].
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

(** Условная полнота начального корректного листа: каждое заданное исполнение
    содержит ответ, представляющий заданное scoped-решение на старой границе.
    Оба символических свойства и исходная корректность сопоставления остаются
    явными предпосылками; истинность рангового кандидата не утверждается.
    Ответ и остаточная подстановка могут зависеть от решения и исполнения;
    общий ответ для всех решений здесь не утверждается. *)
Theorem ranked_conditional_leaf_complete :
  forall B (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s rho tr h rank,
  symbolic_invariant g ctx -> ranked_symbolic_invariant g ctx ->
  RS.leaf_wf ctx env level g s ->
  matching_well_formed (RS.RLeaf ctx env level g s) ->
  store_model rho (store s) -> scoped_instance rho ->
  ranked_uniform h rank (next_id s) level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal g)) ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level g s rho tr h rank Old Ranked W Match M SC U Ex.
  eapply (proj1 (ranked_conditional_lifting_mutual B g ctx Old Ranked rank h));
    try eassumption.
  - apply Reach_root.
  - intros c I. now apply Reach_program.
Qed.

(** Условная полнота для исходного непомеченного равномерного вывода.
    Предпосылки прежней формулировки сохранены, ранговый символический
    инвариант добавлен явно; ответ покрывает все старые идентификаторы
    на всех уровнях в смысле неизменённого [represents_below]. *)
Theorem ranked_rule_search_symbolic_completeness :
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s rho tr,
  RS.leaf_wf ctx env level g s ->
  symbolic_invariant g ctx ->
  ranked_symbolic_invariant g ctx ->
  matching_well_formed (RS.RLeaf ctx env level g s) ->
  store_model rho (store s) ->
  scoped_instance rho ->
  uniform (next_id s) level
    (solution_context rho (RuleTranslationContext.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal g)) ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level g s rho tr W Old Ranked Match Model Scoped U Exec.
  destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ U) as [h Der].
  destruct (ranked_query_lift_unbounded_rank h (next_id s) B g ctx env
    level rho Der) as [rank RankedDer].
  eapply ranked_conditional_leaf_complete; eauto.
Qed.

(** Семантическое следствие для открытой секвенции, чей преобразованный
    контекст, окружение и цель корректны на исходной границе. Общезначимость
    квантифицирует по всем моделям Крипке и оценкам. Условия корректности
    относятся к конечной секвенции, а не ко всем образам решения [rho]. *)
Theorem ranked_rule_search_kripke_completeness :
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s rho tr,
  RS.leaf_wf ctx env level g s ->
  symbolic_invariant g ctx ->
  ranked_symbolic_invariant g ctx ->
  matching_well_formed (RS.RLeaf ctx env level g s) ->
  store_model rho (store s) ->
  scoped_instance rho ->
  context_wf (next_id s) level
    (solution_context rho (RuleTranslationContext.translate_context ctx)) ->
  environment_wf (next_id s) level (solution_environment rho env) ->
  goal_wf (next_id s) level
    (solution_goal rho (RuleTranslation.translate_goal g)) ->
  PureSemanticsSolution.open_solution_valid
    (RuleTranslationContext.translate_context ctx) env
    (RuleTranslation.translate_goal g) rho ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level g s rho tr W Old Ranked Match Model Scoped
    C E G Valid Exec.
  eapply ranked_rule_search_symbolic_completeness; try eassumption.
  eapply PureHerbrandCompleteness.pure_logical_completeness;
    eassumption.
Qed.

(** Посткомпозиция остатком переносит представление решения на той же
    границе и на всех уровнях. Ограничений на идентификаторы в образах
    внешней подстановки нет; корректность модели проверяется поточечно. *)
Lemma ranked_representation_postcompose : forall bound rho base delta out,
  scoped_instance delta ->
  (forall x, fst x < bound -> rho x = subst_logical delta (base x)) ->
  represents_below bound base out ->
  represents_below bound rho out.
Proof.
  intros bound rho base delta out Scoped Factor [residual [SR [Model Rep]]].
  exists (fun x => subst_logical delta (residual x)). split.
  - now apply scoped_instance_compose.
  - split.
    + intros x t Lookup. rewrite <- subst_logical_compose.
      now rewrite <- (Model x t Lookup).
    + intros x u Below Normal. rewrite (Factor x Below), (Rep x u Below Normal).
      apply subst_logical_compose.
Qed.

(** Достаточное условие полного покрытия произвольного scoped-решения:
    корректный на исходной границе семантический представитель [base]
    факторизует [rho] одним scoped-остатком на всех старых уровнях.
    Существование такого представителя данная лемма не утверждает. *)
Theorem ranked_kripke_completeness_from_factor :
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s rho tr,
  RS.leaf_wf ctx env level g s ->
  symbolic_invariant g ctx ->
  ranked_symbolic_invariant g ctx ->
  matching_well_formed (RS.RLeaf ctx env level g s) ->
  scoped_instance rho ->
  (exists base delta,
    scoped_instance base /\ scoped_instance delta /\
    store_model base (store s) /\
    (forall x, fst x < next_id s -> rho x = subst_logical delta (base x)) /\
    context_wf (next_id s) level
      (solution_context base (RuleTranslationContext.translate_context ctx)) /\
    environment_wf (next_id s) level (solution_environment base env) /\
    goal_wf (next_id s) level
      (solution_goal base (RuleTranslation.translate_goal g)) /\
    PureSemanticsSolution.open_solution_valid
      (RuleTranslationContext.translate_context ctx) env
      (RuleTranslation.translate_goal g) base) ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level g s rho tr W Old Ranked Match Scoped
    [base [delta [SB [SD [Model [Factor [C [E [G Valid]]]]]]]]] Exec.
  destruct (ranked_rule_search_kripke_completeness B ctx env level g s base tr
    W Old Ranked Match Model SB C E G Valid Exec) as [out [In Rep]].
  exists out; split; [exact In|].
  eapply ranked_representation_postcompose; eauto.
Qed.
