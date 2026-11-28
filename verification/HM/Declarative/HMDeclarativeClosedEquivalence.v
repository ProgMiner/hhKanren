From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSolution Pure.PureSemantics
  Pure.Herbrand.PureHerbrandOpenCompleteness
  Pure.Uniform.PureUniformKripke
  Rule.RuleTranslation Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Search.Completeness.RuleSearchCompletenessWideLifting
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack
  HM.Positions.HMPositionsIndexed
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext
  HM.Declarative.HMDeclarativeSubstitutionBridge
  HM.Declarative.Soundness.HMDeclarativeSoundness
  HM.Declarative.Completeness.HMDeclarativeCompleteness
  HM.Theorem.HMTheoremProgramCompleteness.

(** * Эквивалентность для закодированного запроса в пустом окружении

    Общий переход от помеченного вывода к общезначимости используется
    и в открытом случае. Эквивалентность в этом модуле относится к
    пустому Γ и уже закодированным выражению и типу: для обратного
    направления подстановка фиксирует свободные имена этого типа.
    Произвольные исходные шаблоны разбираются в [HMDeclarativeOpen]. *)

(** Стирание помеченного рангового вывода и семантическая корректность
    равномерного вывода дают общезначимость того же экземпляра секвенции. *)
Lemma hm_ranked_open_valid :
  forall B (ctx : RuleFormulas.context) (env : environment B)
    (g : RuleFormulas.goal B) rho n level h rank,
  ranked_uniform h rank n level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal g)) ->
  open_solution_valid (RuleSearchBridge.translate_context ctx) env
    (RuleTranslation.translate_goal g) rho.
Proof.
  intros B ctx env g rho n level h rank D.
  apply (proj1 uniform_kripke_mutual) with (n := n) (l := level).
  apply (proj1 bounded_uniform_forget) with (h := h).
  pose proof (proj1 ranked_uniform_erase _ _ _ _ _ _ _ _ D) as U.
  rewrite erase_solution_context, erase_marked_translate_context in U.
  rewrite (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U.
  exact U.
Qed.

(** Подстановка не меняет статическую программу HM: тела замыканий
    совпадают буквально, а их пустые окружения сравниваются поточечно. *)
Lemma hm_kripke_static_context_pointwise : forall rho,
  marked_context_pointwise
    (marked_solution_context rho (marked_translate_context hm_context))
    (marked_translate_context hm_context).
Proof.
  intros rho.
  assert (Each : forall d, In d hm_program ->
    marked_closure_pointwise (hm_static_solved_closure rho d)
      (marked_translate_closure
        {| RuleFormulas.closure_binders := Empty_set;
           RuleFormulas.closure_clause := d;
           RuleFormulas.closure_env := closed_environment |})).
  { intros d Member. unfold hm_program in Member. simpl in Member.
    repeat destruct Member as [<-|Member]; try contradiction;
      unfold hm_static_solved_closure, marked_solution_closure,
        marked_translate_closure;
      cbn [lookup_zero lookup_succ type_int type_bool type_var type_lam type_app
        type_pair type_let marked_translate_clause marked_translate_goal
        marked_solution_clause marked_solution_goal solution_term];
      constructor; intros []. }
  unfold marked_context_pointwise, marked_solution_context,
    marked_translate_context, hm_context.
  split; intros c Member.
  - apply in_map_iff in Member as [a [<- Member]].
    apply in_map_iff in Member as [b [<- Member]].
    apply in_map_iff in Member as [d [<- Member]].
    exists (marked_translate_closure
      {| RuleFormulas.closure_binders := Empty_set;
         RuleFormulas.closure_clause := d;
         RuleFormulas.closure_env := closed_environment |}).
    split.
    + apply in_map_iff. eexists. split; [reflexivity|].
      apply in_map_iff. exists d. auto.
    + now apply Each.
  - apply in_map_iff in Member as [b [<- Member]].
    apply in_map_iff in Member as [d [<- Member]].
    exists (hm_static_solved_closure rho d).
    split.
    + unfold hm_static_solved_closure. apply in_map_iff. eexists.
      split; [reflexivity|]. apply in_map_iff. eexists.
      split; [reflexivity|]. apply in_map_iff. exists d. auto.
    + destruct (Each d Member). constructor. intros x. symmetry. auto.
Qed.

(** Из общезначимости экземпляра получается буквальный ранговый вывод
    исходного запроса, если решение фиксирует только свободные имена его
    типа. На другие образы решения ограничение неподвижности не налагается. *)
Theorem hm_closed_kripke_ranked_fixed :
  forall e t names level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level
    (hm_query (encode_expr e) (encode_type names t)) s ->
  scoped_instance rho ->
  (forall x, In x (type_fv t) -> rho (names x) = LVar (names x)) ->
  open_solution_valid (RuleSearchBridge.translate_context hm_context)
    closed_environment
    (RuleTranslation.translate_goal
      (hm_query (encode_expr e) (encode_type names t))) rho ->
  exists bound height rank, next_id s <= bound /\
    ranked_uniform height rank bound level
      (marked_translate_context hm_context) Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (encode_expr e) (hm_names []) (encode_type names t))).
Proof.
  intros e t names level s rho Root Scoped Fixed Valid.
  destruct (ranked_wide_semantic_source _ hm_context closed_environment
    level (hm_query (encode_expr e) (encode_type names t)) s rho
    Root Scoped Valid) as [bound [height [rank [Bound D]]]].
  exists bound, height, rank. split; [exact Bound|].
  cbn [hm_query typeof marked_translate_goal marked_solution_goal args3
    solution_term hm_names hnil] in D.
  rewrite !solution_term_runtime in D.
  rewrite (hm_ground_expression_instance _ (encode_expr_ground e) rho) in D.
  assert (TypeFixed :
    Terms.instance rho (encode_type names t) = encode_type names t).
  { rewrite (hm_decl_encode_type_instance_ext t names rho (fun x => LVar x)
      Fixed).
    apply instance_identity. }
  rewrite TypeFixed in D.
  eapply (proj1 ranked_uniform_pointwise_mutual)
    with (e := solution_environment rho closed_environment); [exact D| |].
  - apply hm_kripke_static_context_pointwise.
  - intros [].
Qed.

(** Закрытый корень HM с корректным состоянием: декларативная типизация
    исходного выражения и типа в пустом окружении влечёт общезначимость
    точно соответствующего запроса после допустимой подстановки. *)
Theorem hm_declarative_closed_kripke_sound :
  forall e t names level s rho,
  hm_has_type [] e t ->
  (forall x y, names x = names y -> x = y) ->
  RuleSearch.leaf_wf hm_context closed_environment level
    (hm_query (encode_expr e) (encode_type names t)) s ->
  scoped_instance rho ->
  open_solution_valid (RuleSearchBridge.translate_context hm_context)
    closed_environment
    (RuleTranslation.translate_goal
      (hm_query (encode_expr e) (encode_type names t))) rho.
Proof.
  intros e t names level s rho Typ Inject Root Scoped.
  set (bound := open_rectangle_bound (next_id s) level rho).
  pose proof (RuleSearchBridge.rule_leaf_wf_translate _ _ _ _ _ _ Root)
    as [_ [CtxWF [_ GoalWF]]].
  assert (SolvedCtx : context_wf bound level
    (erase_context (marked_solution_context rho
      (marked_translate_context hm_context)))).
  { rewrite erase_solution_context, erase_marked_translate_context.
    unfold bound. now apply open_rectangle_solution_context_wf. }
  assert (SolvedGoal : goal_wf bound level
    (solution_goal rho
      (RuleTranslation.translate_goal
        (hm_query (encode_expr e) (encode_type names t))))).
  { unfold bound. apply (proj1 open_rectangle_solution_formulas_wf);
      assumption. }
  assert (TypeWF : proof_term bound level
    (Terms.instance rho (encode_type names t))).
  { cbn [hm_query typeof RuleTranslation.translate_goal solution_goal args3
      solution_term goal_wf formula_term_wf hnil] in SolvedGoal.
    rewrite !solution_term_runtime in SolvedGoal.
    apply open_runtime_formula_wf_reverse. tauto. }
  destruct (hm_declarative_uniform_sound [] e t names [] [] rho bound level
    Typ Inject (hm_decl_context_representation_nil names) Scoped)
    as [height [rank D]].
  - exact SolvedCtx.
  - unfold hm_names, hnil, proof_term, ids_below; simpl; firstorder.
  - exact (proj1 (hm_decl_type_proof_term names rho t bound level) TypeWF).
  - apply hm_ranked_open_valid with (n := bound) (level := level)
      (h := height) (rank := rank).
    cbn [hm_query typeof marked_translate_goal marked_solution_goal args3
      solution_term hm_names hnil].
    rewrite !solution_term_runtime.
    rewrite (hm_ground_expression_instance _ (encode_expr_ground e) rho).
    eapply (proj1 ranked_uniform_pointwise_mutual)
      with (e := closed_environment); [exact D| |intros []].
    apply marked_context_pointwise_refl.
Qed.

(** Если декларативная типизация существует в пустом окружении, то всякое
    исполнение корректного кодированного корня выдаёт ответ, представляющий
    заданную модель хранилища ниже исходной границы. Ответ может зависеть
    от исполнения; завершение всего потока не утверждается. *)
Corollary hm_declarative_closed_represented_answer :
  forall e t names level s (N : store_normalizes (store s)) rho,
  hm_has_type [] e t ->
  (forall x y, names x = names y -> x = y) ->
  RuleSearch.leaf_wf hm_context closed_environment level
    (hm_query (encode_expr e) (encode_type names t)) s ->
  store_model rho (store s) -> scoped_instance rho ->
  forall tr,
  RuleSearch.executes
    (RuleSearch.RRunning
      (RuleSearch.RLeaf hm_context closed_environment level
        (hm_query (encode_expr e) (encode_type names t)) s)) tr ->
  exists out, in_stream (RuleSearch.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros e t names level s N rho Typ Inject Root Model Scoped.
  apply (proj1 (hm_kripke_valid_iff_represented_answer
    [] (encode_expr e) hnil (encode_type names t) [] level s N rho
    (hm_supplied_frames_of_stack _ _ hm_supplied_empty)
    eq_refl Root Model Scoped)).
  eapply hm_declarative_closed_kripke_sound; eauto.
Qed.

(** Для закодированного выражения и произвольного декларативного монотипа
    типизация в пустом окружении, общезначимость экземпляра и представление
    решения в каждой трассе равносильны. Решение фиксирует только имена,
    действительно свободные в типе; остальные его образы произвольны при
    соблюдении [scoped_instance] и исходного хранилища. Существующий ответ
    может зависеть от трассы, завершение всего потока не утверждается. *)
Theorem hm_declarative_closed_kripke_answer_equivalence :
  forall e t names level s (N : store_normalizes (store s)) rho,
  (forall x y, names x = names y -> x = y) ->
  RuleSearch.leaf_wf hm_context closed_environment level
    (hm_query (encode_expr e) (encode_type names t)) s ->
  scoped_instance rho -> store_model rho (store s) ->
  (forall x, In x (type_fv t) -> rho (names x) = LVar (names x)) ->
  (hm_has_type [] e t <->
    open_solution_valid (RuleSearchBridge.translate_context hm_context)
      closed_environment
      (RuleTranslation.translate_goal
        (hm_query (encode_expr e) (encode_type names t))) rho) /\
  (open_solution_valid (RuleSearchBridge.translate_context hm_context)
      closed_environment
      (RuleTranslation.translate_goal
        (hm_query (encode_expr e) (encode_type names t))) rho <->
    forall tr,
      RuleSearch.executes
        (RuleSearch.RRunning
          (RuleSearch.RLeaf hm_context closed_environment level
            (hm_query (encode_expr e) (encode_type names t)) s)) tr ->
      exists out, in_stream (RuleSearch.RAnswer out) tr /\
        represents_below (next_id s) rho out).
Proof.
  intros e t names level s N rho Inject Root Scoped Model Fixed.
  split.
  - split.
    + intro Typ. eapply hm_declarative_closed_kripke_sound; eauto.
    + intro Valid.
      destruct (hm_closed_kripke_ranked_fixed e t names level s rho
        Root Scoped Fixed Valid) as [bound [height [rank [_ Derivation]]]].
      eapply (hm_declarative_uniform_complete [] e t names [] []
        bound level height rank Inject (hm_decl_context_representation_nil names)).
      exact Derivation.
  - exact (hm_kripke_valid_iff_represented_answer
      [] (encode_expr e) hnil (encode_type names t) [] level s N rho
      (hm_supplied_frames_of_stack _ _ hm_supplied_empty)
      eq_refl Root Model Scoped).
Qed.
