From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Pure.PureSemanticsSolution.
Require Rule.RuleTranslationContext.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureSolution
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.RuleReductionSmallWorld.
Require Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.Search.RuleSearchBridge Pure.Search.PureSearchCompleteness.

Module RF := RuleFormulas.
Module RS := RuleSearch.

(** * Источники и переносы рангового вывода

    Открытая общезначимость даёт конечный помеченный вывод. Малая модель
    нужна лишь для допустимости подготовки, а обмен eigen-имён и замена
    решения на совпадающее на старой границе сохраняют ранг и высоту. *)

(** Подготовка использует исходное условие [matching_well_formed] без его
    изменения. Малая модель служит только свидетелем его предпосылки;
    полученная подготовка не зависит от выбранного решения. *)
Lemma ranked_wide_prepare_via_small_world :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k s rho bound
    (W : RS.leaf_wf ctx env level (RF.GRule q n a d k) s),
  matching_well_formed (RS.RLeaf ctx env level (RF.GRule q n a d k) s) ->
  store_model rho (store s) -> scoped_instance rho ->
  uniform bound level
    (solution_context rho (RuleTranslationContext.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal (RF.GRule q n a d k))) ->
  exists vs a' d' matching prepared,
    RulePreparation.prepare level s (proj1 (proj2 (proj1 W))) env q n a d =
      Some (vs, a', d', matching, prepared).
Proof.
  intros B ctx env level q n a d k s rho bound W Match Model Scoped U.
  destruct (small_world_rule_leaf B ctx env level (RF.GRule q n a d k)
    s rho bound W Model Scoped U) as [rho0 [S0 [M0 U0]]].
  assert (Enter : RS.step (RS.RLeaf ctx env level (RF.GRule q n a d k) s)
    RS.RTick (RS.RRunning (RS.RPrepare ctx env level q n a d k s))).
  { apply RS.Step_rule_enter. }
  pose proof (matching_well_formed_step _ _ _ Match Enter) as Ready.
  eapply Ready; eauto using RS.Reaches_refl, Active_here.
Qed.

(** ** Переименование помеченных контекстов и обмен eigen-имён *)

(** Полное переименование помеченного замыкания сохраняет его тип связанных
    имён и все метки внутри программной формулы. *)
Definition ranked_wide_rename_closure f (c : marked_closure) : marked_closure :=
  {| marked_binders := marked_binders c;
     marked_body := marked_full_rename_clause f (marked_body c);
     marked_env := rename_full_env f (marked_env c) |}.

(** Переименование программы применяется к каждому конкретному вхождению. *)
Definition ranked_wide_rename_context f (ctx : marked_context) : marked_context :=
  map (ranked_wide_rename_closure f) ctx.

(** Стирание переименованного контекста совпадает с переименованием стирания. *)
Lemma ranked_wide_rename_context_erase : forall f ctx,
  erase_context (ranked_wide_rename_context f ctx) =
  rename_full_context f (erase_context ctx).
Proof.
  intros f ctx. unfold erase_context, ranked_wide_rename_context,
    rename_full_context. rewrite !map_map. apply map_ext.
  intros [B body env]. unfold ranked_wide_rename_closure, erase_closure,
    rename_full_closure. simpl.
  rewrite (proj2 erase_marked_full_rename B body f). reflexivity.
Qed.

(** Обмен двух eigen-имён одинакового уровня внутри текущей границы сохраняет
    высоту, ранг и все метки при полном взаимном выводе. *)
Theorem ranked_wide_eigen_swap_mutual :
  (forall h rank n level d B (env : environment B) g,
    ranked_uniform h rank n level d B env g ->
    forall a b, fst a < n -> fst b < n -> snd a = snd b ->
    ranked_uniform h rank n level
      (ranked_wide_rename_context (RuleReductionSyntacticUniformReduction.eigen_swap a b) d) B
      (rename_full_env (RuleReductionSyntacticUniformReduction.eigen_swap a b) env)
      (marked_full_rename_goal (RuleReductionSyntacticUniformReduction.eigen_swap a b) g)) /\
  (forall h rank n level d B (env : environment B) c p t,
    ranked_uniform_back h rank n level d B env c p t ->
    forall a b, fst a < n -> fst b < n -> snd a = snd b ->
    ranked_uniform_back h rank n level
      (ranked_wide_rename_context (RuleReductionSyntacticUniformReduction.eigen_swap a b) d) B
      (rename_full_env (RuleReductionSyntacticUniformReduction.eigen_swap a b) env)
      (marked_full_rename_clause (RuleReductionSyntacticUniformReduction.eigen_swap a b) c) p
      (rename_eigen_term (RuleReductionSyntacticUniformReduction.eigen_swap a b) t)).
Proof.
  apply ranked_uniform_mutind; intros.
  - apply RU_true.
  - apply RU_eq.
    rewrite (rename_instantiate_rel B a e
      (rename_full_env (RuleReductionSyntacticUniformReduction.eigen_swap a0 b0) e)
      (RuleReductionSyntacticUniformReduction.eigen_swap a0 b0) ltac:(intros x; reflexivity)).
    rewrite (rename_instantiate_rel B b e
      (rename_full_env (RuleReductionSyntacticUniformReduction.eigen_swap a0 b0) e)
      (RuleReductionSyntacticUniformReduction.eigen_swap a0 b0) ltac:(intros x; reflexivity)).
    now rewrite e0.
  - apply RU_and; [eapply H|eapply H0]; eauto.
  - apply RU_or_l. eapply H; eauto.
  - apply RU_or_r. eapply H; eauto.
  - eapply RU_exists with
      (t := rename_eigen_term (RuleReductionSyntacticUniformReduction.eigen_swap a b) t).
    + eapply RuleReductionSyntacticUniformReduction.swap_runtime_wf; eauto.
    + eapply (proj1 ranked_uniform_pointwise_mutual).
      * eapply H; eauto.
      * apply marked_context_pointwise_refl.
      * intros [x|]; reflexivity.
  - apply RU_forall.
    + rewrite ranked_wide_rename_context_erase.
      eapply rename_full_context_wf; try reflexivity; eauto.
      * intros x X. eapply RuleReductionSyntacticUniformReduction.eigen_swap_below; eauto.
      * intros x. exact (proj1
          (RuleReductionSyntacticUniformReduction.eigen_swap_levels _ _ x H2)).
    + intros x. apply RuleReductionSyntacticUniformReduction.swap_runtime_wf; eauto.
    + rewrite (proj1 erase_marked_full_rename).
      apply (proj1 RuleReductionSyntacticUniformReduction.swap_formulas_wf); eauto.
    + eapply (proj1 ranked_uniform_pointwise_mutual).
      * eapply H; eauto; lia.
      * apply marked_context_pointwise_refl.
      * intros [x|]; simpl; [reflexivity|].
        change (@EVar Empty_set (RuleReductionSyntacticUniformReduction.eigen_swap
          a b (n, S l)) = EVar (n, S l)).
        unfold RuleReductionSyntacticUniformReduction.eigen_swap.
        destruct (variable_eq_dec (n, S l) a) as [Eq|Ne].
        -- apply (f_equal fst) in Eq. simpl in Eq. lia.
        -- destruct (variable_eq_dec (n, S l) b) as [Eq|Ne'].
           ++ apply (f_equal fst) in Eq. simpl in Eq. lia.
           ++ reflexivity.
  - apply RU_implies. eapply H; eauto.
  - eapply RU_atom with
      (c := ranked_wide_rename_closure (RuleReductionSyntacticUniformReduction.eigen_swap a b) c).
    + unfold ranked_wide_rename_context. now apply in_map.
    + simpl. rewrite (rename_instantiate_rel B t e
        (rename_full_env (RuleReductionSyntacticUniformReduction.eigen_swap a b) e)
        (RuleReductionSyntacticUniformReduction.eigen_swap a b) ltac:(intros x; reflexivity)).
      eapply H; eauto.
  - apply RUB_fact.
    rewrite (rename_instantiate_rel B head e
      (rename_full_env (RuleReductionSyntacticUniformReduction.eigen_swap a b) e)
      (RuleReductionSyntacticUniformReduction.eigen_swap a b) ltac:(intros x; reflexivity)).
    now rewrite e0.
  - apply RUB_rule.
    + rewrite (rename_instantiate_rel B head e
        (rename_full_env (RuleReductionSyntacticUniformReduction.eigen_swap a b) e)
        (RuleReductionSyntacticUniformReduction.eigen_swap a b) ltac:(intros x; reflexivity)).
      now rewrite e0.
    + eapply H; eauto.
  - apply RUB_and_l. eapply H; eauto.
  - apply RUB_and_r. eapply H; eauto.
  - eapply RUB_forall with
      (witness := rename_eigen_term (RuleReductionSyntacticUniformReduction.eigen_swap a b) witness).
    + eapply RuleReductionSyntacticUniformReduction.swap_runtime_wf; eauto.
    + eapply (proj2 ranked_uniform_pointwise_mutual).
      * eapply H; eauto.
      * apply marked_context_pointwise_refl.
      * intros [x|]; reflexivity.
Qed.

(** Обмен имён уровня выше исходной секвенции не меняет корректные
    помеченные формулы, включая все вложенные метки. *)
Lemma ranked_wide_swap_old_formulas :
  (forall B (g : marked_goal B) n level a b,
    snd a = snd b -> level < snd a -> goal_wf n level (erase_goal g) ->
    marked_full_rename_goal (RuleReductionSyntacticUniformReduction.eigen_swap a b) g = g) /\
  (forall B (c : marked_clause B) n level a b,
    snd a = snd b -> level < snd a -> clause_wf n level (erase_clause c) ->
    marked_full_rename_clause (RuleReductionSyntacticUniformReduction.eigen_swap a b) c = c).
Proof.
  apply marked_formula_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using RuleReductionSyntacticUniformReduction.swap_formula_term_fixed.
Qed.

(** Обмен имён высокого уровня сохраняет каждое помеченное вхождение
    корректного контекста поточечно, без равенства окружений как функций. *)
Lemma ranked_wide_swap_old_context : forall ctx n level a b,
  snd a = snd b -> level < snd a -> context_wf n level (erase_context ctx) ->
  marked_context_pointwise
    (ranked_wide_rename_context (RuleReductionSyntacticUniformReduction.eigen_swap a b) ctx)
    ctx.
Proof.
  intros ctx n level a b Same Above WF.
  assert (R : forall c, In c ctx ->
    marked_closure_pointwise
      (ranked_wide_rename_closure (RuleReductionSyntacticUniformReduction.eigen_swap a b) c) c).
  { intros [B body env] InC.
    pose proof WF as W.
    apply Forall_forall with (x := erase_closure
      {| marked_binders := B; marked_body := body; marked_env := env |}) in W.
    2: { now apply erase_context_member_forward. }
    unfold closure_wf, erase_closure in W; simpl in W.
    destruct W as [E C]. unfold ranked_wide_rename_closure. simpl.
    rewrite (proj2 ranked_wide_swap_old_formulas B body n level a b Same Above C).
    constructor. intro x. unfold rename_full_env.
    change (rename_eigen_term (RuleReductionSyntacticUniformReduction.eigen_swap a b)
      (env x) = env x).
    apply RuleReductionSyntacticUniformReduction.eigen_swap_scoped_fixed with (level := level);
      try assumption. exact (proj2 (E x)). }
  unfold ranked_wide_rename_context. split.
  - intros c I. apply in_map_iff in I. destruct I as [c0 [<- I]].
    exists c0. split; [exact I|now apply R].
  - intros c I. exists (ranked_wide_rename_closure
      (RuleReductionSyntacticUniformReduction.eigen_swap a b) c).
    split; [now apply in_map|now apply R].
Qed.

(** Несовпадение свежих имён исходного счётчика [old] и границы вывода
    [bound] устраняется обменом. Высота, ранг, контекст и формула остаются
    прежними; окружение сравнивается поточечно. *)
Lemma ranked_wide_forall_eigen_bridge : forall h rank old bound level ctx B
    (env : environment B) (body : marked_goal (option B)),
  old <= bound ->
  context_wf bound level (erase_context ctx) ->
  environment_wf bound level env ->
  goal_wf bound level (erase_goal body) ->
  ranked_uniform h rank (S bound) (S level) ctx (option B)
    (extend_environment (EVar (bound, S level)) env) body ->
  ranked_uniform h rank (S bound) (S level) ctx (option B)
    (extend_environment (EVar (old, S level)) env) body.
Proof.
  intros h rank old bound level ctx B env body Bound C E G U.
  set (a := (bound, S level)).
  set (b := (old, S level)).
  pose proof (proj1 ranked_wide_eigen_swap_mutual _ _ _ _ _ _ _ _ U a b
    ltac:(unfold a; simpl; lia) ltac:(unfold b; simpl; lia)
    ltac:(reflexivity)) as V.
  rewrite (proj1 ranked_wide_swap_old_formulas _ body bound level a b
    ltac:(reflexivity) ltac:(unfold a; simpl; lia) G) in V.
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact V| |].
  - apply ranked_wide_swap_old_context with (n := bound) (level := level);
      [reflexivity|unfold a; simpl; lia|exact C].
  - intros [x|]; simpl.
    + unfold rename_full_env. simpl.
      change (rename_eigen_term (RuleReductionSyntacticUniformReduction.eigen_swap a b)
        (env x) = env x).
      apply RuleReductionSyntacticUniformReduction.eigen_swap_scoped_fixed with (level := level);
        [reflexivity|unfold a; simpl; lia|exact (proj2 (E x))].
    + change (@EVar Empty_set (RuleReductionSyntacticUniformReduction.eigen_swap a b a) =
        EVar b).
      unfold RuleReductionSyntacticUniformReduction.eigen_swap.
      destruct (variable_eq_dec a a); [reflexivity|contradiction].
Qed.

(** ** Ранговый вывод из общезначимости и смена оценки *)

(** Общезначимость экземпляра [open_solution_valid] означает истинность
    преобразованной открытой секвенции во всех моделях Крипке, мирах и
    допустимых оценках. Она даёт конечный помеченный вывод на вычисленной
    границе, не заменяя [rho] и не ограничивая глобально его образы.
    Сначала семантический мост строит равномерный вывод, затем его конечная
    высота и маркировка дают требуемые индексы. *)
Lemma ranked_wide_semantic_source : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s rho,
  RS.leaf_wf ctx env level g s -> scoped_instance rho ->
  PureSemanticsSolution.open_solution_valid
    (RuleTranslationContext.translate_context ctx) env
    (RuleTranslation.translate_goal g) rho ->
  exists bound h rank, next_id s <= bound /\
    ranked_uniform h rank bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho (marked_translate_goal g)).
Proof.
  intros B ctx env level g s rho W Scoped Valid.
  set (bound := Terms.open_rectangle_bound
    (next_id s) level rho).
  assert (Old : next_id s <= bound).
  { unfold bound, Terms.open_rectangle_bound.
    apply Nat.le_max_l. }
  assert (U : uniform bound level
    (solution_context rho (RuleTranslationContext.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal g))).
  { unfold bound. eapply PureSearchCompleteness.open_semantic_uniform_bridge.
    - now apply RuleSearchBridge.rule_leaf_wf_translate.
    - exact Scoped.
    - exact Valid. }
  destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ U) as [h Bounded].
  assert (R : exists rank, ranked_uniform h rank bound level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal g))).
  { eapply (proj1 bounded_uniform_marked_lift); [exact Bounded| |].
    - now rewrite erase_solution_context, erase_marked_translate_context.
    - now rewrite (proj1 erase_marked_solution), (proj1 erase_marked_translate). }
  destruct R as [rank R]. exists bound, h, rank. auto.
Qed.

(** Совпадение решений на старой границе переносит помеченный вывод на
    произвольной, независимо выбранной границе [bound]. Ограничиваются
    исходные данные, а не образы решений и не граница самого вывода. *)
Lemma ranked_wide_solution_same_below : forall h rank bound B
    (g : marked_goal B) d (env : environment B) old level rho sigma,
  context_wf old level (erase_context d) -> environment_wf old level env ->
  goal_wf old level (erase_goal g) -> same_below old rho sigma ->
  ranked_uniform h rank bound level (marked_solution_context rho d) B
    (solution_environment rho env) (marked_solution_goal rho g) ->
  ranked_uniform h rank bound level (marked_solution_context sigma d) B
    (solution_environment sigma env) (marked_solution_goal sigma g).
Proof.
  intros h rank bound B g d env old level rho sigma D E G Same U.
  rewrite <- (proj1 marked_solution_formulas_same_below B g old level rho sigma G Same).
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact U| |].
  - eapply marked_solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.
