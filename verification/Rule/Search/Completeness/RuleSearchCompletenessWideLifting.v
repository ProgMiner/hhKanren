From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureSolution
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.Search.Completeness.RuleSearchCompleteness
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.RuleReductionSmallWorld.
Require Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.Search.RuleSearchBridge Pure.Search.PureSearchOpenCompleteness
  Rule.Search.Completeness.RuleSearchCompletenessRanked.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RC := RuleSearchCompletenessRanked.

(** * Ранговый контракт с независимыми границами

    Счётчик состояния ограничивает имена исходной задачи, но образы заданного
    решения могут содержать имена за этой границей. Поэтому граница конечного
    помеченного вывода выбирается отдельно и может увеличиваться при
    переходе к ответу. Это устраняет ограничение фиксированной границы, не
    заменяя исходное решение в заключении.

    Широкий контракт является дополнительной условной гипотезой наряду с
    [symbolic_invariant] и [matching_well_formed]. Его истинность и
    следование из других условий здесь не устанавливаются. *)

(** Исходные ветви при [target] имеют общую границу [bound], допускающую
    произвольные образы решения. Граница и ранг независимого вывода запроса
    при [theta] произвольны. Вывод с производной должен иметь границу не
    меньше и исходной, и счётчика ответа; его ранг ограничен рангами
    исходных ветвей, а не рангом theta-вывода. *)
Definition ranked_symbolic_local_wide {B} (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) (ctx : RF.context) (env : environment B)
    old level : Prop :=
  RF.context_wf old level ctx -> environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  forall initial vs a' d' matching,
  scoped_instance initial ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  forall bound b_theta m h_theta r_theta hq hk rq rk target theta residual,
  old <= bound -> old + n <= m ->
  scoped_instance target -> scoped_instance theta -> scoped_instance residual ->
  RulePreparationSymbolicInterface.symbolic_factor old theta initial theta ->
  RulePreparationSymbolicInterface.symbolic_factor (old + n) target theta residual ->
  (forall x, instance residual (theta x) = residual x) ->
  ranked_uniform h_theta r_theta b_theta level
    (marked_solution_context theta (marked_translate_context ctx)) B
    (solution_environment theta env)
    (marked_solution_goal theta (marked_translate_goal q)) ->
  ranked_uniform hq rq bound level
    (marked_solution_context target (marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal q)) ->
  let law := {| marked_binders := B;
    marked_body := marked_law n (marked_translate_goal a)
      (marked_translate_clause d); marked_env := env |} in
  ranked_uniform hk rk bound level
    (marked_solution_context target (law :: marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal k)) ->
  let derived := {| marked_binders := B;
    marked_body := marked_translate_clause
      (RulePreparationSymbolicGeneralization.symbolic_derived theta
        (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx);
    marked_env := env |} in
  exists bound' h rank,
    bound <= bound' /\ m <= bound' /\ rank <= Nat.max rq rk /\
    ranked_uniform h rank bound' level
      (marked_solution_context residual
        (derived :: marked_solution_context theta (marked_translate_context ctx))) B
      (solution_environment residual (solution_environment theta env))
      (marked_solution_goal residual
        (marked_solution_goal theta (marked_translate_goal k))).

(** [ranked_symbolic_invariant_wide] требует широкий локальный контракт для
    каждой символически достижимой конструкции [GRule] и каждого корректного
    контекста из символически достижимых программных формул. При успешной
    символической подготовке и указанных в контракте scoped-факторизациях
    два помеченных исходных вывода и независимый вывод запроса дают вывод
    продолжения с конкретной производной. Его граница не меньше исходной
    границы и счётчика ответа, а ранг не превосходит максимума рангов двух
    исходных ветвей. Исполнения и ответы поиска в определении не упоминаются. *)
Definition ranked_symbolic_invariant_wide {B} (root : RF.goal B)
    (program : RF.context) : Prop :=
  forall C (q : RF.goal C) n (a : RF.goal (RF.binders n C))
    (d : RF.clause (RF.binders n C)) k ctx (env : environment C) old level,
  symbolic_reachable root program (Symbolic_goal C (RF.GRule q n a d k)) ->
  (forall c, In c ctx ->
    symbolic_reachable root program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  RF.context_wf old level ctx -> environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  ranked_symbolic_local_wide q n a d k ctx env old level.

(** Ранговая оценка локального широкого контракта даёт строгое уменьшение
    относительно помеченного родителя независимо от высоты и ранга theta. *)
Lemma ranked_wide_local_strict : forall B (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) ctx (env : environment B) old level
    initial vs a' d' matching bound b_theta m h_theta r_theta hq hk rq rk
    target theta residual,
  ranked_symbolic_local_wide q n a d k ctx env old level ->
  RF.context_wf old level ctx -> environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  scoped_instance initial ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  old <= bound -> old + n <= m ->
  scoped_instance target -> scoped_instance theta -> scoped_instance residual ->
  RulePreparationSymbolicInterface.symbolic_factor old theta initial theta ->
  RulePreparationSymbolicInterface.symbolic_factor (old + n) target theta residual ->
  (forall x, instance residual (theta x) = residual x) ->
  ranked_uniform h_theta r_theta b_theta level
    (marked_solution_context theta (marked_translate_context ctx)) B
    (solution_environment theta env)
    (marked_solution_goal theta (marked_translate_goal q)) ->
  ranked_uniform hq rq bound level
    (marked_solution_context target (marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal q)) ->
  let law := {| marked_binders := B;
    marked_body := marked_law n (marked_translate_goal a)
      (marked_translate_clause d); marked_env := env |} in
  ranked_uniform hk rk bound level
    (marked_solution_context target (law :: marked_translate_context ctx)) B
    (solution_environment target env)
    (marked_solution_goal target (marked_translate_goal k)) ->
  let derived := {| marked_binders := B;
    marked_body := marked_translate_clause
      (RulePreparationSymbolicGeneralization.symbolic_derived theta
        (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx);
    marked_env := env |} in
  exists bound' h rank,
    bound <= bound' /\ m <= bound' /\ rank < S (Nat.max rq rk) /\
    ranked_uniform h rank bound' level
      (marked_solution_context residual
        (derived :: marked_solution_context theta (marked_translate_context ctx))) B
      (solution_environment residual (solution_environment theta env))
      (marked_solution_goal residual
        (marked_solution_goal theta (marked_translate_goal k))).
Proof.
  cbn zeta.
  intros B q n a d k ctx env old level initial vs a' d' matching
    bound b_theta m h_theta r_theta hq hk rq rk target theta residual
    Local CW EW GW Init Prep Bnd Mid T Q R F1 F2 Absorb QueryTheta Query Law.
  destruct (Local CW EW GW initial vs a' d' matching Init Prep bound b_theta m
    h_theta r_theta hq hk rq rk target theta residual Bnd Mid T Q R F1 F2
    Absorb QueryTheta Query Law) as [bound' [h [rank [BB [MB [Le Der]]]]]].
  exists bound', h, rank. repeat split; try assumption; lia.
Qed.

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
    (solution_context rho (RuleSearchBridge.translate_context ctx)) B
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
      (rename_full_term (RuleReductionSyntacticUniformReduction.eigen_swap a b) t)).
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
      (t := rename_full_term (RuleReductionSyntacticUniformReduction.eigen_swap a b) t).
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
      (witness := rename_full_term (RuleReductionSyntacticUniformReduction.eigen_swap a b) witness).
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
    change (lifting_rename_term (RuleReductionSyntacticUniformReduction.eigen_swap a b)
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
      change (lifting_rename_term (RuleReductionSyntacticUniformReduction.eigen_swap a b)
        (env x) = env x).
      apply RuleReductionSyntacticUniformReduction.eigen_swap_scoped_fixed with (level := level);
        [reflexivity|unfold a; simpl; lia|exact (proj2 (E x))].
    + change (@EVar Empty_set (RuleReductionSyntacticUniformReduction.eigen_swap a b a) =
        EVar b).
      unfold RuleReductionSyntacticUniformReduction.eigen_swap.
      destruct (variable_eq_dec a a); [reflexivity|contradiction].
Qed.

(** Общезначимость экземпляра [open_solution_valid] означает истинность
    преобразованной открытой секвенции во всех моделях Крипке, мирах и
    допустимых оценках. Она даёт конечный помеченный вывод на вычисленной
    границе, не заменяя [rho] и не ограничивая глобально его образы.
    Сначала семантический мост строит равномерный вывод, затем его конечная
    высота и маркировка дают требуемые индексы. *)
Lemma ranked_wide_semantic_source : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s rho,
  RS.leaf_wf ctx env level g s -> scoped_instance rho ->
  PureHerbrandOpenCompleteness.open_solution_valid
    (RuleSearchBridge.translate_context ctx) env
    (RuleTranslation.translate_goal g) rho ->
  exists bound h rank, next_id s <= bound /\
    ranked_uniform h rank bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho (marked_translate_goal g)).
Proof.
  intros B ctx env level g s rho W Scoped Valid.
  set (bound := PureHerbrandOpenCompleteness.open_rectangle_bound
    (next_id s) level rho).
  assert (Old : next_id s <= bound).
  { unfold bound, PureHerbrandOpenCompleteness.open_rectangle_bound.
    apply Nat.le_max_l. }
  assert (U : uniform bound level
    (solution_context rho (RuleSearchBridge.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal g))).
  { unfold bound. eapply PureSearchOpenCompleteness.open_semantic_uniform_bridge.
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

(** Для обратного вывода при той же замене ограничивается исходный
    runtime-аргумент, а граница вывода остаётся независимой. *)
Lemma ranked_wide_back_solution_same_below : forall h rank bound B
    (c : marked_clause B) d (env : environment B) old level p target rho sigma,
  context_wf old level (erase_context d) -> environment_wf old level env ->
  clause_wf old level (erase_clause c) -> ids_below old target ->
  same_below old rho sigma ->
  ranked_uniform_back h rank bound level (marked_solution_context rho d) B
    (solution_environment rho env) (marked_solution_clause rho c) p
    (instance rho target) ->
  ranked_uniform_back h rank bound level (marked_solution_context sigma d) B
    (solution_environment sigma env) (marked_solution_clause sigma c) p
    (instance sigma target).
Proof.
  intros h rank bound B c d env old level p target rho sigma D E C T Same U.
  rewrite <- (proj2 marked_solution_formulas_same_below B c old level rho sigma C Same).
  rewrite <- (instance_same_below old rho sigma target T Same).
  eapply (proj2 ranked_uniform_pointwise_mutual); [exact U| |].
  - eapply marked_solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.

(** Прямая часть широкой лексикографической гипотезы с явно выбранной
    границей вывода; счётчик состояния и граница не отождествляются. *)
Definition ranked_wide_goal_lifting {B0} (root : RF.goal B0) program rank h : Prop :=
  forall B (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s rho tr bound,
  symbolic_reachable root program (Symbolic_goal B g) ->
  symbolic_context_reachable root program ctx ->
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

(** Всеобщая цель предъявляет не только подвывод, но и локальную
    корректность источника, достаточную для обмена свежих eigen-имён. *)
Definition ranked_wide_forall_view h rank n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal X return environment X -> Prop with
   | MGForall a => fun e =>
       context_wf n l (erase_context ctx) /\ environment_wf n l e /\
       goal_wf n l (erase_goal a) /\
       exists h', h = S h' /\
         ranked_uniform h' rank (S n) (S l) ctx (option _)
           (extend_environment (EVar (n, S l)) e) a
   | _ => fun _ => True
   end) env.

(** Корректность наблюдателя следует непосредственно из правила [forall]. *)
Lemma ranked_wide_forall_view_valid : forall h rank n l ctx B
    (env : environment B) g,
  ranked_uniform h rank n l ctx B env g ->
  ranked_wide_forall_view h rank n l ctx B env g.
Proof.
  intros h rank n l ctx B env g U. destruct U; cbn [ranked_wide_forall_view];
    try exact I.
  split; [exact H|]. split; [exact H0|]. split; [exact H1|].
  exists h. auto.
Qed.

(** Фактический ответ левой ветви конъюнкции переносит правый вывод на
    общий максимум старой границы вывода и нового счётчика, без ограничения
    образов исходного решения. *)
Lemma ranked_wide_conjunction_transport :
  forall h rank bound B (a b : RF.goal B) (ctx : RF.context)
    (env : environment B) level s rho lt mid,
  RS.leaf_wf ctx env level (RF.GAnd a b) s ->
  ranked_uniform h rank bound level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal b)) ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level a s)) lt ->
  in_stream (RS.RAnswer mid) lt -> represents_below (next_id s) rho mid ->
  exists sigma, RS.leaf_wf ctx env level b mid /\
    store_model sigma (store mid) /\ scoped_instance sigma /\
    ranked_uniform h rank (Nat.max bound (next_id mid)) level
      (marked_solution_context sigma (marked_translate_context ctx)) B
      (solution_environment sigma env)
      (marked_solution_goal sigma (marked_translate_goal b)) /\
    forall out, represents_below (next_id mid) sigma out ->
      represents_below (next_id s) rho out.
Proof.
  intros h rank bound B a b ctx env level s rho lt mid W U Ex In Rep.
  assert (WA : RS.leaf_wf ctx env level a s).
  { unfold RS.leaf_wf in *; simpl in *; tauto. }
  destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    (RS.RLeaf ctx env level a s) mid lt Ex) In) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.tree_structural_reaches _ _ _
    (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WA) Reach)
    as Structural.
  destruct (RuleSearchInvariants.structural_step u (RS.RAnswer mid) next
    (next_id s) Structural Step) as [_ [SW Bound]].
  destruct (represents_below_residual _ _ _ (proj1 (proj2 SW)) Rep)
    as [sigma [SC [Model Same]]].
  destruct W as [_ [CW [EW [AW BW]]]].
  assert (PW : context_wf (next_id s) level
    (erase_context (marked_translate_context ctx))).
  { rewrite erase_marked_translate_context.
    now apply RuleSearchBridge.translate_context_wf. }
  assert (PB : goal_wf (next_id s) level (erase_goal (marked_translate_goal b))).
  { rewrite (proj1 erase_marked_translate).
    apply (proj2 (proj1 RuleTranslation.translate_wf _ b _ _)). exact BW. }
  exists sigma. split.
  - unfold RS.leaf_wf. split; [exact SW|]. split.
    + eapply RuleSearchInvariants.context_wf_mono;
        [exact Bound|apply le_n|exact CW].
    + split.
      * intros x. eapply runtime_wf_mono; [exact Bound|apply le_n|apply EW].
      * eapply (proj1 RF.formulas_wf_mono); [exact Bound|apply le_n|exact BW].
  - split; [exact Model|]. split; [exact SC|]. split.
    + eapply (proj1 ranked_bound_mutual); [|apply Nat.le_max_l].
      eapply ranked_wide_solution_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** Унификация головы обратного правила сохраняет помеченный вывод тела
    на максимуме прежней границы и нового счётчика. *)
Lemma ranked_wide_backchain_unifier : forall h rank bound B d
    (env : environment B) level (body : marked_goal B) p head target s rho,
  PureSearchInvariants.backchain_wf (erase_context d) env level
    (DImplies (erase_goal body) p head) target s ->
  store_model rho (store s) -> scoped_instance rho ->
  instance rho (instantiate env head) = instance rho target ->
  ranked_uniform h rank bound level (marked_solution_context rho d) B
    (solution_environment rho env) (marked_solution_goal rho body) ->
  exists mid sigma,
    Unification.unify [(instantiate env head, target)] s (Some mid) /\
    PureSearchInvariants.leaf_wf (erase_context d) env level (erase_goal body) mid /\
    store_model sigma (store mid) /\ scoped_instance sigma /\
    ranked_uniform h rank (Nat.max bound (next_id mid)) level
      (marked_solution_context sigma d) B (solution_environment sigma env)
      (marked_solution_goal sigma body) /\
    forall out, represents_below (next_id mid) sigma out ->
      represents_below (next_id s) rho out.
Proof.
  intros h rank bound B d env level body p head target s rho W M SC Eq U.
  destruct W as [SW [D [E [[Body Head] Target]]]].
  destruct (instantiate_wf head env (next_id s) level (instantiate env head)
    Head E eq_refl) as [HB _].
  destruct (PureSearchPreparation.equation_has_representing_unifier
    _ _ _ _ SW HB (proj1 Target) M SC Eq) as [mid [Unify Rep]].
  destruct (PureSearchInvariants.unification_state_wf
    _ _ _ _ SW HB (proj1 Target) Unify) as [MW Bound].
  destruct (represents_below_residual _ _ _ (proj1 (proj2 MW)) Rep)
    as [sigma [QS [QM Same]]].
  exists mid, sigma. split; [exact Unify|]. split.
  - unfold PureSearchInvariants.leaf_wf. split; [exact MW|]. split.
    + eapply context_wf_mono; [exact Bound|apply le_n|exact D].
    + split.
      * intros x. eapply runtime_wf_mono; [exact Bound|apply le_n|apply E].
      * eapply (proj1 formulas_wf_mono); [exact Bound|apply le_n|exact Body].
  - split; [exact QM|]. split; [exact QS|]. split.
    + eapply (proj1 ranked_bound_mutual); [|apply Nat.le_max_l].
      eapply ranked_wide_solution_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** Взаимный условный lifting с произвольной достаточной границей вывода.
    Поиск и его условие сопоставления остаются на фактическом счётчике;
    исходное решение [rho] не заменяется малой моделью в заключении.

    В случае [GRule] малая модель используется только для подготовки;
    факторизация ответа и продолжение сохраняют исходное решение [rho].
    Для обычных правил граница подвывода при необходимости увеличивается,
    а несовпадающие eigen-имена согласуются обменом. Индукция лексикографична:
    в обычных случаях убывает высота при том же ранге либо сам ранг;
    в случае правила локальный контракт строго уменьшает ранг продолжения.
    Детерминированность и справедливое планирование переносят конечное
    наблюдение в любое заданное исполнение, не доказывая его завершения. *)
Theorem ranked_wide_conditional_lifting_mutual :
  forall B0 (root : RF.goal B0) program,
  symbolic_invariant root program ->
  ranked_symbolic_invariant_wide root program ->
  forall rank h,
  (forall B (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s rho tr bound,
    symbolic_reachable root program (Symbolic_goal B g) ->
    symbolic_context_reachable root program ctx ->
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
    symbolic_reachable root program (Symbolic_clause B d) ->
    symbolic_context_reachable root program ctx ->
    RS.backchain_wf ctx env level d target s ->
    matching_well_formed (RS.RBackchain ctx env level d p target s) ->
    store_model rho (store s) -> scoped_instance rho -> next_id s <= bound ->
    ranked_uniform_back h rank bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_clause rho (marked_translate_clause d)) p
      (instance rho target) ->
    RS.executes (RS.RRunning (RS.RBackchain ctx env level d p target s)) tr ->
    exists out, in_stream (RS.RAnswer out) tr /\
      represents_below (next_id s) rho out).
Proof.
  intros B0 root program OldInvariant WideInvariant rank.
  induction rank as [rank RankIH] using lt_wf_ind.
  intro h. induction h as [h HeightIH] using lt_wf_ind.
  split.
  - intros B ctx env level g s rho tr bound Reach Ctx W Match M SC Bound U Ex.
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
        rewrite instantiate_solution_term in Der.
        set (cl := {| RF.closure_binders := C; RF.closure_clause := clause;
          RF.closure_env := e |}).
        assert (ClauseReach : symbolic_reachable root program (Symbolic_clause C clause)).
        { exact (Ctx cl Member). }
        assert (BW : RS.backchain_wf ctx e level clause (instantiate env term) s).
        { destruct W as [SW [DW [EW TW]]].
          pose proof DW as CW. apply Forall_forall with (x := cl) in CW;
            [|exact Member].
          unfold cl in CW. simpl in CW. destruct CW as [CE CP].
          unfold RS.backchain_wf. split; [exact SW|]. split; [exact DW|].
          split; [exact CE|]. split; [exact CP|].
          eapply instantiate_wf; eauto. }
        assert (SelectW : RS.select_wf ctx ctx level (instantiate env term) s).
        { eapply RuleSearchInvariants.atom_select_wf; [exact W|reflexivity]. }
        assert (Step : RS.step (RS.RLeaf ctx env level (RF.GAtom pred term) s)
          RS.RTick (RS.RRunning (RS.RSelect ctx ctx level pred
            (instantiate env term) s))).
        { eapply RS.Step_atom; reflexivity. }
        pose proof (matching_well_formed_step _ _ _ Match Step) as SelectGood.
        assert (BackGood : matching_well_formed
          (RS.RBackchain ctx e level clause pred (instantiate env term) s)).
        { change (matching_well_formed
            (RS.RBackchain ctx (RF.closure_env cl) level
              (RF.closure_clause cl) pred (instantiate env term) s)).
          eapply rule_select_member_matching; eassumption. }
        destruct (RuleSearchScheduling.structural_execution_exists
          (RS.RBackchain ctx e level clause pred (instantiate env term) s)
          (next_id s) ltac:(simpl; auto)) as [bt BT].
        destruct ((proj2 (HeightIH h ltac:(lia))) C ctx e level clause pred
          (instantiate env term) s rho bt bound ClauseReach Ctx BW BackGood M SC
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
        assert (AIH : ranked_wide_goal_lifting root program ra h).
        { destruct (Nat.eq_dec ra rank) as [E|E].
          - subst ra. exact (proj1 (HeightIH h ltac:(lia))).
          - exact (proj1 (RankIH ra ltac:(lia) h)). }
        assert (BIH : ranked_wide_goal_lifting root program rb h).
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
        destruct (AIH _ ctx env level a s rho lt bound RA Ctx WA MA M SC Bound UA L)
          as [mid [In Rep]].
        destruct (ranked_wide_conjunction_transport h rb bound B a b ctx env level
          s rho lt mid W UB L In Rep)
          as [residual [WB [MR [SR [UR Preserve]]]]].
        assert (MB : matching_well_formed (RS.RLeaf ctx env level b mid)).
        { change (matching_well_formed (RS.resume kont mid)).
          eapply matching_well_formed_product_resume; eassumption. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _ WB)) as [rt R].
        destruct (BIH _ ctx env level b mid residual rt (Nat.max bound (next_id mid))
          RB Ctx WB MB MR SR (Nat.le_max_r _ _) UR R) as [out [InR RepR]].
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
        pose proof (RC.ranked_or_view_valid _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_or_view marked_translate_goal marked_solution_goal] in Obs.
        destruct Obs as [h' [Heq [UA|UB]]]; inversion Heq; subst h'.
        -- destruct ((proj1 (HeightIH h ltac:(lia))) _ ctx env level a s rho lt
             bound RA Ctx WA MA M SC Bound UA L) as [out [In Rep]].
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
             bound RB Ctx WB MB M SC Bound UB R) as [out [In Rep]].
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
        assert (BQ : ranked_uniform h rank bound level
          (marked_solution_context theta (marked_translate_context ctx)) (option B)
          (solution_environment theta (extend_environment (fst (fresh level s)) env))
          (marked_solution_goal theta (marked_translate_goal a))).
        { rewrite <- (proj1 marked_solution_formulas_same_below _
            (marked_translate_goal a) (next_id s) level rho theta MarkedGoalW Same).
          eapply (proj1 ranked_uniform_pointwise_mutual); [exact Body| |].
          - eapply marked_solution_context_same_below; eauto.
          - intros [x|]; simpl.
            + eapply instance_same_below; [exact (proj1 (PEW x))|exact Same].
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
          (snd (fresh level s)) theta rest (Nat.max bound (S (next_id s))) Sub Ctx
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
          {| store := store s; next_id := S (next_id s) |} rho rest (S bound)
          Sub Ctx (RuleSearchInvariants.forall_leaf_wf _ _ _ _ _ _ W)
          Match' M SC ltac:(simpl; lia)) as [out [In Rep]].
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
          rest bound Sub Ctx'
          ltac:(unfold cl; eapply RuleSearchInvariants.implies_leaf_wf; exact W)
          Match' M SC Bound ltac:(unfold cl; exact Body) H1)
          as [out [In Rep]].
        exists out; split; [now constructor|exact Rep].
      * pose proof U as FullRank.
        cbn [marked_translate_goal marked_solution_goal] in U.
        pose proof (ranked_rule_observation _ _ _ _ _ _ _ _ _ _ U) as Obs.
        destruct Obs as [hc [rq [rk [Height [Rank [Rq [Rk [Query Cont]]]]]]]].
        assert (Local : ranked_symbolic_local_wide n a d k g1 ctx env
          (next_id s) level).
        { eapply WideInvariant; [exact Reach|exact Ctx| | |].
          - exact (proj1 (proj2 W)).
          - exact (proj1 (proj2 (proj2 W))).
          - exact (proj2 (proj2 (proj2 W))). }
        pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ FullRank)
          as SourceBounded.
        rewrite erase_solution_context, erase_marked_translate_context,
          (proj1 erase_marked_solution), (proj1 erase_marked_translate)
          in SourceBounded.
        pose proof ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ SourceBounded)
          as Source.
        destruct (ranked_wide_prepare_via_small_world _ ctx env level n a d k g1
          s rho bound W Match M SC Source)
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
        assert (PreparedQueryM : store_model rho (store prepared)).
        { now rewrite PreparedStore. }
        set (query_bound := Nat.max bound (next_id prepared)).
        assert (PreparedQuery : ranked_uniform (S hc) rq query_bound
          level (marked_solution_context rho (marked_translate_context ctx)) q
          (solution_environment rho env)
          (marked_solution_goal rho (marked_translate_goal n))).
        { eapply (proj1 ranked_bound_mutual); [exact Query|].
          unfold query_bound. apply Nat.le_max_l. }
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
        assert (QueryReach : symbolic_reachable root program (Symbolic_goal q n)).
        { eapply Reach_child; [exact Reach|apply Child_rule_query]. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _
          (RuleSearchInvariants.leaf_structural_initial _ _ _ _ _ _
            PreparedQueryW)) as [qt QueryExec].
        destruct (proj1 (RankIH rq Rq (S hc)) q ctx env level n prepared rho qt
          query_bound QueryReach Ctx PreparedQueryW QueryGood PreparedQueryM SC
          ltac:(unfold query_bound; apply Nat.le_max_r) PreparedQuery QueryExec)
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
          as [b_theta [ThetaBound ThetaUniform]].
        destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ ThetaUniform)
          as [h_theta ThetaBounded].
        assert (ThetaMarked : exists r_theta, ranked_uniform h_theta r_theta
          b_theta level
          (marked_solution_context (normal_substitution (store mid) MidNormal)
            (marked_translate_context ctx)) q
          (solution_environment (normal_substitution (store mid) MidNormal) env)
          (marked_solution_goal (normal_substitution (store mid) MidNormal)
            (marked_translate_goal n))).
        { eapply (proj1 bounded_uniform_marked_lift); [exact ThetaBounded| |].
          - now rewrite erase_solution_context, erase_marked_translate_context.
          - now rewrite (proj1 erase_marked_solution), (proj1 erase_marked_translate). }
        destruct ThetaMarked as [r_theta ThetaMarked].
        pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends
          _ ctx env level n prepared qu mid qn QueryPath QueryStep) as ExtPrepared.
        assert (ExtInitial : lookup_extends (store s) (store mid)).
        { rewrite <- PreparedStore. exact ExtPrepared. }
        assert (InitialScoped : scoped_instance
          (normal_substitution (store s) (proj1 (proj2 (proj1 W))))).
        { apply RuleSearchSoundness.normal_substitution_scoped.
          exact (proj2 (proj2 (proj1 W))). }
        assert (MidScoped : scoped_instance
          (normal_substitution (store mid) MidNormal)).
        { apply RuleSearchSoundness.normal_substitution_scoped.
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
          instance residual (normal_substitution (store mid) MidNormal x) =
          residual x).
        { now apply model_absorbs_normal_substitution. }
        change (ranked_uniform hc rk bound level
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
          bound b_theta (next_id mid) h_theta r_theta (S hc) hc rq rk
          rho (normal_substitution (store mid) MidNormal) residual
          Bound ltac:(lia) SC MidScoped ResidualScoped InitialFactor Factor Absorb
          ThetaMarked Query Cont)
          as [bound' [derived_h [derived_r [Bound' [MidBound' [DerivedRank Derived]]]]]].
        assert (DerivedLess : derived_r < rank) by (rewrite Rank; lia).
        set (dc := {| RF.closure_binders := q;
          RF.closure_clause :=
            RulePreparationDerive.derive_ctx mid MidNormal env n a' d'
              vs sigma ctx;
          RF.closure_env := env |}).
        assert (Actual : ranked_uniform derived_h derived_r bound' level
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
          q (dc :: ctx) env level g1 mid residual ct bound' ContinuationReach
          ContinuationCtx ContinuationW ContinuationGood ResidualModel
          ResidualScoped MidBound' Actual ContinuationExec) as [out [OutIn OutRep]].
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
  - intros B ctx env level d p target s rho tr bound Reach Ctx W Match M SC Bound U Ex.
    destruct h as [|h].
    + pose proof ((proj2 ranked_uniform_erase) _ _ _ _ _ _ _ _ _ _ U) as U0.
      rewrite erase_solution_context, erase_marked_translate_context,
        (proj2 erase_marked_solution), (proj2 erase_marked_translate) in U0.
      pose proof (bounded_uniform_back_zero_observation
        _ _ _ _ _ _ _ _ _ U0 eq_refl) as Obs.
      destruct d; simpl in Obs; try contradiction.
      destruct Obs as [P Eq]. subst p.
      rewrite instantiate_solution_term in Eq.
      eapply rule_backchain_fact_complete; eassumption.
    + destruct d as [pred head|body pred head|body|a b].
      * pose proof ((proj2 ranked_uniform_erase) _ _ _ _ _ _ _ _ _ _ U) as U0.
        rewrite erase_solution_context, erase_marked_translate_context,
          (proj2 erase_marked_solution), (proj2 erase_marked_translate) in U0.
        pose proof (PureSearchLifting.uniform_back_fact_observation
          _ _ _ _ _ _ _ _
          ((proj2 bounded_uniform_forget) _ _ _ _ _ _ _ _ _ U0)) as Obs.
        simpl in Obs. destruct Obs as [P Eq]. subst p.
        rewrite instantiate_solution_term in Eq.
        eapply rule_backchain_fact_complete; eassumption.
      * rename body into B. rename pred into body. rename head into pred.
        rename t into head.
        pose proof (RC.ranked_back_rule_view_valid _ _ _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_back_rule_view marked_translate_clause
          marked_solution_clause] in Obs.
        destruct Obs as [P [Eq [h' [Height Body]]]]. subst p.
        inversion Height; subst h'. rewrite instantiate_solution_term in Eq.
        assert (PW : PureSearchInvariants.backchain_wf
          (erase_context (marked_translate_context ctx)) env level
          (DImplies (erase_goal (marked_translate_goal body)) pred head) target s).
        { destruct W as [SW [CW [EW [[BW HW] TW]]]].
          unfold PureSearchInvariants.backchain_wf. split; [exact SW|].
          split.
          - rewrite erase_marked_translate_context.
            now apply RuleSearchBridge.translate_context_wf.
          - split; [exact EW|]. split; [|exact TW].
            simpl. split; [|exact HW]. rewrite (proj1 erase_marked_translate).
            apply (proj2 (proj1 RuleTranslation.translate_wf _ body _ _)). exact BW. }
        destruct (ranked_wide_backchain_unifier h rank bound B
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
          residual rest (Nat.max bound (next_id mid)) Sub Ctx WB Match' MQ SQ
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
          now apply RuleSearchBridge.translate_context_wf. }
        assert (BQ : ranked_uniform_back h rank bound level
          (marked_solution_context theta (marked_translate_context ctx)) (option B)
          (solution_environment theta (extend_environment (fst (fresh level s)) env))
          (marked_solution_clause theta (marked_translate_clause body)) p
          (instance theta target)).
        { rewrite <- (proj2 marked_solution_formulas_same_below _
            (marked_translate_clause body) (next_id s) level rho theta PC Same).
          rewrite <- (instance_same_below _ _ _ _ (proj1 TW) Same).
          eapply (proj2 ranked_uniform_pointwise_mutual); [exact Der| |].
          - eapply marked_solution_context_same_below; eauto.
          - intros [x|]; simpl.
            + eapply instance_same_below; [exact (proj1 (EW x))|exact Same].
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
          (snd (fresh level s)) theta rest (Nat.max bound (S (next_id s))) Sub Ctx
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
        assert (RA : symbolic_reachable root program (Symbolic_clause _ a)).
        { eapply Reach_child; [exact Reach|apply Child_clause_and_l]. }
        assert (RB : symbolic_reachable root program (Symbolic_clause _ b)).
        { eapply Reach_child; [exact Reach|apply Child_clause_and_r]. }
        destruct (RuleSearchScheduling.structural_execution_exists _ _ SA) as [lt L].
        destruct (RuleSearchScheduling.structural_execution_exists _ _ SB) as [rt R].
        pose proof (RC.ranked_back_and_view_valid _ _ _ _ _ _ _ _ _ _ U) as Obs.
        cbn [RC.ranked_back_and_view marked_translate_clause marked_solution_clause] in Obs.
        destruct Obs as [h' [Height [UA|UB]]]; inversion Height; subst h'.
        -- destruct ((proj2 (HeightIH h ltac:(lia))) _ ctx env level a p target s
             rho lt bound RA Ctx WA MA M SC Bound UA L) as [out [In Rep]].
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
             RuleSearchSchedulingStepDeterminism.functional_step_relation L R H1)).
           now left.
        -- destruct ((proj2 (HeightIH h ltac:(lia))) _ ctx env level b p target s
             rho rt bound RB Ctx WB MB M SC Bound UB R) as [out [In Rep]].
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
             RuleSearchSchedulingStepDeterminism.functional_step_relation L R H1)).
           now right.
Qed.
