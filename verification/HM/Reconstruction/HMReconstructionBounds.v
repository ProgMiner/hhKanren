From Stdlib Require Import List Arith.
Require Import Terms Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicInterface.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RB := RuleTranslationContext.
Module SI := RulePreparationSymbolicInterface.

(** * Корректность и факторизация для обратной реконструкции

    Здесь готовятся границы корректности и леммы переноса, а не сам
    ранговый вывод. Корректность сырого контекста и, в леммах переноса,
    факторизация предъявляются явно. Граница факторизации указывает,
    на каких исходных логических именах сравниваются подстановки;
    граница корректности покрывает также имена в их образах.
    Связанные переменные раскрываются через окружение, а сохранённый
    список eigen-имён передаётся как аргумент запроса, не как опора. *)

(** ** Единая граница корректности помеченной позиции *)

(** Одна прямоугольная граница обеспечивает корректность всего помеченного
    контекста, полного окружения и цели после подстановки. Тип связанных
    имён произволен; ограничивать образы [pi] глобально не требуется. *)
Theorem hm_reconstruction_marked_wf :
    forall B (ctx : RF.context) (env : environment B) (goal : RF.goal B)
      old level pi,
    scoped_instance pi ->
    RF.context_wf old level ctx ->
    environment_wf old level env ->
    RF.goal_wf old level goal ->
    exists bound, old <= bound /\
      context_wf bound level
        (erase_context (marked_solution_context pi (marked_translate_context ctx))) /\
      environment_wf bound level (solution_environment pi env) /\
      goal_wf bound level
        (erase_goal (marked_solution_goal pi (marked_translate_goal goal))).
Proof.
  intros B ctx env goal old level pi Scoped Context Env Goal.
  exists (open_rectangle_bound old level pi). split.
  - unfold open_rectangle_bound. apply Nat.le_max_l.
  - split.
    + rewrite erase_solution_context, erase_marked_translate_context.
      apply open_rectangle_solution_context_wf; [exact Scoped|].
      now apply RB.translate_context_wf.
    + split.
      * now apply open_rectangle_solution_environment_wf.
      * rewrite (proj1 erase_marked_solution), (proj1 erase_marked_translate).
        apply (proj1 open_rectangle_solution_formulas_wf); [exact Scoped|].
        apply (proj2 (proj1 RT.translate_wf _ _ _ _)). exact Goal.
Qed.

(** Общую границу можно дополнительно поднять выше заданной границы
    layout или конечной таблицы слотов, не меняя допустимого уровня. *)
Corollary hm_reconstruction_marked_wf_above :
    forall B (ctx : RF.context) (env : environment B) (goal : RF.goal B)
      old level pi minimum,
    scoped_instance pi ->
    RF.context_wf old level ctx ->
    environment_wf old level env ->
    RF.goal_wf old level goal ->
    exists bound, old <= bound /\ minimum <= bound /\
      context_wf bound level
        (erase_context (marked_solution_context pi (marked_translate_context ctx))) /\
      environment_wf bound level (solution_environment pi env) /\
      goal_wf bound level
        (erase_goal (marked_solution_goal pi (marked_translate_goal goal))).
Proof.
  intros B ctx env goal old level pi minimum Scoped Context Env Goal.
  destruct (hm_reconstruction_marked_wf B ctx env goal old level pi
    Scoped Context Env Goal) as (bound & Old & Context' & Env' & Goal').
  exists (Nat.max bound minimum). split.
  - eapply Nat.le_trans; [exact Old|apply Nat.le_max_l].
  - split; [apply Nat.le_max_r|]. split.
    + eapply context_wf_mono; [apply Nat.le_max_l|apply Nat.le_refl|exact Context'].
    + split.
      * intros b. eapply runtime_wf_mono;
          [apply Nat.le_max_l|apply Nat.le_refl|apply Env'].
      * eapply (proj1 formulas_wf_mono);
          [apply Nat.le_max_l|apply Nat.le_refl|exact Goal'].
Qed.

(** ** Перенос факторизации на терм и голову запроса *)

(** Факторизация на старых ID переносится на любой корректный сырой
    терм с его полным окружением. Равенство поточечно и не требует
    экстенсиональности функций. *)
Theorem hm_reconstruction_factor_term :
    forall B (env : environment B) (t : term B) bound level rho pi delta,
    environment_wf bound level env ->
    formula_term_wf bound level t ->
    SI.symbolic_factor bound rho pi delta ->
    subst_logical delta (subst_logical pi (apply_bound_env env t)) =
      subst_logical rho (apply_bound_env env t).
Proof.
  intros B env t bound level rho pi delta Env Term Factor.
  pose proof (instantiate_wf t env bound level (apply_bound_env env t)
    Term Env eq_refl) as [Ids Scope].
  rewrite subst_logical_compose.
  apply subst_logical_same_below with (n := bound); [exact Ids|].
  intros x Below. now apply Factor.
Qed.

(** Факторизация не меняет ground-выражение, уже полученное от [pi]:
    это связывает форму исходного запроса и реконструируемого без
    предположения об их одинаковом ранге. *)
Theorem hm_reconstruction_factor_ground_expression :
    forall B (env : environment B) (expr : term B)
      bound level rho pi delta value,
    environment_wf bound level env ->
    formula_term_wf bound level expr ->
    SI.symbolic_factor bound rho pi delta ->
    hm_ground_expression value ->
    subst_logical pi (apply_bound_env env expr) = value ->
    subst_logical rho (apply_bound_env env expr) = value.
Proof.
  intros B env expr bound level rho pi delta value Env Expr Factor Ground Eq.
  rewrite <- (hm_reconstruction_factor_term B env expr bound level rho pi delta
    Env Expr Factor).
  rewrite Eq. now apply hm_ground_expression_instance.
Qed.

(** Аналогично сохраняется весь список eigen-имён сохранённой среды,
    а не только множество его элементов. *)
Theorem hm_reconstruction_factor_saved_names :
    forall B (env : environment B) (ns : term B)
      bound level rho pi delta names,
    environment_wf bound level env ->
    formula_term_wf bound level ns ->
    SI.symbolic_factor bound rho pi delta ->
    subst_logical pi (apply_bound_env env ns) = hm_names names ->
    subst_logical rho (apply_bound_env env ns) = hm_names names.
Proof.
  intros B env ns bound level rho pi delta names Env Term Factor Eq.
  rewrite <- (hm_reconstruction_factor_term B env ns bound level rho pi delta
    Env Term Factor).
  rewrite Eq. apply hm_names_instance.
Qed.

(** Из корректности исходного атома, факторизации и совпадения его образа
    с заданной головой следует совпадение ground-выражения и сохранённого
    списка имён также при исходном решении. Образ типа связан остаточной
    подстановкой отдельно; равенство рангов здесь не предполагается. *)
Theorem hm_reconstruction_factor_query_head :
    forall B (env : environment B) (expr ns typ : term B)
      bound level rho pi delta value names target,
    environment_wf bound level env ->
    RF.goal_wf bound level (RF.GAtom hm_typeof (args3 expr ns typ)) ->
    SI.symbolic_factor bound rho pi delta ->
    hm_ground_expression value ->
    subst_logical pi (apply_bound_env env (args3 expr ns typ)) =
      args3 value (hm_names names) (subst_logical pi target) ->
    subst_logical rho (apply_bound_env env expr) = value /\
    subst_logical rho (apply_bound_env env ns) = hm_names names /\
    subst_logical rho (apply_bound_env env typ) = subst_logical delta (subst_logical pi target).
Proof.
  intros B env expr ns typ bound level rho pi delta value names target
    Env Goal Factor Ground Head.
  cbn [RF.goal_wf args3 TermBinders.formula_term_wf Terms.term_fold] in Goal.
  destruct Goal as [Expr [Names TyWF]].
  cbn [args3 apply_bound_env subst_logical] in Head.
  assert (ExprHead : subst_logical pi (apply_bound_env env expr) = value).
  { now inversion Head. }
  assert (NamesHead : subst_logical pi (apply_bound_env env ns) = hm_names names).
  { now inversion Head. }
  assert (TypeHead : subst_logical pi (apply_bound_env env typ) = subst_logical pi target).
  { now inversion Head. }
  split.
  - eapply hm_reconstruction_factor_ground_expression; eauto.
  - split.
    + eapply hm_reconstruction_factor_saved_names; eauto.
    + rewrite <- (hm_reconstruction_factor_term B env typ bound level rho pi
        delta Env TyWF Factor).
      now rewrite TypeHead.
Qed.
