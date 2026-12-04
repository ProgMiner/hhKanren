From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Pure.PureSolution Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.RuleTranslation
  Substitution.SubstitutionLower Unification.Unification
  Rule.Search.RuleSearch Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Preparation.RulePreparationSymbolicInterface
  tests.RuleSymbolicInstantiation.
Require Substitution.SubstitutionCanonical Substitution.SubstitutionNormal.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module SI := RulePreparationSymbolicInterface.
Module Sym := RuleSymbolicInstantiation.
Module RS := RuleSearch.
Module Trace := RuleReductionSyntacticTrace.

(** Закрытая цель не содержит свободных логических имён. *)
Definition plus_counterexample : RF.goal Empty_set :=
  RF.GAnd (RF.GExists (RF.GEq (BVar None) (Cst 0))) RF.GTrue.

(** Чистый конечный вывод выбирает константу свидетелем. *)
Lemma plus_counterexample_pure : forall level,
  uniform 0 level [] Empty_set closed_environment
    (RT.translate_goal plus_counterexample).
Proof.
  intros level. cbn [plus_counterexample RT.translate_goal].
  apply U_and; [|apply U_true].
  eapply U_exists with (t := Cst 0).
  - split; [intros i I; inversion I|exact I].
  - apply U_eq. reflexivity.
Qed.

(** Во втором примере старое имя имеет конкретный составной целевой образ,
    тогда как ещё не выделенное имя остаётся тождественным. *)
Definition plus_pair_target (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then Con (Cst 0) (Cst 0) else LVar x.

(** Целевая оценка не нарушает ограничения уровней. *)
Lemma plus_pair_target_scoped : scoped_instance plus_pair_target.
Proof.
  intros x. unfold plus_pair_target.
  destruct (variable_eq_dec x (0, 0)); simpl; auto; lia.
Qed.

(** Тело связывает старое имя с парой из нового имени и константы. *)
Definition plus_pair_counterexample : RF.goal Empty_set :=
  RF.GAnd
    (RF.GExists (RF.GEq (LVar (0, 0)) (Con (BVar None) (Cst 0))))
    RF.GTrue.

(** Вторая цель имеет конечный чистый вывод при указанной целевой оценке. *)
Lemma plus_pair_pure :
  uniform 1 0 [] Empty_set closed_environment
    (solution_goal plus_pair_target (RT.translate_goal plus_pair_counterexample)).
Proof.
  cbn [plus_pair_counterexample RT.translate_goal solution_goal
    solution_term plus_pair_target].
  apply U_and; [|apply U_true].
  eapply U_exists with (t := Cst 0).
  - split; [intros i I; inversion I|exact I].
  - apply U_eq. reflexivity.
Qed.

(** Наблюдение конъюнкции сохраняет точное окружение и обе оценки. *)
Lemma plus_observe_and :
  forall old level ctx B (env : environment B) g initial target new outlevel out,
  Sym.symbolic_uniform_plus old level ctx B env g initial target
    new outlevel out ->
  match g in RF.goal C return environment C -> Prop with
  | RF.GAnd a b => fun e =>
      exists mid middle,
        Sym.symbolic_uniform_plus old level ctx _ e a initial middle
          mid level middle /\
        Sym.symbolic_uniform_plus mid level ctx _ e b middle target
          new level out /\ outlevel = level
  | _ => fun _ => True
  end env.
Proof. intros; destruct H; simpl; eauto 8. Qed.

(** Наблюдение квантора раскрывает тело с действительно свежим именем. *)
Lemma plus_observe_exists :
  forall old level ctx B (env : environment B) g initial target new outlevel out,
  Sym.symbolic_uniform_plus old level ctx B env g initial target
    new outlevel out ->
  match g in RF.goal C return environment C -> Prop with
  | RF.GExists body => fun e =>
      exists target',
        Sym.symbolic_uniform_plus (S old) level ctx _
          (PureFormulas.extend_environment (LVar (old, level)) e)
          body initial target'
          new level out /\ outlevel = level
  | _ => fun _ => True
  end env.
Proof. intros; destruct H; simpl; eauto 8. Qed.

(** Наблюдение равенства сохраняет уравнение унификатора и его границу. *)
Lemma plus_observe_eq :
  forall old level ctx B (env : environment B) g initial target new outlevel out,
  Sym.symbolic_uniform_plus old level ctx B env g initial target
    new outlevel out ->
  match g in RF.goal C return environment C -> Prop with
  | RF.GEq a b => fun e =>
      old <= new /\ subst_logical out (apply_bound_env e a) =
        subst_logical out (apply_bound_env e b)
  | _ => fun _ => True
  end env.
Proof.
  intros; destruct H; simpl; try exact I.
  unfold RuleReductionSymbolicMGU.symbolic_pair_mgu in *. tauto.
Qed.

(** На истине целевая оценка факторизуется на всей текущей границе. *)
Lemma plus_observe_true_factor :
  forall old level ctx B (env : environment B) g initial target new outlevel out,
  Sym.symbolic_uniform_plus old level ctx B env g initial target
    new outlevel out ->
  match g with
  | RF.GTrue => exists beta, SI.symbolic_factor old target initial beta
  | _ => True
  end.
Proof. intros; destruct H; simpl; eauto. Qed.

(** Даже произвольный унификатор не может факторизовать заданную внешнюю
    оценку одновременно на старом и вновь выделенном имени. *)
Theorem plus_pair_no_symbolic : forall initial new outlevel out,
  ~ Sym.symbolic_uniform_plus 1 0 [] Empty_set closed_environment
      plus_pair_counterexample initial plus_pair_target new outlevel out.
Proof.
  intros initial new outlevel out H.
  pose proof (plus_observe_and _ _ _ _ _ _ _ _ _ _ _ H) as A.
  cbn [plus_pair_counterexample] in A.
  destruct A as [mid [middle [Left [Right _]]]].
  pose proof (plus_observe_exists _ _ _ _ _ _ _ _ _ _ _ Left) as E.
  destruct E as [target' [Body _]].
  pose proof (plus_observe_eq _ _ _ _ _ _ _ _ _ _ _ Body) as [Bound Equal].
  cbn in Equal.
  pose proof (plus_observe_true_factor _ _ _ _ _ _ _ _ _ _ _ Right)
    as [beta Factor].
  pose proof (Factor (0, 0) ltac:(simpl; lia)) as Old.
  pose proof (Factor (1, 0) ltac:(simpl; lia)) as Fresh.
  cbn [plus_pair_target] in Old, Fresh.
  rewrite Equal in Old. simpl in Old. rewrite Fresh in Old. discriminate.
Qed.

(** При любой выходной границе и оценке исходная тождественная целевая
    оценка несовместима с унификацией свежего имени и правой истиной. *)
Theorem plus_counterexample_no_symbolic :
  forall level initial new outlevel out,
  ~ Sym.symbolic_uniform_plus 0 level [] Empty_set closed_environment
      plus_counterexample initial SubstitutionCanonical.symbolic_identity
      new outlevel out.
Proof.
  intros level initial new outlevel out H.
  pose proof (plus_observe_and _ _ _ _ _ _ _ _ _ _ _ H) as A.
  cbn [plus_counterexample] in A.
  destruct A as [mid [middle [Left [Right _]]]].
  pose proof (plus_observe_exists _ _ _ _ _ _ _ _ _ _ _ Left) as E.
  destruct E as [target' [Body _]].
  pose proof (plus_observe_eq _ _ _ _ _ _ _ _ _ _ _ Body) as [Bound Equal].
  cbn in Equal.
  pose proof (plus_observe_true_factor _ _ _ _ _ _ _ _ _ _ _ Right)
    as [beta Factor].
  specialize (Factor (0, level) ltac:(simpl; lia)).
  unfold SubstitutionCanonical.symbolic_identity in Factor.
  rewrite Equal in Factor. discriminate.
Qed.

(** Исходное пустое состояние фактического поиска. *)
Definition plus_initial_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Результат связывания выделенного имени с константой. *)
Definition plus_answer_state : state :=
  {| store := StoreImpl.set (0, 0) (Cst 0) StoreImpl.empty;
     next_id := 1 |}.

(** Исходный лист удовлетворяет инвариантам действительного Rule-поиска. *)
Lemma plus_initial_leaf_wf :
  RS.leaf_wf [] closed_environment 0 plus_counterexample plus_initial_state.
Proof.
  unfold RS.leaf_wf, RS.state_wf, fresh_state, store_below, scoped_store,
    plus_initial_state.
  split.
  - split.
    + intros x t L. simpl in L. rewrite StoreImpl.lookup_empty in L.
      discriminate.
    + split.
      * exact SubstitutionNormal.empty_store_normalizes.
      * intros x t L. simpl in L. rewrite StoreImpl.lookup_empty in L.
        discriminate.
  - split; [constructor|]. split; [intros []|].
    cbn [plus_counterexample RF.goal_wf]. repeat split.
Qed.

(** Реальная унификация связывает свободное имя с константой. *)
Lemma plus_actual_unification :
  unify [(LVar (0, 0), Cst 0)]
    (snd (fresh 0 plus_initial_state)) (Some plus_answer_state).
Proof.
  apply unify_iff_unify_work.
  - exact SubstitutionNormal.empty_store_normalizes.
  - eapply Unify_walk.
    + apply Walk_free. apply StoreImpl.lookup_empty.
    + apply Walk_constant.
    + eapply Unify_left_success with
        (u := Cst 0) (s' := snd (fresh 0 plus_initial_state)).
      * discriminate.
      * eapply Lower_walk; [apply Walk_constant|apply Lower_constant].
      * apply Unify_done.
Qed.

(** Конечная трасса действительно выдаёт найденное состояние: после
    раскрытия квантора унификатор отвечает, затем выполняется правая истина. *)
Lemma plus_actual_answer :
  Trace.emits (RS.RLeaf [] closed_environment 0 plus_counterexample
    plus_initial_state) plus_answer_state.
Proof.
  unfold plus_counterexample.
  eapply Trace.Emits_step; [apply RS.Step_and|].
  eapply Trace.Emits_step.
  - eapply RS.Step_product_nonanswer_more with (l := RS.RTick);
      [exact I|apply RS.Step_exists].
  - eapply Trace.Emits_step.
    + eapply RS.Step_product_answer_stop.
      eapply RS.Step_eq_success; [reflexivity|reflexivity|].
      exact plus_actual_unification.
    + eapply Trace.Emits_answer. apply RS.Step_true.
Qed.

Print Assumptions plus_counterexample_pure.
Print Assumptions plus_counterexample_no_symbolic.
Print Assumptions plus_pair_no_symbolic.
Print Assumptions plus_pair_pure.
Print Assumptions plus_pair_target_scoped.
Print Assumptions plus_initial_leaf_wf.
Print Assumptions plus_actual_unification.
Print Assumptions plus_actual_answer.
