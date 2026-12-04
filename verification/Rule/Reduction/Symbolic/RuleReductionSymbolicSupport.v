From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformObservations
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformStructural
  Pure.Uniform.PureUniformLemmaReuse
  Substitution.Substitution Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination.
Require Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparationDerive
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge
  Rule.Derived.RuleDerivedEnvironment Rule.Derived.RuleDerivedTelescope
  Rule.Derived.RuleDerivedActualWitnesses
  Rule.RuleInstantiation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Search.Freshness.RuleSearchFreshnessSupport
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Search.RuleSearchSoundness
  Rule.Search.RuleSearchBridge
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RD := RulePreparationDerive.
Module Bridge := RuleReductionSyntacticBridge.
Module Sound := RuleSearchBridge.
Module SG := RulePreparationSymbolicGeneralization.
Module PF := PureFormulas.
Module RP := RulePreparation.
Module RI := RuleInstantiation.
Module DE := RuleDerivedEnvironment.
Module DT := RuleDerivedTelescope.
Module SC := RuleSearchCompletenessSymbolic.
Module SI := RulePreparationSymbolicInterface.
Module RS := RuleSearch.
Module RSI := RuleSearchInvariants.
Module Sched := RuleSearchScheduling.

Require Export Rule.Reduction.Symbolic.RuleReductionSymbolicMGU.

(** * Как композиция подстановок меняет поддержку?

    Достаточно знать образы живых логических имён; этот расчёт нужен,
    чтобы сравнивать поддержки при переносе между секвенциями. *)

(** Поддержка одновременного инстанцирования точно состоит из поддержек
    образов живых логических переменных исходного runtime-терма.
    Порядок и кратность сохраняются; eigen-имена не заменяются. *)
Lemma symbolic_instance_support_flat_map :
  forall t sigma,
    term_logical_support (subst_logical sigma t) =
    flat_map (fun x => term_logical_support (sigma x))
      (term_logical_support t).
Proof.
  unfold term_logical_support.
  induction t as [x|x|x|c|a IHa b IHb]; intros sigma; simpl;
    try reflexivity.
  - now rewrite app_nil_r.
  - destruct x.
  - rewrite IHa, IHb, flat_map_app. reflexivity.
Qed.

(** Поддержка терма при композиции оценок вычисляется по поддержке первой
    оценки, включая runtime-значения зависимого лексического окружения.
    Равенство сохраняет порядок и кратность; образы остатка не ограничены
    никакой общей границей. *)
Lemma symbolic_term_support_compose :
  forall B (t : term B) (env : environment B) alpha residual,
    SG.symbolic_term_support (fun x => subst_logical residual (alpha x)) env t =
    flat_map (fun x => term_logical_support (residual x))
      (SG.symbolic_term_support alpha env t).
Proof.
  unfold SG.symbolic_term_support, RuleSupport.term_support_by.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros env alpha residual; simpl.
  - apply symbolic_instance_support_flat_map.
  - reflexivity.
  - rewrite <- subst_logical_compose. apply symbolic_instance_support_flat_map.
  - reflexivity.
  - rewrite IHa, IHb, flat_map_app. reflexivity.
Qed.

(** Взаимный структурный перенос поддержек целей и программных формул при
    композиции оценок. Лексические окружения под обычными кванторами и
    телескопами обрабатываются типизированно; в частности, рассматриваются
    все четыре компоненты вложенного [GRule].

    Это точное равенство списков поддержек, а не только включение и не
    равенство функций оценок. Само по себе оно не доказывает реализуемость
    квантифицированных производных. *)
Theorem symbolic_formula_support_compose :
  (forall B (g : RF.goal B) (env : environment B) alpha residual,
    SG.symbolic_goal_support (fun x => subst_logical residual (alpha x)) env g =
    flat_map (fun x => term_logical_support (residual x))
      (SG.symbolic_goal_support alpha env g)) /\
  (forall B (d : RF.clause B) (env : environment B) alpha residual,
    SG.symbolic_clause_support (fun x => subst_logical residual (alpha x)) env d =
    flat_map (fun x => term_logical_support (residual x))
      (SG.symbolic_clause_support alpha env d)).
Proof.
  pose proof symbolic_term_support_compose as Term.
  unfold SG.symbolic_term_support in Term.
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros; simpl;
    try rewrite Term;
    repeat rewrite flat_map_app;
    try solve [f_equal; eauto using Term];
    try reflexivity.
  now rewrite H, H0, H1, H2.
Qed.

(** Для гетерогенного лексического контекста точное равенство поддержек
    сохраняется с учётом собственного типа имён и окружения каждого
    замыкания; порядок замыканий и повторные имена не теряются. *)
Theorem symbolic_context_support_compose :
  forall ctx alpha residual,
    SG.symbolic_context_support (fun x => subst_logical residual (alpha x)) ctx =
    flat_map (fun x => term_logical_support (residual x))
      (SG.symbolic_context_support alpha ctx).
Proof.
  induction ctx as [|c ctx IH]; intros alpha residual; simpl; [reflexivity|].
  rewrite (proj2 symbolic_formula_support_compose).
  rewrite IH, flat_map_app. reflexivity.
Qed.

(** Символическая поддержка терма совпадает с поддержкой его раскрытия в
    лексическом окружении и последующего одновременного инстанцирования. *)
Lemma symbolic_term_support_instantiated :
  forall B (t : term B) env alpha,
    SG.symbolic_term_support alpha env t =
    term_logical_support (subst_logical alpha (apply_bound_env env t)).
Proof.
  unfold SG.symbolic_term_support, RuleSupport.term_support_by.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros env alpha; simpl; try reflexivity.
  now rewrite IHa, IHb.
Qed.

(** Согласование оценок только ниже границы достаточно для совпадения
    поддержек корректного терма и его окружения. Значения оценок могут
    содержать идентификаторы сколь угодно выше этой границы. *)
Lemma symbolic_term_support_same_below :
  forall B (t : term B) env old level alpha gamma,
    formula_term_wf old level t -> environment_wf old level env ->
    same_below old alpha gamma ->
    SG.symbolic_term_support alpha env t =
      SG.symbolic_term_support gamma env t.
Proof.
  intros B t env old level alpha gamma T E Same.
  rewrite !symbolic_term_support_instantiated.
  f_equal. apply subst_logical_same_below with (n := old); [|exact Same].
  exact (proj1 (instantiate_wf t env old level (apply_bound_env env t) T E eq_refl)).
Qed.

(** Добавление фиктивного связанного имени константой не меняет границы и
    уровня корректного лексического окружения. *)
Lemma symbolic_dummy_environment_wf :
  forall B (env : environment B) old level,
    environment_wf old level env ->
    environment_wf old level
      (fun x : option B => match x with None => Cst 0 | Some y => env y end).
Proof.
  intros B env old level W [x|]; [apply W|].
  unfold runtime_term_wf, ids_below. simpl. split; [intros i []|exact I].
Qed.

(** Итерация фиктивных имён телескопа сохраняет корректность окружения для
    любого числа вложенных связующих операторов. *)
Lemma symbolic_dummy_binders_environment_wf :
  forall n B (env : environment B) old level,
    environment_wf old level env ->
    environment_wf old level (RD.env_binders n env).
Proof.
  induction n as [|n IH]; intros B env old level W; simpl; [exact W|].
  apply symbolic_dummy_environment_wf. now apply IH.
Qed.

(** Согласование ниже границы переносится на поддержки полного
    Rule-синтаксиса и типизированных окружений. Рекурсия охватывает
    вложенные правила и телескопы; никакой ограниченности образов оценок
    или равенства функций не требуется. *)
Theorem symbolic_formula_support_same_below :
  (forall B (g : RF.goal B) env old level alpha gamma,
    RF.goal_wf old level g -> environment_wf old level env ->
    same_below old alpha gamma ->
    SG.symbolic_goal_support alpha env g = SG.symbolic_goal_support gamma env g) /\
  (forall B (d : RF.clause B) env old level alpha gamma,
    RF.clause_wf old level d -> environment_wf old level env ->
    same_below old alpha gamma ->
    SG.symbolic_clause_support alpha env d = SG.symbolic_clause_support gamma env d).
Proof.
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try reflexivity;
    try solve [f_equal; eauto 8 using symbolic_term_support_same_below,
      symbolic_dummy_environment_wf, symbolic_dummy_binders_environment_wf];
    try solve [eauto 8 using symbolic_term_support_same_below,
      symbolic_dummy_environment_wf, symbolic_dummy_binders_environment_wf].
  assert (EnvBind : environment_wf old level (RD.env_binders n env)).
  { now apply symbolic_dummy_binders_environment_wf. }
  rewrite (H env old level alpha gamma H3 H4 H5),
    (H0 _ old level alpha gamma H6 EnvBind H5),
    (H1 _ old level alpha gamma H7 EnvBind H5),
    (H2 env old level alpha gamma H8 H4 H5).
  reflexivity.
Qed.

(** Поддержка контекста сравнивается по каждому зависимому замыканию и
    его собственному окружению; повторные вхождения сохраняются. *)
Lemma symbolic_context_support_same_below :
  forall ctx old level alpha gamma,
    RF.context_wf old level ctx -> same_below old alpha gamma ->
    SG.symbolic_context_support alpha ctx = SG.symbolic_context_support gamma ctx.
Proof.
  unfold SG.symbolic_context_support.
  intros ctx old level alpha gamma W Same.
  induction W as [|c ctx CW Rest IH]; simpl; [reflexivity|].
  destruct CW as [Env Clause].
  rewrite (proj2 symbolic_formula_support_same_below
    _ (RF.closure_clause c) (RF.closure_env c) old level alpha gamma
    Clause Env Same).
  now rewrite IH.
Qed.

(** Факторизация ниже границы даёт точную композицию поддержки любой
    корректной цели; образы остатка и фактической оценки могут содержать
    произвольно большие ID. *)
Lemma symbolic_goal_support_bounded_factor :
  forall B (g : RF.goal B) env old level symbolic actual residual,
    RF.goal_wf old level g -> environment_wf old level env ->
    SI.symbolic_factor old symbolic actual residual ->
    SG.symbolic_goal_support symbolic env g =
      flat_map (fun x => term_logical_support (residual x))
        (SG.symbolic_goal_support actual env g).
Proof.
  intros B g env old level symbolic actual residual W E Factor.
  assert (Same : same_below old symbolic (fun x => subst_logical residual (actual x))).
  { intros x X. symmetry. now apply Factor. }
  rewrite (proj1 symbolic_formula_support_same_below B g env old level
    symbolic (fun x => subst_logical residual (actual x)) W E Same).
  apply (proj1 symbolic_formula_support_compose).
Qed.

(** Та же факторизация для программной формулы с зависимыми связующими
    именами и вложенными целями. *)
Lemma symbolic_clause_support_bounded_factor :
  forall B (d : RF.clause B) env old level symbolic actual residual,
    RF.clause_wf old level d -> environment_wf old level env ->
    SI.symbolic_factor old symbolic actual residual ->
    SG.symbolic_clause_support symbolic env d =
      flat_map (fun x => term_logical_support (residual x))
        (SG.symbolic_clause_support actual env d).
Proof.
  intros B d env old level symbolic actual residual W E Factor.
  assert (Same : same_below old symbolic (fun x => subst_logical residual (actual x))).
  { intros x X. symmetry. now apply Factor. }
  rewrite (proj2 symbolic_formula_support_same_below B d env old level
    symbolic (fun x => subst_logical residual (actual x)) W E Same).
  apply (proj2 symbolic_formula_support_compose).
Qed.

(** Факторизация переносится на весь гетерогенный контекст, а не только
    на отдельную формулу или один уровень одного идентификатора. *)
Lemma symbolic_context_support_bounded_factor :
  forall ctx old level symbolic actual residual,
    RF.context_wf old level ctx ->
    SI.symbolic_factor old symbolic actual residual ->
    SG.symbolic_context_support symbolic ctx =
      flat_map (fun x => term_logical_support (residual x))
        (SG.symbolic_context_support actual ctx).
Proof.
  intros ctx old level symbolic actual residual W Factor.
  assert (Same : same_below old symbolic (fun x => subst_logical residual (actual x))).
  { intros x X. symmetry. now apply Factor. }
  rewrite (symbolic_context_support_same_below ctx old level symbolic
    (fun x => subst_logical residual (actual x)) W Same).
  apply symbolic_context_support_compose.
Qed.
