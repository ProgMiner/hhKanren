Require Import tests.PureUniformAllBoundCut.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformObservations
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformStructural
  Pure.Uniform.PureUniformLemmaReuse
  Substitution.Substitution Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination.
Require Utils Rule.RuleFormulas Rule.RuleTranslation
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
  Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RD := RulePreparationDerive.
Module Bridge := RuleReductionSyntacticBridge.
Module Sound := RuleTranslationContext.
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

Require Export Rule.Reduction.Symbolic.RuleReductionSymbolicMGUFrame.
Require Import tests.RuleSymbolicStrongFrame.
Require tests.RuleSyntacticReductionAlternative.
Require Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

(** * Какие имена обобщаются после пересчёта захвата?

    Здесь отслеживается происхождение имён, а не равенство списков до и
    после подстановки: несколько прежних имён могут иметь общий образ. *)

(** Происхождение обобщаемого имени для *точной* схемы пересчитываемого
    захвата: [(Q \\ C) \\ (A \\ vs)]. Если образ запроса не содержит
    выделенных [vs], то всякое имя, оставшееся после символического
    обобщения, происходит из имени фактического обобщения.

    Подстановка может сливать переменные, содержать произвольные термы и
    использовать новые ID. Ни инъективность, ни равенство порядка списков,
    ни неподвижность всех остальных имён не предполагаются. Это свойство
    происхождения ещё не утверждает существования свидетелей для кванторов. *)
Theorem symbolic_recomputed_capture_general_origin :
  forall (images : variable -> list variable) query context capture vs y,
    (forall v, In v vs -> ~ In v (flat_map images query)) ->
    In y (RD.list_minus
      (RD.list_minus (flat_map images query) (flat_map images context))
      (RD.list_minus (flat_map images capture) vs)) ->
    exists x,
      In x (RD.list_minus (RD.list_minus query context)
        (RD.list_minus capture vs)) /\
      In y (images x).
Proof.
  intros images query context capture vs y QueryFresh General.
  apply RD.list_minus_spec in General.
  destruct General as [G NotCapture].
  apply RD.list_minus_spec in G.
  destruct G as [Q NotContext].
  assert (NotVs : ~ In y vs).
  { intro V. exact (QueryFresh y V Q). }
  assert (NotImageCapture : ~ In y (flat_map images capture)).
  { intro C. apply NotCapture. apply RD.list_minus_spec. auto. }
  apply in_flat_map in Q. destruct Q as [x [X Image]].
  exists x. split; [|exact Image].
  apply RD.list_minus_spec. split.
  - apply RD.list_minus_spec. split; [exact X|].
    intro C. eapply (symbolic_support_exclusion_propagates
      images context x y C NotContext). exact Image.
  - intro Captured. apply RD.list_minus_spec in Captured.
    destruct Captured as [C _].
    eapply (symbolic_support_exclusion_propagates
      images capture x y C NotImageCapture). exact Image.
Qed.

(** Точное происхождение символически обобщаемых имён для произвольных
    Rule-формул и гетерогенного контекста при поточечной композиции
    оценок. Используется именно проектная разность
    [(Q \\ C) \\ ((A ++ D) \\ vs)] и условие отсутствия [vs] в
    символической поддержке запроса.

    Для фактической факторизации только ниже подготовленной границы ещё
    необходимо обосновать замену оценки на композицию во всех релевантных
    исходных формулах и окружениях. Лемма также не утверждает логического
    покрытия тел под кванторами. *)
Theorem symbolic_derived_generalization_composite_origin :
  forall B (env : environment B) (q a : RF.goal B) (d : RF.clause B)
    ctx vs alpha residual y,
    (forall v, In v vs ->
      ~ In v (SG.symbolic_goal_support
        (fun x => subst_logical residual (alpha x)) env q)) ->
    In y (RD.list_minus
      (RD.list_minus
        (SG.symbolic_goal_support (fun x => subst_logical residual (alpha x)) env q)
        (SG.symbolic_context_support
          (fun x => subst_logical residual (alpha x)) ctx))
      (RD.list_minus
        (SG.symbolic_goal_support (fun x => subst_logical residual (alpha x)) env a ++
         SG.symbolic_clause_support (fun x => subst_logical residual (alpha x)) env d)
        vs)) ->
    exists x,
      In x (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support alpha env q)
          (SG.symbolic_context_support alpha ctx))
        (RD.list_minus
          (SG.symbolic_goal_support alpha env a ++
           SG.symbolic_clause_support alpha env d) vs)) /\
      In y (term_logical_support (residual x)).
Proof.
  intros B env q a d ctx vs alpha residual y Fresh General.
  rewrite (proj1 symbolic_formula_support_compose) in Fresh.
  rewrite !(proj1 symbolic_formula_support_compose),
    (proj2 symbolic_formula_support_compose),
    symbolic_context_support_compose in General.
  rewrite <- flat_map_app in General.
  eapply symbolic_recomputed_capture_general_origin; eauto.
Qed.

(** Все поддержки, участвующие в обобщении конкретного подготовленного
    правила, точно переносятся через остаток, если факторизация задана
    только ниже границы подготовленного состояния. Корректность запроса,
    контекста и окружения повышается до этой границы, а корректность
    открытых посылки и заключения следует из самого [prepare].

    Кроме того, каждое выделенное имя находится ниже подготовленной
    границы, а каждый видимый образ matcher ограничен ею. Ограничения
    относятся к *входам* подстановок; на ID в образах [actual] и
    [residual] никаких ограничений не накладывается. *)
Theorem symbolic_prepared_rule_supports_bounded_factor :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching
    symbolic actual residual,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
      symbolic actual residual ->
    SG.symbolic_goal_support symbolic env q =
      flat_map (fun x => term_logical_support (residual x))
        (SG.symbolic_goal_support actual env q) /\
    SG.symbolic_context_support symbolic ctx =
      flat_map (fun x => term_logical_support (residual x))
        (SG.symbolic_context_support actual ctx) /\
    SG.symbolic_goal_support symbolic env a' =
      flat_map (fun x => term_logical_support (residual x))
        (SG.symbolic_goal_support actual env a') /\
    SG.symbolic_clause_support symbolic env d' =
      flat_map (fun x => term_logical_support (residual x))
        (SG.symbolic_clause_support actual env d') /\
    (forall v, In v vs ->
      fst v < next_id (snd (RP.allocate_fresh level n s))) /\
    (forall x t, StoreImpl.lookup x matching = Some t ->
      ids_below (next_id (snd (RP.allocate_fresh level n s))) t) /\
    (forall x t, StoreImpl.lookup x matching = Some t ->
      subst_logical symbolic t = subst_logical residual (subst_logical actual t)).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching
    symbolic actual residual W Canon Same Prep Factor.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  destruct W as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct (RP.prepare_opened_wf B level s Sin env q n a d vs a' d' matching
    (snd (RP.allocate_fresh level n s)) ActualPrep AW DW) as [OpenA OpenD].
  assert (Bound : next_id s <= next_id (snd (RP.allocate_fresh level n s))).
  { rewrite RP.allocate_fresh_next. lia. }
  assert (EW' : environment_wf (next_id (snd (RP.allocate_fresh level n s)))
    level env).
  { exact (RSI.environment_wf_mono B env (next_id s)
      (next_id (snd (RP.allocate_fresh level n s))) level level
      Bound (Nat.le_refl _) EW). }
  assert (CW' : RF.context_wf (next_id (snd (RP.allocate_fresh level n s)))
    level ctx).
  { exact (RSI.context_wf_mono ctx (next_id s)
      (next_id (snd (RP.allocate_fresh level n s))) level level
      Bound (Nat.le_refl _) CW). }
  assert (QW' : RF.goal_wf (next_id (snd (RP.allocate_fresh level n s))) level q).
  { exact (proj1 RF.formulas_wf_mono B q (next_id s)
      (next_id (snd (RP.allocate_fresh level n s))) level level
      Bound (Nat.le_refl _) QW). }
  replace (next_id s + n) with
    (next_id (snd (RP.allocate_fresh level n s))) in OpenA, OpenD
    by exact (RP.allocate_fresh_next level n s).
  assert (MatchW : RD.store_wf_invariant (next_id s) level matching).
  { eapply RD.prepare_match_store_wf_any; [exact ActualPrep| | |exact QW|exact EW].
    - exact (proj1 SW).
    - exact (proj2 (proj2 SW)). }
  split.
  - eapply symbolic_goal_support_bounded_factor; eauto.
  - split.
    + eapply symbolic_context_support_bounded_factor; eauto.
    + split.
      * eapply symbolic_goal_support_bounded_factor; eauto.
      * split.
        -- eapply symbolic_clause_support_bounded_factor; eauto.
        -- split.
           ++ exact (RuleSearchFreshness.prepare_vs_below B level s Sin env q n
                a d vs a' d' matching (snd (RP.allocate_fresh level n s))
                ActualPrep).
           ++ assert (MatchBelow : forall x t, StoreImpl.lookup x matching = Some t ->
                ids_below (next_id (snd (RP.allocate_fresh level n s))) t).
              { intros x t Lookup. eapply ids_below_mono; [exact Bound|].
                exact (proj1 (MatchW x t Lookup)). }
              split; [exact MatchBelow|].
              intros x t Lookup. eapply symbolic_factor_bounded_term;
                [exact Factor|now apply (MatchBelow x)].
Qed.

(** Происхождение каждого обобщаемого символического имени теперь
    установлено для *фактической ограниченной факторизации* и точных
    данных подготовки, а не только для глобальной композиции оценок.
    Свежесть символической поддержки запроса относительно [vs] предъявлена
    явно; в framed-случае её ещё требуется связать с инвариантом
    исходных формул и окружений.

    Результат является свойством списков обобщения. Он не объявляет
    эквивалентности закрытых формул, выбора допустимых свидетелей или
    реализуемости продолжения. *)
Theorem symbolic_prepared_rule_generalization_bounded_origin :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching
    symbolic actual residual y,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
      symbolic actual residual ->
    (forall v, In v vs -> ~ In v (SG.symbolic_goal_support symbolic env q)) ->
    In y (RD.list_minus
      (RD.list_minus (SG.symbolic_goal_support symbolic env q)
        (SG.symbolic_context_support symbolic ctx))
      (RD.list_minus
        (SG.symbolic_goal_support symbolic env a' ++
         SG.symbolic_clause_support symbolic env d') vs)) ->
    exists x,
      In x (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support actual env q)
          (SG.symbolic_context_support actual ctx))
        (RD.list_minus
          (SG.symbolic_goal_support actual env a' ++
           SG.symbolic_clause_support actual env d') vs)) /\
      In y (term_logical_support (residual x)).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching
    symbolic actual residual y W Canon Same Prep Factor Fresh General.
  destruct (symbolic_prepared_rule_supports_bounded_factor B level s Sin env
    ctx q n a d k initial vs a' d' matching symbolic actual residual
    W Canon Same Prep Factor) as [Q [C [A [D [VS [Match MatchFactor]]]]]].
  rewrite Q in Fresh, General. rewrite C, A, D in General.
  rewrite <- flat_map_app in General.
  eapply symbolic_recomputed_capture_general_origin; eauto.
Qed.

(** Защитный список не пересекается с конкретным списком поддержек. *)
Definition symbolic_support_absent (protected support : list variable) : Prop :=
  forall v, In v protected -> ~ In v support.


(** Свежесть конкатенации равносильна свежести обеих частей, независимо
    от кратности и порядка имён. *)
Lemma symbolic_support_absent_app :
  forall protected left right,
    symbolic_support_absent protected (left ++ right) <->
    symbolic_support_absent protected left /\ symbolic_support_absent protected right.
Proof.
  unfold symbolic_support_absent. intros. split.
  - intros H. split; intros v V I; apply (H v V); apply in_or_app; auto.
  - intros [L R] v V I. apply in_app_or in I. destruct I as [I|I].
    + exact (L v V I).
    + exact (R v V I).
Qed.

(** Сильный frame переносит свежесть символической поддержки зависимого
    терма вместе с его лексическим окружением. *)
Lemma symbolic_term_support_frame_absent :
  forall B (t : term B) env protected initial answer,
    symbolic_frame_extension protected initial answer ->
    symbolic_support_absent protected (SG.symbolic_term_support initial env t) ->
    symbolic_support_absent protected (SG.symbolic_term_support answer env t).
Proof.
  intros B t env protected initial answer Frame Fresh.
  unfold symbolic_support_absent in *.
  rewrite !symbolic_term_support_instantiated in *.
  apply (proj1 (RuleSearchFreshness.rt_absent_term_fresh _ _)).
  apply Frame.
  apply (proj2 (RuleSearchFreshness.rt_absent_term_fresh _ _)). exact Fresh.
Qed.

(** Сильный frame переносит свежесть поддержек для всех целей и
    программных формул, в том числе под зависимыми кванторами и во всех
    четырёх компонентах вложенного [GRule]. Окружения передаются точно,
    без глобальной границы образов и без функциональной экстенсиональности. *)
Theorem symbolic_formula_support_frame_absent :
  (forall B (g : RF.goal B) env protected initial answer,
    symbolic_frame_extension protected initial answer ->
    symbolic_support_absent protected (SG.symbolic_goal_support initial env g) ->
    symbolic_support_absent protected (SG.symbolic_goal_support answer env g)) /\
  (forall B (d : RF.clause B) env protected initial answer,
    symbolic_frame_extension protected initial answer ->
    symbolic_support_absent protected (SG.symbolic_clause_support initial env d) ->
    symbolic_support_absent protected (SG.symbolic_clause_support answer env d)).
Proof.
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros; simpl in *;
    repeat rewrite symbolic_support_absent_app in *;
    try solve [eauto 8 using symbolic_term_support_frame_absent];
    try solve [unfold symbolic_support_absent; simpl; intuition].
  all: intuition eauto 10 using symbolic_term_support_frame_absent.
Qed.

(** Каждое имя символической поддержки корректного терма и корректного
    окружения находится ниже исходной границы канонической оценки. *)
Lemma symbolic_term_support_canonical_below :
  forall B (t : term B) env old level alpha,
    formula_term_wf old level t -> environment_wf old level env ->
    symbolic_canonical_shape old alpha ->
    Forall (fun v => fst v < old) (SG.symbolic_term_support alpha env t).
Proof.
  intros B t env old level alpha T E Canon.
  rewrite symbolic_term_support_instantiated.
  assert (Bound : ids_below old (subst_logical alpha (apply_bound_env env t))).
  { eapply symbolic_instance_ids_below_transfer with (old := old).
    - lia.
    - exact (proj1 (instantiate_wf t env old level (apply_bound_env env t) T E eq_refl)).
    - intros x X. exact (proj1 (proj2 Canon) x X). }
  apply Forall_forall. intros v V.
  apply Bound. apply occurs_id_in_term_ids.
  apply (proj1 (Terms.runtime_support_occurs _ _)). exact V.
Qed.

(** Ограниченность исходной символической поддержки распространяется на
    полный синтаксис и телескопы при корректном окружении и канонической
    оценке. Граница касается исходной поддержки, а не образов будущего
    residual. *)
Theorem symbolic_formula_support_canonical_below :
  (forall B (g : RF.goal B) env old level alpha,
    RF.goal_wf old level g -> environment_wf old level env ->
    symbolic_canonical_shape old alpha ->
    Forall (fun v => fst v < old) (SG.symbolic_goal_support alpha env g)) /\
  (forall B (d : RF.clause B) env old level alpha,
    RF.clause_wf old level d -> environment_wf old level env ->
    symbolic_canonical_shape old alpha ->
     Forall (fun v => fst v < old) (SG.symbolic_clause_support alpha env d)).
Proof.
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat rewrite Forall_app;
    try solve [eauto 10 using symbolic_term_support_canonical_below,
      symbolic_dummy_environment_wf, symbolic_dummy_binders_environment_wf,
      Forall_nil];
    try solve [intuition eauto 10 using symbolic_term_support_canonical_below,
      symbolic_dummy_environment_wf, symbolic_dummy_binders_environment_wf].
Qed.

(** Уровни логических имён в оценённом терме ограничены уровнем исходной
    корректной секвенции, если оценка scoped. ID в образах при этом могут
    быть произвольными. *)
Lemma symbolic_term_support_scoped :
  forall B (t : term B) env old level alpha,
    formula_term_wf old level t -> environment_wf old level env ->
    scoped_instance alpha ->
    Forall (fun v => snd v <= level) (SG.symbolic_term_support alpha env t).
Proof.
  intros B t env old level alpha T E Scope.
  rewrite symbolic_term_support_instantiated.
  assert (Scoped : scoped_term level (subst_logical alpha (apply_bound_env env t))).
  { apply subst_logical_scoped; [exact Scope|].
    exact (proj2 (instantiate_wf t env old level (apply_bound_env env t) T E eq_refl)). }
  apply Forall_forall. intros v V.
  eapply occurs_scoped; [exact Scoped|].
  apply (proj1 (Terms.runtime_support_occurs _ _)). exact V.
Qed.

(** Уровневая часть корректности переносится на поддержки полного
    Rule-синтаксиса и вложенных телескопов для любой scoped-оценки. *)
Theorem symbolic_formula_support_scoped :
  (forall B (g : RF.goal B) env old level alpha,
    RF.goal_wf old level g -> environment_wf old level env ->
    scoped_instance alpha ->
    Forall (fun v => snd v <= level) (SG.symbolic_goal_support alpha env g)) /\
  (forall B (d : RF.clause B) env old level alpha,
    RF.clause_wf old level d -> environment_wf old level env ->
    scoped_instance alpha ->
     Forall (fun v => snd v <= level) (SG.symbolic_clause_support alpha env d)).
Proof.
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat rewrite Forall_app;
    try solve [eauto 10 using symbolic_term_support_scoped,
      symbolic_dummy_environment_wf, symbolic_dummy_binders_environment_wf,
      Forall_nil];
    try solve [intuition eauto 10 using symbolic_term_support_scoped,
      symbolic_dummy_environment_wf, symbolic_dummy_binders_environment_wf].
Qed.

(** Все имена точного списка кванторов [symbolic_derived] допустимы по
    уровню: часть [general] включена в поддержку запроса, а часть [remain]
    включена в предъявленный телескоп. Это включает [filter] и [nodup]
    с реальным доменом matcher. *)
Lemma symbolic_derived_quantified_levels :
  forall B (env : environment B) (q a : RF.goal B) (d : RF.clause B)
    ctx vs matching alpha old level,
    RF.goal_wf old level q -> environment_wf old level env ->
    scoped_instance alpha -> Forall (fun v => snd v <= level) vs ->
    Forall (fun v => snd v <= level)
      (nodup variable_eq_dec
        (RD.list_minus
          (RD.list_minus (SG.symbolic_goal_support alpha env q)
            (SG.symbolic_context_support alpha ctx))
          (RD.list_minus
            (SG.symbolic_goal_support alpha env a ++
             SG.symbolic_clause_support alpha env d) vs) ++
         filter (fun x =>
           match StoreImpl.lookup x matching with None => true | Some _ => false end)
           vs)).
Proof.
  intros B env q a d ctx vs matching alpha old level Q Env Scope Vs.
  pose proof (proj1 symbolic_formula_support_scoped B q env old level alpha
    Q Env Scope) as QLevels.
  apply Forall_forall. intros v V.
  apply nodup_In in V. apply in_app_or in V. destruct V as [General|Remain].
  - apply RD.list_minus_spec in General.
    destruct General as [General _].
    apply RD.list_minus_spec in General. destruct General as [InQ _].
    apply Forall_forall with (x := v) in QLevels; assumption.
  - apply filter_In in Remain. destruct Remain as [InVs _].
    apply Forall_forall with (x := v) in Vs; assumption.
Qed.

(** Допустимые свидетели для точного списка кванторов фактической
    производной подготовленного правила. Уровневые ограничения не
    добавляются как гипотеза к списку: они выводятся из корректности
    исходного запроса, scoped-корректности фактической оценки и уровня
    выделенного телескопа.

    Eigen-имена выбираются на следующем уровне [S level] и свежими
    относительно любого предъявленного конечного списка термов; общая
    граница затем выбирается для всех свидетелей. Эта конструкция ещё не
    доказывает равенство открытых тел или реализуемость продолжения. *)
Theorem symbolic_prepared_actual_quantified_witnesses :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching
    actual (Sactual : store_normalizes (store actual)) rho ys minimum
    (avoid : list runtime_term),
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    RS.state_wf actual ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    scoped_instance rho ->
    let actual_alpha := normal_substitution (store actual) Sactual in
    let xs := nodup variable_eq_dec
      (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support actual_alpha env q)
          (SG.symbolic_context_support actual_alpha ctx))
        (RD.list_minus
          (SG.symbolic_goal_support actual_alpha env a' ++
           SG.symbolic_clause_support actual_alpha env d') vs) ++
       filter (fun x =>
         match StoreImpl.lookup x matching with None => true | Some _ => false end)
         vs) in
    exists base bound ws,
      minimum <= base /\ Forall (ids_below base) avoid /\
      base + length ys <= bound /\
      ws = map (fun x =>
        subst_logical (symbolic_open_eigen_assignment ys base (S level)) (rho x)) xs /\
      length ws = length xs /\ Forall (runtime_term_wf bound (S level)) ws /\
      forall x, In x xs ->
        RuleDerivedWitnesses.quantified_witness_assignment xs ws x =
        subst_logical (symbolic_open_eigen_assignment ys base (S level)) (rho x).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching
    actual Sactual rho ys minimum avoid W AW Canon Same Prep Scope.
  cbn zeta.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  assert (VsLevel : Forall (fun v => snd v <= level) vs).
  { apply Forall_forall. intros v V.
    pose proof (RuleSearchFreshness.prepare_vs_level B level s Sin env q n a d
      vs a' d' matching (snd (RP.allocate_fresh level n s)) ActualPrep v V).
    lia. }
  destruct W as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [WA [WD WK]]].
  assert (ActualScope : scoped_instance (normal_substitution (store actual) Sactual)).
  { apply SubstitutionNormal.normal_substitution_scoped.
    exact (proj2 (proj2 AW)). }
  pose proof (symbolic_derived_quantified_levels B env q a' d' ctx vs matching
    (normal_substitution (store actual) Sactual) (next_id s) level
    QW EW ActualScope VsLevel) as Levels.
  assert (Raised : Forall (fun x => snd x <= S level)
    (nodup variable_eq_dec
      (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support
          (normal_substitution (store actual) Sactual) env q)
          (SG.symbolic_context_support (normal_substitution (store actual) Sactual) ctx))
        (RD.list_minus
          (SG.symbolic_goal_support (normal_substitution (store actual) Sactual) env a' ++
           SG.symbolic_clause_support (normal_substitution (store actual) Sactual) env d')
          vs) ++
       filter (fun x =>
         match StoreImpl.lookup x matching with None => true | Some _ => false end)
         vs))).
  { apply Forall_forall. intros v V.
    apply Forall_forall with (x := v) in Levels; [lia|exact V]. }
  eapply symbolic_quantified_eigen_witnesses_fresh; eauto.
Qed.

(** Параллельное раскрытие фактического [close_many] конкретными
    свидетелями [eigen_open (rho x)] совпадает с применением той же
    композиции к исходному телу на всей его поддержке.

    Для имени тела вне [xs] требуется отсутствие открываемых [ys] в его
    образе [rho x]: такие имена остаются свободными при фактическом
    раскрытии и потому не должны изменяться eigen-открытием. Это условие
    ограничено поддержкой *конкретного* тела, а не всеми переменными и
    не предполагает глобальной конечности или равенства функций.
    [NoDup xs] соответствует [nodup] реальной производной.

    Лемма охватывает полный перевод Rule-формул, включая вложенные правила,
    но пока не выводит условие невмешательства из точных множеств
    обобщения и не сравнивает два различных тела matcher. *)
Theorem symbolic_close_many_eigen_parallel :
  forall xs ys base level B (d : RF.clause B) rho,
    NoDup xs ->
    (forall x, In x (PF.clause_logical_support (RT.translate_clause d)) ->
      ~ In x xs ->
      forall y, In y ys -> ~ In y (term_logical_support (rho x))) ->
    RuleDerivedOpening.pure_open_many
      (map (fun x =>
        subst_logical (symbolic_open_eigen_assignment ys base level) (rho x)) xs)
      (solution_clause rho (RT.translate_clause (RD.close_many xs d))) =
    Some (solution_clause
      (fun x => subst_logical (symbolic_open_eigen_assignment ys base level) (rho x))
      (RT.translate_clause d)).
Proof.
  intros xs ys base level B d rho ND Avoid.
  rewrite DT.close_many_parallel_open; [|exact ND|apply length_map].
  f_equal.
  apply (proj2 RuleDerivedActualWitnesses.solution_formulas_support_agree).
  intros x InBody.
  destruct (in_dec variable_eq_dec x xs) as [InXs|NotXs].
  - now apply symbolic_quantified_assignment_map.
  - symmetry. apply symbolic_open_eigen_avoiding. eauto.
Qed.

(** Та же невмешивающаяся замена для каждого значения зависимого
    лексического окружения: равенство только поточечное и не требует
    функциональной экстенсиональности. *)
Lemma symbolic_eigen_open_environment_avoiding :
  forall B (env : environment B) rho ys base level,
    (forall b y, In y ys ->
      ~ In y (term_logical_support (subst_logical rho (env b)))) ->
    forall b,
      subst_logical (symbolic_open_eigen_assignment ys base level)
        (subst_logical rho (env b)) = subst_logical rho (env b).
Proof.
  intros B env rho ys base level Avoid b.
  apply symbolic_open_eigen_avoiding. intros y Y. now apply Avoid.
Qed.

(** Символическое закрытие раскрывается списком соответствующих eigen-имён
    до прямой подстановки eigen-открытия в тело. Отсутствие повторов
    соответствует [nodup], а порядок [ys] может быть произвольным. *)
Lemma symbolic_close_many_open_own_eigen :
  forall ys base level B (d : RF.clause B),
    NoDup ys ->
    RuleDerivedOpening.pure_open_many
      (map (symbolic_open_eigen_assignment ys base level) ys)
      (solution_clause symbolic_identity
        (RT.translate_clause (RD.close_many ys d))) =
    Some (solution_clause (symbolic_open_eigen_assignment ys base level)
      (RT.translate_clause d)).
Proof.
  intros ys base level B d ND.
  rewrite DT.close_many_parallel_open; [|exact ND|apply length_map].
  f_equal.
  apply (proj2 RuleDerivedActualWitnesses.solution_formulas_support_agree).
  intros x _.
  destruct (in_dec variable_eq_dec x ys) as [InYs|NotYs].
  - now apply symbolic_quantified_assignment_map.
  - symmetry. apply symbolic_open_eigen_outside. exact NotYs.
Qed.

(** Два параллельных раскрытия совпадают при явно сформулированном
    равенстве соответствующих открытых тел. Списки фактических и
    символических кванторов могут иметь различный порядок и длину;
    одинаковости формул до раскрытия не требуется.

    Именно гипотеза [Body] остаётся содержательным обязательством для
    конкретных производных: её необходимо вывести из факторизации,
    точного matcher и происхождения обобщаемых имён. Она не подменяется
    здесь равенством оценок или гипотезой о выводимости. *)
Theorem symbolic_two_close_many_eigen_open_if_body_agrees :
  forall xs ys base level B (actual_body symbolic_body : RF.clause B) rho,
    NoDup xs -> NoDup ys ->
    (forall x, In x (PF.clause_logical_support (RT.translate_clause actual_body)) ->
      ~ In x xs ->
      forall y, In y ys -> ~ In y (term_logical_support (rho x))) ->
    solution_clause
      (fun x => subst_logical (symbolic_open_eigen_assignment ys base level) (rho x))
      (RT.translate_clause actual_body) =
    solution_clause (symbolic_open_eigen_assignment ys base level)
      (RT.translate_clause symbolic_body) ->
    RuleDerivedOpening.pure_open_many
      (map (fun x =>
        subst_logical (symbolic_open_eigen_assignment ys base level) (rho x)) xs)
      (solution_clause rho
        (RT.translate_clause (RD.close_many xs actual_body))) =
    RuleDerivedOpening.pure_open_many
      (map (symbolic_open_eigen_assignment ys base level) ys)
      (solution_clause symbolic_identity
        (RT.translate_clause (RD.close_many ys symbolic_body))).
Proof.
  intros xs ys base level B actual_body symbolic_body rho NX NY Avoid Body.
  rewrite (symbolic_close_many_eigen_parallel xs ys base level B actual_body rho
    NX Avoid).
  rewrite (symbolic_close_many_open_own_eigen ys base level B symbolic_body NY).
  now rewrite Body.
Qed.

(** Ограниченная факторизация согласует тела до обобщения после произвольной
    последующей подстановки [tau]. Корректность требуется только для
    исходного тела; образы [actual], [residual] и [tau] не ограничиваются по
    ID. Равенство проходит через полный перевод Rule-формул и вложенные
    связующие операторы.

    Чтобы применить лемму к точной производной, в качестве [body] следует
    взять заключение после *одного и того же* входного matcher. Корректность
    такого тела должна быть выведена из подготовки отдельно. *)
Lemma symbolic_factored_open_body_agreement :
  forall B (body : RF.clause B) old level symbolic actual residual tau,
    RF.clause_wf old level body ->
    SI.symbolic_factor old symbolic actual residual ->
    solution_clause
      (fun x => subst_logical tau (residual x))
      (RT.translate_clause (RD.sigma_subst_clause actual body)) =
    solution_clause tau
      (RT.translate_clause (RD.sigma_subst_clause symbolic body)).
Proof.
  intros B body old level symbolic actual residual tau WF Factor.
  rewrite !(proj2 Bridge.bridge_translate_sigma_subst).
  rewrite !(proj2 RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
  eapply (proj2 solution_formulas_same_below).
  - apply (proj2 (proj2 RT.translate_wf _ _ _ _)). exact WF.
  - intros x X. rewrite <- subst_logical_compose.
    now rewrite (Factor x X).
Qed.

(** Заключение после точной подстановки входного matcher корректно на
    подготовленной границе. Видимые образы matcher ограничены старой
    границей и уровнем, а отсутствие записи оставляет имя без изменения.
    Домен matcher не заменяется сравнением с тождественной подстановкой. *)
Lemma symbolic_prepared_matching_body_wf :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    RF.clause_wf (next_id (snd (RP.allocate_fresh level n s))) level
      (RD.sigma_subst_clause
        (fun x => match StoreImpl.lookup x matching with
                  | Some t => t | None => LVar x end) d').
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching W Canon
    Same Prep.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  destruct W as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct (RP.prepare_opened_wf B level s Sin env q n a d vs a' d' matching
    (snd (RP.allocate_fresh level n s)) ActualPrep AW DW) as [_ OpenD].
  replace (next_id s + n) with
    (next_id (snd (RP.allocate_fresh level n s))) in OpenD
    by exact (RP.allocate_fresh_next level n s).
  assert (MatchW : RD.store_wf_invariant (next_id s) level matching).
  { eapply RD.prepare_match_store_wf_any; [exact ActualPrep| | |exact QW|exact EW].
    - exact (proj1 SW).
    - exact (proj2 (proj2 SW)). }
  eapply (proj2 RI.sigma_subst_wf); [|exact OpenD].
  intros x X. destruct (StoreImpl.lookup x matching) as [t|] eqn:L.
  - eapply (PureFormulas.runtime_wf_mono t (next_id s)
      (next_id (snd (RP.allocate_fresh level n s))) level level).
    + rewrite RP.allocate_fresh_next. lia.
    + apply Nat.le_refl.
    + exact (MatchW x t L).
  - simpl in X. destruct X as [Bound Level].
    split; [|exact Level]. unfold ids_below. simpl.
    intros i [E|[]]. now subst i.
Qed.

(** Равенство открываемых тел для точного matcher подготовленного правила:
    символический ответ может отличаться от фактического, но ограниченная
    факторизация и корректность совпадающего matcher достаточны после
    произвольного eigen-открытия [tau]. Эта теорема ещё не выводит условие
    невмешательства в свободные имена и логическую реализуемость. *)
Theorem symbolic_prepared_factored_body_agreement :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching
    symbolic actual residual tau,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
      symbolic actual residual ->
    let matched := RD.sigma_subst_clause
      (fun x => match StoreImpl.lookup x matching with
                | Some t => t | None => LVar x end) d' in
    solution_clause (fun x => subst_logical tau (residual x))
      (RT.translate_clause (RD.sigma_subst_clause actual matched)) =
    solution_clause tau
      (RT.translate_clause (RD.sigma_subst_clause symbolic matched)).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching
    symbolic actual residual tau W Canon Same Prep Factor.
  cbn zeta. eapply symbolic_factored_open_body_agreement; [|exact Factor].
  eapply symbolic_prepared_matching_body_wf; eauto.
Qed.

(** Для точных тел подготовленного правила условие совпадения из
    [symbolic_two_close_many_eigen_open_if_body_agrees] выводится из
    ограниченной факторизации и общего matcher. Поэтому два раскрытия
    совпадают при явном оставшемся условии невмешательства eigen-имён в
    образы свободных имён фактического тела.

    Списки [xs] и [ys] здесь могут быть любой длины и порядка без повторов.
    Связать их с точными списками обобщения и вывести невмешательство из
    их поддержек — ещё отдельное обязательство; эта лемма не утверждает
    логической реализуемости или допустимости конкретного продолжения. *)
Theorem symbolic_prepared_two_eigen_open_if_avoiding :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching
    symbolic actual residual xs ys base eigen_level,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
      symbolic actual residual ->
    NoDup xs -> NoDup ys ->
    let matched := RD.sigma_subst_clause
      (fun x => match StoreImpl.lookup x matching with
                | Some t => t | None => LVar x end) d' in
    let actual_body := RD.sigma_subst_clause actual matched in
    let symbolic_body := RD.sigma_subst_clause symbolic matched in
    (forall x, In x (PF.clause_logical_support (RT.translate_clause actual_body)) ->
      ~ In x xs ->
      forall y, In y ys -> ~ In y (term_logical_support (residual x))) ->
    RuleDerivedOpening.pure_open_many
      (map (fun x =>
        subst_logical (symbolic_open_eigen_assignment ys base eigen_level)
          (residual x)) xs)
      (solution_clause residual
        (RT.translate_clause (RD.close_many xs actual_body))) =
    RuleDerivedOpening.pure_open_many
      (map (symbolic_open_eigen_assignment ys base eigen_level) ys)
      (solution_clause symbolic_identity
        (RT.translate_clause (RD.close_many ys symbolic_body))).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching
    symbolic actual residual xs ys base eigen_level W Canon Same Prep Factor
    NX NY. cbn zeta. intros Avoid.
  eapply symbolic_two_close_many_eigen_open_if_body_agrees;
    [exact NX|exact NY|exact Avoid|].
  eapply symbolic_prepared_factored_body_agreement; eauto.
Qed.

(** Имена оставшегося телескопа действительно входят в точный список
    кванторов наряду с обобщением. Поэтому свежесть поддержки запроса
    относительно [vs] не означает непересечения всего списка с [vs]. *)
Lemma symbolic_quantified_contains_remaining :
  forall general vs matching v,
    In v vs -> StoreImpl.lookup v matching = None ->
    In v (nodup variable_eq_dec
      (general ++ filter
        (fun x => match StoreImpl.lookup x matching with
                  | None => true | Some _ => false end) vs)).
Proof.
  intros general vs matching v V Lookup.
  apply nodup_In. apply in_or_app. right. apply filter_In.
  split; [exact V|now rewrite Lookup].
Qed.

(** Множественное ядро невмешательства для части [general]: если имя
    фактического тела происходит из запроса либо захвата, но не
    обобщается фактически, то его образ не содержит символическое
    обобщаемое имя. Для имён [vs] используется поточечная неподвижность
    остатка; для остальных — точные разности поддержки контекста и
    захвата. Никакая глобальная граница образов не предполагается.

    Это ещё не утверждение для всего тела после matcher: его происхождение
    из указанных поддержек и отдельный случай [remain] требуют доказательства. *)
Lemma symbolic_general_image_noninterference :
  forall (images : variable -> list variable) query context capture vs x y,
    (forall v, In v vs -> images v = [v]) ->
    (forall v, In v vs -> ~ In v (flat_map images query)) ->
    In x (query ++ capture) ->
    ~ In x (RD.list_minus (RD.list_minus query context)
      (RD.list_minus capture vs)) ->
    In y (RD.list_minus
      (RD.list_minus (flat_map images query) (flat_map images context))
      (RD.list_minus (flat_map images capture) vs)) ->
    ~ In y (images x).
Proof.
  intros images query context capture vs x y Fixed Fresh Source NotGeneral
    General Image.
  apply RD.list_minus_spec in General.
  destruct General as [General NotCapture].
  apply RD.list_minus_spec in General.
  destruct General as [InQuery NotContext].
  assert (NotVs : ~ In y vs).
  { intro Y. exact (Fresh y Y InQuery). }
  assert (NotImageCapture : ~ In y (flat_map images capture)).
  { intro Y. apply NotCapture. apply RD.list_minus_spec. auto. }
  assert (Outside : ~ In x vs).
  { intro X. rewrite (Fixed x X) in Image. simpl in Image.
    destruct Image as [E|[]]. subst y. contradiction. }
  apply in_app_or in Source. destruct Source as [Q|A].
  - destruct (in_dec variable_eq_dec x context) as [C|C].
    + apply NotContext. apply in_flat_map. exists x. auto.
    + assert (Captured : In x (RD.list_minus capture vs)).
      { destruct (in_dec variable_eq_dec x capture) as [A|A].
         - apply RD.list_minus_spec. auto.
         - exfalso. apply NotGeneral. apply RD.list_minus_spec.
          split.
           + apply RD.list_minus_spec. auto.
           + intro Z. apply RD.list_minus_spec in Z. tauto. }
       apply RD.list_minus_spec in Captured. destruct Captured as [A _].
      apply NotImageCapture. apply in_flat_map. exists x. auto.
  - apply NotImageCapture. apply in_flat_map. exists x. auto.
Qed.

(** Для части [remain] свежесть обеспечивается другим механизмом:
    неподвижное выделенное имя само входит в фактический список
    кванторов, а образы прочих рассматриваемых имён должны избегать
    выделенного frame. Последнее условие сформулировано поточечно для
    рассматриваемого имени и не является глобальной границей ID. *)
Lemma symbolic_remaining_image_noninterference :
  forall (images : variable -> list variable) vs matching xs x y,
    (forall v, In v vs -> images v = [v]) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = None -> In v xs) ->
    (forall v, In v vs -> ~ In x vs -> ~ In v (images x)) ->
    ~ In x xs ->
    In y (filter
      (fun z => match StoreImpl.lookup z matching with
                | None => true | Some _ => false end) vs) ->
    ~ In y (images x).
Proof.
  intros images vs matching xs x y Fixed Included Absent NotXs Y Image.
  apply filter_In in Y. destruct Y as [Y Lookup].
  destruct (StoreImpl.lookup y matching) eqn:Eq; [discriminate|].
  destruct (in_dec variable_eq_dec x vs) as [X|X].
  - rewrite (Fixed x X) in Image. simpl in Image.
    destruct Image as [E|[]]. subst y. apply NotXs.
    now apply Included.
  - exact (Absent y Y X Image).
Qed.

(** Свежесть символической поддержки и точная факторизация на исходной
    границе дают свежесть каждого образа фактически живого имени.
    Имена фактической поддержки и образы остатка могут иметь произвольные
    новые ID: ограничивается только исходный синтаксис и окружение. *)
Lemma symbolic_factored_goal_live_images_absent :
  forall B (g : RF.goal B) env old level symbolic actual residual protected,
    RF.goal_wf old level g -> environment_wf old level env ->
    SI.symbolic_factor old symbolic actual residual ->
    symbolic_support_absent protected
      (SG.symbolic_goal_support symbolic env g) ->
    forall x v, In x (SG.symbolic_goal_support actual env g) ->
      In v protected -> ~ In v (term_logical_support (residual x)).
Proof.
  intros B g env old level symbolic actual residual protected W E Factor
    Fresh x v X V Image.
  apply (Fresh v V).
  rewrite (symbolic_goal_support_bounded_factor B g env old level symbolic
    actual residual W E Factor).
  apply in_flat_map. exists x. auto.
Qed.

(** Ограниченная факторизация переносит отсутствие защищённых имён на
    образы всех фактически живых имён программной формулы. Исходная
    формула и окружение ограничены, но сами образы остатка не ограничены. *)
Lemma symbolic_factored_clause_live_images_absent :
  forall B (d : RF.clause B) env old level symbolic actual residual protected,
    RF.clause_wf old level d -> environment_wf old level env ->
    SI.symbolic_factor old symbolic actual residual ->
    symbolic_support_absent protected
      (SG.symbolic_clause_support symbolic env d) ->
    forall x v, In x (SG.symbolic_clause_support actual env d) ->
      In v protected -> ~ In v (term_logical_support (residual x)).
Proof.
  intros B d env old level symbolic actual residual protected W E Factor
    Fresh x v X V Image.
  apply (Fresh v V).
  rewrite (symbolic_clause_support_bounded_factor B d env old level symbolic
    actual residual W E Factor).
  apply in_flat_map. exists x. auto.
Qed.

(** Аналогичный результат для полного гетерогенного лексического
    контекста, включая поддержки его зависимых окружений. *)
Lemma symbolic_factored_context_live_images_absent :
  forall ctx old level symbolic actual residual protected,
    RF.context_wf old level ctx ->
    SI.symbolic_factor old symbolic actual residual ->
    symbolic_support_absent protected
      (SG.symbolic_context_support symbolic ctx) ->
    forall x v, In x (SG.symbolic_context_support actual ctx) ->
      In v protected -> ~ In v (term_logical_support (residual x)).
Proof.
  intros ctx old level symbolic actual residual protected W Factor
    Fresh x v X V Image.
  apply (Fresh v V).
  rewrite (symbolic_context_support_bounded_factor ctx old level symbolic
    actual residual W Factor).
  apply in_flat_map. exists x. auto.
Qed.

(** Сильный frame сохраняет свежесть всей поддержки лексического
    контекста, не отождествляя зависимые функции окружений. *)
Lemma symbolic_context_support_frame_absent :
  forall ctx protected initial answer,
    symbolic_frame_extension protected initial answer ->
    symbolic_support_absent protected (SG.symbolic_context_support initial ctx) ->
    symbolic_support_absent protected (SG.symbolic_context_support answer ctx).
Proof.
  intros ctx protected initial answer Frame Fresh v V InAnswer.
  unfold SG.symbolic_context_support in *.
  apply in_flat_map in InAnswer. destruct InAnswer as [[B d env] [C S]].
  apply (proj2 symbolic_formula_support_frame_absent B d env protected
    initial answer Frame) with (v := v); [|exact V|exact S].
  intros z Z InClause. apply (Fresh z Z).
  apply in_flat_map. exists (RF.Build_closure B d env). auto.
Qed.

(** Любое живое логическое имя после подстановки в чистую формулу
    происходит из образа одного её исходного логического имени.
    Связанные переменные не включаются в логическую поддержку; взаимная
    индукция проходит под всеми чистыми кванторами и импликациями. *)
Lemma symbolic_pure_solution_support_origin :
  (forall B (g : PF.goal B) sigma x,
    In x (PF.goal_logical_support (solution_goal sigma g)) ->
    exists z, In z (PF.goal_logical_support g) /\
      In x (term_logical_support (sigma z))) /\
  (forall B (d : PF.clause B) sigma x,
    In x (PF.clause_logical_support (solution_clause sigma d)) ->
    exists z, In z (PF.clause_logical_support d) /\
      In x (term_logical_support (sigma z))).
Proof.
  assert (T : forall B (t : term B) sigma x,
    In x (term_logical_support (solution_term sigma t)) ->
    exists z, In z (term_logical_support t) /\
      In x (term_logical_support (sigma z))).
  { intros B t sigma x H.
    destruct (RuleSyntacticReductionAlternative.support_solution_term
      sigma B t x H) as [z [Z I]].
    rewrite Terms.lift_runtime_logical_support in I.
    now exists z. }
  apply PF.formula_mutual_ind; intros; simpl in *;
    try setoid_rewrite in_app_iff;
    repeat rewrite in_app_iff in *;
    firstorder eauto using T, in_or_app.
  all: match goal with
  | H : In ?member (term_logical_support (solution_term ?sigma ?t)) |- _ =>
      destruct (T _ t sigma member H) as [z [Z I]];
      exists z; split; [now auto|exact I]
  end.
Qed.

(** После точного matcher и фактической оценки каждое живое имя тела
    происходит либо из образа исходного имени [d'], для которого запись
    matcher отсутствует, либо из фактической оценки явно записанного
    matcher-терма. Это структурное разложение не предполагает равенства
    состояний и действует под вложенными связующими конструкциями.

    Далее нужно установить, откуда берутся имена в записанном терме
    конкретного matcher, и связать раскрытую формулу [d'] с исходной [d].
    Эти свойства здесь не скрыты в предпосылках и не заявлены доказанными. *)
Lemma symbolic_matched_body_support_origin :
  forall B (d : RF.clause B) matching actual x,
    In x (PF.clause_logical_support
      (RT.translate_clause
        (RD.sigma_subst_clause actual
          (RD.sigma_subst_clause
            (fun z => match StoreImpl.lookup z matching with
                      | Some t => t | None => LVar z end) d)))) ->
    exists z, In z (PF.clause_logical_support (RT.translate_clause d)) /\
      ((StoreImpl.lookup z matching = None /\
        In x (term_logical_support (actual z))) \/
       exists t, StoreImpl.lookup z matching = Some t /\
        In x (term_logical_support (subst_logical actual t))).
Proof.
  intros B d matching actual x H.
  rewrite !(proj2 Bridge.bridge_translate_sigma_subst) in H.
  destruct (proj2 symbolic_pure_solution_support_origin B _ actual x H)
    as [y [Y X]].
  destruct (proj2 symbolic_pure_solution_support_origin B _
    (fun z => match StoreImpl.lookup z matching with
              | Some t => t | None => LVar z end) y Y) as [z [Z Image]].
  exists z. split; [exact Z|].
  destruct (StoreImpl.lookup z matching) as [t|] eqn:E.
  - right. exists t. split; [reflexivity|].
    rewrite symbolic_instance_support_flat_map. apply in_flat_map.
    exists y. auto.
  - left. split; [reflexivity|]. simpl in Image.
    destruct Image as [Eq|[]]. subst y. exact X.
Qed.

(** Несопоставленное выделенное имя не может породить свободное имя тела
    вне фактического списка кванторов: фактический ответ оставляет его
    неподвижным, а точный [remain] включает его в [xs]. *)
Lemma symbolic_unmatched_reserved_body_name_quantified :
  forall general vs matching (actual : variable -> runtime_term) z x,
    In z vs -> StoreImpl.lookup z matching = None ->
    (forall v, In v vs -> actual v = LVar v) ->
    In x (term_logical_support (actual z)) ->
    In x (nodup variable_eq_dec
      (general ++ filter
        (fun v => match StoreImpl.lookup v matching with
                  | None => true | Some _ => false end) vs)).
Proof.
  intros general vs matching actual z x Z Lookup Fixed X.
  rewrite (Fixed z Z) in X. simpl in X.
  destruct X as [E|[]]. subst x.
  now apply symbolic_quantified_contains_remaining.
Qed.

(** Если все имена символической поддержки терма удовлетворяют [L],
    то самому терму соответствует структурный инвариант matcher.
    Связанные переменные не ограничиваются, поэтому окружение может
    добавлять в поддержку лишние имена без нарушения утверждения. *)
Lemma symbolic_match_term_good_from_support :
  forall B (t : term B) env L,
    (forall x, In x (SG.symbolic_term_support symbolic_identity env t) -> L x) ->
    RuleMatchingSyntaxFullInvariant.term_good L (fun _ => True) t.
Proof.
  intros B t. induction t; intros env L Support; simpl in *; auto.
  split; [apply (IHt1 env L)|apply (IHt2 env L)]; intros x X; apply Support;
      apply in_or_app; auto.
Qed.

(** Поддержка полного Rule-синтаксиса ограничивает структурный инвариант
    matcher, включая вложенные кванторы и телескопы. *)
Lemma symbolic_match_formula_good_from_support :
  (forall B (g : RF.goal B) env L,
    (forall x, In x (SG.symbolic_goal_support symbolic_identity env g) -> L x) ->
    RuleMatchingSyntaxFullInvariant.goal_good L (fun _ => True) g) /\
  (forall B (d : RF.clause B) env L,
    (forall x, In x (SG.symbolic_clause_support symbolic_identity env d) -> L x) ->
    RuleMatchingSyntaxFullInvariant.clause_good L (fun _ => True) d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl in *;
    repeat match goal with |- _ /\ _ => split end;
    eauto 8 using symbolic_match_term_good_from_support, in_or_app.
  - apply (H1 (RD.env_binders n env) L). intros x X.
    apply H3. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. now left.
  - apply (H2 env L). intros x X.
    apply H3. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. now right.
Qed.

(** При пустом исходном matcher-хранилище каждое логическое имя в любой
    записанной runtime-подстановке встречается в поддержке закрытой правой
    цели. Сопоставление проходит весь синтаксис, в том числе вложенный
    [GRule]; внутренние связанные переменные не могут попасть в runtime.
    Поддержка берётся после фактического закрытия и нормализации цели,
    а не от нераскрытого запроса. *)
Theorem symbolic_closed_match_range_support :
  forall vs (pattern target : RF.goal Empty_set) matching key t,
    RuleMatchingSyntax.match_goal_full closed_environment RP.empty_binder_eq
      vs pattern target StoreImpl.empty = Some matching ->
    StoreImpl.lookup key matching = Some t ->
    forall x, In x (term_logical_support t) ->
      In x (SG.symbolic_goal_support symbolic_identity closed_environment target).
Proof.
  intros vs pattern target matching key t Run Lookup.
  set (L := fun x =>
    In x (SG.symbolic_goal_support symbolic_identity closed_environment target)).
  assert (Target : RuleMatchingSyntaxFullInvariant.goal_good L
    (fun _ => True) target).
  { apply (proj1 symbolic_match_formula_good_from_support
      Empty_set target closed_environment L). intros x X. exact X. }
  assert (Empty : RuleMatchingSyntaxFullInvariant.store_good L
    (fun _ => True) StoreImpl.empty).
  { intros z u H. rewrite StoreImpl.lookup_empty in H. discriminate. }
  pose proof (RuleMatchingSyntaxFullInvariant.match_closed_goal_good
    vs pattern target StoreImpl.empty matching L (fun _ => True)
    Run Target Empty key t Lookup) as Good.
  clear Run Lookup Target Empty.
  induction t; simpl in *; intros x X; try contradiction.
  - destruct X as [E|[]]. now subst.
  - apply in_app_or in X. destruct Good. destruct X; eauto.
Qed.

(** Специализация к matcher подготовки: диапазон хранит только имена,
    встречающиеся в нормализованном закрытии реального запроса. *)
Corollary symbolic_prepare_match_range_support :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs a' d' matching s' key t,
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', matching, s') ->
    StoreImpl.lookup key matching = Some t ->
    forall x, In x (term_logical_support t) ->
      In x (SG.symbolic_goal_support symbolic_identity closed_environment
        (RP.norm_goal (store s) Sin (RP.close_goal env q))).
Proof.
  intros B level s Sin env q n a d vs a' d' matching s' key t Prep Lookup.
  unfold RP.prepare in Prep.
  destruct (RP.allocate_fresh level n s) as [names state] eqn:Alloc.
  destruct (RP.match_closed_goals (store s) Sin env names
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) names) n a) q)
    as [result|] eqn:Match; try discriminate.
  inversion Prep; subst.
  unfold RP.match_closed_goals in Match.
  eapply symbolic_closed_match_range_support; eauto.
Qed.

(** После произвольной фактической оценки каждое имя образа matcher
    происходит из оценки некоторого имени нормализованной закрытой цели.
    Никакая граница на новые имена оценки не требуется. *)
Corollary symbolic_prepare_evaluated_match_range_support :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs a' d' matching s' key t actual x,
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', matching, s') ->
    StoreImpl.lookup key matching = Some t ->
    In x (term_logical_support (subst_logical actual t)) ->
    exists y,
      In y (SG.symbolic_goal_support symbolic_identity closed_environment
        (RP.norm_goal (store s) Sin (RP.close_goal env q))) /\
      In x (term_logical_support (actual y)).
Proof.
  intros B level s Sin env q n a d vs a' d' matching s' key t actual x
    Prep Lookup X.
  rewrite symbolic_instance_support_flat_map in X.
  apply in_flat_map in X. destruct X as [y [Y X]].
  exists y. split; [|exact X].
  eapply symbolic_prepare_match_range_support; eauto.
Qed.

(** Для имени фактической поддержки запроса, не обобщённого фактически,
    весь символический список кванторов не пересекается с его образом.
    Случаи [general] и [remain] обрабатываются раздельно: первая часть
    использует точную разность захвата, вторая — свежесть образа запроса.
    Списки могут содержать повторы и образы могут иметь произвольные ID. *)
Lemma symbolic_query_live_full_quantifier_noninterference :
  forall (images : variable -> list variable) query context capture vs matching x,
    (forall v, In v vs -> images v = [v]) ->
    (forall v, In v vs -> ~ In v (flat_map images query)) ->
    In x query ->
    ~ In x (nodup variable_eq_dec
      (RD.list_minus (RD.list_minus query context) (RD.list_minus capture vs) ++
       filter (fun z => match StoreImpl.lookup z matching with
                        | None => true | Some _ => false end) vs)) ->
    forall y,
      In y (nodup variable_eq_dec
        (RD.list_minus
          (RD.list_minus (flat_map images query) (flat_map images context))
          (RD.list_minus (flat_map images capture) vs) ++
         filter (fun z => match StoreImpl.lookup z matching with
                          | None => true | Some _ => false end) vs)) ->
      ~ In y (images x).
Proof.
  intros images query context capture vs matching x Fixed Fresh X NotXs y Y.
  apply nodup_In in Y. apply in_app_or in Y. destruct Y as [General|Remain].
  - eapply symbolic_general_image_noninterference; [exact Fixed|exact Fresh| | |exact General].
    + apply in_or_app. now left.
    + intro G. apply NotXs. apply nodup_In. apply in_or_app. now left.
  - apply filter_In in Remain. destruct Remain as [Y _].
    intro Image. apply (Fresh y Y). apply in_flat_map. exists x. auto.
Qed.

(** Раскрытие телескопа свежими логическими именами не создаёт в
    программной формуле иных синтаксических логических имён: всякое имя,
    отсутствовавшее в исходной формуле и в [vs], отсутствует и после
    раскрытия. Это свойство структурной свежести охватывает вложенные
    [GRule] и не считает связанные [BVar] свободными логическими именами.

    Утверждение относится к синтаксической части поддержки. Для полной
    символической поддержки нужно дополнительно проследить значения
    зависимого лексического окружения и действие оценки [theta]. *)
Lemma symbolic_open_telescope_clause_syntactic_fresh :
  forall B n (d : RF.clause (RF.binders n B)) vs x,
    RuleSearchFreshness.clause_fresh [x] d ->
    ~ In x vs ->
    RuleSearchFreshness.clause_fresh [x]
      (RI.open_telescope_clause (Cst 0)
        (map (fun v => LVar v) vs) n d).
Proof.
  intros B n d vs x Fresh NotVs.
  apply RuleSearchFreshnessSupport.open_telescope_clause_fresh.
  - intros z Z Occ. inversion Occ.
  - apply Forall_forall. intros t T.
    apply in_map_iff in T. destruct T as [v [Eq V]]. subst t.
    intros z Z Occ. simpl in Z. destruct Z as [E|[]]. subst z.
    inversion Occ; subst. contradiction.
  - exact Fresh.
Qed.

(** Точное равенство поддержек одного раскрываемого терма: вместо
    синтаксического раскрытия можно читать исходный терм через окружение,
    расширенное вставленным runtime-термом. Оценка и её образы произвольны. *)
Lemma symbolic_open_term_support_environment :
  forall B (env : environment B) (t : term (option B)) witness theta,
    SG.symbolic_term_support theta env
      (RI.rename_open_term (fun x => x) witness t) =
    SG.symbolic_term_support theta (extend_environment witness env) t.
Proof.
  intros B env t witness theta.
  rewrite !symbolic_term_support_instantiated.
  now rewrite Bridge.bridge_instantiate_open_term.
Qed.

(** При раскрытии одного слоя все появившиеся имена после оценки [theta]
    происходят либо из исходного терма с пустым значением нового
    связанного имени, либо из образа вставленного имени. Внешнее
    зависимое окружение сохраняется в обеих частях без ограничений на его
    значения и без ограничения ID образов [theta]. *)
Lemma symbolic_open_term_support_origin :
  forall B (env : environment B) (t : term (option B)) v theta x,
    In x (SG.symbolic_term_support theta env
      (RI.rename_open_term (fun z => z) (LVar v) t)) ->
    In x (SG.symbolic_term_support theta
      (extend_environment (Cst 0) env) t) \/
    In x (term_logical_support (theta v)).
Proof.
  intros B env t v theta x H.
  rewrite symbolic_open_term_support_environment in H.
  induction t as [z|z|b|c|a IHa b IHb]; simpl in *; auto.
  - destruct b as [b|]; simpl in *; auto.
  - apply in_app_or in H. destruct H as [H|H].
    + destruct (IHa H); [left; apply in_or_app; auto|auto].
    + destruct (IHb H); [left; apply in_or_app; auto|auto].
Qed.

(** Если фактическая оценка фиксирует выделенное имя, новый вклад
    раскрываемого терма — ровно это имя, а не произвольный образ оценки. *)
Corollary symbolic_open_term_support_origin_fixed :
  forall B (env : environment B) (t : term (option B)) v theta x,
    theta v = LVar v ->
    In x (SG.symbolic_term_support theta env
      (RI.rename_open_term (fun z => z) (LVar v) t)) ->
    In x (SG.symbolic_term_support theta
      (extend_environment (Cst 0) env) t) \/ x = v.
Proof.
  intros B env t v theta x Fixed H.
  destruct (symbolic_open_term_support_origin B env t v theta x H) as [H0|H0].
  - now left.
  - right. rewrite Fixed in H0. simpl in H0. destruct H0 as [E|[]].
    now symmetry.
Qed.

(** Согласование окружений сохраняется при прохождении любого количества
    собственных связующих имён вложенного правила. Равенство поточечное. *)
Lemma symbolic_open_binders_environment :
  forall n B C (pm : B -> option C) witness
    (env : environment C) (source : environment B),
    (forall b, source b = Bridge.env_of_pmap pm witness env b) ->
    forall b, RD.env_binders n source b =
      Bridge.env_of_pmap (RI.binders_pmap n pm) witness
        (RD.env_binders n env) b.
Proof.
  induction n as [|n IH]; intros B C pm witness env source Same b; simpl in *.
  - apply Same.
  - destruct b as [b|]; simpl.
    + specialize (IH B C pm witness env source Same b).
      unfold Bridge.env_of_pmap in *. simpl in *.
      destruct (RI.binders_pmap n pm b); exact IH.
    + reflexivity.
Qed.

(** Взаимное согласование символических поддержек при частичном раскрытии
    и поточечно соответствующем окружении. Оно охватывает вложенные
    телескопы [GRule], обычные кванторы и произвольную оценку [theta];
    функциональная экстенсиональность не используется. *)
Theorem symbolic_formula_support_rename_open :
  (forall B (g : RF.goal B) C (pm : B -> option C) witness
      (env : environment C) (source : environment B) theta,
    (forall b, source b = Bridge.env_of_pmap pm witness env b) ->
    SG.symbolic_goal_support theta env (RI.rename_open_goal pm witness g) =
    SG.symbolic_goal_support theta source g) /\
  (forall B (d : RF.clause B) C (pm : B -> option C) witness
      (env : environment C) (source : environment B) theta,
    (forall b, source b = Bridge.env_of_pmap pm witness env b) ->
    SG.symbolic_clause_support theta env (RI.rename_open_clause pm witness d) =
    SG.symbolic_clause_support theta source d).
Proof.
  assert (T : forall B C (pm : B -> option C) witness
    (env : environment C) (source : environment B) theta (t : term B),
    (forall b, source b = Bridge.env_of_pmap pm witness env b) ->
    SG.symbolic_term_support theta env (RI.rename_open_term pm witness t) =
    SG.symbolic_term_support theta source t).
  { intros B C pm witness env source theta t Same.
    rewrite !symbolic_term_support_instantiated.
    rewrite Bridge.apply_bound_env_open_term.
    f_equal. f_equal.
    apply apply_bound_env_pointwise. intro b. symmetry. apply Same. }
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros; simpl in *;
    try solve [f_equal; eauto using T];
    try solve [eauto using T].
  - apply H. intros [b|]; simpl.
    + specialize (H0 b). unfold Bridge.env_of_pmap, RI.lift_pmap in *.
      destruct (pm b); exact H0.
    + reflexivity.
  - apply H. intros [b|]; simpl.
    + specialize (H0 b). unfold Bridge.env_of_pmap, RI.lift_pmap in *.
      destruct (pm b); exact H0.
    + reflexivity.
  - rewrite (H C pm witness env source theta H3).
    rewrite (H2 C pm witness env source theta H3).
    rewrite (H0 _ _ _ _ _ theta
      (symbolic_open_binders_environment n B C pm witness env source H3)).
    rewrite (H1 _ _ _ _ _ theta
      (symbolic_open_binders_environment n B C pm witness env source H3)).
    reflexivity.
  - apply H. intros [b|]; simpl.
    + specialize (H0 b). unfold Bridge.env_of_pmap, RI.lift_pmap in *.
      destruct (pm b); exact H0.
    + reflexivity.
Qed.

(** Окружение телескопа строится в том же порядке, что и
    [open_telescope_clause]: внешний слой читает голову списка, затем
    раскрываются остальные слои; при нехватке элементов используется
    точно тот же [dflt]. *)
Fixpoint symbolic_telescope_environment {B} (n : nat)
    (dflt : runtime_term) (ts : list runtime_term) (env : environment B)
    : environment (RF.binders n B) :=
  match n as k return environment (RF.binders k B) with
  | 0 => env
  | S k => extend_environment (hd dflt ts)
      (symbolic_telescope_environment k dflt (tl ts) env)
  end.


(** Раскрытие одного слоя цели или программной формулы точно соответствует
    расширению зависимого окружения; равенство содержит реальные образы
    [theta], а не только имена исходного синтаксиса. *)
Corollary symbolic_support_open_goal :
  forall B (g : RF.goal (option B)) env witness theta,
    SG.symbolic_goal_support theta env (RI.open_goal witness g) =
    SG.symbolic_goal_support theta (extend_environment witness env) g.
Proof.
  intros B g env witness theta. unfold RI.open_goal.
  apply (proj1 symbolic_formula_support_rename_open).
  intros [b|]; reflexivity.
Qed.

(** Программная часть использует то же согласованное окружение. *)
Corollary symbolic_support_open_clause :
  forall B (d : RF.clause (option B)) env witness theta,
    SG.symbolic_clause_support theta env (RI.open_clause witness d) =
    SG.symbolic_clause_support theta (extend_environment witness env) d.
Proof.
  intros B d env witness theta. unfold RI.open_clause.
  apply (proj2 symbolic_formula_support_rename_open).
  intros [b|]; reflexivity.
Qed.

(** Точное согласование поддержки раскрытого телескопа с исходной целью и
    программной формулой при построенном зависимом окружении. *)
Theorem symbolic_support_open_telescope :
  forall n,
  (forall B (g : RF.goal (RF.binders n B)) env dflt ts theta,
    SG.symbolic_goal_support theta env
      (RI.open_telescope_goal dflt ts n g) =
    SG.symbolic_goal_support theta
      (symbolic_telescope_environment n dflt ts env) g) /\
  (forall B (d : RF.clause (RF.binders n B)) env dflt ts theta,
    SG.symbolic_clause_support theta env
      (RI.open_telescope_clause dflt ts n d) =
    SG.symbolic_clause_support theta
      (symbolic_telescope_environment n dflt ts env) d).
Proof.
  unfold RI.open_telescope_goal, RI.open_telescope_clause.
  induction n as [|n [IHg IHd]]; split; intros; simpl.
  - reflexivity.
  - reflexivity.
  - rewrite IHg. apply symbolic_support_open_goal.
  - rewrite IHd. apply symbolic_support_open_clause.
Qed.

(** Включение для одного имени сохраняется при добавлении любого числа
    локальных связующих имён: их фиктивное значение не содержит имён. *)
Lemma symbolic_environment_support_binders_inclusion :
  forall n B theta (env base : environment B) x,
    (forall b, In x (term_logical_support (subst_logical theta (env b))) ->
      In x (term_logical_support (subst_logical theta (base b)))) ->
    forall b, In x (term_logical_support
      (subst_logical theta (RD.env_binders n env b))) ->
      In x (term_logical_support
        (subst_logical theta (RD.env_binders n base b))).
Proof.
  induction n as [|n IH]; intros B theta env base x H b X; simpl in *.
  - eauto.
  - destruct b as [b|]; simpl in *; [eapply IH; eauto|contradiction].
Qed.

(** При неподвижных выделенных именах окружение раскрытого телескопа
    совпадает по поддержке вне [vs] с окружением исходного телескопа,
    заменяющим его локальные имена на [Cst 0]. Это поточечное свойство;
    внешнее окружение и оценка могут содержать произвольные ID. *)
Lemma symbolic_telescope_environment_fixed_support :
  forall n B (env : environment B) vs theta x,
    (forall v, In v vs -> theta v = LVar v) ->
    ~ In x vs ->
    forall b,
      In x (term_logical_support
        (subst_logical theta (symbolic_telescope_environment n (Cst 0)
          (map (fun v => LVar v) vs) env b))) ->
      In x (term_logical_support (subst_logical theta (RD.env_binders n env b))).
Proof.
  induction n as [|n IH]; intros B env vs theta x Fixed Outside b X; simpl in *.
  - exact X.
  - destruct vs as [|v vs].
    + destruct b as [b|]; simpl in *.
      * exact (IH B env [] theta x Fixed Outside b X).
      * contradiction.
    + destruct b as [b|].
      * simpl in *. eapply (IH B env vs theta x); [| |exact X].
        -- intros z Z. apply Fixed. now right.
        -- intro Z. apply Outside. now right.
      * simpl in X. rewrite (Fixed v (or_introl eq_refl)) in X.
        simpl in X. destruct X as [E|[]]. subst x.
        exfalso. apply Outside. now left.
Qed.

(** Поточечное включение поддержек значений окружения для одного имени
    сохраняется при обходе всего Rule-синтаксиса. *)
Theorem symbolic_formula_environment_support_inclusion :
  (forall B (g : RF.goal B) theta (env base : environment B) x,
    (forall b, In x (term_logical_support (subst_logical theta (env b))) ->
      In x (term_logical_support (subst_logical theta (base b)))) ->
    In x (SG.symbolic_goal_support theta env g) ->
    In x (SG.symbolic_goal_support theta base g)) /\
  (forall B (d : RF.clause B) theta (env base : environment B) x,
    (forall b, In x (term_logical_support (subst_logical theta (env b))) ->
      In x (term_logical_support (subst_logical theta (base b)))) ->
    In x (SG.symbolic_clause_support theta env d) ->
    In x (SG.symbolic_clause_support theta base d)).
Proof.
  assert (T : forall B (t : term B) theta (env base : environment B) x,
    (forall b, In x (term_logical_support (subst_logical theta (env b))) ->
      In x (term_logical_support (subst_logical theta (base b)))) ->
    In x (SG.symbolic_term_support theta env t) ->
    In x (SG.symbolic_term_support theta base t)).
  { unfold SG.symbolic_term_support, RuleSupport.term_support_by.
    intros B t. induction t; intros theta env base x H X; simpl in *; auto.
    apply in_app_or in X. apply in_or_app. destruct X; eauto. }
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros; simpl in *;
    repeat match goal with
    | J : In _ (_ ++ _) |- _ => apply in_app_or in J; destruct J
    end;
    try solve [eauto 4 using T, in_or_app].
  - eapply H; [|exact H1]. intros [b|] Z; simpl in *; eauto.
  - eapply H; [|exact H1]. intros [b|] Z; simpl in *; eauto.
  - apply in_or_app. right. apply in_or_app. left.
    eapply H0; [|exact H4].
    eapply symbolic_environment_support_binders_inclusion; exact H3.
  - apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. left. eapply H1; [|exact H4].
    eapply symbolic_environment_support_binders_inclusion; exact H3.
  - apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. right. eapply H2; eauto.
  - eapply H; [|exact H1]. intros [b|] Z; simpl in *; eauto.
Qed.

(** Полная поддержка раскрытой цели вне выделенного списка содержится в
    поддержке исходной цели с фиктивным окружением её телескопа.
    Выделенные имена должны быть неподвижны только поточечно; никакая
    граница на остальные образы оценки не предполагается. *)
Theorem symbolic_open_telescope_goal_support_fixed :
  forall n B (g : RF.goal (RF.binders n B)) (env : environment B) vs theta x,
    (forall v, In v vs -> theta v = LVar v) ->
    In x (SG.symbolic_goal_support theta env
      (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs) n g)) ->
    In x (SG.symbolic_goal_support theta (RD.env_binders n env) g) \/ In x vs.
Proof.
  intros n B g env vs theta x Fixed X.
  destruct (in_dec variable_eq_dec x vs) as [V|V]; [now right|].
  left. rewrite (proj1 (symbolic_support_open_telescope n)) in X.
  eapply (proj1 symbolic_formula_environment_support_inclusion); [|exact X].
  eapply symbolic_telescope_environment_fixed_support; eauto.
Qed.

(** То же включение для программной формулы: оно учитывает все значения
    зависимого окружения и все компоненты вложенных правил. *)
Theorem symbolic_open_telescope_clause_support_fixed :
  forall n B (d : RF.clause (RF.binders n B)) (env : environment B) vs theta x,
    (forall v, In v vs -> theta v = LVar v) ->
    In x (SG.symbolic_clause_support theta env
      (RI.open_telescope_clause (Cst 0) (map (fun v => LVar v) vs) n d)) ->
    In x (SG.symbolic_clause_support theta (RD.env_binders n env) d) \/ In x vs.
Proof.
  intros n B d env vs theta x Fixed X.
  destruct (in_dec variable_eq_dec x vs) as [V|V]; [now right|].
  left. rewrite (proj2 (symbolic_support_open_telescope n)) in X.
  eapply (proj2 symbolic_formula_environment_support_inclusion); [|exact X].
  eapply symbolic_telescope_environment_fixed_support; eauto.
Qed.

(** Применение структурного включения к точному заключению, возвращённому
    [prepare]. Предпосылка неподвижности выделенных имён выполняется для
    фактического ответа framed-запроса по
    [framed_rule_query_actual_shared_frame]. *)
Corollary symbolic_prepare_opened_clause_support_fixed :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs a' d' matching s' theta x,
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', matching, s') ->
    (forall v, In v vs -> theta v = LVar v) ->
    In x (SG.symbolic_clause_support theta env d') ->
    In x (SG.symbolic_clause_support theta (RD.env_binders n env) d) \/ In x vs.
Proof.
  intros B level s Sin env q n a d vs a' d' matching s' theta x Prep Fixed X.
  unfold RP.prepare in Prep.
  destruct (RP.allocate_fresh level n s) as [names state] eqn:Alloc.
  destruct (RP.match_closed_goals (store s) Sin env names
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) names) n a) q)
    as [result|] eqn:Match; try discriminate.
  inversion Prep; subst.
  eapply symbolic_open_telescope_clause_support_fixed; eauto.
Qed.

(** Нормализация исходного терма не меняет его символическую поддержку в
    любой модели входного store. Лексическое окружение не нормализуется и
    остаётся произвольным; образы модели не ограничиваются по ID. *)
Lemma symbolic_term_support_norm_model :
  forall B (t : term B) env s (Sin : store_normalizes s) alpha,
    store_model alpha s ->
    SG.symbolic_term_support alpha env (RP.norm_term s Sin t) =
    SG.symbolic_term_support alpha env t.
Proof.
  unfold RP.norm_term.
  intros B t. induction t as [x|x|b|c|a IHa d IHd];
    intros env s Sin alpha Model; simpl; try reflexivity.
  - rewrite symbolic_term_support_instantiated, apply_bound_env_lift_runtime.
    change (term_logical_support
      (subst_logical alpha (normal_substitution s Sin x)) =
      term_logical_support (alpha x)).
    f_equal.
    symmetry.
    exact (normal_instance s (LVar x) (normal_substitution s Sin x) alpha
      (normal_form_correct s Sin (LVar x)) Model).
  - unfold SG.symbolic_term_support, RuleSupport.term_support_by in *.
    simpl. now rewrite IHa, IHd.
Qed.

(** Модель входного store поглощает нормализацию во всех поддержках
    Rule-формул, включая зависимые окружения и вложенные телескопы.
    Это равенство списков, сохраняющее порядок и кратности. *)
Theorem symbolic_formula_support_norm_model :
  (forall B (g : RF.goal B) env s (Sin : store_normalizes s) alpha,
    store_model alpha s ->
    SG.symbolic_goal_support alpha env (RP.norm_goal s Sin g) =
    SG.symbolic_goal_support alpha env g) /\
  (forall B (d : RF.clause B) env s (Sin : store_normalizes s) alpha,
    store_model alpha s ->
    SG.symbolic_clause_support alpha env (RP.norm_clause s Sin d) =
    SG.symbolic_clause_support alpha env d).
Proof.
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support,
    RP.norm_goal, RP.norm_clause.
  apply RF.formula_mutual_ind; intros; simpl;
    try solve [f_equal; eauto using symbolic_term_support_norm_model];
    try solve [eauto using symbolic_term_support_norm_model].
  now rewrite H, H0, H1, H2 by assumption.
Qed.

(** Каноническая оценка любого наблюдаемого ответа подготовленного
    запроса моделирует исходный store: allocator его не меняет, а
    исполнение сохраняет видимые записи. Это не предполагает равенства
    входного и выходного состояний. *)
Lemma symbolic_prepared_query_answer_models_input :
  forall B level ctx (env : environment B) q n s tr actual
    (Sactual : store_normalizes (store actual)),
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) tr ->
    in_stream (RS.RAnswer actual) tr ->
    store_model (normal_substitution (store actual) Sactual) (store s).
Proof.
  intros B level ctx env q n s tr actual Sactual Exec Answer.
  assert (Ext : lookup_extends (store s) (store actual)).
  { eapply RuleReductionSyntacticStreamBridge.stream_answer_store_extends;
      [|exact Exec|exact Answer].
    simpl. rewrite RP.allocate_fresh_store.
    intros x t H. exact H. }
  eapply store_model_restrict; [exact Ext|].
  apply normal_substitution_is_model.
Qed.

(** Для реального ответа подготовленного запроса нормализация входного
    store поглощается на поддержке любой цели, в том числе закрытой цели,
    служащей правой стороной matcher. *)
Corollary symbolic_prepared_answer_norm_support :
  forall B level ctx (env : environment B) q n s tr actual
    (Sin : store_normalizes (store s))
    (Sactual : store_normalizes (store actual))
    C (target : RF.goal C) (target_env : environment C),
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) tr ->
    in_stream (RS.RAnswer actual) tr ->
    SG.symbolic_goal_support (normal_substitution (store actual) Sactual)
      target_env (RP.norm_goal (store s) Sin target) =
    SG.symbolic_goal_support (normal_substitution (store actual) Sactual)
      target_env target.
Proof.
  intros B level ctx env q n s tr actual Sin Sactual C target target_env
    Exec Answer.
  apply (proj1 symbolic_formula_support_norm_model).
  eapply symbolic_prepared_query_answer_models_input; eauto.
Qed.

(** Каждый живой лист оценённого образа matcher входит в поддержку
    закрытого исходного запроса под канонической оценкой фактического
    ответа. Нормализация, использованная при самом сопоставлении,
    поглощается моделью исходного store; границы на образы ответа нет.

    Перенос этой закрытой поддержки обратно к запросу с исходным
    зависимым окружением здесь ещё не утверждается. *)
Theorem symbolic_prepared_answer_match_live_closed_query :
  forall B level ctx (env : environment B) q n s tr actual
    (Sin : store_normalizes (store s))
    (Sactual : store_normalizes (store actual))
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' matching s' key t x,
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', matching, s') ->
    StoreImpl.lookup key matching = Some t ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) tr ->
    in_stream (RS.RAnswer actual) tr ->
    In x (term_logical_support
      (subst_logical (normal_substitution (store actual) Sactual) t)) ->
    In x (SG.symbolic_goal_support (normal_substitution (store actual) Sactual)
      closed_environment (RP.close_goal env q)).
Proof.
  intros B level ctx env q n s tr actual Sin Sactual a d vs a' d' matching s'
    key t x Prep Lookup Exec Answer X.
  destruct (symbolic_prepare_evaluated_match_range_support B level s Sin env q
    n a d vs a' d' matching s' key t
    (normal_substitution (store actual) Sactual) x Prep Lookup X)
    as [y [Y Image]].
  assert (InNorm :
    In x (SG.symbolic_goal_support (normal_substitution (store actual) Sactual)
      closed_environment (RP.norm_goal (store s) Sin (RP.close_goal env q)))).
  { change (In x (SG.symbolic_goal_support
      (fun z => subst_logical (normal_substitution (store actual) Sactual)
        (symbolic_identity z)) closed_environment
      (RP.norm_goal (store s) Sin (RP.close_goal env q)))).
    rewrite (proj1 symbolic_formula_support_compose).
    apply in_flat_map. exists y. auto. }
  rewrite (symbolic_prepared_answer_norm_support B level ctx env q n s tr
    actual Sin Sactual Empty_set (RP.close_goal env q) closed_environment
    Exec Answer) in InNorm.
  exact InNorm.
Qed.

(** Подстановка связанных имён согласуется с фиктивными окружениями под
    телескопом вложенного правила; равенство окружений поточечное. *)
Lemma symbolic_subst_binders_environment :
  forall n B C (f : B -> term C) (env : environment C)
    (source : environment B),
    (forall b, source b = apply_bound_env env (f b)) ->
    forall b, RD.env_binders n source b =
      apply_bound_env (RD.env_binders n env) (RP.binders_term_env n f b).
Proof.
  induction n as [|n IH]; intros B C f env source Same b; simpl in *.
  - apply Same.
  - change (extend_environment (Cst 0) (RD.env_binders n source) b =
      apply_bound_env (extend_environment (Cst 0) (RD.env_binders n env))
        (RP.lift_term_env (RP.binders_term_env n f) b)).
    rewrite DE.full_env_lift_instantiate.
    destruct b as [b|]; simpl; [apply IH; exact Same|reflexivity].
Qed.

(** Символические поддержки полного синтаксиса сохраняются при подстановке
    связанных имён, если исходное окружение поточечно получается
    инстанцированием их образов. Новые внутренние связующие имена
    остаются связанными; зависимые окружения не отождествляются как функции. *)
Theorem symbolic_formula_support_subst_binders :
  (forall B (g : RF.goal B) C (f : B -> term C)
      (env : environment C) (source : environment B) theta,
    (forall b, source b = apply_bound_env env (f b)) ->
    SG.symbolic_goal_support theta env (RP.subst_binders_goal f g) =
    SG.symbolic_goal_support theta source g) /\
  (forall B (d : RF.clause B) C (f : B -> term C)
      (env : environment C) (source : environment B) theta,
    (forall b, source b = apply_bound_env env (f b)) ->
    SG.symbolic_clause_support theta env (RP.subst_binders_clause f d) =
    SG.symbolic_clause_support theta source d).
Proof.
  assert (T : forall B C (f : B -> term C) (env : environment C)
      (source : environment B) theta (t : term B),
    (forall b, source b = apply_bound_env env (f b)) ->
    SG.symbolic_term_support theta env (RP.subst_binders_term f t) =
    SG.symbolic_term_support theta source t).
  { intros B C f env source theta t Same.
    rewrite !symbolic_term_support_instantiated.
    rewrite DE.full_env_instantiate_term.
    f_equal. f_equal. apply apply_bound_env_pointwise.
    intro b. symmetry. apply Same. }
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros; simpl in *;
    try solve [f_equal; eauto using T];
    try solve [eauto using T].
  - apply H. intros [b|]; simpl.
    + change (source b = apply_bound_env (extend_environment (Cst 0) env)
        (RP.lift_term_env f (Some b))).
      rewrite DE.full_env_lift_instantiate. simpl. apply H0.
    + reflexivity.
  - apply H. intros [b|]; simpl.
    + change (source b = apply_bound_env (extend_environment (Cst 0) env)
        (RP.lift_term_env f (Some b))).
      rewrite DE.full_env_lift_instantiate. simpl. apply H0.
    + reflexivity.
  - rewrite (H C f env source theta H3).
    rewrite (H2 C f env source theta H3).
    rewrite (H0 _ _ _ _ theta
      (symbolic_subst_binders_environment n B C f env source H3)).
    rewrite (H1 _ _ _ _ theta
      (symbolic_subst_binders_environment n B C f env source H3)).
    reflexivity.
  - apply H. intros [b|]; simpl.
    + change (source b = apply_bound_env (extend_environment (Cst 0) env)
        (RP.lift_term_env f (Some b))).
      rewrite DE.full_env_lift_instantiate. simpl. apply H0.
    + reflexivity.
Qed.

(** Закрытие запроса с сохранением поддержки для произвольной оценки:
    значения внешних связанных имён учитываются через [env], внутренние
    имена остаются связанными. *)
Theorem symbolic_closed_query_support :
  forall B (q : RF.goal B) (env : environment B) theta,
    SG.symbolic_goal_support theta closed_environment (RP.close_goal env q) =
    SG.symbolic_goal_support theta env q.
Proof.
  intros B q env theta. unfold RP.close_goal.
  apply (proj1 symbolic_formula_support_subst_binders).
  intros b. symmetry. apply RP.instantiate_closed_env.
Qed.

(** Все имена оценённого образа точного matcher принадлежат поддержке
    фактического ответа на исходный запрос в его исходном окружении.
    Нормализация входа и закрытие окружения устранены доказанными мостами. *)
Corollary symbolic_prepared_answer_match_live_query :
  forall B level ctx (env : environment B) q n s tr actual
    (Sin : store_normalizes (store s))
    (Sactual : store_normalizes (store actual))
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' matching s' key t x,
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', matching, s') ->
    StoreImpl.lookup key matching = Some t ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) tr ->
    in_stream (RS.RAnswer actual) tr ->
    In x (term_logical_support
      (subst_logical (normal_substitution (store actual) Sactual) t)) ->
    In x (SG.symbolic_goal_support (normal_substitution (store actual) Sactual)
      env q).
Proof.
  intros B level ctx env q n s tr actual Sin Sactual a d vs a' d' matching s'
    key t x Prep Lookup Exec Answer X.
  rewrite <- symbolic_closed_query_support.
  eapply symbolic_prepared_answer_match_live_closed_query; eauto.
Qed.

(** Свободные логические имена переведённой и оценённой формулы входят в
    её символическую поддержку в любом лексическом окружении. Окружение
    может добавлять новые имена, поэтому утверждается включение, а не
    равенство. Охрана и телескоп вложенного [GRule] не теряют источников
    имён и не смешивают логические и связанные переменные. *)
Theorem symbolic_translation_solution_support_inclusion :
  (forall B (g : RF.goal B) theta env x,
    In x (PF.goal_logical_support (solution_goal theta (RT.translate_goal g))) ->
    In x (SG.symbolic_goal_support theta env g)) /\
  (forall B (d : RF.clause B) theta env x,
    In x (PF.clause_logical_support (solution_clause theta (RT.translate_clause d))) ->
    In x (SG.symbolic_clause_support theta env d)).
Proof.
  assert (T : forall B (t : term B) theta env x,
    In x (term_logical_support (solution_term theta t)) ->
    In x (SG.symbolic_term_support theta env t)).
  { unfold SG.symbolic_term_support, RuleSupport.term_support_by.
    intros B t. induction t; intros theta env x X; simpl in *.
    - now rewrite Terms.lift_runtime_logical_support in X.
    - contradiction.
    - contradiction.
    - contradiction.
     - apply in_app_or in X. apply in_or_app. destruct X; eauto. }
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros; simpl in *;
    repeat match goal with
    | J : In _ (_ ++ _) |- _ => apply in_app_or in J; destruct J
    end;
    try solve [eauto 5 using T, in_or_app].
  unfold RT.law in *.
  rewrite Bridge.bridge_solution_guard_close,
    Bridge.bridge_solution_pure_guard in H3.
  apply RuleDerivedGeneralization.guard_close_logical_support in H3.
  apply RuleDerivedGeneralization.pure_guard_logical_support in H3.
  destruct H3 as [Premise|Conclusion].
  - apply in_or_app. right. apply in_or_app. left.
    eapply H0. exact Premise.
  - apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. left. eapply H1. exact Conclusion.
  - apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. right. eapply H2. exact H3.
Qed.

(** Любой лист образа исходного свободного имени действительно входит в
    поддержку чистой формулы после одновременной подстановки. *)
Lemma symbolic_pure_solution_support_image :
  (forall B (g : PF.goal B) theta z x,
    In z (PF.goal_logical_support g) ->
    In x (term_logical_support (theta z)) ->
    In x (PF.goal_logical_support (solution_goal theta g))) /\
  (forall B (d : PF.clause B) theta z x,
    In z (PF.clause_logical_support d) ->
    In x (term_logical_support (theta z)) ->
    In x (PF.clause_logical_support (solution_clause theta d))).
Proof.
  assert (T : forall B (t : term B) theta z x,
    In z (term_logical_support t) ->
    In x (term_logical_support (theta z)) ->
    In x (term_logical_support (solution_term theta t))).
  { intros B t. induction t; intros theta z x Z X; simpl in *.
    - destruct Z as [E|[]]. subst. now rewrite Terms.lift_runtime_logical_support.
    - contradiction.
    - contradiction.
    - contradiction.
    - apply in_app_or in Z. apply in_or_app. destruct Z; eauto. }
  apply PF.formula_mutual_ind; intros; simpl in *;
    repeat match goal with
    | J : In _ (_ ++ _) |- _ => apply in_app_or in J; destruct J
    end;
    try solve [eauto 5 using T, in_or_app].
Qed.

(** Если имя исходного раскрытого заключения не заменено matcher, то любой
    лист его фактического образа принадлежит полной символической
    поддержке раскрытого заключения с реальным зависимым окружением. *)
Lemma symbolic_unmatched_body_live_in_opened_support :
  forall B (d : RF.clause B) env alpha z x,
    In z (PF.clause_logical_support (RT.translate_clause d)) ->
    In x (term_logical_support (alpha z)) ->
    In x (SG.symbolic_clause_support alpha env d).
Proof.
  intros B d env alpha z x Z X.
  apply (proj2 symbolic_translation_solution_support_inclusion B d alpha env).
  eapply (proj2 symbolic_pure_solution_support_image); eauto.
Qed.

(** Все символические eigen-свидетели выбранного диапазона допустимы на
    уровне раскрытия и под общей границей. Порядок [ys] произволен;
    отсутствие повторов для этой оценки корректности не требуется. *)
Lemma symbolic_open_eigen_assignment_list_wf :
  forall ys base level bound,
    base + length ys <= bound ->
    Forall (runtime_term_wf bound level)
      (map (symbolic_open_eigen_assignment ys base level) ys).
Proof.
  intros ys base level bound Bound.
  apply Forall_forall. intros t T.
  apply in_map_iff in T. destruct T as [v [E V]]. subst t.
  unfold symbolic_open_eigen_assignment.
  destruct (Utils.reverse_index variable_eq_dec ys v) as [i|] eqn:Index.
  - split.
    + unfold ids_below. simpl. intros j [E|[]]. subst j.
       pose proof (Utils.reverse_index_bound variable_eq_dec ys v i Index).
       lia.
    + simpl. lia.
  - exfalso. apply (Utils.reverse_index_spec variable_eq_dec) in V.
    destruct V as [i I]. rewrite Index in I. discriminate.
Qed.


(** Факторизация на большей границе сохраняется на меньшей, причём условие
    учитывает все уровни логических имён. *)
Lemma symbolic_factor_weaken :
  forall old new target alpha beta,
    old <= new -> SI.symbolic_factor new target alpha beta ->
    SI.symbolic_factor old target alpha beta.
Proof.
  intros old new target alpha beta Bound Factor x X.
  apply Factor. lia.
Qed.


(** Цель факторизации можно заменить поточечно совпадающей ниже границы
    оценкой; равенство функций не требуется. *)
Lemma symbolic_factor_target_same :
  forall old left right alpha beta,
    same_below old left right -> SI.symbolic_factor old right alpha beta ->
    SI.symbolic_factor old left alpha beta.
Proof.
  intros old left right alpha beta Same Factor x X.
  rewrite (Same x X). now apply Factor.
Qed.


(** Если фактическая производная реализует символическую, один и тот же
    чистый вывод продолжения переносится на фактический контекст. Старый
    контекст, окружение и цель переносятся по поточечному совпадению одной
    остаточной оценки ниже исходной границы; два новых замыкания
    сравниваются логически, а не синтаксически. *)
Theorem symbolic_derived_realizable_continuation :
  forall B (ctx : RF.context) (env : environment B) (k : RF.goal B)
    old level bound target residual (symbolic actual : RF.closure),
    RF.context_wf old level ctx -> environment_wf old level env ->
    RF.goal_wf old level k -> same_below old target residual ->
    closure_wf bound level
      (solution_closure residual (Sound.translate_closure actual)) ->
    clause_realizable_below
      (solution_closure target (Sound.translate_closure symbolic))
      (solution_closure residual (Sound.translate_closure actual) ::
        solution_context residual (Sound.translate_context ctx)) ->
    uniform bound level
      (solution_context target (Sound.translate_context (symbolic :: ctx))) B
      (solution_environment target env)
      (solution_goal target (RT.translate_goal k)) ->
    uniform bound level
      (solution_context residual (Sound.translate_context (actual :: ctx))) B
      (solution_environment residual env)
      (solution_goal residual (RT.translate_goal k)).
Proof.
  intros B ctx env k old level bound target residual symbolic actual
    CW EW KW Same ActualWF Real U.
  assert (KW' : goal_wf old level (RT.translate_goal k)).
  { apply (proj2 (proj1 RT.translate_wf _ _ _ _)). exact KW. }
  pose proof (proj1 solution_formulas_same_below _ (RT.translate_goal k)
    old level target residual KW' Same) as GoalEq.
  pose proof (solution_context_same_below (Sound.translate_context ctx)
    old level target residual (Sound.translate_context_wf old level ctx CW) Same)
    as BaseRel.
  set (sym := solution_closure target (Sound.translate_closure symbolic)) in *.
  set (act := solution_closure residual (Sound.translate_closure actual)) in *.
  assert (Transport : uniform bound level
    (sym :: solution_context residual (Sound.translate_context ctx)) B
    (solution_environment residual env)
    (solution_goal residual (RT.translate_goal k))).
  { rewrite <- GoalEq.
    eapply (proj1 lifting_uniform_pointwise_mutual).
    - change (uniform bound level
        (sym :: solution_context target (Sound.translate_context ctx)) B
        (solution_environment target env)
        (solution_goal target (RT.translate_goal k))) in U.
      exact U.
    - destruct BaseRel as [Forward Backward]. split.
      + intros c [E|In].
        * subst c. exists sym. split; [now left|].
          destruct sym as [T d e]. constructor. reflexivity.
        * destruct (Forward c In) as [c' [In' Rel]].
          exists c'. split; [now right|exact Rel].
      + intros c [E|In].
        * subst c. exists sym. split; [now left|].
          destruct sym as [T d e]. constructor. reflexivity.
        * destruct (Backward c In) as [c' [In' Rel]].
          exists c'. split; [now right|exact Rel].
    - intros x. eapply solution_environment_same_below; eauto. }
  change (uniform bound level
    (act :: solution_context residual (Sound.translate_context ctx)) B
    (solution_environment residual env)
    (solution_goal residual (RT.translate_goal k))).
  eapply uniform_context_replace_realizable; eauto.
Qed.


(** Условный центральный переход после фактического ответа запроса:
    логическая реализуемость символической производной фактической
    предъявляется явно и не включается в [matching_well_formed].
    При этом сохраняются и чистый вывод продолжения, и исходное условие
    допустимости matching для фактического возобновлённого листа.

    Остаток должен моделировать фактический store и совпадать с целевой
    оценкой на старой границе; такой остаток строит
    [symbolic_rule_query_residual_compose]. Получить приведённую здесь
    реализуемость для произвольных производных ещё требуется отдельно. *)
Theorem symbolic_rule_actual_continuation_if_realizable :
  forall B ctx (env : environment B) level (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (Sin : store_normalizes (store s)) initial vs a' d' matching
    symbolic_answer target actual (Sactual : store_normalizes (store actual))
    residual bound qt,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    RuleSearchCompletenessMatchingEligibility.matching_well_formed (RS.RLeaf ctx env level (RF.GRule q n a d k) s) ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) qt ->
    in_stream (RS.RAnswer actual) qt ->
    scoped_instance residual -> store_model residual (store actual) ->
    same_below (next_id s) target residual ->
    let sym :=
      {| RF.closure_binders := B;
         RF.closure_clause := SG.symbolic_derived symbolic_answer
           (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
         RF.closure_env := env |} in
    let act :=
      {| RF.closure_binders := B;
         RF.closure_clause := SG.symbolic_derived
           (normal_substitution (store actual) Sactual)
           (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
         RF.closure_env := env |} in
    closure_wf bound level
      (solution_closure residual (Sound.translate_closure act)) ->
    clause_realizable_below
      (solution_closure target (Sound.translate_closure sym))
      (solution_closure residual (Sound.translate_closure act) ::
        solution_context residual (Sound.translate_context ctx)) ->
    uniform bound level
      (solution_context target (Sound.translate_context (sym :: ctx))) B
      (solution_environment target env)
      (solution_goal target (RT.translate_goal k)) ->
    RuleSearchCompletenessMatchingEligibility.matching_well_formed (RS.RLeaf (act :: ctx) env level k actual) /\
    uniform bound level
      (solution_context residual (Sound.translate_context (act :: ctx))) B
      (solution_environment residual env)
      (solution_goal residual (RT.translate_goal k)).
Proof.
  intros B ctx env level q n a d k s Sin initial vs a' d' matching
    symbolic_answer target actual Sactual residual bound qt W Good Canon
    SameInitial SymbolicPrep QueryExec QueryIn ResidualScope ResidualModel
    SameTarget. cbn zeta. intros ActualWF Real U.
  set (prepared := snd (RP.allocate_fresh level n s)) in *.
  set (rc := Sched.prepared_rule_continuation B ctx env level q a' d'
    vs matching k).
  assert (Prep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, prepared)).
  { unfold prepared. eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact SameInitial|exact SymbolicPrep]. }
  assert (Enter : RS.step (RS.RLeaf ctx env level (RF.GRule q n a d k) s)
    RS.RTick (RS.RRunning (RS.RPrepare ctx env level q n a d k s))).
  { apply RS.Step_rule_enter. }
  pose proof (RuleSearchCompletenessMatchingEligibility.matching_well_formed_step _ _ _ Good Enter) as PrepGood.
  assert (PrepareStep : RS.step (RS.RPrepare ctx env level q n a d k s)
    RS.RTick
      (RS.RRunning (RS.RRuleProduct (RS.RLeaf ctx env level q prepared) rc))).
  { unfold rc, Sched.prepared_rule_continuation.
    eapply RS.Step_prepare_success. exact Prep. }
  pose proof (RuleSearchCompletenessMatchingEligibility.matching_well_formed_step _ _ _ PrepGood PrepareStep)
    as ProductGood.
  assert (ProductW : RSI.tree_structural (next_id s)
    (RS.RRuleProduct (RS.RLeaf ctx env level q prepared) rc)).
  { unfold rc, Sched.prepared_rule_continuation.
    eapply RSI.prepare_success_structural; [exact W|lia|exact Prep]. }
  pose proof (RuleSearchCompletenessMatchingEligibility.matching_well_formed_rule_product_resume (next_id s)
    (RS.RLeaf ctx env level q prepared) rc actual Sactual qt
    ProductW ProductGood QueryExec QueryIn) as ResumeGood.
  split.
  - unfold rc, Sched.prepared_rule_continuation, RS.resume_rule in ResumeGood.
    cbn beta iota zeta in ResumeGood.
    rewrite <- SG.symbolic_derived_derive_ctx in ResumeGood.
    exact ResumeGood.
  - eapply symbolic_derived_realizable_continuation; try eassumption.
    + exact (proj1 (proj2 W)).
    + exact (proj1 (proj2 (proj2 W))).
    + exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 W)))))).
Qed.


(** Выделенное имя не может быть искусственно внесено символическим
    представителем в образ старого терма, если фактический представитель
    фиксирует это имя и его образ терма этого имени не содержит.

    Достаточна одна факторизация фактической оценки через идемпотентную
    символическую; ограничение идентификаторов в образах не требуется.
    Граница проверяется отдельно для терма и для имени и включает все
    уровни. Это не требует равенства оценок или глобальной перестановки. *)
Theorem symbolic_factor_fixed_fresh_noninterference :
  forall old symbolic actual residual t v,
    (forall x, subst_logical symbolic (symbolic x) = symbolic x) ->
    SI.symbolic_factor old actual symbolic residual ->
    ids_below old t -> fst v < old -> actual v = LVar v ->
    ~ In v (term_logical_support (subst_logical actual t)) ->
    ~ In v (term_logical_support (subst_logical symbolic t)).
Proof.
  intros old symbolic actual residual t v Idem Factor T V Fixed Absent Live.
  assert (SymbolicFixed : symbolic v = LVar v).
  { eapply symbolic_fixed_term_live; [|exact Live].
    now apply Terms.subst_logical_idempotent. }
  assert (ResidualFixed : residual v = LVar v).
  { pose proof (Factor v V) as F. rewrite SymbolicFixed in F.
    simpl in F. now rewrite Fixed in F. }
  apply Absent.
  rewrite (symbolic_factor_bounded_term old actual symbolic residual t
    Factor T).
  eapply symbolic_instance_live_variable; eauto.
Qed.


(** Применение к подготовленному запросу: если его фактическая оценка
    факторизуется через выбранную каноническую символическую оценку на
    всей границе подготовленного состояния, символическая оценка тоже не
    вносит выделенные имена в старые runtime-термы, изначально свободные
    от них.

    Факторизация здесь указана явно: один лишь факт ответа запроса ещё не
    доказывает её для произвольного символического ответа. Утверждение
    охватывает и вложенный поиск; оно не заявляет пока переноса производной
    или реализуемости продолжения. *)
Theorem symbolic_rule_factored_answer_no_allocated_capture :
  forall B ctx (env : environment B) level (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (Sin : store_normalizes (store s)) initial vs a' d' matching
    actual (Sactual : store_normalizes (store actual)) qt
    symbolic new residual,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) qt ->
    in_stream (RS.RAnswer actual) qt ->
    symbolic_canonical_shape new symbolic ->
    SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
      (normal_substitution (store actual) Sactual) symbolic residual ->
    forall t, ids_below (next_id (snd (RP.allocate_fresh level n s))) t ->
      Terms.rt_absent vs t ->
      Terms.rt_absent vs (subst_logical symbolic t).
Proof.
  intros B ctx env level q n a d k s Sin initial vs a' d' matching
    actual Sactual qt symbolic new residual W Canon Same Prep Exec AnswerIn
    Symbolic Factor t T Fresh.
  pose proof (symbolic_rule_actual_answer_preserves_allocated B ctx env level
    q n a d k s Sin initial vs a' d' matching actual Sactual qt W Canon Same
    Prep Exec AnswerIn) as [Absent [Fixed Preserve]].
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  pose proof (RuleSearchFreshness.prepare_vs_below B level s Sin env q n a d
    vs a' d' matching (snd (RP.allocate_fresh level n s)) ActualPrep) as Below.
  intros v V Occ.
  assert (ActualAbsent :
    ~ In v (term_logical_support
      (subst_logical (normal_substitution (store actual) Sactual) t))).
  { intro Occurs. eapply (Preserve t Fresh v V).
    apply (proj1 (Terms.runtime_support_occurs _ _)).
    exact Occurs. }
  eapply (symbolic_factor_fixed_fresh_noninterference
    (next_id (snd (RP.allocate_fresh level n s))) symbolic
    (normal_substitution (store actual) Sactual) residual t v);
    [exact (proj2 (proj2 (proj2 Symbolic)))|exact Factor|exact T|
     apply Below; exact V|apply Fixed; exact V|exact ActualAbsent|].
  apply (proj2 (Terms.runtime_support_occurs _ _)).
  exact Occ.
Qed.
