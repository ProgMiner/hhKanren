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

Require Export Rule.Reduction.Symbolic.RuleReductionSymbolicOpening.
Require Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

(** * Какие равенства термов сохраняет факторизация?

    Действие на именах переносится на термы под той же границей.
    Факторизация в обе стороны позволяет сравнить их равенства. *)

(** ** Равенства термов на исходной границе *)

(** Факторизация на всех старых именах переносится на любой терм,
    ограниченный той же границей. Остаток применяется после представителя,
    а не к исходному терму. *)
Lemma symbolic_factor_bounded_term :
  forall old target representative residual t,
    SI.symbolic_factor old target representative residual ->
    ids_below old t ->
    subst_logical target t = subst_logical residual (subst_logical representative t).
Proof.
  intros old target representative residual t Factor Bounded.
  rewrite subst_logical_compose.
  apply subst_logical_same_below with (n := old); [exact Bounded|].
  intros x X. symmetry. now apply Factor.
Qed.

(** Взаимная факторизация сохраняет и отражает все равенства термов над
    исходной границей, а не только равенства отдельных переменных. Это
    исключает слияние двух старых имён только одним представителем. Вывод
    не утверждает, что представители связаны глобальной перестановкой или
    что их списки обобщения и производные совпадают. *)
Lemma symbolic_bifactor_bounded_equations :
  forall old first second beta12 beta21 a b,
    SI.symbolic_factor old second first beta12 ->
    SI.symbolic_factor old first second beta21 ->
    ids_below old a -> ids_below old b ->
    (subst_logical first a = subst_logical first b <->
     subst_logical second a = subst_logical second b).
Proof.
  intros old first second beta12 beta21 a b F12 F21 A B.
  split; intro Eq.
  - rewrite (symbolic_factor_bounded_term old second first beta12 a F12 A),
      (symbolic_factor_bounded_term old second first beta12 b F12 B), Eq.
    reflexivity.
  - rewrite (symbolic_factor_bounded_term old first second beta21 a F21 A),
      (symbolic_factor_bounded_term old first second beta21 b F21 B), Eq.
    reflexivity.
Qed.

(** В частности, символический и фактический MGU одной задачи дают один и
    тот же набор выполненных уравнений старых термов; граница включает все
    уровни каждого старого идентификатора. Это необходимая структурная часть
    сравнения поддержек, но не перенос кванторов или продолжения. *)
Theorem symbolic_actual_mgu_same_old_equations :
  forall a b s actual (Sin : store_normalizes (store s))
    (Sout : store_normalizes (store actual)) initial new symbolic_out,
    RS.state_wf s -> RS.state_wf actual ->
    ids_below (next_id s) a -> ids_below (next_id s) b ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    symbolic_pair_mgu (next_id s) new initial a b symbolic_out ->
    unify [(a, b)] s (Some actual) ->
    forall t u, ids_below (next_id s) t -> ids_below (next_id s) u ->
      (subst_logical symbolic_out t = subst_logical symbolic_out u <->
       subst_logical (normal_substitution (store actual) Sout) t =
       subst_logical (normal_substitution (store actual) Sout) u).
Proof.
  intros a b s actual Sin Sout initial new symbolic_out SW AW A B Canon Same
    Mgu Unify t u T U.
  destruct (symbolic_pair_mgu_actual_bifactor a b s actual Sin Sout initial
    new symbolic_out SW AW A B Canon Same Mgu Unify)
    as [[r1 [_ [_ F1]]] [r2 [_ [_ F2]]]].
  eapply symbolic_bifactor_bounded_equations; eassumption.
Qed.

(** ** Взаимное переименование живых имён в образах *)

(** Если двойная подстановка возвращает терм буквально, то на каждой его
    живой логической переменной первая подстановка даёт переменную, а вторая
    возвращает исходное имя. Никакая идемпотентность подстановок не нужна. *)
Lemma symbolic_roundtrip_live_variable :
  forall t forward backward,
    subst_logical backward (subst_logical forward t) = t ->
    forall x, In x (term_logical_support t) ->
      exists y, forward x = LVar y /\ backward y = LVar x.
Proof.
  induction t as [v|v|v|c|a IHa b IHb]; intros forward backward Eq x Inx;
    simpl in Inx; try contradiction.
  - destruct Inx as [E|[]]. subst x.
    simpl in Eq.
    destruct (forward v) as [y|y|y|k|u w] eqn:F;
      simpl in Eq; try discriminate.
    + exists y. auto.
    + destruct y.
  - apply in_app_or in Inx. simpl in Eq. inversion Eq as [[EA EB]].
    destruct Inx as [A|B].
    + eapply IHa; eauto.
    + eapply IHb; eauto.
Qed.

(** Живое вхождение не теряется при подстановке, если соответствующий образ
    является переменной. *)
Lemma symbolic_instance_live_variable :
  forall t rho x y,
    In x (term_logical_support t) -> rho x = LVar y ->
    In y (term_logical_support (subst_logical rho t)).
Proof.
  induction t as [v|v|v|c|a IHa b IHb]; intros rho x y Inx Eq;
    simpl in Inx; try contradiction.
  - destruct Inx as [E|[]]. subst x. simpl. rewrite Eq. simpl. auto.
  - apply in_app_or in Inx. simpl. apply in_or_app.
    destruct Inx as [A|B]; [left; eapply IHa|right; eapply IHb]; eauto.
Qed.

(** На объединении поддержек образов всех старых имён два взаимных scoped
    остатка задают взаимно обратное инъективное переименование. Каждое
    переименованное имя действительно живёт в соответствующем образе, и
    его уровень в точности сохраняется. Утверждение не предполагает
    тождественности или идемпотентности остатков, равенства функций или
    существования глобальной перестановки всего пространства имён. *)
Theorem symbolic_bifactor_live_renaming :
  forall old first second forward backward,
    scoped_instance forward -> scoped_instance backward ->
    SI.symbolic_factor old second first forward ->
    SI.symbolic_factor old first second backward ->
    (forall x v, fst x < old -> In v (term_logical_support (first x)) ->
      exists w, forward v = LVar w /\ backward w = LVar v /\
        snd w = snd v /\ In w (term_logical_support (second x))) /\
    (forall x w, fst x < old -> In w (term_logical_support (second x)) ->
      exists v, backward w = LVar v /\ forward v = LVar w /\
        snd v = snd w /\ In v (term_logical_support (first x))) /\
    (forall v v' w, forward v = LVar w -> forward v' = LVar w ->
      backward w = LVar v -> backward w = LVar v' -> v = v').
Proof.
  intros old first second forward backward FS BS F B.
  assert (Round1 : forall x, fst x < old ->
    subst_logical backward (subst_logical forward (first x)) = first x).
  { intros x X. rewrite (F x X). apply B; exact X. }
  assert (Round2 : forall x, fst x < old ->
    subst_logical forward (subst_logical backward (second x)) = second x).
  { intros x X. rewrite (B x X). apply F; exact X. }
  split.
  - intros x v X Live.
    destruct (symbolic_roundtrip_live_variable (first x) forward backward
      (Round1 x X) v Live) as [w [Fw Bw]].
    exists w. split; [exact Fw|]. split; [exact Bw|]. split.
    + specialize (FS v). specialize (BS w). rewrite Fw in FS.
      rewrite Bw in BS. simpl in FS, BS. lia.
    + rewrite <- (F x X). eapply symbolic_instance_live_variable; eauto.
  - split.
    + intros x w X Live.
      destruct (symbolic_roundtrip_live_variable (second x) backward forward
        (Round2 x X) w Live) as [v [Bw Fw]].
      exists v. split; [exact Bw|]. split; [exact Fw|]. split.
      * specialize (FS v). specialize (BS w). rewrite Fw in FS.
        rewrite Bw in BS. simpl in FS, BS. lia.
      * rewrite <- (B x X). eapply symbolic_instance_live_variable; eauto.
    + intros v v' w _ _ E E'. rewrite E in E'. now inversion E'.
Qed.

(** То же соответствие на поддержке произвольного старого терма: оба
    представителя сохраняют всю его структуру, а не только отдельные
    изображения имён. Один и тот же остаток работает для всех термов. *)
Theorem symbolic_bifactor_term_live_renaming :
  forall old first second forward backward,
    scoped_instance forward -> scoped_instance backward ->
    SI.symbolic_factor old second first forward ->
    SI.symbolic_factor old first second backward ->
    forall t, ids_below old t ->
    (forall v, In v (term_logical_support (subst_logical first t)) ->
      exists w, forward v = LVar w /\ backward w = LVar v /\
        snd w = snd v /\
        In w (term_logical_support (subst_logical second t))) /\
    (forall w, In w (term_logical_support (subst_logical second t)) ->
      exists v, backward w = LVar v /\ forward v = LVar w /\
        snd v = snd w /\
        In v (term_logical_support (subst_logical first t))).
Proof.
  intros old first second forward backward FS BS F B t T.
  pose proof (symbolic_factor_bounded_term old second first forward t F T)
    as Fterm.
  pose proof (symbolic_factor_bounded_term old first second backward t B T)
    as Bterm.
  assert (Round1 :
    subst_logical backward (subst_logical forward (subst_logical first t)) = subst_logical first t).
  { rewrite <- Fterm. symmetry. exact Bterm. }
  assert (Round2 :
    subst_logical forward (subst_logical backward (subst_logical second t)) = subst_logical second t).
  { rewrite <- Bterm. symmetry. exact Fterm. }
  split.
  - intros v Live.
    destruct (symbolic_roundtrip_live_variable (subst_logical first t)
      forward backward Round1 v Live) as [w [Fw Bw]].
    exists w. split; [exact Fw|]. split; [exact Bw|]. split.
    + specialize (FS v). specialize (BS w). rewrite Fw in FS.
      rewrite Bw in BS. simpl in FS, BS. lia.
    + rewrite Fterm. eapply symbolic_instance_live_variable; eauto.
  - intros w Live.
    destruct (symbolic_roundtrip_live_variable (subst_logical second t)
      backward forward Round2 w Live) as [v [Bw Fw]].
    exists v. split; [exact Bw|]. split; [exact Fw|]. split.
    + specialize (FS v). specialize (BS w). rewrite Fw in FS.
      rewrite Bw in BS. simpl in FS, BS. lia.
    + rewrite Bterm. eapply symbolic_instance_live_variable; eauto.
Qed.

(** Применение к фактическому и символическому MGU: два остатка выбираются
    один раз для всей старой области, затем переименовывают поддержки всех
    ограниченных ею термов с сохранением уровней. Это ещё не утверждение об
    alpha-эквивалентности производных формул: matcher и списки связываний
    требуют отдельного структурного переноса. *)
Theorem symbolic_actual_mgu_live_renaming :
  forall a b s actual (Sin : store_normalizes (store s))
    (Sout : store_normalizes (store actual)) initial new symbolic_out,
    RS.state_wf s -> RS.state_wf actual ->
    ids_below (next_id s) a -> ids_below (next_id s) b ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    symbolic_pair_mgu (next_id s) new initial a b symbolic_out ->
    unify [(a, b)] s (Some actual) ->
    exists forward backward,
      scoped_instance forward /\ scoped_instance backward /\
      SI.symbolic_factor (next_id s)
        (normal_substitution (store actual) Sout) symbolic_out forward /\
      SI.symbolic_factor (next_id s)
        symbolic_out (normal_substitution (store actual) Sout) backward /\
      forall t, ids_below (next_id s) t ->
      (forall v, In v (term_logical_support (subst_logical symbolic_out t)) ->
        exists w, forward v = LVar w /\ backward w = LVar v /\
          snd w = snd v /\
          In w (term_logical_support
            (subst_logical (normal_substitution (store actual) Sout) t))) /\
      (forall w, In w (term_logical_support
        (subst_logical (normal_substitution (store actual) Sout) t)) ->
        exists v, backward w = LVar v /\ forward v = LVar w /\
          snd v = snd w /\
          In v (term_logical_support (subst_logical symbolic_out t))).
Proof.
  intros a b s actual Sin Sout initial new symbolic_out SW AW A B Canon Same
    Mgu Unify.
  destruct (symbolic_pair_mgu_actual_bifactor a b s actual Sin Sout initial
    new symbolic_out SW AW A B Canon Same Mgu Unify)
    as [[forward [FS [_ F]]] [backward [BS [_ Back]]]].
  exists forward, backward. split; [exact FS|]. split; [exact BS|].
  split; [exact F|]. split; [exact Back|].
  intros t T. eapply symbolic_bifactor_term_live_renaming; eauto.
Qed.

(** ** Перенос списка обобщения при переименовании *)

(** Принадлежность образа конечного списка отражается обратно, если у
    переименования есть левый обратный только на данном списке и на самом
    проверяемом имени. Глобальная инъективность не требуется. *)
Lemma symbolic_in_map_finite_inverse :
  forall (rename inverse : variable -> variable) xs x,
    inverse (rename x) = x ->
    (forall y, In y xs -> inverse (rename y) = y) ->
    (In (rename x) (map rename xs) <-> In x xs).
Proof.
  intros rename inverse xs x X Inv. split.
  - intros Inx. apply in_map_iff in Inx.
    destruct Inx as [y [Eq Y]].
    assert (x = y).
    { rewrite <- X, <- (Inv y Y), Eq. reflexivity. }
    now subst y.
  - apply in_map.
Qed.

(** Конечная алгебра именно тех операций, из которых строится список
    кванторов [symbolic_derived]. Если четыре списка поддержек и список
    выделенных имён переименованы согласованно, а домен matcher перенесён
    на выделенных именах, то после обоих вычитаний, [filter] и [nodup]
    принадлежность обобщаемого имени сохраняется и отражается.

    Обратимость нужна только на перечисленных конечных списках и проверяемом
    имени. Здесь специально переименовывается также список выделенных имён:
    при фактическом [prepare] он остаётся прежним, поэтому отдельно нужно
    доказать его совместимость с переименованием. Равенство списков,
    alpha-эквивалентность формул и перенос вывода не утверждаются. *)
Theorem symbolic_generalization_finite_rename_membership :
  forall (rename inverse : variable -> variable)
    query context captured fresh (remain remain' : variable -> bool) x,
    inverse (rename x) = x ->
    (forall y, In y (query ++ context ++ captured ++ fresh) ->
      inverse (rename y) = y) ->
    (forall y, In y fresh -> remain' (rename y) = remain y) ->
    let general := RD.list_minus (RD.list_minus query context)
      (RD.list_minus captured fresh) in
    let general' := RD.list_minus
      (RD.list_minus (map rename query) (map rename context))
      (RD.list_minus (map rename captured) (map rename fresh)) in
    In (rename x) (nodup variable_eq_dec
      (general' ++ filter remain' (map rename fresh))) <->
    In x (nodup variable_eq_dec (general ++ filter remain fresh)).
Proof.
  intros rename inverse query context captured fresh remain remain' x X Inv R.
  cbn zeta. rewrite !nodup_In, !in_app_iff, !filter_In.
  rewrite !RD.list_minus_spec.
  assert (Q : In (rename x) (map rename query) <-> In x query).
  { apply symbolic_in_map_finite_inverse with (inverse := inverse); [exact X|].
    intros y Y. apply Inv. repeat rewrite in_app_iff. tauto. }
  assert (C : In (rename x) (map rename context) <-> In x context).
  { apply symbolic_in_map_finite_inverse with (inverse := inverse); [exact X|].
    intros y Y. apply Inv. repeat rewrite in_app_iff. tauto. }
  assert (A : In (rename x) (map rename captured) <-> In x captured).
  { apply symbolic_in_map_finite_inverse with (inverse := inverse); [exact X|].
    intros y Y. apply Inv. repeat rewrite in_app_iff. tauto. }
  assert (V : In (rename x) (map rename fresh) <-> In x fresh).
  { apply symbolic_in_map_finite_inverse with (inverse := inverse); [exact X|].
    intros y Y. apply Inv. repeat rewrite in_app_iff. tauto. }
  rewrite Q, C, A, V.
  destruct (in_dec variable_eq_dec x fresh) as [Fresh|NotFresh].
  - rewrite (R x Fresh). tauto.
  - tauto.
Qed.

(** ** Свежие имена ответа и происхождение обобщаемых имён *)

(** Сильный инвариант фактического ответа подготовленного запроса:
    выделенные имена отсутствуют в его store как ключи и внутри всех
    записанных термов. В частности, каноническая оценка ответа фиксирует
    каждое из этих имён. Поиск запроса может содержать вложенные [GRule];
    предпосылка [matching_well_formed] не ослабляется и здесь не нужна,
    поскольку речь только о достижимом фактическом ответе.

    Отсутствие относится к точно выделенным парам идентификатор–уровень,
    а не ко всем уровням данного идентификатора. *)
Theorem symbolic_rule_actual_answer_preserves_allocated :
  forall B ctx (env : environment B) level (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (Sin : store_normalizes (store s)) initial vs a' d' matching
    actual (Sactual : store_normalizes (store actual)) qt,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) qt ->
    in_stream (RS.RAnswer actual) qt ->
    Store.store_absent vs (store actual) /\
    (forall v, In v vs ->
      normal_substitution (store actual) Sactual v = LVar v) /\
    (forall t, Terms.rt_absent vs t ->
      Terms.rt_absent vs
        (subst_logical (normal_substitution (store actual) Sactual) t)).
Proof.
  intros B ctx env level q n a d k s Sin initial vs a' d' matching
    actual Sactual qt W Canon Same Prep Exec In.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    _ _ _ Exec) In) as [u [next [Reach Step]]].
  destruct W as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  assert (Absent : Store.store_absent vs (store actual)).
  { exact (RuleSearchFreshnessConnection.query_answer_store_absent
      B level s Sin env ctx q n a d k vs a' d' matching
      (snd (RP.allocate_fresh level n s)) u actual next
      ActualPrep (proj1 SW) QW EW CW Reach Step). }
  split; [exact Absent|]. split.
  - intros v V. eapply normal_substitution_free.
    + intro x. apply normal_substitution_correct.
    + exact (proj1 Absent v V).
  - intros t T.
    rewrite (instance_normal_substitution (store actual)
      (normal_substitution (store actual) Sactual)
      (fun x => normal_substitution_correct (store actual) Sactual x)
      t (normal_form (store actual) Sactual t)
      (normal_form_correct (store actual) Sactual t)).
    eapply RuleSearchFreshness.normal_absent;
      [apply normal_form_correct|exact T|exact Absent].
Qed.

(** Если подстановка не меняет терм, она фиксирует каждое живое логическое
    имя его поддержки. Ограничения на остальные имена не требуются. *)
Lemma symbolic_fixed_term_live :
  forall t alpha,
    subst_logical alpha t = t ->
    forall v, In v (term_logical_support t) -> alpha v = LVar v.
Proof.
  induction t as [x|x|x|c|a IHa b IHb]; intros alpha Eq v In;
    simpl in In; try contradiction.
  - destruct In as [E|[]]. subst v. exact Eq.
  - apply in_app_or in In. simpl in Eq. inversion Eq as [[A B]].
    destruct In; [eapply IHa|eapply IHb]; eauto.
Qed.

(** Если имя исключено после подстановки из образов некоторого списка,
    то оно исключено из образа каждого элемента этого списка. Обратимость,
    инъективность и ограниченность идентификаторов не предполагаются. *)
Lemma symbolic_support_exclusion_propagates :
  forall (images : variable -> list variable) xs x y,
    In x xs -> ~ In y (flat_map images xs) -> ~ In y (images x).
Proof.
  intros images xs x y X Not Y. apply Not.
  apply in_flat_map. exists x. auto.
Qed.

(** Любое имя, обобщаемое после одновременного инстанцирования запроса,
    контекста и уже построенного множества захвата, происходит из имени,
    которое было обобщаемо до инстанцирования. Одно новое имя может иметь
    несколько источников; достаточно предъявить один из них.

    Важно, что здесь инстанцируется *готовый* список захвата. В реализации
    [symbolic_derived] он сначала вычисляется как разность поддержек и
    фиксированного [vs], поэтому применимость этой леммы к реализации
    требует отдельного доказательства совместимости с [vs]. *)
Theorem symbolic_generalized_image_origin :
  forall (images : variable -> list variable) query context captured y,
    In y (RD.list_minus
      (RD.list_minus (flat_map images query) (flat_map images context))
      (flat_map images captured)) ->
    exists x,
      In x (RD.list_minus (RD.list_minus query context) captured) /\
      In y (images x).
Proof.
  intros images query context captured y General.
  apply RD.list_minus_spec in General.
  destruct General as [G NotCaptured].
  apply RD.list_minus_spec in G.
  destruct G as [Q NotContext].
  apply in_flat_map in Q. destruct Q as [x [X Y]].
  exists x. split; [|exact Y].
  apply RD.list_minus_spec. split.
  - apply RD.list_minus_spec. split; [exact X|].
    intro C. eapply (symbolic_support_exclusion_propagates
      images context x y C NotContext). exact Y.
  - intro C. eapply (symbolic_support_exclusion_propagates
      images captured x y C NotCaptured). exact Y.
Qed.

(** Специализация к поддержкам runtime-термов: исключения для контекста и
    готового списка захвата переносятся через произвольную подстановку. *)
Corollary symbolic_generalized_term_image_origin :
  forall sigma t context captured y,
    In y (RD.list_minus
      (RD.list_minus (term_logical_support (subst_logical sigma t))
        (flat_map (fun x => term_logical_support (sigma x)) context))
      (flat_map (fun x => term_logical_support (sigma x)) captured)) ->
    exists x,
      In x (RD.list_minus
        (RD.list_minus (term_logical_support t) context) captured) /\
      In y (term_logical_support (sigma x)).
Proof.
  intros sigma t context captured y H.
  rewrite symbolic_instance_support_flat_map in H.
  eapply symbolic_generalized_image_origin; exact H.
Qed.

(** ** Конечность изменений и границы поддержки *)

(** Поточечная конечность подстановки: вне некоторого конечного списка имён
    она тождественна. Это свойство пока не добавляется к символическим
    суждениям и не предполагается от пользовательской цели. *)
Definition symbolic_finitely_changed (alpha : variable -> runtime_term) : Prop :=
  exists keys, forall x, ~ In x keys -> alpha x = LVar x.


(** Каноническая оценка любого нормализуемого конечного runtime-store
    меняет лишь его конечный список ключей. Для этого не требуется равенство
    функций или дополнительное условие на уровни ключей. *)
Theorem symbolic_normal_store_finitely_changed :
  forall st (S : store_normalizes st),
    symbolic_finitely_changed (normal_substitution st S).
Proof.
  intros st S. exists (StoreImpl.keys st). intros x NotKey.
  eapply normal_substitution_free with (s := st).
  - intro y. apply normal_substitution_correct.
  - destruct (StoreImpl.lookup x st) as [t|] eqn:Lookup; [|reflexivity].
    exfalso. apply NotKey. apply StoreImpl.keys_spec. now exists t.
Qed.

(** У любого конечного списка пар есть строгая общая верхняя граница
    уровней. Это конструктивный выбор по конечному списку, не выбор по
    произвольной функции оценки. *)
Lemma symbolic_finite_names_level_bound :
  forall xs : list variable,
    exists bound, forall x, In x xs -> snd x < bound.
Proof.
  induction xs as [|v xs [n IH]].
  - exists 0. intros x [].
  - exists (S (Nat.max (snd v) n)).
    intros x [E|InX]; [subst x|specialize (IH x InX)]; lia.
Qed.

(** Ограниченность ID результата подстановки из ограниченности исходного
    терма и образов его старых логических имён. Eigen-имена остаются без
    изменения; ограничение уровней здесь не используется. *)
Lemma symbolic_instance_ids_below_transfer :
  forall old new sigma t,
    old <= new -> ids_below old t ->
    (forall x, fst x < old -> ids_below new (sigma x)) ->
    ids_below new (subst_logical sigma t).
Proof.
  intros old new sigma t. induction t as [x|x|x|c|a IHa b IHb];
    intros Bound T Images; simpl in *.
  - apply Images. unfold ids_below in T. apply (T (fst x)). now left.
  - unfold ids_below in *. simpl in *. intros i [E|[]]. subst i.
    specialize (T (fst x) (or_introl eq_refl)). lia.
  - destruct x.
  - unfold ids_below. simpl. intros i [].
  - apply ids_below_pair in T. destruct T as [A B].
    apply ids_below_pair. split; [apply IHa|apply IHb]; assumption.
Qed.

(** Достаточное условие неподвижности свежих имён: подстановка тождественна
    на всех идентификаторах начиная с прежней границы, без ограничений
    на образы более старых имён. *)
Lemma symbolic_fresh_fixed_above :
  forall old level count (alpha : variable -> runtime_term),
    (forall x, old <= fst x -> alpha x = LVar x) ->
    forall x, In x (Terms.variable_block old level count) -> alpha x = LVar x.
Proof.
  intros old level count alpha Fixed x InX.
  unfold Terms.variable_block in InX.
  apply in_map_iff in InX as [i [<- InI]].
  apply Fixed. simpl. lia.
Qed.


(** Правая единица композиции задаётся поточечно, не равенством функций. *)
Lemma symbolic_initial_identity_composition :
  forall (alpha : variable -> runtime_term) x,
    subst_logical (fun y => LVar y) (alpha x) = alpha x.
Proof. intros; apply subst_logical_identity. Qed.
