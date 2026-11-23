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
  Rule.Search.Completeness.RuleSearchCompleteness.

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
Module SC := RuleSearchCompleteness.
Module SI := RulePreparationSymbolicInterface.
Module RS := RuleSearch.
Module RSI := RuleSearchInvariants.
Module Sched := RuleSearchScheduling.

Require Export Rule.Reduction.Symbolic.RuleReductionSymbolicOpening.

(** Факторизация на всех старых именах переносится на любой терм,
    ограниченный той же границей. Остаток применяется после представителя,
    а не к исходному терму. *)
Lemma symbolic_factor_bounded_term :
  forall old target representative residual t,
    SI.symbolic_factor old target representative residual ->
    ids_below old t ->
    instance target t = instance residual (instance representative t).
Proof.
  intros old target representative residual t Factor Bounded.
  rewrite instance_compose.
  apply instance_same_below with (n := old); [exact Bounded|].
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
    (instance first a = instance first b <->
     instance second a = instance second b).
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
      (instance symbolic_out t = instance symbolic_out u <->
       instance (normal_substitution (store actual) Sout) t =
       instance (normal_substitution (store actual) Sout) u).
Proof.
  intros a b s actual Sin Sout initial new symbolic_out SW AW A B Canon Same
    Mgu Unify t u T U.
  destruct (symbolic_pair_mgu_actual_bifactor a b s actual Sin Sout initial
    new symbolic_out SW AW A B Canon Same Mgu Unify)
    as [[r1 [_ [_ F1]]] [r2 [_ [_ F2]]]].
  eapply symbolic_bifactor_bounded_equations; eassumption.
Qed.

(** Если двойная подстановка возвращает терм буквально, то на каждой его
    живой логической переменной первая подстановка даёт переменную, а вторая
    возвращает исходное имя. Никакая идемпотентность подстановок не нужна. *)
Lemma symbolic_roundtrip_live_variable :
  forall t forward backward,
    instance backward (instance forward t) = t ->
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
    In y (term_logical_support (instance rho t)).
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
    instance backward (instance forward (first x)) = first x).
  { intros x X. rewrite (F x X). apply B; exact X. }
  assert (Round2 : forall x, fst x < old ->
    instance forward (instance backward (second x)) = second x).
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
    (forall v, In v (term_logical_support (instance first t)) ->
      exists w, forward v = LVar w /\ backward w = LVar v /\
        snd w = snd v /\
        In w (term_logical_support (instance second t))) /\
    (forall w, In w (term_logical_support (instance second t)) ->
      exists v, backward w = LVar v /\ forward v = LVar w /\
        snd v = snd w /\
        In v (term_logical_support (instance first t))).
Proof.
  intros old first second forward backward FS BS F B t T.
  pose proof (symbolic_factor_bounded_term old second first forward t F T)
    as Fterm.
  pose proof (symbolic_factor_bounded_term old first second backward t B T)
    as Bterm.
  assert (Round1 :
    instance backward (instance forward (instance first t)) = instance first t).
  { rewrite <- Fterm. symmetry. exact Bterm. }
  assert (Round2 :
    instance forward (instance backward (instance second t)) = instance second t).
  { rewrite <- Bterm. symmetry. exact Fterm. }
  split.
  - intros v Live.
    destruct (symbolic_roundtrip_live_variable (instance first t)
      forward backward Round1 v Live) as [w [Fw Bw]].
    exists w. split; [exact Fw|]. split; [exact Bw|]. split.
    + specialize (FS v). specialize (BS w). rewrite Fw in FS.
      rewrite Bw in BS. simpl in FS, BS. lia.
    + rewrite Fterm. eapply symbolic_instance_live_variable; eauto.
  - intros w Live.
    destruct (symbolic_roundtrip_live_variable (instance second t)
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
      (forall v, In v (term_logical_support (instance symbolic_out t)) ->
        exists w, forward v = LVar w /\ backward w = LVar v /\
          snd w = snd v /\
          In w (term_logical_support
            (instance (normal_substitution (store actual) Sout) t))) /\
      (forall w, In w (term_logical_support
        (instance (normal_substitution (store actual) Sout) t)) ->
        exists v, backward w = LVar v /\ forward v = LVar w /\
          snd v = snd w /\
          In v (term_logical_support (instance symbolic_out t))).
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

(** Членство в проектном вычитании выражается обычной разностью множеств;
    порядок и кратность списка при этом не отождествляются. *)
Lemma symbolic_list_minus_member :
  forall x xs ys,
    In x (RD.list_minus xs ys) <-> In x xs /\ ~ In x ys.
Proof.
  intros x xs ys. unfold RD.list_minus. rewrite filter_In.
  destruct (in_dec variable_eq_dec x ys); simpl; intuition discriminate.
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
  rewrite !symbolic_list_minus_member.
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
    SC.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) qt ->
    in_stream (RS.RAnswer actual) qt ->
    RuleSearchFreshness.store_absent vs (store actual) /\
    (forall v, In v vs ->
      normal_substitution (store actual) Sactual v = LVar v) /\
    (forall t, RuleSearchFreshness.rt_absent vs t ->
      RuleSearchFreshness.rt_absent vs
        (instance (normal_substitution (store actual) Sactual) t)).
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
  assert (Absent : RuleSearchFreshness.store_absent vs (store actual)).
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
    instance alpha t = t ->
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
  apply symbolic_list_minus_member in General.
  destruct General as [G NotCaptured].
  apply symbolic_list_minus_member in G.
  destruct G as [Q NotContext].
  apply in_flat_map in Q. destruct Q as [x [X Y]].
  exists x. split; [|exact Y].
  apply symbolic_list_minus_member. split.
  - apply symbolic_list_minus_member. split; [exact X|].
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
      (RD.list_minus (term_logical_support (instance sigma t))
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

(** Если [gamma] переводит каждое неподвижное для [alpha] имя в
    [alpha]-нормальный терм, то она сохраняет [alpha]-нормальность любого
    терма. Это условие относится только к именам, которые действительно
    могут встречаться в нормальных образах, а не ко всей области изменений
    произвольной бесконечной оценки. *)
Lemma symbolic_gamma_preserves_alpha_normal :
  forall alpha gamma,
    (forall v, alpha v = LVar v ->
      instance alpha (gamma v) = gamma v) ->
    forall t, instance alpha t = t ->
      instance alpha (instance gamma t) = instance gamma t.
Proof.
  intros alpha gamma Stable t.
  induction t as [x|x|x|c|a IHa b IHb]; intro Normal; simpl in *;
    try reflexivity.
  - apply Stable. exact Normal.
  - destruct x.
  - inversion Normal as [[A B]]. rewrite A, B.
    now rewrite (IHa A), (IHb B).
Qed.

(** Практическое достаточное условие идемпотентности композиции: достаточно
    нормальности образов [gamma] на неподвижных именах [alpha]. На любых
    иных, в том числе бесконечно многих именах, значения [gamma] не
    ограничиваются этим условием. *)
Corollary symbolic_compose_idempotent_from_fixed_images :
  forall alpha gamma,
    (forall x, instance alpha (alpha x) = alpha x) ->
    (forall x, instance gamma (gamma x) = gamma x) ->
    (forall v, alpha v = LVar v ->
      instance alpha (gamma v) = gamma v) ->
    forall x,
      instance (fun y => instance gamma (alpha y))
        (instance gamma (alpha x)) = instance gamma (alpha x).
Proof.
  intros alpha gamma AlphaIdem GammaIdem Stable.
  apply symbolic_compose_idempotent_if_alpha_stable; [exact GammaIdem|].
  intro x. apply symbolic_gamma_preserves_alpha_normal; auto.
Qed.

(** В каждой из уже оценённых сторон всякое живое логическое имя
    неподвижно для идемпотентной входной оценки. Это верно и для
    бесконечной оценки, произвольного уровня и вложенных пар. *)
Lemma symbolic_evaluated_term_live_fixed :
  forall alpha t v,
    (forall x, instance alpha (alpha x) = alpha x) ->
    In v (term_logical_support (instance alpha t)) ->
    alpha v = LVar v.
Proof.
  intros alpha t v Idem Live.
  eapply symbolic_fixed_term_live; [|exact Live].
  apply symbolic_idempotent_instance. exact Idem.
Qed.

(** Нормальный результат фактической унификации уже оценённых термов
    сохраняет [alpha]-нормальность каждого имени, фиксируемого [alpha].
    Входной store пуст, а его счётчик равен исходной границе [old].

    Доказательство не перечисляет потенциально бесконечные изменения
    [alpha]. Для каждого имени [v], которое [alpha] не фиксирует,
    каноничность даёт [fst v < old], а идемпотентность исключает [v] из
    обеих оценённых сторон. Применяя доказанный frame унификации к
    одноэлементному списку [[v]], получаем отсутствие [v] в выходном
    store; нормализация фиксированного входного имени не может внести [v].
    Новые alias-имена с ID не меньше [old] допустимы: [alpha] их фиксирует.
    Утверждение не предполагает успех поиска правила или конечность [alpha]. *)
Theorem symbolic_evaluated_unifier_preserves_alpha_normal :
  forall old alpha a b actual (Sout : store_normalizes (store actual)),
    symbolic_canonical_shape old alpha ->
    unify [(instance alpha a, instance alpha b)]
      {| store := StoreImpl.empty; next_id := old |} (Some actual) ->
    forall x, alpha x = LVar x ->
      instance alpha (normal_substitution (store actual) Sout x) =
        normal_substitution (store actual) Sout x.
Proof.
  intros old alpha a b actual Sout Canon U x FixedX.
  destruct Canon as [AlphaScope [AlphaBelow [AlphaFresh AlphaIdem]]].
  apply symbolic_term_fixed_by_live_names.
  intros v Live.
  destruct (runtime_term_eq_dec (alpha v) (LVar v)) as [Fixed|NotFixed].
  - exact Fixed.
  - exfalso.
    assert (Old : fst v < old).
    { destruct (Nat.lt_ge_cases (fst v) old); auto.
      exfalso. apply NotFixed. now apply AlphaFresh. }
    assert (Different : v <> x).
    { intro E. subst v. contradiction. }
    assert (AbsentA : RuleSearchFreshness.rt_absent [v] (instance alpha a)).
    { intros w [E|[]] Occ. subst w. apply NotFixed.
      eapply symbolic_evaluated_term_live_fixed; [exact AlphaIdem|].
      apply (proj2 (RuleSearchFreshness.runtime_support_occurs _ _)). exact Occ. }
    assert (AbsentB : RuleSearchFreshness.rt_absent [v] (instance alpha b)).
    { intros w [E|[]] Occ. subst w. apply NotFixed.
      eapply symbolic_evaluated_term_live_fixed; [exact AlphaIdem|].
      apply (proj2 (RuleSearchFreshness.runtime_support_occurs _ _)). exact Occ. }
    assert (AbsentStore :
      RuleSearchFreshness.store_absent [v] StoreImpl.empty).
    { split.
      - intros w _. apply StoreImpl.lookup_empty.
      - intros z t H. rewrite StoreImpl.lookup_empty in H. discriminate. }
    assert (Below : RuleSearchFreshness.vs_below [v] old).
    { intros w [E|[]]. subst w. exact Old. }
    assert (Work : RuleSearchFreshness.work_absent [v]
      [(instance alpha a, instance alpha b)]).
    { constructor; [simpl; auto|constructor]. }
    pose proof (RuleSearchFreshness.unify_preserves_absent [v]
      [(instance alpha a, instance alpha b)]
      {| store := StoreImpl.empty; next_id := old |} actual U Below Work
      AbsentStore) as OutputAbsent.
    assert (InputAbsent : RuleSearchFreshness.rt_absent [v] (LVar x)).
    { intros w [E|[]] Occ. subst w. inversion Occ. subst. contradiction. }
    pose proof (RuleSearchFreshness.normal_absent (store actual) (LVar x)
      (normal_substitution (store actual) Sout x) [v]
      (normal_substitution_correct (store actual) Sout x)
      InputAbsent OutputAbsent v (or_introl eq_refl)) as NotIn.
    apply NotIn. apply (proj1 (RuleSearchFreshness.runtime_support_occurs _ _)).
    exact Live.
Qed.

(** Ограниченность ID результата подстановки из ограниченности исходного
    терма и образов его старых логических имён. Eigen-имена остаются без
    изменения; ограничение уровней здесь не используется. *)
Lemma symbolic_instance_ids_below_transfer :
  forall old new sigma t,
    old <= new -> ids_below old t ->
    (forall x, fst x < old -> ids_below new (sigma x)) ->
    ids_below new (instance sigma t).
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

(** Каноничность композиции с фактическим унификатором оценённых термов.
    Условия на результат унификатора выражены обычной канонической формой;
    отдельная нормальность его диапазона не постулируется: она следует из
    [symbolic_evaluated_unifier_preserves_alpha_normal].

    Здесь [new] может быть больше [old] из-за понижения уровней. Никакой
    конечности поддержки исходной оценки не требуется. *)
Theorem symbolic_evaluated_actual_compose_canonical :
  forall old new alpha a b actual (Sout : store_normalizes (store actual)),
    old <= new ->
    symbolic_canonical_shape old alpha ->
    symbolic_canonical_shape new (normal_substitution (store actual) Sout) ->
    unify [(instance alpha a, instance alpha b)]
      {| store := StoreImpl.empty; next_id := old |} (Some actual) ->
    symbolic_canonical_shape new
      (fun x => instance (normal_substitution (store actual) Sout) (alpha x)).
Proof.
  intros old new alpha a b actual Sout Bound Alpha Gamma U.
  destruct Alpha as [AS [AB [AF AI]]].
  destruct Gamma as [GS [GB [GF GI]]].
  unfold symbolic_canonical_shape. split.
  - now apply scoped_instance_compose.
  - split.
    + intros x X.
      destruct (Nat.lt_ge_cases (fst x) old) as [Before|After].
      * eapply symbolic_instance_ids_below_transfer with (old := old).
        -- exact Bound.
        -- now apply AB.
        -- intros y Y. apply GB. lia.
      * rewrite AF by exact After. simpl. now apply GB.
    + split.
      * intros x X. rewrite AF by lia. simpl. apply GF. exact X.
      * apply symbolic_compose_idempotent_from_fixed_images.
        -- exact AI.
        -- exact GI.
        -- intros v Fixed.
           eapply symbolic_evaluated_unifier_preserves_alpha_normal;
             [repeat split; eassumption|exact U|exact Fixed].
Qed.

(** Store-free выбор локального MGU для произвольной канонической [alpha],
    в том числе с бесконечной областью изменений. Конкретный пустой store
    используется только внутри доказательства для унификации двух уже
    конечных оценённых термов; возвращаемые спецификация и остаток не
    содержат store.

    Защитные имена ниже исходной границы должны быть неподвижны для [alpha]
    и отсутствовать в обеих оценённых сторонах. Эти условия явно описывают
    требуемый frame и не являются условием существования ответа правила.
    Одна предъявленная scoped-модель исходной оценки и уравнения исключает
    отказ унификатора; факторизация действует на всех старых ID и уровнях.
    Выход сохраняет отсутствие защищённых имён в любом терме, если они
    отсутствовали после входной оценки. Ни конечности [alpha], ни
    ограниченности образов цели не требуется. *)
Theorem symbolic_select_store_free_framed_mgu :
  forall old alpha a b protected target,
    symbolic_canonical_shape old alpha ->
    ids_below old a -> ids_below old b ->
    RuleSearchFreshness.vs_below protected old ->
    (forall v, In v protected -> alpha v = LVar v) ->
    RuleSearchFreshness.rt_absent protected (instance alpha a) ->
    RuleSearchFreshness.rt_absent protected (instance alpha b) ->
    scoped_instance target -> symbolic_satisfies alpha target ->
    instance target a = instance target b ->
    exists new out residual,
      symbolic_framed_pair_mgu old new alpha a b protected out /\
      scoped_instance residual /\ symbolic_satisfies out residual /\
      SI.symbolic_factor old target out residual /\
      forall t, RuleSearchFreshness.rt_absent protected (instance alpha t) ->
        RuleSearchFreshness.rt_absent protected (instance out t).
Proof.
  intros old alpha a b protected target Alpha A B Below Fixed FA FB
    TargetScope TargetAlpha Equation.
  set (s := {| store := StoreImpl.empty; next_id := old |}).
  assert (SW : RS.state_wf s).
  { unfold s, RS.state_wf. simpl. split.
    - unfold fresh_state, store_below. simpl.
      intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
    - split; [exact symbolic_empty_normal|].
      unfold scoped_store. intros x t H.
      rewrite StoreImpl.lookup_empty in H. discriminate. }
  assert (EvalA : ids_below old (instance alpha a)).
  { eapply symbolic_instance_ids_below_transfer with (old := old);
      [lia|exact A|].
    intros x X. exact (proj1 (proj2 Alpha) x X). }
  assert (EvalB : ids_below old (instance alpha b)).
  { eapply symbolic_instance_ids_below_transfer with (old := old);
      [lia|exact B|].
    intros x X. exact (proj1 (proj2 Alpha) x X). }
  assert (Store : RuleSearchFreshness.store_absent protected (store s)).
  { unfold s. simpl. split.
    - intros v _. apply StoreImpl.lookup_empty.
    - intros v t H. rewrite StoreImpl.lookup_empty in H. discriminate. }
  assert (TargetModel : store_model target (store s)).
  { unfold s. simpl. intros v t H.
    rewrite StoreImpl.lookup_empty in H. discriminate. }
  assert (Evaluated :
    instance target (instance alpha a) = instance target (instance alpha b)).
  { rewrite !(symbolic_satisfies_instance alpha target TargetAlpha).
    exact Equation. }
  destruct (symbolic_select_actual_local_mgu protected
    (instance alpha a) (instance alpha b) s symbolic_empty_normal target
    SW EvalA EvalB Below FA FB Store TargetScope TargetModel Evaluated)
    as [actual [Sout [unused [AW [U [ActualMGU [Absent [GammaFixed
      [UnusedScope [UnusedAbs UnusedFactor]]]]]]]]]].
  set (gamma := normal_substitution (store actual) Sout).
  assert (GammaMGU : symbolic_pair_mgu old (next_id actual) symbolic_identity
    (instance alpha a) (instance alpha b) gamma).
  { eapply symbolic_pair_mgu_initial_pointwise; [|exact ActualMGU].
    intros x. unfold s, symbolic_identity. simpl.
    apply symbolic_empty_normal_pointwise. }
  assert (Bound : old <= next_id actual) by exact (proj1 GammaMGU).
  assert (GammaCanon : symbolic_canonical_shape (next_id actual) gamma)
    by exact (proj1 (proj2 GammaMGU)).
  assert (CompCanon : symbolic_canonical_shape (next_id actual)
    (fun x => instance gamma (alpha x))).
  { unfold gamma. eapply symbolic_evaluated_actual_compose_canonical;
      [exact Bound|exact Alpha|exact GammaCanon|exact U]. }
  assert (CompMGU : symbolic_pair_mgu old (next_id actual) alpha a b
    (fun x => instance gamma (alpha x))).
  { eapply symbolic_evaluated_mgu_compose; eauto. }
  destruct CompMGU as [N [Canon [Abs [Solved Principal]]]].
  destruct (Principal target TargetScope TargetAlpha Equation)
    as [residual [ResidualScope [ResidualAbs Factor]]].
  exists (next_id actual), (fun x => instance gamma (alpha x)), residual.
  split.
  - split.
    + split; [exact N|]. split; [exact Canon|]. split; [exact Abs|].
      split; [exact Solved|exact Principal].
    + intros v V. rewrite Fixed by exact V. simpl. apply GammaFixed. exact V.
  - split; [exact ResidualScope|]. split; [exact ResidualAbs|].
    split; [exact Factor|].
    intros t FreshTerm. rewrite <- instance_compose.
    unfold gamma.
    rewrite (instance_normal_substitution (store actual)
      (normal_substitution (store actual) Sout)
      (fun x => normal_substitution_correct (store actual) Sout x)
      (instance alpha t) (normal_form (store actual) Sout (instance alpha t))
      (normal_form_correct (store actual) Sout (instance alpha t))).
    eapply RuleSearchFreshness.normal_absent;
      [apply normal_form_correct|exact FreshTerm|exact Absent].
Qed.

(** Отношение frame для двух оценок: защищённые имена не появляются ни в
    одном терме, чья входная оценка была свободна от них. Границы и
    конечность носителя терма отдельно не предполагаются. *)
Definition symbolic_frame_extension
    (protected : list variable) (initial out : variable -> runtime_term) : Prop :=
  forall t, RuleSearchFreshness.rt_absent protected (instance initial t) ->
    RuleSearchFreshness.rt_absent protected (instance out t).


(** Frame последовательно выполненных шагов сохраняется с тем же списком
    защищённых имён, не требуя равенства промежуточных оценок функций. *)
Lemma symbolic_frame_extension_trans :
  forall protected initial middle out,
    symbolic_frame_extension protected initial middle ->
    symbolic_frame_extension protected middle out ->
    symbolic_frame_extension protected initial out.
Proof.
  intros protected initial middle out First Second t T.
  apply Second, First, T.
Qed.

(** Свежий внутренний телескоп не пересекается с внешним защитным списком,
    который уже расположен ниже текущей границы. Все его имена попадают
    ниже расширенной границы и неподвижны для канонической входной оценки.
    Сравниваются полные пары имя–уровень; раздельность следует уже из ID. *)
Lemma symbolic_framed_nested_allocation :
  forall protected s level count initial,
    RuleSearchFreshness.vs_below protected (next_id s) ->
    symbolic_canonical_shape (next_id s) initial ->
    (forall v w, In v protected ->
      In w (fst (RP.allocate_fresh level count s)) -> v <> w) /\
    (forall w, In w (fst (RP.allocate_fresh level count s)) ->
      fst w < next_id (snd (RP.allocate_fresh level count s)) /\
      initial w = LVar w).
Proof.
  intros protected s level count initial Below Canon.
  pose proof (RP.allocate_fresh_bounds level count s) as Bounds.
  assert (Get : forall w, In w (fst (RP.allocate_fresh level count s)) ->
    next_id s <= fst w < next_id s + count /\ snd w = level).
  { intros w W. apply Forall_forall with (x := w) in Bounds; assumption. }
  split.
  - intros v w V W Equal. subst w.
    specialize (Below v V). specialize (Get v W). lia.
  - intros w W. specialize (Get w W) as [[Low High] Level].
    split.
    + rewrite RP.allocate_fresh_next. exact High.
    + apply (proj1 (proj2 (proj2 Canon))). exact Low.
Qed.

(** Сильный frame переносит отсутствие защищённых имён в образах всех
    незащищённых переменных. Условие на исходную оценку сформулировано
    поточечно, охватывает все уровни и не требует конечности её носителя. *)
Lemma symbolic_frame_extension_preserves_clean_images :
  forall protected initial out,
    symbolic_frame_extension protected initial out ->
    (forall x, ~ In x protected ->
      RuleSearchFreshness.rt_absent protected (initial x)) ->
    forall x, ~ In x protected ->
      RuleSearchFreshness.rt_absent protected (out x).
Proof.
  intros protected initial out Frame Clean x X.
  change (RuleSearchFreshness.rt_absent protected (instance out (LVar x))).
  apply Frame. change (RuleSearchFreshness.rt_absent protected (initial x)).
  now apply Clean.
Qed.

(** Точная символическая производная не вносит внешний frame, если её
    открытое заключение и видимые образы matcher свободны от frame, а
    входная оценка не вносила его в образы незащищённых имён и ответ
    сохраняет сильный frame. [close_many] может переставлять и закрывать
    имена, но не создаёт новых свободных логических имён.

    Условия свежести matcher и входных образов здесь явные; ниже они
    выводятся для представленного store случая. Это не доказательство
    существования framed-подвывода или полного [pure -> plus]. *)
Theorem symbolic_derived_strong_frame_fresh :
  forall B (env : environment B) q a (d : RF.clause B) vs ctx matching
    protected initial answer,
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.match_store_fresh protected matching ->
    (forall x, ~ In x protected ->
      RuleSearchFreshness.rt_absent protected (initial x)) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
        env q a d vs ctx).
Proof.
  intros B env q a d vs ctx matching protected initial answer
    D Match Clean Frame.
  assert (AnswerClean : forall x, ~ In x protected ->
    RuleSearchFreshness.rt_absent protected (answer x)).
  { eapply symbolic_frame_extension_preserves_clean_images; eauto. }
  assert (ImageClean : forall x, ~ In x protected ->
    RuleSearchFreshness.rt_absent protected
      (match StoreImpl.lookup x matching with
       | Some t => t | None => LVar x end)).
  { intros x X v V Occ.
    destruct (StoreImpl.lookup x matching) as [t|] eqn:L.
    - exact (Match x t L v V Occ).
    - inversion Occ; subst v. exact (X V). }
  unfold SG.symbolic_derived.
  apply RuleSearchFreshnessSupport.close_many_fresh.
  apply (proj2 (RuleSearchFreshnessSupport.sigma_subst_fresh protected)).
  - exact AnswerClean.
  - apply (proj2 (RuleSearchFreshnessSupport.sigma_subst_fresh protected)).
    + exact ImageClean.
    + exact D.
Qed.

(** Для канонического входа, представленного фактическим свежим store,
    необходимые свежесть открытого заключения и образов matcher выводятся
    из самой успешной подготовки. Внешний frame ниже текущей границы;
    исходные запрос, посылка, заключение и окружение свежи относительно
    него, а store не содержит его ни в ключах, ни в значениях.

    Полученная производная использует произвольный символический ответ,
    сохраняющий сильный frame, без требования существования фактического
    ответа запроса. Это представленный store случай; утверждение не
    переносит автоматически свежесть matcher на произвольную каноническую
    оценку с бесконечной поддержкой. *)
Theorem symbolic_derived_prepared_store_frame_fresh :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) ctx initial vs a' d' matching
    protected answer,
    RS.state_wf s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RuleSearchFreshness.store_absent protected (store s) ->
    RuleSearchFreshness.vs_below protected (next_id s) ->
    RuleSearchFreshness.goal_fresh protected q ->
    RuleSearchFreshness.goal_fresh protected a ->
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.env_fresh protected env ->
    SC.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx).
Proof.
  intros B level s Sin env q n a d ctx initial vs a' d' matching
    protected answer SW Canon Same Store Below Q A D Env Prep Frame.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual; eauto. }
  destruct (RuleSearchFreshnessSupport.prepare_opened_fresh B level s Sin
    env q n a d vs a' d' matching (snd (RP.allocate_fresh level n s))
    protected ActualPrep Below A D) as [OpenA OpenD].
  assert (Match : RuleSearchFreshness.match_store_fresh protected matching).
  { eapply RuleSearchFreshnessSupport.prepare_match_store_absent;
      eauto. }
  assert (Normal : symbolic_canonical_shape (next_id s)
    (normal_substitution (store s) Sin)).
  { destruct SW as [Fresh [_ Scoped]].
    apply symbolic_canonical_shape_from_store; assumption. }
  assert (Pointwise : forall x,
    initial x = normal_substitution (store s) Sin x).
  { eapply symbolic_canonical_same_pointwise; eauto. }
  assert (Clean : forall x, ~ In x protected ->
    RuleSearchFreshness.rt_absent protected (initial x)).
  { intros x X. rewrite Pointwise.
    eapply RuleSearchFreshness.normal_absent.
    - apply normal_substitution_correct.
    - intros v V Occ. inversion Occ; subst v. contradiction.
    - exact Store. }
  eapply symbolic_derived_strong_frame_fresh; eauto.
Qed.

(** Полностью store-free часть подготовки для внешнего frame: если
    оценённый закрытый запрос свеж, то видимые образы точного полного
    matcher свежи; открытие заключения свежим вложенным телескопом также
    сохраняет свежесть. Здесь не требуется представимость [initial]
    конкретным store, и успешная подготовка не заменяется гипотезой
    существования ответа запроса. *)
Lemma symbolic_prepare_outer_frame_fresh :
  forall B old level (initial : variable -> runtime_term)
    (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' matching protected,
    RuleSearchFreshness.vs_below protected old ->
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.goal_fresh protected
      (RD.sigma_subst_goal initial (RP.close_goal env q)) ->
    SC.symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', matching) ->
    RuleSearchFreshness.clause_fresh protected d' /\
    RuleSearchFreshness.match_store_fresh protected matching.
Proof.
  intros B old level initial env q n a d vs a' d' matching protected
    Below D Query Prep.
  unfold SC.symbolic_prepare in Prep.
  destruct (RuleMatchingSyntax.match_goal_full closed_environment
    RP.empty_binder_eq (SC.symbolic_fresh old level n)
    (RD.sigma_subst_goal initial
      (RP.close_goal env
        (RI.open_telescope_goal (Cst 0)
          (map (fun x => LVar x) (SC.symbolic_fresh old level n)) n a)))
    (RD.sigma_subst_goal initial (RP.close_goal env q)) StoreImpl.empty)
    as [sigma|] eqn:Match; try discriminate.
  inversion Prep; subst vs a' d' matching.
  split.
  - apply RuleSearchFreshnessSupport.open_telescope_clause_fresh.
    + intros v V Occ. inversion Occ.
    + apply Forall_forall. intros t T.
      apply in_map_iff in T. destruct T as [w [E W]]. subst t.
      intros v V Occ. inversion Occ; subst v.
      specialize (Below w V).
      unfold SC.symbolic_fresh in W.
      apply in_map_iff in W. destruct W as [i [E I]].
      subst w. simpl in Below. lia.
    + exact D.
  - assert (Good :
      RuleMatchingSyntaxFullInvariant.store_good
        (fun x => ~ In x protected) (fun _ => True) sigma).
    { eapply RuleMatchingSyntaxFullInvariant.match_closed_goal_good.
      - exact Match.
      - apply (proj2 (proj1 RuleSearchFreshnessSupport.formula_good_fresh
          _ _ _)). exact Query.
      - intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate. }
    intros x t L.
    apply (proj2 (RuleSearchFreshness.rt_absent_support protected t)).
    change (RuleSearchFreshness.term_fresh protected t).
    apply (proj1 (RuleSearchFreshnessSupport.term_good_fresh _ _ _)).
    now apply (Good x t).
Qed.

(** Свежесть точной производной без store при той же успешной
    символической подготовке. Помимо сильного frame явно используется
    чистота входных образов вне frame и оценённого закрытого запроса:
    в полной индукции ещё необходимо вывести эти условия для каждого
    вложенного узла из исходного инварианта контекста и окружения. *)
Theorem symbolic_derived_store_free_prepared_frame_fresh :
  forall B old level (initial : variable -> runtime_term)
    (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    ctx vs a' d' matching protected answer,
    RuleSearchFreshness.vs_below protected old ->
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.goal_fresh protected
      (RD.sigma_subst_goal initial (RP.close_goal env q)) ->
    SC.symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', matching) ->
    (forall x, ~ In x protected ->
      RuleSearchFreshness.rt_absent protected (initial x)) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx).
Proof.
  intros B old level initial env q n a d ctx vs a' d' matching protected
    answer Below D Query Prep Clean Frame.
  destruct (symbolic_prepare_outer_frame_fresh B old level initial env q n a d
    vs a' d' matching protected Below D Query Prep) as [OpenD Match].
  eapply symbolic_derived_strong_frame_fresh; eauto.
Qed.

(** Свежесть оценённого закрытого запроса следует из свежести исходного
    запроса и всех значений его лексического окружения, а также чистоты
    образов входной оценки вне frame. Перевод закрытия и последующая
    подстановка проходят по полному взаимному синтаксису, включая вложенные
    правила; никакой фактический store или ответ поиска не используется. *)
Lemma symbolic_closed_query_strong_frame_fresh :
  forall B (env : environment B) (q : RF.goal B) initial protected,
    RuleSearchFreshness.goal_fresh protected q ->
    RuleSearchFreshness.env_fresh protected env ->
    (forall x, ~ In x protected ->
      RuleSearchFreshness.rt_absent protected (initial x)) ->
    RuleSearchFreshness.goal_fresh protected
      (RD.sigma_subst_goal initial (RP.close_goal env q)).
Proof.
  intros B env q initial protected Q Env Clean.
  apply (proj1 (RuleSearchFreshnessSupport.sigma_subst_fresh protected)).
  - exact Clean.
  - apply (proj1 (proj1 RuleSearchFreshnessSupport.formula_good_fresh _ _ _)).
    unfold RP.close_goal.
    eapply (proj1 RuleMatchingSyntaxFullInvariant.subst_binders_formulas_good
      B q).
    + intros b. apply (proj2 (RuleSearchFreshnessSupport.term_good_fresh _ _ _)).
      unfold RuleSearchFreshness.term_fresh.
      exact (proj1 (RuleSearchFreshness.rt_absent_support protected (env b))
        (Env b)).
    + apply (proj2 (proj1 RuleSearchFreshnessSupport.formula_good_fresh _ _ _)).
      exact Q.
Qed.

(** В результате свежесть символической производной полностью выводится
    из успешной store-free подготовки, свежих исходного запроса,
    заключения и окружения и поддерживаемого сильного frame. Условия
    чистоты входной оценки и frame остаются индукционным инвариантом, а не
    новым требованием к пользователю; существование такого вывода ещё не
    утверждается этой леммой. *)
Corollary symbolic_derived_source_frame_fresh :
  forall B old level (initial : variable -> runtime_term)
    (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    ctx vs a' d' matching protected answer,
    RuleSearchFreshness.vs_below protected old ->
    RuleSearchFreshness.goal_fresh protected q ->
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.env_fresh protected env ->
    SC.symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', matching) ->
    (forall x, ~ In x protected ->
      RuleSearchFreshness.rt_absent protected (initial x)) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx).
Proof.
  intros B old level initial env q n a d ctx vs a' d' matching protected
    answer Below Q D Env Prep Clean Frame.
  eapply symbolic_derived_store_free_prepared_frame_fresh; eauto.
  eapply symbolic_closed_query_strong_frame_fresh; eauto.
Qed.

(** Повторное применение оценки ответа к уже построенной символической
    производной также не вносит защищённые имена: исходный сильный frame
    переносит чистоту образов, а подстановка сохраняет свежесть полного
    синтаксиса. Мост [bridge_translate_sigma_subst] позволяет затем
    переписать эту формулу как перевод с чистой подстановкой. *)
Corollary symbolic_derived_strong_frame_after_answer :
  forall B (env : environment B) q a (d : RF.clause B) vs ctx matching
    protected initial answer,
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.match_store_fresh protected matching ->
    (forall x, ~ In x protected ->
      RuleSearchFreshness.rt_absent protected (initial x)) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (RD.sigma_subst_clause answer
        (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
          env q a d vs ctx)).
Proof.
  intros B env q a d vs ctx matching protected initial answer
    D Match Clean Frame.
  apply (proj2 (RuleSearchFreshnessSupport.sigma_subst_fresh protected)).
  - eapply symbolic_frame_extension_preserves_clean_images; eauto.
  - eapply symbolic_derived_strong_frame_fresh; eauto.
Qed.

(** Усиленный атомарный MGU хранит и неподвижность защищённых имён, и
    сохранение их отсутствия во всех входных термах. *)
Definition symbolic_strong_framed_mgu old new initial a b protected out : Prop :=
  symbolic_framed_pair_mgu old new initial a b protected out /\
  symbolic_frame_extension protected initial out.




(** Достаточное условие неподвижности свежих имён: подстановка тождественна
    на всех идентификаторах начиная с прежней границы, без ограничений
    на образы более старых имён. *)
Lemma symbolic_fresh_fixed_above :
  forall old level count (alpha : variable -> runtime_term),
    (forall x, old <= fst x -> alpha x = LVar x) ->
    forall x, In x (SC.symbolic_fresh old level count) -> alpha x = LVar x.
Proof.
  intros old level count alpha Fixed x InX.
  unfold SC.symbolic_fresh in InX.
  apply in_map_iff in InX as [i [<- InI]].
  apply Fixed. simpl. lia.
Qed.


(** Правая единица композиции задаётся поточечно, не равенством функций. *)
Lemma symbolic_initial_identity_composition :
  forall (alpha : variable -> runtime_term) x,
    instance (fun y => LVar y) (alpha x) = alpha x.
Proof. intros; apply instance_identity. Qed.
