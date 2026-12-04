From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Cover.HMCover
  HM.Cover.HMCoverCaptured HM.Cover.HMCoverGeneralization
  HM.Constraints.HMConstraintsWitness
  HM.Program.HMProgramMatchingControl HM.Program.HMProgramMatching
  HM.Invariant.HMInvariantMatcher
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGUFrame
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicSupport
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport.
Require Rule.RuleFormulas Rule.Preparation.RulePreparation
  Rule.MatchingSyntax.RuleMatchingSyntax.
Require Rule.Preparation.RulePreparationSymbolic.
Require Utils.
Require Import Substitution.SubstitutionCanonical.

Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module RF := RuleFormulas.
Module RP := RulePreparation.

(** * Жёсткая специализация незаполненных имён окружения [let]

    В отличие от произвольной подстановки, заполнение дыр термами без
    логических имён не сливает оставшиеся свободные переменные. Поэтому
    оно лишь удаляет элементы из списков поддержек. Ниже устанавливается
    локальное свойство производной для построения открытого протокола в
    [HMInvariantOpenEnv]. Оно не сравнивает трассы поиска с разными
    входными хранилищами. Жёсткость означает отсутствие логических
    имён; eigen-имена не запрещаются. *)

(** ** Поддержка жёсткого заполнения и неизменность телескопа *)

(** Ограничение подстановки заранее выбранным конечным списком имён. *)
Definition open_context_ground_on (xs : list variable)
    (rho : variable -> runtime_term) : variable -> runtime_term :=
  hm_cover_parallel xs symbolic_identity rho.

(** Если образ терма жёсткий, образ каждого его логического листа также
    жёсткий. Жёсткие термы здесь могут содержать eigen-имена. *)
Lemma open_context_ground_image_support : forall t rho,
    term_logical_support (subst_logical rho t) = [] ->
    forall x, In x (term_logical_support t) ->
    term_logical_support (rho x) = [].
Proof.
  intros t rho Ground x InX.
  rewrite symbolic_instance_support_flat_map in Ground.
  destruct (term_logical_support (rho x)) as [|y ys] eqn:Image; auto.
  exfalso.
  assert (Member : In y (flat_map
    (fun z => term_logical_support (rho z)) (term_logical_support t))).
  { apply in_flat_map. exists x. split; [exact InX|].
    change (In y (term_logical_support (rho x))). rewrite Image. now left. }
  rewrite Ground in Member. contradiction.
Qed.

(** Заполнение только логических листьев среды достаточно для получения
    выбранного жёсткого экземпляра, остальные имена не меняются. *)
Lemma open_context_ground_on_term : forall t rho,
    subst_logical (open_context_ground_on (term_logical_support t) rho) t =
    subst_logical rho t.
Proof.
  intros t rho. apply hm_fact_instance_support. intros x Member.
  unfold open_context_ground_on, hm_cover_parallel.
  destruct (in_dec variable_eq_dec x (term_logical_support t)); tauto.
Qed.

(** После жёсткого заполнения поддержка теряется только на выбранных
    именах; относительный порядок и кратность других имён сохраняются. *)
Local Lemma open_context_support_minus : forall holes rho xs,
    (forall x, In x holes -> term_logical_support (rho x) = []) ->
    flat_map (fun x => term_logical_support
      (open_context_ground_on holes rho x)) xs =
    RD.list_minus xs holes.
Proof.
  intros holes rho xs Ground. induction xs as [|x xs IH]; [reflexivity|].
  unfold Utils.list_minus in *.
  cbn [flat_map filter]. rewrite IH.
  unfold open_context_ground_on, hm_cover_parallel at 1.
  destruct (in_dec variable_eq_dec x holes) as [InX|NotX]; simpl.
  - now rewrite Ground.
  - reflexivity.
Qed.

(** Специализация только захваченных имён не изменяет вычисленный
    телескоп. Свежие имена matcher не специализируются. *)
Theorem open_context_quantified_ground_captured :
    forall B (env : environment B) q a d vs matching ctx theta holes rho,
    (forall x, In x holes -> term_logical_support (rho x) = []) ->
    incl holes (hm_cover_captured theta env a d vs) ->
    let theta' := fun x => subst_logical (open_context_ground_on holes rho)
      (theta x) in
    hm_cover_quantified theta' matching env q a d vs ctx =
    hm_cover_quantified theta matching env q a d vs ctx.
Proof.
  intros B env q a d vs matching ctx theta holes rho Ground Captured.
  cbn zeta. unfold hm_cover_quantified, hm_cover_captured.
  rewrite !(proj1 symbolic_formula_support_compose),
    (proj2 symbolic_formula_support_compose), symbolic_context_support_compose.
  rewrite !open_context_support_minus by exact Ground.
  assert (KeepVS : RD.list_minus vs holes = vs).
  { apply Utils.list_minus_disjoint. intros x InX Hole.
    apply Captured, RD.list_minus_spec in Hole. tauto. }
  rewrite <- Utils.list_minus_app.
  rewrite <- KeepVS at 1.
  rewrite !Utils.list_minus_common_removal.
  assert (KeepGeneral : forall x, In x
    (RD.list_minus
      (RD.list_minus (SG.symbolic_goal_support theta env q)
        (SG.symbolic_context_support theta ctx))
      (RD.list_minus (SG.symbolic_goal_support theta env a ++
         SG.symbolic_clause_support theta env d) vs)) -> ~ In x holes).
  { intros x General Hole. apply RD.list_minus_spec in General.
    apply Captured in Hole. exact (proj2 General Hole). }
  rewrite Utils.list_minus_disjoint by exact KeepGeneral. reflexivity.
Qed.

(** Все логические дыры фактической среды [let] входят в захваченную
    поддержку. Это не требует закрытого выражения или закрытого типа:
    нужно лишь, чтобы свежий параметр matcher не встретился в среде. *)
Lemma open_context_prepared_let_environment_captured :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching theta,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
      Some (vs, a', d', matching) ->
    ~ In (old, level) (term_logical_support
      (subst_logical theta (apply_bound_env env v3))) ->
    incl (term_logical_support (subst_logical theta (apply_bound_env env v3)))
      (hm_cover_captured theta env a' d' vs).
Proof.
  intros B env old level alpha vs a' d' matching theta Prepare Fresh.
  destruct (hm_cover_prepare_let_open_exact B env old level alpha vs a' d'
    matching Prepare) as (Slots & Premise & Fact). subst vs a' d'.
  intros x InX. unfold hm_cover_captured. apply RD.list_minus_spec.
  split.
  - unfold typeof, binding_fact, args3.
     cbn [RuleSupport.goal_support_by RuleSupport.clause_support_by
        Terms.term_fold].
    apply in_or_app. left. apply in_or_app. right.
    apply in_or_app. left. exact InX.
  - intros [<-|[]]. contradiction.
Qed.

(** При успешной подготовке буквального [let] специализация ровно дыр
    текущего образа среды до [hm_names keys] оставляет неизменным
    весь список кванторов фактической производной. *)
Theorem open_context_prepared_let_ground_names_quantified :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching theta rho ctx keys,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
      Some (vs, a', d', matching) ->
    let ns := subst_logical theta (apply_bound_env env v3) in
    ~ In (old, level) (term_logical_support ns) ->
    subst_logical rho ns = hm_names keys ->
    let ground := open_context_ground_on (term_logical_support ns) rho in
    let theta' := fun x => subst_logical ground (theta x) in
    hm_cover_quantified theta' (fun x => Store.StoreImpl.lookup x matching)
      env (@hm_cover_let_query B) a' d' vs ctx =
    hm_cover_quantified theta (fun x => Store.StoreImpl.lookup x matching)
      env (@hm_cover_let_query B) a' d' vs ctx.
Proof.
  intros B env old level alpha vs a' d' matching theta rho ctx keys Prepare.
  cbn zeta. intros Fresh Names.
  apply open_context_quantified_ground_captured.
  - apply open_context_ground_image_support.
    rewrite Names. apply hm_cover_names_logical_empty.
  - eapply open_context_prepared_let_environment_captured; eauto.
Qed.

(** ** Коммутация жёсткой специализации с закрытием телескопа *)

(** Закрытие логического имени, которого нет в runtime-терме, не меняет
    терм: оно только меняет тип его неиспользуемых связанных имён. *)
Local Lemma open_context_close_lift_avoids :
    forall (t : runtime_term) B x (sh : B -> option B) ms,
    ~ In x (term_logical_support t) ->
    RD.closeTerm x sh ms (lift_runtime t) = lift_runtime t.
Proof.
  unfold RuleClosing.closeTerm, term_logical_support.
  intros t. induction t as [y|y|[]|c|a IHa b IHb];
    intros B x sh ms Avoid; simpl in *; try reflexivity.
  - destruct (variable_eq_dec y x); [subst y; tauto|reflexivity].
  - f_equal; [apply IHa|apply IHb]; rewrite in_app_iff in Avoid; tauto.
Qed.

(** Если специализация фиксирует закрываемое имя, а остальные либо
    фиксирует, либо заменяет жёстко, она коммутирует с закрытием терма. *)
Local Lemma open_context_close_term_ground :
    forall B (t : term B) x (sh : B -> option B) (ms : RD.mstream B) sigma,
    (forall y, sigma y = LVar y \/ term_logical_support (sigma y) = []) ->
    sigma x = LVar x ->
    RD.closeTerm x sh ms (solution_term sigma t) =
    solution_term sigma (RD.closeTerm x sh ms t).
Proof.
  intros B t. induction t as [y|y|b|c|a IHa b IHb];
    intros x sh ms sigma Ground Fixed;
    cbn [solution_term RuleClosing.closeTerm term_fold]; try reflexivity.
  - change (RD.closeTerm x sh ms (lift_runtime (sigma y)) =
      solution_term sigma
        (if variable_eq_dec y x then BVar (ms 0) else LVar y)).
    destruct (variable_eq_dec y x) as [->|Ne].
    + rewrite Fixed.
      change ((if variable_eq_dec x x then BVar (ms 0) else LVar x) =
        BVar (ms 0)).
      destruct (variable_eq_dec x x); congruence.
    + change (RD.closeTerm x sh ms (lift_runtime (sigma y)) =
        lift_runtime (sigma y)).
      destruct (Ground y) as [Same|Closed].
      * rewrite Same.
        change ((if variable_eq_dec y x then BVar (ms 0) else LVar y) =
          LVar y).
        destruct (variable_eq_dec y x); [contradiction|reflexivity].
      * apply open_context_close_lift_avoids. rewrite Closed. tauto.
  - f_equal; auto.
Qed.

(** Индукция по фактному телескопу даёт ту же перестановку для одной
    операции закрытия. Здесь нет тел, импликаций или вложенных правил. *)
Local Lemma open_context_close_fact_ground :
    forall B (d : RF.clause B) x sh ms sigma,
    hm_matching_fact_clause d ->
    (forall y, sigma y = LVar y \/ term_logical_support (sigma y) = []) ->
    sigma x = LVar x ->
    RD.closeCen x sh ms (RD.sigma_subst_clause sigma d) =
    RD.sigma_subst_clause sigma (RD.closeCen x sh ms d).
Proof.
  intros B d. induction d; intros x sh ms sigma Fact Ground Fixed;
    cbn [hm_matching_fact_clause] in Fact; try contradiction; simpl.
  - f_equal. now apply open_context_close_term_ground.
  - f_equal. now apply IHd.
  - destruct Fact. f_equal; auto.
Qed.

(** Жёсткая подстановка, фиксирующая имена телескопа, проходит через
    последовательное закрытие фактной клаузы. *)
Local Lemma open_context_close_many_ground :
    forall xs B (d : RF.clause B) sigma,
    hm_matching_fact_clause d ->
    (forall y, sigma y = LVar y \/ term_logical_support (sigma y) = []) ->
    (forall y, In y xs -> sigma y = LVar y) ->
    RD.close_many xs (RD.sigma_subst_clause sigma d) =
    RD.sigma_subst_clause sigma (RD.close_many xs d).
Proof.
  intros xs. induction xs as [|x xs IH]; intros B d sigma Fact Ground Fixed.
  - reflexivity.
  - change (RF.DForall (RD.close_body x
        (RD.close_many xs (RD.sigma_subst_clause sigma d))) =
      RF.DForall (RD.sigma_subst_clause sigma
        (RD.close_body x (RD.close_many xs d)))).
    f_equal.
    rewrite IH by (try exact Fact; try exact Ground; auto with datatypes).
    apply open_context_close_fact_ground.
    + now apply hm_matching_fact_close_many.
    + exact Ground.
    + apply Fixed. now left.
Qed.

(** Жёсткое заполнение логических дыр среды буквального [let] совместимо
    уже с самой производной, а не только с её списком кванторов. В обеих
    ветвях используется один результат matcher; тип её головы вычисляется
    из одного старого слота. Равенство синтаксическое. *)
Theorem open_context_prepared_let_ground_names_derived :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching slot theta rho ctx keys,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
      Some (vs, a', d', matching) ->
    (forall v, In v vs -> Store.StoreImpl.lookup v matching =
      Some (LVar slot)) ->
    let ns := subst_logical theta (apply_bound_env env v3) in
    ~ In (old, level) (term_logical_support ns) ->
    subst_logical rho ns = hm_names keys ->
    let ground := open_context_ground_on (term_logical_support ns) rho in
    let theta' := fun x => subst_logical ground (theta x) in
    let derive theta := SG.symbolic_derived theta
      (fun x => Store.StoreImpl.lookup x matching)
      env (@hm_cover_let_query B) a' d' vs ctx in
    derive theta' = RD.sigma_subst_clause ground (derive theta).
Proof.
  intros B env old level alpha vs a' d' matching slot theta rho ctx keys
    Prepare Matcher. cbn beta zeta. intros Fresh Names.
  pose proof (open_context_prepared_let_ground_names_quantified
    B env old level alpha vs a' d' matching theta rho ctx keys
    Prepare Fresh Names) as Same.
  pose proof (open_context_prepared_let_environment_captured
    B env old level alpha vs a' d' matching theta Prepare Fresh) as Captured.
  rewrite !hm_cover_prepared_derived_binding_exact
    with (old := old) (level := level) (alpha := alpha) (slot := slot)
    by assumption.
  cbn zeta in Same. rewrite Same.
  set (ns := subst_logical theta (apply_bound_env env v3)).
  set (ground := open_context_ground_on (term_logical_support ns) rho).
  assert (TypeEq :
    @binding_fact (hm_cover_let_binders B) v1
      (lift_runtime (subst_logical ground (theta slot))) =
    RD.sigma_subst_clause ground (binding_fact v1 (lift_runtime (theta slot)))).
  { cbn [binding_fact v1 RD.sigma_subst_clause solution_term].
    now rewrite solution_term_lift_runtime. }
  cbn beta.
  eapply eq_trans; [apply f_equal; exact TypeEq|].
  apply open_context_close_many_ground.
  - exact I.
  - intros x. unfold ground, open_context_ground_on, hm_cover_parallel.
    destruct (in_dec variable_eq_dec x (term_logical_support ns))
      as [InX|NotX]; [right|now left].
    apply (open_context_ground_image_support ns rho); [|exact InX].
    unfold ns.
    rewrite Names. apply hm_cover_names_logical_empty.
  - intros x Quantified.
    unfold ground, open_context_ground_on, hm_cover_parallel.
    destruct (in_dec variable_eq_dec x (term_logical_support ns))
      as [InX|NotX]; [|reflexivity].
    exfalso. apply (hm_cover_captured_not_quantified
      _ theta (fun y => Store.StoreImpl.lookup y matching)
      env (@hm_cover_let_query B) a' d' vs ctx x);
      [now apply Captured|exact Quantified].
Qed.


(** ** Каноничность и уточнение после заполнения среды *)

(** Подстановка не меняет терм без логических листьев. *)
Local Lemma open_context_ground_fixed : forall t rho,
    term_logical_support t = [] -> subst_logical rho t = t.
Proof.
  intros t rho Ground. rewrite <- (subst_logical_identity t) at 2.
  apply hm_fact_instance_support. now rewrite Ground.
Qed.

(** Если подстановка фиксирует весь терм, она фиксирует каждый его
    логический лист. Это синтаксический факт о свободной алгебре термов. *)
Local Lemma open_context_instance_fixed_leaf : forall t rho,
    subst_logical rho t = t ->
    forall x, In x (term_logical_support t) -> rho x = LVar x.
Proof.
  induction t as [y|y|[]|c|a IHa b IHb]; intros rho Fixed x Member;
    simpl in *; try contradiction.
  - destruct Member as [<-|[]]. exact Fixed.
  - injection Fixed as A B. apply in_app_or in Member as [InA|InB]; eauto.
Qed.

(** В образе входного терма все идентификаторы образа каждого
    логического листа остаются видимыми. *)
Local Lemma open_context_instance_leaf_below : forall t rho old,
    ids_below old (subst_logical rho t) ->
    forall x, In x (term_logical_support t) -> ids_below old (rho x).
Proof.
  induction t as [y|y|[]|c|a IHa b IHb]; intros rho old Below x Member;
    cbn [subst_logical term_fold] in *; try contradiction.
  - destruct Member as [<-|[]]. exact Below.
  - apply ids_below_pair in Below as [A B].
    apply in_app_or in Member as [InA|InB]; eauto.
Qed.

(** Подстановка сохраняет границу, если старые переменные имеют старые
    образы. Для термов за границей ничего не утверждается. *)
Local Lemma open_context_instance_below : forall t rho old,
    ids_below old t ->
    (forall x, fst x < old -> ids_below old (rho x)) ->
    ids_below old (subst_logical rho t).
Proof.
  induction t as [x|x|[]|c|a IHa b IHb]; intros rho old Below Bound;
    cbn [subst_logical] in *; try exact Below.
  - apply Bound, Below. now left.
  - apply ids_below_pair in Below as [A B].
    apply ids_below_pair. split; eauto.
Qed.

(** Целевая оценка поглощает своё ограничение жёстким заполнением:
    изменяемый образ больше не содержит логических имён. *)
Lemma open_context_ground_on_absorbed : forall holes rho,
    (forall x, In x holes -> term_logical_support (rho x) = []) ->
    guided_absorbs rho (open_context_ground_on holes rho).
Proof.
  intros holes rho Ground x. unfold open_context_ground_on, hm_cover_parallel.
  destruct (in_dec variable_eq_dec x holes) as [InX|NotX]; [|reflexivity].
  apply open_context_ground_fixed, Ground; exact InX.
Qed.

(** Заполнение дыр нормального образа сырой среды сохраняет каноническую
    форму на той же границе и оба поглощения: новый вход поглощает
    прежний, а целевое решение поглощает новый. Результат не зависит от
    алгоритма унификации и применим к входу и к ответу запроса [let]. *)
Theorem open_context_ground_canonical :
    forall old theta rho ns rigid,
    symbolic_canonical_shape old theta ->
    guided_absorbs rho theta -> scoped_instance rho ->
    ids_below old ns -> ids_below old rigid ->
    term_logical_support rigid = [] -> subst_logical rho ns = rigid ->
    let holes := term_logical_support (subst_logical theta ns) in
    let ground := open_context_ground_on holes rho in
    let theta' := fun x => subst_logical ground (theta x) in
    symbolic_canonical_shape old theta' /\
    guided_absorbs theta' theta /\ guided_absorbs rho theta' /\
    subst_logical theta' ns = rigid.
Proof.
  intros old theta rho ns rigid [Theta [Bound [Fresh Idem]]]
    Abs Scoped NsBelow RigidBelow Rigid Names. cbn zeta.
  set (current := subst_logical theta ns).
  set (holes := term_logical_support current).
  set (ground := open_context_ground_on holes rho).
  assert (Image : subst_logical rho current = rigid).
  { unfold current. rewrite subst_logical_compose.
    rewrite (symbolic_runtime_instance_pointwise _ _ Abs). exact Names. }
  assert (Ground : forall x, In x holes -> term_logical_support (rho x) = []).
  { apply (open_context_ground_image_support current rho).
    now rewrite Image. }
  assert (CurrentBelow : ids_below old current).
  { unfold current. now apply open_context_instance_below. }
  assert (HoleBelow : forall x, In x holes -> fst x < old).
  { intros x X. apply CurrentBelow. eapply occurs_id_in_term_ids.
    now apply (proj1 (Terms.runtime_support_occurs _ _)). }
  assert (GroundScoped : scoped_instance ground).
  { intros x. unfold ground, open_context_ground_on, hm_cover_parallel.
    destruct (in_dec variable_eq_dec x holes);
      [apply Scoped|apply scoped_identity]. }
  assert (GroundBelow : forall x, fst x < old -> ids_below old (ground x)).
  { intros x Old. unfold ground, open_context_ground_on, hm_cover_parallel.
    destruct (in_dec variable_eq_dec x holes) as [InX|NotX].
    - eapply (open_context_instance_leaf_below current rho); [|exact InX].
      now rewrite Image.
    - intros i [<-|[]]. exact Old. }
  assert (GroundAbs : guided_absorbs rho ground).
  { now apply open_context_ground_on_absorbed. }
  split.
  - split; [now apply scoped_instance_compose|]. split.
    + intros x Old. apply open_context_instance_below; auto.
    + split.
      * intros x New. rewrite Fresh by exact New. simpl.
        unfold ground, open_context_ground_on, hm_cover_parallel.
        destruct (in_dec variable_eq_dec x holes) as [InX|NotX]; [|reflexivity].
        pose proof (HoleBelow x InX). lia.
      * intros x. rewrite <- (subst_logical_identity (subst_logical ground (theta x)))
          at 2.
        apply hm_fact_instance_support. intros y Member.
        rewrite symbolic_instance_support_flat_map in Member.
        unfold ground in Member. rewrite open_context_support_minus in Member
          by exact Ground. apply RD.list_minus_spec in Member as [InY Keep].
        rewrite (open_context_instance_fixed_leaf _ _ (Idem x) y InY).
        simpl. unfold ground, open_context_ground_on, hm_cover_parallel,
          symbolic_identity.
        destruct (in_dec variable_eq_dec y holes); congruence.
  - split.
    + intros x. rewrite <- subst_logical_compose, Idem. reflexivity.
    + split.
      * intros x. rewrite subst_logical_compose.
        rewrite (symbolic_runtime_instance_pointwise _ _ GroundAbs).
        apply Abs.
      * rewrite <- subst_logical_compose. change (subst_logical ground current = rigid).
        unfold ground, holes. now rewrite open_context_ground_on_term.
Qed.


(** Равенство экземпляров одного терма отражает поточечное равенство
    подстановок на его логических листьях. *)
Local Lemma open_context_instance_equal_leaf : forall t rho sigma,
    subst_logical rho t = subst_logical sigma t ->
    forall x, In x (term_logical_support t) -> rho x = sigma x.
Proof.
  induction t as [y|y|[]|c|a IHa b IHb]; intros rho sigma Same x Member;
    simpl in *; try contradiction.
  - destruct Member as [<-|[]]. exact Same.
  - injection Same as A B. apply in_app_or in Member as [InA|InB]; eauto.
Qed.

(** Две оценки, согласные на жёстком экземпляре среды, согласны на всех
    её дырках. Поэтому одна оценка поглощает жёсткое заполнение другой. *)
Lemma open_context_ground_on_absorbed_by : forall t rho sigma,
    term_logical_support (subst_logical rho t) = [] ->
    subst_logical sigma t = subst_logical rho t ->
    guided_absorbs sigma
      (open_context_ground_on (term_logical_support t) rho).
Proof.
  intros t rho sigma Ground Same x.
  unfold open_context_ground_on, hm_cover_parallel.
  destruct (in_dec variable_eq_dec x (term_logical_support t)) as [X|X];
    [|reflexivity].
  rewrite open_context_ground_fixed; [|eapply open_context_ground_image_support;
    eauto].
  symmetry. eapply open_context_instance_equal_leaf; eauto.
Qed.

(** Если слабый ответ уточняет слабый вход, их жёсткие специализации к
    одному окружению уточняют друг друга. Остаточная оценка ответа
    продолжает факторизовать любую прежде факторизованную цель. *)
Theorem open_context_ground_refinement :
    forall old ns rigid theta mu rho sigma,
    ids_below old ns ->
    RulePreparationSymbolicInterface.symbolic_factor old mu theta mu ->
    subst_logical rho (subst_logical theta ns) = rigid ->
    subst_logical sigma (subst_logical mu ns) = rigid ->
    term_logical_support rigid = [] ->
    let ground_theta :=
      open_context_ground_on (term_logical_support (subst_logical theta ns)) rho in
    let ground_mu :=
      open_context_ground_on (term_logical_support (subst_logical mu ns)) sigma in
    let theta' := fun x => subst_logical ground_theta (theta x) in
    let mu' := fun x => subst_logical ground_mu (mu x) in
    RulePreparationSymbolicInterface.symbolic_factor old mu' theta' mu' /\
    (forall p pi,
      RulePreparationSymbolicInterface.symbolic_factor p pi mu sigma ->
      RulePreparationSymbolicInterface.symbolic_factor p pi mu' sigma).
Proof.
  intros old ns rigid theta mu rho sigma Below Refine ThetaRho MuSigma Rigid.
  cbn zeta.
  set (g := open_context_ground_on (term_logical_support (subst_logical theta ns))
    rho).
  set (h := open_context_ground_on (term_logical_support (subst_logical mu ns))
    sigma).
  set (mu' := fun x => subst_logical h (mu x)).
  assert (Refine' : forall x, fst x < old ->
    subst_logical mu' (theta x) = mu' x).
  { intros x X. unfold mu'. rewrite <- subst_logical_compose, (Refine x X).
    reflexivity. }
  assert (Same : subst_logical mu' (subst_logical theta ns) =
    subst_logical rho (subst_logical theta ns)).
  { rewrite (subst_logical_compose mu' theta ns).
    pose proof (subst_logical_same_below old _ mu' ns Below Refine') as Match.
    etransitivity; [exact Match|].
    rewrite ThetaRho. unfold mu'. rewrite <- subst_logical_compose.
    unfold h. now rewrite open_context_ground_on_term. }
  assert (AbsG : guided_absorbs mu' g).
  { apply open_context_ground_on_absorbed_by.
    - now rewrite ThetaRho.
    - exact Same. }
  assert (AbsH : guided_absorbs sigma h).
  { apply open_context_ground_on_absorbed_by.
    - now rewrite MuSigma.
    - reflexivity. }
  split.
  - intros x X. rewrite subst_logical_compose.
    rewrite (symbolic_runtime_instance_pointwise _ _ AbsG). now apply Refine'.
  - intros p pi Factor x X. unfold mu'. rewrite subst_logical_compose.
    rewrite (symbolic_runtime_instance_pointwise _ _ AbsH). now apply Factor.
Qed.


(** ** Сохранение данных подготовки и решённой производной *)

(** Подготовка буквального [let] при любом каноническом входе с
    неподвижным типовым слотом: первые два поля совпадают буквально,
    поэтому даже открытая среда не попадает в хранилище matcher. *)
Local Lemma open_context_literal_prepare_payload :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha slot,
    environment_wf old level env ->
    symbolic_canonical_shape old alpha ->
    apply_bound_env env v0 = LVar slot -> alpha slot = LVar slot ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
    Some ([(old, level)], typeof v5 v3 (LVar (old, level)),
      binding_fact v1 (LVar (old, level)),
      Store.StoreImpl.set (old, level) (LVar slot) Store.StoreImpl.empty).
Proof.
  intros B env old level alpha slot Env Canon Slot Fixed.
  assert (Fresh : alpha (old, level) = LVar (old, level)).
  { apply (proj1 (proj2 (proj2 Canon))). simpl. lia. }
  destruct (hm_complete_literal_match_normal_forms B env old level alpha slot
    Fresh Slot Fixed) as [Pattern Target].
  destruct Canon as [Scoped [Below [Fixes Idem]]].
  assert (ExprBound : ids_below old (subst_logical alpha (apply_bound_env env v5))).
  { eapply symbolic_instance_ids_below_transfer; eauto.
    cbn [apply_bound_env v5]. exact (proj1 (Env _)). }
  assert (NamesBound : ids_below old (subst_logical alpha (apply_bound_env env v3))).
  { eapply symbolic_instance_ids_below_transfer; eauto.
    cbn [apply_bound_env v3]. exact (proj1 (Env _)). }
  pose proof (hm_matching_typeof_goal_fresh_parameter
    (subst_logical alpha (apply_bound_env env v5)) (subst_logical alpha (apply_bound_env env v3))
    (LVar slot) (old, level)) as Match.
  assert (ExprFresh : ~ In (old, level)
    (term_logical_support (subst_logical alpha (apply_bound_env env v5)))).
  { eapply hm_matching_ids_fresh; [exact ExprBound|simpl; lia]. }
  assert (NamesFresh : ~ In (old, level)
    (term_logical_support (subst_logical alpha (apply_bound_env env v3)))).
  { eapply hm_matching_ids_fresh; [exact NamesBound|simpl; lia]. }
  specialize (Match ExprFresh NamesFresh).
  change (RuleMatchingSyntax.match_goal_full closed_environment RP.empty_binder_eq
    [(old, level)]
    (typeof (subst_logical alpha (apply_bound_env env v5))
      (subst_logical alpha (apply_bound_env env v3)) (LVar (old, level)))
    (typeof (subst_logical alpha (apply_bound_env env v5))
      (subst_logical alpha (apply_bound_env env v3)) (LVar slot))
    Store.StoreImpl.empty =
    Some (Store.StoreImpl.set (old, level) (LVar slot) Store.StoreImpl.empty))
    in Match.
  unfold RulePreparationSymbolic.symbolic_prepare. cbn [Terms.variable_block seq map].
  rewrite Nat.add_0_r, Pattern, Target, Match. reflexivity.
Qed.

(** До и после жёсткого раскрытия окружения можно использовать в точности
    один matcher и одни открытые формулы, если старый типовый слот
    неподвижен. Равенство не сравнивает поисковые хранилища. *)
Theorem open_context_prepared_let_same_payload :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      alpha' slot,
    environment_wf old level env ->
    symbolic_canonical_shape old alpha ->
    symbolic_canonical_shape old alpha' ->
    apply_bound_env env v0 = LVar slot ->
    alpha slot = LVar slot -> alpha' slot = LVar slot ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
    RulePreparationSymbolic.symbolic_prepare old level alpha' env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B).
Proof.
  intros B env old level alpha alpha' slot Env Canon Canon' Slot Fixed Fixed'.
  rewrite (open_context_literal_prepare_payload B env old level alpha slot
    Env Canon Slot Fixed).
  symmetry.
  exact (open_context_literal_prepare_payload B env old level alpha' slot
    Env Canon' Slot Fixed').
Qed.


(** Для фактного телескопа подстановка и помеченный перевод коммутируют:
    тел правил, требующих специального перевода, в нём нет. *)
Local Lemma open_context_fact_sigma_marked :
    forall B (d : RF.clause B) sigma,
    hm_matching_fact_clause d ->
    marked_translate_clause (RD.sigma_subst_clause sigma d) =
    marked_solution_clause sigma (marked_translate_clause d).
Proof.
  intros B d. induction d; intros sigma Fact; simpl in *;
    try contradiction; try reflexivity; try now rewrite IHd.
  destruct Fact. now rewrite IHd1, IHd2.
Qed.

(** Поглощение жёсткой специализации сохраняется после применения
    следующей остаточной оценки. *)
Lemma open_context_ground_absorbs_compose :
    forall sigma delta ground,
    guided_absorbs sigma ground ->
    guided_absorbs (fun x => subst_logical delta (sigma x)) ground.
Proof.
  intros sigma delta ground Abs x.
  rewrite <- subst_logical_compose, Abs. reflexivity.
Qed.

(** При покрывающем остатке вычисленная производная специализированного
    запроса и сырая производная дают одну и ту же помеченную формулу.
    Это сравнение уже на стороне продолжения guided-вывода. *)
Theorem open_context_prepared_let_ground_names_solved_derived :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching slot theta sigma delta ctx keys,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
      Some (vs, a', d', matching) ->
    (forall v, In v vs -> Store.StoreImpl.lookup v matching =
      Some (LVar slot)) ->
    let ns := subst_logical theta (apply_bound_env env v3) in
    ~ In (old, level) (term_logical_support ns) ->
    subst_logical sigma ns = hm_names keys ->
    let ground := open_context_ground_on (term_logical_support ns) sigma in
    let theta' := fun x => subst_logical ground (theta x) in
    let beta := fun x => subst_logical delta (sigma x) in
    let derive theta := SG.symbolic_derived theta
      (fun x => Store.StoreImpl.lookup x matching)
      env (@hm_cover_let_query B) a' d' vs ctx in
    marked_solution_clause beta (marked_translate_clause (derive theta')) =
    marked_solution_clause beta (marked_translate_clause (derive theta)).
Proof.
  intros B env old level alpha vs a' d' matching slot theta sigma delta ctx
    keys Prepare Matcher. cbn beta zeta. intros Fresh Names.
  rewrite (open_context_prepared_let_ground_names_derived B env old level
    alpha vs a' d' matching slot theta sigma ctx keys
    Prepare Matcher Fresh Names).
  rewrite open_context_fact_sigma_marked.
  - rewrite (proj2 marked_solution_formulas_compose).
    apply (proj2 marked_solution_formulas_pointwise).
    apply open_context_ground_absorbs_compose.
    apply open_context_ground_on_absorbed.
    apply open_context_ground_image_support.
    rewrite Names. apply hm_cover_names_logical_empty.
  - rewrite (hm_cover_prepared_derived_binding_exact B env old level alpha
      vs a' d' matching theta slot ctx Prepare Matcher).
    now apply hm_matching_fact_close_many.
Qed.


(** ** Перенос рангового вывода и сохранение свежих слотов *)

(** Композиция подстановок в замыканиях сравнивается поточечно по
    значениям связанных имён, не по равенству функций окружения. *)
Local Lemma open_context_marked_context_compose : forall ctx rho sigma,
    marked_context_pointwise
      (marked_solution_context rho (marked_solution_context sigma ctx))
      (marked_solution_context (fun x => subst_logical rho (sigma x)) ctx).
Proof.
  intros ctx rho sigma.
  assert (Closure : forall c,
    marked_closure_pointwise
      (marked_solution_closure rho (marked_solution_closure sigma c))
      (marked_solution_closure (fun x => subst_logical rho (sigma x)) c)).
  { intros [B body env]. unfold marked_solution_closure. cbn.
    rewrite (proj2 marked_solution_formulas_compose). constructor.
    intros x. unfold solution_environment. apply subst_logical_compose. }
  unfold marked_solution_context. rewrite map_map.
  split; intros c Member; apply in_map_iff in Member as [d [<- InD]].
  - eexists. split; [apply in_map; exact InD|apply Closure].
  - eexists. split; [apply in_map; exact InD|].
    destruct (Closure d). constructor. now symmetry.
Qed.

(** При границе, покрывающей выбранный экземпляр среды, заполнение её дыр
    переносит чистый ранговый вывод без изменения высоты и ранга.
    Требуется корректность уже решённой секвенции на той же границе.
    Сама лемма не требует жёсткости экземпляра: в открытом протоколе
    она применяется к жёсткому списку ключей. *)
Theorem open_context_ground_ranked_transport :
    forall h r n l ctx B (env : environment B) goal theta sigma ns rigid,
    let solved_ctx := marked_solution_context theta ctx in
    let solved_env := solution_environment theta env in
    let solved_goal := marked_solution_goal theta goal in
    ranked_uniform h r n l solved_ctx B solved_env solved_goal ->
    context_wf n l (erase_context solved_ctx) ->
    environment_wf n l solved_env ->
    goal_wf n l (erase_goal solved_goal) ->
    scoped_instance sigma -> ids_below n rigid ->
    subst_logical sigma (subst_logical theta ns) = rigid ->
    let ground := open_context_ground_on
      (term_logical_support (subst_logical theta ns)) sigma in
    let theta' := fun x => subst_logical ground (theta x) in
    ranked_uniform h r n l (marked_solution_context theta' ctx)
      B (solution_environment theta' env) (marked_solution_goal theta' goal).
Proof.
  intros h r n l ctx B env goal theta sigma ns rigid. cbn beta zeta.
  intros Ranked Ctx Env Goal Scoped IDs Rigid.
  set (cur := subst_logical theta ns).
  set (ground := open_context_ground_on (term_logical_support cur) sigma).
  assert (ProofTerm : forall x, fst x < n -> snd x <= l ->
    runtime_term_wf n l (ground x)).
  { intros x Old Level. unfold ground, open_context_ground_on, hm_cover_parallel.
    destruct (in_dec variable_eq_dec x (term_logical_support cur)) as [X|X].
    - split.
      + apply (open_context_instance_leaf_below cur sigma n);
          [|exact X].
        unfold cur. now rewrite Rigid.
      + eapply scoped_term_mono; [exact Level|apply Scoped].
    - split; [intros i [<-|[]]; exact Old|exact Level]. }
  pose proof ((proj1 ranked_substitute_scoped_finite) _ _ _ _ _ _ _ _
    ground Ranked Ctx Env Goal ProofTerm) as Strong.
  rewrite (proj1 marked_solution_formulas_compose) in Strong.
  eapply (proj1 ranked_uniform_pointwise_mutual);
    [exact Strong|apply open_context_marked_context_compose|].
  intros b. unfold solution_environment. apply subst_logical_compose.
Qed.


(** Свежий слот matcher не может встретиться в нормальном образе терма,
    все исходные идентификаторы которого старые. *)
Lemma open_context_frame_avoids_term :
    forall old count level mu ns x,
    guided_fresh_frame old count level mu ->
    ids_below old ns ->
    In x (variable_block old level count) ->
    ~ In x (term_logical_support (subst_logical mu ns)).
Proof.
  intros old count level mu ns x [_ Away] IDs Fresh Member.
  rewrite symbolic_instance_support_flat_map in Member.
  apply in_flat_map in Member as [y [InY InX]].
  eapply (Away y x); [|exact Fresh|].
  - apply IDs, occurs_id_in_term_ids.
    now apply (proj1 (Terms.runtime_support_occurs _ _)).
  - now apply (proj1 (Terms.runtime_support_occurs _ _)).
Qed.

(** При заполнении дыр старой среды свежие имена остаются неподвижными,
    и новые вхождения логических имён не возникают. *)
Lemma open_context_ground_fresh_frame :
    forall old count level mu sigma ns rigid,
    guided_fresh_frame old count level mu ->
    ids_below old ns ->
    subst_logical sigma (subst_logical mu ns) = rigid ->
    term_logical_support rigid = [] ->
    let holes := term_logical_support (subst_logical mu ns) in
    let ground := open_context_ground_on holes sigma in
    guided_fresh_frame old count level (fun x => subst_logical ground (mu x)).
Proof.
  intros old count level mu sigma ns rigid Frame IDs Image Rigid.
  cbn beta zeta.
  set (holes := term_logical_support (subst_logical mu ns)).
  assert (Ground : forall x, In x holes -> term_logical_support (sigma x) = []).
  { apply (open_context_ground_image_support (subst_logical mu ns) sigma).
    now rewrite Image. }
  split.
  - intros x Fresh. rewrite ((proj1 Frame) x Fresh). simpl.
    unfold open_context_ground_on, hm_cover_parallel.
    destruct (in_dec variable_eq_dec x holes) as [X|_]; [|reflexivity].
    exfalso. eapply open_context_frame_avoids_term; eauto.
  - intros x v Old Fresh Occurs.
    apply (proj2 Frame x v Old Fresh).
    apply (proj1 (Terms.runtime_support_occurs _ _)).
    apply (proj2 (Terms.runtime_support_occurs _ _)) in Occurs.
    rewrite symbolic_instance_support_flat_map in Occurs.
    rewrite open_context_support_minus in Occurs by exact Ground.
    now apply RD.list_minus_spec in Occurs as [? _].
Qed.
