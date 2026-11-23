From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniformCut Rule.Derived.RuleDerivedActualWitnesses
  Rule.Derived.RuleDerivedGeneralization
  Rule.Reduction.Demand.RuleReductionDemandQuantitativeTransfer
  Rule.Reduction.Demand.RuleReductionDemandQuantitativeCut
  Rule.Reduction.Demand.RuleReductionDemandAnnotations
  Rule.Reduction.Demand.RuleReductionDemandRaising
  Rule.Reduction.Demand.RuleReductionDemandInnermost
  Rule.Reduction.Certificate.RuleReductionCertificateForward.
Require Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch
  Rule.Search.RuleSearchBridge Rule.Search.Completeness.RuleSearchCompleteness
  Rule.Reduction.Certificate.RuleReductionCertificateFinite Rule.Derived.RuleDerivedWitnesses
  Rule.Derived.RuleDerivedTelescope
  Rule.Derived.RuleDerivedMatchingBridge
  Rule.Derived.RuleDerivedEnvironment
  Matching.Matching Pure.Search.PureSearchCompleteness
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching
  Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport.

(** * Конечная поддержка произвольной остаточной подстановки

    Для переноса конкретной корректной секвенции достаточно конечного списка
    логических имён. Он покрывает формулы и значения окружений; даже если тип
    связанных переменных бесконечен, их допустимые runtime-термы используют
    логические имена из конечного прямоугольника границы и уровня.

    Вспомогательная подстановка совпадает с исходной на выбранном списке и
    ограничена вне его константой. В заключениях переноса остаётся исходная
    scoped-подстановка: глобальная ограниченность её образов не требуется.
    Этот конечный аргумент не устанавливает конечность поиска сертификата. *)

(** Максимум конечного списка, включая пустой список. *)
Definition residual_max (xs : list nat) : nat :=
  fold_right Nat.max 0 xs.

(** Каждый элемент ограничен максимумом списка. *)
Lemma residual_member_max : forall xs x,
  In x xs -> x <= residual_max xs.
Proof.
  induction xs as [|a xs IH]; intros x H; simpl in *; [contradiction|].
  destruct H as [<-|H]; [apply Nat.le_max_l|].
  eapply Nat.le_trans; [apply IH; exact H|apply Nat.le_max_r].
Qed.

(** Вне конечного списка используется закрытая константа; внутри список
    сохраняет точные образы первоначальной подстановки. *)
Definition residual_restrict (xs : list variable)
    (rho : variable -> runtime_term) (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x xs then rho x else Cst 0.

(** Ограничение не меняет образ имён из выбранного списка. *)
Lemma residual_restrict_agree : forall xs rho x,
  In x xs -> residual_restrict xs rho x = rho x.
Proof.
  intros xs rho x InX. unfold residual_restrict.
  destruct (in_dec variable_eq_dec x xs); [reflexivity|contradiction].
Qed.

(** Идентификаторы во всех образах конечного списка и уровни его имён
    ограничены вычислимыми максимумами. Увеличение границ не зависит от
    ограничения исходной подстановки на остальных именах. *)
Theorem residual_finite_restrict_wf :
  forall xs rho old level,
  scoped_instance rho ->
  let bound := Nat.max old
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs))) in
  let lev := Nat.max level (residual_max (map snd xs)) in
  old <= bound /\ level <= lev /\
  substitution_wf bound lev (residual_restrict xs rho) /\
  (forall x, In x xs -> residual_restrict xs rho x = rho x).
Proof.
  intros xs rho old level Scoped. cbn zeta.
  split; [apply Nat.le_max_l|].
  split; [apply Nat.le_max_l|].
  split.
  - intros x. unfold residual_restrict.
    destruct (in_dec variable_eq_dec x xs) as [InX|NotIn].
    + split.
      * unfold ids_below. intros i InI.
        assert (InAll : In i (flat_map (fun y => term_ids (rho y)) xs)).
        { apply in_flat_map. exists x. now split. }
        pose proof (residual_member_max _ _ InAll). lia.
      * eapply scoped_term_mono; [|apply Scoped].
        assert (InLev : In (snd x) (map snd xs)) by (apply in_map; exact InX).
        pose proof (residual_member_max _ _ InLev). lia.
    + split; simpl; [intros i H; contradiction|exact I].
  - apply residual_restrict_agree.
Qed.

(** Если поддержка цели включена в выбранный список, её экземпляр не
    меняется при использовании вспомогательной ограниченной подстановки. *)
Lemma residual_restrict_goal :
  forall B (g : goal B) xs rho,
  (forall x, In x (goal_logical_support g) -> In x xs) ->
  solution_goal (residual_restrict xs rho) g = solution_goal rho g.
Proof.
  intros B g xs rho Included.
  apply (proj1 RuleDerivedActualWitnesses.solution_formulas_support_agree).
  intros x InX. apply residual_restrict_agree. now apply Included.
Qed.

(** Аналогичное равенство для программной формулы, включая любые вложенные
    цели и кванторы чистого перевода. *)
Lemma residual_restrict_clause :
  forall B (d : clause B) xs rho,
  (forall x, In x (clause_logical_support d) -> In x xs) ->
  solution_clause (residual_restrict xs rho) d = solution_clause rho d.
Proof.
  intros B d xs rho Included.
  apply (proj2 RuleDerivedActualWitnesses.solution_formulas_support_agree).
  intros x InX. apply residual_restrict_agree. now apply Included.
Qed.

(** Совпадение на конечной поддержке runtime-терма сохраняет его точный
    экземпляр, в частности выбранный аргумент обратной цепочки. *)
Lemma residual_restrict_term :
  forall t xs rho,
  (forall x, In x (term_logical_support t) -> In x xs) ->
  instance (residual_restrict xs rho) t = instance rho t.
Proof.
  intros t xs rho Included.
  apply RuleDerivedActualWitnesses.instance_logical_support_agree.
  intros x InX. apply residual_restrict_agree. now apply Included.
Qed.

(** Покрытие поддержек замыкания включает формулу и значения его окружения.
    Второе условие намеренно охватывает все связанные имена: корректность
    окружения проверяет их даже вне поддержки формулы. *)
Definition residual_covers_closure (xs : list variable) (c : closure) : Prop :=
  (forall x, In x (clause_logical_support (closure_clause c)) -> In x xs) /\
  (forall b x, In x (term_logical_support (closure_env c b)) -> In x xs).

(** Для покрытого замыкания оба экземпляра согласованы без равенства
    функциональных окружений. *)
Lemma residual_restrict_closure_supported :
  forall xs rho c,
  residual_covers_closure xs c ->
  RuleDerivedGeneralization.supported_closure_rel
    (solution_closure (residual_restrict xs rho) c) (solution_closure rho c).
Proof.
  intros xs rho [B d e] [Clause Env].
  unfold solution_closure. cbn.
  rewrite (residual_restrict_clause B d xs rho Clause).
  constructor. intros b _.
  unfold solution_environment.
  apply residual_restrict_term. apply Env.
Qed.

(** Отношение поддержек двух экземпляров конечного контекста сохраняет
    каждое его исходное вхождение в обоих направлениях. *)
Lemma residual_restrict_context_supported :
  forall xs rho ctx,
  (forall c, In c ctx -> residual_covers_closure xs c) ->
  RuleDerivedGeneralization.supported_context_rel
    (solution_context (residual_restrict xs rho) ctx)
    (solution_context rho ctx).
Proof.
  intros xs rho ctx Covered. split; intros c Member;
    unfold solution_context in Member; apply in_map_iff in Member;
    destruct Member as [original [<- InOriginal]].
  - exists (solution_closure rho original). split.
    + unfold solution_context. now apply in_map.
    + apply residual_restrict_closure_supported. now apply Covered.
  - exists (solution_closure (residual_restrict xs rho) original). split.
    + unfold solution_context. now apply in_map.
    + apply residual_restrict_closure_supported. now apply Covered.
Qed.

(** Покрытие окружения позволяет перенести его корректность поточечно, не
    используя функциональную экстенсиональность. *)
Lemma residual_restrict_environment_wf :
  forall xs rho n l B (env : environment B),
  (forall b x, In x (term_logical_support (env b)) -> In x xs) ->
  environment_wf n l (solution_environment (residual_restrict xs rho) env) ->
  environment_wf n l (solution_environment rho env).
Proof.
  intros xs rho n l B env Covered W b.
  specialize (W b). unfold solution_environment in *.
  rewrite <- (residual_restrict_term (env b) xs rho (Covered b)).
  exact W.
Qed.

(** Корректность экземпляра конечного контекста переносится по точному
    совпадению формул и поточечному совпадению окружений. *)
Lemma residual_restrict_context_wf :
  forall xs rho n l ctx,
  (forall c, In c ctx -> residual_covers_closure xs c) ->
  context_wf n l (solution_context (residual_restrict xs rho) ctx) ->
  context_wf n l (solution_context rho ctx).
Proof.
  intros xs rho n l ctx Covered W.
  unfold context_wf in *. apply Forall_forall.
  intros c Member. unfold solution_context in Member.
  apply in_map_iff in Member as [[B d e] [<- Member]].
  assert (Old : closure_wf n l
    (solution_closure (residual_restrict xs rho)
      {| closure_binders := B; closure_clause := d; closure_env := e |})).
  { apply Forall_forall with
      (x := solution_closure (residual_restrict xs rho)
        {| closure_binders := B; closure_clause := d; closure_env := e |}) in W.
    - exact W.
    - unfold solution_context. now apply in_map. }
  pose proof (Covered _ Member) as [Clause Env].
  cbn [solution_closure closure_wf] in *.
  destruct Old as [EW DW]. split.
  - eapply residual_restrict_environment_wf; eauto.
  - change (clause_wf n l (solution_clause rho d)).
    change (clause_wf n l (solution_clause (residual_restrict xs rho) d))
      in DW.
    rewrite <- (residual_restrict_clause B d xs rho Clause). exact DW.
Qed.

(** Конечный вывод с корректной исходной секвенцией переносится одной
    произвольной scoped подстановкой на вычисляемые большие границы.
    Высота сохраняется. Список покрывает формулы и все значения окружений;
    никакое равенство исходной подстановки нормализации store не требуется. *)
Theorem residual_finite_bounded_uniform :
  forall h n l ctx B (env : environment B) g xs rho,
  scoped_instance rho ->
  context_wf n l ctx -> environment_wf n l env -> goal_wf n l g ->
  bounded_uniform h n l ctx B env g ->
  (forall x, In x (goal_logical_support g) -> In x xs) ->
  (forall b x, In x (term_logical_support (env b)) -> In x xs) ->
  (forall c, In c ctx -> residual_covers_closure xs c) ->
  let bound := Nat.max n
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs))) in
  let lev := Nat.max l (residual_max (map snd xs)) in
  bounded_uniform h bound lev (solution_context rho ctx) B
    (solution_environment rho env) (solution_goal rho g).
Proof.
  intros h n l ctx B env g xs rho Scoped CW EW GW U GoalCovered EnvCovered
    CtxCovered. cbn zeta.
  set (bound := Nat.max n
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs)))).
  set (lev := Nat.max l (residual_max (map snd xs))).
  destruct (residual_finite_restrict_wf xs rho n l Scoped)
    as [NB [LB [SubW Agree]]].
  change (n <= bound) in NB. change (l <= lev) in LB.
  change (substitution_wf bound lev (residual_restrict xs rho)) in SubW.
  assert (Raised : bounded_uniform h bound lev ctx B env g).
  { eapply quantitative_raise_wf; eauto. }
  assert (CW' : context_wf bound lev ctx).
  { eapply context_wf_mono; eauto. }
  assert (EW' : environment_wf bound lev env).
  { intros b. eapply runtime_wf_mono; [exact NB|exact LB|apply EW]. }
  assert (GW' : goal_wf bound lev g).
  { eapply (proj1 formulas_wf_mono); eauto. }
  assert (Sub : bounded_uniform h bound lev
    (solution_context (residual_restrict xs rho) ctx) B
    (solution_environment (residual_restrict xs rho) env)
    (solution_goal (residual_restrict xs rho) g)).
  { eapply (proj1 quantitative_substitute_mutual); eauto. }
  assert (SubCW : context_wf bound lev
    (solution_context (residual_restrict xs rho) ctx)).
  { now apply solution_context_wf. }
  assert (SubEW : environment_wf bound lev
    (solution_environment (residual_restrict xs rho) env)).
  { now apply solution_environment_wf. }
  assert (SubGW : goal_wf bound lev
    (solution_goal (residual_restrict xs rho) g)).
  { now apply (proj1 solution_formulas_wf). }
  rewrite <- (residual_restrict_goal B g xs rho GoalCovered).
  eapply (proj1 quantitative_supported_transport_mutual); [exact Sub| | | | | | |].
  - exact SubCW.
  - exact SubEW.
  - exact SubGW.
  - now apply residual_restrict_context_supported.
  - eapply residual_restrict_context_wf; eauto.
  - eapply residual_restrict_environment_wf; eauto.
  - intros b _. unfold solution_environment.
    apply residual_restrict_term. apply EnvCovered.
Qed.

(** Конечный прямоугольник всех логических имён ниже данной границы и не
    выше данного уровня. Он покрывает значения даже бесконечного окружения,
    если это окружение корректно на данных границе и уровне. *)
Definition residual_rectangle (n l : nat) : list variable :=
  flat_map (fun i => map (fun j => (i, j)) (seq 0 (S l))) (seq 0 n).

(** Принадлежность прямоугольнику следует из двух числовых ограничений. *)
Lemma residual_rectangle_member : forall n l x,
  fst x < n -> snd x <= l -> In x (residual_rectangle n l).
Proof.
  intros n l [i j] I J. cbn in I, J. unfold residual_rectangle.
  apply in_flat_map. exists i. split.
  - apply in_seq. lia.
  - apply in_map_iff. exists j. split; [reflexivity|].
    apply in_seq. lia.
Qed.

(** Каждое логическое имя допустимого runtime-терма лежит в конечном
    прямоугольнике; eigen-переменные при этом не подставляются. *)
Lemma residual_runtime_support_rectangle : forall t n l x,
  proof_term n l t -> In x (term_logical_support t) ->
  In x (residual_rectangle n l).
Proof.
  intros t. induction t as [v|v|b|c|a IHa b IHb];
    intros n l x [Ids Scope] Member; simpl in *.
  - destruct Member as [<-|[]]. apply residual_rectangle_member.
    + apply Ids. now left.
    + exact Scope.
  - contradiction.
  - destruct b.
  - contradiction.
  - apply in_app_or in Member as [Member|Member].
    + eapply IHa; [|exact Member]. split.
      * apply ids_below_pair in Ids. exact (proj1 Ids).
      * exact (proj1 Scope).
    + eapply IHb; [|exact Member]. split.
      * apply ids_below_pair in Ids. exact (proj2 Ids).
      * exact (proj2 Scope).
Qed.

(** Поддержка исходной цели и программных формул объединяется с конечным
    прямоугольником окружений. Контекст конечен по определению. *)
Definition residual_sequent_support {B} (ctx : context) (g : goal B)
    (n l : nat) : list variable :=
  goal_logical_support g ++
  flat_map (fun c => clause_logical_support (closure_clause c)) ctx ++
  residual_rectangle n l.

(** Построенный список покрывает цель, все значения её окружения и каждое
    замыкание корректного контекста, включая значения его окружения. *)
Theorem residual_sequent_support_covers :
  forall n l ctx B (env : environment B) (g : goal B),
  context_wf n l ctx -> environment_wf n l env ->
  (forall x, In x (goal_logical_support g) ->
    In x (residual_sequent_support ctx g n l)) /\
  (forall b x, In x (term_logical_support (env b)) ->
    In x (residual_sequent_support ctx g n l)) /\
  (forall c, In c ctx ->
    residual_covers_closure (residual_sequent_support ctx g n l) c).
Proof.
  intros n l ctx B env g CW EW. split.
  - intros x X. unfold residual_sequent_support. apply in_or_app. now left.
  - split.
    + intros b x X. unfold residual_sequent_support.
      apply in_or_app. right. apply in_or_app. right.
      eapply residual_runtime_support_rectangle; [apply EW|exact X].
    + intros c C. split.
      * intros x X. unfold residual_sequent_support.
        apply in_or_app. right. apply in_or_app. left.
        apply in_flat_map. exists c. now split.
      * intros b x X. unfold residual_sequent_support.
        apply in_or_app. right. apply in_or_app. right.
        eapply residual_runtime_support_rectangle; [|exact X].
        apply Forall_forall with (x := c) in CW; [|exact C].
        exact (proj1 CW b).
Qed.

(** Конечная поддержка больше не является предпосылкой транспорта: она
    вычисляется из исходной секвенции. Исходная подстановка в заключении
    остаётся буквально той же самой на всех именах. *)
Corollary residual_scoped_bounded_uniform :
  forall h n l ctx B (env : environment B) g rho,
  scoped_instance rho ->
  context_wf n l ctx -> environment_wf n l env -> goal_wf n l g ->
  bounded_uniform h n l ctx B env g ->
  let xs := residual_sequent_support ctx g n l in
  let bound := Nat.max n
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs))) in
  let lev := Nat.max l (residual_max (map snd xs)) in
  bounded_uniform h bound lev (solution_context rho ctx) B
    (solution_environment rho env) (solution_goal rho g).
Proof.
  intros h n l ctx B env g rho Scoped CW EW GW U. cbn zeta.
  destruct (residual_sequent_support_covers n l ctx B env g CW EW)
    as [Goal [Env Context]].
  eapply residual_finite_bounded_uniform; eauto.
Qed.

(** Повышение границ сохраняет высоту корректной обратной цепочки.
    Допустимый целевой runtime-терм остаётся неподвижным при сдвиге
    eigen-переменных. *)
Lemma residual_raise_bounded_back :
  forall h n m l k ctx B (env : environment B) d p t,
  n <= m -> l <= k ->
  context_wf n l ctx -> environment_wf n l env -> clause_wf n l d ->
  proof_term n l t ->
  bounded_uniform_back h n l ctx B env d p t ->
  bounded_uniform_back h m k ctx B env d p t.
Proof.
  intros h n m l k ctx B env d p t N L CW EW DW TW U.
  pose proof (proj2 bounded_uniform_shift_mutual _ _ _ _ _ _ _ _ _ U
    n m l k 0 ctx env) as H.
  simpl in H. rewrite !Nat.add_0_r in H.
  specialize (H eq_refl eq_refl N L CW EW DW).
  assert (CW' : context_wf m k ctx).
  { eapply context_wf_mono; eauto. }
  specialize (H CW').
  assert (Rel : rename_context_rel (rename_shift_variable n m l k) ctx ctx).
  { intros c Ic. exists c. split; [exact Ic|].
    apply rename_shift_old_closure.
    apply Forall_forall with (x := c) in CW; assumption. }
  assert (EnvRel : rename_env_rel (rename_shift_variable n m l k) env env).
  { intros b. symmetry. apply rename_shift_old_runtime. apply EW. }
  specialize (H Rel EnvRel).
  rewrite (proj2 rename_shift_old_formulas B d n m l k DW) in H.
  rewrite (rename_shift_old_runtime t n m l k TW) in H.
  exact H.
Qed.

(** Транспорт конкретной обратной цепочки одной произвольной scoped
    подстановкой при явном конечном покрытии формулы, аргумента и окружений.
    Граница высоты сохраняется; вспомогательная ограниченная подстановка не
    заменяет исходную в заключении. *)
Theorem residual_finite_bounded_back :
  forall h n l ctx B (env : environment B) d p t xs rho,
  scoped_instance rho ->
  context_wf n l ctx -> environment_wf n l env -> clause_wf n l d ->
  proof_term n l t -> bounded_uniform_back h n l ctx B env d p t ->
  (forall x, In x (clause_logical_support d) -> In x xs) ->
  (forall x, In x (term_logical_support t) -> In x xs) ->
  (forall b x, In x (term_logical_support (env b)) -> In x xs) ->
  (forall c, In c ctx -> residual_covers_closure xs c) ->
  let bound := Nat.max n
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs))) in
  let lev := Nat.max l (residual_max (map snd xs)) in
  bounded_uniform_back h bound lev (solution_context rho ctx) B
    (solution_environment rho env) (solution_clause rho d) p (instance rho t).
Proof.
  intros h n l ctx B env d p t xs rho Scoped CW EW DW TW U
    ClauseCovered TermCovered EnvCovered CtxCovered. cbn zeta.
  set (bound := Nat.max n
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs)))).
  set (lev := Nat.max l (residual_max (map snd xs))).
  destruct (residual_finite_restrict_wf xs rho n l Scoped)
    as [NB [LB [SubW Agree]]].
  change (n <= bound) in NB. change (l <= lev) in LB.
  change (substitution_wf bound lev (residual_restrict xs rho)) in SubW.
  assert (Raised : bounded_uniform_back h bound lev ctx B env d p t).
  { eapply residual_raise_bounded_back; eauto. }
  assert (CW' : context_wf bound lev ctx).
  { eapply context_wf_mono; eauto. }
  assert (EW' : environment_wf bound lev env).
  { intros b. eapply runtime_wf_mono; [exact NB|exact LB|apply EW]. }
  assert (DW' : clause_wf bound lev d).
  { eapply (proj2 formulas_wf_mono); eauto. }
  assert (Sub : bounded_uniform_back h bound lev
    (solution_context (residual_restrict xs rho) ctx) B
    (solution_environment (residual_restrict xs rho) env)
    (solution_clause (residual_restrict xs rho) d) p
    (instance (residual_restrict xs rho) t)).
  { eapply (proj2 quantitative_substitute_mutual); eauto. }
  assert (SubCW : context_wf bound lev
    (solution_context (residual_restrict xs rho) ctx)).
  { now apply solution_context_wf. }
  assert (SubEW : environment_wf bound lev
    (solution_environment (residual_restrict xs rho) env)).
  { now apply solution_environment_wf. }
  assert (SubDW : clause_wf bound lev
    (solution_clause (residual_restrict xs rho) d)).
  { now apply (proj2 solution_formulas_wf). }
  rewrite <- (residual_restrict_clause B d xs rho ClauseCovered).
  rewrite <- (residual_restrict_term t xs rho TermCovered).
  eapply (proj2 quantitative_supported_transport_mutual);
    [exact Sub| | | | | | |].
  - exact SubCW.
  - exact SubEW.
  - exact SubDW.
  - now apply residual_restrict_context_supported.
  - eapply residual_restrict_context_wf; eauto.
  - eapply residual_restrict_environment_wf; eauto.
  - intros b _. unfold solution_environment.
    apply residual_restrict_term. apply EnvCovered.
Qed.

(** Конечная поддержка обратной цепочки включает исходные формулу, целевой
    терм, формулы контекста и прямоугольник всех корректных окружений. *)
Definition residual_back_support {B} (ctx : context) (d : clause B)
    (t : runtime_term) (n l : nat) : list variable :=
  clause_logical_support d ++ term_logical_support t ++
  flat_map (fun c => clause_logical_support (closure_clause c)) ctx ++
  residual_rectangle n l.

(** Вычисленное покрытие действительно включает все указанные части
    корректной обратной секвенции без перечисления связанных имён. *)
Lemma residual_back_support_covers :
  forall n l ctx B (env : environment B) (d : clause B) t,
  context_wf n l ctx -> environment_wf n l env ->
  let xs := residual_back_support ctx d t n l in
  (forall x, In x (clause_logical_support d) -> In x xs) /\
  (forall x, In x (term_logical_support t) -> In x xs) /\
  (forall b x, In x (term_logical_support (env b)) -> In x xs) /\
  (forall c, In c ctx -> residual_covers_closure xs c).
Proof.
  intros n l ctx B env d t CW EW. cbn zeta.
  unfold residual_back_support. split.
  - intros x X. apply in_or_app. now left.
  - split.
    + intros x X. apply in_or_app. right. apply in_or_app. now left.
    + split.
      * intros b x X. apply in_or_app. right. apply in_or_app. right.
        apply in_or_app. right.
        eapply residual_runtime_support_rectangle; [apply EW|exact X].
      * intros c C. split.
        -- intros x X. apply in_or_app. right. apply in_or_app. right.
           apply in_or_app. left. apply in_flat_map. exists c. now split.
        -- intros b x X. apply in_or_app. right. apply in_or_app. right.
           apply in_or_app. right.
           eapply residual_runtime_support_rectangle; [|exact X].
           apply Forall_forall with (x := c) in CW; [|exact C].
           exact (proj1 CW b).
Qed.

(** Обратная цепочка переносится при вычисленной конечной поддержке; её
    высота и исходная scoped-подстановка сохраняются. *)
Corollary residual_scoped_bounded_back :
  forall h n l ctx B (env : environment B) d p t rho,
  scoped_instance rho ->
  context_wf n l ctx -> environment_wf n l env -> clause_wf n l d ->
  proof_term n l t -> bounded_uniform_back h n l ctx B env d p t ->
  let xs := residual_back_support ctx d t n l in
  let bound := Nat.max n
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs))) in
  let lev := Nat.max l (residual_max (map snd xs)) in
  bounded_uniform_back h bound lev (solution_context rho ctx) B
    (solution_environment rho env) (solution_clause rho d) p (instance rho t).
Proof.
  intros h n l ctx B env d p t rho Scoped CW EW DW TW U. cbn zeta.
  destruct (residual_back_support_covers n l ctx B env d t CW EW)
    as [Clause [Term [Env Context]]].
  eapply residual_finite_bounded_back; eauto.
Qed.

(** Корректное положительное продолжение предъявляет внутреннее обращение,
    после чего одна произвольная scoped-подстановка переносит его обратную
    цепочку на вычисленные большие границы. Префикс остаётся чистым:
    его замыкания не объявляются достижимым операционным контекстом. *)
Theorem residual_innermost_scoped_back :
  forall n l derived base B (env : environment B) g count rho,
  scoped_instance rho ->
  context_wf n l (derived :: base) ->
  environment_wf n l env -> goal_wf n l g ->
  demand_uniform n l
    ((true, derived) :: innermost_unmarked base) B env g count ->
  0 < count ->
  exists prefix n' l' p target h bound lev,
    n <= n' /\ l <= l' /\ n' <= bound /\ l' <= lev /\
    context_wf n' l' (prefix ++ derived :: base) /\
    context_wf n' l' (prefix ++ base) /\
    closure_wf n' l' derived /\ proof_term n' l' target /\
    demand_back n' l'
      (innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target 0 /\
    bounded_uniform_back h bound lev
      (solution_context rho (prefix ++ base)) (closure_binders derived)
      (solution_environment rho (closure_env derived))
      (solution_clause rho (closure_clause derived)) p (instance rho target).
Proof.
  intros n l derived base B env g count rho Scoped CW EW GW D Positive.
  destruct (innermost_positive_continuation_wf n l derived base B env g count
    CW EW GW D Positive) as
    [prefix [n' [l' [p [target [h [N [L [Full [Reduced [DW [TW [Back U]]]]]]]]]]]]].
  set (xs := residual_back_support (prefix ++ base)
    (closure_clause derived) target n' l').
  set (bound := Nat.max n'
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs)))).
  set (lev := Nat.max l' (residual_max (map snd xs))).
  pose proof (residual_scoped_bounded_back h n' l' (prefix ++ base)
    (closure_binders derived) (closure_env derived) (closure_clause derived)
    p target rho Scoped Reduced (proj1 DW) (proj2 DW) TW U) as Transport.
  change (bounded_uniform_back h bound lev
    (solution_context rho (prefix ++ base)) (closure_binders derived)
    (solution_environment rho (closure_env derived))
    (solution_clause rho (closure_clause derived)) p (instance rho target))
    in Transport.
  exists prefix, n', l', p, target, h, bound, lev.
  split; [exact N|]. split; [exact L|].
  split; [unfold bound; apply Nat.le_max_l|].
  split; [unfold lev; apply Nat.le_max_l|].
  split; [exact Full|]. split; [exact Reduced|].
  split; [exact DW|]. split; [exact TW|]. now split.
Qed.

(** Логическая поддержка корректного терма формулы лежит в конечном
    прямоугольнике его исходной границы и уровня. *)
Lemma residual_formula_term_rectangle :
  forall B (t : term B) n l x,
  formula_term_wf n l t -> In x (term_logical_support t) ->
  In x (residual_rectangle n l).
Proof.
  intros B t. induction t as [v|v|b|c|a IHa b IHb];
    intros n l x W Member; simpl in *.
  - destruct Member as [<-|[]]. apply residual_rectangle_member; tauto.
  - contradiction.
  - contradiction.
  - contradiction.
  - apply in_app_or in Member as [Member|Member].
    + eapply IHa; [exact (proj1 W)|exact Member].
    + eapply IHb; [exact (proj2 W)|exact Member].
Qed.

(** Та же оценка взаимно проходит по целям и программным формулам,
    включая кванторы и вложенные импликации. *)
Lemma residual_formula_rectangle_mutual :
  (forall B (g : goal B) n l x,
    goal_wf n l g -> In x (goal_logical_support g) ->
    In x (residual_rectangle n l)) /\
  (forall B (d : clause B) n l x,
    clause_wf n l d -> In x (clause_logical_support d) ->
    In x (residual_rectangle n l)).
Proof.
  apply formula_mutual_ind; intros; simpl in *; try contradiction.
  all: repeat match goal with
       | H : _ /\ _ |- _ => destruct H
       | H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H
       end; eauto using residual_formula_term_rectangle.
Qed.

(** Любое имя прямоугольника имеет уровень не выше исходного. *)
Lemma residual_rectangle_level : forall n l x,
  In x (residual_rectangle n l) -> snd x <= l.
Proof.
  intros n l x H. unfold residual_rectangle in H.
  apply in_flat_map in H as [i [I H]].
  apply in_map_iff in H as [j [<- J]].
  apply in_seq in J. simpl. lia.
Qed.

(** Ограниченная вспомогательная подстановка согласуется с исходной на
    прямоугольнике и корректна на том же уровне; увеличивается только
    граница идентификаторов. *)
Lemma residual_rectangle_restrict_wf :
  forall n l rho old,
  scoped_instance rho ->
  let xs := residual_rectangle n l in
  let bound := Nat.max old
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs))) in
  old <= bound /\ substitution_wf bound l (residual_restrict xs rho).
Proof.
  intros n l rho old Scoped. cbn zeta. split; [apply Nat.le_max_l|].
  intros x. unfold residual_restrict.
  destruct (in_dec variable_eq_dec x (residual_rectangle n l)) as [InX|NotIn].
  - split.
    + unfold ids_below. intros i InI.
      assert (InAll : In i
        (flat_map (fun y => term_ids (rho y)) (residual_rectangle n l))).
      { apply in_flat_map. exists x. now split. }
      pose proof (residual_member_max _ _ InAll). lia.
    + eapply scoped_term_mono; [|apply Scoped].
      now apply (residual_rectangle_level n l x).
  - split; simpl; [intros i H; contradiction|exact I].
Qed.

(** Инстанцированная корректная секвенция имеет вычислимую границу при
    прежнем уровне. Ограничение образов требуется лишь на исходном конечном
    прямоугольнике; исходная scoped-подстановка не изменяется. *)
Theorem residual_scoped_sequent_wf_same_level :
  forall n l old ctx B (env : environment B) (g : goal B) rho,
  scoped_instance rho ->
  context_wf n l ctx -> environment_wf n l env -> goal_wf n l g ->
  let xs := residual_rectangle n l in
  let bound := Nat.max (Nat.max n old)
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs))) in
  old <= bound /\ n <= bound /\
  context_wf bound l (solution_context rho ctx) /\
  environment_wf bound l (solution_environment rho env) /\
  goal_wf bound l (solution_goal rho g).
Proof.
  intros n l old ctx B env g rho Scoped CW EW GW. cbn zeta.
  set (xs := residual_rectangle n l).
  set (bound := Nat.max (Nat.max n old)
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs)))).
  destruct (residual_rectangle_restrict_wf n l rho (Nat.max n old) Scoped)
    as [Bound SubW].
  change (Nat.max n old <= bound) in Bound.
  change (substitution_wf bound l (residual_restrict xs rho)) in SubW.
  assert (NB : n <= bound) by lia.
  assert (OB : old <= bound) by lia.
  assert (CW' : context_wf bound l ctx).
  { eapply (context_wf_mono ctx n bound l l); [exact NB|lia|exact CW]. }
  assert (EW' : environment_wf bound l env).
  { intros b. eapply (runtime_wf_mono (env b) n bound l l);
      [exact NB|lia|apply EW]. }
  assert (GW' : goal_wf bound l g).
  { eapply (proj1 formulas_wf_mono _ g n bound l l); [exact NB|lia|exact GW]. }
  assert (Goal : forall x, In x (goal_logical_support g) -> In x xs).
  { intros x X. unfold xs. eapply (proj1 residual_formula_rectangle_mutual);
      eauto. }
  assert (Env : forall b x, In x (term_logical_support (env b)) -> In x xs).
  { intros b x X. unfold xs. eapply residual_runtime_support_rectangle;
      [apply EW|exact X]. }
  assert (Context : forall c, In c ctx -> residual_covers_closure xs c).
  { intros c C. pose proof CW as W.
    apply Forall_forall with (x := c) in W; [|exact C].
    split.
    - intros x X. unfold xs.
      eapply (proj2 residual_formula_rectangle_mutual); [apply W|exact X].
    - intros b x X. unfold xs.
      eapply residual_runtime_support_rectangle; [apply W|exact X]. }
  assert (SubCW : context_wf bound l
    (solution_context (residual_restrict xs rho) ctx)).
  { apply solution_context_wf; assumption. }
  assert (SubEW : environment_wf bound l
    (solution_environment (residual_restrict xs rho) env)).
  { apply solution_environment_wf; assumption. }
  assert (SubGW : goal_wf bound l
    (solution_goal (residual_restrict xs rho) g)).
  { apply (proj1 solution_formulas_wf); assumption. }
  split; [exact OB|]. split; [exact NB|]. split.
  - eapply residual_restrict_context_wf; eauto.
  - split.
    + eapply residual_restrict_environment_wf; eauto.
    + rewrite <- (residual_restrict_goal B g xs rho Goal). exact SubGW.
Qed.

(** Ограниченный вывод инстанцированного продолжения поднимается до
    вычислимой границы, на которой вся секвенция корректна. Новая аннотация
    относится к тому же отмеченному вхождению и той же подстановке, но её
    счётчик не отождествляется со счётчиком ранее выбранного вывода. *)
Theorem residual_continuation_wf_reannotate :
  forall n l old h derived base B (env : environment B) (g : goal B) rho,
  scoped_instance rho ->
  context_wf n l (derived :: base) ->
  environment_wf n l env -> goal_wf n l g ->
  bounded_uniform h old l (solution_context rho (derived :: base)) B
    (solution_environment rho env) (solution_goal rho g) ->
  let xs := residual_rectangle n l in
  let bound := Nat.max (Nat.max n old)
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs))) in
  let dc := solution_closure rho derived in
  let bc := solution_context rho base in
  old <= bound /\
  context_wf bound l (dc :: bc) /\
  environment_wf bound l (solution_environment rho env) /\
  goal_wf bound l (solution_goal rho g) /\
  bounded_uniform h bound l (dc :: bc) B
    (solution_environment rho env) (solution_goal rho g) /\
  exists count,
    demand_uniform bound l ((true, dc) :: innermost_unmarked bc) B
      (solution_environment rho env) (solution_goal rho g) count /\
    ((count = 0 /\
      uniform bound l bc B (solution_environment rho env) (solution_goal rho g)) \/
     (0 < count /\ innermost_selected_wf dc bc bound l)).
Proof.
  intros n l old h derived base B env g rho Scoped CW EW GW U. cbn zeta.
  set (xs := residual_rectangle n l).
  set (bound := Nat.max (Nat.max n old)
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs)))).
  destruct (residual_scoped_sequent_wf_same_level n l old
    (derived :: base) B env g rho Scoped CW EW GW)
    as [Old [N [SolCW [SolEW SolGW]]]].
  change (old <= bound) in Old.
  change (context_wf bound l
    (solution_closure rho derived :: solution_context rho base)) in SolCW.
  assert (Raised : bounded_uniform h bound l
    (solution_closure rho derived :: solution_context rho base) B
    (solution_environment rho env) (solution_goal rho g)).
  { change (bounded_uniform h bound l
      (solution_context rho (derived :: base)) B
      (solution_environment rho env) (solution_goal rho g)).
    eapply (proj1 bounded_uniform_bound_mutual); eauto. }
  pose proof ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ Raised) as Unbounded.
  destruct (derived_context_has_demand bound l (solution_closure rho derived)
    (solution_context rho base) B (solution_environment rho env)
    (solution_goal rho g) Unbounded) as [count Annotated].
  change (demand_uniform bound l
    ((true, solution_closure rho derived) ::
      innermost_unmarked (solution_context rho base)) B
    (solution_environment rho env) (solution_goal rho g) count) in Annotated.
  split; [exact Old|]. split; [exact SolCW|]. split; [exact SolEW|].
  split; [exact SolGW|]. split; [exact Raised|].
  exists count. split; [exact Annotated|].
  destruct count as [|count].
  - left. split; [reflexivity|].
    eapply derived_zero_demand_elimination. exact Annotated.
  - right. split; [lia|].
    assert (Erased : context_wf bound l (demand_erase
      ((true, solution_closure rho derived) ::
        innermost_unmarked (solution_context rho base)))).
    { unfold demand_erase, innermost_unmarked. simpl.
      rewrite map_map. simpl. now rewrite map_id. }
    eapply (proj1 (innermost_selected_wf_mutual
      (solution_closure rho derived) (solution_context rho base) bound l)
      bound l _ B (solution_environment rho env) (solution_goal rho g)
      (S count) Annotated (le_n bound) (le_n l) Erased SolEW SolGW []).
    + reflexivity.
    + lia.
Qed.

(** Корректная секвенция и повторно аннотированное продолжение извлекаются
    непосредственно из фактического сертификата запроса и исходных условий
    forward-леммы. Сохраняются та же остаточная подстановка, её модель store,
    факторизация на всех старых именах и фактическая производная.

    Счётчик новой аннотации не обязан совпадать с ранее полученным: здесь
    не утверждается подъём конкретного аннотированного дерева. *)
Theorem residual_forward_wf_reannotate :
  forall B0 (root : RuleFormulas.goal B0) program B
    (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s rho h (S : store_normalizes (store s))
    vs a' d' sigma prepared mid,
  RuleSearchCompleteness.symbolic_invariant root program ->
  RuleSearchCompleteness.symbolic_reachable root program
    (RuleSearchCompleteness.Symbolic_goal B (RuleFormulas.GRule q n a d k)) ->
  RuleSearchCompleteness.symbolic_context_reachable root program ctx ->
  RuleSearch.leaf_wf ctx env level (RuleFormulas.GRule q n a d k) s ->
  RuleSearchCompletenessMatchingEligibility.matching_well_formed
    (RuleSearch.RLeaf ctx env level (RuleFormulas.GRule q n a d k) s) ->
  store_model rho (store s) -> scoped_instance rho ->
  bounded_uniform (Datatypes.S h) (next_id s) level
    (solution_context rho (RuleSearchBridge.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal
      (RuleFormulas.GRule q n a d k))) ->
  RulePreparation.prepare level s S env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionCertificateFinite.finite_certificate
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  represents_below (next_id prepared) rho mid ->
  exists (Smid : store_normalizes (store mid)) residual bound count,
    let dc := {| RuleFormulas.closure_binders := B;
      RuleFormulas.closure_clause :=
        RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
      RuleFormulas.closure_env := env |} in
    let c := solution_closure residual
      (RuleSearchBridge.translate_closure dc) in
    let base := solution_context residual
      (RuleSearchBridge.translate_context ctx) in
    scoped_instance residual /\ store_model residual (store mid) /\
    same_below (next_id s) rho residual /\
    context_wf bound level (c :: base) /\
    environment_wf bound level (solution_environment residual env) /\
    goal_wf bound level (solution_goal residual (RuleTranslation.translate_goal k)) /\
    demand_uniform bound level ((true, c) :: innermost_unmarked base) B
      (solution_environment residual env)
      (solution_goal residual (RuleTranslation.translate_goal k)) count /\
    ((count = 0 /\ uniform bound level base B
       (solution_environment residual env)
       (solution_goal residual (RuleTranslation.translate_goal k))) \/
     (0 < count /\ innermost_selected_wf c base bound level)).
Proof.
  intros B0 root program B ctx env level q n a d k s rho h S vs a' d'
    sigma prepared mid Invariant Reach Ctx W Match Model Scoped U Prep Cert Rep.
  destruct (RuleReductionCertificateForward.forward_query_to_annotated_continuation
    B0 root program B ctx env level q n a d k s rho h S vs a' d' sigma
    prepared mid Invariant Reach Ctx W Match Model Scoped U Prep Cert Rep)
    as [Smid [residual [proof_bound [height [count Forward]]]]].
  cbn zeta in Forward.
  destruct Forward as [Next [MidBound [QueryBound [InitialBound
    [RScoped [RModel [Same [Leaf [MatchK [ReachK [CtxK [Pure Annotated]]]]]]]]]]]].
  set (dc := {| RuleFormulas.closure_binders := B;
    RuleFormulas.closure_clause :=
      RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
    RuleFormulas.closure_env := env |}).
  change (RuleSearch.leaf_wf (dc :: ctx) env level k mid) in Leaf.
  destruct Leaf as [State [Context [Environment Goal]]].
  assert (PC : context_wf (next_id mid) level
    (RuleSearchBridge.translate_closure dc ::
      RuleSearchBridge.translate_context ctx)).
  { change (context_wf (next_id mid) level
      (RuleSearchBridge.translate_context (dc :: ctx))).
    apply RuleSearchBridge.translate_context_wf. exact Context. }
  assert (PG : goal_wf (next_id mid) level (RuleTranslation.translate_goal k)).
  { apply (proj2 (proj1 RuleTranslation.translate_wf _ k _ _)). exact Goal. }
  change (bounded_uniform height proof_bound level
    (solution_context residual
      (RuleSearchBridge.translate_closure dc ::
        RuleSearchBridge.translate_context ctx)) B
    (solution_environment residual env)
    (solution_goal residual (RuleTranslation.translate_goal k))) in Pure.
  pose proof (residual_continuation_wf_reannotate (next_id mid) level
    proof_bound height (RuleSearchBridge.translate_closure dc)
    (RuleSearchBridge.translate_context ctx) B env
    (RuleTranslation.translate_goal k) residual RScoped PC Environment PG Pure)
    as Result.
  cbn zeta in Result.
  set (bound := Nat.max (Nat.max (next_id mid) proof_bound)
    (Datatypes.S (residual_max (flat_map (fun x => term_ids (residual x))
      (residual_rectangle (next_id mid) level))))) in Result.
  destruct Result as [_ [CW [EW [GW [Raised [newcount [Demand Cases]]]]]]].
  exists Smid, residual, bound, newcount.
  cbn zeta. fold dc.
  split; [exact RScoped|]. split; [exact RModel|]. split; [exact Same|].
  split; [exact CW|]. split; [exact EW|]. split; [exact GW|].
  now split.
Qed.

(** Параллельное раскрытие реальной производной не меняет экземпляры
    исходных посылки и заключения закона: имена обобщения отсутствуют в их
    нормализованной поддержке. Остаточная подстановка может быть любой
    моделью промежуточного store; её не нужно представлять нормализацией
    конечного расширения и ограничивать глобально. *)
Theorem residual_actual_parallel_law_formulas :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  store_model rho (store mid) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  solution_goal parallel
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal a)) =
    solution_goal rho (RuleTranslation.translate_goal a) /\
  solution_clause parallel
    (solution_clause (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_clause d)) =
    solution_clause rho (RuleTranslation.translate_clause d).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho ws WF Prep Emits Model. cbn zeta. split.
  - transitivity (solution_goal rho
      (solution_goal (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_goal a))).
    + apply (proj1 RuleDerivedActualWitnesses.solution_formulas_support_agree).
      intros x X.
      destruct (in_dec variable_eq_dec x
        (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma))
        as [Q|Q]; [|reflexivity].
      exfalso. exact (quantitative_actual_premise_support_fresh B ctx env level
        q n a d k s Sin vs a' d' sigma prepared mid Smid WF Prep Emits x Q X).
    + rewrite (proj1
        RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
      apply (proj1 RuleDerivedTelescope.solution_formulas_pointwise).
      intros x.
      now apply RuleSearchCompleteness.model_absorbs_normal_substitution.
  - transitivity (solution_clause rho
      (solution_clause (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_clause d))).
    + apply (proj2 RuleDerivedActualWitnesses.solution_formulas_support_agree).
      intros x X.
      destruct (in_dec variable_eq_dec x
        (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma))
        as [Q|Q]; [|reflexivity].
      exfalso. exact (quantitative_actual_conclusion_support_fresh B ctx env
        level q n a d k s Sin vs a' d' sigma prepared mid Smid
        WF Prep Emits x Q X).
    + rewrite (proj2
        RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
      apply (proj2 RuleDerivedTelescope.solution_formulas_pointwise).
      intros x.
      now apply RuleSearchCompleteness.model_absorbs_normal_substitution.
Qed.

(** На связанных именах, действительно встречающихся в открытой посылке
    или открытом заключении, параллельная подстановка свидетелей после
    нормализации [mid] совпадает с произвольной моделью [rho] на исходном
    окружении. Равенство окружений вне поддержки и функциональная
    экстенсиональность не используются. *)
Theorem residual_actual_opened_environment_agree :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid)) rho ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  store_model rho (store mid) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  forall b,
    In b (goal_binder_support (RuleTranslation.translate_goal a')) \/
    In b (clause_binder_support (RuleTranslation.translate_clause d')) ->
    instance parallel
      (instance (normal_substitution (store mid) Smid) (env b)) =
    instance rho (env b).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho ws WF Prep Emits Model. cbn zeta. intros b Support.
  destruct WF as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits)
    as [u [next [Reach Step]]].
  assert (Absent : RuleSearchFreshness.store_absent vs (store mid)).
  { exact (RuleSearchFreshnessConnection.query_answer_store_absent
      B level s Sin env ctx q n a d k vs a' d' sigma prepared u mid next
      Prep (proj1 SW) QW EW CW Reach Step). }
  assert (Above : forall v, In v vs -> next_id s <= fst v).
  { eapply RuleSearchFreshness.prepare_vs_above; eauto. }
  assert (EF : RuleSearchFreshness.env_fresh vs env).
  { eapply RuleSearchFreshness.env_fresh_of_wf; eauto. }
  assert (EnvFresh : forall x, In x vs ->
    ~ In x (term_logical_support
      (instance (normal_substitution (store mid) Smid) (env b)))).
  { intros x V X.
    pose proof (RuleDerivedGeneralization.term_free_norm_fresh
      (store mid) Smid B (BVar b) env vs
      ltac:(unfold RuleSearchFreshness.term_fresh; simpl; tauto)
      EF Absent x V) as F.
    apply F.
    apply (proj2 (RuleDerivedGeneralization.term_norm_support_bridge
      (store mid) Smid B env (BVar b) x)).
    right. exists b. simpl. auto. }
  transitivity (instance rho
    (instance (normal_substitution (store mid) Smid) (env b))).
  - apply RuleDerivedActualWitnesses.instance_logical_support_agree.
    intros x X.
    destruct (in_dec variable_eq_dec x
      (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma))
      as [Q|Q]; [|reflexivity].
    exfalso.
    destruct (in_dec variable_eq_dec x vs) as [V|V].
    + exact (EnvFresh x V X).
    + assert (Free : In x
        (RulePreparationDerive.goal_free_norm (store mid) Smid env a' ++
         RulePreparationDerive.clause_free_norm (store mid) Smid env d')).
      { apply in_or_app. destruct Support as [A|D].
        - left. apply (proj2 (proj1
            RuleDerivedGeneralization.formula_norm_support_bridge B a'
              (store mid) Smid env x)).
          right. exists b. auto.
        - right. apply (proj2 (proj2
            RuleDerivedGeneralization.formula_norm_support_bridge B d'
              (store mid) Smid env x)).
          right. exists b. auto. }
      unfold quantitative_actual_quantified in Q.
      apply nodup_In in Q. apply in_app_or in Q as [G|R].
      * apply RulePreparationDerive.list_minus_spec in G as [_ NC].
        apply NC. apply RulePreparationDerive.list_minus_spec. auto.
      * pose proof (proj1
          (RulePreparationDerive.derive_remain_spec vs sigma x R)) as XV.
        contradiction.
  - rewrite instance_compose.
    apply RuleDerivedActualWitnesses.instance_logical_support_agree.
    intros x _.
    now apply RuleSearchCompleteness.model_absorbs_normal_substitution.
Qed.

(** Телескопы с одинаковыми внутренними свидетелями согласованы на
    поддержке исходных решённых посылки и заключения. Это согласование
    использует одну произвольную модель промежуточного store, а не
    нормализацию последующего состояния. *)
Theorem residual_actual_law_environment_support :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho ws values,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  store_model rho (store mid) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let src := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel
      (solution_environment (normal_substitution (store mid) Smid) env)) in
  let dst := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment rho env) in
  (forall b, In b (goal_binder_support
      (solution_goal rho (RuleTranslation.translate_goal a))) -> src b = dst b) /\
  (forall b, In b (clause_binder_support
      (solution_clause rho (RuleTranslation.translate_clause d))) ->
    src b = dst b).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho ws values WF Prep Emits Model. cbn zeta.
  destruct (RuleDerivedActualWitnesses.prepare_opened_telescope_exact B level
    s Sin env q n a d vs a' d' sigma prepared Prep) as [OpenA OpenD].
  pose proof (residual_actual_opened_environment_agree B ctx env level q n
    a d k s Sin vs a' d' sigma prepared mid Smid rho ws
    WF Prep Emits Model) as Agree.
  cbn zeta in Agree.
  split; intros b Support.
  - rewrite (proj1 RuleDerivedGeneralization.solution_formulas_binder_support)
      in Support.
    apply RuleDerivedTelescope.law_binders_environment_external_agree.
    intros x E. subst b. unfold solution_environment.
    apply Agree. left. rewrite OpenA.
    eapply (proj1 (RuleDerivedActualWitnesses.telescope_binder_support n)); eauto.
  - rewrite (proj2 RuleDerivedGeneralization.solution_formulas_binder_support)
      in Support.
    apply RuleDerivedTelescope.law_binders_environment_external_agree.
    intros x E. subst b. unfold solution_environment.
    apply Agree. right. rewrite OpenD.
    eapply (proj2 (RuleDerivedActualWitnesses.telescope_binder_support n)); eauto.
Qed.

(** Повышение границы сохраняет исходный аннотированный контекст и точный
    счётчик, не требуя корректности инстанцированной секвенции на прежней
    границе. Для равных пар [(mark, c)] идентичность позиции не заявляется. *)
Theorem residual_continuation_wf_preserve_demand :
  forall n l old count derived base B (env : environment B) (g : goal B) rho,
  scoped_instance rho ->
  context_wf n l (derived :: base) ->
  environment_wf n l env -> goal_wf n l g ->
  demand_uniform old l
    ((true, solution_closure rho derived) ::
      innermost_unmarked (solution_context rho base)) B
    (solution_environment rho env) (solution_goal rho g) count ->
  let xs := residual_rectangle n l in
  let bound := Nat.max (Nat.max n old)
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs))) in
  let dc := solution_closure rho derived in
  let bc := solution_context rho base in
  old <= bound /\
  context_wf bound l (dc :: bc) /\
  environment_wf bound l (solution_environment rho env) /\
  goal_wf bound l (solution_goal rho g) /\
  demand_uniform bound l ((true, dc) :: innermost_unmarked bc) B
    (solution_environment rho env) (solution_goal rho g) count /\
  ((count = 0 /\
    uniform bound l bc B (solution_environment rho env) (solution_goal rho g)) \/
   (0 < count /\ innermost_selected_wf dc bc bound l)).
Proof.
  intros n l old count derived base B env g rho Scoped CW EW GW D. cbn zeta.
  set (xs := residual_rectangle n l).
  set (bound := Nat.max (Nat.max n old)
    (S (residual_max (flat_map (fun x => term_ids (rho x)) xs)))).
  destruct (residual_scoped_sequent_wf_same_level n l old
    (derived :: base) B env g rho Scoped CW EW GW)
    as [Old [N [SolCW [SolEW SolGW]]]].
  change (old <= bound) in Old.
  change (context_wf bound l
    (solution_closure rho derived :: solution_context rho base)) in SolCW.
  pose proof (proj1 RuleReductionDemandRaising.demand_bound_mutual old l
    ((true, solution_closure rho derived) ::
      innermost_unmarked (solution_context rho base))
    B (solution_environment rho env) (solution_goal rho g) count D bound Old)
    as Raised.
  split; [exact Old|]. split; [exact SolCW|]. split; [exact SolEW|].
  split; [exact SolGW|]. split; [exact Raised|].
  destruct count as [|count].
  - left. split; [reflexivity|].
    eapply derived_zero_demand_elimination. exact Raised.
  - right. split; [lia|].
    assert (Erased : context_wf bound l (demand_erase
      ((true, solution_closure rho derived) ::
        innermost_unmarked (solution_context rho base)))).
    { unfold demand_erase, innermost_unmarked. simpl.
      rewrite map_map. simpl. now rewrite map_id. }
    eapply (proj1 (innermost_selected_wf_mutual
      (solution_closure rho derived) (solution_context rho base) bound l)
      bound l _ B (solution_environment rho env) (solution_goal rho g)
      (S count) Raised (le_n bound) (le_n l) Erased SolEW SolGW []);
      [reflexivity|lia].
Qed.

(** При перечисленных условиях конечный сертификат запроса позволяет
    получить корректную секвенцию продолжения на большей границе. Счётчик
    и помеченный контекст полученной аннотации сохраняются при подъёме.
    Нулевой счётчик даёт чистый вывод без производной; положительный —
    свойство [innermost_selected_wf]. Теорема использует заданный сертификат,
    а не утверждает его существование для произвольного запроса. *)
Theorem residual_forward_wf_preserve_demand :
  forall B0 (root : RuleFormulas.goal B0) program B
    (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s rho h (S : store_normalizes (store s))
    vs a' d' sigma prepared mid,
  RuleSearchCompleteness.symbolic_invariant root program ->
  RuleSearchCompleteness.symbolic_reachable root program
    (RuleSearchCompleteness.Symbolic_goal B (RuleFormulas.GRule q n a d k)) ->
  RuleSearchCompleteness.symbolic_context_reachable root program ctx ->
  RuleSearch.leaf_wf ctx env level (RuleFormulas.GRule q n a d k) s ->
  RuleSearchCompletenessMatchingEligibility.matching_well_formed
    (RuleSearch.RLeaf ctx env level (RuleFormulas.GRule q n a d k) s) ->
  store_model rho (store s) -> scoped_instance rho ->
  bounded_uniform (Datatypes.S h) (next_id s) level
    (solution_context rho (RuleSearchBridge.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal
      (RuleFormulas.GRule q n a d k))) ->
  RulePreparation.prepare level s S env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionCertificateFinite.finite_certificate
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  represents_below (next_id prepared) rho mid ->
  exists (Smid : store_normalizes (store mid)) residual old bound count,
    let dc := {| RuleFormulas.closure_binders := B;
      RuleFormulas.closure_clause :=
        RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
      RuleFormulas.closure_env := env |} in
    let c := solution_closure residual
      (RuleSearchBridge.translate_closure dc) in
    let base := solution_context residual
      (RuleSearchBridge.translate_context ctx) in
    scoped_instance residual /\ store_model residual (store mid) /\
    same_below (next_id s) rho residual /\ old <= bound /\
    demand_uniform old level ((true, c) :: innermost_unmarked base) B
      (solution_environment residual env)
      (solution_goal residual (RuleTranslation.translate_goal k)) count /\
    context_wf bound level (c :: base) /\
    environment_wf bound level (solution_environment residual env) /\
    goal_wf bound level (solution_goal residual (RuleTranslation.translate_goal k)) /\
    demand_uniform bound level ((true, c) :: innermost_unmarked base) B
      (solution_environment residual env)
      (solution_goal residual (RuleTranslation.translate_goal k)) count /\
    ((count = 0 /\ uniform bound level base B
       (solution_environment residual env)
       (solution_goal residual (RuleTranslation.translate_goal k))) \/
     (0 < count /\ innermost_selected_wf c base bound level)).
Proof.
  intros B0 root program B ctx env level q n a d k s rho h S vs a' d'
    sigma prepared mid Invariant Reach Ctx W Match Model Scoped U Prep Cert Rep.
  destruct (RuleReductionCertificateForward.forward_query_to_annotated_continuation
    B0 root program B ctx env level q n a d k s rho h S vs a' d' sigma
    prepared mid Invariant Reach Ctx W Match Model Scoped U Prep Cert Rep)
    as [Smid [residual [old [height [count Forward]]]]].
  cbn zeta in Forward.
  destruct Forward as [Next [MidBound [QueryBound [InitialBound
    [RScoped [RModel [Same [Leaf [MatchK [ReachK [CtxK [Pure Annotated]]]]]]]]]]]].
  set (dc := {| RuleFormulas.closure_binders := B;
    RuleFormulas.closure_clause :=
      RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
    RuleFormulas.closure_env := env |}).
  change (RuleSearch.leaf_wf (dc :: ctx) env level k mid) in Leaf.
  destruct Leaf as [State [Context [Environment Goal]]].
  assert (PC : context_wf (next_id mid) level
    (RuleSearchBridge.translate_closure dc ::
      RuleSearchBridge.translate_context ctx)).
  { change (context_wf (next_id mid) level
      (RuleSearchBridge.translate_context (dc :: ctx))).
    apply RuleSearchBridge.translate_context_wf. exact Context. }
  assert (PG : goal_wf (next_id mid) level (RuleTranslation.translate_goal k)).
  { apply (proj2 (proj1 RuleTranslation.translate_wf _ k _ _)). exact Goal. }
  change (demand_uniform old level
    ((true, solution_closure residual (RuleSearchBridge.translate_closure dc)) ::
      innermost_unmarked
        (solution_context residual (RuleSearchBridge.translate_context ctx))) B
    (solution_environment residual env)
    (solution_goal residual (RuleTranslation.translate_goal k)) count) in Annotated.
  pose proof (residual_continuation_wf_preserve_demand (next_id mid) level old
    count (RuleSearchBridge.translate_closure dc)
    (RuleSearchBridge.translate_context ctx) B env
    (RuleTranslation.translate_goal k) residual RScoped PC Environment PG Annotated)
    as Result.
  cbn zeta in Result.
  set (bound := Nat.max (Nat.max (next_id mid) old)
    (Datatypes.S (residual_max (flat_map (fun x => term_ids (residual x))
      (residual_rectangle (next_id mid) level))))) in Result.
  destruct Result as [Old [CW [EW [GW [Raised Cases]]]]].
  exists Smid, residual, old, bound, count.
  cbn zeta. fold dc.
  split; [exact RScoped|]. split; [exact RModel|]. split; [exact Same|].
  split; [exact Old|]. split; [exact Annotated|]. split; [exact CW|].
  split; [exact EW|]. split; [exact GW|]. now split.
Qed.

(** Исходная программа после нормализации ответа и параллельной подстановки
    свидетелей совпадает по поддержке с программой под произвольной моделью
    ответа. Синтаксическое обобщение используется точно как в [derive_ctx];
    ограничения границ и представление модели конечным store не нужны. *)
Theorem residual_actual_supported_context :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid)) rho ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  store_model rho (store mid) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  RuleDerivedGeneralization.supported_context_rel
    (solution_context parallel
      (solution_context (normal_substitution (store mid) Smid)
        (RuleSearchBridge.translate_context ctx)))
    (solution_context rho (RuleSearchBridge.translate_context ctx)).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho ws WF Prep Emits Model. cbn zeta.
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma).
  set (parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x).
  destruct WF as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits)
    as [u [next [Reach Step]]].
  pose proof (RuleDerivedGeneralization.query_answer_quantified_pure_context_fresh
    B level s Sin env ctx q n a d k vs a' d' sigma prepared u mid next Smid
    Prep (proj1 SW) QW EW CW Reach Step) as Fresh.
  cbn zeta in Fresh.
  change (forall c, In c ctx -> forall x, In x xs ->
    ~ In x (clause_logical_support
      (solution_clause (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_clause (RuleFormulas.closure_clause c)))) /\
    (forall b, In b (clause_binder_support
      (RuleTranslation.translate_clause (RuleFormulas.closure_clause c))) ->
      ~ In x (term_logical_support
        (solution_environment (normal_substitution (store mid) Smid)
          (RuleFormulas.closure_env c) b)))) in Fresh.
  assert (Clause : forall c, In c ctx ->
    solution_clause parallel
      (solution_clause (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_clause (RuleFormulas.closure_clause c))) =
    solution_clause rho (RuleTranslation.translate_clause
      (RuleFormulas.closure_clause c))).
  { intros c Ic. transitivity (solution_clause rho
      (solution_clause (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_clause (RuleFormulas.closure_clause c)))).
    - apply (proj2 RuleDerivedActualWitnesses.solution_formulas_support_agree).
      intros x X. unfold parallel.
      destruct (in_dec variable_eq_dec x xs) as [Q|Q]; [|reflexivity].
      exfalso. exact (proj1 (Fresh c Ic x Q) X).
    - rewrite (proj2
        RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
      apply (proj2 RuleDerivedTelescope.solution_formulas_pointwise).
      intros x.
      now apply RuleSearchCompleteness.model_absorbs_normal_substitution. }
  assert (Env : forall c, In c ctx ->
    forall b, In b (clause_binder_support
      (RuleTranslation.translate_clause (RuleFormulas.closure_clause c))) ->
    instance parallel
      (instance (normal_substitution (store mid) Smid)
        (RuleFormulas.closure_env c b)) =
    instance rho (RuleFormulas.closure_env c b)).
  { intros c Ic b Bc. transitivity (instance rho
      (instance (normal_substitution (store mid) Smid)
        (RuleFormulas.closure_env c b))).
    - apply RuleDerivedActualWitnesses.instance_logical_support_agree.
      intros x X. unfold parallel.
      destruct (in_dec variable_eq_dec x xs) as [Q|Q]; [|reflexivity].
      exfalso. exact (proj2 (Fresh c Ic x Q) b Bc X).
    - rewrite instance_compose.
      apply RuleDerivedActualWitnesses.instance_logical_support_agree.
      intros x _.
      now apply RuleSearchCompleteness.model_absorbs_normal_substitution. }
  assert (Pair : forall c, In c ctx ->
    RuleDerivedGeneralization.supported_closure_rel
      (solution_closure parallel
        (solution_closure (normal_substitution (store mid) Smid)
          (RuleSearchBridge.translate_closure c)))
      (solution_closure rho (RuleSearchBridge.translate_closure c))).
  { intros c Ic. pose proof (Clause c Ic) as CE.
    pose proof (Env c Ic) as EE.
    destruct c as [X cl ec]. simpl in *.
    unfold solution_closure. cbn.
    rewrite CE. constructor. intros b Ib.
    rewrite (proj2 RuleDerivedGeneralization.solution_formulas_binder_support)
      in Ib.
    unfold solution_environment. apply EE. exact Ib. }
  split.
  - intros c I.
    unfold solution_context, RuleSearchBridge.translate_context in I.
    apply in_map_iff in I. destruct I as [c1 [<- I]].
    apply in_map_iff in I. destruct I as [c2 [<- I]].
    apply in_map_iff in I. destruct I as [rc [<- I]].
    exists (solution_closure rho (RuleSearchBridge.translate_closure rc)).
    split.
    + unfold solution_context, RuleSearchBridge.translate_context.
      apply in_map. apply in_map. exact I.
    + apply Pair. exact I.
  - intros c I.
    unfold solution_context, RuleSearchBridge.translate_context in I.
    apply in_map_iff in I. destruct I as [c1 [<- I]].
    apply in_map_iff in I. destruct I as [rc [<- I]].
    exists (solution_closure parallel
      (solution_closure (normal_substitution (store mid) Smid)
        (RuleSearchBridge.translate_closure rc))).
    split.
    + unfold solution_context, RuleSearchBridge.translate_context.
      apply in_map. apply in_map. apply in_map. exact I.
    + apply Pair. exact I.
Qed.

(** Параллельная замена может перестать быть scoped из-за выбранных
    свидетелей. Тем не менее её ограничение исходным прямоугольником
    корректно на вычисленной границе, если конечный список свидетелей
    допустим на этой границе. Значения вне прямоугольника заменены
    константой только во вспомогательной подстановке. *)
Theorem residual_parallel_restrict_wf :
  forall n l old lev rho quantified ws,
  scoped_instance rho -> l <= lev ->
  let support := residual_rectangle n l in
  let bound := Nat.max old
    (S (residual_max (flat_map (fun x => term_ids (rho x)) support))) in
  Forall (proof_term bound lev) ws ->
  let parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x in
  substitution_wf bound lev (residual_restrict support parallel) /\
  (forall x, In x support -> residual_restrict support parallel x = parallel x).
Proof.
  intros n l old lev rho quantified ws Scoped Levels. cbn zeta. intro WW.
  set (support := residual_rectangle n l).
  set (bound := Nat.max old
    (S (residual_max (flat_map (fun x => term_ids (rho x)) support)))).
  set (parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x).
  destruct (residual_rectangle_restrict_wf n l rho old Scoped) as [_ RW].
  change (substitution_wf bound l (residual_restrict support rho)) in RW.
  change (Forall (proof_term bound lev) ws) in WW.
  split.
  - intro x. unfold residual_restrict.
    destruct (in_dec variable_eq_dec x support) as [InX|NotIn].
    + unfold parallel. destruct (in_dec variable_eq_dec x quantified).
      * apply RuleDerivedWitnesses.quantified_witness_assignment_wf. exact WW.
      * pose proof (RW x) as W.
        rewrite residual_restrict_agree in W by exact InX.
        destruct W as [Ids Scope]. split; [exact Ids|].
        eapply scoped_term_mono; eauto.
    + split; simpl; [intros i H; contradiction|exact I].
  - apply residual_restrict_agree.
Qed.

(** Фактический ограниченный вывод запроса можно инстанцировать полной
    параллельной подстановкой произвольной scoped-модели и допустимых
    свидетелей. Уровень и граница могут увеличиваться; высота не растёт.
    Глобальная scoped-корректность самой параллельной подстановки не нужна. *)
Theorem residual_parallel_bounded_uniform :
  forall h n l old lev ctx B (env : environment B) (g : goal B)
    rho quantified ws,
  scoped_instance rho -> l <= lev ->
  context_wf n l ctx -> environment_wf n l env -> goal_wf n l g ->
  bounded_uniform h n l ctx B env g ->
  let support := residual_rectangle n l in
  let bound := Nat.max (Nat.max n old)
    (S (residual_max (flat_map (fun x => term_ids (rho x)) support))) in
  Forall (proof_term bound lev) ws ->
  let parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x in
  bounded_uniform h bound lev (solution_context parallel ctx) B
    (solution_environment parallel env) (solution_goal parallel g).
Proof.
  intros h n l old lev ctx B env g rho quantified ws Scoped Levels CW EW GW U.
  cbn zeta. intro WW.
  set (support := residual_rectangle n l).
  set (bound := Nat.max (Nat.max n old)
    (S (residual_max (flat_map (fun x => term_ids (rho x)) support)))).
  set (parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x).
  change (Forall (proof_term bound lev) ws) in WW.
  destruct (residual_parallel_restrict_wf n l (Nat.max n old) lev rho
    quantified ws Scoped Levels WW) as [SubW Agree].
  change (substitution_wf bound lev (residual_restrict support parallel)) in SubW.
  assert (NB : n <= bound) by (unfold bound; lia).
  assert (Raised : bounded_uniform h bound lev ctx B env g).
  { eapply quantitative_raise_wf; eauto. }
  assert (CW' : context_wf bound lev ctx).
  { eapply context_wf_mono; eauto. }
  assert (EW' : environment_wf bound lev env).
  { intros b. eapply runtime_wf_mono; [exact NB|exact Levels|apply EW]. }
  assert (GW' : goal_wf bound lev g).
  { eapply (proj1 formulas_wf_mono); eauto. }
  assert (Goal : forall x, In x (goal_logical_support g) -> In x support).
  { intros x X. unfold support. eapply (proj1 residual_formula_rectangle_mutual);
      eauto. }
  assert (Env : forall b x,
    In x (term_logical_support (env b)) -> In x support).
  { intros b x X. unfold support. eapply residual_runtime_support_rectangle;
      [apply EW|exact X]. }
  assert (Context : forall c, In c ctx -> residual_covers_closure support c).
  { intros c C. pose proof CW as W.
    apply Forall_forall with (x := c) in W; [|exact C].
    split.
    - intros x X. unfold support.
      eapply (proj2 residual_formula_rectangle_mutual); [apply W|exact X].
    - intros b x X. unfold support.
      eapply residual_runtime_support_rectangle; [apply W|exact X]. }
  assert (Sub : bounded_uniform h bound lev
    (solution_context (residual_restrict support parallel) ctx) B
    (solution_environment (residual_restrict support parallel) env)
    (solution_goal (residual_restrict support parallel) g)).
  { eapply (proj1 quantitative_substitute_mutual); eauto. }
  assert (SubCW : context_wf bound lev
    (solution_context (residual_restrict support parallel) ctx)).
  { now apply solution_context_wf. }
  assert (SubEW : environment_wf bound lev
    (solution_environment (residual_restrict support parallel) env)).
  { now apply solution_environment_wf. }
  assert (SubGW : goal_wf bound lev
    (solution_goal (residual_restrict support parallel) g)).
  { now apply (proj1 solution_formulas_wf). }
  rewrite <- (residual_restrict_goal B g support parallel Goal).
  eapply (proj1 quantitative_supported_transport_mutual); [exact Sub| | | | | | |].
  - exact SubCW.
  - exact SubEW.
  - exact SubGW.
  - now apply residual_restrict_context_supported.
  - eapply residual_restrict_context_wf; eauto.
  - eapply residual_restrict_environment_wf; eauto.
  - intros b _. unfold solution_environment.
    apply residual_restrict_term. apply Env.
Qed.

(** Раскрытое тело фактической производной совпадает с раскрытым
    заключением исходного закона под произвольной моделью [rho] состояния
    ответа. Порядок свидетелей определяется действительной подготовкой;
    ограниченность образов [rho] и последующее состояние не предполагаются. *)
Theorem residual_actual_opened_conclusion_image :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid)) rho ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  store_model rho (store mid) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let mu := Matching.match_image vs sigma in
  let values := fun i => instance parallel
    (instance (normal_substitution (store mid) Smid)
      (instance mu (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  solution_clause parallel
    (RuleTranslation.translate_clause
      (RulePreparation.norm_clause (store mid) Smid
        (RulePreparationDerive.sigma_subst_clause
          (fun x => match StoreImpl.lookup x sigma with
                    | Some u => u | None => LVar x end) d'))) =
  RuleDerivedTelescope.pure_telescope_open_clause n values
    (solution_clause rho (RuleTranslation.translate_clause d)).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho ws WF Prep Emits Model. cbn zeta.
  assert (Len : length vs = n).
  { destruct (RulePreparation.prepare_spec B level s Sin env q n a d
      vs a' d' sigma prepared Prep) as [L _]. exact L. }
  destruct (RuleDerivedActualWitnesses.prepare_opened_telescope_exact B level
    s Sin env q n a d vs a' d' sigma prepared Prep) as [_ Opened].
  assert (SigmaEq : forall x,
    (match StoreImpl.lookup x sigma with Some u => u | None => LVar x end) =
    Matching.match_image vs sigma x).
  { intro x. unfold Matching.match_image.
    destruct (in_dec variable_eq_dec x vs) as [I|I]; [reflexivity|].
    destruct (StoreImpl.lookup x sigma) as [u|] eqn:L; [|reflexivity].
    exfalso. apply I. eapply RuleSearchFreshness.prepare_sigma_domain; eauto. }
  rewrite RuleReductionSyntacticBridge.bridge_translate_norm_clause.
  rewrite (proj2 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
  rewrite (proj2 RuleDerivedTelescope.solution_formulas_pointwise _ _ _ _ SigmaEq).
  rewrite Opened.
  rewrite <- (@RuleDerivedTelescope.pure_telescope_open_translate n B d (Cst 0)
    (map (fun v => LVar v) vs) ltac:(rewrite length_map, Len; lia)).
  rewrite RuleDerivedTelescope.pure_telescope_solution_three.
  assert (MatchBelow : same_below (next_id s)
    (Matching.match_image vs sigma) (fun x => LVar x)).
  { intros x Below. apply RuleReductionSyntacticMatching.match_image_outside.
    intro InVs.
    pose proof (RuleSearchFreshness.prepare_vs_above B level s Sin env q n a d
      vs a' d' sigma prepared Prep x InVs). lia. }
  assert (MatchD : solution_clause (Matching.match_image vs sigma)
    (RuleTranslation.translate_clause d) = RuleTranslation.translate_clause d).
  { transitivity (solution_clause (fun x => LVar x)
      (RuleTranslation.translate_clause d)).
    - apply (proj2 solution_formulas_same_below _ _ (next_id s) level).
      + apply (proj2 (proj2 RuleTranslation.translate_wf _ _ _ _)).
        exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 WF)))))).
      + exact MatchBelow.
    - apply (proj2 PureSearchCompleteness.solution_formula_identity). }
  rewrite MatchD.
  rewrite <- Opened.
  rewrite (proj2 (residual_actual_parallel_law_formulas B ctx env level q n
    a d k s Sin vs a' d' sigma prepared mid Smid rho ws WF Prep Emits Model)).
  reflexivity.
Qed.

(** Из ограниченной обратной цепочки конкретной производной под моделью
    [rho] извлекаются её допустимые кванторные свидетели и цепочка
    раскрытого заключения закона. Снятые кванторы точно учитываются во
    входной высоте; весь лексический префикс остаётся чистым контекстом. *)
Theorem residual_actual_extract_opened_conclusion :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho bound lev D p t h,
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let body := RulePreparation.norm_clause (store mid) Smid
    (RulePreparationDerive.sigma_subst_clause
      (fun x => match StoreImpl.lookup x sigma with
                | Some u => u | None => LVar x end) d') in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  store_model rho (store mid) ->
  context_wf bound lev D -> environment_wf bound lev (solution_environment rho env) ->
  clause_wf bound lev
    (solution_clause rho
      (RuleTranslation.translate_clause (RulePreparationDerive.close_many xs body))) ->
  bounded_uniform_back h bound lev D B (solution_environment rho env)
    (solution_clause rho
      (RuleTranslation.translate_clause (RulePreparationDerive.close_many xs body)))
    p t ->
  exists ws remaining,
    length ws = length xs /\ Forall (proof_term bound lev) ws /\
    h = length xs + remaining /\
    let parallel := fun x => if in_dec variable_eq_dec x xs
      then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
    let values := fun i => instance parallel
      (instance (normal_substitution (store mid) Smid)
        (instance (Matching.match_image vs sigma)
          (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
    bounded_uniform_back remaining bound lev D B (solution_environment rho env)
      (RuleDerivedTelescope.pure_telescope_open_clause n values
        (solution_clause rho (RuleTranslation.translate_clause d))) p t.
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho bound lev D p t h. cbn zeta.
  intros WF Prep Emits Model CW EW DW Back.
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
    in *.
  set (body := RulePreparation.norm_clause (store mid) Smid
    (RulePreparationDerive.sigma_subst_clause
      (fun x => match StoreImpl.lookup x sigma with
                | Some u => u | None => LVar x end) d')) in *.
  destruct (quantitative_close_many_back_parallel xs h bound lev D B
    (solution_environment rho env) body rho p t
    ltac:(unfold xs, quantitative_actual_quantified; apply NoDup_nodup)
    CW EW DW Back) as [ws [remaining [Len [WW [Height Opened]]]]].
  exists ws, remaining. repeat split; try assumption.
  cbn zeta. unfold body, xs in Opened.
  rewrite (residual_actual_opened_conclusion_image B ctx env level q n a d k
    s Sin vs a' d' sigma prepared mid Smid rho ws WF Prep Emits Model) in Opened.
  exact Opened.
Qed.

(** Для заданной общей границы достаточно проверить образы только на
    конечном списке поддержки и конечный список свидетелей. Остальные
    значения произвольной подстановки не ограничиваются. *)
Lemma residual_parallel_restrict_wf_at :
  forall support quantified ws rho bound lev,
  (forall x, In x support -> proof_term bound lev (rho x)) ->
  Forall (proof_term bound lev) ws ->
  let parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x in
  substitution_wf bound lev (residual_restrict support parallel).
Proof.
  intros support quantified ws rho bound lev Image WW. cbn zeta.
  intros x. unfold residual_restrict.
  destruct (in_dec variable_eq_dec x support) as [InX|NotIn].
  - destruct (in_dec variable_eq_dec x quantified).
    + now apply RuleDerivedWitnesses.quantified_witness_assignment_wf.
    + now apply Image.
  - split; simpl; [intros i H; contradiction|exact I].
Qed.

(** При явной общей границе корректная секвенция инстанцируется параллельной
    подстановкой с сохранением высоты. Условие на [rho] касается только
    конечного прямоугольника исходной секвенции, а не всех её образов. *)
Theorem residual_parallel_bounded_uniform_at :
  forall h n l bound lev ctx B (env : environment B) (g : goal B)
    rho quantified ws,
  n <= bound -> l <= lev ->
  context_wf n l ctx -> environment_wf n l env -> goal_wf n l g ->
  bounded_uniform h n l ctx B env g ->
  (forall x, In x (residual_rectangle n l) -> proof_term bound lev (rho x)) ->
  Forall (proof_term bound lev) ws ->
  let parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x in
  bounded_uniform h bound lev (solution_context parallel ctx) B
    (solution_environment parallel env) (solution_goal parallel g).
Proof.
  intros h n l bound lev ctx B env g rho quantified ws NB Levels CW EW GW U
    Image WW. cbn zeta.
  set (support := residual_rectangle n l).
  set (parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x).
  assert (SubW : substitution_wf bound lev (residual_restrict support parallel)).
  { unfold support, parallel. eapply residual_parallel_restrict_wf_at; eauto. }
  assert (Raised : bounded_uniform h bound lev ctx B env g).
  { eapply quantitative_raise_wf; eauto. }
  assert (CW' : context_wf bound lev ctx).
  { eapply context_wf_mono; eauto. }
  assert (EW' : environment_wf bound lev env).
  { intros b. eapply runtime_wf_mono; [exact NB|exact Levels|apply EW]. }
  assert (GW' : goal_wf bound lev g).
  { eapply (proj1 formulas_wf_mono); eauto. }
  assert (Goal : forall x, In x (goal_logical_support g) -> In x support).
  { intros x X. unfold support. eapply (proj1 residual_formula_rectangle_mutual);
      eauto. }
  assert (Env : forall b x,
    In x (term_logical_support (env b)) -> In x support).
  { intros b x X. unfold support. eapply residual_runtime_support_rectangle;
      [apply EW|exact X]. }
  assert (Context : forall c, In c ctx -> residual_covers_closure support c).
  { intros c C. pose proof CW as W.
    apply Forall_forall with (x := c) in W; [|exact C].
    split.
    - intros x X. unfold support.
      eapply (proj2 residual_formula_rectangle_mutual); [apply W|exact X].
    - intros b x X. unfold support.
      eapply residual_runtime_support_rectangle; [apply W|exact X]. }
  assert (Sub : bounded_uniform h bound lev
    (solution_context (residual_restrict support parallel) ctx) B
    (solution_environment (residual_restrict support parallel) env)
    (solution_goal (residual_restrict support parallel) g)).
  { eapply (proj1 quantitative_substitute_mutual); eauto. }
  assert (SubCW : context_wf bound lev
    (solution_context (residual_restrict support parallel) ctx)).
  { now apply solution_context_wf. }
  assert (SubEW : environment_wf bound lev
    (solution_environment (residual_restrict support parallel) env)).
  { now apply solution_environment_wf. }
  assert (SubGW : goal_wf bound lev
    (solution_goal (residual_restrict support parallel) g)).
  { now apply (proj1 solution_formulas_wf). }
  rewrite <- (residual_restrict_goal B g support parallel Goal).
  eapply (proj1 quantitative_supported_transport_mutual); [exact Sub| | | | | | |].
  - exact SubCW.
  - exact SubEW.
  - exact SubGW.
  - now apply residual_restrict_context_supported.
  - eapply residual_restrict_context_wf; eauto.
  - eapply residual_restrict_environment_wf; eauto.
  - intros b _. unfold solution_environment.
    apply residual_restrict_term. apply Env.
Qed.

(** Корректность параллельно инстанцированной секвенции при той же
    конечной проверке образов и свидетелей, что и для переноса вывода. *)
Theorem residual_parallel_sequent_wf_at :
  forall n l bound lev ctx B (env : environment B) (g : goal B)
    rho quantified ws,
  n <= bound -> l <= lev ->
  context_wf n l ctx -> environment_wf n l env -> goal_wf n l g ->
  (forall x, In x (residual_rectangle n l) -> proof_term bound lev (rho x)) ->
  Forall (proof_term bound lev) ws ->
  let parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x in
  context_wf bound lev (solution_context parallel ctx) /\
  environment_wf bound lev (solution_environment parallel env) /\
  goal_wf bound lev (solution_goal parallel g).
Proof.
  intros n l bound lev ctx B env g rho quantified ws NB Levels CW EW GW
    Image WW. cbn zeta.
  set (support := residual_rectangle n l).
  set (parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x).
  assert (SubW : substitution_wf bound lev (residual_restrict support parallel)).
  { unfold support, parallel. eapply residual_parallel_restrict_wf_at; eauto. }
  assert (CW' : context_wf bound lev ctx).
  { eapply context_wf_mono; eauto. }
  assert (EW' : environment_wf bound lev env).
  { intros b. eapply runtime_wf_mono; [exact NB|exact Levels|apply EW]. }
  assert (GW' : goal_wf bound lev g).
  { eapply (proj1 formulas_wf_mono); eauto. }
  assert (Goal : forall x, In x (goal_logical_support g) -> In x support).
  { intros x X. unfold support. eapply (proj1 residual_formula_rectangle_mutual);
      eauto. }
  assert (Env : forall b x,
    In x (term_logical_support (env b)) -> In x support).
  { intros b x X. unfold support. eapply residual_runtime_support_rectangle;
      [apply EW|exact X]. }
  assert (Context : forall c, In c ctx -> residual_covers_closure support c).
  { intros c C. pose proof CW as W.
    apply Forall_forall with (x := c) in W; [|exact C].
    split.
    - intros x X. unfold support.
      eapply (proj2 residual_formula_rectangle_mutual); [apply W|exact X].
    - intros b x X. unfold support.
      eapply residual_runtime_support_rectangle; [apply W|exact X]. }
  assert (SubCW : context_wf bound lev
    (solution_context (residual_restrict support parallel) ctx)).
  { now apply solution_context_wf. }
  assert (SubEW : environment_wf bound lev
    (solution_environment (residual_restrict support parallel) env)).
  { now apply solution_environment_wf. }
  assert (SubGW : goal_wf bound lev
    (solution_goal (residual_restrict support parallel) g)).
  { now apply (proj1 solution_formulas_wf). }
  split.
  - eapply residual_restrict_context_wf; eauto.
  - split.
    + eapply residual_restrict_environment_wf; eauto.
    + rewrite <- (residual_restrict_goal B g support parallel Goal). exact SubGW.
Qed.

(** Ограниченный вывод фактического запроса переносится в чистый контекст
    исходного закона с теми же параллельными свидетелями и произвольной
    моделью ответа. Проверяются только конечный прямоугольник образов,
    допустимость свидетелей и корректность полного лексического контекста.
    Высота запроса не увеличивается. *)
Theorem residual_actual_query_under_law_at :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho base_bound bound lev h ws prefix,
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := solution_context rho (RuleSearchBridge.translate_context ctx) in
  let D := prefix ++ solution_closure rho law :: base in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> store_model rho (store mid) ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  base_bound <= bound -> level <= lev ->
  (forall x, In x (residual_rectangle base_bound level) ->
    proof_term bound lev (rho x)) ->
  Forall (proof_term bound lev) ws ->
  bounded_uniform h base_bound level
    (solution_context theta (RuleSearchBridge.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf bound lev D ->
  bounded_uniform h bound lev D B
    (solution_environment parallel (solution_environment theta env))
    (solution_goal parallel (solution_goal theta (RuleTranslation.translate_goal q))).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound bound lev h ws prefix. cbn zeta.
  intros WF Prep Emits MidW Model Bs Bm Bound Level Image WW Query FullW.
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma).
  set (theta := normal_substitution (store mid) Smid).
  set (parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x).
  set (law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |}).
  set (base := solution_context rho (RuleSearchBridge.translate_context ctx)).
  set (D := prefix ++ solution_closure rho law :: base).
  destruct (quantitative_actual_mid_sequent_wf B ctx env level q n a d k s
    mid Smid base_bound WF MidW Bs Bm) as [CW [EW GW]].
  change (context_wf base_bound level
    (solution_context theta (RuleSearchBridge.translate_context ctx))) in CW.
  change (environment_wf base_bound level (solution_environment theta env)) in EW.
  change (goal_wf base_bound level
    (solution_goal theta (RuleTranslation.translate_goal q))) in GW.
  pose proof (residual_parallel_bounded_uniform_at h base_bound level bound lev
    (solution_context theta (RuleSearchBridge.translate_context ctx)) B
    (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q))
    rho xs ws Bound Level CW EW GW Query Image WW) as Source.
  pose proof (residual_parallel_sequent_wf_at base_bound level bound lev
    (solution_context theta (RuleSearchBridge.translate_context ctx)) B
    (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q))
    rho xs ws Bound Level CW EW GW Image WW) as [SourceCW [SourceEW SourceGW]].
  change (bounded_uniform h bound lev
    (solution_context parallel
      (solution_context theta (RuleSearchBridge.translate_context ctx)))
    B (solution_environment parallel (solution_environment theta env))
    (solution_goal parallel (solution_goal theta (RuleTranslation.translate_goal q))))
    in Source.
  assert (Rel : RuleDerivedGeneralization.supported_context_rel
    (solution_context parallel
      (solution_context theta (RuleSearchBridge.translate_context ctx))) base).
  { unfold parallel, xs, theta, base.
    eapply residual_actual_supported_context; eauto. }
  assert (BaseW : context_wf bound lev base).
  { unfold D in FullW. unfold context_wf in *.
    apply Forall_forall. intros c InC.
    apply Forall_forall with (x := c) in FullW; [exact FullW|].
    apply in_or_app. right. now right. }
  assert (BaseU : bounded_uniform h bound lev base B
    (solution_environment parallel (solution_environment theta env))
    (solution_goal parallel (solution_goal theta (RuleTranslation.translate_goal q)))).
  { eapply (proj1 quantitative_supported_transport_mutual);
      [exact Source|exact SourceCW|exact SourceEW|exact SourceGW|exact Rel|
       exact BaseW|exact SourceEW|].
    intros. reflexivity. }
  eapply (proj1 quantitative_context_weaken_mutual); [exact BaseU|].
  split.
  - intros c InC. unfold D. apply in_or_app. right. now right.
  - intros c InC. right. unfold context_wf in FullW.
    apply Forall_forall with (x := c) in FullW; assumption.
Qed.

(** Значения телескопа закона, вычисленные из действительного matcher,
    нормализации ответа и тех же параллельных свидетелей, допустимы на
    общей границе. Ограниченность [rho] проверяется только на конечном
    прямоугольнике, покрывающем имена подготовленного запроса. *)
Theorem residual_actual_law_values_wf_at :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho base_bound bound lev ws,
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  base_bound <= bound -> level <= lev ->
  (forall x, In x (residual_rectangle base_bound level) ->
    proof_term bound lev (rho x)) ->
  Forall (proof_term bound lev) ws ->
  forall i, i < n ->
  proof_term bound lev
    (instance parallel
      (instance (normal_substitution (store mid) Smid)
        (instance (Matching.match_image vs sigma)
          (nth i (map (fun v => LVar v) vs) (Cst 0))))).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound bound lev ws. cbn zeta.
  intros WF Prep Emits MidW Bs Bm Bound Level Image WW i I.
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma).
  set (parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x).
  assert (Len : length vs = n).
  { destruct (RulePreparation.prepare_spec B level s Sin env q n a d
      vs a' d' sigma prepared Prep) as [L _]. exact L. }
  assert (V : In (nth i vs (0, 0)) vs).
  { apply nth_In. lia. }
  assert (VW : proof_term base_bound level (LVar (nth i vs (0, 0)))).
  { eapply RuleDerivedActualWitnesses.actual_prepare_answer_fresh_proof_term;
      eauto; lia. }
  assert (SW : RuleSearchInvariantsSupport.match_store_wf base_bound level sigma).
  { eapply RuleDerivedActualWitnesses.actual_prepare_match_store_wf;
      eauto; lia. }
  assert (MuW : proof_term base_bound level
    (instance (Matching.match_image vs sigma)
      (nth i (map (fun v => LVar v) vs) (Cst 0)))).
  { assert (Nth : nth i (map (fun v => @LVar Empty_set v) vs) (Cst 0) =
      LVar (nth i vs (0, 0))).
    { transitivity (nth i (map (fun v => @LVar Empty_set v) vs)
        (LVar (0, 0))).
      - apply nth_indep. rewrite length_map. lia.
      - apply map_nth. }
    rewrite Nth.
    simpl. unfold Matching.match_image.
    destruct (in_dec variable_eq_dec (nth i vs (0, 0)) vs); [|contradiction].
    destruct (StoreImpl.lookup (nth i vs (0, 0)) sigma) as [t|] eqn:Lookup.
    - eapply SW. exact Lookup.
    - exact VW. }
  assert (ThetaW : proof_term base_bound level
    (instance (normal_substitution (store mid) Smid)
      (instance (Matching.match_image vs sigma)
        (nth i (map (fun v => LVar v) vs) (Cst 0))))).
  { eapply RuleDerivedActualWitnesses.final_normal_instance_proof_term; eauto. }
  set (t := instance (normal_substitution (store mid) Smid)
    (instance (Matching.match_image vs sigma)
      (nth i (map (fun v => LVar v) vs) (Cst 0)))).
  change (proof_term base_bound level t) in ThetaW.
  change (proof_term bound lev (instance parallel t)).
  assert (SubW : substitution_wf bound lev
    (residual_restrict (residual_rectangle base_bound level) parallel)).
  { unfold parallel, xs. eapply residual_parallel_restrict_wf_at; eauto. }
  rewrite <- (residual_restrict_term t (residual_rectangle base_bound level)
    parallel ltac:(intros x X; eapply residual_runtime_support_rectangle; eauto)).
  apply instance_proof_term; [|exact SubW].
  eapply runtime_wf_mono; eauto.
Qed.

(** Закрытая форма того же вывода запроса доступна под исходным законом
    с неизменной высотой и теми же свидетелями. Это форма, требуемая
    полным синтаксическим мостом matcher к посылке закона. *)
Theorem residual_actual_closed_query_under_law_at :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho base_bound bound lev h ws prefix,
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := solution_context rho (RuleSearchBridge.translate_context ctx) in
  let D := prefix ++ solution_closure rho law :: base in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> store_model rho (store mid) ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  base_bound <= bound -> level <= lev ->
  (forall x, In x (residual_rectangle base_bound level) ->
    proof_term bound lev (rho x)) ->
  Forall (proof_term bound lev) ws ->
  bounded_uniform h base_bound level
    (solution_context theta (RuleSearchBridge.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf bound lev D ->
  bounded_uniform h bound lev D Empty_set closed_environment
    (RuleDerivedEnvironment.full_env_goal
      (solution_environment parallel (solution_environment theta env))
      (solution_goal parallel
        (solution_goal theta (RuleTranslation.translate_goal q)))).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound bound lev h ws prefix. cbn zeta.
  intros WF Prep Emits MidW Model Bs Bm Bound Level Image WW Query FullW.
  pose proof (residual_actual_query_under_law_at B ctx env level q n a d k
    s Sin vs a' d' sigma prepared mid Smid rho base_bound bound lev h ws prefix
    WF Prep Emits MidW Model Bs Bm Bound Level Image WW Query FullW) as Query'.
  destruct (quantitative_actual_mid_sequent_wf B ctx env level q n a d k s
    mid Smid base_bound WF MidW Bs Bm) as [CW [EW GW]].
  destruct (residual_parallel_sequent_wf_at base_bound level bound lev
    (solution_context (normal_substitution (store mid) Smid)
      (RuleSearchBridge.translate_context ctx)) B
    (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q))
    rho (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
    ws Bound Level CW EW GW Image WW) as [_ [EnvW GoalW]].
  eapply (proj1 (proj1 quantitative_full_env_close h bound lev _ B _ _
    FullW EnvW GoalW)). exact Query'.
Qed.

(** Конечное условие на образы модели из предыдущих лемм выполнимо для
    любой scoped-подстановки: граница вычисляется до выбора больших
    свидетельств и может покрывать произвольную исходную границу. *)
Corollary residual_rectangle_images_bounded :
  forall n l old lev rho,
  scoped_instance rho -> l <= lev ->
  exists bound,
    old <= bound /\
    (forall x, In x (residual_rectangle n l) ->
      proof_term bound lev (rho x)).
Proof.
  intros n l old lev rho Scoped Levels.
  destruct (residual_rectangle_restrict_wf n l rho old Scoped)
    as [Bound SubW].
  exists (Nat.max old
    (S (residual_max (flat_map (fun x => term_ids (rho x))
      (residual_rectangle n l))))).
  split; [exact Bound|]. intros x InX.
  specialize (SubW x).
  rewrite residual_restrict_agree in SubW by exact InX.
  destruct SubW as [Ids Scope]. split; [exact Ids|].
  eapply scoped_term_mono; eauto.
Qed.

(** Совместный результат для одних и тех же фактических свидетелей:
    закрытый запрос выводится без роста высоты, а каждое значение
    телескопа закона допустимо на той же общей границе. *)
Theorem residual_actual_query_and_values_at :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho base_bound bound lev h ws prefix,
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let values := fun i => instance parallel
    (instance theta (instance (Matching.match_image vs sigma)
      (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let D := prefix ++ solution_closure rho law ::
    solution_context rho (RuleSearchBridge.translate_context ctx) in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> store_model rho (store mid) ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  base_bound <= bound -> level <= lev ->
  (forall x, In x (residual_rectangle base_bound level) ->
    proof_term bound lev (rho x)) ->
  Forall (proof_term bound lev) ws ->
  bounded_uniform h base_bound level
    (solution_context theta (RuleSearchBridge.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf bound lev D ->
  bounded_uniform h bound lev D Empty_set closed_environment
    (RuleDerivedEnvironment.full_env_goal
      (solution_environment parallel (solution_environment theta env))
      (solution_goal parallel
        (solution_goal theta (RuleTranslation.translate_goal q)))) /\
  (forall i, i < n -> proof_term bound lev (values i)).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound bound lev h ws prefix. cbn zeta.
  intros WF Prep Emits MidW Model Bs Bm Bound Level Image WW Query FullW.
  split.
  - eapply residual_actual_closed_query_under_law_at; eauto.
  - eapply residual_actual_law_values_wf_at; eauto.
Qed.

(** Корректность тройного образа посылки и полного окружения телескопа
    для произвольной модели ответа. Граница проверяет только конечный
    прямоугольник исходной секвенции и конечный список свидетелей. *)
Theorem residual_actual_matched_law_wf_at :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho base_bound bound lev ws prefix,
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let mu := Matching.match_image vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let values := fun i => instance parallel
    (instance theta (instance mu (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  let law_env := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel (solution_environment theta
      (solution_environment mu env))) in
  let premise := solution_goal parallel (solution_goal theta
    (solution_goal mu (RuleTranslation.translate_goal a))) in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let D := prefix ++ solution_closure rho law ::
    solution_context rho (RuleSearchBridge.translate_context ctx) in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> store_model rho (store mid) ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  base_bound <= bound -> level <= lev ->
  (forall x, In x (residual_rectangle base_bound level) ->
    proof_term bound lev (rho x)) ->
  Forall (proof_term bound lev) ws ->
  context_wf bound lev D ->
  environment_wf bound lev law_env /\ goal_wf bound lev premise.
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound bound lev ws prefix. cbn zeta.
  intros WF Prep Emits MidW Model Bs Bm Bound Level Image WW FullW.
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma).
  set (mu := Matching.match_image vs sigma).
  set (theta := normal_substitution (store mid) Smid).
  set (parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x).
  set (values := fun i => instance parallel
    (instance theta (instance mu (nth i (map (fun v => LVar v) vs) (Cst 0))))).
  assert (MatchBelow : same_below (next_id s) mu (fun x => LVar x)).
  { intros x Below. unfold mu.
    apply RuleReductionSyntacticMatching.match_image_outside.
    intro V. pose proof (RuleSearchFreshness.prepare_vs_above B level s Sin
      env q n a d vs a' d' sigma prepared Prep x V). lia. }
  assert (MatchEnv : forall b, instance mu (env b) = env b).
  { intro b. transitivity (instance (fun x => LVar x) (env b)).
    - apply instance_same_below with (n := next_id s).
      + exact (proj1 (proj1 (proj2 (proj2 WF)) b)).
      + exact MatchBelow.
    - apply instance_identity. }
  assert (MatchA : solution_goal mu (RuleTranslation.translate_goal a) =
    RuleTranslation.translate_goal a).
  { transitivity (solution_goal (fun x => LVar x)
      (RuleTranslation.translate_goal a)).
    - apply (proj1 solution_formulas_same_below _ _ (next_id s) level).
      + apply (proj2 (proj1 RuleTranslation.translate_wf _ _ _ _)).
        exact (proj1 (proj2 (proj2 (proj2 (proj2 WF))))).
      + exact MatchBelow.
    - apply (proj1 PureSearchCompleteness.solution_formula_identity). }
  destruct (quantitative_actual_mid_sequent_wf B ctx env level q n a d k s
    mid Smid base_bound WF MidW Bs Bm) as [CW [EW GW]].
  destruct (residual_parallel_sequent_wf_at base_bound level bound lev
    (solution_context theta (RuleSearchBridge.translate_context ctx)) B
    (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q))
    rho xs ws Bound Level CW EW GW Image WW) as [_ [ParallelEnv _]].
  assert (ValuesW : forall i, i < n -> proof_term bound lev (values i)).
  { unfold values, parallel, xs, mu, theta.
    eapply residual_actual_law_values_wf_at; eauto. }
  assert (LawW : closure_wf bound lev
    (solution_closure rho {| closure_binders := B;
      closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
        (RuleTranslation.translate_clause d); closure_env := env |})).
  { apply Forall_forall with (x := solution_closure rho
      {| closure_binders := B;
         closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
           (RuleTranslation.translate_clause d); closure_env := env |}) in FullW.
    - exact FullW.
    - apply in_or_app. right. now left. }
  destruct LawW as [_ LawClause].
  change (clause_wf bound lev (solution_clause rho
    (RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d)))) in LawClause.
  rewrite RuleReductionSyntacticBridge.bridge_solution_law in LawClause.
  apply RuleTranslation.law_wf in LawClause as [AW DW].
  split.
  - apply RuleDerivedTelescope.law_binders_environment_wf.
    + intros b. unfold solution_environment.
      rewrite MatchEnv. exact (ParallelEnv b).
    + exact ValuesW.
  - rewrite MatchA.
    pose proof (proj1 (residual_actual_parallel_law_formulas B ctx env level q n
      a d k s Sin vs a' d' sigma prepared mid Smid rho ws WF Prep Emits Model))
      as Eq.
    cbn zeta in Eq.
    change (solution_goal parallel (solution_goal theta
      (RuleTranslation.translate_goal a)) =
      solution_goal rho (RuleTranslation.translate_goal a)) in Eq.
    rewrite Eq.
    exact AW.
Qed.

(** Вывод запроса переносится к посылке исходного закона с фактическими
    свидетелями раскрытия и произвольной моделью ответа. Один и тот же
    корректный чистый префикс используется во всех секвенциях; высота
    запроса не увеличивается. *)
Theorem residual_actual_query_to_solved_law_at :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho base_bound bound lev h ws prefix,
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let mu := Matching.match_image vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let values := fun i => instance parallel
    (instance theta (instance mu (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let D := prefix ++ solution_closure rho law ::
    solution_context rho (RuleSearchBridge.translate_context ctx) in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> store_model rho (store mid) ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  base_bound <= bound -> level <= lev ->
  (forall x, In x (residual_rectangle base_bound level) ->
    proof_term bound lev (rho x)) ->
  Forall (proof_term bound lev) ws ->
  bounded_uniform h base_bound level
    (solution_context theta (RuleSearchBridge.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf bound lev D ->
  bounded_uniform h bound lev D (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n values
      (solution_environment rho env))
    (solution_goal rho (RuleTranslation.translate_goal a)).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound bound lev h ws prefix. cbn zeta.
  intros WF Prep Emits MidW Model Bs Bm Bound Level Image WW Query FullW.
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma).
  set (mu := Matching.match_image vs sigma).
  set (theta := normal_substitution (store mid) Smid).
  set (parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x).
  set (values := fun i => instance parallel
    (instance theta (instance mu (nth i (map (fun v => LVar v) vs) (Cst 0))))).
  set (law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |}).
  set (base := solution_context rho (RuleSearchBridge.translate_context ctx)).
  set (D := prefix ++ solution_closure rho law :: base).
  set (src := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel (solution_environment theta
      (solution_environment mu env)))).
  set (mid_env := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel (solution_environment theta env))).
  set (dst := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment rho env)).
  assert (MatchBelow : same_below (next_id s) mu (fun x => LVar x)).
  { intros x Below. unfold mu.
    apply RuleReductionSyntacticMatching.match_image_outside.
    intro V. pose proof (RuleSearchFreshness.prepare_vs_above B level s Sin
      env q n a d vs a' d' sigma prepared Prep x V). lia. }
  assert (MatchEnv : forall b, instance mu (env b) = env b).
  { intro b. transitivity (instance (fun x => LVar x) (env b)).
    - apply instance_same_below with (n := next_id s).
      + exact (proj1 (proj1 (proj2 (proj2 WF)) b)).
      + exact MatchBelow.
    - apply instance_identity. }
  assert (MatchA : solution_goal mu (RuleTranslation.translate_goal a) =
    RuleTranslation.translate_goal a).
  { transitivity (solution_goal (fun x => LVar x)
      (RuleTranslation.translate_goal a)).
    - apply (proj1 solution_formulas_same_below _ _ (next_id s) level).
      + apply (proj2 (proj1 RuleTranslation.translate_wf _ _ _ _)).
        exact (proj1 (proj2 (proj2 (proj2 (proj2 WF))))).
      + exact MatchBelow.
    - apply (proj1 PureSearchCompleteness.solution_formula_identity). }
  assert (EnvEq : forall b, src b = mid_env b).
  { intro b. unfold src, mid_env.
    apply RuleDerivedTelescope.law_binders_environment_base_agree.
    intro z. unfold solution_environment. now rewrite MatchEnv. }
  pose proof (residual_actual_matched_law_wf_at B ctx env level q n a d k
    s Sin vs a' d' sigma prepared mid Smid rho base_bound bound lev ws prefix
    WF Prep Emits MidW Model Bs Bm Bound Level Image WW FullW) as [SW PW].
  change (environment_wf bound lev src) in SW.
  pose proof (residual_actual_closed_query_under_law_at B ctx env level q n
    a d k s Sin vs a' d' sigma prepared mid Smid rho base_bound bound lev h
    ws prefix WF Prep Emits MidW Model Bs Bm Bound Level Image WW Query FullW)
    as Closed.
  change (bounded_uniform h bound lev D Empty_set closed_environment
    (RuleDerivedEnvironment.full_env_goal
      (solution_environment parallel (solution_environment theta env))
      (solution_goal parallel (solution_goal theta
        (RuleTranslation.translate_goal q))))) in Closed.
  rewrite !((proj1 RuleDerivedEnvironment.full_env_close_solution)) in Closed.
  rewrite <- (proj1 RuleDerivedMatchingBridge.full_env_translate_formulas
    B q Empty_set env) in Closed.
  change (bounded_uniform h bound lev D Empty_set closed_environment
    (solution_goal parallel (solution_goal theta
      (RuleTranslation.translate_goal (RulePreparation.close_goal env q)))))
    in Closed.
  pose proof (quantitative_actual_match_premise_from_closed B ctx level s Sin
    env q n a d vs a' d' sigma prepared mid Smid parallel h bound lev D
    Prep (proj1 (proj1 WF)) Emits FullW SW PW Closed) as Source.
  change (bounded_uniform h bound lev D (RuleFormulas.binders n B) src
    (solution_goal parallel (solution_goal theta
      (solution_goal mu (RuleTranslation.translate_goal a))))) in Source.
  rewrite MatchA in Source.
  assert (PEq : solution_goal parallel
    (solution_goal theta (RuleTranslation.translate_goal a)) =
    solution_goal rho (RuleTranslation.translate_goal a)).
  { unfold parallel, xs, theta.
    exact (proj1 (residual_actual_parallel_law_formulas B ctx env level q n a d k
      s Sin vs a' d' sigma prepared mid Smid rho ws WF Prep Emits Model)). }
  rewrite PEq in Source.
  assert (ValuesW : forall i, i < n -> proof_term bound lev (values i)).
  { exact (proj2 (quantitative_law_environment_wf_inverse n _ _ _ _ _ SW)). }
  assert (LawW : closure_wf bound lev (solution_closure rho law)).
  { apply Forall_forall with (x := solution_closure rho law) in FullW.
    - exact FullW.
    - unfold D. apply in_or_app. right. now left. }
  destruct LawW as [SolvedEnv LawClause].
  change (clause_wf bound lev (solution_clause rho
    (RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d)))) in LawClause.
  rewrite RuleReductionSyntacticBridge.bridge_solution_law in LawClause.
  apply RuleTranslation.law_wf in LawClause as [AW DW].
  assert (DstW : environment_wf bound lev dst).
  { unfold dst. apply RuleDerivedTelescope.law_binders_environment_wf;
      assumption. }
  eapply (proj1 quantitative_supported_transport_mutual);
    [exact Source|exact FullW|exact SW|exact AW| |exact FullW|exact DstW|].
  - split; intros c I; exists c; split; try exact I;
      destruct c as [X cl ce]; constructor; reflexivity.
  - intros b Support. rewrite EnvEq.
    unfold mid_env, dst, values, parallel, xs, theta, mu.
    exact (proj1 (residual_actual_law_environment_support B ctx env level q n
      a d k s Sin vs a' d' sigma prepared mid Smid rho ws
      (fun i => instance
        (fun x => if in_dec variable_eq_dec x
          (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
          then RuleDerivedWitnesses.quantified_witness_assignment
            (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma) ws x
          else rho x)
        (instance (normal_substitution (store mid) Smid)
          (instance (Matching.match_image vs sigma)
            (nth i (map (fun v => LVar v) vs) (Cst 0)))))
      WF Prep Emits Model) b Support).
Qed.

(** Атомарное обслуживание фактической производной для произвольной
    модели ответа. Корректность раскрываемой производной и конечный
    прямоугольник образов проверяются на общей границе. Стоимость
    [hq + 2 + n] не зависит от высоты обслуживаемой обратной цепочки. *)
Theorem residual_actual_atomic_step_at :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho base_bound bound lev hq hb prefix C (e : environment C) p target,
  let theta := normal_substitution (store mid) Smid in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := solution_context rho (RuleSearchBridge.translate_context ctx) in
  let derived := RulePreparationDerive.derive_ctx mid Smid env q a' d'
    vs sigma ctx in
  let D := prefix ++ solution_closure rho law :: base in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> store_model rho (store mid) ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  base_bound <= bound -> level <= lev ->
  (forall x, In x (residual_rectangle base_bound level) ->
    proof_term bound lev (rho x)) ->
  bounded_uniform hq base_bound level
    (solution_context theta (RuleSearchBridge.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf bound lev D ->
  clause_wf bound lev (solution_clause rho
    (RuleTranslation.translate_clause derived)) ->
  bounded_uniform_back hb bound lev D B (solution_environment rho env)
    (solution_clause rho (RuleTranslation.translate_clause derived))
    p (instantiate e target) ->
  bounded_uniform (hb + hq + 2 + n) bound lev D C e (GAtom p target).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound bound lev hq hb prefix C e p target. cbn zeta.
  intros WF Prep Emits MidW Model Bs Bm Bound Level Image Query FullW DerivedW Back.
  set (law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |}) in *.
  set (base := solution_context rho (RuleSearchBridge.translate_context ctx))
    in *.
  set (D := prefix ++ solution_closure rho law :: base) in *.
  assert (LawW : closure_wf bound lev (solution_closure rho law)).
  { apply Forall_forall with (x := solution_closure rho law) in FullW.
    - exact FullW.
    - unfold D. apply in_or_app. right. now left. }
  destruct LawW as [SolvedEnv LawClause].
  change (environment_wf bound lev (solution_environment rho env)) in SolvedEnv.
  change (clause_wf bound lev (solution_clause rho
    (RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d)))) in LawClause.
  rewrite RuleReductionSyntacticBridge.bridge_solution_law in LawClause.
  apply RuleTranslation.law_wf in LawClause as [AW DW].
  change (clause_wf bound lev
    (solution_clause rho
      (RuleTranslation.translate_clause
        (RulePreparationDerive.close_many
          (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
          (RulePreparation.norm_clause (store mid) Smid
            (RulePreparationDerive.sigma_subst_clause
              (fun x => match StoreImpl.lookup x sigma with
                        | Some u => u | None => LVar x end) d')))))) in DerivedW.
  change (bounded_uniform_back hb bound lev D B (solution_environment rho env)
    (solution_clause rho
      (RuleTranslation.translate_clause
        (RulePreparationDerive.close_many
          (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
          (RulePreparation.norm_clause (store mid) Smid
            (RulePreparationDerive.sigma_subst_clause
              (fun x => match StoreImpl.lookup x sigma with
                        | Some u => u | None => LVar x end) d')))))
    p (instantiate e target)) in Back.
  destruct (residual_actual_extract_opened_conclusion B ctx env level q n
    a d k s Sin vs a' d' sigma prepared mid Smid rho bound lev D p
    (instantiate e target) hb WF Prep Emits Model FullW SolvedEnv DerivedW Back)
    as [ws [remaining [Len [WW [Height Opened]]]]].
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
    in *.
  set (theta := normal_substitution (store mid) Smid) in *.
  set (mu := Matching.match_image vs sigma) in *.
  set (parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x)
    in *.
  set (values := fun i => instance parallel
    (instance theta (instance mu (nth i (map (fun v => LVar v) vs) (Cst 0)))))
    in *.
  assert (ValuesW : forall i, i < n -> proof_term bound lev (values i)).
  { unfold values, parallel, xs, theta, mu.
    eapply residual_actual_law_values_wf_at; eauto. }
  pose proof (residual_actual_query_to_solved_law_at B ctx env level q n a d k
    s Sin vs a' d' sigma prepared mid Smid rho base_bound bound lev hq ws prefix
    WF Prep Emits MidW Model Bs Bm Bound Level Image WW Query FullW) as Premise.
  change (bounded_uniform hq bound lev D (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n values
      (solution_environment rho env))
    (solution_goal rho (RuleTranslation.translate_goal a))) in Premise.
  pose proof (quantitative_opened_conclusion_to_law n B
    (solution_goal rho (RuleTranslation.translate_goal a))
    (solution_clause rho (RuleTranslation.translate_clause d))
    bound lev D (solution_environment rho env) values p (instantiate e target)
    remaining hq FullW SolvedEnv AW DW ValuesW Premise Opened) as LawBack.
  rewrite <- RuleReductionSyntacticBridge.bridge_solution_law in LawBack.
  eapply (proj1 bounded_uniform_height_mono)
    with (h := S (remaining + hq + 1 + n)).
  - eapply BU_atom with (c := solution_closure rho law).
    + unfold D. apply in_or_app. right. now left.
    + exact LawBack.
  - lia.
Qed.

(** Количественный атомарный сервис конкретной производной для произвольной
    модели ответа. Корректность самой решённой производной и конечный набор
    образов заданы на одной границе и монотонно переносятся на любой больший
    корректный чистый префикс. Сервис не предполагает продуктивности поиска. *)
Theorem residual_actual_atomic_realizer_wf :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho base_bound bound lev hq,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> store_model rho (store mid) ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  base_bound <= bound -> level <= lev ->
  (forall x, In x (residual_rectangle base_bound level) ->
    proof_term bound lev (rho x)) ->
  clause_wf bound lev (solution_clause rho
    (RuleTranslation.translate_clause
      (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx))) ->
  bounded_uniform hq base_bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleSearchBridge.translate_context ctx))
    B (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q)) ->
  let derived := {| closure_binders := B;
    closure_clause := RuleTranslation.translate_clause
      (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx);
    closure_env := env |} in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  quantitative_atomic_realizer_wf (solution_closure rho derived)
    (solution_closure rho law ::
      solution_context rho (RuleSearchBridge.translate_context ctx))
    bound lev (hq + 2 + n).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound bound lev hq WF Prep Emits MidW Model Bs Bm Bound Level Image
    DerivedW Query. cbn zeta.
  unfold quantitative_atomic_realizer_wf.
  intros hb nb lev' NB NL prefix C e p target FullW Back.
  assert (Image' : forall x, In x (residual_rectangle base_bound level) ->
    proof_term nb lev' (rho x)).
  { intros x X. eapply runtime_wf_mono; [exact NB|exact NL|now apply Image]. }
  assert (DerivedW' : clause_wf nb lev' (solution_clause rho
    (RuleTranslation.translate_clause
      (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx)))).
  { eapply (proj2 formulas_wf_mono); eauto. }
  eapply (proj1 bounded_uniform_height_mono)
    with (h := hb + hq + 2 + n).
  - eapply (residual_actual_atomic_step_at B ctx env level q n a d k s Sin
      vs a' d' sigma prepared mid Smid rho base_bound nb lev' hq hb prefix
      C e p target); eauto; lia.
  - lia.
Qed.

(** Для корректного фактического продолжения и произвольной scoped-модели
    ответа существует граница атомарного обслуживания. Она покрывает
    инстанцированную производную и образы конечного прямоугольника имён;
    на остальных именах глобального ограничения [rho] не требуется.

    При заданных подготовке, трассе ответа и ограниченном выводе запроса
    получается обслуживание с добавкой [hq + 2 + n] на всех бо́льших
    границах и уровнях и во всех корректных префиксах. Это автономный
    локальный результат об атомарном обслуживании, но не утверждение
    существования конечного сертификата продолжения или безусловной
    полноты поиска. *)
Theorem residual_actual_atomic_realizer_exists :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    rho base_bound hq,
  let dc := {| RuleFormulas.closure_binders := B;
    RuleFormulas.closure_clause :=
      RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
    RuleFormulas.closure_env := env |} in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.leaf_wf (dc :: ctx) env level k mid ->
  store_model rho (store mid) -> scoped_instance rho ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  bounded_uniform hq base_bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleSearchBridge.translate_context ctx))
    B (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q)) ->
  exists bound,
    base_bound <= bound /\
    context_wf bound level
      (solution_context rho (RuleSearchBridge.translate_context (dc :: ctx))) /\
    quantitative_atomic_realizer_wf
      (solution_closure rho (RuleSearchBridge.translate_closure dc))
      (solution_closure rho {| closure_binders := B;
        closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
          (RuleTranslation.translate_clause d); closure_env := env |} ::
        solution_context rho (RuleSearchBridge.translate_context ctx))
      bound level (hq + 2 + n).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound hq. cbn zeta.
  intros WF Prep Emits Leaf Model Scoped Bs Bm Query.
  set (dc := {| RuleFormulas.closure_binders := B;
    RuleFormulas.closure_clause :=
      RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
    RuleFormulas.closure_env := env |}) in *.
  change (RuleSearch.leaf_wf (dc :: ctx) env level k mid) in Leaf.
  destruct Leaf as [State [CW [EW GW]]].
  assert (PC : context_wf (next_id mid) level
    (RuleSearchBridge.translate_context (dc :: ctx))).
  { now apply RuleSearchBridge.translate_context_wf. }
  assert (PG : goal_wf (next_id mid) level (RuleTranslation.translate_goal k)).
  { apply (proj2 (proj1 RuleTranslation.translate_wf _ k _ _)). exact GW. }
  pose proof (residual_scoped_sequent_wf_same_level (next_id mid) level
    base_bound (RuleSearchBridge.translate_context (dc :: ctx)) B env
    (RuleTranslation.translate_goal k) rho Scoped PC EW PG) as W.
  cbn zeta in W.
  set (first := Nat.max (Nat.max (next_id mid) base_bound)
    (Datatypes.S (residual_max (flat_map (fun x => term_ids (rho x))
      (residual_rectangle (next_id mid) level))))) in W.
  destruct W as [First [_ [SolvedCW _]]].
  destruct (residual_rectangle_images_bounded base_bound level first level
    rho Scoped (le_n level)) as [bound [Bound Image]].
  assert (FinalCW : context_wf bound level
    (solution_context rho (RuleSearchBridge.translate_context (dc :: ctx)))).
  { eapply (context_wf_mono _ first bound level level);
      [exact Bound|lia|exact SolvedCW]. }
  assert (DerivedW : clause_wf bound level (solution_clause rho
    (RuleTranslation.translate_clause
      (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx)))).
  { change (context_wf bound level
      (solution_closure rho (RuleSearchBridge.translate_closure dc) ::
        solution_context rho (RuleSearchBridge.translate_context ctx))) in FinalCW.
    inversion FinalCW as [|c tail Head Tail]; subst.
    change (closure_wf bound level (solution_closure rho
      (RuleSearchBridge.translate_closure dc))) in Head.
    exact (proj2 Head). }
  exists bound. split; [lia|]. split; [exact FinalCW|].
  unfold dc. cbn [RuleSearchBridge.translate_closure solution_closure].
  eapply residual_actual_atomic_realizer_wf; eauto; lia.
Qed.
