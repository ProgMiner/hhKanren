From Stdlib Require Import List Arith Lia Wellfounded.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformTransport Rule.RuleFormulas
  Rule.RuleTranslation Rule.RuleTranslationContext
  Substitution.SubstitutionNormal
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Demand.RuleReductionDemandAnnotations.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.


(** * Конечный защитный фрагмент для конкретного ответа запроса

    Подстановка фиксирована: при другом ответе запроса фрагмент может быть
    другим. Сохраняются не все имена контекста, а только принадлежность
    поддержке тех имён, которые встречаются в образе запроса. Эта боковая
    ветвь сокращает данные для уже выбранного ответа; она не строит
    общий сертификат поиска или семейство для индексированной полноты. *)

(** Из контекста можно выбрать не более одного свидетеля на каждое имя
    заданного конечного списка. Никакая разрешимость равенства замыканий
    не используется. *)
Lemma dependency_support_witnesses :
  forall theta xs ctx,
  exists guard,
    (forall c, In c guard -> In c ctx) /\
    length guard <= length xs /\
    (forall x, In x xs ->
      (In x (SG.symbolic_context_support theta ctx) <->
       In x (SG.symbolic_context_support theta guard))).
Proof.
  intros theta xs. induction xs as [|x xs IH]; intro ctx.
  - exists []. simpl. repeat split; intros; try contradiction; lia.
  - destruct (IH ctx) as [guard [Included [Length Covered]]].
    destruct (in_dec variable_eq_dec x
      (SG.symbolic_context_support theta ctx)) as [Has|Absent].
    + unfold SG.symbolic_context_support in Has.
      apply in_flat_map in Has as [c [Member InSupport]].
      exists (c :: guard). split.
      * intros d [<-|InGuard]; auto.
      * split; [simpl; lia|].
        intros y [<-|InTail].
        -- split; intro Ignored.
           ++ unfold SG.symbolic_context_support. simpl.
              apply in_or_app. now left.
           ++ unfold SG.symbolic_context_support. apply in_flat_map.
              exists c. auto.
        -- split; intro H.
           ++ unfold SG.symbolic_context_support. simpl.
              apply in_or_app. right. apply (proj1 (Covered y InTail)). exact H.
           ++ unfold SG.symbolic_context_support in H. simpl in H.
              apply in_app_or in H as [H|H].
              ** unfold SG.symbolic_context_support. apply in_flat_map.
                 exists c. auto.
              ** apply (proj2 (Covered y InTail)). exact H.
    + exists guard. split; [exact Included|].
      split; [simpl; lia|].
      intros y [<-|InTail].
      * split; [contradiction|].
        intro H. exfalso. apply Absent.
        unfold SG.symbolic_context_support in *.
        apply in_flat_map in H as [c [Member InSupport]].
        apply in_flat_map. exists c. split; auto.
      * now apply Covered.
Qed.

(** Равенство проверок принадлежности лишь на элементах первого списка
    достаточно для точного равенства результата вычитания с порядком. *)
Lemma dependency_list_minus_restrict :
  forall xs ys zs,
  (forall x, In x xs -> (In x ys <-> In x zs)) ->
  SG.RD.list_minus xs ys = SG.RD.list_minus xs zs.
Proof.
  intros xs ys zs Same. unfold SG.RD.list_minus.
  apply filter_ext_in. intros x InX.
  destruct (in_dec variable_eq_dec x ys), (in_dec variable_eq_dec x zs);
    try reflexivity; exfalso; firstorder.
Qed.

(** Для фиксированного ответа точная производная не меняется при замене
    контекста, сохраняющей поддержку только на образе запроса. Это равенство
    формул, а не произвольное воспроизведение атомарного вывода. *)
Lemma dependency_derived_support_stable :
  forall B theta matching (env : environment B) q a d vs ctx ctx',
  (forall x, In x (SG.symbolic_goal_support theta env q) ->
    (In x (SG.symbolic_context_support theta ctx) <->
     In x (SG.symbolic_context_support theta ctx'))) ->
  SG.symbolic_derived theta matching env q a d vs ctx =
  SG.symbolic_derived theta matching env q a d vs ctx'.
Proof.
  intros B theta matching env q a d vs ctx ctx' Same.
  unfold SG.symbolic_derived.
  rewrite (dependency_list_minus_restrict _ _ _ Same). reflexivity.
Qed.

(** Вместе с любым заранее выбранным подмножеством используемых клауз
    существует конечный контекст той же поддержки запроса. Все добавленные
    защитные клаузы взяты из исходного контекста; их число ограничено длиной
    поддержки запроса. Не утверждается, что они семантически инертны. *)
Theorem dependency_finite_support_guard :
  forall B theta matching (env : environment B) q a d vs ctx required,
  (forall c, In c required -> In c ctx) ->
  exists guard,
    (forall c, In c guard -> In c ctx) /\
    length guard <= length (SG.symbolic_goal_support theta env q) /\
    SG.symbolic_derived theta matching env q a d vs ctx =
    SG.symbolic_derived theta matching env q a d vs (required ++ guard).
Proof.
  intros B theta matching env q a d vs ctx required Required.
  destruct (dependency_support_witnesses theta
    (SG.symbolic_goal_support theta env q) ctx)
    as [guard [Included [Length Covered]]].
  exists guard. split; [exact Included|]. split; [exact Length|].
  apply dependency_derived_support_stable. intros x InQ.
  split; intro H.
  - apply (proj1 (Covered x InQ)) in H.
    unfold SG.symbolic_context_support in *.
    rewrite flat_map_app. apply in_or_app. now right.
  - unfold SG.symbolic_context_support in *.
    rewrite flat_map_app in H. apply in_app_or in H as [H|H];
      apply in_flat_map in H as [c [Member Support]];
      apply in_flat_map; exists c; split; auto.
Qed.


(** Тот же выбор применяется к конкретному нормализуемому состоянию ответа:
    вычисленная реализацией [derive_ctx] совпадает побуквенно. Если исходный
    контекст достижим и корректен, то и сокращённый контекст с защитой
    достижим и корректен. Никакой вывод запроса в нём не предполагается. *)
Theorem dependency_actual_support_guard :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    q a d vs matching ctx required old level,
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  (forall c, In c required -> In c ctx) ->
  exists guard,
    length guard <= length
      (SG.symbolic_goal_support (normal_substitution (store mid) Smid) env q) /\
    symbolic_context_reachable root program (required ++ guard) /\
    RF.context_wf old level (required ++ guard) /\
    RulePreparationDerive.derive_ctx mid Smid env q a d vs matching ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a d vs matching
      (required ++ guard).
Proof.
  intros B0 root program B mid Smid env q a d vs matching ctx required
    old level Reach W Required.
  destruct (dependency_finite_support_guard B
    (normal_substitution (store mid) Smid)
    (fun x => StoreImpl.lookup x matching) env q a d vs ctx required Required)
    as [guard [Included [Length Derived]]].
  exists guard. split; [exact Length|].
  assert (Subset : forall c, In c (required ++ guard) -> In c ctx).
  { intros c Member. apply in_app_or in Member as [Member|Member]; auto. }
  split.
  - intros c Member. apply Reach. now apply Subset.
  - split.
    + unfold RF.context_wf in *. apply Forall_forall.
      intros c Member. apply Forall_forall with (x := c) in W; auto.
    + rewrite <- !SG.symbolic_derived_derive_ctx. exact Derived.
Qed.


(** Полный инвариант действительно применим к построенному защитному
    подконтексту. Однако для его использования в конкретном исполнении
    остаётся отдельно получить вывод запроса в этом подконтексте и связать
    его фактический ответ со старым ответом: равенство производных при
    фиксированном [mid] этого не обеспечивает. *)
Theorem dependency_guard_keeps_local_invariant :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching ctx required old level,
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  (forall c, In c required -> In c ctx) ->
  exists guard,
    length guard <= length
      (SG.symbolic_goal_support (normal_substitution (store mid) Smid) env q) /\
    local_symbolic_rule q n a d k (required ++ guard) env old level /\
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching
      (required ++ guard).
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching ctx
    required old level Inv Rule Reach W Env Goal Required.
  destruct (dependency_actual_support_guard B0 root program B mid Smid env
    q a' d' vs matching ctx required old level Reach W Required)
    as [guard [Length [GuardReach [GuardW Derived]]]].
  exists guard. split; [exact Length|]. split; [|exact Derived].
  eapply Inv; eauto.
Qed.


(** * Выводы на общем подконтексте

    Помеченные вхождения можно удалить, если предъявленный аннотированный
    вывод имеет нулевое число обращений к ним. Добавляемые защитные
    вхождения берутся из исходного контекста. Поэтому для всеобщей цели их
    корректность следует из корректности исходного контекста непосредственно
    в соответствующем узле вывода: отдельная глобальная оценка образов
    подстановки не требуется. *)

(** Взаимное сужение сохраняет также локально добавленные гипотезы и
    обратные цепочки. Все непомеченные вхождения остаются доступными. *)
Theorem dependency_zero_demand_subcontext_mutual :
  (forall n l tagged B e g count,
    demand_uniform n l tagged B e g count ->
    count = 0 -> forall target,
    (forall c, In c target -> In c (demand_erase tagged)) ->
    (forall c, In (false, c) tagged -> In c target) ->
    uniform n l target B e g) /\
  (forall n l tagged B e d p t count,
    demand_back n l tagged B e d p t count ->
    count = 0 -> forall target,
    (forall c, In c target -> In c (demand_erase tagged)) ->
    (forall c, In (false, c) tagged -> In c target) ->
    uniform_back n l target B e d p t).
Proof.
  apply demand_mutind; intros; eauto using uniform, uniform_back.
  - apply U_and; [eapply H|eapply H0]; eauto; lia.
  - eapply U_forall; eauto.
    + unfold context_wf in *. apply Forall_forall.
      intros z Member. eapply Forall_forall; eauto.
  - apply U_implies. eapply H; [eassumption| |].
    + intros x [<-|Member]; simpl; auto.
    + intros x [Eq|Member].
      * inversion Eq; subst. now left.
      * right. now apply H2.
  - destruct mark; simpl in H0; [lia|].
    eapply U_atom with (c := c).
    + now apply H2.
    + eapply H; eauto.
Qed.


(** Непомеченные исходные замыкания сохраняют исходное происхождение,
    даже если после разных подстановок некоторые их образы совпадают. *)
Definition dependency_unmarked (tagged : list (bool * RF.closure)) :
    RF.context :=
  map snd (filter (fun item => negb (fst item)) tagged).

(** Разметка чистого образа сохраняет метку исходного вхождения. *)
Definition dependency_tagged_image (f : RF.closure -> PF.closure)
    (tagged : list (bool * RF.closure)) : demand_context :=
  map (fun item => (fst item, f (snd item))) tagged.

(** Один нулевой аннотированный вывод переносится на исходные непомеченные
    замыкания и произвольные дополнительные замыкания из исходного списка.
    [prefix] оставляет закон и другие локальные гипотезы отдельно. *)
Lemma dependency_tagged_image_restrict :
  forall n l f tagged prefix B (env : environment B) g extra,
  demand_uniform n l
    (map (fun c => (false, c)) prefix ++ dependency_tagged_image f tagged)
    B env g 0 ->
  (forall c, In c extra -> In c (map snd tagged)) ->
  uniform n l (prefix ++ map f (dependency_unmarked tagged ++ extra)) B env g.
Proof.
  intros n l f tagged prefix B env g extra D Extra.
  eapply (proj1 dependency_zero_demand_subcontext_mutual);
    [exact D|reflexivity| |].
  - intros c Member. apply in_app_or in Member as [Member|Member].
    + unfold demand_erase. apply in_map_iff.
      exists (false, c). split; [reflexivity|].
      apply in_or_app. left. apply in_map. exact Member.
    + apply in_map_iff in Member as [origin [<- Member]].
      apply in_app_or in Member as [Member|Member].
      * unfold dependency_unmarked in Member.
        apply in_map_iff in Member as [[mark z] [Eq Mem]].
        simpl in Eq. subst z. apply filter_In in Mem as [Mem _].
        unfold demand_erase, dependency_tagged_image.
        apply in_map_iff. exists (mark, f origin). split; [reflexivity|].
        apply in_or_app. right. apply in_map_iff.
        exists (mark, origin). auto.
      * specialize (Extra _ Member).
        apply in_map_iff in Extra as [[mark z] [Eq Mem]].
        simpl in Eq. subst z.
        unfold demand_erase, dependency_tagged_image.
        apply in_map_iff. exists (mark, f origin). split; [reflexivity|].
        apply in_or_app. right. apply in_map_iff.
        exists (mark, origin). auto.
  - intros c Member. apply in_app_or in Member as [Member|Member].
    + apply in_map_iff in Member as [z [Eq Member]].
      inversion Eq; subst. apply in_or_app. auto.
    + unfold dependency_tagged_image in Member.
      apply in_map_iff in Member as [[mark z] [Eq Member]].
      simpl in Eq. destruct mark; simpl in Eq; try discriminate.
      inversion Eq; subst c. apply in_or_app. right.
      apply in_map_iff. exists z. split; [reflexivity|].
      apply in_or_app. left.
      unfold dependency_unmarked. apply in_map_iff.
      exists (false, z). split; [reflexivity|].
      apply filter_In. auto.
Qed.


(** Одной разметкой исходных Rule-замыканий можно предъявить конечную
    поддержку двух выбранных чистых выводов. Нулевые аннотации — явные
    свидетельства того, что отброшенные вхождения не использованы; эта
    лемма не утверждает минимальности такой разметки.

    [mid] — любое предъявленное нормализуемое состояние, в частности
    фактический ответ запроса. Сертификат ответа и существование ответа
    не предполагаются и не выводятся. *)
Theorem dependency_guard_preserves_two_proofs :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching
    tagged old level bound target,
  let ctx := map snd tagged in
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d);
    PF.closure_env := env |} in
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  demand_uniform bound level
    (dependency_tagged_image
      (fun c => solution_closure theta (RuleTranslationContext.translate_closure c))
      tagged) B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) 0 ->
  demand_uniform bound level
    ((false, solution_closure target law) ::
      dependency_tagged_image
        (fun c => solution_closure target
          (RuleTranslationContext.translate_closure c)) tagged)
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) 0 ->
  exists guard,
    length guard <= length (SG.symbolic_goal_support theta env q) /\
    local_symbolic_rule q n a d k (dependency_unmarked tagged ++ guard)
      env old level /\
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching
      (dependency_unmarked tagged ++ guard) /\
    uniform bound level
      (solution_context theta (RuleTranslationContext.translate_context
        (dependency_unmarked tagged ++ guard)))
      B (solution_environment theta env)
      (solution_goal theta (RuleTranslation.translate_goal q)) /\
    uniform bound level
      (solution_context target (law :: RuleTranslationContext.translate_context
        (dependency_unmarked tagged ++ guard)))
      B (solution_environment target env)
      (solution_goal target (RuleTranslation.translate_goal k)).
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching
    tagged old level bound target.
  cbn zeta. intros Inv Rule Reach W Env Goal Query Law.
  assert (Required : forall c, In c (dependency_unmarked tagged) ->
    In c (map snd tagged)).
  { intros c Member. unfold dependency_unmarked in Member.
    apply in_map_iff in Member as [item [Eq Member]].
    apply filter_In in Member as [Member _].
    apply in_map_iff. now exists item. }
  destruct (dependency_finite_support_guard B
    (normal_substitution (store mid) Smid)
    (fun x => StoreImpl.lookup x matching) env q a' d' vs (map snd tagged)
    (dependency_unmarked tagged) Required) as [guard [GuardSubset [Length Der]]].
  assert (Subset : forall c, In c (dependency_unmarked tagged ++ guard) ->
    In c (map snd tagged)).
  { intros c Member. apply in_app_or in Member as [Member|Member]; auto. }
  assert (Local : local_symbolic_rule q n a d k
    (dependency_unmarked tagged ++ guard) env old level).
  { eapply Inv; [exact Rule| | |exact Env|exact Goal].
    - intros c Member. apply Reach, Subset, Member.
    - unfold RF.context_wf in *. apply Forall_forall.
      intros c Member. apply Forall_forall with (x := c) in W; auto. }
  assert (Derived :
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching
      (map snd tagged) =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching
      (dependency_unmarked tagged ++ guard)).
  { rewrite <- !SG.symbolic_derived_derive_ctx. exact Der. }
  exists guard. repeat split; try assumption.
  - unfold solution_context, RuleTranslationContext.translate_context.
    rewrite map_map.
    change (uniform bound level
      ([] ++ map (fun c => solution_closure
        (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_closure c))
        (dependency_unmarked tagged ++ guard)) B
      (solution_environment (normal_substitution (store mid) Smid) env)
      (solution_goal (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_goal q))).
    eapply dependency_tagged_image_restrict; eauto.
  - unfold solution_context, RuleTranslationContext.translate_context.
    cbn [map].
    rewrite map_map.
    change (uniform bound level
      ([solution_closure target
        {| PF.closure_binders := B;
           PF.closure_clause := RuleTranslation.law n
             (RuleTranslation.translate_goal a) (RuleTranslation.translate_clause d);
           PF.closure_env := env |}] ++
       map (fun c => solution_closure target
         (RuleTranslationContext.translate_closure c))
         (dependency_unmarked tagged ++ guard)) B
      (solution_environment target env)
      (solution_goal target (RuleTranslation.translate_goal k))).
    eapply dependency_tagged_image_restrict; eauto.
Qed.


(** Если в исходном контексте нет помеченных вхождений, любой счётчик
    аннотированного вывода равен нулю. Локальные гипотезы также не помечены. *)
Lemma dependency_unmarked_count_mutual :
  (forall n l tagged B e g count,
    demand_uniform n l tagged B e g count ->
    Forall (fun item => fst item = false) tagged -> count = 0) /\
  (forall n l tagged B e d p t count,
    demand_back n l tagged B e d p t count ->
    Forall (fun item => fst item = false) tagged -> count = 0).
Proof.
  apply demand_mutind; intros; simpl in *; eauto.
  - specialize (H H1). specialize (H0 H1). lia.
  - assert (Mark : mark = false).
    { apply Forall_forall with (x := (mark, c)) in H0; auto. }
    subst mark. simpl. eauto.
Qed.

(** Любой чистый вывод можно аннотировать без пометок и с нулевой
    стоимостью. Это показывает применимость предыдущей теоремы, но
    сохраняет весь исходный контекст и не даёт строгого уменьшения. *)
Lemma dependency_all_unmarked_annotation :
  forall n l ctx B (env : environment B) g,
  uniform n l ctx B env g ->
  demand_uniform n l (map (fun c => (false, c)) ctx) B env g 0.
Proof.
  intros n l ctx B env g U.
  destruct (proj1 demand_annotation_mutual n l ctx B env g U
    (map (fun c => (false, c)) ctx)) as [count D].
  - unfold demand_erase. rewrite map_map. apply map_id.
  - assert (All : Forall (fun item => fst item = false)
      (map (fun c => (false, c)) ctx)).
    { apply Forall_forall. intros [mark c] Member.
      apply in_map_iff in Member as [d [Eq _]]. inversion Eq. reflexivity. }
    pose proof (proj1 dependency_unmarked_count_mutual _ _ _ _ _ _ _ D All)
      as Eq. subst count. exact D.
Qed.



(** * Согласование двух независимых разметок

    Сравнение идёт по позициям списка, а не по разрешимости равенства
    замыканий. Можно снять любую пометку; добавить пометку нельзя. *)

(** Новая разметка сохраняет каждое вхождение и не помечает непомеченное. *)
Definition dependency_relabel (old new : demand_context) : Prop :=
  Forall2 (fun x y => snd x = snd y /\
    (fst x = false -> fst y = false)) old new.

(** Стирание позиционно связанных разметок совпадает точно. *)
Lemma dependency_relabel_erase : forall old new,
  dependency_relabel old new -> demand_erase old = demand_erase new.
Proof.
  intros old new R. induction R; simpl; [reflexivity|].
  destruct H as [E _]. now rewrite E, IHR.
Qed.

(** Непомеченное вхождение переносится на ту же позицию без проверки
    равенства замыканий; одинаковые вхождения не склеиваются. *)
Lemma dependency_relabel_member : forall old new c,
  dependency_relabel old new -> In (false, c) old -> In (false, c) new.
Proof.
  intros old new c R. induction R as [|[m x] [n y] old new [E F] R IH];
    simpl; [tauto|].
  intros [Eq|Member].
  - inversion Eq; subst m x. simpl in *. subst y. left. f_equal. auto.
  - right. now apply IH.
Qed.

(** Снятие пометок сохраняет именно нулевой вывод, включая локальные
    гипотезы и обратные цепочки; его не нужно выбирать заново. *)
Theorem dependency_relabel_zero_mutual :
  (forall n l old B e g count,
    demand_uniform n l old B e g count ->
    count = 0 -> forall new, dependency_relabel old new ->
    demand_uniform n l new B e g 0) /\
  (forall n l old B e d p t count,
    demand_back n l old B e d p t count ->
    count = 0 -> forall new, dependency_relabel old new ->
    demand_back n l new B e d p t 0).
Proof.
  apply demand_mutind; intros; eauto using demand_uniform, demand_back.
  - change (demand_uniform n l new B e (PF.GAnd a b) (0 + 0)).
    apply DU_and; [eapply H|eapply H0]; eauto; lia.
  - eapply DU_forall; eauto.
    rewrite <- (dependency_relabel_erase _ _ H1). assumption.
  - apply DU_implies. eapply H; [eassumption|].
    constructor; [split; auto|assumption].
  - destruct mark; simpl in H0; [lia|].
    change (demand_uniform n l new B e (PF.GAtom p t) (demand_cost false + 0)).
    eapply DU_atom with (mark := false) (c := c).
    + eapply dependency_relabel_member; eauto.
    + eapply H; eauto.
Qed.


(** Позиционное пересечение пометок: вхождение считается удаляемым,
    только если его разрешают удалить оба выбранных вывода. *)
Fixpoint dependency_meet_tags {A} (left right : list (bool * A))
    : list (bool * A) :=
  match left, right with
  | (a, x) :: xs, (b, _) :: ys =>
      (andb a b, x) :: dependency_meet_tags xs ys
  | _, _ => []
  end.

(** Две исходные разметки относятся к одинаковым вхождениям по позициям. *)
Definition dependency_same_origins {A} (left right : list (bool * A)) : Prop :=
  Forall2 (fun x y => snd x = snd y) left right.

(** Пересечение снимает пометки в каждой из двух разметок. *)
Lemma dependency_meet_rel : forall A (left right : list (bool * A)),
  dependency_same_origins left right ->
  Forall2 (fun x y => snd x = snd y /\
    (fst x = false -> fst y = false)) left (dependency_meet_tags left right) /\
  Forall2 (fun x y => snd x = snd y /\
    (fst x = false -> fst y = false)) right (dependency_meet_tags left right).
Proof.
  intros A left right R. induction R as [|[a x] [b y] xs ys Eq R [L H]].
  - split; constructor.
  - simpl in Eq. simpl. split; constructor; auto.
    + split; [reflexivity|]. simpl. intros ->. reflexivity.
    + split; [symmetry; exact Eq|]. simpl. intros ->. now destruct a.
Qed.

(** Позиционное снятие пометок совместимо с любым образом замыканий:
    в частности, с различными подстановками двух исходных выводов. *)
Lemma dependency_relabel_image : forall f left right,
  Forall2 (fun x y => snd x = snd y /\
    (fst x = false -> fst y = false)) left right ->
  dependency_relabel (dependency_tagged_image f left)
    (dependency_tagged_image f right).
Proof.
  intros f left right R. induction R as [|[a x] [b y] xs ys [E M] R IH].
  - constructor.
  - simpl in *. constructor; [split; auto; now rewrite E|exact IH].
Qed.

(** Стирание пересечения совпадает с исходным списком, включая кратность. *)
Lemma dependency_meet_origins : forall A (left right : list (bool * A)),
  dependency_same_origins left right ->
  map snd (dependency_meet_tags left right) = map snd left.
Proof.
  intros A left right R. induction R as [|[a x] [b y] xs ys E R IH];
    simpl; auto. now rewrite IH.
Qed.

(** Независимые аннотации запроса и продолжения совмещаются без изменения
    выбранных чистых выводов. Закон остаётся отдельной локальной гипотезой;
    разные подстановки действуют лишь после выравнивания исходных позиций. *)
Theorem dependency_common_zero_annotations :
  forall B n l (envq envk : environment B) q k fq fk left right law,
  dependency_same_origins left right ->
  demand_uniform n l (dependency_tagged_image fq left) B envq q 0 ->
  demand_uniform n l ((false, law) :: dependency_tagged_image fk right)
    B envk k 0 ->
  let common := dependency_meet_tags left right in
  map snd common = map snd left /\
  demand_uniform n l (dependency_tagged_image fq common) B envq q 0 /\
  demand_uniform n l ((false, law) :: dependency_tagged_image fk common)
    B envk k 0.
Proof.
  intros B n l envq envk q k fq fk left right law Same Q K.
  cbn zeta. destruct (dependency_meet_rel _ _ _ Same) as [Left Right].
  split; [now apply dependency_meet_origins|]. split.
  - eapply (proj1 dependency_relabel_zero_mutual); [exact Q|reflexivity|].
    now apply dependency_relabel_image.
  - eapply (proj1 dependency_relabel_zero_mutual); [exact K|reflexivity|].
    constructor; [split; reflexivity|].
    now apply dependency_relabel_image.
Qed.


(** Наличие помеченного вхождения строго уменьшает длину после фильтрации:
    это утверждение считает позиции, а не различные значения замыканий. *)
Lemma dependency_unmarked_strict : forall tagged,
  (exists c, In (true, c) tagged) ->
  length (dependency_unmarked tagged) < length (map snd tagged).
Proof.
  intros tagged [c Member]. unfold dependency_unmarked.
  rewrite !length_map.
  induction tagged as [|[mark d] tail IH]; [contradiction|].
  simpl in *. destruct mark.
  - simpl. pose proof (filter_length_le
      (fun item : bool * RF.closure => negb (fst item)) tail). lia.
  - simpl in Member. destruct Member as [Eq|Member]; [discriminate|].
    simpl. specialize (IH Member). lia.
Qed.

(** Условное строгое сокращение: обе аннотации свидетельствуют, что
    помеченные вхождения не используются, а непомеченные уже покрывают
    поддержку запроса для предъявленного [mid]. Последнее условие явно:
    оно не следует из нулевой стоимости и запрещает незаметно потерять
    имена, нужные вычислению производной. *)
Theorem dependency_strict_preserves_two_proofs :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching
    tagged old level bound target,
  let ctx := map snd tagged in
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d);
    PF.closure_env := env |} in
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  (exists c, In (true, c) tagged) ->
  (forall x, In x (SG.symbolic_goal_support theta env q) ->
    In x (SG.symbolic_context_support theta ctx) ->
    In x (SG.symbolic_context_support theta (dependency_unmarked tagged))) ->
  demand_uniform bound level
    (dependency_tagged_image
      (fun c => solution_closure theta (RuleTranslationContext.translate_closure c))
      tagged) B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) 0 ->
  demand_uniform bound level
    ((false, solution_closure target law) ::
      dependency_tagged_image
        (fun c => solution_closure target
          (RuleTranslationContext.translate_closure c)) tagged)
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) 0 ->
  length (dependency_unmarked tagged) < length ctx /\
  local_symbolic_rule q n a d k (dependency_unmarked tagged) env old level /\
  RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching ctx =
  RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching
    (dependency_unmarked tagged) /\
  uniform bound level
    (solution_context theta (RuleTranslationContext.translate_context
      (dependency_unmarked tagged))) B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) /\
  uniform bound level
    (solution_context target (law :: RuleTranslationContext.translate_context
      (dependency_unmarked tagged))) B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)).
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching
    tagged old level bound target.
  cbn zeta. intros Inv Rule Reach W Env Goal Marked Support Query Law.
  assert (Subset : forall c, In c (dependency_unmarked tagged) ->
    In c (map snd tagged)).
  { intros c Member. unfold dependency_unmarked in Member.
    apply in_map_iff in Member as [item [Eq Member]].
    apply filter_In in Member as [Member _].
    apply in_map_iff. now exists item. }
  assert (Local : local_symbolic_rule q n a d k
    (dependency_unmarked tagged) env old level).
  { eapply Inv; [exact Rule| | |exact Env|exact Goal].
    - intros c Member. apply Reach, Subset, Member.
    - unfold RF.context_wf in *. apply Forall_forall.
      intros c Member. apply Forall_forall with (x := c) in W; auto. }
  assert (Derived :
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching
      (map snd tagged) =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching
      (dependency_unmarked tagged)).
  { rewrite <- !SG.symbolic_derived_derive_ctx.
    apply dependency_derived_support_stable. intros x InQ. split.
    - now apply Support.
    - unfold SG.symbolic_context_support. intro H.
      apply in_flat_map in H as [c [Member H]].
      apply in_flat_map. exists c. split; auto. }
  repeat split; try assumption; [now apply dependency_unmarked_strict| |].
  - unfold solution_context, RuleTranslationContext.translate_context.
    rewrite map_map.
    rewrite <- (app_nil_r (dependency_unmarked tagged)).
    change (uniform bound level
      ([] ++ map (fun c => solution_closure
        (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_closure c))
        (dependency_unmarked tagged ++ [])) B
      (solution_environment (normal_substitution (store mid) Smid) env)
      (solution_goal (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_goal q))).
    eapply dependency_tagged_image_restrict; eauto. intros c H. inversion H.
  - unfold solution_context, RuleTranslationContext.translate_context.
    cbn [map]. rewrite map_map.
    rewrite <- (app_nil_r (dependency_unmarked tagged)).
    change (uniform bound level
      ([solution_closure target
        {| PF.closure_binders := B;
           PF.closure_clause := RuleTranslation.law n
             (RuleTranslation.translate_goal a) (RuleTranslation.translate_clause d);
           PF.closure_env := env |}] ++
       map (fun c => solution_closure target
         (RuleTranslationContext.translate_closure c))
         (dependency_unmarked tagged ++ [])) B
      (solution_environment target env)
      (solution_goal target (RuleTranslation.translate_goal k))).
    eapply dependency_tagged_image_restrict; eauto. intros c H. inversion H.
Qed.


(** Пересечение максимально среди разметок, которые лишь снимают пометки
    обеих предъявленных разметок: каждая позиция помечена тогда и только
    тогда, когда она помечена в обеих. Это не утверждение минимальности
    чистых выводов и не способ извлечь их разметку автоматически. *)
Lemma dependency_meet_marked_at : forall A (left right : list (bool * A)),
  dependency_same_origins left right ->
  forall i c,
  nth_error (dependency_meet_tags left right) i = Some (true, c) <->
  nth_error left i = Some (true, c) /\ nth_error right i = Some (true, c).
Proof.
  intros A left right R. induction R as [|[a x] [b y] xs ys E R IH];
    intros [|i] c; simpl; try tauto.
  - simpl in E. subst y. destruct a, b; simpl;
      split; intros H; try discriminate; try tauto;
      destruct H as [H1 H2]; inversion H1; reflexivity.
  - apply IH.
Qed.


(** * Происхождение выбранных вхождений

    [Some i] обозначает позицию в исходном контексте. [None] обозначает
    локальную гипотезу, введённую чистой импликацией. Список индексов при
    каждом конструкторе содержит в точности исходные позиции, выбранные в
    соответствующем подвыводе; повторное использование сохраняет кратность. *)

(** Контекст с явным происхождением каждого вхождения. *)
Definition dependency_origin_context := list (option nat * PF.closure).

(** Вклад одного выбора программной формулы. *)
Definition dependency_origin_use (origin : option nat) : list nat :=
  match origin with Some i => [i] | None => [] end.

(** Взаимные выводы сохраняют полную структуру чистого доказательства и
    явно фиксируют выбранное вхождение при каждом атомарном шаге. *)
Inductive dependency_origin_uniform : nat -> nat -> dependency_origin_context ->
    forall B, environment B -> PF.goal B -> list nat -> Prop :=
| DOU_true : forall n l ctx B (e : environment B),
    dependency_origin_uniform n l ctx B e PF.GTrue []
| DOU_eq : forall n l ctx B (e : environment B) a b,
    instantiate e a = instantiate e b ->
    dependency_origin_uniform n l ctx B e (PF.GEq a b) []
| DOU_and : forall n l ctx B (e : environment B) a b u v,
    dependency_origin_uniform n l ctx B e a u ->
    dependency_origin_uniform n l ctx B e b v ->
    dependency_origin_uniform n l ctx B e (PF.GAnd a b) (u ++ v)
| DOU_or_l : forall n l ctx B (e : environment B) a b u,
    dependency_origin_uniform n l ctx B e a u ->
    dependency_origin_uniform n l ctx B e (PF.GOr a b) u
| DOU_or_r : forall n l ctx B (e : environment B) a b u,
    dependency_origin_uniform n l ctx B e b u ->
    dependency_origin_uniform n l ctx B e (PF.GOr a b) u
| DOU_exists : forall n l ctx B (e : environment B) g t u,
    proof_term n l t ->
    dependency_origin_uniform n l ctx (option B) (extend_environment t e) g u ->
    dependency_origin_uniform n l ctx B e (PF.GExists g) u
| DOU_forall : forall n l ctx B (e : environment B) g u,
    PF.context_wf n l (map snd ctx) -> PF.environment_wf n l e ->
    PF.goal_wf n l (PF.GForall g) ->
    dependency_origin_uniform (S n) (S l) ctx (option B)
      (extend_environment (EVar (n, S l)) e) g u ->
    dependency_origin_uniform n l ctx B e (PF.GForall g) u
| DOU_implies : forall n l ctx B (e : environment B) c g u,
    dependency_origin_uniform n l
      ((None, {| PF.closure_binders := B; PF.closure_clause := c;
                 PF.closure_env := e |}) :: ctx) B e g u ->
    dependency_origin_uniform n l ctx B e (PF.GImplies c g) u
| DOU_atom : forall n l ctx B (e : environment B) p t origin c u,
    In (origin, c) ctx ->
    dependency_origin_back n l ctx (PF.closure_binders c) (PF.closure_env c)
      (PF.closure_clause c) p (instantiate e t) u ->
    dependency_origin_uniform n l ctx B e (PF.GAtom p t)
      (dependency_origin_use origin ++ u)
with dependency_origin_back : nat -> nat -> dependency_origin_context ->
    forall B, environment B -> PF.clause B -> nat -> runtime_term ->
    list nat -> Prop :=
| DOB_fact : forall n l ctx B (e : environment B) p h t,
    instantiate e h = t ->
    dependency_origin_back n l ctx B e (PF.DAtom p h) p t []
| DOB_rule : forall n l ctx B (e : environment B) g p h t u,
    instantiate e h = t ->
    dependency_origin_uniform n l ctx B e g u ->
    dependency_origin_back n l ctx B e (PF.DImplies g p h) p t u
| DOB_and_l : forall n l ctx B (e : environment B) a b p t u,
    dependency_origin_back n l ctx B e a p t u ->
    dependency_origin_back n l ctx B e (PF.DAnd a b) p t u
| DOB_and_r : forall n l ctx B (e : environment B) a b p t u,
    dependency_origin_back n l ctx B e b p t u ->
    dependency_origin_back n l ctx B e (PF.DAnd a b) p t u
| DOB_forall : forall n l ctx B (e : environment B) c p t witness u,
    proof_term n l witness ->
    dependency_origin_back n l ctx (option B) (extend_environment witness e)
      c p t u ->
    dependency_origin_back n l ctx B e (PF.DForall c) p t u.

(** Схемы индукции по прямому и обратному выводу происхождения. *)
Scheme dependency_origin_uniform_induction := Induction for dependency_origin_uniform Sort Prop
with dependency_origin_back_induction := Induction for dependency_origin_back Sort Prop.
(** Объединённая схема обрабатывает вложенные обратные цепочки. *)
Combined Scheme dependency_origin_mutind
  from dependency_origin_uniform_induction, dependency_origin_back_induction.

(** Из любого конечного чистого вывода конструктивно выбирается конечный
    вывод происхождения. При равных или совпавших после подстановки
    замыканиях выбирается конкретный свидетель принадлежности списку;
    равенство замыканий решать не требуется. *)
Theorem dependency_origin_extract_mutual :
  (forall n l ctx B e g, uniform n l ctx B e g ->
    forall origins, map snd origins = ctx ->
    exists used, dependency_origin_uniform n l origins B e g used) /\
  (forall n l ctx B e d p t, uniform_back n l ctx B e d p t ->
    forall origins, map snd origins = ctx ->
    exists used, dependency_origin_back n l origins B e d p t used).
Proof.
  apply lifting_uniform_mutind; intros.
  - exists []. constructor.
  - exists []. constructor. assumption.
  - destruct (H origins H1) as [used1 U].
    destruct (H0 origins H1) as [used2 V].
    exists (used1 ++ used2). constructor; assumption.
  - destruct (H origins H0) as [used U]. exists used. now apply DOU_or_l.
  - destruct (H origins H0) as [used U]. exists used. now apply DOU_or_r.
  - destruct (H origins H0) as [used U]. exists used. eapply DOU_exists; eauto.
  - destruct (H origins H0) as [used U]. exists used. eapply DOU_forall; eauto.
    now rewrite H0.
  - destruct (H ((None, {| PF.closure_binders := B; PF.closure_clause := c;
      PF.closure_env := e |}) :: origins)) as [used U].
    + simpl. now rewrite H0.
    + exists used. now apply DOU_implies.
  - assert (Member : In c (map snd origins)) by now rewrite H0.
    apply in_map_iff in Member as [[origin chosen] [Eq Member]].
    simpl in Eq. subst chosen.
    destruct (H origins H0) as [used U].
    exists (dependency_origin_use origin ++ used).
    eapply DOU_atom; eauto.
  - exists []. constructor. assumption.
  - destruct (H origins H0) as [used U]. exists used. eapply DOB_rule; eauto.
  - destruct (H origins H0) as [used U]. exists used. now apply DOB_and_l.
  - destruct (H origins H0) as [used U]. exists used. now apply DOB_and_r.
  - destruct (H origins H0) as [used U]. exists used. eapply DOB_forall; eauto.
Qed.


(** Применение маски к происхождению: локальные гипотезы всегда остаются
    непомеченными. *)
Definition dependency_origin_tag (mark : nat -> bool)
    (ctx : dependency_origin_context) : demand_context :=
  map (fun item =>
    (match fst item with None => false | Some i => mark i end, snd item)) ctx.

(** Разметка не меняет чистого контекста. *)
Lemma dependency_origin_tag_erase : forall mark ctx,
  demand_erase (dependency_origin_tag mark ctx) = map snd ctx.
Proof.
  intros mark ctx. unfold demand_erase, dependency_origin_tag.
  rewrite map_map. apply map_ext. intros [origin c]. reflexivity.
Qed.

(** Если все выбранные исходные позиции непомечены, тот же вывод
    происхождения даёт аннотированный вывод нулевой стоимости. *)
Theorem dependency_origin_zero_mutual :
  (forall n l ctx B e g used,
    dependency_origin_uniform n l ctx B e g used ->
    forall mark, (forall i, In i used -> mark i = false) ->
    demand_uniform n l (dependency_origin_tag mark ctx) B e g 0) /\
  (forall n l ctx B e d p t used,
    dependency_origin_back n l ctx B e d p t used ->
    forall mark, (forall i, In i used -> mark i = false) ->
    demand_back n l (dependency_origin_tag mark ctx) B e d p t 0).
Proof.
  apply dependency_origin_mutind; intros; eauto using demand_uniform, demand_back.
  - change (demand_uniform n l (dependency_origin_tag mark ctx) B e
      (PF.GAnd a b) (0 + 0)).
    apply DU_and.
    + apply H. intros i Member. apply H1, in_or_app. now left.
    + apply H0. intros i Member. apply H1, in_or_app. now right.
  - eapply DU_forall; eauto.
    now rewrite dependency_origin_tag_erase.
  - apply DU_implies.
    change (demand_uniform n l
      (dependency_origin_tag mark
        ((None, {| PF.closure_binders := B; PF.closure_clause := c;
                   PF.closure_env := e |}) :: ctx)) B e g 0).
    now apply H.
  - assert (OriginFalse :
      (match origin with None => false | Some i => mark i end) = false).
    { destruct origin as [idx|]; [|reflexivity].
      apply H0. apply in_or_app. left. simpl. auto. }
    change (demand_uniform n l (dependency_origin_tag mark ctx) B e
      (PF.GAtom p t) (demand_cost false + 0)).
    eapply DU_atom with (mark := false) (c := c).
    + unfold dependency_origin_tag. apply in_map_iff.
      exists (origin, c). simpl. now rewrite OriginFalse.
    + apply H. intros idx Member. apply H0, in_or_app. now right.
Qed.

(** Отмечены ровно номера, отсутствующие в списке выбранных вхождений. *)
Definition dependency_unused_mark (used : list nat) (i : nat) : bool :=
  if in_dec Nat.eq_dec i used then false else true.

(** Эквивалентность не опирается на равенство программных формул. *)
Lemma dependency_unused_mark_exact : forall used i,
  dependency_unused_mark used i = true <-> ~ In i used.
Proof.
  intros used i. unfold dependency_unused_mark.
  destruct (in_dec Nat.eq_dec i used); intuition discriminate.
Qed.

(** Конкретная максимальная маска неиспользованных позиций даёт нулевой
    вывод с той же структурой и теми же выбранными происхождениями. *)
Corollary dependency_origin_unused_zero :
  (forall n l ctx B e g used,
    dependency_origin_uniform n l ctx B e g used ->
    demand_uniform n l
      (dependency_origin_tag (dependency_unused_mark used) ctx) B e g 0) /\
  (forall n l ctx B e d p t used,
    dependency_origin_back n l ctx B e d p t used ->
    demand_back n l
      (dependency_origin_tag (dependency_unused_mark used) ctx) B e d p t 0).
Proof.
  split; intros; [eapply (proj1 dependency_origin_zero_mutual)|
    eapply (proj2 dependency_origin_zero_mutual)]; eauto;
    intros i Member; unfold dependency_unused_mark;
    destruct (in_dec Nat.eq_dec i used); auto; contradiction.
Qed.


(** Нумерация сохраняет порядок и каждое повторяющееся вхождение. *)
Fixpoint dependency_number_from {A} (start : nat) (xs : list A)
    : list (option nat * A) :=
  match xs with
  | [] => []
  | x :: tail => (Some start, x) :: dependency_number_from (S start) tail
  end.

(** Применение образа не меняет происхождение вхождения. *)
Definition dependency_origin_image {A} (f : A -> PF.closure)
    (origins : list (option nat * A)) : dependency_origin_context :=
  map (fun item => (fst item, f (snd item))) origins.

(** Разметка исходных Rule-замыканий по номеру позиции. *)
Definition dependency_source_tags (mark : nat -> bool) (ctx : RF.context) :=
  map (fun item =>
    (match fst item with None => false | Some i => mark i end, snd item))
    (dependency_number_from 0 ctx).

(** Применение образа после нумерации даёт обычный образ контекста. *)
Lemma dependency_number_image_erase :
  forall A (f : A -> PF.closure) start xs,
  map snd (dependency_origin_image f (dependency_number_from start xs)) =
  map f xs.
Proof.
  intros A f start xs. revert start.
  induction xs as [|x xs IH]; intros start; simpl; [reflexivity|].
  unfold dependency_origin_image in *. simpl. now rewrite IH.
Qed.

(** Маску можно применить до или после подстановки образов без
    отождествления совпавших результатов. *)
Lemma dependency_number_tag_image :
  forall (f : RF.closure -> PF.closure) mark ctx,
  dependency_origin_tag mark
    (dependency_origin_image f (dependency_number_from 0 ctx)) =
  dependency_tagged_image f (dependency_source_tags mark ctx).
Proof.
  intros f mark ctx.
  unfold dependency_origin_tag, dependency_origin_image,
    dependency_tagged_image, dependency_source_tags.
  rewrite !map_map. apply map_ext. intros [[i|] c]; reflexivity.
Qed.

(** Две маски на одном исходном списке имеют одинаковое происхождение
    на каждой позиции, даже если некоторые замыкания равны. *)
Lemma dependency_source_tags_same : forall mark mark' ctx,
  dependency_same_origins (dependency_source_tags mark ctx)
    (dependency_source_tags mark' ctx).
Proof.
  intros mark mark' ctx. unfold dependency_source_tags.
  assert (Aux : forall start,
    dependency_same_origins
      (map (fun item => (match fst item with
        | None => false | Some i => mark i end, snd item))
        (dependency_number_from start ctx))
      (map (fun item => (match fst item with
        | None => false | Some i => mark' i end, snd item))
        (dependency_number_from start ctx))).
  { induction ctx as [|c ctx IH]; intro start; simpl.
    - constructor.
    - constructor; [reflexivity|apply IH]. }
  apply Aux.
Qed.

(** Стирание исходной разметки возвращает исходный список с кратностью. *)
Lemma dependency_source_tags_erase : forall mark ctx,
  map snd (dependency_source_tags mark ctx) = ctx.
Proof.
  intros mark ctx. unfold dependency_source_tags.
  assert (Aux : forall start,
    map snd (map (fun item =>
      (match fst item with None => false | Some i => mark i end, snd item))
      (dependency_number_from start ctx)) = ctx).
  { induction ctx as [|c ctx IH]; intro start; simpl; auto.
    now rewrite IH. }
  apply Aux.
Qed.

(** Два предъявленных чистых вывода независимо снабжаются точными списками
    выбранных позиций. Нулевые разметки строятся из этих списков; закон
    продолжения является локальным вхождением [None]. Сам ответ запроса и
    его сертификат не предполагаются этой чисто логической леммой. *)
Theorem dependency_extract_two_origins :
  forall (ctx : RF.context) (fq fk : RF.closure -> PF.closure)
    B n l (envq envk : environment B) q k law,
  uniform n l (map fq ctx) B envq q ->
  uniform n l (law :: map fk ctx) B envk k ->
  exists uq uk,
    dependency_origin_uniform n l
      (dependency_origin_image fq (dependency_number_from 0 ctx))
      B envq q uq /\
    dependency_origin_uniform n l
      ((None, law) :: dependency_origin_image fk (dependency_number_from 0 ctx))
      B envk k uk /\
    let tq := dependency_source_tags (dependency_unused_mark uq) ctx in
    let tk := dependency_source_tags (dependency_unused_mark uk) ctx in
    dependency_same_origins tq tk /\
    demand_uniform n l (dependency_tagged_image fq tq) B envq q 0 /\
    demand_uniform n l ((false, law) :: dependency_tagged_image fk tk)
      B envk k 0.
Proof.
  intros ctx fq fk B n l envq envk q k law Q K.
  destruct (proj1 dependency_origin_extract_mutual n l (map fq ctx)
    B envq q Q (dependency_origin_image fq (dependency_number_from 0 ctx))
    (dependency_number_image_erase _ _ _ _)) as [uq OQ].
  destruct (proj1 dependency_origin_extract_mutual n l (law :: map fk ctx)
    B envk k K ((None, law) ::
      dependency_origin_image fk (dependency_number_from 0 ctx))
    ltac:(simpl; rewrite dependency_number_image_erase; reflexivity))
    as [uk OK].
  exists uq, uk. split; [exact OQ|]. split; [exact OK|].
  cbn zeta. split; [apply dependency_source_tags_same|]. split.
  - rewrite <- dependency_number_tag_image.
    now apply (proj1 dependency_origin_unused_zero).
  - rewrite <- dependency_number_tag_image.
    change (demand_uniform n l
      (dependency_origin_tag (dependency_unused_mark uk)
        ((None, law) ::
          dependency_origin_image fk (dependency_number_from 0 ctx)))
      B envk k 0).
    now apply (proj1 dependency_origin_unused_zero).
Qed.


(** Позиционная характеристика разметки: именно индекс в исходном списке
    определяет метку, даже если одинаковые значения встречаются многократно. *)
Lemma dependency_source_tags_nth : forall mark ctx i,
  nth_error (dependency_source_tags mark ctx) i =
  option_map (fun c => (mark i, c)) (nth_error ctx i).
Proof.
  intros mark ctx i. unfold dependency_source_tags.
  assert (Aux : forall (xs : RF.context) start j,
    nth_error (map (fun item =>
      (match fst item with None => false | Some k => mark k end, snd item))
      (dependency_number_from start xs)) j =
    option_map (fun c => (mark (start + j), c)) (nth_error xs j)).
  { induction xs as [|c xs IH]; intros start [|j]; simpl; auto.
    - now rewrite Nat.add_0_r.
    - rewrite IH. f_equal. replace (S start + j) with (start + S j) by lia.
      reflexivity. }
  rewrite Aux. simpl. reflexivity.
Qed.

(** Общая позиция помечена в точности тогда, когда она не выбрана ни в
    одном из двух выводов происхождения. *)
Lemma dependency_common_unused_exact : forall ctx uq uk i c,
  nth_error (dependency_meet_tags
    (dependency_source_tags (dependency_unused_mark uq) ctx)
    (dependency_source_tags (dependency_unused_mark uk) ctx)) i = Some (true, c)
  <->
  nth_error ctx i = Some c /\ ~ In i uq /\ ~ In i uk.
Proof.
  intros ctx uq uk i c.
  rewrite dependency_meet_marked_at by apply dependency_source_tags_same.
  rewrite !dependency_source_tags_nth.
  destruct (nth_error ctx i) as [d|] eqn:E; simpl.
  - split.
    + intros [A B]. inversion A; inversion B; subst.
      repeat split; auto using dependency_unused_mark_exact.
      * now apply (proj1 (dependency_unused_mark_exact uq i)).
      * now apply (proj1 (dependency_unused_mark_exact uk i)).
    + intros [Eq [NQ NK]]. inversion Eq; subst d.
      rewrite (proj2 (dependency_unused_mark_exact uq i) NQ),
        (proj2 (dependency_unused_mark_exact uk i) NK). auto.
  - split; [intros [A _]; discriminate|intros [A _]; discriminate].
Qed.

(** Конструктивное извлечение общей точной разметки из двух предъявленных
    конечных чистых выводов. Здесь сохраняются выбранные происхождения,
    а не предполагается единственность выбора при одинаковых замыканиях. *)
Theorem dependency_extract_common_exact :
  forall (ctx : RF.context) (fq fk : RF.closure -> PF.closure)
    B n l (envq envk : environment B) q k law,
  uniform n l (map fq ctx) B envq q ->
  uniform n l (law :: map fk ctx) B envk k ->
  exists uq uk tagged,
    dependency_origin_uniform n l
      (dependency_origin_image fq (dependency_number_from 0 ctx))
      B envq q uq /\
    dependency_origin_uniform n l
      ((None, law) :: dependency_origin_image fk (dependency_number_from 0 ctx))
      B envk k uk /\
    map snd tagged = ctx /\
    (forall i c, nth_error tagged i = Some (true, c) <->
      nth_error ctx i = Some c /\ ~ In i uq /\ ~ In i uk) /\
    demand_uniform n l (dependency_tagged_image fq tagged) B envq q 0 /\
    demand_uniform n l ((false, law) :: dependency_tagged_image fk tagged)
      B envk k 0.
Proof.
  intros ctx fq fk B n l envq envk q k law Q K.
  destruct (dependency_extract_two_origins ctx fq fk B n l envq envk q k law Q K)
    as [uq [uk [OQ [OK [Same [DQ DK]]]]]].
  set (tq := dependency_source_tags (dependency_unused_mark uq) ctx) in *.
  set (tk := dependency_source_tags (dependency_unused_mark uk) ctx) in *.
  pose proof (dependency_common_zero_annotations B n l envq envk q k fq fk
    tq tk law Same DQ DK) as Combined.
  cbn zeta in Combined. destruct Combined as [Erase [CQ CK]].
  exists uq, uk, (dependency_meet_tags tq tk).
  split; [exact OQ|]. split; [exact OK|]. split.
  - rewrite Erase. unfold tq. apply dependency_source_tags_erase.
  - split.
    + intros i c. unfold tq, tk. apply dependency_common_unused_exact.
    + now split.
Qed.


(** Полная локальная композиция извлечения с защитой поддержки для
    предъявленного нормализуемого [mid]. Предпосылки — только два чистых
    вывода и исходный символический инвариант; ни конечный сертификат
    запроса, ни существование ответа поиска не предполагаются. *)
Theorem dependency_extract_and_guard :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching
    ctx old level bound target,
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d);
    PF.closure_env := env |} in
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  uniform bound level
    (solution_context theta (RuleTranslationContext.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  uniform bound level
    (solution_context target (law :: RuleTranslationContext.translate_context ctx))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) ->
  exists uq uk tagged guard,
    dependency_origin_uniform bound level
      (dependency_origin_image
        (fun c => solution_closure theta
          (RuleTranslationContext.translate_closure c))
        (dependency_number_from 0 ctx))
      B (solution_environment theta env)
      (solution_goal theta (RuleTranslation.translate_goal q)) uq /\
    dependency_origin_uniform bound level
      ((None, solution_closure target law) ::
        dependency_origin_image
          (fun c => solution_closure target
            (RuleTranslationContext.translate_closure c))
          (dependency_number_from 0 ctx))
      B (solution_environment target env)
      (solution_goal target (RuleTranslation.translate_goal k)) uk /\
    map snd tagged = ctx /\
    (forall i c, nth_error tagged i = Some (true, c) <->
      nth_error ctx i = Some c /\ ~ In i uq /\ ~ In i uk) /\
    length guard <= length (SG.symbolic_goal_support theta env q) /\
    local_symbolic_rule q n a d k (dependency_unmarked tagged ++ guard)
      env old level /\
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching
      (dependency_unmarked tagged ++ guard) /\
    uniform bound level
      (solution_context theta (RuleTranslationContext.translate_context
        (dependency_unmarked tagged ++ guard))) B (solution_environment theta env)
      (solution_goal theta (RuleTranslation.translate_goal q)) /\
    uniform bound level
      (solution_context target (law :: RuleTranslationContext.translate_context
        (dependency_unmarked tagged ++ guard))) B (solution_environment target env)
      (solution_goal target (RuleTranslation.translate_goal k)).
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching
    ctx old level bound target. cbn zeta.
  intros Inv Rule Reach W Env Goal Query Law.
  set (fq := fun c => solution_closure (normal_substitution (store mid) Smid)
    (RuleTranslationContext.translate_closure c)).
  set (fk := fun c => solution_closure target
    (RuleTranslationContext.translate_closure c)).
  set (purelaw := solution_closure target
    {| PF.closure_binders := B;
       PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
         (RuleTranslation.translate_clause d);
       PF.closure_env := env |}).
  assert (Q : uniform bound level (map fq ctx) B
    (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q))).
  { unfold fq, solution_context, RuleTranslationContext.translate_context in *.
    now rewrite map_map in Query. }
  assert (K : uniform bound level (purelaw :: map fk ctx) B
    (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k))).
  { unfold purelaw, fk, solution_context,
      RuleTranslationContext.translate_context in *.
    cbn [map] in Law. now rewrite map_map in Law. }
  destruct (dependency_extract_common_exact ctx fq fk B bound level
    (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_environment target env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q))
    (solution_goal target (RuleTranslation.translate_goal k))
    purelaw Q K) as [uq [uk [tagged [OQ [OK [Erase [Exact [DQ DK]]]]]]]].
  destruct (dependency_guard_preserves_two_proofs B0 root program B mid Smid env
    q n a d k a' d' vs matching tagged old level bound target
    Inv Rule ltac:(now rewrite Erase) ltac:(now rewrite Erase)
    Env Goal DQ DK) as [guard Result].
  cbn zeta in Result. rewrite Erase in Result.
  exists uq, uk, tagged, guard. split; [exact OQ|].
  split; [exact OK|]. split; [exact Erase|].
  split; [exact Exact|exact Result].
Qed.



(** * Минимальность и удаление одного выбранного вхождения

    Минимальность ниже сформулирована относительно всех пар чистых
    выводов и фиксированной конкретной производной. Состояние [mid] только
    предъявлено и нормализуемо: оно не объявляется ответом поиска. *)

(** Общая минимизация произвольного обитаемого предиката на натуральных
    числах влечёт исключённое третье. Поэтому использовать её без проверки
    разрешимости конкретного предиката пар выводов неконструктивно.
    Это импликация, доказанная без аксиом, а не утверждение о конкретном
    предикате выводимости. *)
Theorem dependency_arbitrary_minimum_implies_em :
  (forall P : nat -> Prop,
    (exists n, P n) ->
    exists n, P n /\ forall m, m < n -> ~ P m) ->
  forall A : Prop, A \/ ~ A.
Proof.
  intros Minimum A.
  specialize (Minimum (fun n => n = 1 \/ (n = 0 /\ A))
    ltac:(exists 1; auto)).
  destruct Minimum as [[|n] [Witness Least]].
  - destruct Witness as [Impossible|[_ ProofA]];
      [discriminate|now left].
  - right. intro ProofA. apply (Least 0 ltac:(lia)).
    right. auto.
Qed.

(** Разметка ровно одной позиции; остальные вхождения непомечены. *)
Definition dependency_single_tag (i : nat) (ctx : RF.context) :=
  dependency_source_tags (Nat.eqb i) ctx.

(** Удаление одной позиции сохраняет порядок остальных вхождений. *)
Definition dependency_drop_position (i : nat) (ctx : RF.context) :=
  dependency_unmarked (dependency_single_tag i ctx).

(** Удаляются только вхождения исходного контекста. *)
Lemma dependency_drop_position_included : forall i ctx c,
  In c (dependency_drop_position i ctx) -> In c ctx.
Proof.
  intros i ctx c Member. unfold dependency_drop_position, dependency_unmarked
    in Member.
  apply in_map_iff in Member as [item [Eq Member]].
  apply filter_In in Member as [Member _].
  pose proof (in_map snd _ _ Member) as Origin.
  unfold dependency_single_tag in Origin.
  rewrite dependency_source_tags_erase in Origin. now rewrite <- Eq.
Qed.

(** Существующая позиция действительно удаляется, даже при повторяющихся
    значениях замыканий. *)
Lemma dependency_drop_position_shorter : forall i ctx c,
  nth_error ctx i = Some c ->
  length (dependency_drop_position i ctx) < length ctx.
Proof.
  intros i ctx c At.
  unfold dependency_drop_position.
  rewrite <- (dependency_source_tags_erase (Nat.eqb i) ctx) at 2.
  apply dependency_unmarked_strict. exists c.
  apply nth_error_In with (n := i).
  unfold dependency_single_tag. rewrite dependency_source_tags_nth, At.
  simpl. now rewrite Nat.eqb_refl.
Qed.

(** Для позиции, не выбранной выводом происхождения, единичная пометка
    сохраняет нулевой вывод. Локальный закон не помечается. *)
Lemma dependency_single_unused_query :
  forall ctx f B n l (env : environment B) g used i,
  dependency_origin_uniform n l
    (dependency_origin_image f (dependency_number_from 0 ctx))
    B env g used ->
  ~ In i used ->
  demand_uniform n l (dependency_tagged_image f (dependency_single_tag i ctx))
    B env g 0.
Proof.
  intros ctx f B n l env g used i Origin Unused.
  unfold dependency_single_tag. rewrite <- dependency_number_tag_image.
  eapply (proj1 dependency_origin_zero_mutual); [exact Origin|].
  intros j Used. apply Nat.eqb_neq. intro Eq. subst j. contradiction.
Qed.

(** Тот же факт для продолжения, где закон добавлен вне исходной программы. *)
Lemma dependency_single_unused_law :
  forall ctx f B n l (env : environment B) g law used i,
  dependency_origin_uniform n l
    ((None, law) :: dependency_origin_image f (dependency_number_from 0 ctx))
    B env g used ->
  ~ In i used ->
  demand_uniform n l
    ((false, law) :: dependency_tagged_image f (dependency_single_tag i ctx))
    B env g 0.
Proof.
  intros ctx f B n l env g law used i Origin Unused.
  unfold dependency_single_tag. rewrite <- dependency_number_tag_image.
  change (demand_uniform n l (dependency_origin_tag (Nat.eqb i)
    ((None, law) :: dependency_origin_image f (dependency_number_from 0 ctx)))
    B env g 0).
  eapply (proj1 dependency_origin_zero_mutual); [exact Origin|].
  intros j Used. apply Nat.eqb_neq. intro Eq. subst j. contradiction.
Qed.


(** Неуспех сохранения конечной поддержки конструктивно предъявляет
    конкретное потерянное имя: принадлежность спискам имён разрешима. *)
Lemma dependency_support_loss_witness : forall (xs original reduced : list variable),
  ~ (forall x, In x xs -> In x original -> In x reduced) ->
  exists x, In x xs /\ In x original /\ ~ In x reduced.
Proof.
  induction xs as [|x xs IH]; intros original reduced Failure.
  - exfalso. apply Failure. intros y H. inversion H.
  - destruct (in_dec variable_eq_dec x original) as [InOriginal|NotOriginal].
    + destruct (in_dec variable_eq_dec x reduced) as [InReduced|NotReduced].
      * destruct (IH original reduced) as [y [InTail [InOld NotNew]]].
        -- intro All. apply Failure. intros y [Eq|InTail] InOld.
           ++ subst y. exact InReduced.
           ++ now apply All.
        -- exists y. simpl. tauto.
      * exists x. simpl. tauto.
    + destruct (IH original reduced) as [y [InTail [InOld NotNew]]].
      * intro All. apply Failure. intros y [Eq|InTail] InOld.
        -- subst y. contradiction.
        -- now apply All.
      * exists y. simpl. tauto.
Qed.

(** Если позиция не выбрана обоими выводами происхождения и её удаление
    сохраняет поддержку запроса, оба чистых вывода и точная производная
    сохраняются на строго меньшем достижимом корректном контексте.
    Проверка matching здесь не меняется и ответ поиска не утверждается. *)
Theorem dependency_delete_one_unused :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching
    ctx old level bound target uq uk i c,
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); PF.closure_env := env |} in
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  nth_error ctx i = Some c ->
  ~ In i uq -> ~ In i uk ->
  dependency_origin_uniform bound level
    (dependency_origin_image
      (fun c => solution_closure theta (RuleTranslationContext.translate_closure c))
      (dependency_number_from 0 ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) uq ->
  dependency_origin_uniform bound level
    ((None, solution_closure target law) ::
      dependency_origin_image
        (fun c => solution_closure target (RuleTranslationContext.translate_closure c))
        (dependency_number_from 0 ctx))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) uk ->
  (forall x, In x (SG.symbolic_goal_support theta env q) ->
    In x (SG.symbolic_context_support theta ctx) ->
    In x (SG.symbolic_context_support theta (dependency_drop_position i ctx))) ->
  let reduced := dependency_drop_position i ctx in
  length reduced < length ctx /\
  (forall c, In c reduced -> In c ctx) /\
  local_symbolic_rule q n a d k reduced env old level /\
  RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching reduced /\
  uniform bound level
    (solution_context theta (RuleTranslationContext.translate_context reduced))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) /\
  uniform bound level
    (solution_context target (law :: RuleTranslationContext.translate_context reduced))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)).
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching
    ctx old level bound target uq uk i c. cbn zeta.
  intros Inv Rule Reach W Env Goal At UnusedQ UnusedK OQ OK Support.
  set (tagged := dependency_single_tag i ctx).
  assert (Erase : map snd tagged = ctx).
  { unfold tagged, dependency_single_tag. apply dependency_source_tags_erase. }
  assert (Marked : exists c, In (true, c) tagged).
  { exists c. apply nth_error_In with (n := i).
    unfold tagged, dependency_single_tag.
    rewrite dependency_source_tags_nth, At. simpl. now rewrite Nat.eqb_refl. }
  assert (DQ : demand_uniform bound level
    (dependency_tagged_image
      (fun c => solution_closure (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_closure c)) tagged)
    B (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q)) 0).
  { unfold tagged. eapply dependency_single_unused_query; eauto. }
  assert (DK : demand_uniform bound level
    ((false, solution_closure target
      {| PF.closure_binders := B;
         PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
           (RuleTranslation.translate_clause d); PF.closure_env := env |}) ::
      dependency_tagged_image
        (fun c => solution_closure target
          (RuleTranslationContext.translate_closure c)) tagged)
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) 0).
  { unfold tagged. eapply dependency_single_unused_law; eauto. }
  pose proof (dependency_strict_preserves_two_proofs B0 root program B mid Smid
    env q n a d k a' d' vs matching tagged old level bound target Inv Rule
    ltac:(now rewrite Erase) ltac:(now rewrite Erase) Env Goal Marked
    ltac:(cbn zeta; rewrite Erase; exact Support) DQ DK) as Result.
  cbn zeta in Result. rewrite Erase in Result.
  unfold tagged in Result. fold (dependency_drop_position i ctx) in Result.
  destruct Result as [Short [Local [Derived [Q K]]]].
  split; [exact Short|]. split; [apply dependency_drop_position_included|].
  now repeat split.
Qed.


(** Минимальность длины среди подконтекстов, сохраняющих оба чистых вывода
    и точную производную при данном [mid]. Выводы в кандидате могут быть
    другими; никакая разрешимость этого предиката не предполагается. *)
Definition dependency_pair_minimal {B}
    (mid : state) (Smid : store_normalizes (store mid))
    (env : environment B) (q a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (matching : StoreImpl.t) (k : RF.goal B)
    (law : PF.closure) (ctx : RF.context) (bound level : nat)
    (target : variable -> runtime_term) : Prop :=
  forall reduced,
  (forall c, In c reduced -> In c ctx) ->
  uniform bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleTranslationContext.translate_context reduced)) B
    (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q)) ->
  uniform bound level
    (solution_context target (law :: RuleTranslationContext.translate_context reduced))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) ->
  RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching reduced ->
  length ctx <= length reduced.

(** В предъявленном минимальном контексте каждая позиция, не выбранная
    ни одним из двух выводов происхождения, необходима для поддержки:
    после её удаления теряется конкретное имя образа запроса.
    Это локальная характеристика, а не построение минимума и не ранг SCC. *)
Theorem dependency_minimal_unused_support :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching
    ctx old level bound target uq uk i c,
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); PF.closure_env := env |} in
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  dependency_pair_minimal mid Smid env q a' d' vs matching k law ctx
    bound level target ->
  nth_error ctx i = Some c -> ~ In i uq -> ~ In i uk ->
  dependency_origin_uniform bound level
    (dependency_origin_image
      (fun c => solution_closure theta (RuleTranslationContext.translate_closure c))
      (dependency_number_from 0 ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) uq ->
  dependency_origin_uniform bound level
    ((None, solution_closure target law) ::
      dependency_origin_image
        (fun c => solution_closure target (RuleTranslationContext.translate_closure c))
        (dependency_number_from 0 ctx))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) uk ->
  exists x, In x (SG.symbolic_goal_support theta env q) /\
    In x (SG.symbolic_context_support theta ctx) /\
    ~ In x (SG.symbolic_context_support theta (dependency_drop_position i ctx)).
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching ctx
    old level bound target uq uk i c. cbn zeta.
  intros Inv Rule Reach W Env Goal Minimal At UnusedQ UnusedK OQ OK.
  apply dependency_support_loss_witness. intro Support.
  pose proof (dependency_delete_one_unused B0 root program B mid Smid env q n a d k
    a' d' vs matching ctx old level bound target uq uk i c Inv Rule Reach W Env
    Goal At UnusedQ UnusedK OQ OK Support) as Result.
  cbn zeta in Result.
  destruct Result as [Short [Subset [Local [Derived [Q K]]]]].
  pose proof (Minimal (dependency_drop_position i ctx) Subset Q K Derived) as Le.
  lia.
Qed.

(** * Условная итерация сокращений

    Отношение ориентировано от меньшего контекста к большему для [Acc].
    Каждый предъявленный шаг сохраняет оба чистых вывода и точную
    производную при одном и том же нормализуемом [mid]. Отношение не
    утверждает, что шаг существует или что его можно разрешимо выбрать. *)

(** Один строгий шаг локального сокращения. *)
Definition dependency_compression_step {B}
    (mid : state) (Smid : store_normalizes (store mid))
    (env : environment B) (q a' : RF.goal B) (d' : RF.clause B)
    vs matching (k : RF.goal B) (law : PF.closure) bound level target
    (reduced current : RF.context) : Prop :=
  length reduced < length current /\
  (forall c, In c reduced -> In c current) /\
  RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching current =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching reduced /\
  uniform bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleTranslationContext.translate_context reduced)) B
    (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q)) /\
  uniform bound level
    (solution_context target (law :: RuleTranslationContext.translate_context reduced))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)).

(** Любая предъявленная последовательность таких строгих шагов конечна:
    мера — доказанная длина контекста, а не высота доказательства или
    предположение продуктивности. Доступность не строит остановившийся
    контекст без разрешимого выбора следующего шага. *)
Theorem dependency_compression_well_founded :
  forall B mid (Smid : store_normalizes (store mid)) (env : environment B)
    q a' d' vs matching k law bound level target,
  well_founded (dependency_compression_step mid Smid env q a' d' vs matching
    k law bound level target).
Proof.
  intros B mid Smid env q a' d' vs matching k law bound level target ctx.
  remember (length ctx) as size eqn:E. revert ctx E.
  induction size as [size IH] using lt_wf_ind. intros ctx E.
  constructor. intros reduced Step.
  apply (IH (length reduced)); [|reflexivity].
  unfold dependency_compression_step in Step. destruct Step as [Short _]. lia.
Qed.


(** * Сохранение конкретного дерева происхождения при фильтрации

    Здесь не переизвлекается чистый вывод после удаления контекста.
    Фильтрация сохраняет исходные номера вхождений, выбранные конструкторы
    и в точности тот же список использованных позиций. *)

(** Локальные гипотезы сохраняются; исходная позиция управляется маской. *)
Definition dependency_position_kept {A} (keep : nat -> bool)
    (item : option nat * A) : bool :=
  match fst item with None => true | Some i => keep i end.

(** Специализация позиционной маски для чистых замыканий. *)
Definition dependency_origin_kept (keep : nat -> bool)
    (item : option nat * PF.closure) : bool :=
  dependency_position_kept keep item.

(** Стирание отфильтрованного контекста является его подконтекстом. *)
Lemma dependency_origin_filter_wf : forall n l keep origins,
  PF.context_wf n l (map snd origins) ->
  PF.context_wf n l (map snd (filter (dependency_origin_kept keep) origins)).
Proof.
  intros n l keep origins W. unfold PF.context_wf in *.
  apply Forall_forall. intros c Member.
  apply in_map_iff in Member as [item [Eq Member]].
  apply filter_In in Member as [Member _].
  apply Forall_forall with (x := c) in W; [exact W|].
  apply in_map_iff. now exists item.
Qed.

(** Прямой и обратный выводы с происхождением переживают фильтрацию,
    если маска сохраняет каждую выбранную исходную позицию. Новая
    аннотация не строится и никакая высота не оценивается. *)
Theorem dependency_origin_filter_mutual :
  (forall n l ctx B e g used,
    dependency_origin_uniform n l ctx B e g used ->
    forall keep, (forall i, In i used -> keep i = true) ->
    dependency_origin_uniform n l (filter (dependency_origin_kept keep) ctx)
      B e g used) /\
  (forall n l ctx B e d p t used,
    dependency_origin_back n l ctx B e d p t used ->
    forall keep, (forall i, In i used -> keep i = true) ->
    dependency_origin_back n l (filter (dependency_origin_kept keep) ctx)
      B e d p t used).
Proof.
  apply dependency_origin_mutind; intros;
    eauto using dependency_origin_uniform, dependency_origin_back.
  - apply DOU_and; [apply H|apply H0]; intros idx Member;
      apply H1, in_or_app; auto.
  - eapply DOU_forall; eauto using dependency_origin_filter_wf.
  - apply DOU_implies.
    change (dependency_origin_uniform n l
      (filter (dependency_origin_kept keep)
        ((None, {| PF.closure_binders := B; PF.closure_clause := c;
                   PF.closure_env := e |}) :: ctx)) B e g u).
    now apply H.
  - eapply DOU_atom with (origin := origin) (c := c).
    + apply filter_In. split; [exact i|].
       unfold dependency_origin_kept, dependency_position_kept.
       destruct origin as [idx|]; simpl; auto.
      apply H0, in_or_app. left. simpl. auto.
    + apply H. intros idx Member. apply H0, in_or_app. now right.
Qed.


(** Результат одного прохода по исходным вхождениям, с сохранением порядка. *)
Definition dependency_mask_context (keep : nat -> bool) (ctx : RF.context) :=
  map snd (filter (dependency_position_kept keep) (dependency_number_from 0 ctx)).

(** Применение подстановки к замыканиям коммутирует с позиционной
    фильтрацией, даже если разные замыкания получают одинаковый образ. *)
Lemma dependency_filter_origin_image : forall A
    (f : A -> PF.closure) keep origins,
  filter (dependency_origin_kept keep) (dependency_origin_image f origins) =
  dependency_origin_image f (filter (dependency_position_kept keep) origins).
Proof.
  intros A f keep origins. induction origins as [|[origin item] tail IH];
    simpl; [reflexivity|].
  unfold dependency_origin_kept, dependency_position_kept in *.
  simpl. destruct origin as [i|]; simpl; [destruct (keep i)|];
    simpl; now rewrite IH.
Qed.

(** Стирание образа сохраняет выбранный список исходных вхождений. *)
Lemma dependency_origin_image_erase : forall A (f : A -> PF.closure) origins,
  map snd (dependency_origin_image f origins) = map f (map snd origins).
Proof.
  intros A f origins. unfold dependency_origin_image. rewrite !map_map.
  apply map_ext. intros [origin c]. reflexivity.
Qed.

(** Позиционная фильтрация не создаёт новых исходных замыканий. *)
Lemma dependency_mask_context_included : forall keep ctx c,
  In c (dependency_mask_context keep ctx) -> In c ctx.
Proof.
  intros keep ctx c Member. unfold dependency_mask_context in Member.
  apply in_map_iff in Member as [item [Eq Member]].
  apply filter_In in Member as [Member _].
  assert (Orig : In (snd item) (map snd (dependency_number_from 0 ctx)))
    by (apply in_map; exact Member).
  assert (Erase : forall A (xs : list A) start,
    map snd (dependency_number_from start xs) = xs).
  { intros A xs. induction xs as [|x xs IH]; intro start; simpl; auto.
    now rewrite IH. }
  rewrite Erase in Orig. now rewrite <- Eq.
Qed.

(** Стирание дерева происхождения даёт чистый вывод без выбора другого
    доказательства. *)
Theorem dependency_origin_forget_mutual :
  (forall n l ctx B e g used,
    dependency_origin_uniform n l ctx B e g used ->
    uniform n l (map snd ctx) B e g) /\
  (forall n l ctx B e d p t used,
    dependency_origin_back n l ctx B e d p t used ->
    uniform_back n l (map snd ctx) B e d p t).
Proof.
  apply dependency_origin_mutind; intros; eauto using uniform, uniform_back.
  eapply U_atom with (c := c).
  - apply in_map_iff. exists (origin, c). simpl. auto.
  - exact H.
Qed.


(** Для любой вычисленной маски, сохраняющей выбранные в двух конкретных
    деревьях позиции и поддержку образа запроса, сохраняются сами деревья
    с исходными номерами, оба чистых вывода, локальный контракт и точная
    производная при фиксированном [mid]. Порядок позиций не переиндексируется.
    [mid] не предполагается ответом поиска. *)
Theorem dependency_mask_fixed_proofs :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching
    ctx old level bound target uq uk keep,
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); PF.closure_env := env |} in
  let reduced := dependency_mask_context keep ctx in
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  dependency_origin_uniform bound level
    (dependency_origin_image
      (fun c => solution_closure theta (RuleTranslationContext.translate_closure c))
      (dependency_number_from 0 ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) uq ->
  dependency_origin_uniform bound level
    ((None, solution_closure target law) ::
      dependency_origin_image
        (fun c => solution_closure target (RuleTranslationContext.translate_closure c))
        (dependency_number_from 0 ctx))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) uk ->
  (forall i, In i uq \/ In i uk -> keep i = true) ->
  (forall x, In x (SG.symbolic_goal_support theta env q) ->
    In x (SG.symbolic_context_support theta ctx) ->
    In x (SG.symbolic_context_support theta reduced)) ->
  dependency_origin_uniform bound level
    (dependency_origin_image
      (fun c => solution_closure theta (RuleTranslationContext.translate_closure c))
      (filter (dependency_position_kept keep) (dependency_number_from 0 ctx)))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) uq /\
  dependency_origin_uniform bound level
    ((None, solution_closure target law) ::
      dependency_origin_image
        (fun c => solution_closure target (RuleTranslationContext.translate_closure c))
        (filter (dependency_position_kept keep) (dependency_number_from 0 ctx)))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) uk /\
  local_symbolic_rule q n a d k reduced env old level /\
  RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching reduced /\
  uniform bound level
    (solution_context theta (RuleTranslationContext.translate_context reduced))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) /\
  uniform bound level
    (solution_context target (law :: RuleTranslationContext.translate_context reduced))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)).
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching ctx
    old level bound target uq uk keep. cbn zeta.
  intros Inv Rule Reach W Env Goal OQ OK Used Support.
  pose proof (proj1 dependency_origin_filter_mutual _ _ _ _ _ _ _ OQ keep
    ltac:(intros i InQ; apply Used; now left)) as FQ.
  rewrite dependency_filter_origin_image in FQ.
  pose proof (proj1 dependency_origin_filter_mutual _ _ _ _ _ _ _ OK keep
    ltac:(intros i InK; apply Used; now right)) as FK.
  cbn [filter dependency_origin_kept dependency_position_kept] in FK.
  rewrite dependency_filter_origin_image in FK.
  assert (Subset : forall c, In c (dependency_mask_context keep ctx) -> In c ctx)
    by (intros c Member; eapply dependency_mask_context_included; exact Member).
  assert (Local : local_symbolic_rule q n a d k
    (dependency_mask_context keep ctx) env old level).
  { eapply Inv; [exact Rule| | |exact Env|exact Goal].
    - intros c Member. apply Reach, Subset, Member.
    - unfold RF.context_wf in *. apply Forall_forall.
      intros c Member. apply Forall_forall with (x := c) in W; auto. }
  assert (Derived :
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching
      (dependency_mask_context keep ctx)).
  { rewrite <- !SG.symbolic_derived_derive_ctx.
    apply dependency_derived_support_stable. intros x InQ. split.
    - now apply Support.
    - unfold SG.symbolic_context_support. intro Mem.
      apply in_flat_map in Mem as [c [Member InC]].
      apply in_flat_map. exists c. split; auto. }
  split; [exact FQ|]. split; [exact FK|]. split; [exact Local|].
  split; [exact Derived|]. split.
  - pose proof (proj1 dependency_origin_forget_mutual _ _ _ _ _ _ _ FQ) as Q.
    rewrite dependency_origin_image_erase in Q.
    unfold dependency_mask_context, solution_context,
      RuleTranslationContext.translate_context. rewrite map_map. exact Q.
  - pose proof (proj1 dependency_origin_forget_mutual _ _ _ _ _ _ _ FK) as K.
    simpl in K. rewrite dependency_origin_image_erase in K.
    unfold dependency_mask_context, solution_context,
      RuleTranslationContext.translate_context. cbn [map]. rewrite map_map. exact K.
Qed.


(** * Вычислимый консервативный проход

    Этот проход сохраняет каждую позицию, выбранную фиксированными
    выводами, и каждое вхождение, чья поддержка пересекает поддержку
    запроса. Он безопасен, но может оставить избыточные дубликаты guard:
    минимальность и индивидуальная необходимость сохранённых вхождений
    этим правилом не заявляются. *)

(** Маска одной позиции вычисляется по исходному номеру, выбранным номерам
    и конечным спискам поддержек; равенство замыканий не проверяется. *)
Definition dependency_relevant_mask (theta : variable -> runtime_term)
    (needed : list variable) (used : list nat) (ctx : RF.context)
    (i : nat) : bool :=
  if in_dec Nat.eq_dec i used then true else
  match nth_error ctx i with
  | None => false
  | Some c => existsb (fun x =>
      if in_dec variable_eq_dec x
        (SG.symbolic_clause_support theta (RF.closure_env c)
          (RF.closure_clause c)) then true else false) needed
  end.

(** Каждая выбранная позиция безусловно сохраняется. *)
Lemma dependency_relevant_mask_used : forall theta needed used ctx i,
  In i used -> dependency_relevant_mask theta needed used ctx i = true.
Proof.
  intros theta needed used ctx i Member. unfold dependency_relevant_mask.
  destruct (in_dec Nat.eq_dec i used); auto; contradiction.
Qed.

(** Для существующего вхождения маска истинна ровно при выборе в выводе
    либо наличии общего имени поддержки с запросом. *)
Lemma dependency_relevant_mask_exact : forall theta needed used ctx i c,
  nth_error ctx i = Some c ->
  (dependency_relevant_mask theta needed used ctx i = true <->
   In i used \/
   exists x, In x needed /\
     In x (SG.symbolic_clause_support theta (RF.closure_env c)
       (RF.closure_clause c))).
Proof.
  intros theta needed used ctx i c At.
  unfold dependency_relevant_mask.
  destruct (in_dec Nat.eq_dec i used) as [Selected|NotSelected].
  - split; [auto|intros; reflexivity].
  - rewrite At, existsb_exists. split.
    + intros [x [InNeeded Test]]. right. exists x. split; [exact InNeeded|].
      destruct (in_dec variable_eq_dec x
        (SG.symbolic_clause_support theta (RF.closure_env c)
          (RF.closure_clause c))); [assumption|discriminate].
    + intros [Selected|[x [InNeeded InClause]]]; [contradiction|].
      exists x. split; [exact InNeeded|].
      destruct (in_dec variable_eq_dec x
        (SG.symbolic_clause_support theta (RF.closure_env c)
          (RF.closure_clause c))); [reflexivity|contradiction].
Qed.

(** Образ вхождения с сохранённой позицией находится в результате фильтра. *)
Lemma dependency_mask_context_position : forall keep ctx i c,
  nth_error ctx i = Some c -> keep i = true ->
  In c (dependency_mask_context keep ctx).
Proof.
  intros keep ctx i c At Kept. unfold dependency_mask_context.
  apply in_map_iff. exists (Some i, c). split; [reflexivity|].
  apply filter_In. split.
  - apply nth_error_In with (n := i).
    assert (Number : forall A (xs : list A) start j,
      nth_error (dependency_number_from start xs) j =
      option_map (fun x => (Some (start + j), x)) (nth_error xs j)).
    { intros A xs. induction xs as [|x xs IH]; intros start [|j]; simpl; auto.
      - now rewrite Nat.add_0_r.
      - rewrite IH. replace (S start + j) with (start + S j) by lia.
        reflexivity. }
    rewrite Number, At. reflexivity.
  - unfold dependency_position_kept. simpl. exact Kept.
Qed.

(** Вся исходная поддержка на именах запроса сохраняется за один проход:
    каждое такое имя имеет конкретное исходное вхождение-свидетель, и его
    позиционная маска истинна. *)
Theorem dependency_relevant_mask_support : forall theta needed used ctx x,
  In x needed -> In x (SG.symbolic_context_support theta ctx) ->
  In x (SG.symbolic_context_support theta
    (dependency_mask_context (dependency_relevant_mask theta needed used ctx) ctx)).
Proof.
  intros theta needed used ctx x InNeeded InOriginal.
  unfold SG.symbolic_context_support in *.
  apply in_flat_map in InOriginal as [c [Member InClause]].
  apply In_nth_error in Member as [i At].
  apply in_flat_map. exists c. split; [|exact InClause].
  eapply dependency_mask_context_position; [exact At|].
  apply (proj2 (dependency_relevant_mask_exact theta needed used ctx i c At)).
  right. exists x. auto.
Qed.


(** Конкретная вычислимая маска применяется к двум предъявленным деревьям
    происхождения: сохраняются именно они и конкретная [derive_ctx].
    Нет предположения, что [mid] является фактическим ответом запроса;
    при предъявлении такого ответа результат специализируется к нему. *)
Corollary dependency_relevant_pass_fixed_proofs :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching
    ctx old level bound target uq uk,
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); PF.closure_env := env |} in
  let keep := dependency_relevant_mask theta
    (SG.symbolic_goal_support theta env q) (uq ++ uk) ctx in
  let reduced := dependency_mask_context keep ctx in
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  dependency_origin_uniform bound level
    (dependency_origin_image
      (fun c => solution_closure theta (RuleTranslationContext.translate_closure c))
      (dependency_number_from 0 ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) uq ->
  dependency_origin_uniform bound level
    ((None, solution_closure target law) ::
      dependency_origin_image
        (fun c => solution_closure target (RuleTranslationContext.translate_closure c))
        (dependency_number_from 0 ctx))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) uk ->
  dependency_origin_uniform bound level
    (dependency_origin_image
      (fun c => solution_closure theta (RuleTranslationContext.translate_closure c))
      (filter (dependency_position_kept keep) (dependency_number_from 0 ctx)))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) uq /\
  dependency_origin_uniform bound level
    ((None, solution_closure target law) ::
      dependency_origin_image
        (fun c => solution_closure target (RuleTranslationContext.translate_closure c))
        (filter (dependency_position_kept keep) (dependency_number_from 0 ctx)))
    B (solution_environment target env)
    (solution_goal target (RuleTranslation.translate_goal k)) uk /\
  local_symbolic_rule q n a d k reduced env old level /\
  RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs matching reduced.
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching ctx
    old level bound target uq uk. cbn zeta.
  intros Inv Rule Reach W Env Goal OQ OK.
  pose proof (dependency_mask_fixed_proofs B0 root program B mid Smid env
    q n a d k a' d' vs matching ctx old level bound target uq uk
    (dependency_relevant_mask (normal_substitution (store mid) Smid)
      (SG.symbolic_goal_support (normal_substitution (store mid) Smid) env q)
      (uq ++ uk) ctx)
    Inv Rule Reach W Env Goal OQ OK) as Result.
  cbn zeta in Result.
  assert (Selected : forall i, In i uq \/ In i uk ->
    dependency_relevant_mask (normal_substitution (store mid) Smid)
      (SG.symbolic_goal_support (normal_substitution (store mid) Smid) env q)
      (uq ++ uk) ctx i = true).
  { intros i InUsed. apply dependency_relevant_mask_used.
    now apply in_or_app. }
  specialize (Result Selected).
  specialize (Result ltac:(intros x InQ InCtx;
    eapply dependency_relevant_mask_support; eauto)).
  destruct Result as [FQ [FK [Local [Derived _]]]].
  repeat split; assumption.
Qed.

(** * Мост к фактическому ответу запроса [GRule] *)

Require Import Streams Substitution.Substitution
  Pure.Uniform.PureUniformObservations Pure.Search.PureSearchLifting
  Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Certificate.RuleReductionCertificateFinite.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module DGRS := RuleSearch.
Module DGRP := RulePreparation.
Module DGCert := RuleReductionCertificateFinite.
Module DGSched := RuleSearchScheduling.
Module DGSI := RuleSearchInvariants.
Module DGTrace := RuleReductionSyntacticTrace.

(** Условный мост: локально предъявлен сертификат запроса, чей фактический
    ответ [mid] представляет исходное решение. Теорема не предполагает
    сертификата продолжения и не строит его.

    Два чистых вывода получаются разными путями: запрос — из фактического
    ответа и его нормальной подстановки, продолжение с законом — из
    исходного чистого вывода под целевой [rho]. Их границы поднимаются до
    общей. Нормализация, модель, факторизация и matching относятся к
    фактическому ответу и исходному операционному контексту.

    Сокращённый контекст используется только для чистых выводов и
    символического контракта. Наследование [matching_well_formed] для
    сокращённого операционного дерева здесь не утверждается. *)
Theorem dependency_certificate_forward_bridge :
  forall B0 (root : RF.goal B0) program B (ctx : RF.context)
    (env : environment B) level (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) s rho h (S : store_normalizes (store s))
    vs a' d' sigma prepared mid,
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  DGRS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
  matching_well_formed (DGRS.RLeaf ctx env level (RF.GRule q n a d k) s) ->
  store_model rho (store s) -> scoped_instance rho ->
  bounded_uniform (Datatypes.S h) (next_id s) level
    (solution_context rho (RuleTranslationContext.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal (RF.GRule q n a d k))) ->
  DGRP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared) ->
  DGCert.finite_certificate (DGRS.RLeaf ctx env level q prepared) mid ->
  represents_below (next_id prepared) rho mid ->
  exists (Smid : store_normalizes (store mid)) residual
    proof_bound count uq uk tagged guard,
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); PF.closure_env := env |} in
  let dc := {| RF.closure_binders := B;
    RF.closure_clause :=
      RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
    RF.closure_env := env |} in
  let reduced := dependency_unmarked tagged ++ guard in
  next_id prepared = next_id s + n /\
  next_id prepared <= proof_bound /\
  next_id s <= next_id mid /\
  scoped_instance residual /\ store_model residual (store mid) /\
  SI.symbolic_factor (next_id s) rho theta residual /\
  same_below (next_id s) rho residual /\
  DGRS.leaf_wf (dc :: ctx) env level k mid /\
  matching_well_formed (DGRS.RLeaf (dc :: ctx) env level k mid) /\
  uniform proof_bound level
    (solution_context residual (RuleTranslationContext.translate_context (dc :: ctx)))
    B (solution_environment residual env)
    (solution_goal residual (RuleTranslation.translate_goal k)) /\
  demand_uniform proof_bound level
    ((true, solution_closure residual (RuleTranslationContext.translate_closure dc)) ::
      map (fun c => (false, c))
        (solution_context residual (RuleTranslationContext.translate_context ctx)))
    B (solution_environment residual env)
    (solution_goal residual (RuleTranslation.translate_goal k)) count /\
  dependency_origin_uniform proof_bound level
    (dependency_origin_image
      (fun c => solution_closure theta (RuleTranslationContext.translate_closure c))
      (dependency_number_from 0 ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) uq /\
  dependency_origin_uniform proof_bound level
    ((None, solution_closure rho law) ::
      dependency_origin_image
        (fun c => solution_closure rho (RuleTranslationContext.translate_closure c))
        (dependency_number_from 0 ctx))
    B (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal k)) uk /\
  map snd tagged = ctx /\
  (forall i c, nth_error tagged i = Some (true, c) <->
    nth_error ctx i = Some c /\ ~ In i uq /\ ~ In i uk) /\
  length guard <= length (SG.symbolic_goal_support theta env q) /\
  local_symbolic_rule q n a d k reduced env (next_id s) level /\
  RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx =
    RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma reduced /\
  uniform proof_bound level
    (solution_context theta (RuleTranslationContext.translate_context reduced))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) /\
  uniform proof_bound level
    (solution_context rho (law :: RuleTranslationContext.translate_context reduced))
    B (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal k)) /\
  uniform proof_bound level
    (solution_context residual
      ({| PF.closure_binders := B;
          PF.closure_clause := RuleTranslation.translate_clause
            (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx);
          PF.closure_env := env |} ::
       solution_context theta (RuleTranslationContext.translate_context reduced)))
    B (solution_environment residual (solution_environment theta env))
    (solution_goal residual (solution_goal theta (RuleTranslation.translate_goal k))).
Proof.
  intros B0 root program B ctx env level q n a d k s rho h S
    vs a' d' sigma prepared mid Inv Reach Ctx W Match Model Scoped U Prepare
    QueryCert QueryRep.
  destruct (rule_prepared_query_bounded h B ctx env level q n a d k s S
    vs a' d' sigma prepared rho W Prepare Model U) as [QueryW [_ _]].
  set (rc := DGSched.prepared_rule_continuation B ctx env level q a' d' vs sigma k).
  assert (Enter : DGRS.step (DGRS.RLeaf ctx env level (RF.GRule q n a d k) s)
    DGRS.RTick (DGRS.RRunning (DGRS.RPrepare ctx env level q n a d k s))).
  { apply DGRS.Step_rule_enter. }
  pose proof (matching_well_formed_step _ _ _ Match Enter) as PrepareGood.
  assert (PrepareStep : DGRS.step (DGRS.RPrepare ctx env level q n a d k s)
    DGRS.RTick (DGRS.RRunning
      (DGRS.RRuleProduct (DGRS.RLeaf ctx env level q prepared) rc))).
  { unfold rc, DGSched.prepared_rule_continuation.
    eapply DGRS.Step_prepare_success. exact Prepare. }
  pose proof (matching_well_formed_step _ _ _ PrepareGood PrepareStep) as ProductGood.
  assert (ProductW : DGSI.tree_structural (next_id s)
    (DGRS.RRuleProduct (DGRS.RLeaf ctx env level q prepared) rc)).
  { unfold rc, DGSched.prepared_rule_continuation.
    eapply DGSI.prepare_success_structural; [exact W|lia|exact Prepare]. }
  pose proof (DGCert.finite_certificate_emits _ _ QueryCert) as Emission.
  destruct (DGTrace.emits_reaches _ _ Emission) as [qu [qn [QueryPath QueryStep]]].
  pose proof (DGSched.tree_structural_reaches _ _ _
    (DGSI.leaf_structural_initial _ _ _ _ _ _ QueryW) QueryPath) as QueryStructural.
  destruct (DGSI.structural_step qu (DGRS.RAnswer mid) qn (next_id prepared)
    QueryStructural QueryStep) as [_ [MidW MidBound]].
  pose proof (proj1 (proj2 MidW)) as Smid.
  destruct (DGRS.prepare_state_invariant _ level s S env q n a d vs a' d'
    sigma prepared (proj1 W) Prepare) as [_ [PreparedNext PreparedStore]].
  assert (OldMid : next_id s <= next_id mid) by lia.
  destruct (rule_query_answer_single_factor (next_id s) prepared mid rho Smid
    ltac:(lia) QueryRep) as [residual [ResidualScoped [ResidualModel Factor]]].
  pose proof (rule_query_factor_same_below (next_id s) (store mid) Smid
    rho residual ResidualModel Factor) as Same.
  destruct (DGSched.structural_execution_exists
    (DGRS.RLeaf ctx env level q prepared) (next_id prepared)
    (DGSI.leaf_structural_initial B ctx env level q prepared QueryW))
    as [tr Exec].
  pose proof (DGCert.finite_certificate_answer _ _ _ QueryCert Exec) as Answer.
  destruct (rule_query_answer_uniform B ctx env level q prepared mid tr Smid
    QueryW Exec Answer) as [proof_bound [QueryBound QueryProof]].
  assert (ContinuationMatch : matching_well_formed (DGRS.resume_rule rc mid Smid)).
  { eapply matching_well_formed_rule_product_resume;
      [exact ProductW|exact ProductGood|exact Exec|exact Answer]. }
  pose proof (proj1 (DGSched.rule_product_fair_ready_of_structural
    _ _ _ ProductW qu QueryPath mid qn QueryStep Smid)) as ContinuationReady.
  pose proof (ContinuationReady _ (DGRS.Reaches_refl _)) as ContinuationW.
  change (DGRS.leaf_wf
    ({| RF.closure_binders := B;
        RF.closure_clause :=
          RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
        RF.closure_env := env |} :: ctx) env level k mid) in ContinuationW.
  change (matching_well_formed (DGRS.RLeaf
    ({| RF.closure_binders := B;
        RF.closure_clause :=
          RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
        RF.closure_env := env |} :: ctx) env level k mid)) in ContinuationMatch.
  pose proof ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U) as Source.
  pose proof (uniform_and_observation _ _ _ _ _ _ Source) as Both.
  simpl in Both. destruct Both as [_ Implication].
  pose proof (uniform_implies_observation _ _ _ _ _ _ Implication) as Law.
  simpl in Law.
  assert (LawRaised : uniform proof_bound level
    (solution_context rho
      ({| PF.closure_binders := B;
          PF.closure_clause := RuleTranslation.law n
            (RuleTranslation.translate_goal a) (RuleTranslation.translate_clause d);
          PF.closure_env := env |} ::
       RuleTranslationContext.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal k))).
  { eapply (proj1 lifting_uniform_bound_mutual); [exact Law|].
    lia. }
  pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends
    _ ctx env level q prepared qu mid qn QueryPath QueryStep) as ExtPrepared.
  assert (ExtInitial : lookup_extends (store s) (store mid)).
  { rewrite <- PreparedStore. exact ExtPrepared. }
  assert (InitialScoped : scoped_instance (normal_substitution (store s) S)).
  { apply SubstitutionNormal.normal_substitution_scoped.
    exact (proj2 (proj2 (proj1 W))). }
  assert (MidScoped : scoped_instance (normal_substitution (store mid) Smid)).
  { apply SubstitutionNormal.normal_substitution_scoped.
    exact (proj2 (proj2 MidW)). }
  pose proof (canonical_query_compatible (next_id s) s mid S Smid ExtInitial)
    as InitialFactor.
  pose proof (symbolic_prepare_prepare _ level s S env q n a d vs a' d'
    sigma prepared Prepare) as SymbolicPrepare.
  pose proof (Inv _ q n a d k ctx env (next_id s) level Reach Ctx
    (proj1 (proj2 W)) (proj1 (proj2 (proj2 W))) (proj2 (proj2 (proj2 W))))
    as OriginalLocal.
  pose proof (OriginalLocal (normal_substitution (store s) S) vs a' d' sigma
    InitialScoped SymbolicPrepare proof_bound rho
    (normal_substitution (store mid) Smid) residual Scoped MidScoped
    ResidualScoped InitialFactor Factor QueryProof LawRaised) as DerivedUniform.
  set (dc := {| RF.closure_binders := B;
    RF.closure_clause :=
      RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
    RF.closure_env := env |}).
  assert (KWF : PF.goal_wf (next_id s) level (RuleTranslation.translate_goal k)).
  { apply (proj2 (proj1 RuleTranslation.translate_wf _ k _ _)).
    destruct W as [State [CW [EW [QW [AW [DW KW]]]]]]. exact KW. }
  assert (ActualUniform : uniform proof_bound level
    (solution_context residual (RuleTranslationContext.translate_context (dc :: ctx)))
    B (solution_environment residual env)
    (solution_goal residual (RuleTranslation.translate_goal k))).
  { unfold dc. cbn [RuleTranslationContext.translate_context
      RuleTranslationContext.translate_closure].
    rewrite <- (SG.symbolic_derived_derive_ctx _ mid Smid env q a' d' vs sigma ctx).
    eapply symbolic_continuation_absorb_store with
      (old := next_id s) (st := store mid) (S := Smid).
    - apply RuleTranslationContext.translate_context_wf. exact (proj1 (proj2 W)).
    - exact (proj1 (proj2 (proj2 W))).
    - exact KWF.
    - exact ResidualModel.
    - exact DerivedUniform. }
  change (uniform proof_bound level
    (solution_closure residual (RuleTranslationContext.translate_closure dc) ::
      solution_context residual (RuleTranslationContext.translate_context ctx))
    B (solution_environment residual env)
    (solution_goal residual (RuleTranslation.translate_goal k))) in ActualUniform.
  destruct (derived_context_has_demand proof_bound level
    (solution_closure residual (RuleTranslationContext.translate_closure dc))
    (solution_context residual (RuleTranslationContext.translate_context ctx))
    B (solution_environment residual env)
    (solution_goal residual (RuleTranslation.translate_goal k)) ActualUniform)
    as [count Annotation].
  destruct (dependency_extract_and_guard B0 root program B mid Smid env
    q n a d k a' d' vs sigma ctx (next_id s) level proof_bound rho
    Inv Reach Ctx (proj1 (proj2 W)) (proj1 (proj2 (proj2 W)))
    (proj2 (proj2 (proj2 W))) QueryProof LawRaised)
    as [uq [uk [tagged [guard Extract]]]].
  cbn zeta in Extract.
  destruct Extract as [OriginQ [OriginK [Erase [Exact [GuardLength
    [Local [Derived [ReducedQ ReducedK]]]]]]]].
  pose proof (Local (normal_substitution (store s) S) vs a' d' sigma
    InitialScoped SymbolicPrepare proof_bound rho
    (normal_substitution (store mid) Smid) residual Scoped MidScoped
    ResidualScoped InitialFactor Factor ReducedQ ReducedK) as ReducedContinuation.
  cbn zeta in ReducedContinuation.
  rewrite SG.symbolic_derived_derive_ctx in ReducedContinuation.
  rewrite <- Derived in ReducedContinuation.
  exists Smid, residual, proof_bound, count, uq, uk, tagged, guard.
  cbn zeta. repeat first [assumption|split].
Qed.
(** Строгий лексикографический порядок на двух натуральных компонентах. *)
Definition dependency_pair_lex_lt (child parent : nat * nat) : Prop :=
  fst child < fst parent \/
  (fst child = fst parent /\ snd child < snd parent).
(** Цепочка конъюнкций истины в полном Rule-синтаксисе. *)
Fixpoint dependency_truth_spine {B} (depth : nat) : RF.goal B :=
  match depth with
  | 0 => RF.GTrue
  | S rest => RF.GAnd RF.GTrue (dependency_truth_spine rest)
  end.

(** Её структурный чистый образ. *)
Fixpoint dependency_pure_truth_spine {B} (depth : nat) : PF.goal B :=
  match depth with
  | 0 => PF.GTrue
  | S rest => PF.GAnd PF.GTrue (dependency_pure_truth_spine rest)
  end.

(** Перевод сохраняет глубину каждого выбранного конъюнкта. *)
Lemma dependency_truth_spine_translation : forall B depth,
  RuleTranslation.translate_goal (@dependency_truth_spine B depth) =
  dependency_pure_truth_spine depth.
Proof.
  intros B depth. induction depth; simpl; auto. now rewrite IHdepth.
Qed.

(** Цепочка выводима после любых двух подстановок, в произвольном
    контексте и на любой границе. *)
Lemma dependency_truth_spine_uniform :
  forall depth B bound level ctx (env : environment B) theta residual,
  uniform bound level ctx B env
    (solution_goal residual
      (solution_goal theta (RuleTranslation.translate_goal
        (@dependency_truth_spine B depth)))).
Proof.
  induction depth as [|depth IH]; intros; simpl.
  - constructor.
  - apply U_and; [constructor|]. apply IH.
Qed.

(** Любой вывод цепочки имеет высоту не менее её глубины, независимо
    от контекста и способа выбора остальных программных формул. *)
Lemma dependency_truth_spine_height_lower :
  forall depth height bound level ctx B (env : environment B),
  height < depth ->
  ~ bounded_uniform height bound level ctx B env (dependency_pure_truth_spine depth).
Proof.
  induction depth as [|depth IH]; intros height bound level ctx B env Lt U;
    [lia|].
  destruct height as [|height].
  - exact (bounded_uniform_zero_observation _ _ _ _ _ _ _ U eq_refl).
  - pose proof (bounded_uniform_and_observation _ _ _ _ _ _ _ U) as Both.
    simpl in Both. destruct (Both height eq_refl) as [_ Tail].
    exact (IH height bound level ctx B env ltac:(lia) Tail).
Qed.
(** Левая цепочка имеет вывод ровно на своей структурной высоте. *)
Lemma dependency_truth_spine_height : forall depth B bound level ctx
    (env : environment B),
  bounded_uniform depth bound level ctx B env (dependency_pure_truth_spine depth).
Proof.
  induction depth as [|depth IH]; intros; simpl.
  - constructor.
  - apply BU_and; [constructor|]. apply IH.
Qed.
