From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Positions.HMPositionsIndexed HM.Lexical.HMLexicalTelescope
  HM.Positions.HMPositionsFamily HM.Lexical.HMLexicalStack
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Сохранённая среда в индексированных фазах HM

    Условия чтения параметризованы подстановкой. Для открытой среды
    [HMInvariantTargetNames] применяет их к целевому решению и к оценкам,
    совпадающим с ним ниже границы позиции. *)

(** Для типизации требуется весь активный стек имён. Поиск индекса может
    рекурсивно рассматривать любой суффикс этого стека. Остальные атомы
    не накладывают условия на упаковку своих аргументов. *)
Definition hm_saved_target (names : list variable)
    (alpha : variable -> runtime_term) (p : nat) (target : runtime_term) : Prop :=
  (p = hm_typeof ->
    exists value typ,
      instance alpha target = args3 value (hm_names names) typ) /\
  (p = hm_lookup ->
    exists prefix suffix index name,
      names = prefix ++ suffix /\
      instance alpha target = args3 index (hm_names suffix) name).

(** Ожидающее eigen-имя вводится [forall], но добавляется к активной
    среде только при последующей локальной импликации или продолжении
    правила. Посылка [rule] использует прежний стек. *)
Fixpoint hm_saved_goal {B} (names : list variable) (pending : option variable)
    (env : environment B) (alpha : variable -> runtime_term)
    (g : RF.goal B) : Prop :=
  (match g in RF.goal C return environment C -> Prop with
  | RF.GAtom p target => fun e =>
      hm_saved_target names alpha p (instantiate e target)
  | RF.GAnd a b | RF.GOr a b => fun e =>
      hm_saved_goal names pending e alpha a /\
      hm_saved_goal names pending e alpha b
  | RF.GExists a => fun e =>
      forall w, hm_saved_goal names pending (extend_environment w e) alpha a
  | RF.GForall a => fun e =>
      forall key, hm_saved_goal names (Some key)
        (extend_environment (EVar key) e) alpha a
  | RF.GImplies d k => fun e =>
      exists key b typ, pending = Some key /\
        d = binding_fact (BVar b) typ /\ e b = EVar key /\
        hm_saved_goal (key :: names) None e alpha k
  | RF.GRule q n a d k => fun e =>
      exists key b typ, pending = Some key /\
        d = binding_fact (BVar (hm_telescope_outer n b)) typ /\
        e b = EVar key /\ hm_saved_goal names None e alpha q /\
        hm_saved_goal (key :: names) None e alpha k
  | _ => fun _ => True
  end) env.

(** Обратная фаза хранит сырой аргумент вызова. Для несовместимой
    клаузы никаких требований к её телу не возникает: тело проверяется
    только при совпавшем предикате и фактическом символическом MGU. *)
Fixpoint hm_saved_back {B} (names : list variable) old level
    (env : environment B) (alpha : variable -> runtime_term)
    (d : RF.clause B) (p : nat) (target : runtime_term) : Prop :=
  (match d in RF.clause C return environment C -> Prop with
  | RF.DAtom _ _ => fun _ => True
  | RF.DImplies g head_p head => fun e =>
      p = head_p -> forall new mu,
      symbolic_pair_mgu old new alpha (instantiate e head) target mu ->
      hm_saved_goal names None e mu g
  | RF.DForall body => fun e =>
      hm_saved_back names (S old) level
        (extend_environment (LVar (old, level)) e) alpha body p target
  | RF.DAnd a b => fun e =>
      hm_saved_back names old level e alpha a p target /\
      hm_saved_back names old level e alpha b p target
  end) env.

(** Прямой и обратный фокусы разделяют один список ключей с историей
    стека; в обратном фокусе целевой runtime-терм не инстанцируется вновь. *)
Definition hm_saved_focus (names : list variable)
    (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ _ env _ _ alpha _ g =>
      exists pending, hm_saved_goal names pending env alpha g
  | Guided_indexed_back _ _ env old level alpha _ d pred target =>
      hm_saved_target names alpha pred target /\
      hm_saved_back names old level env alpha d pred target
  end.

(** Совместное обязательство использует один и тот же свидетель [names]
    для исходной истории стека и для активной лексической среды. *)
Definition hm_saved_origin (p : guided_indexed_position) : Prop :=
  exists names locals,
    hm_family_position_context p = locals ++ hm_context /\
    hm_family_origin_stack names locals /\
    hm_saved_focus names p.

(** Поглощение сохраняет оба наблюдения атома: полный список типизации
    и суффикс списка при поиске индекса. *)
Lemma hm_saved_target_absorption :
    forall names alpha mu p target,
    symbolic_satisfies alpha mu ->
    hm_saved_target names alpha p target ->
    hm_saved_target names mu p target.
Proof.
  intros names alpha mu p target Abs [TypeCase Lookup]. split.
  - intros P. destruct (TypeCase P) as [value [typ Equal]].
    exists (instance mu value), (instance mu typ).
    rewrite <- (symbolic_satisfies_instance alpha mu Abs target), Equal.
    cbn [instance args3]. now rewrite hm_names_instance.
  - intros P. destruct (Lookup P) as [prefix [suffix [index [name [E Equal]]]]].
    exists prefix, suffix, (instance mu index), (instance mu name).
    split; [exact E|].
    rewrite <- (symbolic_satisfies_instance alpha mu Abs target), Equal.
    cbn [instance args3]. now rewrite hm_names_instance.
Qed.

(** Все синтаксические фазы сохранённой среды устойчивы относительно
    глобального поглощения входной оценки. *)
Lemma hm_saved_goal_absorption :
    forall B (g : RF.goal B) names pending (env : environment B) alpha mu,
    symbolic_satisfies alpha mu ->
    hm_saved_goal names pending env alpha g ->
    hm_saved_goal names pending env mu g.
Proof.
  intros B g. induction g; intros names pending env alpha mu Abs Goal;
    cbn [hm_saved_goal] in *; auto.
  - eapply hm_saved_target_absorption; eauto.
  - destruct Goal. split; eauto.
  - destruct Goal. split; eauto.
  - intros w. eapply IHg; eauto.
  - intros key. eapply IHg; eauto.
  - destruct Goal as [key [b [typ [Pending [Shape [Key Body]]]]]].
    exists key, b, typ. repeat split; auto. eapply IHg; eauto.
  - destruct Goal as [key [b [typ [Pending [Shape [Key [Query Body]]]]]]].
    exists key, b, typ. repeat split; auto; eauto.
Qed.

(** Фактное дерево не содержит тела, поэтому пригодно как произвольный
    обратный фокус независимо от предиката вызова и целевого аргумента. *)
Lemma hm_saved_fact_back :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d ->
    forall names old level env alpha pred target,
      hm_saved_back names old level env alpha d pred target.
Proof.
  intros B d. induction d; intros b Fact names old level env alpha pred target;
    cbn [hm_binder_fact_tree hm_saved_back] in *; auto.
  - contradiction.
  - eapply IHd; eauto.
  - destruct Fact. split; eauto.
Qed.

(** Во внешней схеме после специализации кванторов нет цели. *)
Lemma hm_saved_supplied_back :
    forall B (d : RF.clause B) key,
    hm_supplied_binding key d ->
    forall names old level env alpha pred target,
      hm_saved_back names old level env alpha d pred target.
Proof.
  intros B d. induction d; intros key Shape names old level env alpha pred
    target; cbn [hm_supplied_binding hm_saved_back] in *;
    try contradiction; eauto.
Qed.

(** Любая локальная клауза сырого стека имеет фактную схему с собственным
    ключом; статический хвост здесь не рассматривается. *)
Lemma hm_saved_raw_member_fact :
    forall names locals, hm_family_raw_fact_stack names locals ->
    forall c, In c locals ->
    (exists b, hm_binder_fact_tree b (RF.closure_clause c)) \/
    (exists key, hm_supplied_binding key (RF.closure_clause c)).
Proof.
  intros names locals Stack. induction Stack; intros selected Member.
  - contradiction.
  - simpl in Member. destruct Member as [Equal|Member].
    + subst selected. simpl. now left; exists b.
    + now apply IHStack.
  - simpl in Member. destruct Member as [<-|Member].
    + now right; exists key.
    + now apply IHStack.
Qed.

(** Типовой вызов, выбранный из сохранённого стека, передаёт список имён
    в вывод MGU независимо от выражения и искомого типа. *)
Lemma hm_saved_mgu_type_names :
    forall B (env : environment B) (value ns typ : term B)
      old new alpha mu target names,
    hm_saved_target names alpha hm_typeof target ->
    symbolic_pair_mgu old new alpha
      (instantiate env (args3 value ns typ)) target mu ->
    instance mu (instantiate env ns) = hm_names names.
Proof.
  intros B env value ns typ old new alpha mu target names [TypeCase _] MGU.
  destruct (TypeCase eq_refl) as [F [T Input]].
  eapply hm_family_mgu_saved_from_input; eauto.
Qed.

(** Статическая клауза применения наследует сохранённое окружение из
    вызывающей головы в обе рекурсивные посылки. *)
Lemma hm_saved_type_app_back :
    forall names old level alpha pred target,
    hm_saved_target names alpha pred target ->
    hm_saved_back names old level closed_environment alpha type_app pred target.
Proof.
  intros names old level alpha pred target Target.
  cbn [type_app hm_saved_back].
  intros P new mu MGU. subst pred.
  pose proof (hm_saved_mgu_type_names _ _ _ _ _ _ _ _ _ _ _ Target MGU) as Ns.
  cbn [v1 instantiate extend_environment instance] in Ns.
  cbn [hm_saved_goal]. intros w. split;
    cbn [typeof hm_saved_goal hm_saved_target instantiate args3 instance];
    split; intros Eq; try (unfold hm_lookup, hm_typeof in Eq; discriminate);
    eexists; eexists;
    cbn [v0 v1 v2 v3 v4 instantiate extend_environment instance];
    rewrite Ns; reflexivity.
Qed.

(** Клауза пары передаёт прежний список имён обеим компонентам. *)
Lemma hm_saved_type_pair_back :
    forall names old level alpha pred target,
    hm_saved_target names alpha pred target ->
    hm_saved_back names old level closed_environment alpha type_pair pred target.
Proof.
  intros names old level alpha pred target Target.
  cbn [type_pair hm_saved_back].
  intros P new mu MGU. subst pred.
  pose proof (hm_saved_mgu_type_names _ _ _ _ _ _ _ _ _ _ _ Target MGU) as Ns.
  cbn [v1 instantiate extend_environment instance] in Ns.
  cbn [hm_saved_goal]. intros w1 w2. split; [exact I|]. split;
    cbn [typeof hm_saved_goal hm_saved_target instantiate args3 instance];
    split; intros Eq; try (unfold hm_lookup, hm_typeof in Eq; discriminate);
    eexists; eexists;
    cbn [v0 v1 v2 v3 v4 v5 instantiate extend_environment instance];
    rewrite Ns; reflexivity.
Qed.

(** Тело λ сначала вводит жёсткое имя, затем расширяет им сохранённый
    список только при локальной импликации. *)
Lemma hm_saved_type_lam_back :
    forall names old level alpha pred target,
    hm_saved_target names alpha pred target ->
    hm_saved_back names old level closed_environment alpha type_lam pred target.
Proof.
  intros names old level alpha pred target Target.
  cbn [type_lam hm_saved_back].
  intros P new mu MGU. subst pred.
  pose proof (hm_saved_mgu_type_names _ _ _ _ _ _ _ _ _ _ _ Target MGU) as Ns.
  cbn [v1 instantiate extend_environment instance] in Ns.
  cbn [hm_saved_goal]. intros w1 w2. split; [exact I|].
  intros key. exists key, None, v2. repeat split; try reflexivity.
  cbn [typeof hm_saved_goal hm_saved_target].
  - intros _. eexists. eexists.
    cbn [args3 hcons v0 v1 v2 v3 v4 v5 instantiate extend_environment instance].
    rewrite Ns. reflexivity.
  - intros Eq. unfold hm_lookup, hm_typeof in Eq. discriminate.
Qed.

(** Посылка [let] сохраняет старую среду, а продолжение добавляет
    eigen-ключ перед этой средой. *)
Lemma hm_saved_type_let_back :
    forall names old level alpha pred target,
    hm_saved_target names alpha pred target ->
    hm_saved_back names old level closed_environment alpha type_let pred target.
Proof.
  intros names old level alpha pred target Target.
  cbn [type_let hm_saved_back].
  intros P new mu MGU. subst pred.
  pose proof (hm_saved_mgu_type_names _ _ _ _ _ _ _ _ _ _ _ Target MGU) as Ns.
  cbn [v1 instantiate extend_environment instance] in Ns.
  cbn [hm_saved_goal]. intros key w.
  exists key, (Some None), v0. repeat split; try reflexivity;
    cbn [typeof hm_saved_goal hm_saved_target];
    try (intros Eq; unfold hm_lookup, hm_typeof in Eq; discriminate);
    intros _; eexists; eexists;
    cbn [args3 hcons v0 v1 v2 v3 v4 v5 v6
      instantiate extend_environment instance];
    rewrite Ns; reflexivity.
Qed.

(** Переменная ищется в полном текущем списке; отдельный атом [binding]
    не требует собственного аргумента среды. *)
Lemma hm_saved_type_var_back :
    forall names old level alpha pred target,
    hm_saved_target names alpha pred target ->
    hm_saved_back names old level closed_environment alpha type_var pred target.
Proof.
  intros names old level alpha pred target Target.
  cbn [type_var hm_saved_back].
  intros P new mu MGU. subst pred.
  pose proof (hm_saved_mgu_type_names _ _ _ _ _ _ _ _ _ _ _ Target MGU) as Ns.
  cbn [v1 instantiate extend_environment instance] in Ns.
  cbn [hm_saved_goal]. intros w. split.
  - cbn [lookup hm_saved_goal hm_saved_target]. split.
    + intros Eq. unfold hm_lookup, hm_typeof in Eq. discriminate.
    + intros _. exists [], names. eexists. eexists. split; [reflexivity|].
      cbn [args3 v0 v1 v2 v3 instantiate extend_environment instance].
      rewrite Ns. reflexivity.
  - cbn [binding hm_saved_goal hm_saved_target]. split;
      intros Eq; unfold hm_binding, hm_lookup, hm_typeof in Eq; discriminate.
Qed.

(** Рекурсивный поиск снимает ровно одну голову с сохранённого суффикса. *)
Lemma hm_saved_lookup_succ_back :
    forall names old level alpha pred target,
    hm_saved_target names alpha pred target ->
    hm_saved_back names old level closed_environment alpha lookup_succ pred target.
Proof.
  intros names old level alpha pred target Target.
  cbn [lookup_succ hm_saved_back].
  intros P new mu MGU. subst pred.
  assert (Abs : symbolic_satisfies alpha mu).
  { unfold symbolic_pair_mgu in MGU. tauto. }
  pose proof (hm_saved_target_absorption names alpha mu hm_lookup target Abs Target)
    as [_ Lookup].
  destruct (Lookup eq_refl) as [prefix [suffix [index [name [Names Result]]]]].
  unfold symbolic_pair_mgu in MGU.
  destruct MGU as [_ [_ [_ [Head _]]]].
  rewrite Result in Head.
  cbn [args3 hsucc hcons v0 v1 v2 v3 instantiate extend_environment instance]
    in Head.
  destruct suffix as [|key tail].
  - cbn [hm_names hnil] in Head. discriminate.
  - cbn [hm_names hcons args3] in Head.
    unfold args3, hcons in Head.
    assert (Rest : mu (S (S old), level) = hm_names tail) by congruence.
    cbn [hm_saved_goal lookup hm_saved_target].
    split.
    + intros Eq. unfold hm_lookup, hm_typeof in Eq. discriminate.
    + intros _. exists (prefix ++ [key]), tail. eexists. eexists. split.
      * rewrite Names. now rewrite <- app_assoc.
      * cbn [args3 v0 v1 v2 v3 instantiate extend_environment instance].
        rewrite Rest. reflexivity.
Qed.

(** Условный контракт обратного фокуса выполняется для каждой клаузы
    исходной программы, включая несовпадающие с вызовом головы. *)
Lemma hm_saved_program_back :
    forall d names old level alpha pred target,
    In d hm_program ->
    hm_saved_target names alpha pred target ->
    hm_saved_back names old level closed_environment alpha d pred target.
Proof.
  intros d names old level alpha pred target Program Target.
  unfold hm_program in Program. simpl in Program.
  destruct Program as [E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]; subst d.
  - cbn [lookup_zero hm_saved_back]. exact I.
  - now apply hm_saved_lookup_succ_back.
  - cbn [type_int hm_saved_back]. exact I.
  - cbn [type_bool hm_saved_back]. exact I.
  - now apply hm_saved_type_var_back.
  - now apply hm_saved_type_lam_back.
  - now apply hm_saved_type_app_back.
  - now apply hm_saved_type_pair_back.
  - now apply hm_saved_type_let_back.
Qed.

(** Поднятие внешнего имени через телескоп инъективно. *)
Lemma hm_saved_telescope_outer_injective :
    forall n B (b c : B),
    hm_telescope_outer n b = hm_telescope_outer n c -> b = c.
Proof.
  induction n as [|n IH]; intros B b c Equal; simpl in Equal.
  - exact Equal.
  - inversion Equal. now apply IH.
Qed.

(** Начальный HM-запрос использует пустую среду и пустой стек. *)
Lemma hm_saved_origin_root :
    forall e t old level alpha rho,
    hm_saved_origin
      (Guided_indexed_goal Empty_set hm_context closed_environment old level
        alpha rho (hm_query e t)).
Proof.
  intros e t old level alpha rho.
  exists [], []. split; [reflexivity|].
  split; [constructor|].
  exists None. cbn [hm_query typeof hm_saved_goal hm_saved_target
    instantiate args3 hm_names hnil instance].
  split.
  - intros _. eexists. eexists. reflexivity.
  - intros E. unfold hm_lookup, hm_typeof in E. discriminate.
Qed.

(** Чтение в каноническом входе сохраняется, если оно уже выполнено
    в корне и на пути поддерживается свежесть кадров. В частности,
    переход к запросу [rule] не меняет [alpha], даже когда меняет цель.
    Для сырой среды, читаемой только при [rho], нужен отдельный
    результат о целевом чтении. *)
Theorem hm_saved_origin_path :
    forall root, hm_family_input_canonical root ->
    hm_saved_origin root ->
    (forall p, hm_indexed_reachable root p -> hm_family_position_fresh p) ->
    forall p, hm_indexed_reachable root p -> hm_saved_origin p.
Proof.
  intros root Canon Root FreshPath p Reach. induction Reach.
  - exact Root.
  - destruct H.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_focus hm_saved_goal] in Goal |- *.
      destruct Goal as [Left Right].
      exists names, locals. repeat split; auto. now exists pending.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_focus hm_saved_goal] in Goal |- *.
      destruct Goal as [Left Right].
      pose proof (hm_family_path_input_canonical root Canon _ Reach) as Input.
      cbn [hm_family_input_canonical] in Input.
      exists names, locals. split; [exact Context|].
      split; [exact Origin|]. exists pending.
      eapply hm_saved_goal_absorption; [|exact Right].
      eapply hm_family_refinement_absorbs_input; eauto.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_focus hm_saved_goal] in Goal |- *.
      destruct Goal as [Left Right].
      exists names, locals. repeat split; auto. now exists pending.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_focus hm_saved_goal] in Goal |- *.
      destruct Goal as [Left Right].
      exists names, locals. repeat split; auto. now exists pending.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_focus hm_saved_goal] in Goal |- *.
      exists names, locals. repeat split; auto. exists pending. apply Goal.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_focus hm_saved_goal] in Goal |- *.
      exists names, locals. repeat split; auto.
      exists (Some (old, S l)). apply Goal.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_goal] in Goal.
      destruct Goal as [key [b [typ [Pending [Shape [Key Body]]]]]].
      pose proof (FreshPath _ Reach) as Fresh.
      cbn [hm_family_position_fresh hm_family_goal_fresh] in Fresh.
      destruct Fresh as [_ [[b' [typ' [key' [Shape' [Key' Fresh]]]]] _]].
      rewrite Shape in Shape'. unfold binding_fact in Shape'.
      assert (b = b') by congruence. subst b'.
      rewrite Key in Key'. inversion Key'; subst key'.
      assert (NotIn : ~ In key names).
      { eapply (hm_family_context_fresh_raw_stack names locals ctx key);
          [exact (hm_family_origin_is_raw names locals Origin)|exact Context|exact Fresh]. }
      subst d. cbn [hm_family_position_context] in Context.
      exists (key :: names),
        ({| RF.closure_binders := B;
            RF.closure_clause := binding_fact (BVar b) typ;
            RF.closure_env := env |} :: locals).
      split; [cbn; now rewrite Context|].
      split; [now apply hm_family_origin_lambda|].
      cbn [hm_saved_focus]. now exists None.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_goal] in Goal.
      cbn [hm_family_position_context] in Context.
      rewrite Context in H. apply in_app_or in H. destruct H as [Local|Static].
      * exists names, locals. split; [exact Context|]. split; [exact Origin|].
        cbn [hm_saved_focus]. split; [exact Goal|].
        pose proof (hm_family_origin_is_raw names locals Origin) as Raw.
        destruct (hm_saved_raw_member_fact names locals Raw _ Local)
          as [[b Fact]|[key Scheme]].
        -- eapply hm_saved_fact_back. exact Fact.
        -- eapply hm_saved_supplied_back. exact Scheme.
      * unfold hm_context in Static.
        apply in_map_iff in Static.
        destruct Static as [program_clause [Equal Program]].
        exists names, locals. split; [exact Context|]. split; [exact Origin|].
        cbn [hm_saved_focus]. split; [exact Goal|].
        change (hm_saved_back names old l
          (RF.closure_env {| RF.closure_binders := C;
            RF.closure_clause := d; RF.closure_env := ce |}) alpha
          (RF.closure_clause {| RF.closure_binders := C;
            RF.closure_clause := d; RF.closure_env := ce |})
          p (instantiate env t)).
        rewrite <- Equal. simpl.
        apply hm_saved_program_back; assumption.
    + destruct IHReach as [names [locals [Context [Origin [Target Back]]]]].
      cbn [hm_saved_focus hm_saved_back] in Back |- *.
      exists names, locals. split; [exact Context|].
      split; [exact Origin|]. exists None.
      eapply Back; eauto.
    + destruct IHReach as [names [locals [Context [Origin [Target Back]]]]].
      cbn [hm_saved_focus hm_saved_back] in Back |- *.
      exists names, locals. split; [exact Context|].
      split; [exact Origin|]. split; [exact Target|exact (proj1 Back)].
    + destruct IHReach as [names [locals [Context [Origin [Target Back]]]]].
      cbn [hm_saved_focus hm_saved_back] in Back |- *.
      exists names, locals. split; [exact Context|].
      split; [exact Origin|]. split; [exact Target|exact (proj2 Back)].
    + destruct IHReach as [names [locals [Context [Origin [Target Back]]]]].
      cbn [hm_saved_focus hm_saved_back] in Back |- *.
      exists names, locals. split; [exact Context|].
      split; [exact Origin|]. split; assumption.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_focus hm_saved_goal] in Goal |- *.
      destruct Goal as [key [b [typ [Pending [Shape [Key [Query Continue]]]]]]].
      exists names, locals. repeat split; auto. now exists None.
    + destruct IHReach as [names [locals [Context [Origin [pending Goal]]]]].
      cbn [hm_saved_goal] in Goal.
      destruct Goal as [key [b [typ [Pending [Shape [Key [Query Body]]]]]]].
      pose proof (FreshPath _ Reach) as Fresh.
      cbn [hm_family_position_fresh hm_family_goal_fresh] in Fresh.
      destruct Fresh as
        [_ [_ [_ [b' [typ' [key' [Shape' [Key' Fresh]]]]]]]].
      rewrite Shape in Shape'. unfold binding_fact in Shape'.
      assert (Outer : hm_telescope_outer n b = hm_telescope_outer n b')
        by congruence.
      apply hm_saved_telescope_outer_injective in Outer. subst b'.
      rewrite Key in Key'. inversion Key'; subst key'.
      assert (NotIn : ~ In key names).
      { eapply (hm_family_context_fresh_raw_stack names locals ctx key);
          [exact (hm_family_origin_is_raw names locals Origin)|exact Context|exact Fresh]. }
      subst d.
      destruct (hm_prepare_open_binding B env old l alpha q n a b typ
        vs a' d' matching H0) as [opened Prepared].
      subst d'. cbn [hm_family_position_context] in Context.
      exists (key :: names),
        ({| RF.closure_binders := B;
            RF.closure_clause := RulePreparationSymbolicGeneralization.symbolic_derived
              mu (fun x => StoreImpl.lookup x matching) env q a'
              (binding_fact (BVar b) opened) vs ctx;
            RF.closure_env := env |} :: locals).
      split; [cbn; now rewrite Context|].
      split.
      * rewrite Context. eapply hm_family_origin_let; eauto.
        apply hm_binding_fact_is_binder_tree.
      * cbn [hm_saved_focus]. exists None.
        eapply hm_saved_goal_absorption; [|exact Body].
        eapply hm_family_refinement_absorbs_input; eauto.
Qed.

(** Пустой исходный стек — частный случай сохранения среды по пути. *)
Theorem hm_saved_origin_reachable :
    forall e t old level alpha rho,
    symbolic_canonical_shape old alpha ->
    forall p, hm_indexed_family e t old level alpha rho p ->
      hm_saved_origin p.
Proof.
  intros e t old level alpha rho Canon p Reach.
  eapply hm_saved_origin_path with
    (root := Guided_indexed_goal Empty_set hm_context closed_environment
      old level alpha rho (hm_query e t)); [exact Canon| | |exact Reach].
  - apply hm_saved_origin_root.
  - apply hm_family_reachable_position_fresh.
Qed.

(** В каждом достижимом атоме типизации список имён в каноническом входе
    совпадает со списком ключей фактического упорядоченного стека.
    Утверждение также предоставляет этот стек после произвольной оценки. *)
Corollary hm_saved_reachable_typeof_layout :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho (arg : term B) beta,
    symbolic_canonical_shape root_old root_alpha ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GAtom hm_typeof arg)) ->
    exists names locals value typ,
      ctx = locals ++ hm_context /\
      hm_family_origin_stack names locals /\
      instance alpha (instantiate env arg) = args3 value (hm_names names) typ /\
      hm_lexical_stack_incl names
        (marked_solution_context beta (marked_translate_context locals)) /\
      NoDup names.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho arg beta Canon Reach.
  destruct (hm_saved_origin_reachable e t root_old root_level root_alpha
    root_rho Canon _ Reach) as [names [locals [Context [Origin [pending Focus]]]]].
  cbn [hm_saved_goal hm_saved_target] in Focus.
  destruct Focus as [TypeCase _].
  destruct (TypeCase eq_refl) as [value [typ Equal]].
  exists names, locals, value, typ. repeat split; auto.
  - now apply hm_family_origin_after_solution.
  - now apply hm_family_origin_keys_unique with (locals := locals).
Qed.

(** В позиции правила его запрос использует захваченный список имён
    исходного стека; продолжение использует список с новым ключом впереди.
    Здесь сохранён именно полный контекст вычисления производной, а не
    предполагаемый успешный ответ запроса. *)
Corollary hm_saved_reachable_rule_capture :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k,
    symbolic_canonical_shape root_old root_alpha ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    exists names locals key b typ,
      ctx = locals ++ hm_context /\ hm_family_origin_stack names locals /\
      d = binding_fact (BVar (hm_telescope_outer n b)) typ /\
      env b = EVar key /\
      hm_saved_goal names None env alpha q /\
      hm_saved_goal (key :: names) None env alpha k.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho q n a d k Canon Reach.
  destruct (hm_saved_origin_reachable e t root_old root_level root_alpha
    root_rho Canon _ Reach) as [names [locals [Context [Origin [pending Focus]]]]].
  cbn [hm_saved_goal] in Focus.
  destruct Focus as [key [b [typ [Pending [Shape [Key [Query Continue]]]]]]].
  exists names, locals, key, b, typ. repeat split; auto.
Qed.

(** Когда запрос достижимого [rule] является атомом типизации, его
    фактический saved-аргумент совпадает с ключами захваченного полного
    локального стека до вставки новой схемы. *)
Corollary hm_saved_reachable_rule_typeof_capture :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho (arg : term B)
      n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k,
    symbolic_canonical_shape root_old root_alpha ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho
        (RF.GRule (RF.GAtom hm_typeof arg) n a d k)) ->
    exists names locals key b typ value result,
      ctx = locals ++ hm_context /\ hm_family_origin_stack names locals /\
      d = binding_fact (BVar (hm_telescope_outer n b)) typ /\
      env b = EVar key /\
      instance alpha (instantiate env arg) =
        args3 value (hm_names names) result /\
      hm_saved_goal (key :: names) None env alpha k.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho arg n a d k Canon Reach.
  destruct (hm_saved_reachable_rule_capture e t root_old root_level root_alpha
    root_rho B ctx env old level alpha rho (RF.GAtom hm_typeof arg)
    n a d k Canon Reach)
    as [names [locals [key [b [typ [Context [Origin [Shape [Key [Query Body]]]]]]]]]].
  cbn [hm_saved_goal hm_saved_target] in Query.
  destruct Query as [TypeCase _].
  destruct (TypeCase eq_refl) as [value [result Equal]].
  exists names, locals, key, b, typ, value, result. repeat split; auto.
Qed.
