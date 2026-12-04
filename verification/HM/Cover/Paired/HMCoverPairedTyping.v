From Stdlib Require Import List Arith Lia.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack
  HM.Cover.HMCoverReplacement
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Ранговые шаги парной HM-индукции *)

(** Для сборки парной индукции отдельно рассматриваются реальные шаги
    рангового вывода. Рекурсивные ветви могут приобрести разные высоты,
    но их ранги не возрастают; под квантором дополнительно нужна указанная
    корректность целевого контекста. Эти леммы используют переданные
    индукционные гипотезы и сами не устанавливают общий перенос. *)

(** Две ветви конъюнкции могут получить разные высоты и меньшие ранги;
    синхронизация по максимуму сохраняет точную метку узла. *)
Lemma hm_cover_paired_and_step :
    forall h r n l source target B (env : environment B) tag a b,
    ranked_uniform h r n l source B env (MGAnd tag a b) ->
    (forall hb ra, hb < h ->
      ranked_uniform hb ra n l source B env a ->
      exists ht rt, rt <= ra /\ ranked_uniform ht rt n l target B env a) ->
    (forall hb rb, hb < h ->
      ranked_uniform hb rb n l source B env b ->
      exists ht rt, rt <= rb /\ ranked_uniform ht rt n l target B env b) ->
    exists ht rt, rt <= r /\
      ranked_uniform ht rt n l target B env (MGAnd tag a b).
Proof.
  intros h r n l source target B env tag a b D IHa IHb.
  pose proof (hm_ranked_and_view_valid h r n l source B env (MGAnd tag a b) D)
    as View.
  simpl in View. destruct View as [hb [ra [rb [Height [Rank [A B0]]]]]].
  subst h r.
  destruct (IHa hb ra ltac:(lia) A) as (ha & a' & BoundA & A').
  destruct (IHb hb rb ltac:(lia) B0) as (hb' & b' & BoundB & B').
  exists (S (Nat.max ha hb')), (conjunction_rank tag a' b').
  split; [now apply hm_cover_conjunction_rank_mono|].
  apply RU_and.
  - eapply (proj1 hm_cover_ranked_height_monotone); [exact A'|]. lia.
  - eapply (proj1 hm_cover_ranked_height_monotone); [exact B'|]. lia.
Qed.

(** Перенос открытого атома типизации с изменением высоты и уменьшением
    ранга производится через равенство раскрытых runtime-аргументов. *)
Lemma hm_cover_paired_open_typeof :
    forall h r n l source target B (env : environment B)
      (value ns typ : term B) F names,
    apply_bound_env env value = F -> apply_bound_env env ns = hm_names names ->
    (ranked_uniform h r n l source Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names names) (apply_bound_env env typ))) ->
      exists h' r', r' <= r /\
        ranked_uniform h' r' n l target Empty_set closed_environment
          (MGAtom hm_typeof (args3 F (hm_names names) (apply_bound_env env typ)))) ->
    ranked_uniform h r n l source B env (MGAtom hm_typeof (args3 value ns typ)) ->
    exists h' r', r' <= r /\
      ranked_uniform h' r' n l target B env
        (MGAtom hm_typeof (args3 value ns typ)).
Proof.
  intros h r n l source target B env value ns typ F names V N IH D.
  assert (Eq : apply_bound_env env (args3 value ns typ) =
      apply_bound_env closed_environment
        (args3 F (hm_names names) (apply_bound_env env typ))).
  { unfold args3. simpl. rewrite V, N. now repeat rewrite apply_bound_env_runtime. }
  assert (Closed : ranked_uniform h r n l source Empty_set closed_environment
    (MGAtom hm_typeof (args3 F (hm_names names) (apply_bound_env env typ)))).
  { eapply hm_ranked_atom_instantiate_transport; eauto. }
  destruct (IH Closed) as (height & rank & Bound & Result).
  exists height, rank. split; [exact Bound|].
  eapply hm_ranked_atom_instantiate_transport; [symmetry; exact Eq|exact Result].
Qed.

(** Существующий свидетель остаётся прежним и допустимым в том же мире,
    а результат подвывода может иметь меньший ранг и иную высоту. *)
Lemma hm_cover_paired_exists_step :
    forall h r n l source target B (env : environment B)
      (body : marked_goal (option B)),
    ranked_uniform h r n l source B env (MGExists body) ->
    (forall hb w, hb < h -> runtime_term_wf n l w ->
      ranked_uniform hb r n l source (option B) (extend_environment w env) body ->
      exists ht rt, rt <= r /\
        ranked_uniform ht rt n l target (option B)
          (extend_environment w env) body) ->
    exists ht rt, rt <= r /\ ranked_uniform ht rt n l target B env (MGExists body).
Proof.
  intros h r n l source target B env body D IH.
  pose proof (hm_ranked_exists_view_valid h r n l source B env (MGExists body) D)
    as View.
  simpl in View. destruct View as [hb [w [Height [Witness Body]]]].
  subst h.
  destruct (IH hb w ltac:(lia) Witness Body) as (height & rank & Bound & Result).
  exists (S height), rank. split; [exact Bound|].
  eapply RU_exists; eauto.
Qed.

(** Правило [forall] использует одинаковый eigen-ключ в обоих контекстах.
    Корректность целевого контекста требуется на исходной границе, тогда
    как индукционный шаг работает в действительно расширенном мире. *)
Lemma hm_cover_paired_forall_step :
    forall h r n l source target B (env : environment B)
      (body : marked_goal (option B)),
    ranked_uniform h r n l source B env (MGForall body) ->
    context_wf n l (erase_context target) ->
    (forall hb, hb < h ->
      ranked_uniform hb r (S n) (S l) source (option B)
        (extend_environment (EVar (n, S l)) env) body ->
      exists ht rt, rt <= r /\
        ranked_uniform ht rt (S n) (S l) target (option B)
          (extend_environment (EVar (n, S l)) env) body) ->
    exists ht rt, rt <= r /\ ranked_uniform ht rt n l target B env (MGForall body).
Proof.
  intros h r n l source target B env body D TargetWF IH.
  pose proof (hm_ranked_forall_view_valid h r n l source B env (MGForall body) D)
    as View.
  cbn [hm_ranked_forall_view] in View.
  destruct View as [SourceWF [EnvWF [GoalWF [hb [Height Body]]]]].
  subst h. destruct (IH hb ltac:(lia) Body) as (height & rank & Bound & Result).
  exists (S height), rank. split; [exact Bound|].
  apply RU_forall; assumption.
Qed.

(** Под импликацией добавляется буквально одно и то же замыкание. Его
    HM-форма и корректность устанавливаются отдельным индукционным случаем. *)
Lemma hm_cover_paired_implies_step :
    forall h r n l source target B (env : environment B)
      (c : marked_clause B) g,
    ranked_uniform h r n l source B env (MGImplies c g) ->
    (forall hb, hb < h ->
      ranked_uniform hb r n l
        ({| marked_binders := B; marked_body := c; marked_env := env |} :: source)
        B env g ->
      exists ht rt, rt <= r /\
        ranked_uniform ht rt n l
          ({| marked_binders := B; marked_body := c; marked_env := env |} :: target)
          B env g) ->
    exists ht rt, rt <= r /\ ranked_uniform ht rt n l target B env (MGImplies c g).
Proof.
  intros h r n l source target B env c g D IH.
  pose proof (ranked_implies_view_valid h r n l source B env (MGImplies c g) D)
    as View.
  simpl in View. destruct View as [hb [Height Body]]. subst h.
  destruct (IH hb ltac:(lia) Body) as (height & rank & Bound & Result).
  exists (S height), rank. split; [exact Bound|]. now apply RU_implies.
Qed.

(** Случай открытой посылки HM-применения: оба подвыражения переносятся
    независимо, затем их высоты и ранги согласуются по максимуму. *)
Theorem hm_cover_paired_application_body :
    forall h r n l source target saved B (env : environment B)
      fn arg ns result F X,
    hm_ground_expression F -> hm_ground_expression X ->
    env fn = F -> env arg = X -> env ns = hm_names saved ->
    (forall value, hm_ground_expression value -> forall w k rank, k < h ->
      ranked_uniform k rank n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names saved) w)) ->
      exists k' rank', rank' <= rank /\
        ranked_uniform k' rank' n l target Empty_set closed_environment
          (MGAtom hm_typeof (args3 value (hm_names saved) w))) ->
    ranked_uniform h r n l source B env
      (hm_open_application_body fn arg ns result) ->
    exists h' r', r' <= r /\
      ranked_uniform h' r' n l target B env
        (hm_open_application_body fn arg ns result).
Proof.
  intros h r n l source target saved B env fn arg ns result F X
    GF GX EF EX EN IH D.
  unfold hm_open_application_body in *.
  eapply hm_cover_paired_exists_step; [exact D|].
  intros he w Less Witness Body.
  eapply hm_cover_paired_and_step; [exact Body| |].
  - intros hb rank Less' Branch.
    eapply hm_cover_paired_open_typeof with (h := hb) (F := F) (names := saved).
    + simpl. exact EF.
    + simpl. exact EN.
    + intros Closed. exact (IH F GF _ hb rank ltac:(lia) Closed).
    + exact Branch.
  - intros hb rank Less' Branch.
    eapply hm_cover_paired_open_typeof with (h := hb) (F := X) (names := saved).
    + simpl. exact EX.
    + simpl. exact EN.
    + intros Closed. exact (IH X GX _ hb rank ltac:(lia) Closed).
    + exact Branch.
Qed.

(** Фокус любого статического HM-правила передаёт индукционному шагу его
    реальную голову и тело, сохраняя свидетели телескопа. Длина нового
    вывода может измениться, но ранг не возрастает. *)
Lemma hm_cover_paired_guarded_spine :
    forall h r n l source B (env : environment B) c p t,
    ranked_uniform_back h r n l source B env c p t ->
    forall
      (P : forall C, environment C -> marked_goal C -> nat -> term C -> Prop)
      target,
    hm_ranked_guarded_spine P env c ->
    (forall C (e : environment C) g q head k, k < h ->
      P C e g q head -> q = p -> apply_bound_env e head = t ->
      ranked_uniform k r n l source C e g ->
      exists k' r', r' <= r /\ ranked_uniform k' r' n l target C e g) ->
    exists h' r', r' <= r /\
      ranked_uniform_back h' r' n l target B env c p t.
Proof.
  intros h r n l source B env c p t D.
  induction D; intros P target Shape IH; simpl in Shape; try contradiction.
  - destruct (IH B e g p head h ltac:(lia) Shape eq_refl H H0)
      as (height & rank & Bound & Body).
    exists (S height), rank. split; [exact Bound|].
    now apply RUB_rule.
  - destruct (IHD P target (Shape witness)) as (height & rank & Bound & Back).
    + intros C e0 g q head k Less Policy Predicate Head Body.
      exact (IH C e0 g q head k ltac:(lia) Policy Predicate Head Body).
    + exists (S height), rank. split; [exact Bound|].
      eapply RUB_forall; eauto.
Qed.

(** Сфокусированная статическая клауза применения разбирается по её
    действительной голове; обе рекурсивные типизации имеют меньшую высоту.
    Ни общий перенос произвольной формулы, ни готовый вывод тела в целевом
    контексте не предполагаются. *)
Theorem hm_cover_paired_type_app_back :
    forall h r n l rho source target saved value typ,
    hm_ground_expression value ->
    (forall F, hm_ground_expression F -> forall w k rank, k < h ->
      ranked_uniform k rank n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved) w)) ->
      exists k' rank', rank' <= rank /\
        ranked_uniform k' rank' n l target Empty_set closed_environment
          (MGAtom hm_typeof (args3 F (hm_names saved) w))) ->
    ranked_uniform_back h r n l source Empty_set
      (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_app))
      hm_typeof (apply_bound_env closed_environment
        (args3 value (hm_names saved) typ)) ->
    exists h' r', r' <= r /\
      ranked_uniform_back h' r' n l target Empty_set
        (solution_environment rho closed_environment)
        (marked_solution_clause rho (marked_translate_clause type_app))
        hm_typeof (apply_bound_env closed_environment
          (args3 value (hm_names saved) typ)).
Proof.
  intros h r n l rho source target saved value typ Ground IH Back.
  eapply hm_cover_paired_guarded_spine; [exact Back| |].
  - apply hm_type_app_guarded_spine.
  - intros B env g p head k Less Shape Predicate Head Body.
    destruct Shape as [fn [arg [ns [result [P [Goal HeadShape]]]]]].
    subst p g head. rewrite apply_bound_env_runtime in Head.
    destruct (hm_application_head_decode B env fn arg ns result value saved typ
      Ground Head) as [GF [GX Names]].
    eapply hm_cover_paired_application_body with (F := env fn) (X := env arg);
      [exact GF|exact GX|reflexivity|reflexivity|exact Names| |exact Body].
    intros F GF0 w k' rank Smaller Branch.
    exact (IH F GF0 w k' rank ltac:(lia) Branch).
Qed.

(** Открытая посылка пары сохраняет оба исходных свидетеля и точное
    равенство типа; обе рекурсивные ветви могут иметь разные новые высоты. *)
Theorem hm_cover_paired_pair_body :
    forall h r n l source target saved B (env : environment B)
      left right ns result F X,
    hm_ground_expression F -> hm_ground_expression X ->
    env left = F -> env right = X -> env ns = hm_names saved ->
    (forall value, hm_ground_expression value -> forall w k rank, k < h ->
      ranked_uniform k rank n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names saved) w)) ->
      exists k' rank', rank' <= rank /\
        ranked_uniform k' rank' n l target Empty_set closed_environment
          (MGAtom hm_typeof (args3 value (hm_names saved) w))) ->
    ranked_uniform h r n l source B env
      (hm_open_pair_body left right ns result) ->
    exists h' r', r' <= r /\
      ranked_uniform h' r' n l target B env
        (hm_open_pair_body left right ns result).
Proof.
  intros h r n l source target saved B env left right ns result F X
    GF GX EF EX EN IH D.
  unfold hm_open_pair_body in *.
  eapply hm_cover_paired_exists_step; [exact D|].
  intros h1 w1 Less1 Witness1 Body1.
  eapply hm_cover_paired_exists_step; [exact Body1|].
  intros h2 w2 Less2 Witness2 Body2.
  eapply hm_cover_paired_and_step; [exact Body2| |].
  - intros hb rank Less3 Equal.
    exists hb, rank. split; [lia|].
    eapply ranked_eq_replay; exact Equal.
  - intros hb rank Less3 Both.
    eapply hm_cover_paired_and_step; [exact Both| |].
    + intros hc rank' Less4 Branch.
      eapply hm_cover_paired_open_typeof with (h := hc) (F := F)
        (names := saved).
      * simpl. exact EF.
      * simpl. exact EN.
      * intros Closed. exact (IH F GF _ hc rank' ltac:(lia) Closed).
      * exact Branch.
    + intros hc rank' Less4 Branch.
      eapply hm_cover_paired_open_typeof with (h := hc) (F := X)
        (names := saved).
      * simpl. exact EX.
      * simpl. exact EN.
      * intros Closed. exact (IH X GX _ hc rank' ltac:(lia) Closed).
      * exact Branch.
Qed.

(** Сфокусированная статическая клауза пары раскрывает ground-компоненты
    из точного равенства головы и использует две индукционные ветви. *)
Theorem hm_cover_paired_type_pair_back :
    forall h r n l rho source target saved value typ,
    hm_ground_expression value ->
    (forall F, hm_ground_expression F -> forall w k rank, k < h ->
      ranked_uniform k rank n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved) w)) ->
      exists k' rank', rank' <= rank /\
        ranked_uniform k' rank' n l target Empty_set closed_environment
          (MGAtom hm_typeof (args3 F (hm_names saved) w))) ->
    ranked_uniform_back h r n l source Empty_set
      (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_pair))
      hm_typeof (apply_bound_env closed_environment
        (args3 value (hm_names saved) typ)) ->
    exists h' r', r' <= r /\
      ranked_uniform_back h' r' n l target Empty_set
        (solution_environment rho closed_environment)
        (marked_solution_clause rho (marked_translate_clause type_pair))
        hm_typeof (apply_bound_env closed_environment
          (args3 value (hm_names saved) typ)).
Proof.
  intros h r n l rho source target saved value typ Ground IH Back.
  eapply hm_cover_paired_guarded_spine; [exact Back| |].
  - apply hm_type_pair_guarded_spine.
  - intros B env g p head k Less Shape Predicate Head Body.
    destruct Shape as [left [right [ns [result [P [Goal HeadShape]]]]]].
    subst p g head. rewrite apply_bound_env_runtime in Head.
    destruct (hm_pair_head_decode B env left right ns result value saved typ
      Ground Head) as [GF [GX Names]].
    eapply hm_cover_paired_pair_body with (F := env left) (X := env right);
      [exact GF|exact GX|reflexivity|reflexivity|exact Names| |exact Body].
    intros F GF0 w k' rank Smaller Branch.
    exact (IH F GF0 w k' rank ltac:(lia) Branch).
Qed.

(** Статический факт типизации, включая обе константные клаузы HM,
    переносится без изменения высоты и ранга: его обратная цепочка не
    обращается к заменяемому локальному закону. *)
Theorem hm_cover_paired_static_fact :
    forall hb r n l rho source target_prefix value names typ
      (d : RF.clause Empty_set),
    In d hm_program ->
    hm_marked_fact_only (marked_solution_clause rho (marked_translate_clause d)) ->
    ranked_uniform_back hb r n l source Empty_set
      (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause d))
      hm_typeof (apply_bound_env closed_environment
        (args3 value (hm_names names) typ)) ->
    ranked_uniform (S hb) r n l
      (target_prefix ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) typ)).
Proof.
  intros hb r n l rho source target_prefix value names typ d Program Fact Back.
  eapply RU_atom with (c := hm_static_solved_closure rho d).
  - apply in_or_app. right. now apply hm_static_solved_closure_member.
  - change (ranked_uniform_back hb r n l
      (target_prefix ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause d))
      hm_typeof (apply_bound_env closed_environment
        (args3 value (hm_names names) typ))).
    eapply hm_marked_fact_only_back_replay; eauto.
Qed.
