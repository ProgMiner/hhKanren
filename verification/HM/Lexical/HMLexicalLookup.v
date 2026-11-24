From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalHeads HM.Lexical.HMLexicalEnvironment.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import Pure.Uniform.PureUniformStructural.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.

(** * Поиск имени и головы локальных связываний

    Сначала спецификация контекста связывает ранговый вывод [lookup] с
    синтаксическим отношением поиска. Для закодированного списка eigen-имён
    это даёт [nth_error]. Затем локальные клаузы с жёстким ключом и
    исходная программа отдельно проверяются на выполнение спецификации.
    Направление теорем — от существующего вывода к его результату; оно
    само по себе не обещает существования вывода для произвольного индекса. *)

(** Для атома поиска результат должен удовлетворять отношению двух
    реальных lookup-клауз; остальные цели не ограничиваются. *)
Definition hm_lookup_goal_spec {B} (env : environment B) (g : marked_goal B)
    : Prop :=
  (match g in marked_goal C return environment C -> Prop with
  | MGAtom p t => fun e => p = hm_lookup ->
      forall i ns name, instantiate e t = args3 i ns name ->
        hm_lookup_syntax i ns name
  | _ => fun _ => True
  end) env.

(** Проверка клаузы учитывает специализацию кванторов и обе ветви,
    а для тела правила требует только корректность его lookup-атома. *)
Fixpoint hm_lookup_clause_spec {B} (env : environment B)
    (c : marked_clause B) : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDAtom p head => fun e => p = hm_lookup ->
      forall i ns name, instantiate e head = args3 i ns name ->
        hm_lookup_syntax i ns name
  | MDImplies g p head => fun e => p = hm_lookup ->
      forall i ns name, instantiate e head = args3 i ns name ->
        hm_lookup_goal_spec e g -> hm_lookup_syntax i ns name
  | MDForall c' => fun e =>
      forall w, hm_lookup_clause_spec (extend_environment w e) c'
  | MDAnd a b => fun e => hm_lookup_clause_spec e a /\
                            hm_lookup_clause_spec e b
  end) env.

(** Все замыкания контекста удовлетворяют проверке с их окружениями. *)
Definition hm_lookup_context_spec (ctx : marked_context) : Prop :=
  forall c, In c ctx -> hm_lookup_clause_spec (marked_env c) (marked_body c).

(** Взаимная индукция по настоящему ранговому uniform/back-выводу.
    Она требует проверки клауз контекста, но не предполагает продуктивность,
    корректность хранилища или ограничение пространства термов. *)
Theorem hm_ranked_lookup_mutual :
  (forall h r n l ctx B (env : environment B) g,
    ranked_uniform h r n l ctx B env g ->
    hm_lookup_context_spec ctx -> hm_lookup_goal_spec env g) /\
  (forall h r n l ctx B (env : environment B) c p t,
    ranked_uniform_back h r n l ctx B env c p t ->
    hm_lookup_context_spec ctx -> hm_lookup_clause_spec env c ->
    p = hm_lookup -> forall i ns name, t = args3 i ns name ->
      hm_lookup_syntax i ns name).
Proof.
  apply ranked_uniform_mutind; simpl; intros; try exact I.
  - eapply H; [exact H0|apply H0; exact i|exact H1|exact H2].
  - eapply H0; eauto. congruence.
  - eapply H1; eauto. congruence.
  - eapply H; [exact H0|tauto|exact H2|exact H3].
  - eapply H; [exact H0|tauto|exact H2|exact H3].
  - eapply H; [exact H0|apply H1|exact H2|exact H3].
Qed.

(** Нулевая программная клауза реализует первый конструктор отношения
    поиска для любых свидетелей и произвольного решения. *)
Lemma hm_lookup_zero_spec : forall rho (env : environment Empty_set),
    hm_lookup_clause_spec env
      (marked_solution_clause rho (marked_translate_clause lookup_zero)).
Proof.
  intros rho env. cbn [marked_translate_clause marked_solution_clause lookup_zero
    hm_lookup_clause_spec args3 hzero hcons v0 v1 instantiate
    extend_environment].
  intros a b _ i ns name E. inversion E; subst.
  constructor.
Qed.

(** Рекурсивная программная клауза переносит корректность своего тела
    через один шаг индекса и один элемент окружения. *)
Lemma hm_lookup_succ_spec : forall rho (env : environment Empty_set),
    hm_lookup_clause_spec env
      (marked_solution_clause rho (marked_translate_clause lookup_succ)).
Proof.
  intros rho env. cbn [marked_translate_clause marked_solution_clause lookup_succ
    hm_lookup_clause_spec hm_lookup_goal_spec lookup args3 hsucc hcons
    v0 v1 v2 v3 instantiate extend_environment].
  intros a b c d _ i ns name E Body. inversion E; subst.
  constructor. eapply Body; [reflexivity|reflexivity].
Qed.

(** Клауза без голов [lookup] удовлетворяет спецификации независимо от
    содержимого тел, свободных переменных и окружения. *)
Lemma hm_lookup_other_head_spec : forall B (c : marked_clause B) env,
    ~ In hm_lookup (hm_marked_heads c) -> hm_lookup_clause_spec env c.
Proof.
  intros B c. induction c; intros env H; simpl in *.
  - intros E. subst. exfalso. apply H. auto.
  - intros E. subst. exfalso. apply H. auto.
  - intros w. apply IHc. exact H.
  - split; [apply IHc1|apply IHc2]; intro I; apply H;
      apply in_or_app; auto.
Qed.

(** Каждая из девяти статических клауз программы удовлетворяет спецификации
    поиска после произвольной подстановки. *)
Lemma hm_program_lookup_spec : forall c rho (env : environment Empty_set),
    In c hm_program ->
    hm_lookup_clause_spec env
      (marked_solution_clause rho (marked_translate_clause c)).
Proof.
  intros c rho env H.
  unfold hm_program in H. simpl in H.
  destruct H as [E|[E|H]].
  - subst c. apply hm_lookup_zero_spec.
  - subst c. apply hm_lookup_succ_spec.
  - apply hm_lookup_other_head_spec. rewrite hm_marked_heads_solution.
    repeat destruct H as [E|H]; try contradiction; subst c;
      cbn [marked_translate_clause hm_marked_heads type_int type_bool type_var
        type_lam type_app type_pair type_let].
    all: unfold hm_lookup, hm_typeof; simpl; intuition discriminate.
Qed.

(** Полный статический контекст программы после произвольного решения
    удовлетворяет спецификации поиска. *)
Lemma hm_context_lookup_spec : forall rho,
    hm_lookup_context_spec
      (marked_solution_context rho (marked_translate_context hm_context)).
Proof.
  intros rho c H.
  unfold marked_solution_context, marked_translate_context, hm_context in H.
  repeat rewrite map_map in H.
  apply in_map_iff in H. destruct H as [d [E Member]]. subst c.
  cbn [marked_solution_closure marked_translate_closure].
  now apply hm_program_lookup_spec.
Qed.

(** Следствие взаимной индукции: ранговый вывод атома поиска в контексте,
    удовлетворяющем спецификации, даёт в точности синтаксическое отношение. *)
Lemma hm_ranked_lookup_syntax :
    forall h r n l ctx B (env : environment B) i ns name,
    hm_lookup_context_spec ctx ->
    ranked_uniform h r n l ctx B env
      (MGAtom hm_lookup (args3 i ns name)) ->
    hm_lookup_syntax (instantiate env i) (instantiate env ns)
      (instantiate env name).
Proof.
  intros h r n l ctx B env i ns name C D.
  pose proof (proj1 hm_ranked_lookup_mutual _ _ _ _ _ _ _ _ D C) as H.
  cbn [hm_lookup_goal_spec] in H.
  eapply H; [reflexivity|]. reflexivity.
Qed.

(** Для сохранённого стека eigen-имён результат настоящего рангового
    uniform-вывода совпадает с [nth_error] по индексу де Брейна. Условие
    контекста является явно проверяемой структурной спецификацией; ниже
    для программы и локальных связываний доказана её выполнимость. *)
Theorem hm_ranked_lookup_nth :
    forall h r n l ctx (xs : list variable) i name,
    hm_lookup_context_spec ctx ->
    ranked_uniform h r n l ctx Empty_set closed_environment
      (MGAtom hm_lookup (args3 (hm_index i) (hm_names xs) name)) ->
    exists x, nth_error xs i = Some x /\ name = EVar x.
Proof.
  intros h r n l ctx xs i name C D.
  pose proof (hm_ranked_lookup_syntax h r n l ctx Empty_set
    closed_environment (hm_index i) (hm_names xs) name C D) as S.
  repeat rewrite instantiate_runtime in S.
  now apply hm_lookup_encoded_iff in S.
Qed.

(** * Ветвящиеся локальные клаузы и сохраняемый ключ

    В отличие от линейной грамматики факта или схемы, здесь допускается
    произвольная конечная конъюнкция клауз, а также любые вложенные
    кванторы и тела правил. Все ветви обязаны иметь один и тот же ключ. *)

(** Ключ локальной клаузы раскрывается из окружения на каждой голове и
    после любого количества специализаций. *)
Fixpoint hm_environment_keyed_tree (key : variable) {B}
    (env : environment B) (c : marked_clause B) : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDAtom p h | MDImplies _ p h =>
      fun e => p = hm_binding /\ exists t, instantiate e h = Con (EVar key) t
  | MDForall c' =>
      fun e => forall w, hm_environment_keyed_tree key (extend_environment w e) c'
  | MDAnd a b =>
      fun e => hm_environment_keyed_tree key e a /\
               hm_environment_keyed_tree key e b
  end) env.

(** Ветвящиеся локальные связывания удовлетворяют структурной спецификации
    поиска: их головы имеют другой предикат на всех специализациях. *)
Lemma hm_keyed_tree_lookup_spec :
    forall B (c : marked_clause B) env key,
    hm_environment_keyed_tree key env c -> hm_lookup_clause_spec env c.
Proof.
  intros B c. induction c; intros env key K; simpl in *.
  - destruct K as [E _]. intros P. unfold hm_lookup, hm_binding in *. congruence.
  - destruct K as [E _]. intros P. unfold hm_lookup, hm_binding in *. congruence.
  - intros w. apply IHc with (key := key). apply K.
  - destruct K. split; eauto.
Qed.

(** Произвольный стек локальных связываний с фиксированными eigen-ключами
    можно добавить к полной программе, не изменяя свойства её поиска.
    Различность ключей для однозначности поиска не нужна. *)
Lemma hm_lexical_lookup_context :
    forall rho local,
    (forall c, In c local ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    hm_lookup_context_spec
      (local ++ marked_solution_context rho (marked_translate_context hm_context)).
Proof.
  intros rho local Local c Member.
  apply in_app_or in Member. destruct Member as [Here|Static].
  - destruct (Local c Here) as [key K].
    now apply hm_keyed_tree_lookup_spec with (key := key).
  - now apply hm_context_lookup_spec with (rho := rho).
Qed.

(** Для любой такой лексической среды настоящий ранговый вывод поиска
    выбирает ровно [nth_error] сохранённого стека. *)
Theorem hm_lexical_lookup_nth :
    forall rho local h r n l xs i name,
    (forall c, In c local ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_lookup (args3 (hm_index i) (hm_names xs) name)) ->
    exists x, nth_error xs i = Some x /\ name = EVar x.
Proof.
  intros rho local h r n l xs i name H D.
  apply (hm_ranked_lookup_nth h r n l
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    xs i name).
  - apply hm_lexical_lookup_context. exact H.
  - exact D.
Qed.

(** Одновременное решение не меняет закрытый индекс де Брейна. *)
Lemma hm_index_instance : forall rho i,
    instance rho (hm_index i) = hm_index i.
Proof. intros rho i. induction i; simpl; auto. now rewrite IHi. Qed.

(** Та же теорема непосредственно для атома после произвольной подстановки:
    его результатом является образ [name], а не исходный терм. Никакой
    границы на идентификаторы или уровни образов не предполагается. *)
Theorem hm_lexical_lookup_nth_solution :
    forall rho local h r n l xs i name,
    (forall c, In c local ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_goal rho
        (MGAtom hm_lookup (args3 (hm_index i) (hm_names xs) name))) ->
    exists x, nth_error xs i = Some x /\ instance rho name = EVar x.
Proof.
  intros rho local h r n l xs i name H D.
  change (ranked_uniform h r n l
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set (solution_environment rho closed_environment)
    (MGAtom hm_lookup (args3 (solution_term rho (hm_index i))
      (solution_term rho (hm_names xs)) (solution_term rho name)))) in D.
  pose proof (hm_ranked_lookup_syntax h r n l
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set (solution_environment rho closed_environment)
    (solution_term rho (hm_index i)) (solution_term rho (hm_names xs))
    (solution_term rho name) (hm_lexical_lookup_context rho local H) D) as S.
  repeat rewrite instantiate_solution_term in S.
  repeat rewrite instantiate_runtime in S.
  rewrite hm_index_instance, hm_names_instance in S.
  now apply hm_lookup_encoded_iff in S.
Qed.

(** Два произвольных ранговых вывода одного поиска в корректном
    лексическом контексте возвращают одинаковые термы имени. *)
Theorem hm_lexical_lookup_uniform_unique :
    forall rho local h1 r1 h2 r2 n l xs i name1 name2,
    (forall c, In c local ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h1 r1 n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_lookup (args3 (hm_index i) (hm_names xs) name1)) ->
    ranked_uniform h2 r2 n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_lookup (args3 (hm_index i) (hm_names xs) name2)) ->
    name1 = name2.
Proof.
  intros rho local h1 r1 h2 r2 n l xs i name1 name2 H D1 D2.
  destruct (hm_lexical_lookup_nth rho local h1 r1 n l xs i name1 H D1)
    as [x [X ->]].
  destruct (hm_lexical_lookup_nth rho local h2 r2 n l xs i name2 H D2)
    as [y [Y ->]].
  rewrite X in Y. inversion Y. reflexivity.
Qed.

(** Любая ветвь ранговой обратной цепочки выводит только [binding] с
    тем же ключом; ранг и тела правил не ограничиваются. *)
Lemma hm_environment_keyed_tree_back :
    forall h r n l ctx B (env : environment B) (c : marked_clause B) p arg key,
    ranked_uniform_back h r n l ctx B env c p arg ->
    hm_environment_keyed_tree key env c ->
    p = hm_binding /\ exists ty, arg = Con (EVar key) ty.
Proof.
  intros h r n l ctx B env c p arg key H.
  induction H; intros K; simpl in K.
  - destruct K as [-> [u E]]. split; [reflexivity|]. exists u. congruence.
  - destruct K as [-> [u E]]. split; [reflexivity|]. exists u. congruence.
  - apply IHranked_uniform_back. tauto.
  - apply IHranked_uniform_back. tauto.
  - apply IHranked_uniform_back. apply K.
Qed.

(** Локальная ветвящаяся формула не может вывести [lookup] или [typeof]. *)
Lemma hm_environment_keyed_tree_no_lookup :
    forall h r n l ctx B (env : environment B) (c : marked_clause B) key p t,
    hm_environment_keyed_tree key env c ->
    (p = hm_lookup \/ p = hm_typeof) ->
    ~ ranked_uniform_back h r n l ctx B env c p t.
Proof.
  intros h r n l ctx B env c key p t K P H.
  apply hm_environment_keyed_tree_back with (key := key) in H; auto.
  destruct H as [E _]. unfold hm_binding, hm_lookup, hm_typeof in *.
  intuition congruence.
Qed.

(** Формула с новым ключом не выводит связывание ни одного имени из
    сохранённой среды, даже при ветвлении и произвольных телах. *)
Lemma hm_environment_keyed_tree_fresh :
    forall names i old key h r n l ctx B (env : environment B)
      (c : marked_clause B) ty,
    nth_error names i = Some old -> ~ In key names ->
    hm_environment_keyed_tree key env c ->
    ~ ranked_uniform_back h r n l ctx B env c hm_binding
        (Con (EVar old) ty).
Proof.
  intros names i old key h r n l ctx B env c ty N Fresh K H.
  apply hm_environment_keyed_tree_back with (key := key) in H; auto.
  destruct H as [_ [u E]]. assert (key = old) by congruence. subst key.
  apply Fresh. eapply nth_error_In; eauto.
Qed.

(** Синтаксическая грамматика с ключом в связанном имени окружения
    разрешает конъюнкцию и сдвигает имя под любым [DForall]. *)
Fixpoint hm_rule_binder_keyed_tree {B} (b : B) (c : RF.clause B) : Prop :=
  (match c in RF.clause C return C -> Prop with
  | RF.DAtom p h | RF.DImplies _ p h =>
      fun k => p = hm_binding /\ exists t, h = Con (BVar k) t
  | RF.DForall c' => fun k => hm_rule_binder_keyed_tree (Some k) c'
  | RF.DAnd a d =>
      fun k => hm_rule_binder_keyed_tree k a /\ hm_rule_binder_keyed_tree k d
  end) b.

(** Подстановка не меняет связанный ключ ни в одной ветви. *)
Lemma hm_rule_binder_tree_substitution : forall B (c : RF.clause B) b,
    hm_rule_binder_keyed_tree b c -> forall sigma,
    hm_rule_binder_keyed_tree b (RD.sigma_subst_clause sigma c).
Proof.
  intros B c. induction c; intros b H sigma; simpl in *.
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHc.
  - destruct H; split; auto.
Qed.

(** Закрытие переменной сохраняет связанный ключ и сдвигает его через
    каждое новое связующее, также в обеих ветвях конъюнкции. *)
Lemma hm_rule_binder_tree_close : forall B (c : RF.clause B) b,
    hm_rule_binder_keyed_tree b c -> forall x sh ms,
    hm_rule_binder_keyed_tree (sh b) (RD.closeCen x sh ms c).
Proof.
  intros B c. induction c; intros b H x sh ms; simpl in *.
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - exact (IHc (Some b) H x (RD.shLift sh) (RD.ms_lift ms)).
  - destruct H; split; auto.
Qed.

(** Закрытие произвольного списка переменных сохраняет все ветви. *)
Lemma hm_rule_binder_tree_close_many : forall qs B (c : RF.clause B) b,
    hm_rule_binder_keyed_tree b c ->
    hm_rule_binder_keyed_tree b (RD.close_many qs c).
Proof.
  induction qs as [|x xs IH]; intros B c b H.
  - exact H.
  - unfold RD.close_many in *. simpl.
    unfold RD.close_body. apply hm_rule_binder_tree_close.
    now apply IH.
Qed.

(** После помеченного перевода и произвольной дальнейшей подстановки
    каждая ветвь сохраняет eigen-ключ, раскрываемый окружением. *)
Lemma hm_rule_binder_tree_translate_solution :
    forall B (c : RF.clause B) b (env : environment B) key rho,
    hm_rule_binder_keyed_tree b c -> env b = EVar key ->
    hm_environment_keyed_tree key env
      (marked_solution_clause rho (marked_translate_clause c)).
Proof.
  intros B c. induction c; intros b env key rho H E; simpl in *.
  - destruct H as [-> [u ->]]. simpl. split; [reflexivity|].
    eexists. now rewrite E.
  - destruct H as [-> [u ->]]. simpl. split; [reflexivity|].
    eexists. now rewrite E.
  - intros w. apply IHc with (b := Some b); simpl; auto.
  - destruct H. split; eauto.
Qed.

(** Производная с ветвящимся заключением сохраняет ключ для полного
    исходного контекста и произвольных matcher, подстановок и обобщения. *)
Theorem hm_symbolic_derived_tree_solution :
    forall B (q a : RF.goal B) (d : RF.clause B) b key
      theta matching (env : environment B) vs ctx beta,
    hm_rule_binder_keyed_tree b d -> env b = EVar key ->
    hm_environment_keyed_tree key (solution_environment beta env)
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived theta matching env q a d vs ctx))).
Proof.
  intros B q a d b key theta matching env vs ctx beta H E.
  apply hm_rule_binder_tree_translate_solution with (b := b).
  - unfold SG.symbolic_derived. apply hm_rule_binder_tree_close_many.
    apply hm_rule_binder_tree_substitution.
    now apply hm_rule_binder_tree_substitution.
  - now apply hm_environment_key_solution.
Qed.

(** Никакая ветвь такой производной не связывает указанное старое имя.
    Для исключения атомов поиска применяется отдельно свойство головы
    [hm_environment_keyed_tree_no_lookup]. Успешный ответ не требуется. *)
Theorem hm_symbolic_derived_tree_excludes_old :
    forall B (q a : RF.goal B) (d : RF.clause B) b key
      theta matching (env : environment B) vs ctx beta
      names i old h r n l mctx ty,
    hm_rule_binder_keyed_tree b d -> env b = EVar key ->
    ~ In key names -> nth_error names i = Some old ->
    ~ ranked_uniform_back h r n l mctx B (solution_environment beta env)
        (marked_solution_clause beta (marked_translate_clause
          (SG.symbolic_derived theta matching env q a d vs ctx)))
        hm_binding (Con (EVar old) ty).
Proof.
  intros B q a d b key theta matching env vs ctx beta names i old h r n l
    mctx ty D Env Fresh N.
  eapply hm_environment_keyed_tree_fresh; eauto.
  eapply hm_symbolic_derived_tree_solution; eauto.
Qed.
