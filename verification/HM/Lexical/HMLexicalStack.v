From Stdlib Require Import List Lia Wf_nat.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalHeads
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalLookupReplay
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalEnvironment.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform
  Pure.Uniform.PureUniformStructural.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.

(** * Упорядоченный лексический стек для повторного вывода

    Параметр λ добавляет мономорфный факт; предоставленная входная схема
    уже задаёт фактное связывание. Общая грамматика фактных деревьев
    допускает также кванторы и конъюнкции, но не посылки.
    Чистый закон [let], напротив, хранит посылку: типизацию фиксированного
    ground-выражения в захваченном старом стеке при том же параметре типа,
    что и в голове [binding]. Фактная производная [let] — не этот закон
    и не входная схема: она строится из заключения после подготовки и
    ответа на запрос и не хранит посылку RHS.
    Одна лишь форма головы не исключала бы зависимость посылки от
    поздних имён и потому не обосновывала бы удаление поздних клауз. *)

(** Полиморфная схема связывания без тела правила. *)
Fixpoint hm_lexical_fact_tree (key : variable) {B}
    (env : environment B) (c : marked_clause B) : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDAtom p h => fun e =>
      p = hm_binding /\ exists t, instantiate e h = Con (EVar key) t
  | MDForall d => fun e =>
      forall w, hm_lexical_fact_tree key (extend_environment w e) d
  | MDAnd a b => fun e =>
      hm_lexical_fact_tree key e a /\ hm_lexical_fact_tree key e b
  | MDImplies _ _ _ => fun _ => False
  end) env.

(** Посылка закона раскрывается в типизацию заданного значения в старом
    окружении при произвольном значении связанного типа. *)
Definition hm_lexical_law_query (older : list variable) (value w : runtime_term)
    {B} (env : environment B) (g : marked_goal B) : Prop :=
  (match g in marked_goal C return environment C -> Prop with
  | MGAtom p query => fun e =>
      p = hm_typeof /\ instantiate e query = args3 value (hm_names older) w
  | _ => fun _ => False
  end) env.

(** Открытый экземпляр закона имеет указанную посылку и голову
    связывания того же значения типа [w]. *)
Definition hm_lexical_law_instance (older : list variable) (key : variable)
    (value w : runtime_term) {B} (env : environment B)
    (c : marked_clause B) : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDImplies g p head => fun e =>
      hm_lexical_law_query older value w e g /\ p = hm_binding /\
      instantiate e head = Con (EVar key) w
  | _ => fun _ => False
  end) env.

(** Нерекурсивный закон [let] хранит точное выражение и список имён,
    предшествующий его собственному ключу. Типовой параметр [w] связан
    универсально, а не захватывает свободную переменную окружения. *)
Definition hm_lexical_law (older : list variable) (key : variable) {B}
    (env : environment B) (c : marked_clause B) : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDForall body => fun e =>
      exists value, hm_ground_expression value /\ forall w,
        hm_lexical_law_instance older key value w (extend_environment w e) body
  | _ => fun _ => False
  end) env.

(** Та же лексическая форма с внешне зафиксированным значением RHS.
    Это отношение нужно на границе с извлечением ограничений: одного
    существования некоторого значения в [hm_lexical_law] недостаточно,
    чтобы отождествить его с независимо выбранным символическим значением. *)
Definition hm_lexical_law_at (older : list variable) (key : variable)
    (value : runtime_term) {B} (env : environment B)
    (c : marked_clause B) : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDForall body => fun e =>
      hm_ground_expression value /\ forall w,
        hm_lexical_law_instance older key value w (extend_environment w e) body
  | _ => fun _ => False
  end) env.

(** Эквивалентная запись с проверкой ground снаружи зависимого разбора:
    на некванторных клаузах обе записи ложны, но не конвертируемы. *)
Lemma hm_lexical_law_at_ground_outside :
    forall B (c : marked_clause B) env older key value,
    hm_lexical_law_at older key value env c <->
    hm_ground_expression value /\
      (match c in marked_clause C return environment C -> Prop with
       | MDForall body => fun e => forall w,
           hm_lexical_law_instance older key value w
             (extend_environment w e) body
       | _ => fun _ => False
       end) env.
Proof. intros B c; destruct c; cbn [hm_lexical_law_at]; tauto. Qed.

(** Обычная лексическая форма в точности существует над значениями
    параметризованной формы; свидетель должен передаваться явно. *)
Lemma hm_lexical_law_iff_at : forall B (c : marked_clause B) env older key,
    hm_lexical_law older key env c <->
    exists value, hm_lexical_law_at older key value env c.
Proof.
  intros B c. destruct c; intros env older key;
    cbn [hm_lexical_law hm_lexical_law_at]; try firstorder.
Qed.

(** Каждый новый ключ свеж, а закон, если он присутствует, захватывает
    именно хвост стека, существовавший до добавления своего ключа. *)
Inductive hm_lexical_stack : list variable -> marked_context -> Prop :=
| hm_lexical_empty : hm_lexical_stack [] []
| hm_lexical_push : forall older stack key c,
    hm_lexical_stack older stack -> ~ In key older ->
    (hm_lexical_fact_tree key (marked_env c) (marked_body c) \/
     hm_lexical_law older key (marked_env c) (marked_body c)) ->
    hm_lexical_stack (key :: older) (c :: stack).

(** Обобщённый стек для индукции: закон [let] захватывает произвольный
    список имён, включённый в уже существующий хвост, а не обязательно
    весь хвост. Закон хранит захваченный список с его собственным порядком,
    но [incl] само по себе не требует, чтобы этот список был подпоследовательностью
    хвоста или не содержал повторений.
    Это необходимо, когда типизируется RHS старого закона при сохранённых
    более новых локальных кадрах. *)
Inductive hm_lexical_stack_incl : list variable -> marked_context -> Prop :=
| hm_lexical_incl_empty : hm_lexical_stack_incl [] []
| hm_lexical_incl_push : forall older stack key c,
    hm_lexical_stack_incl older stack -> ~ In key older ->
    (hm_lexical_fact_tree key (marked_env c) (marked_body c) \/
     exists captured, incl captured older /\
       hm_lexical_law captured key (marked_env c) (marked_body c)) ->
    hm_lexical_stack_incl (key :: older) (c :: stack).

(** Исходная строгая грамматика является частным случаем обобщённой:
    в ней закон захватывает весь старый хвост. *)
Lemma hm_lexical_stack_to_incl : forall names stack,
    hm_lexical_stack names stack -> hm_lexical_stack_incl names stack.
Proof.
  intros names stack Stack. induction Stack.
  - constructor.
  - apply hm_lexical_incl_push; auto.
    destruct H0 as [Fact|Law]; [now left|].
    right. exists older. split; [unfold incl; auto|exact Law].
Qed.

(** Новый [let] может захватывать сохранённую подсреду полного стека;
    его свежий ключ добавляется к полному, а не к сокращённому списку. *)
Lemma hm_lexical_incl_push_law :
    forall names stack captured key c,
    hm_lexical_stack_incl names stack -> ~ In key names ->
    incl captured names ->
    hm_lexical_law captured key (marked_env c) (marked_body c) ->
    hm_lexical_stack_incl (key :: names) (c :: stack).
Proof.
  intros names stack captured key c Stack Fresh Included Law.
  apply hm_lexical_incl_push; auto.
  right. exists captured. auto.
Qed.

(** Фактный кадр λ или вычисленная схема [rule] одинаково сохраняют
    обобщённую грамматику, без предположения об ответе подцели. *)
Lemma hm_lexical_incl_push_fact :
    forall names stack key c,
    hm_lexical_stack_incl names stack -> ~ In key names ->
    hm_lexical_fact_tree key (marked_env c) (marked_body c) ->
    hm_lexical_stack_incl (key :: names) (c :: stack).
Proof. intros. apply hm_lexical_incl_push; auto. Qed.

(** Поднятый закрытый runtime-терм при раскрытии связующего возвращается
    без изменений независимо от значения связанного параметра. *)
Lemma hm_lexical_under_binder_instantiate :
    forall t w,
    instantiate (extend_environment w closed_environment) (hm_under_binder t) = t.
Proof.
  intros t. induction t as [x|x|x|n|a IHa b IHb]; intros w;
    cbn [hm_under_binder RuleGuard.guard_rename_term instantiate];
    try reflexivity.
  - destruct x.
  - unfold hm_under_binder in IHa, IHb.
    now rewrite IHa, IHb.
Qed.

(** Фактический программный закон [let] фиксирует именно переданный RHS. *)
Lemma hm_let_law_at : forall value older key,
    hm_ground_expression value ->
    hm_lexical_law_at older key value closed_environment
      (marked_translate_clause (hm_let_law value older key)).
Proof.
  intros value older key Ground. cbn [hm_let_law marked_translate_clause
    hm_lexical_law_at]. split; [exact Ground|].
  intros w. cbn [hm_lexical_law_instance hm_lexical_law_query typeof args3
    instantiate extend_environment v0 hm_binding hm_typeof].
  cbn [marked_translate_goal typeof hm_lexical_law_query args3 instantiate v0
    extend_environment].
  repeat rewrite hm_lexical_under_binder_instantiate.
  repeat split; reflexivity.
Qed.

(** Конкретный [hm_let_law] программы удовлетворяет грамматике закона
    для любого ground значения, старого стека и eigen-ключа. *)
Lemma hm_let_law_lexical : forall value older key,
    hm_ground_expression value ->
    hm_lexical_law older key closed_environment
      (marked_translate_clause (hm_let_law value older key)).
Proof.
  intros value older key Ground.
  apply (proj2 (hm_lexical_law_iff_at _ _ _ _ _)).
  exists value. now apply hm_let_law_at.
Qed.

(** Поднятие старых связанных имён через [Some] не меняет раскрытый
    runtime-терм при последующем добавлении нового связанного значения. *)
Lemma hm_lexical_instantiate_rename_some :
    forall B (t : term B) (env : environment B) w,
    instantiate (extend_environment w env) (RuleGuard.guard_rename_term Some t) =
      instantiate env t.
Proof.
  intros B t. induction t; intros env w; simpl; auto.
  now rewrite IHt1, IHt2.
Qed.

(** Реальный помеченный закон [GRule] с одним связанным параметром
    удовлетворяет обобщённой лексической форме, когда его открытые
    значение, среда и ключ раскрываются в соответствующие runtime-термы.
    Окружение остаётся зависимым; его не требуется заменять равной функцией. *)
Lemma hm_marked_rule_law_lexical :
    forall B (env : environment B) (value names : term B) b key saved F,
    instantiate env value = F -> hm_ground_expression F ->
    instantiate env names = hm_names saved -> env b = EVar key ->
    hm_lexical_law saved key env
      (marked_law 1
        (MGAtom hm_typeof
          (args3 (RuleGuard.guard_rename_term Some value)
            (RuleGuard.guard_rename_term Some names) (BVar None)))
        (MDAtom hm_binding (Con (BVar (Some b)) (BVar None)))).
Proof.
  intros B env value names b key saved F Value Ground Names Key.
  cbn [marked_law marked_guard_close marked_guard hm_lexical_law].
  exists F. split; [exact Ground|]. intros w.
  cbn [hm_lexical_law_instance hm_lexical_law_query instantiate args3
    extend_environment].
  rewrite !hm_lexical_instantiate_rename_some.
  rewrite Value, Names, Key. repeat split; reflexivity.
Qed.

(** Точная версия предыдущей леммы фиксирует именно раскрытое значение
    [F]; никакой независимый existential-свидетель здесь не выбирается. *)
Lemma hm_marked_rule_law_lexical_at :
    forall B (env : environment B) (value names : term B) b key saved F,
    instantiate env value = F -> hm_ground_expression F ->
    instantiate env names = hm_names saved -> env b = EVar key ->
    hm_lexical_law_at saved key F env
      (marked_law 1
        (MGAtom hm_typeof
          (args3 (RuleGuard.guard_rename_term Some value)
            (RuleGuard.guard_rename_term Some names) (BVar None)))
        (MDAtom hm_binding (Con (BVar (Some b)) (BVar None)))).
Proof.
  intros B env value names b key saved F Value Ground Names Key.
  cbn [hm_lexical_law_at marked_law marked_guard_close marked_guard].
  split; [exact Ground|]. intros w.
  cbn [hm_lexical_law_instance hm_lexical_law_query instantiate args3
    extend_environment].
  rewrite !hm_lexical_instantiate_rename_some.
  rewrite Value, Names, Key. repeat split; reflexivity.
Qed.

(** Синтаксическая схема с ключом в связанном имени замыкания содержит
    только факты, телескопы и конъюнкции. *)
Fixpoint hm_binder_fact_tree {B} (b : B) (c : RF.clause B) : Prop :=
  (match c in RF.clause C return C -> Prop with
  | RF.DAtom p h => fun k => p = hm_binding /\ exists t, h = Con (BVar k) t
  | RF.DForall d => fun k => hm_binder_fact_tree (Some k) d
  | RF.DAnd a d => fun k => hm_binder_fact_tree k a /\ hm_binder_fact_tree k d
  | RF.DImplies _ _ _ => fun _ => False
  end) b.

(** Подстановка matcher или ответа не создаёт тел правил и не меняет
    связанное имя ключа. *)
Lemma hm_binder_fact_tree_substitution : forall B (c : RF.clause B) b,
    hm_binder_fact_tree b c -> forall sigma,
    hm_binder_fact_tree b (RD.sigma_subst_clause sigma c).
Proof.
  intros B c. induction c; intros b H sigma; simpl in *.
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - contradiction.
  - now apply IHc.
  - destruct H. split; auto.
Qed.

(** Закрытие логической переменной сохраняет фактную форму всех ветвей
    и корректно сдвигает связанное имя ключа. *)
Lemma hm_binder_fact_tree_close : forall B (c : RF.clause B) b,
    hm_binder_fact_tree b c -> forall x sh ms,
    hm_binder_fact_tree (sh b) (RD.closeCen x sh ms c).
Proof.
  intros B c. induction c; intros b H x sh ms; simpl in *.
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - contradiction.
  - exact (IHc (Some b) H x (RD.shLift sh) (RD.ms_lift ms)).
  - destruct H. split; auto.
Qed.

(** Закрытие произвольного списка переменных сохраняет фактную схему. *)
Lemma hm_binder_fact_tree_close_many : forall qs B (c : RF.clause B) b,
    hm_binder_fact_tree b c -> hm_binder_fact_tree b (RD.close_many qs c).
Proof.
  induction qs as [|x xs IH]; intros B c b H.
  - exact H.
  - unfold RD.close_many in *. simpl.
    unfold RD.close_body. apply hm_binder_fact_tree_close. now apply IH.
Qed.

(** Помеченный перевод схемы и произвольная дальнейшая подстановка
    дают допустимую фактную схему с ключом из окружения. *)
Lemma hm_binder_fact_tree_translate_solution :
    forall B (c : RF.clause B) b (env : environment B) key rho,
    hm_binder_fact_tree b c -> env b = EVar key ->
    hm_lexical_fact_tree key env
      (marked_solution_clause rho (marked_translate_clause c)).
Proof.
  intros B c. induction c; intros b env key rho H E; simpl in *.
  - destruct H as [-> [u ->]]. simpl. split; [reflexivity|].
    eexists. now rewrite E.
  - contradiction.
  - intros w. apply IHc with (b := Some b); simpl; auto.
  - destruct H. split; eauto.
Qed.

(** Фактическая символическая производная фактного заключения [let]
    является допустимой схемой стека после всех подстановок и обобщения.
    Полный старый контекст участвует в вычислении множества обобщения. *)
Theorem hm_symbolic_derived_lexical_fact :
    forall B (q a : RF.goal B) (d : RF.clause B) b key
      theta matching (env : environment B) vs ctx beta,
    hm_binder_fact_tree b d -> env b = EVar key ->
    hm_lexical_fact_tree key (solution_environment beta env)
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived theta matching env q a d vs ctx))).
Proof.
  intros B q a d b key theta matching env vs ctx beta H E.
  apply hm_binder_fact_tree_translate_solution with (b := b).
  - unfold SG.symbolic_derived. apply hm_binder_fact_tree_close_many.
    apply hm_binder_fact_tree_substitution.
    now apply hm_binder_fact_tree_substitution.
  - now apply hm_environment_key_solution.
Qed.

(** Открытое фактное заключение [binding_fact] имеет требуемую форму. *)
Lemma hm_binding_fact_is_binder_tree : forall B (b : B) (t : term B),
    hm_binder_fact_tree b (binding_fact (BVar b) t).
Proof. intros; simpl; split; [reflexivity|eauto]. Qed.

(** Добавление мономорфного параметра лямбды сохраняет упорядоченный
    стек, когда ключ раскрывается из окружения и свеж относительно хвоста. *)
Lemma hm_lexical_push_lambda :
    forall names stack B (env : environment B) b key t,
    hm_lexical_stack names stack -> ~ In key names -> env b = EVar key ->
    hm_lexical_stack (key :: names)
      ({| marked_binders := B;
          marked_body := MDAtom hm_binding (Con (BVar b) t);
          marked_env := env |} :: stack).
Proof.
  intros names stack B env b key t Stack Fresh E.
  apply hm_lexical_push; auto. left. simpl. split; [reflexivity|].
  eexists. now rewrite E.
Qed.

(** Добавление фактически вычисленной производной фактного [let] сохраняет
    стек при свежести ключа. В отличие от гипотезы выводимости RHS здесь
    используются только форма заключения и вычисление производной. *)
Theorem hm_lexical_push_symbolic_derived :
    forall names stack B (q a : RF.goal B) (d : RF.clause B) b key
      theta matching (env : environment B) vs ctx beta,
    hm_lexical_stack names stack -> ~ In key names ->
    hm_binder_fact_tree b d -> env b = EVar key ->
    hm_lexical_stack (key :: names)
      ({| marked_binders := B;
          marked_body := marked_solution_clause beta (marked_translate_clause
            (SG.symbolic_derived theta matching env q a d vs ctx));
          marked_env := solution_environment beta env |} :: stack).
Proof.
  intros names stack B q a d b key theta matching env vs ctx beta
    Stack Fresh D Env.
  apply hm_lexical_push; auto. left. simpl.
  eapply hm_symbolic_derived_lexical_fact; eauto.
Qed.

(** Ключи такого стека попарно различны. *)
Lemma hm_lexical_stack_keys_unique : forall names stack,
    hm_lexical_stack names stack -> NoDup names.
Proof. intros names stack H. induction H; constructor; auto. Qed.

(** Каждая ветвь фактической схемы имеет объявленный жёсткий ключ. *)
Lemma hm_lexical_fact_tree_keyed : forall B (c : marked_clause B) env key,
    hm_lexical_fact_tree key env c -> hm_environment_keyed_tree key env c.
Proof.
  intros B c. induction c; intros env key H; simpl in *; auto.
  - contradiction.
  - destruct H. split; eauto.
Qed.

(** Обратная цепочка по фактной схеме не использует контекст: её можно
    перенести в любой другой контекст, сохранив высоту, ранг и свидетели
    всех кванторов. Ветви с телом правила исключены самой грамматикой схем. *)
Lemma hm_lexical_fact_tree_back_replay :
    forall h r n l source B (env : environment B) c p t key,
    ranked_uniform_back h r n l source B env c p t ->
    hm_lexical_fact_tree key env c ->
    forall target, ranked_uniform_back h r n l target B env c p t.
Proof.
  intros h r n l source B env c p t key D.
  induction D; intros Shape target; simpl in Shape.
  - now apply RUB_fact.
  - contradiction.
  - apply RUB_and_l. apply IHD; tauto.
  - apply RUB_and_r. apply IHD; tauto.
  - eapply RUB_forall; [exact H|]. apply IHD. apply Shape.
Qed.

(** Открытый экземпляр закона имеет требуемую жёсткую голову. *)
Lemma hm_lexical_law_instance_keyed :
    forall B (c : marked_clause B) env older key value w,
    hm_lexical_law_instance older key value w env c ->
    hm_environment_keyed_tree key env c.
Proof.
  intros B c. destruct c; intros env older key value w H;
    cbn [hm_lexical_law_instance hm_environment_keyed_tree] in *;
    try contradiction.
  destruct H as [_ [Q Head]]. split; [exact Q|]. now exists w.
Qed.

(** Посылка старого закона может быть проверена и перенесена в закрытом
    runtime-представлении, затем восстановлена в исходном зависимом
    окружении без изменения высоты и ранга. *)
Lemma hm_lexical_law_query_replay :
    forall B (g : marked_goal B) env older value w h r n l source target,
    hm_lexical_law_query older value w env g ->
    (ranked_uniform h r n l source Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
     ranked_uniform h r n l target Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform h r n l source B env g ->
    ranked_uniform h r n l target B env g.
Proof.
  intros B g. destruct g; intros env older value w h r bound l source target
    Shape IH D; cbn [hm_lexical_law_query] in Shape; try contradiction.
  destruct Shape as [P E]. subst.
  assert (Eq : instantiate env t =
      instantiate closed_environment (args3 value (hm_names older) w)).
  { rewrite instantiate_runtime. exact E. }
  eapply hm_ranked_atom_instantiate_transport; [symmetry; exact Eq|].
  apply IH. eapply hm_ranked_atom_instantiate_transport; eauto.
Qed.

(** Шаг обратной цепочки по открытому старому [let]-закону. Единственная
    нетривиальная индукционная гипотеза применяется к типизации его RHS
    на строго меньшей высоте; головное равенство переносится дословно. *)
Lemma hm_lexical_law_instance_back_replay :
    forall h r n l source B (env : environment B) c p t older key value w,
    ranked_uniform_back h r n l source B env c p t ->
    hm_lexical_law_instance older key value w env c ->
    forall target,
    (forall k, k < h ->
      ranked_uniform k r n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      ranked_uniform k r n l target Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform_back h r n l target B env c p t.
Proof.
  intros h r n l source B env c p t older key value w D.
  induction D; intros Shape target IH;
    cbn [hm_lexical_law_instance] in Shape; try contradiction.
  destruct Shape as [Query [P Head]].
  apply RUB_rule; [exact H|].
  eapply hm_lexical_law_query_replay; [exact Query| |exact H0].
  intros ProofSource. apply (IH h); [lia|exact ProofSource].
Qed.

(** Всеобщий старый [let]-закон переносится вместе со свидетелем
    специализации. Его RHS рекурсивно обрабатывается на меньшей высоте
    и именно в сохранённом старом стеке. *)
Lemma hm_lexical_law_back_replay :
    forall h r n l source B (env : environment B) c p t older key,
    ranked_uniform_back h r n l source B env c p t ->
    hm_lexical_law older key env c ->
    forall target,
    (forall value, hm_ground_expression value -> forall w k, k < h ->
      ranked_uniform k r n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      ranked_uniform k r n l target Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform_back h r n l target B env c p t.
Proof.
  intros h r n l source B env c p t older key D.
  induction D; intros Shape target IH;
    cbn [hm_lexical_law] in Shape; try contradiction.
  destruct Shape as [value [Ground All]].
  eapply RUB_forall; [exact H|].
  eapply hm_lexical_law_instance_back_replay; [exact D|apply All|].
  intros k K ProofSource. eapply IH; [exact Ground| |exact ProofSource].
  lia.
Qed.

(** Вариант шага старого закона с заранее фиксированным значением RHS.
    Индукционная гипотеза используется именно для этого значения, без
    замены его другим existential-свидетелем лексической формы. *)
Lemma hm_lexical_law_at_back_replay :
    forall h r n l source B (env : environment B) c p t older key value,
    ranked_uniform_back h r n l source B env c p t ->
    hm_lexical_law_at older key value env c ->
    forall target,
    (forall w k, k < h ->
      ranked_uniform k r n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      ranked_uniform k r n l target Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform_back h r n l target B env c p t.
Proof.
  intros h r n l source B env c p t older key value D.
  induction D; intros Shape target IH;
    cbn [hm_lexical_law_at] in Shape; try contradiction.
  destruct Shape as [Ground Shape].
  eapply RUB_forall; [exact H|].
  eapply hm_lexical_law_instance_back_replay; [exact D|apply Shape|].
  intros k K ProofSource. eapply IH; [lia|exact ProofSource].
Qed.

(** Голова старого закона также связывает исключительно собственный ключ,
    независимо от его тела и выбранного универсального свидетеля. *)
Lemma hm_lexical_law_keyed : forall B (c : marked_clause B) env older key,
    hm_lexical_law older key env c -> hm_environment_keyed_tree key env c.
Proof.
  intros B c. destruct c; intros env older key H;
    cbn [hm_lexical_law hm_environment_keyed_tree] in *; try contradiction.
  destruct H as [value [Ground All]].
  intros w. eapply hm_lexical_law_instance_keyed. apply All.
Qed.

(** В любом упорядоченном стеке каждое замыкание имеет ключ, принадлежащий
    списку имён; никакого предположения о выводимости тела закона нет. *)
Lemma hm_lexical_stack_keyed : forall names stack,
    hm_lexical_stack names stack ->
    forall c, In c stack ->
      exists key, In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c).
Proof.
  intros names stack H. induction H; intros c0 Member; simpl in Member.
  - contradiction.
  - destruct Member as [<-|Member].
    + exists key. split; [now left|].
      destruct H1 as [F|L].
      * now apply hm_lexical_fact_tree_keyed.
      * now apply hm_lexical_law_keyed with (older := older).
    + destruct (IHhm_lexical_stack c0 Member) as [k [I K]].
      exists k. split; [now right|exact K].
Qed.

(** Замыкание обобщённого стека также имеет ключ среди его имён. *)
Lemma hm_lexical_incl_stack_keyed : forall names stack,
    hm_lexical_stack_incl names stack ->
    forall c, In c stack ->
      exists key, In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c).
Proof.
  intros names stack Stack. induction Stack; intros c0 Member; simpl in Member.
  - contradiction.
  - destruct Member as [<-|Member].
    + exists key. split; [now left|].
      destruct H0 as [Fact|[captured [Included Law]]].
      * now apply hm_lexical_fact_tree_keyed.
      * now apply hm_lexical_law_keyed with (older := captured).
    + destruct (IHStack c0 Member) as [k [I K]].
      exists k. split; [now right|exact K].
Qed.

(** Каждый ключ обобщённого стека представлен своим замыканием. *)
Lemma hm_lexical_incl_name_has_closure : forall names stack,
    hm_lexical_stack_incl names stack ->
    forall key, In key names ->
    exists c, In c stack /\
      hm_environment_keyed_tree key (marked_env c) (marked_body c).
Proof.
  intros names stack Stack. induction Stack; intros k Member; simpl in Member.
  - contradiction.
  - destruct Member as [<-|Member].
    + exists c. split; [now left|].
      destruct H0 as [Fact|[captured [Included Law]]].
      * now apply hm_lexical_fact_tree_keyed.
      * now apply hm_lexical_law_keyed with (older := captured).
    + destruct (IHStack k Member) as [d [I K]].
      exists d. split; [now right|exact K].
Qed.

(** Происхождение старого закона в обобщённом стеке сохраняет включение
    захваченного списка в полный текущий список имён. *)
Lemma hm_lexical_incl_stack_member_origin : forall names stack,
    hm_lexical_stack_incl names stack ->
    forall c, In c stack ->
    exists key, In key names /\
      (hm_lexical_fact_tree key (marked_env c) (marked_body c) \/
       exists captured, incl captured names /\
         hm_lexical_law captured key (marked_env c) (marked_body c)).
Proof.
  intros names stack Stack. induction Stack; intros c0 Member; simpl in Member.
  - contradiction.
  - destruct Member as [<-|Member].
    + exists key. split; [now left|].
      destruct H0 as [Fact|[captured [Included Law]]].
      * now left.
      * right. exists captured. split; [|exact Law].
        intros x X. right. now apply Included.
    + destruct (IHStack c0 Member) as [k [I Kind]].
      exists k. split; [now right|].
      destruct Kind as [Fact|[captured [Included Law]]].
      * now left.
      * right. exists captured. split; [|exact Law].
        intros x X. right. now apply Included.
Qed.

(** Каждый ключ упорядоченного стека действительно представлен своим
    замыканием; это обратное направление к [hm_lexical_stack_keyed]. *)
Lemma hm_lexical_stack_name_has_closure : forall names stack,
    hm_lexical_stack names stack ->
    forall key, In key names ->
    exists c, In c stack /\
      hm_environment_keyed_tree key (marked_env c) (marked_body c).
Proof.
  intros names stack Stack. induction Stack; intros k Member; simpl in Member.
  - contradiction.
  - destruct Member as [<-|Member].
    + exists c. split; [now left|]. destruct H0 as [F|L].
      * now apply hm_lexical_fact_tree_keyed.
      * now apply hm_lexical_law_keyed with (older := older).
    + destruct (IHStack k Member) as [d [I K]].
      exists d. split; [now right|exact K].
Qed.

(** В упорядоченном стеке каждый ключ попарно соответствует замыканию
    на той же позиции; это не использует равенство окружений. *)
Lemma hm_lexical_stack_aligned : forall names stack,
    hm_lexical_stack names stack ->
    Forall2 (fun key c =>
      hm_environment_keyed_tree key (marked_env c) (marked_body c)) names stack.
Proof.
  intros names stack Stack. induction Stack; constructor; auto.
  destruct H0 as [Fact|Law].
  - now apply hm_lexical_fact_tree_keyed.
  - now apply hm_lexical_law_keyed with (older := older).
Qed.

(** Синхронный префикс двух списков, связанных [Forall2], сохраняет
    соответствие каждого своего элемента некоторому ключу префикса. *)
Lemma hm_forall2_prefix_member :
    forall (A B : Type) (R : A -> B -> Prop) keys rest prefix suffix,
    length keys = length prefix ->
    Forall2 R (keys ++ rest) (prefix ++ suffix) ->
    forall c, In c prefix -> exists k, In k keys /\ R k c.
Proof.
  intros A B R keys. induction keys as [|k keys IH];
    intros rest prefix suffix Length Aligned c Member.
  - destruct prefix; simpl in *; [contradiction|discriminate].
  - destruct prefix as [|d prefix]; simpl in Length; [discriminate|].
    simpl in Member. simpl in Aligned.
    inversion Aligned; subst.
    destruct Member as [<-|Member].
    + exists k. split; [now left|assumption].
    + destruct (IH rest prefix suffix ltac:(lia) H4 c Member) as [x [I K]].
      exists x. split; [now right|exact K].
Qed.

(** Попарная различность конкатенации запрещает любое имя её префикса
    в хвосте. *)
Lemma hm_nodup_prefix_disjoint : forall (keys tail : list variable) key,
    NoDup (keys ++ tail) -> In key keys -> ~ In key tail.
Proof.
  induction keys as [|x keys IH]; intros tail key ND Member; simpl in *.
  - contradiction.
  - inversion ND as [|? ? Fresh Rest]; subst.
    destruct Member as [<-|Member].
    + intro I. apply Fresh. apply in_or_app. now right.
    + eapply IH; eauto.
Qed.

(** Все замыкания, стоящие перед выбранным старым законом, имеют ключи
    вне хвоста, захваченного этим законом. Это точное условие для
    рекурсивного применения replay к его RHS. *)
Lemma hm_lexical_prefix_disjoint :
    forall names stack prefix keys older suffix selected key,
    hm_lexical_stack names stack ->
    names = keys ++ key :: older ->
    stack = prefix ++ selected :: suffix ->
    length keys = length prefix ->
    forall c, In c prefix ->
      exists k, ~ In k older /\
        hm_environment_keyed_tree k (marked_env c) (marked_body c).
Proof.
  intros names stack prefix keys older suffix selected key Stack Names Context
    Length c Member.
  pose proof (hm_lexical_stack_keys_unique names stack Stack) as ND.
  pose proof (hm_lexical_stack_aligned names stack Stack) as Aligned.
  rewrite Names in ND, Aligned. rewrite Context in Aligned.
  destruct (hm_forall2_prefix_member variable marked_closure
    (fun k c => hm_environment_keyed_tree k (marked_env c) (marked_body c))
    keys (key :: older) prefix (selected :: suffix) Length Aligned c Member)
    as [k [InKeys K]].
  exists k. split; [|exact K].
  intro I. apply (hm_nodup_prefix_disjoint keys (key :: older) k ND InKeys).
  now right.
Qed.

(** Жёсткий ключ корректного замыкания расположен ниже границы и не выше
    текущего уровня. Кванторы рассматриваются с допустимым свидетелем
    [Cst 0], конъюнкция — по любой из своих непустых ветвей. *)
Lemma hm_keyed_tree_wf_key :
    forall B (c : marked_clause B) env key n l,
    environment_wf n l env -> clause_wf n l (erase_clause c) ->
    hm_environment_keyed_tree key env c ->
    fst key < n /\ snd key <= l.
Proof.
  intros B c. induction c; intros env key bound level E W K; simpl in *.
  - destruct K as [_ [u Head]].
    pose proof (instantiate_wf t env bound level (Con (EVar key) u)
      W E Head) as [Ids Scoped].
    split.
    + apply (Ids (fst key)). simpl. now left.
    + exact (proj1 Scoped).
  - destruct K as [_ [u Head]]. destruct W as [_ W].
    pose proof (instantiate_wf t env bound level (Con (EVar key) u)
      W E Head) as [Ids Scoped].
    split.
    + apply (Ids (fst key)). simpl. now left.
    + exact (proj1 Scoped).
  - eapply IHc with (env := extend_environment (Cst 0) env).
    + intros [b|]; simpl; [apply E|].
      split; [unfold ids_below; simpl; tauto|simpl; auto].
    + exact W.
    + apply K.
  - destruct W as [Wa Wb]. destruct K as [Ka Kb].
    eapply IHc1; eauto.
Qed.

(** Из корректности стека под [forall] следует свежесть следующего
    eigen-ключа относительно всех старых имён; никаких предположений о
    типах и областях значений подстановки не добавляется. *)
Lemma hm_lexical_stack_fresh_eigen :
    forall names stack n l,
    hm_lexical_stack names stack -> context_wf n l (erase_context stack) ->
    ~ In (n, S l) names.
Proof.
  intros names stack n l Stack WF InNames.
  destruct (hm_lexical_stack_name_has_closure names stack Stack (n, S l)
    InNames) as [c [Member Keyed]].
  assert (CWF : closure_wf n l (erase_closure c)).
  { apply Forall_forall with (x := erase_closure c) in WF; [exact WF|].
    now apply erase_context_member_forward. }
  destruct CWF as [Env Clause]. simpl in *.
  pose proof (hm_keyed_tree_wf_key _ _ _ _ _ _ Env Clause Keyed) as [Bound _].
  simpl in Bound. lia.
Qed.

(** Следующий eigen-параметр свеж и для обобщённого стека с подсредами
    в законах: это следует из корректности каждого его замыкания. *)
Lemma hm_lexical_incl_stack_fresh_eigen :
    forall names stack n l,
    hm_lexical_stack_incl names stack -> context_wf n l (erase_context stack) ->
    ~ In (n, S l) names.
Proof.
  intros names stack n l Stack WF InNames.
  destruct (hm_lexical_incl_name_has_closure names stack Stack (n, S l)
    InNames) as [c [Member Keyed]].
  assert (CWF : closure_wf n l (erase_closure c)).
  { apply Forall_forall with (x := erase_closure c) in WF; [exact WF|].
    now apply erase_context_member_forward. }
  destruct CWF as [Env Clause]. simpl in *.
  pose proof (hm_keyed_tree_wf_key _ _ _ _ _ _ Env Clause Keyed) as [Bound _].
  simpl in Bound. lia.
Qed.

(** Ни одно корректное локальное связывание полного текущего контекста
    не может иметь ключ нового eigen-параметра [forall]. Это сохраняет
    разделение старых и удаляемых клауз при входе под лямбду или [let]. *)
Lemma hm_wf_context_fresh_key :
    forall ctx c key n l,
    context_wf n l (erase_context ctx) -> In c ctx ->
    hm_environment_keyed_tree key (marked_env c) (marked_body c) ->
    key <> (n, S l).
Proof.
  intros ctx c key n l WF Member Keyed E. subst key.
  assert (CWF : closure_wf n l (erase_closure c)).
  { apply Forall_forall with (x := erase_closure c) in WF; [exact WF|].
    now apply erase_context_member_forward. }
  destruct CWF as [Env Clause]. simpl in *.
  pose proof (hm_keyed_tree_wf_key _ _ _ _ _ _ Env Clause Keyed) as [Bound _].
  simpl in Bound. lia.
Qed.

(** После [forall] удаляемые связывания остаются свежими и для нового
    имени в голове лексической среды. Корректность берётся из посылки
    рангового правила [RU_forall], а не предполагается для произвольного
    корня вывода. *)
Lemma hm_later_fresh_after_forall :
    forall n l later rest names,
    context_wf n l (erase_context (later ++ rest)) ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    forall c, In c later ->
      exists key, ~ In key ((n, S l) :: names) /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c).
Proof.
  intros n l later rest names WF Later c Member.
  destruct (Later c Member) as [key [Fresh Keyed]].
  exists key. split; [|exact Keyed].
  simpl. intros [Equal|Old]; [|now apply Fresh].
  eapply hm_wf_context_fresh_key; [exact WF| |exact Keyed|].
  - apply in_or_app. now left.
  - symmetry. exact Equal.
Qed.

(** Инвариант лексической формы при входе в тело лямбды: eigen-параметр
    действительно свеж для полного старого стека, его мономорфный факт
    становится сохраняемым кадром, а удаляемые связывания остаются свежими
    относительно расширенного стека. Корректность контекста берётся
    непосредственно из [RU_forall]. *)
Theorem hm_lambda_lexical_transition :
    forall n l rho later names stack B (env : environment B)
      (argtype : term (option B)),
    hm_lexical_stack names stack ->
    context_wf n l (erase_context
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))) ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    let key := (n, S l) in
    let localenv := extend_environment (EVar key) env in
    let local := {| marked_binders := option B;
      marked_body := MDAtom hm_binding (Con (BVar None) argtype);
      marked_env := localenv |} in
    hm_lexical_stack (key :: names) (local :: stack) /\
    (forall c, In c later ->
      exists k, ~ In k (key :: names) /\
        hm_environment_keyed_tree k (marked_env c) (marked_body c)).
Proof.
  intros n l rho later names stack B env argtype Stack WF Later. cbn zeta.
  assert (StackWF : context_wf n l (erase_context stack)).
  { unfold erase_context in *. repeat rewrite map_app in WF.
    apply Forall_app in WF as [_ Rest]. apply Forall_app in Rest as [W _].
    exact W. }
  split.
  - eapply hm_lexical_push_lambda with (b := None); [exact Stack| |reflexivity].
    now apply hm_lexical_stack_fresh_eigen with (stack := stack) (l := l).
  - eapply hm_later_fresh_after_forall; eauto.
Qed.

(** Тот же переход для усиленного стека: в его старых законах могут
    сохраняться произвольные подсреды полного списка имён. *)
Theorem hm_lambda_incl_lexical_transition :
    forall n l rho later names stack B (env : environment B)
      (argtype : term (option B)),
    hm_lexical_stack_incl names stack ->
    context_wf n l (erase_context
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))) ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    let key := (n, S l) in
    let localenv := extend_environment (EVar key) env in
    let local := {| marked_binders := option B;
      marked_body := MDAtom hm_binding (Con (BVar None) argtype);
      marked_env := localenv |} in
    hm_lexical_stack_incl (key :: names) (local :: stack) /\
    (forall c, In c later ->
      exists k, ~ In k (key :: names) /\
        hm_environment_keyed_tree k (marked_env c) (marked_body c)).
Proof.
  intros n l rho later names stack B env argtype Stack WF Later. cbn zeta.
  assert (StackWF : context_wf n l (erase_context stack)).
  { unfold erase_context in *. repeat rewrite map_app in WF.
    apply Forall_app in WF as [_ Rest]. apply Forall_app in Rest as [W _].
    exact W. }
  split.
  - apply hm_lexical_incl_push_fact; [exact Stack| |].
    + now apply hm_lexical_incl_stack_fresh_eigen with (stack := stack) (l := l).
    + simpl. split; [reflexivity|]. eexists. reflexivity.
  - eapply hm_later_fresh_after_forall; eauto.
Qed.

(** Сохранение обобщённой грамматики при вводе закона [let], который
    захватывает текущую сохранённую подсреду. Свежесть eigen-имени и
    позднего сегмента следует из той же корректности [RU_forall]. *)
Theorem hm_let_incl_lexical_transition :
    forall n l rho later names stack captured local,
    hm_lexical_stack_incl names stack -> incl captured names ->
    context_wf n l (erase_context
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))) ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    hm_lexical_law captured (n, S l) (marked_env local) (marked_body local) ->
    hm_lexical_stack_incl ((n, S l) :: names) (local :: stack) /\
    (forall c, In c later ->
      exists k, ~ In k ((n, S l) :: names) /\
        hm_environment_keyed_tree k (marked_env c) (marked_body c)).
Proof.
  intros n l rho later names stack captured local Stack Included WF Later Law.
  assert (StackWF : context_wf n l (erase_context stack)).
  { unfold erase_context in *. repeat rewrite map_app in WF.
    apply Forall_app in WF as [_ Rest]. apply Forall_app in Rest as [W _].
    exact W. }
  split.
  - eapply hm_lexical_incl_push_law; [exact Stack| |exact Included|exact Law].
    now apply hm_lexical_incl_stack_fresh_eigen with (stack := stack) (l := l).
  - eapply hm_later_fresh_after_forall; eauto.
Qed.

(** Происхождение любого старого замыкания восстанавливает его ключ,
    точный сохранённый хвост имён и синхронное разбиение лексического
    контекста. Это позволяет при рекурсии по старому закону считать все
    более новые кадры временно поздними, не теряя старых замыканий. *)
Lemma hm_lexical_stack_member_origin : forall names stack,
    hm_lexical_stack names stack ->
    forall selected, In selected stack ->
    exists prefix keys older suffix key,
      names = keys ++ key :: older /\
      stack = prefix ++ selected :: suffix /\
      length keys = length prefix /\
      hm_lexical_stack older suffix /\ ~ In key older /\
      (hm_lexical_fact_tree key (marked_env selected) (marked_body selected) \/
       hm_lexical_law older key (marked_env selected) (marked_body selected)).
Proof.
  intros names stack Stack. induction Stack; intros selected Member.
  - contradiction.
  - simpl in Member. destruct Member as [<-|Member].
    + exists [], [], older, stack, key. simpl. repeat split; auto.
    + destruct (IHStack selected Member)
        as [prefix [keys [older' [suffix [key' [Names [Context
          [Lengths [Tail [Fresh Kind]]]]]]]]]].
      exists (c :: prefix), (key :: keys), older', suffix, key'.
      simpl. subst older stack. repeat split; auto.
Qed.

(** Для рекурсии в RHS выбранного старого закона исходный поздний сегмент
    и все кадры вплоть до самого закона являются поздними относительно
    его сохранённого хвоста. Это чистое свойство происхождения, не
    требующее успешного вывода или ограничений на типы. *)
Lemma hm_lexical_law_reclassify_later :
    forall names stack later prefix keys older suffix selected key,
    hm_lexical_stack names stack ->
    names = keys ++ key :: older ->
    stack = prefix ++ selected :: suffix ->
    length keys = length prefix -> ~ In key older ->
    hm_lexical_law older key (marked_env selected) (marked_body selected) ->
    (forall c, In c later ->
      exists k, ~ In k names /\
        hm_environment_keyed_tree k (marked_env c) (marked_body c)) ->
    forall c, In c (later ++ prefix ++ [selected]) ->
      exists k, ~ In k older /\
        hm_environment_keyed_tree k (marked_env c) (marked_body c).
Proof.
  intros names stack later prefix keys older suffix selected key Stack Names
    Context Length Fresh Law Later c Member.
  apply in_app_or in Member. destruct Member as [L|Rest].
  - destruct (Later c L) as [k [NotNames K]].
    exists k. split; [|exact K]. intro I. apply NotNames.
    rewrite Names. apply in_or_app. right. now right.
  - apply in_app_or in Rest. destruct Rest as [P|Last].
    + eapply hm_lexical_prefix_disjoint; eauto.
    + simpl in Last. destruct Last as [<-|[]].
      exists key. split; [exact Fresh|].
      now apply hm_lexical_law_keyed with (older := older).
Qed.

(** Взаимный индукционный шаг для любого выбранного старого замыкания.
    Фактная схема переносится непосредственно; для закона используется
    гипотеза о типизации его сохранённого хвоста на меньшей высоте.
    Условие [IH] не является свойством семейства состояний и не утверждает
    существования ответов: это явно выделенная индукционная гипотеза. *)
Lemma hm_lexical_member_back_replay :
    forall h r n l source target names stack selected p t,
    hm_lexical_stack names stack -> In selected stack ->
    ranked_uniform_back h r n l source (marked_binders selected)
      (marked_env selected) (marked_body selected) p t ->
    (forall older suffix, hm_lexical_stack older suffix ->
      forall value, hm_ground_expression value -> forall w k, k < h ->
      ranked_uniform k r n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      ranked_uniform k r n l target Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform_back h r n l target (marked_binders selected)
      (marked_env selected) (marked_body selected) p t.
Proof.
  intros h r n l source target names stack selected p t Stack Member D IH.
  destruct (hm_lexical_stack_member_origin names stack Stack selected Member)
    as [prefix [keys [older [suffix [key [Names [Context
      [Lengths [Tail [Fresh Kind]]]]]]]]]].
  destruct Kind as [Fact|Law].
  - eapply hm_lexical_fact_tree_back_replay; eauto.
  - eapply hm_lexical_law_back_replay; [exact D|exact Law|].
    intros value Ground w k Less Body.
    eapply IH; eauto.
Qed.

(** Более точная индукционная формулировка: RHS любого старого закона
    использует лишь имена полного текущего стека. Остальные его кадры
    сохраняются в обоих контекстах; совпадение сохранённого списка имён
    со всем стеком не требуется. *)
Lemma hm_lexical_member_back_replay_incl :
    forall h r n l source target names stack selected p t,
    hm_lexical_stack names stack -> In selected stack ->
    ranked_uniform_back h r n l source (marked_binders selected)
      (marked_env selected) (marked_body selected) p t ->
    (forall older, incl older names ->
      forall value, hm_ground_expression value -> forall w k, k < h ->
      ranked_uniform k r n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      ranked_uniform k r n l target Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform_back h r n l target (marked_binders selected)
      (marked_env selected) (marked_body selected) p t.
Proof.
  intros h r n l source target names stack selected p t Stack Member D IH.
  destruct (hm_lexical_stack_member_origin names stack Stack selected Member)
    as [prefix [keys [older [suffix [key [Names [Context
      [Lengths [Tail [Fresh Kind]]]]]]]]]].
  destruct Kind as [Fact|Law].
  - eapply hm_lexical_fact_tree_back_replay; eauto.
  - eapply hm_lexical_law_back_replay; [exact D|exact Law|].
    intros value Ground w k Less Body.
    eapply IH; [|exact Ground|exact Less|exact Body].
    intros x InOlder. rewrite Names. apply in_or_app. right. now right.
Qed.

(** Взаимный шаг для обобщённого стека: при выборе старого закона его
    фактически захваченная подсреда передаётся индукционной гипотезе. *)
Lemma hm_lexical_incl_member_back_replay :
    forall h r n l source target names stack selected p t,
    hm_lexical_stack_incl names stack -> In selected stack ->
    ranked_uniform_back h r n l source (marked_binders selected)
      (marked_env selected) (marked_body selected) p t ->
    (forall captured, incl captured names ->
      forall value, hm_ground_expression value -> forall w k, k < h ->
      ranked_uniform k r n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names captured) w)) ->
      ranked_uniform k r n l target Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names captured) w))) ->
    ranked_uniform_back h r n l target (marked_binders selected)
      (marked_env selected) (marked_body selected) p t.
Proof.
  intros h r n l source target names stack selected p t Stack Member D IH.
  destruct (hm_lexical_incl_stack_member_origin names stack Stack selected Member)
    as [key [InNames [Fact|[captured [Included Law]]]]].
  - eapply hm_lexical_fact_tree_back_replay; eauto.
  - eapply hm_lexical_law_back_replay; [exact D|exact Law|].
    intros value Ground w k Less Body.
    eapply IH; eauto.
Qed.

(** Ни одно замыкание исходной программы после произвольной подстановки
    не выводит локальный предикат [binding]. *)
Lemma hm_static_no_binding_back :
    forall rho c h r n l ctx t,
    In c (marked_solution_context rho (marked_translate_context hm_context)) ->
    ~ ranked_uniform_back h r n l ctx (marked_binders c) (marked_env c)
        (marked_body c) hm_binding t.
Proof.
  intros rho c h r n l ctx t Member D.
  unfold marked_solution_context, marked_translate_context, hm_context in Member.
  repeat rewrite map_map in Member.
  apply in_map_iff in Member. destruct Member as [d [E Program]].
  subst c.
  change (ranked_uniform_back h r n l ctx Empty_set
    (solution_environment rho closed_environment)
    (marked_solution_clause rho (marked_translate_clause d)) hm_binding t) in D.
  exact (hm_program_solution_no_binding_back d h r n l ctx
    (solution_environment rho closed_environment) rho t Program D).
Qed.

(** Типизация в лексическом HM-контексте всегда выбирает одну из
    статических программных клауз: ни поздние, ни старые локальные
    связывания не имеют головы [typeof]. Возвращаются точные высота и
    ранг сфокусированной цепочки; форма выражения не ограничивается. *)
Lemma hm_lexical_typeof_static_focus :
    forall h r n l rho later names stack B (env : environment B) t,
    hm_lexical_stack names stack ->
    (forall c, In c later ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_typeof t) ->
    exists hb selected, h = S hb /\
      In selected (marked_solution_context rho (marked_translate_context hm_context)) /\
      ranked_uniform_back hb r n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        (marked_binders selected) (marked_env selected) (marked_body selected)
        hm_typeof (instantiate env t).
Proof.
  intros h r n l rho later names stack B env t Stack Later D.
  pose proof (hm_ranked_atomic_focus h r n l
    (later ++ stack ++ marked_solution_context rho (marked_translate_context hm_context))
    B env (MGAtom hm_typeof t) D) as Focus.
  simpl in Focus. destruct Focus as [hb [c [Height [Member Back]]]].
  apply in_app_or in Member. destruct Member as [L|Rest].
  - destruct (Later c L) as [key K]. exfalso.
    eapply hm_environment_keyed_tree_no_lookup; [exact K|now right|exact Back].
  - apply in_app_or in Rest. destruct Rest as [S|P].
    + destruct (hm_lexical_stack_keyed names stack Stack c S) as [key [_ K]].
      exfalso.
      eapply hm_environment_keyed_tree_no_lookup; [exact K|now right|exact Back].
    + exists hb, c. auto.
Qed.

(** Семь статических клауз с головным предикатом типизации, в порядке
    исходной программы. *)
Definition hm_typing_clauses : list (RF.clause Empty_set) :=
  [type_int; type_bool; type_var; type_lam; type_app; type_pair; type_let].

(** Нефактные клаузы типизации; каждая состоит из конечного телескопа и
    одного правила. *)
Definition hm_typing_rule_clauses : list (RF.clause Empty_set) :=
  [type_var; type_lam; type_app; type_pair; type_let].

(** После произвольной подстановки каждая нефактная клауза программы
    имеет телескоп с головным предикатом [typeof]. Свидетели кванторов
    остаются произвольными термами полной алгебры. *)
Lemma hm_typing_rule_guarded_spine :
    forall d rho (env : environment Empty_set),
    In d hm_typing_rule_clauses ->
    hm_ranked_guarded_spine
      (fun B (e : environment B) (g : marked_goal B) p (head : term B) =>
        p = hm_typeof)
      env (marked_solution_clause rho (marked_translate_clause d)).
Proof.
  intros d rho env Member.
  unfold hm_typing_rule_clauses in Member. simpl in Member.
  repeat destruct Member as [E|Member]; try contradiction; subst d;
    cbn [marked_solution_clause marked_translate_clause type_var type_lam
      type_app type_pair type_let hm_ranked_guarded_spine];
    intros; reflexivity.
Qed.

(** Обратный вывод предиката [typeof] не может использовать ни одну из двух
    клауз поиска; поэтому выбранная клауза находится в списке типизации. *)
Lemma hm_program_typeof_clause :
    forall d rho h r n l ctx (env : environment Empty_set) t,
    In d hm_program ->
    ranked_uniform_back h r n l ctx Empty_set env
      (marked_solution_clause rho (marked_translate_clause d)) hm_typeof t ->
    In d hm_typing_clauses.
Proof.
  intros d rho h r n l ctx env t Program Back.
  unfold hm_program in Program. simpl in Program.
  destruct Program as [E|[E|Rest]].
  - subst d. apply hm_marked_back_head in Back.
    rewrite hm_marked_heads_solution in Back. simpl in Back.
    unfold hm_lookup, hm_typeof in Back. simpl in Back. intuition discriminate.
  - subst d. apply hm_marked_back_head in Back.
    rewrite hm_marked_heads_solution in Back. simpl in Back.
    unfold hm_lookup, hm_typeof in Back. simpl in Back. intuition discriminate.
  - exact Rest.
Qed.

(** Сфокусированная типизация раскрывает точную исходную клаузу HM и
    сохраняет всё окружение выбранного замыкания при любой подстановке. *)
Lemma hm_lexical_typeof_program_focus :
    forall h r n l rho later names stack B (env : environment B) t,
    hm_lexical_stack names stack ->
    (forall c, In c later ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_typeof t) ->
    exists hb d, h = S hb /\ In d hm_typing_clauses /\
      ranked_uniform_back hb r n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set (solution_environment rho closed_environment)
        (marked_solution_clause rho (marked_translate_clause d))
        hm_typeof (instantiate env t).
Proof.
  intros h r n l rho later names stack B env t Stack Later D.
  destruct (hm_lexical_typeof_static_focus h r n l rho later names stack
    B env t Stack Later D) as [hb [selected [Height [Member Back]]]].
  unfold marked_solution_context, marked_translate_context, hm_context in Member.
  repeat rewrite map_map in Member.
  apply in_map_iff in Member. destruct Member as [d [E Program]]. subst selected.
  change (ranked_uniform_back hb r n l
    (later ++ stack ++
      marked_solution_context rho (marked_translate_context hm_context))
    Empty_set (solution_environment rho closed_environment)
    (marked_solution_clause rho (marked_translate_clause d))
    hm_typeof (instantiate env t)) in Back.
  exists hb, d. split; [exact Height|]. split.
  - eapply hm_program_typeof_clause; eauto.
  - exact Back.
Qed.

(** Выделение статического фокуса сохраняется для обобщённого стека,
    в котором законы могут захватывать собственные подсреды. *)
Lemma hm_lexical_incl_typeof_program_focus :
    forall h r n l rho later names stack B (env : environment B) t,
    hm_lexical_stack_incl names stack ->
    (forall c, In c later ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_typeof t) ->
    exists hb d, h = S hb /\ In d hm_typing_clauses /\
      ranked_uniform_back hb r n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set (solution_environment rho closed_environment)
        (marked_solution_clause rho (marked_translate_clause d))
        hm_typeof (instantiate env t).
Proof.
  intros h r n l rho later names stack B env t Stack Later D.
  pose proof (hm_ranked_atomic_focus h r n l
    (later ++ stack ++ marked_solution_context rho (marked_translate_context hm_context))
    B env (MGAtom hm_typeof t) D) as Focus.
  simpl in Focus. destruct Focus as [hb [selected [Height [Member Back]]]].
  apply in_app_or in Member. destruct Member as [L|Rest].
  - destruct (Later selected L) as [key K]. exfalso.
    eapply hm_environment_keyed_tree_no_lookup; [exact K|now right|exact Back].
  - apply in_app_or in Rest. destruct Rest as [S|P].
    + destruct (hm_lexical_incl_stack_keyed names stack Stack selected S)
        as [key [_ K]].
      exfalso.
      eapply hm_environment_keyed_tree_no_lookup; [exact K|now right|exact Back].
    + change (In selected (map (fun d =>
        marked_solution_closure rho (marked_translate_closure
          {| RF.closure_binders := Empty_set; RF.closure_clause := d;
             RF.closure_env := closed_environment |})) hm_program)) in P.
      apply in_map_iff in P. destruct P as [d [E Program]]. subst selected.
      change (ranked_uniform_back hb r n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set (solution_environment rho closed_environment)
        (marked_solution_clause rho (marked_translate_clause d))
        hm_typeof (instantiate env t)) in Back.
      exists hb, d. split; [exact Height|]. split.
      * eapply hm_program_typeof_clause; eauto.
      * exact Back.
Qed.

(** Замыкание статической клаузы после перевода и решения; окружение
    сохраняется в точности так же, как в контексте общего контракта. *)
Definition hm_static_solved_closure (rho : variable -> runtime_term)
    (d : RF.clause Empty_set) : marked_closure :=
  marked_solution_closure rho (marked_translate_closure
    {| RF.closure_binders := Empty_set;
       RF.closure_clause := d; RF.closure_env := closed_environment |}).

(** Каждая клауза исходной программы сохраняется в её решённом контексте. *)
Lemma hm_static_solved_closure_member : forall rho d,
    In d hm_program ->
    In (hm_static_solved_closure rho d)
      (marked_solution_context rho (marked_translate_context hm_context)).
Proof.
  intros rho d Member.
  unfold marked_solution_context, marked_translate_context, hm_context.
  repeat rewrite map_map. apply in_map_iff.
  exists d. split; [reflexivity|exact Member].
Qed.

(** Если выбранная клауза типизации фактная, её полная обратная цепочка
    переносится при удалении префикса без индукционной гипотезы. *)
Lemma hm_static_fact_typeof_replay :
    forall hb r n l rho later stack value names typ d,
    In d hm_program ->
    hm_marked_fact_only (marked_solution_clause rho (marked_translate_clause d)) ->
    ranked_uniform_back hb r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause d))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names names) typ)) ->
    ranked_uniform (S hb) r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) typ)).
Proof.
  intros hb r n l rho later stack value names typ d Program Fact Back.
  eapply RU_atom with (c := hm_static_solved_closure rho d).
  - apply in_or_app. right. now apply hm_static_solved_closure_member.
  - change (ranked_uniform_back hb r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause d))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names names) typ))).
    eapply hm_marked_fact_only_back_replay; eauto.
Qed.

(** Перенесённая обратная цепочка исходной клаузы возвращается к
    соответствующему атому типизации в старом контексте. *)
Lemma hm_static_typeof_from_back :
    forall hb r n l rho stack value names typ d,
    In d hm_program ->
    ranked_uniform_back hb r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause d))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names names) typ)) ->
    ranked_uniform (S hb) r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) typ)).
Proof.
  intros hb r n l rho stack value names typ d Program Back.
  eapply RU_atom with (c := hm_static_solved_closure rho d).
  - apply in_or_app. right. now apply hm_static_solved_closure_member.
  - exact Back.
Qed.

(** Полный индукционный случай атома старого связывания. Ветвь статической
    программы исключена, более поздняя клауза исключена свежестью ключа,
    а выбранная старая схема или закон переносится через рекурсивную
    гипотезу для сохранённого им хвоста. *)
Theorem hm_lexical_binding_replay :
    forall h r n l rho later names stack index oldkey ty,
    hm_lexical_stack names stack -> nth_error names index = Some oldkey ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall older suffix, hm_lexical_stack older suffix ->
      forall value, hm_ground_expression value -> forall w k, k < h ->
      ranked_uniform k r n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      ranked_uniform k r n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment (MGAtom hm_binding (Con (EVar oldkey) ty)) ->
    ranked_uniform h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment (MGAtom hm_binding (Con (EVar oldkey) ty)).
Proof.
  intros h r n l rho later names stack index oldkey ty Stack N Later IH D.
  destruct (hm_old_binding_focus later
    (stack ++ marked_solution_context rho (marked_translate_context hm_context))
    names index oldkey ty h r n l N Later D)
    as [hb [selected [Height [Member Back]]]].
  apply in_app_or in Member. destruct Member as [Old|Static].
  - assert (Back' : ranked_uniform_back hb r n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        (marked_binders selected) (marked_env selected) (marked_body selected)
        hm_binding (Con (EVar oldkey) ty)).
    { eapply hm_lexical_member_back_replay; [exact Stack|exact Old|exact Back|].
      intros older suffix Tail value Ground w k Less Body.
      eapply IH; [exact Tail|exact Ground| |exact Body]. lia. }
    subst h. eapply RU_atom with (c := selected).
    + apply in_or_app. now left.
    + rewrite instantiate_runtime. exact Back'.
  - exfalso. eapply hm_static_no_binding_back; eauto.
Qed.

(** Усиленный случай [binding] для сохранённой подсреды полного стека.
    Более новые кадры старого стека не удаляются; они могут быть нужны
    для последующих подцелей, но не совпадают с выбранным ключом. *)
Theorem hm_lexical_binding_replay_incl :
    forall h r n l rho later names stack saved index oldkey ty,
    hm_lexical_stack names stack -> incl saved names ->
    nth_error saved index = Some oldkey ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall older, incl older names ->
      forall value, hm_ground_expression value -> forall w k, k < h ->
      ranked_uniform k r n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      ranked_uniform k r n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment (MGAtom hm_binding (Con (EVar oldkey) ty)) ->
    ranked_uniform h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment (MGAtom hm_binding (Con (EVar oldkey) ty)).
Proof.
  intros h r n l rho later names stack saved index oldkey ty
    Stack Included N Later IH D.
  assert (LaterSaved : forall c, In c later ->
    exists key, ~ In key saved /\
      hm_environment_keyed_tree key (marked_env c) (marked_body c)).
  { intros c I. destruct (Later c I) as [key [Fresh Keyed]].
    exists key. split; [|exact Keyed]. intro K. apply Fresh, Included, K. }
  destruct (hm_old_binding_focus later
    (stack ++ marked_solution_context rho (marked_translate_context hm_context))
    saved index oldkey ty h r n l N LaterSaved D)
    as [hb [selected [Height [Member Back]]]].
  apply in_app_or in Member. destruct Member as [Old|Static].
  - assert (Back' : ranked_uniform_back hb r n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        (marked_binders selected) (marked_env selected) (marked_body selected)
        hm_binding (Con (EVar oldkey) ty)).
    { eapply hm_lexical_member_back_replay_incl; [exact Stack|exact Old|exact Back|].
      intros older Sub value Ground w k Less Body.
      eapply IH; [exact Sub|exact Ground| |exact Body]. lia. }
    subst h. eapply RU_atom with (c := selected).
    + apply in_or_app. now left.
    + rewrite instantiate_runtime. exact Back'.
  - exfalso. eapply hm_static_no_binding_back; eauto.
Qed.

(** Случай [binding] для обобщённой грамматики стеков, включающей
    вложенные законы с захватом подсреды. Выводится из индукционной
    гипотезы для всех сохранённых списков, включённых в полный стек. *)
Theorem hm_lexical_incl_binding_replay :
    forall h r n l rho later names stack saved index oldkey ty,
    hm_lexical_stack_incl names stack -> incl saved names ->
    nth_error saved index = Some oldkey ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall captured, incl captured names ->
      forall value, hm_ground_expression value -> forall w k, k < h ->
      ranked_uniform k r n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names captured) w)) ->
      ranked_uniform k r n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names captured) w))) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment (MGAtom hm_binding (Con (EVar oldkey) ty)) ->
    ranked_uniform h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment (MGAtom hm_binding (Con (EVar oldkey) ty)).
Proof.
  intros h r n l rho later names stack saved index oldkey ty
    Stack Included N Later IH D.
  assert (LaterSaved : forall c, In c later ->
    exists key, ~ In key saved /\
      hm_environment_keyed_tree key (marked_env c) (marked_body c)).
  { intros c I. destruct (Later c I) as [key [Fresh Keyed]].
    exists key. split; [|exact Keyed]. intro K. apply Fresh, Included, K. }
  destruct (hm_old_binding_focus later
    (stack ++ marked_solution_context rho (marked_translate_context hm_context))
    saved index oldkey ty h r n l N LaterSaved D)
    as [hb [selected [Height [Member Back]]]].
  apply in_app_or in Member. destruct Member as [Old|Static].
  - assert (Back' : ranked_uniform_back hb r n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        (marked_binders selected) (marked_env selected) (marked_body selected)
        hm_binding (Con (EVar oldkey) ty)).
    { eapply hm_lexical_incl_member_back_replay;
        [exact Stack|exact Old|exact Back|].
      intros captured Sub value Ground w k Less Body.
      eapply IH; [exact Sub|exact Ground| |exact Body]. lia. }
    subst h. eapply RU_atom with (c := selected).
    + apply in_or_app. now left.
    + rewrite instantiate_runtime. exact Back'.
  - exfalso. eapply hm_static_no_binding_back; eauto.
Qed.

(** Взаимный индукционный шаг переменной: обе ветви настоящей клаузной
    посылки — поиск и связывание — переносятся в старый контекст. Индекс,
    имена и тип могут храниться в произвольном зависимом окружении;
    сравниваются лишь их раскрытые runtime-значения. *)
Theorem hm_lexical_variable_branches_replay :
    forall hl rl hb rb n l rho later names stack B (env : environment B)
      index (idx ns name ty : term B),
    hm_lexical_stack names stack ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    instantiate env idx = hm_index index ->
    instantiate env ns = hm_names names ->
    (forall older suffix, hm_lexical_stack older suffix ->
      forall value, hm_ground_expression value -> forall w k, k < hb ->
      ranked_uniform k rb n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      ranked_uniform k rb n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform hl rl n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup (args3 idx ns name)) ->
    ranked_uniform hb rb n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_binding (Con name ty)) ->
    ranked_uniform hl rl n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup (args3 idx ns name)) /\
    ranked_uniform hb rb n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_binding (Con name ty)).
Proof.
  intros hl rl hb rb n l rho later names stack B env index idx ns name ty
    Stack Later Index Names IH Lookup Binding.
  assert (Context : hm_lookup_context_spec
    (later ++ stack ++
      marked_solution_context rho (marked_translate_context hm_context))).
  { intros c Member. apply in_app_or in Member. destruct Member as [L|Rest].
    - destruct (Later c L) as [key [_ K]].
      now apply hm_keyed_tree_lookup_spec with (key := key).
    - apply in_app_or in Rest. destruct Rest as [S|P].
      + destruct (hm_lexical_stack_keyed names stack Stack c S) as [key [_ K]].
        now apply hm_keyed_tree_lookup_spec with (key := key).
      + now apply hm_context_lookup_spec with (rho := rho). }
  pose proof (hm_ranked_lookup_syntax hl rl n l
    (later ++ stack ++
      marked_solution_context rho (marked_translate_context hm_context))
    B env idx ns name Context Lookup) as Found.
  rewrite Index, Names in Found.
  apply hm_lookup_encoded_iff in Found as [oldkey [Nth Name]].
  split.
  - eapply hm_lexical_lookup_replay; [| |exact Lookup].
    + intros c I. destruct (Later c I) as [key [_ K]]. now exists key.
    + intros c I.
      destruct (hm_lexical_stack_keyed names stack Stack c I) as [key [_ K]].
      now exists key.
  - assert (ArgEq : instantiate env (Con name ty) =
      instantiate closed_environment (Con (EVar oldkey) (instantiate env ty))).
    { simpl. rewrite Name. now rewrite instantiate_runtime. }
    assert (Closed : ranked_uniform hb rb n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar oldkey) (instantiate env ty)))).
    { eapply hm_ranked_atom_instantiate_transport; eauto. }
    assert (Replayed : ranked_uniform hb rb n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar oldkey) (instantiate env ty)))).
    { eapply hm_lexical_binding_replay; eauto. }
    eapply hm_ranked_atom_instantiate_transport; [symmetry; exact ArgEq|exact Replayed].
Qed.

(** Тот же случай переменной для произвольного списка сохранённых имён,
    включённого в полный стек. Он покрывает тело старого [let] и при этом
    сохраняет более новые локальные кадры в целевом контексте. *)
Theorem hm_lexical_variable_branches_replay_incl :
    forall hl rl hb rb n l rho later names stack saved B (env : environment B)
      index (idx ns name ty : term B),
    hm_lexical_stack names stack -> incl saved names ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    instantiate env idx = hm_index index ->
    instantiate env ns = hm_names saved ->
    (forall older, incl older names ->
      forall value, hm_ground_expression value -> forall w k, k < hb ->
      ranked_uniform k rb n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      ranked_uniform k rb n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform hl rl n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup (args3 idx ns name)) ->
    ranked_uniform hb rb n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_binding (Con name ty)) ->
    ranked_uniform hl rl n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup (args3 idx ns name)) /\
    ranked_uniform hb rb n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_binding (Con name ty)).
Proof.
  intros hl rl hb rb n l rho later names stack saved B env index idx ns name ty
    Stack Included Later Index Names IH Lookup Binding.
  assert (Context : hm_lookup_context_spec
    (later ++ stack ++
      marked_solution_context rho (marked_translate_context hm_context))).
  { intros c Member. apply in_app_or in Member. destruct Member as [L|Rest].
    - destruct (Later c L) as [key [_ K]].
      now apply hm_keyed_tree_lookup_spec with (key := key).
    - apply in_app_or in Rest. destruct Rest as [S|P].
      + destruct (hm_lexical_stack_keyed names stack Stack c S) as [key [_ K]].
        now apply hm_keyed_tree_lookup_spec with (key := key).
      + now apply hm_context_lookup_spec with (rho := rho). }
  pose proof (hm_ranked_lookup_syntax hl rl n l
    (later ++ stack ++
      marked_solution_context rho (marked_translate_context hm_context))
    B env idx ns name Context Lookup) as Found.
  rewrite Index, Names in Found.
  apply hm_lookup_encoded_iff in Found as [oldkey [Nth Name]].
  split.
  - eapply hm_lexical_lookup_replay; [| |exact Lookup].
    + intros c I. destruct (Later c I) as [key [_ K]]. now exists key.
    + intros c I.
      destruct (hm_lexical_stack_keyed names stack Stack c I) as [key [_ K]].
      now exists key.
  - assert (ArgEq : instantiate env (Con name ty) =
      instantiate closed_environment (Con (EVar oldkey) (instantiate env ty))).
    { simpl. rewrite Name. now rewrite instantiate_runtime. }
    assert (Closed : ranked_uniform hb rb n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar oldkey) (instantiate env ty)))).
    { eapply hm_ranked_atom_instantiate_transport; eauto. }
    assert (Replayed : ranked_uniform hb rb n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar oldkey) (instantiate env ty)))).
    { eapply hm_lexical_binding_replay_incl; eauto. }
    eapply hm_ranked_atom_instantiate_transport; [symmetry; exact ArgEq|exact Replayed].
Qed.

(** Индукционный случай переменной для обобщённого стека и сохранённой
    подсреды, с произвольным зависимым окружением открытой клаузы. *)
Theorem hm_lexical_incl_variable_replay :
    forall hl rl hb rb n l rho later names stack saved B (env : environment B)
      index (idx ns name ty : term B),
    hm_lexical_stack_incl names stack -> incl saved names ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    instantiate env idx = hm_index index ->
    instantiate env ns = hm_names saved ->
    (forall captured, incl captured names ->
      forall value, hm_ground_expression value -> forall w k, k < hb ->
      ranked_uniform k rb n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names captured) w)) ->
      ranked_uniform k rb n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names captured) w))) ->
    ranked_uniform hl rl n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup (args3 idx ns name)) ->
    ranked_uniform hb rb n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_binding (Con name ty)) ->
    ranked_uniform hl rl n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup (args3 idx ns name)) /\
    ranked_uniform hb rb n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_binding (Con name ty)).
Proof.
  intros hl rl hb rb n l rho later names stack saved B env index idx ns name ty
    Stack Included Later Index Names IH Lookup Binding.
  assert (Context : hm_lookup_context_spec
    (later ++ stack ++
      marked_solution_context rho (marked_translate_context hm_context))).
  { intros c Member. apply in_app_or in Member. destruct Member as [L|Rest].
    - destruct (Later c L) as [key [_ K]].
      now apply hm_keyed_tree_lookup_spec with (key := key).
    - apply in_app_or in Rest. destruct Rest as [S|P].
      + destruct (hm_lexical_incl_stack_keyed names stack Stack c S)
          as [key [_ K]].
        now apply hm_keyed_tree_lookup_spec with (key := key).
      + now apply hm_context_lookup_spec with (rho := rho). }
  pose proof (hm_ranked_lookup_syntax hl rl n l
    (later ++ stack ++
      marked_solution_context rho (marked_translate_context hm_context))
    B env idx ns name Context Lookup) as Found.
  rewrite Index, Names in Found.
  apply hm_lookup_encoded_iff in Found as [oldkey [Nth Name]].
  split.
  - eapply hm_lexical_lookup_replay; [| |exact Lookup].
    + intros c I. destruct (Later c I) as [key [_ K]]. now exists key.
    + intros c I.
      destruct (hm_lexical_incl_stack_keyed names stack Stack c I)
        as [key [_ K]].
      now exists key.
  - assert (ArgEq : instantiate env (Con name ty) =
      instantiate closed_environment (Con (EVar oldkey) (instantiate env ty))).
    { simpl. rewrite Name. now rewrite instantiate_runtime. }
    assert (Closed : ranked_uniform hb rb n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar oldkey) (instantiate env ty)))).
    { eapply hm_ranked_atom_instantiate_transport; eauto. }
    assert (Replayed : ranked_uniform hb rb n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar oldkey) (instantiate env ty)))).
    { eapply hm_lexical_incl_binding_replay; eauto. }
    eapply hm_ranked_atom_instantiate_transport; [symmetry; exact ArgEq|exact Replayed].
Qed.

(** Открытая посылка программного правила переменной: внутри
    существования [None] обозначает найденное имя, а три внешних
    связанных имени обозначают индекс, среду и тип. *)
Definition hm_open_variable_body {B} (idx ns ty : B) : marked_goal B :=
  MGExists (MGAnd false
    (MGAtom hm_lookup (args3 (BVar (Some idx)) (BVar (Some ns)) (BVar None)))
    (MGAtom hm_binding (Con (BVar None) (BVar (Some ty))))).

(** Полный индукционный шаг открытого тела [type_var]: извлекает точный
    свидетель, переносит обе ветви и восстанавливает исходные высоту и
    ранг. Рекурсивная гипотеза требуется только для типизации RHS старых
    законов и только на меньшей высоте. *)
Theorem hm_open_variable_body_replay :
    forall h r n l rho later names stack saved B (env : environment B)
      idx ns ty index,
    hm_lexical_stack_incl names stack -> incl saved names ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    env idx = hm_index index -> env ns = hm_names saved ->
    (forall captured, incl captured names ->
      forall value, hm_ground_expression value -> forall w k rank, k < h ->
      ranked_uniform k rank n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names captured) w)) ->
      ranked_uniform k rank n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names captured) w))) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_variable_body idx ns ty) ->
    ranked_uniform h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_variable_body idx ns ty).
Proof.
  intros h r n l rho later names stack saved B env idx ns ty index
    Stack Included Later Index Names IH D.
  unfold hm_open_variable_body in *.
  pose proof (hm_ranked_exists_view_valid h r n l
    (later ++ stack ++ marked_solution_context rho (marked_translate_context hm_context))
    B env _ D) as Ex.
  simpl in Ex. destruct Ex as [he [w [H [Witness Body]]]].
  pose proof (hm_ranked_and_view_valid he r n l
    (later ++ stack ++ marked_solution_context rho (marked_translate_context hm_context))
    (option B) (extend_environment w env) _ Body) as Both.
  simpl in Both. destruct Both as [hb [rl [rb [Height [Rank [Lookup Binding]]]]]].
  assert (BranchIH : forall captured, incl captured names ->
    forall value, hm_ground_expression value -> forall typ k, k < hb ->
    ranked_uniform k rb n l
      (later ++ stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names captured) typ)) ->
    ranked_uniform k rb n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names captured) typ))).
  { intros captured Sub value Ground typ k Less Branch.
    eapply IH; [exact Sub|exact Ground| |exact Branch]. lia. }
  destruct (hm_lexical_incl_variable_replay hb rl hb rb n l rho later names stack
    saved (option B) (extend_environment w env) index
    (BVar (Some idx)) (BVar (Some ns)) (BVar None) (BVar (Some ty))
    Stack Included Later Index Names BranchIH Lookup Binding) as [Lookup' Binding'].
  subst h he r. eapply RU_exists; [exact Witness|].
  change (ranked_uniform (S hb) (conjunction_rank false rl rb) n l
    (stack ++ marked_solution_context rho (marked_translate_context hm_context))
    (option B) (extend_environment w env)
    (MGAnd false
      (MGAtom hm_lookup
        (args3 (BVar (Some idx)) (BVar (Some ns)) (BVar None)))
      (MGAtom hm_binding (Con (BVar None) (BVar (Some ty)))))).
  apply RU_and; assumption.
Qed.

(** Форма открытого программного правила переменной после специализации
    его трёх внешних кванторов. Все исходные параметры остаются связанными
    именами окружения, а не произвольно подменёнными runtime-термами. *)
Definition hm_variable_rule_shape {B} (g : marked_goal B) p (head : term B) : Prop :=
  exists idx ns ty : B,
    p = hm_typeof /\ g = hm_open_variable_body idx ns ty /\
    head = args3 (hvar (BVar idx)) (BVar ns) (BVar ty).

(** Непосредственный перевод реальной клаузы [type_var] имеет указанную
    форму после всех специализаций и любой подстановки свободных имён. *)
Lemma hm_type_var_guarded_spine :
    forall rho (env : environment Empty_set),
    hm_ranked_guarded_spine
      (fun B (e : environment B) g p head => hm_variable_rule_shape g p head)
      env (marked_solution_clause rho (marked_translate_clause type_var)).
Proof.
  intros rho env.
  cbn [type_var marked_translate_clause marked_solution_clause
    hm_ranked_guarded_spine hm_variable_rule_shape hm_open_variable_body
    lookup binding typeof args3 hvar v0 v1 v2 v3].
  intros w1 w2 w3.
  repeat eexists.
Qed.

(** Совпадение открытой головы правила переменной с типизацией ground
    выражения восстанавливает натуральный индекс и сохранённую среду. *)
Lemma hm_variable_head_decode :
    forall B (env : environment B) idx ns ty F saved t,
    hm_ground_expression F ->
    instantiate env (args3 (hvar (BVar idx)) (BVar ns) (BVar ty)) =
      args3 F (hm_names saved) t ->
    exists index, env idx = hm_index index /\ env ns = hm_names saved.
Proof.
  intros B env idx ns ty F saved t Ground Head.
  unfold args3, hvar in Head. simpl in Head.
  inversion Head; subst.
  destruct (hm_ground_variable_index (env idx) Ground) as [index Index].
  now exists index.
Qed.

(** Полный взаимный шаг для сфокусированной исходной клаузы [type_var].
    Его единственная индукционная гипотеза касается типизации ground
    подвыражений на меньшей высоте; никакой replay целого исходного
    атома не предполагается. *)
Theorem hm_type_var_focused_replay :
    forall h r n l rho later names stack saved value typ,
    hm_ground_expression value ->
    hm_lexical_stack_incl names stack -> incl saved names ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall captured, incl captured names ->
      forall F, hm_ground_expression F -> forall w k rank, k < h ->
      ranked_uniform k rank n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names captured) w)) ->
      ranked_uniform k rank n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names captured) w))) ->
    ranked_uniform_back h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_var))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)) ->
    ranked_uniform_back h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_var))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)).
Proof.
  intros h r n l rho later names stack saved value typ
    Ground Stack Included Later IH Back.
  eapply hm_ranked_guarded_spine_replay; [exact Back| |].
  - apply hm_type_var_guarded_spine.
  - intros B env g p head k Less Shape Predicate Head Body.
    destruct Shape as [idx [ns [ty [P [Goal HeadShape]]]]].
    subst p g head.
    rewrite instantiate_runtime in Head.
    destruct (hm_variable_head_decode B env idx ns ty value saved typ Ground Head)
      as [index [Index Names]].
    eapply hm_open_variable_body_replay; [exact Stack|exact Included|exact Later|
      exact Index|exact Names| |exact Body].
    intros captured Sub F GF w k' rank Smaller Branch.
    eapply IH; [exact Sub|exact GF| |exact Branch]. lia.
Qed.

(** Открытая посылка λ-клаузы после специализации её внешних кванторов.
    Два существующих типа следуют до eigen-квантора и локального факта. *)
Definition hm_open_lambda_body {B} (body ns result : B) : marked_goal B :=
  MGExists (MGExists
    (MGAnd false
      (MGEq (BVar (Some (Some result)))
        (tarrow (BVar (Some None)) (BVar None)))
      (MGForall (MGImplies
        (MDAtom hm_binding (Con (BVar None) (BVar (Some (Some None)))))
        (MGAtom hm_typeof
          (args3 (BVar (Some (Some (Some body))))
            (hcons (BVar None) (BVar (Some (Some (Some ns)))))
            (BVar (Some None)))))))).

(** Точное соответствие открытой посылки исходной клаузе λ сохраняется
    после любого решения и любых трёх специализаций. *)
Definition hm_lambda_rule_shape {B}
    (g : marked_goal B) p (head : term B) : Prop :=
  exists body ns result : B,
    p = hm_typeof /\ g = hm_open_lambda_body body ns result /\
    head = args3 (hlam (BVar body)) (BVar ns) (BVar result).

(** Телескоп реальной клаузы λ имеет указанную открытую форму. *)
Lemma hm_type_lam_guarded_spine :
    forall rho (env : environment Empty_set),
    hm_ranked_guarded_spine
      (fun B (e : environment B) g p head => hm_lambda_rule_shape g p head)
      env (marked_solution_clause rho (marked_translate_clause type_lam)).
Proof.
  intros rho env.
  cbn [type_lam marked_translate_clause marked_solution_clause
    hm_ranked_guarded_spine hm_lambda_rule_shape hm_open_lambda_body
    typeof binding_fact args3 hlam tarrow hcons v0 v1 v2 v3 v4 v5].
  intros w1 w2 w3. repeat eexists.
Qed.

(** Совпадение головы λ с ground выражением раскрывает ground тело и
    сохранённое окружение, не ограничивая неизвестный тип. *)
Lemma hm_lambda_head_decode :
    forall B (env : environment B) body ns result F saved t,
    hm_ground_expression F ->
    instantiate env (args3 (hlam (BVar body)) (BVar ns) (BVar result)) =
      args3 F (hm_names saved) t ->
    hm_ground_expression (env body) /\ env ns = hm_names saved.
Proof.
  intros B env body ns result F saved t Ground Head.
  unfold args3, hlam in Head. simpl in Head. inversion Head; subst.
  inversion Ground; subst; try discriminate. auto.
Qed.

(** Полный индукционный шаг открытого тела λ: новый eigen-факт остаётся
    в обоих контекстах, а удаляемый сегмент переставляется за него.
    Свидетели аргумента и результата остаются произвольными термами. *)
Theorem hm_open_lambda_body_replay :
    forall h r n l rho later names stack saved B (env : environment B)
      body ns result F,
    hm_ground_expression F ->
    hm_lexical_stack_incl names stack -> incl saved names ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    env body = F -> env ns = hm_names saved ->
    (forall k, k < h -> forall rank bound level later' names' stack' saved' F' typ,
      hm_ground_expression F' ->
      hm_lexical_stack_incl names' stack' -> incl saved' names' ->
      (forall c, In c later' ->
        exists key, ~ In key names' /\
          hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
      ranked_uniform k rank bound level
        (later' ++ stack' ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F' (hm_names saved') typ)) ->
      ranked_uniform k rank bound level
        (stack' ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F' (hm_names saved') typ))) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_lambda_body body ns result) ->
    ranked_uniform h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_lambda_body body ns result).
Proof.
  intros h r n l rho later names stack saved B env body ns result F
    Ground Stack Included Later Value Names IH D.
  unfold hm_open_lambda_body in *.
  eapply hm_ranked_exists_replay_step; [exact D|].
  intros h1 w1 Less1 Witness1 Body1.
  eapply hm_ranked_exists_replay_step; [exact Body1|].
  intros h2 w2 Less2 Witness2 Body2.
  eapply hm_ranked_and_replay_step; [exact Body2| |].
  - intros he rank LessEq Equal. eapply ranked_eq_replay; exact Equal.
  - intros hf rank LessForall ForallProof.
    pose proof (hm_ranked_forall_view_valid hf rank n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      _ _ _ ForallProof) as View.
    cbn [hm_ranked_forall_view] in View.
    destruct View as [SourceWF _].
    assert (TargetWF : context_wf n l (erase_context
      (stack ++ marked_solution_context rho (marked_translate_context hm_context)))).
    { eapply hm_context_wf_remove_prefix. exact SourceWF. }
    eapply hm_ranked_forall_replay_step; [exact ForallProof|exact TargetWF|].
    intros hi LessForallBody ImpliesProof.
    eapply hm_ranked_implies_replay_step; [exact ImpliesProof|].
    intros ht LessImplies TypeProof.
    pose proof (hm_lambda_incl_lexical_transition n l rho later names stack
      (option (option B)) (extend_environment w2 (extend_environment w1 env))
      (BVar (Some (Some None))) Stack SourceWF Later) as Transition.
    cbn zeta in Transition. destruct Transition as [StackNew LaterNew].
    eapply hm_ranked_open_typeof_replay
      with (F := F) (names := (n, S l) :: saved)
      (source :=
        {| marked_binders := option (option (option B));
           marked_body :=
             MDAtom hm_binding (Con (BVar None) (BVar (Some (Some None))));
           marked_env := extend_environment (EVar (n, S l))
             (extend_environment w2 (extend_environment w1 env)) |}
        :: later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context)).
    + simpl. exact Value.
    + simpl. now rewrite Names.
    + intros Closed.
      eapply IH with (later' := later) (names' := (n, S l) :: names)
        (stack' :=
          {| marked_binders := option (option (option B));
             marked_body :=
               MDAtom hm_binding (Con (BVar None) (BVar (Some (Some None))));
             marked_env := extend_environment (EVar (n, S l))
               (extend_environment w2 (extend_environment w1 env)) |} :: stack)
        (saved' := (n, S l) :: saved);
        [|exact Ground|exact StackNew| |exact LaterNew|].
      * lia.
      * intros x [E|I]; [now left|right; now apply Included].
      * eapply hm_ranked_move_local_past_later. exact Closed.
    + exact TypeProof.
Qed.

(** Взаимный шаг для исходной сфокусированной λ-клаузы. Рекурсия
    допускает увеличенные границу, уровень и полный лексический стек,
    поскольку они действительно изменяются под eigen-квантором. *)
Theorem hm_type_lam_focused_replay :
    forall h r n l rho later names stack saved value typ,
    hm_ground_expression value ->
    hm_lexical_stack_incl names stack -> incl saved names ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall k, k < h -> forall rank bound level later' names' stack' saved' F typ',
      hm_ground_expression F ->
      hm_lexical_stack_incl names' stack' -> incl saved' names' ->
      (forall c, In c later' ->
        exists key, ~ In key names' /\
          hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
      ranked_uniform k rank bound level
        (later' ++ stack' ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved') typ')) ->
      ranked_uniform k rank bound level
        (stack' ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved') typ'))) ->
    ranked_uniform_back h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_lam))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)) ->
    ranked_uniform_back h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_lam))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)).
Proof.
  intros h r n l rho later names stack saved value typ Ground Stack Included
    Later IH Back.
  eapply hm_ranked_guarded_spine_replay; [exact Back| |].
  - apply hm_type_lam_guarded_spine.
  - intros B env g p head k Less Shape Predicate Head Body.
    destruct Shape as [body [ns [result [P [Goal HeadShape]]]]].
    subst p g head. rewrite instantiate_runtime in Head.
    destruct (hm_lambda_head_decode B env body ns result value saved typ Ground Head)
      as [GF Names].
    eapply hm_open_lambda_body_replay with (F := env body);
      [exact GF|exact Stack|exact Included|exact Later|reflexivity|exact Names| |exact Body].
    intros k' Smaller rank bound level later' names' stack' saved' F typ'
      GF' Stack' Included' Later' Branch.
    eapply IH; [lia|exact GF'|exact Stack'|exact Included'|exact Later'|exact Branch].
Qed.

(** Открытая посылка [let] после четырёх специализаций. Помеченная
    конъюнкция — точный перевод [GRule]; локальный закон связывает
    типовой параметр и хранит среду до добавления нового имени. *)
Definition hm_open_let_body {B} (value body ns result : B) : marked_goal B :=
  MGForall (MGExists
    (MGAnd true
      (MGAtom hm_typeof
        (args3 (BVar (Some (Some value))) (BVar (Some (Some ns))) (BVar None)))
      (MGImplies
        (marked_law 1
          (MGAtom hm_typeof
            (args3 (BVar (Some (Some (Some value))))
              (BVar (Some (Some (Some ns)))) (BVar None)))
          (MDAtom hm_binding (Con (BVar (Some (Some None))) (BVar None))))
        (MGAtom hm_typeof
          (args3 (BVar (Some (Some body)))
            (hcons (BVar (Some None)) (BVar (Some (Some ns))))
            (BVar (Some (Some result)))))))).

(** Открытая форма фактической нефактной клаузы [type_let]. *)
Definition hm_let_rule_shape {B} (g : marked_goal B) p (head : term B) : Prop :=
  exists value body ns result : B,
    p = hm_typeof /\ g = hm_open_let_body value body ns result /\
    head = args3 (hlet (BVar value) (BVar body)) (BVar ns) (BVar result).

(** Перевод [type_let] после произвольного решения имеет указанный
    телескоп и помеченное тело. *)
Lemma hm_type_let_guarded_spine :
    forall rho (env : environment Empty_set),
    hm_ranked_guarded_spine
      (fun B (e : environment B) g p head => hm_let_rule_shape g p head)
      env (marked_solution_clause rho (marked_translate_clause type_let)).
Proof.
  intros rho env.
  cbn [type_let marked_translate_clause marked_translate_goal marked_solution_clause
    marked_solution_goal hm_ranked_guarded_spine hm_let_rule_shape hm_open_let_body
    marked_law marked_guard_close marked_guard
    typeof binding_fact args3 hlet hcons v0 v1 v2 v3 v4 v5 v6].
  intros w1 w2 w3 w4. repeat eexists.
Qed.

(** Совпадение головы [let] с ground выражением раскрывает оба его
    ground-подвыражения и прежний список имён. *)
Lemma hm_let_head_decode :
    forall B (env : environment B) value body ns result F saved t,
    hm_ground_expression F ->
    instantiate env
      (args3 (hlet (BVar value) (BVar body)) (BVar ns) (BVar result)) =
      args3 F (hm_names saved) t ->
    hm_ground_expression (env value) /\ hm_ground_expression (env body) /\
    env ns = hm_names saved.
Proof.
  intros B env value body ns result F saved t Ground Head.
  unfold args3, hlet in Head. simpl in Head. inversion Head; subst.
  inversion Ground; subst; try discriminate. auto.
Qed.

(** Полный индукционный шаг открытого [let]. Запрос типизируется в
    прежней подсреде; для продолжения сохраняется именно исходный чистый
    закон с захваченными [saved], а новый eigen-ключ добавляется к
    полному стеку и к активному списку имён. *)
Theorem hm_open_let_body_replay :
    forall h r n l rho later names stack saved B (env : environment B)
      value body ns result F X,
    hm_ground_expression F -> hm_ground_expression X ->
    hm_lexical_stack_incl names stack -> incl saved names ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    env value = F -> env body = X -> env ns = hm_names saved ->
    (forall k, k < h -> forall rank bound level later' names' stack' saved' F' typ,
      hm_ground_expression F' ->
      hm_lexical_stack_incl names' stack' -> incl saved' names' ->
      (forall c, In c later' ->
        exists key, ~ In key names' /\
          hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
      ranked_uniform k rank bound level
        (later' ++ stack' ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F' (hm_names saved') typ)) ->
      ranked_uniform k rank bound level
        (stack' ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F' (hm_names saved') typ))) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_let_body value body ns result) ->
    ranked_uniform h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_let_body value body ns result).
Proof.
  intros h r n l rho later names stack saved B env value body ns result F X
    GF GX Stack Included Later Value BodyValue Names IH D.
  unfold hm_open_let_body in *.
  pose proof (hm_ranked_forall_view_valid h r n l
    (later ++ stack ++
      marked_solution_context rho (marked_translate_context hm_context))
    _ _ _ D) as View.
  cbn [hm_ranked_forall_view] in View. destruct View as [SourceWF _].
  assert (TargetWF : context_wf n l (erase_context
    (stack ++ marked_solution_context rho (marked_translate_context hm_context)))).
  { eapply hm_context_wf_remove_prefix. exact SourceWF. }
  eapply hm_ranked_forall_replay_step; [exact D|exact TargetWF|].
  intros h1 LessForall ExistsProof.
  eapply hm_ranked_exists_replay_step; [exact ExistsProof|].
  intros h2 w LessExists Witness Both.
  eapply hm_ranked_and_replay_step; [exact Both| |].
  - intros hq rank LessQuery Query.
    eapply hm_ranked_open_typeof_replay with (F := F) (names := saved).
    + simpl. exact Value.
    + simpl. exact Names.
    + intros Closed.
      eapply IH; [lia|exact GF|exact Stack|exact Included|exact Later|exact Closed].
    + exact Query.
  - intros hk rank LessImplies ImpliesProof.
    eapply hm_ranked_implies_replay_step; [exact ImpliesProof|].
    intros ht LessBody TypeProof.
    set (e2 := extend_environment w
      (extend_environment (EVar (n, S l)) env)).
    set (law := marked_law 1
      (MGAtom hm_typeof
        (args3 (BVar (Some (Some (Some value))))
          (BVar (Some (Some (Some ns)))) (BVar None)))
      (MDAtom hm_binding (Con (BVar (Some (Some None))) (BVar None)))).
    set (local := {| marked_binders := option (option B);
      marked_body := law; marked_env := e2 |}).
    assert (Law : hm_lexical_law saved (n, S l) (marked_env local)
      (marked_body local)).
    { unfold local, law, e2.
      eapply hm_marked_rule_law_lexical
        with (value := BVar (Some (Some value)))
             (names := BVar (Some (Some ns))) (b := Some None) (F := F);
        simpl; eauto. }
    pose proof (hm_let_incl_lexical_transition n l rho later names stack
      saved local Stack Included SourceWF Later Law) as Transition.
    destruct Transition as [StackNew LaterNew].
    eapply hm_ranked_open_typeof_replay
      with (F := X) (names := (n, S l) :: saved)
        (source := local :: later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context)).
    + simpl. exact BodyValue.
    + simpl. now rewrite Names.
    + intros Closed.
      eapply IH with (later' := later) (names' := (n, S l) :: names)
        (stack' := local :: stack) (saved' := (n, S l) :: saved);
        [|exact GX|exact StackNew| |exact LaterNew|].
      * lia.
      * intros x [E|I]; [now left|right; now apply Included].
      * eapply hm_ranked_move_local_past_later. exact Closed.
    + exact TypeProof.
Qed.

(** Взаимный шаг сфокусированной исходной клаузы [let]. Обе её ветви
    обрабатываются на меньшей высоте, а новый закон сохраняет точный
    ground RHS и его сохранённую подсреду. *)
Theorem hm_type_let_focused_replay :
    forall h r n l rho later names stack saved value typ,
    hm_ground_expression value ->
    hm_lexical_stack_incl names stack -> incl saved names ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall k, k < h -> forall rank bound level later' names' stack' saved' F typ',
      hm_ground_expression F ->
      hm_lexical_stack_incl names' stack' -> incl saved' names' ->
      (forall c, In c later' ->
        exists key, ~ In key names' /\
          hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
      ranked_uniform k rank bound level
        (later' ++ stack' ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved') typ')) ->
      ranked_uniform k rank bound level
        (stack' ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved') typ'))) ->
    ranked_uniform_back h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_let))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)) ->
    ranked_uniform_back h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_let))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)).
Proof.
  intros h r n l rho later names stack saved value typ Ground Stack Included
    Later IH Back.
  eapply hm_ranked_guarded_spine_replay; [exact Back| |].
  - apply hm_type_let_guarded_spine.
  - intros B env g p head k Less Shape Predicate Head BodyProof.
    destruct Shape as [v [body [ns [result [P [Goal HeadShape]]]]]].
    subst p g head. rewrite instantiate_runtime in Head.
    destruct (hm_let_head_decode B env v body ns result value saved typ Ground Head)
      as [GF [GX Names]].
    eapply hm_open_let_body_replay with (F := env v) (X := env body);
      [exact GF|exact GX|exact Stack|exact Included|exact Later|
       reflexivity|reflexivity|exact Names| |exact BodyProof].
    intros k' Smaller rank bound level later' names' stack' saved' F typ'
      GF' Stack' Included' Later' Branch.
    eapply IH; [lia|exact GF'|exact Stack'|exact Included'|exact Later'|exact Branch].
Qed.

(** Открытая посылка правила применения, с одним существующим типом
    аргумента и двумя типизирующими подцелями. *)
Definition hm_open_application_body {B} (fn arg ns result : B) : marked_goal B :=
  MGExists (MGAnd false
    (MGAtom hm_typeof
      (args3 (BVar (Some fn)) (BVar (Some ns))
        (tarrow (BVar None) (BVar (Some result)))))
    (MGAtom hm_typeof
      (args3 (BVar (Some arg)) (BVar (Some ns)) (BVar None)))).

(** Индукционный шаг открытого тела применения: обе ветви используют
    одну и ту же сохранённую среду, а типовой свидетель может быть
    произвольным допустимым runtime-термом. *)
Theorem hm_open_application_body_replay :
    forall h r n l rho later names stack saved B (env : environment B)
      fn arg ns result F X,
    hm_ground_expression F -> hm_ground_expression X ->
    env fn = F -> env arg = X -> env ns = hm_names saved ->
    (forall value, hm_ground_expression value -> forall w k rank, k < h ->
      ranked_uniform k rank n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names saved) w)) ->
      ranked_uniform k rank n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names saved) w))) ->
    incl saved names ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_application_body fn arg ns result) ->
    ranked_uniform h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_application_body fn arg ns result).
Proof.
  intros h r n l rho later names stack saved B env fn arg ns result F X
    GF GX EF EX EN IH Included D.
  unfold hm_open_application_body in *.
  eapply hm_ranked_exists_replay_step; [exact D|].
  intros he w Less Witness Body.
  eapply hm_ranked_and_replay_step; [exact Body| |].
  - intros hb rank Less' Branch.
    eapply hm_ranked_open_typeof_replay with (F := F) (names := saved).
    + simpl. exact EF.
    + simpl. exact EN.
    + intros Closed. eapply IH; eauto; lia.
    + exact Branch.
  - intros hb rank Less' Branch.
    eapply hm_ranked_open_typeof_replay with (F := X) (names := saved).
    + simpl. exact EX.
    + simpl. exact EN.
    + intros Closed. eapply IH; eauto; lia.
    + exact Branch.
Qed.
(** Ранговый вывод поиска в корректном упорядоченном старом стеке можно
    повторить после удаления произвольных поздних локальных связываний.
    Это не утверждает пока аналогичного переноса всей цели [typeof]. *)
Theorem hm_ordered_stack_lookup_replay :
    forall h r n l rho later names old B (env : environment B) t,
    hm_lexical_stack names old ->
    (forall c, In c later ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (later ++ old ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup t) ->
    ranked_uniform h r n l
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (MGAtom hm_lookup t).
Proof.
  intros h r n l rho later names old B env t Stack Later D.
  eapply hm_lexical_lookup_replay; [exact Later| |exact D].
  intros c Member.
  destruct (hm_lexical_stack_keyed names old Stack c Member) as [key [_ K]].
  now exists key.
Qed.

(** Открытая форма правила применения после его четырёх специализаций. *)
Definition hm_application_rule_shape {B}
    (g : marked_goal B) p (head : term B) : Prop :=
  exists fn arg ns result : B,
    p = hm_typeof /\ g = hm_open_application_body fn arg ns result /\
    head = args3 (happ (BVar fn) (BVar arg)) (BVar ns) (BVar result).

(** Реальная нефактная клауза применения имеет эту форму при любых
    свидетелях кванторов и любой подстановке решения. *)
Lemma hm_type_app_guarded_spine :
    forall rho (env : environment Empty_set),
    hm_ranked_guarded_spine
      (fun B (e : environment B) g p head => hm_application_rule_shape g p head)
      env (marked_solution_clause rho (marked_translate_clause type_app)).
Proof.
  intros rho env.
  cbn [type_app marked_translate_clause marked_solution_clause
    hm_ranked_guarded_spine hm_application_rule_shape hm_open_application_body
    typeof args3 happ tarrow v0 v1 v2 v3 v4].
  intros w1 w2 w3 w4. repeat eexists.
Qed.

(** Совпадение головы применения с ground выражением раскрывает
    его две ground-компоненты и сохранённую среду. *)
Lemma hm_application_head_decode :
    forall B (env : environment B) fn arg ns result F saved t,
    hm_ground_expression F ->
    instantiate env
      (args3 (happ (BVar fn) (BVar arg)) (BVar ns) (BVar result)) =
      args3 F (hm_names saved) t ->
    hm_ground_expression (env fn) /\ hm_ground_expression (env arg) /\
    env ns = hm_names saved.
Proof.
  intros B env fn arg ns result F saved t Ground Head.
  unfold args3, happ in Head. simpl in Head. inversion Head; subst.
  destruct (hm_ground_application_parts (env fn) (env arg) Ground) as [A B0].
  auto.
Qed.

(** Взаимный шаг сфокусированной исходной клаузы применения сводится к
    двум ground-подвыражениям на строго меньшей высоте. *)
Theorem hm_type_app_focused_replay :
    forall h r n l rho later names stack saved value typ,
    hm_ground_expression value ->
    incl saved names ->
    (forall F, hm_ground_expression F -> forall w k rank, k < h ->
      ranked_uniform k rank n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved) w)) ->
      ranked_uniform k rank n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved) w))) ->
    ranked_uniform_back h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_app))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)) ->
    ranked_uniform_back h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_app))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)).
Proof.
  intros h r n l rho later names stack saved value typ Ground Included IH Back.
  eapply hm_ranked_guarded_spine_replay; [exact Back| |].
  - apply hm_type_app_guarded_spine.
  - intros B env g p head k Less Shape Predicate Head Body.
    destruct Shape as [fn [arg [ns [result [P [Goal HeadShape]]]]]].
    subst p g head. rewrite instantiate_runtime in Head.
    destruct (hm_application_head_decode B env fn arg ns result value saved typ
      Ground Head) as [GF [GX Names]].
    eapply hm_open_application_body_replay with (F := env fn) (X := env arg);
      [exact GF|exact GX|reflexivity|reflexivity|exact Names| |exact Included|exact Body].
    intros F0 GF0 w k' rank Smaller Branch.
    eapply IH; [exact GF0| |exact Branch]. lia.
Qed.

(** Открытая посылка правила пары: два типовых свидетеля, равенство
    результата и две типизирующие ветви. *)
Definition hm_open_pair_body {B} (left right ns result : B) : marked_goal B :=
  MGExists (MGExists
    (MGAnd false
      (MGEq (BVar (Some (Some result)))
        (tpair (BVar (Some None)) (BVar None)))
      (MGAnd false
        (MGAtom hm_typeof
          (args3 (BVar (Some (Some left))) (BVar (Some (Some ns)))
            (BVar (Some None))))
        (MGAtom hm_typeof
          (args3 (BVar (Some (Some right))) (BVar (Some (Some ns)))
            (BVar None)))))).

(** Индукционный шаг открытого тела пары переносит обе компоненты,
    сохраняя точное равенство типа, свидетели, высоту и ранг. *)
Theorem hm_open_pair_body_replay :
    forall h r n l rho later names stack saved B (env : environment B)
      left right ns result F X,
    hm_ground_expression F -> hm_ground_expression X ->
    env left = F -> env right = X -> env ns = hm_names saved ->
    (forall value, hm_ground_expression value -> forall w k rank, k < h ->
      ranked_uniform k rank n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names saved) w)) ->
      ranked_uniform k rank n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names saved) w))) ->
    incl saved names ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_pair_body left right ns result) ->
    ranked_uniform h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      B env (hm_open_pair_body left right ns result).
Proof.
  intros h r n l rho later names stack saved B env left right ns result F X
    GF GX EF EX EN IH Included D.
  unfold hm_open_pair_body in *.
  eapply hm_ranked_exists_replay_step; [exact D|].
  intros h1 w1 Less1 Witness1 Body1.
  eapply hm_ranked_exists_replay_step; [exact Body1|].
  intros h2 w2 Less2 Witness2 Body2.
  eapply hm_ranked_and_replay_step; [exact Body2| |].
  - intros hb rank Less3 Equal. eapply ranked_eq_replay; exact Equal.
  - intros hb rank Less3 Both.
    eapply hm_ranked_and_replay_step; [exact Both| |].
    + intros hc rank' Less4 Branch.
      eapply hm_ranked_open_typeof_replay with (F := F) (names := saved).
      * simpl. exact EF.
      * simpl. exact EN.
      * intros Closed. eapply IH; eauto; lia.
      * exact Branch.
    + intros hc rank' Less4 Branch.
      eapply hm_ranked_open_typeof_replay with (F := X) (names := saved).
      * simpl. exact EX.
      * simpl. exact EN.
      * intros Closed. eapply IH; eauto; lia.
      * exact Branch.
Qed.

(** Открытая форма правила типизации пары после специализации кванторов. *)
Definition hm_pair_rule_shape {B} (g : marked_goal B) p (head : term B) : Prop :=
  exists left right ns result : B,
    p = hm_typeof /\ g = hm_open_pair_body left right ns result /\
    head = args3 (hpair (BVar left) (BVar right)) (BVar ns) (BVar result).

(** Реальная клауза пары имеет указанную форму после решения и любых
    специализаций своих четырёх внешних кванторов. *)
Lemma hm_type_pair_guarded_spine :
    forall rho (env : environment Empty_set),
    hm_ranked_guarded_spine
      (fun B (e : environment B) g p head => hm_pair_rule_shape g p head)
      env (marked_solution_clause rho (marked_translate_clause type_pair)).
Proof.
  intros rho env.
  cbn [type_pair marked_translate_clause marked_solution_clause
    hm_ranked_guarded_spine hm_pair_rule_shape hm_open_pair_body
    typeof args3 hpair tpair v0 v1 v2 v3 v4 v5].
  intros w1 w2 w3 w4. repeat eexists.
Qed.

(** Совпадение открытой головы пары с ground выражением раскрывает
    две ground-компоненты и сохранённый список имён. *)
Lemma hm_pair_head_decode :
    forall B (env : environment B) left right ns result F saved t,
    hm_ground_expression F ->
    instantiate env
      (args3 (hpair (BVar left) (BVar right)) (BVar ns) (BVar result)) =
      args3 F (hm_names saved) t ->
    hm_ground_expression (env left) /\ hm_ground_expression (env right) /\
    env ns = hm_names saved.
Proof.
  intros B env left right ns result F saved t Ground Head.
  unfold args3, hpair in Head. simpl in Head. inversion Head; subst.
  destruct (hm_ground_pair_parts (env left) (env right) Ground) as [A B0].
  auto.
Qed.

(** Взаимный шаг сфокусированной исходной клаузы пары сохраняет обе
    типизирующие ветви и ограничение на результирующий тип. *)
Theorem hm_type_pair_focused_replay :
    forall h r n l rho later names stack saved value typ,
    hm_ground_expression value ->
    incl saved names ->
    (forall F, hm_ground_expression F -> forall w k rank, k < h ->
      ranked_uniform k rank n l
        (later ++ stack ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved) w)) ->
      ranked_uniform k rank n l
        (stack ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names saved) w))) ->
    ranked_uniform_back h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_pair))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)) ->
    ranked_uniform_back h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set (solution_environment rho closed_environment)
      (marked_solution_clause rho (marked_translate_clause type_pair))
      hm_typeof (instantiate closed_environment
        (args3 value (hm_names saved) typ)).
Proof.
  intros h r n l rho later names stack saved value typ Ground Included IH Back.
  eapply hm_ranked_guarded_spine_replay; [exact Back| |].
  - apply hm_type_pair_guarded_spine.
  - intros B env g p head k Less Shape Predicate Head Body.
    destruct Shape as [left [right [ns [result [P [Goal HeadShape]]]]]].
    subst p g head. rewrite instantiate_runtime in Head.
    destruct (hm_pair_head_decode B env left right ns result value saved typ
      Ground Head) as [GF [GX Names]].
    eapply hm_open_pair_body_replay with (F := env left) (X := env right);
      [exact GF|exact GX|reflexivity|reflexivity|exact Names| |exact Included|exact Body].
    intros F0 GF0 w k' rank Smaller Branch.
    eapply IH; [exact GF0| |exact Branch]. lia.
Qed.
(** Усиленное полное обязательство взаимной индукции. Сохранённая
    подсреда [saved] включена в полный стек [names], поздние связывания
    свежи относительно всего стека, а законы внутри стека могут
    захватывать собственные подсреды. Здесь не предполагается никакое
    свойство replay: заключение и есть требуемый перенос.

    Истинность свойства устанавливается следующей индукционной теоремой. *)
Definition hm_ranked_typing_replay_invariant : Prop :=
    forall h r n l rho later names stack saved value typ,
    hm_ground_expression value ->
    hm_lexical_stack_incl names stack -> incl saved names ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (later ++ stack ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names saved) typ)) ->
    ranked_uniform h r n l
      (stack ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names saved) typ)).

(** Индукция по высоте для усиленного обязательства. Случай переменной
    использует фактическую форму сфокусированной клаузы и рекурсию старого
    закона по меньшей высоте; применение и пара используют ту же сохранённую
    подсреду. Для λ и [let] новый eigen-кадр остаётся в обоих контекстах,
    а сохранённая подсреда соответствующим образом расширяется. *)
Theorem hm_ranked_typing_replay_invariant_induction :
    hm_ranked_typing_replay_invariant.
Proof.
  unfold hm_ranked_typing_replay_invariant.
  intros h. induction h as [h IH] using lt_wf_ind.
  intros r n l rho later names stack saved value typ Ground Stack Included Later D.
  assert (LaterKeyed : forall c, In c later ->
    exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)).
  { intros c I. destruct (Later c I) as [key [_ K]]. now exists key. }
  destruct (hm_lexical_incl_typeof_program_focus h r n l rho later names stack
    Empty_set closed_environment (args3 value (hm_names saved) typ)
    Stack LaterKeyed D) as [hb [d [Height [Program Back]]]].
  subst h. unfold hm_typing_clauses in Program. simpl in Program.
  destruct Program as [Int|[Bool|Rules]].
  - subst d. eapply hm_static_fact_typeof_replay; [| |exact Back].
    + unfold hm_program. simpl. auto.
    + simpl. exact I.
  - subst d. eapply hm_static_fact_typeof_replay; [| |exact Back].
    + unfold hm_program. simpl. auto.
    + simpl. exact I.
  - destruct Rules as [Var|[Lam|[App|[Pair|[Let|Impossible]]]]];
      try contradiction; subst d.
    + eapply hm_static_typeof_from_back with (d := type_var).
      * unfold hm_program. simpl. tauto.
      * eapply hm_type_var_focused_replay; [exact Ground|exact Stack|
          exact Included|exact Later| |exact Back].
        intros captured Sub F GF w k rank Less Branch.
        eapply IH; [lia|exact GF|exact Stack|exact Sub|exact Later|exact Branch].
    + eapply hm_static_typeof_from_back with (d := type_lam).
      * unfold hm_program. simpl. tauto.
      * eapply hm_type_lam_focused_replay;
          [exact Ground|exact Stack|exact Included|exact Later| |exact Back].
        intros k Less rank bound level later' names' stack' saved' F typ'
          GF Stack' Sub Later' Branch.
        eapply IH; [lia|exact GF|exact Stack'|exact Sub|exact Later'|exact Branch].
    + eapply hm_static_typeof_from_back with (d := type_app).
      * unfold hm_program. simpl. tauto.
      * eapply hm_type_app_focused_replay with (names := names) (saved := saved);
          [exact Ground|exact Included| |exact Back].
        intros F GF w k rank Less Branch.
        eapply IH; [lia|exact GF|exact Stack|exact Included|exact Later|exact Branch].
    + eapply hm_static_typeof_from_back with (d := type_pair).
      * unfold hm_program. simpl. tauto.
      * eapply hm_type_pair_focused_replay with (names := names) (saved := saved);
          [exact Ground|exact Included| |exact Back].
        intros F GF w k rank Less Branch.
        eapply IH; [lia|exact GF|exact Stack|exact Included|exact Later|exact Branch].
    + eapply hm_static_typeof_from_back with (d := type_let).
      * unfold hm_program. simpl. tauto.
      * eapply hm_type_let_focused_replay;
          [exact Ground|exact Stack|exact Included|exact Later| |exact Back].
        intros k Less rank bound level later' names' stack' saved' F typ'
          GF Stack' Sub Later' Branch.
        eapply IH; [lia|exact GF|exact Stack'|exact Sub|exact Later'|exact Branch].
Qed.

(** Удаление позднего префикса из заданного вывода [typeof]. Значение
    принадлежит ground-грамматике HM, аргумент среды равен [hm_names names],
    а [oldlocal] образует строгий [hm_lexical_stack names oldlocal].
    Для каждой клаузы [later] нужен ключ вне [names]: по
    [hm_environment_keyed_tree] все её головы после любых специализаций
    имеют форму [binding] с этим ключом. Попарная различность поздних
    ключей не требуется. Решённый статический суффикс программы
    и аргумент типа остаются теми же.

    Теорема следует из усиленной взаимной индукции, допускающей сохранённые
    подсреды и точно сохраняющей высоту и ранг вывода. *)
Theorem hm_ranked_typing_delete_later :
    forall h r n l rho later names oldlocal value typ,
    hm_ground_expression value ->
    hm_lexical_stack names oldlocal ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (later ++ oldlocal ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) typ)) ->
    ranked_uniform h r n l
      (oldlocal ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) typ)).
Proof.
  intros h r n l rho later names oldlocal value typ Ground Stack Later D.
  eapply (hm_ranked_typing_replay_invariant_induction
    h r n l rho later names oldlocal names value typ);
    [exact Ground|now apply hm_lexical_stack_to_incl| |exact Later|exact D].
  unfold incl. auto.
Qed.
