From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Substitution.Substitution
  Substitution.SubstitutionNormal Unification.UnificationRenaming
  Pure.PureRenaming Pure.Search.PureSearchInvariants Pure.Search.PureSearchSoundness
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformRenaming Pure.Search.PureSearchFairness
  Pure.Search.PureSearchPreparation.

(** * Переименование имён поиска при увеличении счётчика

    Продолжим сдвиг обоих свободных пространств имён на конфигурации поиска,
    используя полную связь состояний [search_state_rel] и эквивариантность
    унификации [search_unify_pair_rename]. Окружения сравниваются поточечно,
    без равенства функций.
    Симуляция связывает любые два заданных исполнения позиция за позицией;
    сама по себе она ещё не переносит факторизацию решений между ответами. *)

(** ** Соответствие деревьев, конфигураций и наблюдений *)

(** Продолжения сохраняют уровень, переименовывают цель и сравнивают
    окружения поточечно. *)
Inductive search_cont_rel f : continuation -> continuation -> Prop :=
| Search_cont_rel : forall B d d' (e e' : environment B) level g,
    search_context_rel f d d' -> search_env_rel f e e' ->
    search_cont_rel f
      {| cont_context := d; cont_binders := B; cont_env := e;
         cont_level := level; cont_goal := g |}
      {| cont_context := d'; cont_binders := B; cont_env := e';
         cont_level := level; cont_goal := search_rename_goal f g |}.

(** Отношение деревьев сохраняет структуру планировщика, включая оба
    контекста выбора и сохранённое продолжение произведения. *)
Inductive search_tree_rel n m : search_tree -> search_tree -> Prop :=
| Search_leaf_rel : forall B d d' (e e' : environment B) level g s s',
    search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' ->
    search_state_rel n m s s' ->
    search_tree_rel n m (Leaf d e level g s)
      (Leaf d' e' level (search_rename_goal (search_rename_var n m) g) s')
| Search_select_rel : forall d d' r r' level p t s s',
    search_context_rel (search_rename_var n m) d d' ->
    search_context_rel (search_rename_var n m) r r' ->
    search_state_rel n m s s' ->
    search_tree_rel n m (Select d r level p t s)
      (Select d' r' level p (rename_free_term (search_rename_var n m) t) s')
| Search_back_rel : forall B d d' (e e' : environment B) level c p t s s',
    search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' ->
    search_state_rel n m s s' ->
    search_tree_rel n m (Backchain d e level c p t s)
      (Backchain d' e' level (search_rename_clause (search_rename_var n m) c)
        p (rename_free_term (search_rename_var n m) t) s')
| Search_sum_rel : forall a a' b b',
    search_tree_rel n m a a' -> search_tree_rel n m b b' ->
    search_tree_rel n m (Sum a b) (Sum a' b')
| Search_product_rel : forall a a' k k',
    search_tree_rel n m a a' -> search_cont_rel (search_rename_var n m) k k' ->
    search_tree_rel n m (Product a k) (Product a' k').

(** Корректный исходный лист связан с тем же листом при поднятом счётчике.
    Программные формулы и окружения остаются буквально прежними; экстенсиональность не
    используется, а уровни старых переменных не меняются. *)
Lemma search_initial_leaf_rel : forall B d (e : environment B) level g s m,
    next_id s <= m -> leaf_wf d e level g s ->
    search_tree_rel (next_id s) m (Leaf d e level g s)
      (Leaf d e level g {| store := store s; next_id := m |}).
Proof.
  intros B d e level g s m NM [State [D [E G]]].
  rewrite <- (proj1 search_old_formulas B g (next_id s) m level G) at 2.
  constructor.
  - now apply search_old_context with (level := level).
  - intros x. symmetry. apply search_old_runtime. exact (proj1 (E x)).
  - now apply search_raise_state_rel.
Qed.

(** Связь конфигураций не отождествляет остановку с работающим деревом. *)
Inductive search_config_rel n m : configuration -> configuration -> Prop :=
| Search_stop_rel : search_config_rel n m Stop Stop
| Search_running_rel : forall a b, search_tree_rel n m a b ->
    search_config_rel n m (Running a) (Running b).

(** Ответы сравниваются по состояниям, такты остаются тактами. *)
Inductive search_label_rel n m : label -> label -> Prop :=
| Search_tick_rel : search_label_rel n m Tick Tick
| Search_answer_rel : forall s s', search_state_rel n m s s' ->
    search_label_rel n m (Answer s) (Answer s').

(** Коиндуктивное соответствие потоков сохраняет каждую позицию, а не
    только множество ответов; бесконечность потоков допустима. *)
CoInductive search_stream_rel n m : stream -> stream -> Prop :=
| Search_nil_rel : search_stream_rel n m Nil Nil
| Search_cons_rel : forall a b s t, search_label_rel n m a b ->
    search_stream_rel n m s t ->
    search_stream_rel n m (Cons a s) (Cons b t).

(** Ответ на конечной позиции переносится в связанный поток на ту же позицию. *)
Lemma search_stream_answer : forall n m tr tr' out,
    search_stream_rel n m tr tr' -> in_stream (Answer out) tr ->
    exists out', in_stream (Answer out') tr' /\ search_state_rel n m out out'.
Proof.
  intros n m tr tr' out R I. remember (Answer out) as label0 eqn:E.
  revert out E tr' R.
  induction I; intros out E tr' R; subst; inversion R; subst.
  - match goal with H : search_label_rel _ _ (Answer _) _ |- _ =>
      inversion H; subst end. eexists; split; [constructor|eassumption].
  - match goal with H : search_stream_rel _ _ _ _ |- _ =>
      destruct (IHI out eq_refl _ H) as [out' [A B]] end.
    exists out'; split; [now apply inTail|exact B].
Qed.

(** Ответ целевого потока также имеет соответствующий ответ исходного потока. *)
Lemma search_stream_answer_back : forall n m tr tr' out',
    search_stream_rel n m tr tr' -> in_stream (Answer out') tr' ->
    exists out, in_stream (Answer out) tr /\ search_state_rel n m out out'.
Proof.
  intros n m tr tr' out R I. remember (Answer out) as label0 eqn:E.
  revert out E tr R.
  induction I; intros out E tr R; subst; inversion R; subst.
  - match goal with H : search_label_rel _ _ _ (Answer _) |- _ =>
      inversion H; subst end. eexists; split; [constructor|eassumption].
  - match goal with H : search_stream_rel _ _ _ _ |- _ =>
      destruct (IHI out eq_refl _ H) as [out' [A B]] end.
    exists out'; split; [now apply inTail|exact B].
Qed.

(** Структурная корректность остановленной конфигурации тривиальна, а для
    работающей содержит инвариант с исходной нижней границей. *)
Definition search_config_structural n (c : configuration) : Prop :=
  match c with Stop => True | Running t => tree_structural n t end.

(** Если известна симуляция отдельного шага, любые два исполнения связанных
    конфигураций попозиционно соответствуют друг другу. Существование потоков
    не предполагается; однозначность шага отождествляет фактический целевой
    шаг с построенным симуляцией. Коиндукция не использует выбор. *)
Theorem search_stream_from_step : forall n m,
    (forall a b l next,
      search_tree_rel n m a b -> tree_structural n a -> step a l next ->
      exists l' next', step b l' next' /\ search_label_rel n m l l' /\
        search_config_rel n m next next') ->
    forall c c' tr tr', search_config_rel n m c c' ->
      search_config_structural n c -> executes c tr -> executes c' tr' ->
      search_stream_rel n m tr tr'.
Proof.
  intros n m Sim. cofix CIH. intros c c' tr tr' R W A B.
  inversion R; subst.
  - inversion A; inversion B; subst; constructor.
  - inversion A; inversion B; subst; try discriminate.
    match goal with
    | X : step ?a ?l ?next, Y : step ?b ?k ?next',
      Rel : search_tree_rel n m ?a ?b |- _ =>
      destruct (Sim a b l next Rel W X) as [k' [dest [S [L C]]]];
      destruct (step_unique _ _ _ _ _ S Y) as [E F]; subst;
      constructor; [exact L|];
      eapply CIH; [exact C| |eassumption|eassumption];
      destruct next; simpl; [exact I|];
      exact (proj1 (structural_step _ _ _ n W X))
    end.
Qed.

(** ** Свежие имена и соответствие узлов-преемников *)

(** Возобновление связанных продолжений на связанных состояниях снова даёт
    связанные листья; равенство сохранённых окружений не требуется. *)
Lemma search_resume_rel : forall n m k k' s s',
    search_cont_rel (search_rename_var n m) k k' ->
    search_state_rel n m s s' ->
    search_tree_rel n m (resume k s) (resume k' s').
Proof.
  intros n m k k' s s' K S. inversion K; subst. simpl.
  constructor; assumption.
Qed.

(** Конъюнкция создаёт связанные произведения и связанные продолжения. *)
Lemma search_and_successor : forall n m B d d' (e e' : environment B)
    level a b s s',
    search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' -> search_state_rel n m s s' ->
    search_tree_rel n m
      (Product (Leaf d e level a s)
        {| cont_context := d; cont_binders := B; cont_env := e;
           cont_level := level; cont_goal := b |})
      (Product (Leaf d' e' level (search_rename_goal (search_rename_var n m) a) s')
        {| cont_context := d'; cont_binders := B; cont_env := e';
           cont_level := level; cont_goal := search_rename_goal
             (search_rename_var n m) b |}).
Proof. intros; constructor; constructor; assumption. Qed.

(** Дизъюнкция сохраняет обе альтернативы и их порядок. *)
Lemma search_or_successor : forall n m B d d' (e e' : environment B)
    level a b s s',
    search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' -> search_state_rel n m s s' ->
    search_tree_rel n m (Sum (Leaf d e level a s) (Leaf d e level b s))
      (Sum (Leaf d' e' level (search_rename_goal (search_rename_var n m) a) s')
           (Leaf d' e' level (search_rename_goal (search_rename_var n m) b) s')).
Proof. intros; constructor; constructor; assumption. Qed.

(** Выделение логической переменной в обеих ветвях согласовано с одним
    глобальным сдвигом, независимо от уровня выделяемого имени. *)
Lemma search_exists_successor : forall n m B d d' (e e' : environment B)
    level g s s',
    n <= m -> search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' -> search_state_rel n m s s' ->
    search_tree_rel n m
      (Leaf d (extend_environment (fst (fresh level s)) e) level g
        (snd (fresh level s)))
      (Leaf d' (extend_environment (fst (fresh level s')) e') level
        (search_rename_goal (search_rename_var n m) g) (snd (fresh level s'))).
Proof.
  intros n m B d d' e e' level g s s' NM D E S.
  simpl. constructor; [exact D| |now apply search_allocate_state_rel].
  pose proof (search_rename_counter n m s s' level NM S) as C.
  change (search_env_rel (search_rename_var n m)
    (extend_environment (LVar (next_id s, level)) e)
    (extend_environment (LVar (next_id s', level)) e')).
  rewrite <- C. apply search_env_rel_extend. exact E.
Qed.

(** Всеобщая цель выделяет eigen-переменную следующего уровня; сам уровень
    сохраняется, даже когда счётчики в двух исполнениях различны. *)
Lemma search_forall_successor : forall n m B d d' (e e' : environment B)
    level g s s',
    n <= m -> search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' -> search_state_rel n m s s' ->
    search_tree_rel n m
      (Leaf d (extend_environment (EVar (next_id s, S level)) e) (S level) g
        {| store := store s; next_id := S (next_id s) |})
      (Leaf d' (extend_environment (EVar (next_id s', S level)) e') (S level)
        (search_rename_goal (search_rename_var n m) g)
        {| store := store s'; next_id := S (next_id s') |}).
Proof.
  intros n m B d d' e e' level g s s' NM D E St.
  constructor; [exact D| |now apply search_allocate_state_rel].
  pose proof (search_rename_counter n m s s' (S level) NM St) as C.
  rewrite <- C. apply search_env_rel_extend. exact E.
Qed.

(** Раскрытие всеобщей программной формулы выделяет логическую переменную, как
    существование в цели; целевой аргумент сохраняет своё переименование. *)
Lemma search_back_forall_successor : forall n m B d d' (e e' : environment B)
    level c p t s s',
    n <= m -> search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' -> search_state_rel n m s s' ->
    search_tree_rel n m
      (Backchain d (extend_environment (fst (fresh level s)) e) level c p t
        (snd (fresh level s)))
      (Backchain d' (extend_environment (fst (fresh level s')) e') level
        (search_rename_clause (search_rename_var n m) c) p
        (rename_free_term (search_rename_var n m) t) (snd (fresh level s'))).
Proof.
  intros n m B d d' e e' level c p t s s' NM D E St.
  simpl. constructor; [exact D| |now apply search_allocate_state_rel].
  pose proof (search_rename_counter n m s s' level NM St) as C.
  change (search_env_rel (search_rename_var n m)
    (extend_environment (LVar (next_id s, level)) e)
    (extend_environment (LVar (next_id s', level)) e')).
  rewrite <- C. now apply search_env_rel_extend.
Qed.

(** Раскрытие импликации добавляет в оба контекста связанные замыкания. *)
Lemma search_implies_successor : forall n m B d d' (e e' : environment B)
    level c g s s',
    search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' -> search_state_rel n m s s' ->
    search_tree_rel n m
      (Leaf ({| closure_binders := B; closure_clause := c; closure_env := e |} :: d)
        e level g s)
      (Leaf ({| closure_binders := B;
                closure_clause := search_rename_clause (search_rename_var n m) c;
                closure_env := e' |} :: d') e' level
        (search_rename_goal (search_rename_var n m) g) s').
Proof. intros; constructor; auto. constructor; [constructor|]; assumption. Qed.

(** Поиск атома инстанцирует связанные термы одинаково с точностью до
    переименования и сохраняет оба экземпляра контекста выбора. *)
Lemma search_atom_successor : forall n m B d d' (e e' : environment B)
    level p (t : term B) s s',
    search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' -> search_state_rel n m s s' ->
    search_tree_rel n m (Select d d level p (apply_bound_env e t) s)
      (Select d' d' level p
        (apply_bound_env e' (rename_free_term (search_rename_var n m) t)) s').
Proof.
  intros n m B d d' e e' level p t s s' D E S.
  rewrite (search_instantiate_rel B t e e' _ E). constructor; assumption.
Qed.

(** Конкретный шаг существования симулируется с тем же тактом и связанным
    преемником; здесь унификация не участвует. *)
Lemma search_exists_step : forall n m B d d' (e e' : environment B)
    level g s s',
    n <= m -> search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' -> search_state_rel n m s s' ->
    exists next',
      step (Leaf d' e' level (GExists (search_rename_goal
        (search_rename_var n m) g)) s') Tick next' /\
      search_config_rel n m
        (Running (Leaf d (extend_environment (fst (fresh level s)) e) level g
          (snd (fresh level s)))) next'.
Proof.
  intros. eexists; split; [apply Step_exists|].
  constructor. eapply search_exists_successor; eauto.
Qed.

(** Конкретный шаг всеобщности симулируется с одинаковым увеличением уровня
    в обоих исполнениях. *)
Lemma search_forall_step : forall n m B d d' (e e' : environment B)
    level g s s',
    n <= m -> search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' -> search_state_rel n m s s' ->
    exists next',
      step (Leaf d' e' level (GForall (search_rename_goal
        (search_rename_var n m) g)) s') Tick next' /\
      search_config_rel n m
        (Running (Leaf d (extend_environment (EVar (next_id s, S level)) e)
          (S level) g {| store := store s; next_id := S (next_id s) |})) next'.
Proof.
  intros. eexists; split; [apply Step_forall|].
  constructor. eapply search_forall_successor; eauto.
Qed.

(** ** Симуляция шагов при переименовании *)

(** Планировщики суммы и произведения сохраняют симуляцию, если она уже
    доказана для атомарных узлов. Произведение использует внутреннюю границу
    своего левого дерева и при ответе возобновляет связанные продолжения. *)
Lemma search_step_from_atomic : forall n m,
    (forall a b l next,
      atomic_tree a -> search_tree_rel n m a b -> tree_structural n a ->
      step a l next ->
      exists l' next', step b l' next' /\ search_label_rel n m l l' /\
        search_config_rel n m next next') ->
    forall a b l next, search_tree_rel n m a b -> tree_structural n a ->
      step a l next ->
      exists l' next', step b l' next' /\ search_label_rel n m l l' /\
        search_config_rel n m next next'.
Proof.
  intros n m Base a b l next Rel. revert l next.
  induction Rel; intros lab next W S.
  - eapply Base with (a := Leaf d e level g s);
      [exact I|constructor; eassumption|exact W|exact S].
  - eapply Base with (a := Select d r level p t s);
      [exact I|constructor; eassumption|exact W|exact S].
  - eapply Base with (a := Backchain d e level c p t s);
      [exact I|constructor; eassumption|exact W|exact S].
  - simpl in W. destruct W as [WA WB]. inversion S; subst.
    + match goal with H : step a lab Stop |- _ =>
        destruct (IHRel1 _ _ WA H) as [lab' [dest [Step [Label C]]]] end.
      inversion C; subst. exists lab', (Running b'); repeat split; auto.
      * now apply Step_sum_stop.
      * constructor; assumption.
    + match goal with H : step a lab (Running _) |- _ =>
        destruct (IHRel1 _ _ WA H) as [lab' [dest [Step [Label C]]]] end.
      inversion C; subst. exists lab', (Running (Sum b' b0)); repeat split; auto.
      * now apply Step_sum_more.
      * constructor. now constructor.
  - simpl in W. destruct W as [inner [N [WA WK]]].
    assert (WA' : tree_structural n a).
    { eapply tree_structural_weaken; eauto. }
    inversion S; subst.
    + match goal with H : step a Tick Stop |- _ =>
        destruct (IHRel _ _ WA' H) as [lab' [dest [Step [Label C]]]] end.
      inversion Label; subst. inversion C; subst.
      exists Tick, Stop; repeat split; auto using Step_product_tick_stop,
        Search_tick_rel, Search_stop_rel.
    + match goal with H : step a (Answer _) Stop |- _ =>
        destruct (IHRel _ _ WA' H) as [lab' [dest [Step [Label C]]]] end.
      inversion Label; subst. inversion C; subst.
      eexists Tick, (Running (resume k' s')); repeat split; eauto using
        Step_product_answer_stop, Search_tick_rel, Search_running_rel,
        search_resume_rel.
    + match goal with H : step a Tick (Running _) |- _ =>
        destruct (IHRel _ _ WA' H) as [lab' [dest [Step [Label C]]]] end.
      inversion Label; subst. inversion C; subst.
      eexists Tick, (Running (Product b k')); repeat split; eauto using
        Step_product_tick_more, Search_tick_rel, Search_running_rel,
        Search_product_rel.
    + match goal with H : step a (Answer _) (Running _) |- _ =>
        destruct (IHRel _ _ WA' H) as [lab' [dest [Step [Label C]]]] end.
      inversion Label; subst. inversion C; subst.
      eexists Tick, (Running (Sum (resume k' s') (Product b k')));
        repeat split; eauto using Step_product_answer_more, Search_tick_rel,
        Search_running_rel, Search_sum_rel, Search_product_rel, search_resume_rel.
Qed.

(** Атомарная часть симуляции опирается на перенос обоих исходов унификации
    и разбирает зависимые узлы через структурный граф шага. *)
Lemma search_rename_atomic_step : forall n m a b l next,
    n <= m -> search_tree_rel n m a b -> tree_structural n a ->
    atomic_tree a -> step a l next ->
    exists l' next', step b l' next' /\ search_label_rel n m l l' /\
      search_config_rel n m next next'.
Proof.
  intros n m a b l next NM R. revert l next.
  induction R; intros lab dest W A St; simpl in A; try contradiction.
  all: pose proof (step_graph_of_step _ _ _ St) as Graph; clear St.
  - destruct g as [p t | a b | | | a b | a b | g | g | c g];
      simpl in Graph, W |- *.
    + inversion Graph; subst. eexists Tick, _; split.
      * eapply Step_atom; reflexivity.
      * split; [constructor|constructor; eapply search_atom_successor; eauto].
    + destruct Graph as [r [U E]].
      destruct W as [[SW [DW [EW [BW TW]]]] Bound].
      pose proof (instantiate_wf b e (next_id s) level _ BW EW eq_refl)
        as [BI BS].
      pose proof (instantiate_wf t e (next_id s) level _ TW EW eq_refl)
        as [TI TS].
      destruct (search_unify_pair_rename n m (apply_bound_env e b) (apply_bound_env e t)
        s s' r NM H1 BI TI U) as [r' [U' RR]].
      rewrite <- (search_instantiate_rel a b e e' _ H0),
        <- (search_instantiate_rel a t e e' _ H0) in U'.
      destruct r as [out|], r' as [out'|]; simpl in E, RR;
        try contradiction; inversion E; subst.
      * exists (Answer out'), Stop. split;
          [eapply Step_eq_success; [reflexivity|reflexivity|exact U']|].
        split; [now constructor|constructor].
      * exists Tick, Stop. split;
          [eapply Step_eq_failure; [reflexivity|reflexivity|exact U']|].
        split; constructor.
    + inversion Graph; subst. exists (Answer s'), Stop; split; [constructor|].
      split; constructor; assumption.
    + inversion Graph; subst. exists Tick, Stop; split; [constructor|].
      split; constructor.
    + inversion Graph; subst. eexists Tick, _; split; [apply Step_and|].
      split; [constructor|constructor; eapply search_and_successor; eauto].
    + inversion Graph; subst. eexists Tick, _; split; [apply Step_or|].
      split; [constructor|constructor; eapply search_or_successor; eauto].
    + inversion Graph; subst. eexists Tick, _; split; [apply Step_exists|].
      split; [constructor|constructor; eapply search_exists_successor; eauto].
    + inversion Graph; subst. eexists Tick, _; split; [apply Step_forall|].
      split; [constructor|constructor; eapply search_forall_successor; eauto].
    + inversion Graph; subst. eexists Tick, _; split; [apply Step_implies|].
      split; [constructor|constructor; eapply search_implies_successor; eauto].
  - unfold search_context_rel in H0. inversion H0; subst; simpl in Graph.
    + inversion Graph; subst. exists Tick, Stop; split; [constructor|].
      split; constructor.
    + inversion H2; subst; simpl in *. inversion Graph; subst.
      eexists Tick, _; split; [apply Step_select_cons|].
      split; [constructor|]. constructor. constructor; constructor; assumption.
  - destruct c as [T q head | T body q head | T c | T c1 c2];
      simpl in Graph, W |- *.
    + destruct (Nat.eq_dec q p) as [->|Neq].
      * destruct Graph as [r [U Eq]].
        destruct W as [[SW [DW [EW [HW [TI TS]]]]] Bound].
        pose proof (instantiate_wf head e (next_id s) level _ HW EW eq_refl)
          as [HI HS].
        destruct (search_unify_pair_rename n m (apply_bound_env e head) t
          s s' r NM H1 HI TI U) as [r' [U' RR]].
        rewrite <- (search_instantiate_rel T head e e' _ H0) in U'.
        destruct r as [out|], r' as [out'|]; simpl in Eq, RR;
          try contradiction; inversion Eq; subst.
        -- exists (Answer out'), Stop. split;
             [eapply Step_back_atom_success; [reflexivity|exact U']|].
           split; [now constructor|constructor].
        -- exists Tick, Stop. split;
             [eapply Step_back_atom_failure; [reflexivity|exact U']|].
           split; constructor.
      * inversion Graph; subst. exists Tick, Stop; split;
          [now apply Step_back_atom_other|]. split; constructor.
    + destruct (Nat.eq_dec q p) as [->|Neq].
      * destruct Graph as [r [U Eq]].
        destruct W as [[SW [DW [EW [[Body HW] [TI TS]]]]] Bound].
        pose proof (instantiate_wf head e (next_id s) level _ HW EW eq_refl)
          as [HI HS].
        destruct (search_unify_pair_rename n m (apply_bound_env e head) t
          s s' r NM H1 HI TI U) as [r' [U' RR]].
        rewrite <- (search_instantiate_rel T head e e' _ H0) in U'.
        destruct r as [out|], r' as [out'|]; simpl in Eq, RR;
          try contradiction; inversion Eq; subst.
        -- eexists Tick, _. split;
             [eapply Step_back_implies_success; [reflexivity|exact U']|].
           split; [constructor|constructor; constructor; assumption].
        -- exists Tick, Stop. split;
             [eapply Step_back_implies_failure; [reflexivity|exact U']|].
           split; constructor.
      * inversion Graph; subst. exists Tick, Stop; split;
          [now apply Step_back_implies_other|]. split; constructor.
    + inversion Graph; subst. eexists Tick, _; split; [apply Step_back_forall|].
      split; [constructor|constructor; eapply search_back_forall_successor; eauto].
    + inversion Graph; subst. eexists Tick, _; split; [apply Step_back_and|].
      split; [constructor|constructor; constructor; constructor; assumption].
Qed.

(** Полный шаг получается из атомарного случая и симуляции планировщиков. *)
Theorem search_rename_step : forall n m a b l next,
    n <= m -> search_tree_rel n m a b -> tree_structural n a ->
    step a l next ->
    exists l' next', step b l' next' /\ search_label_rel n m l l' /\
      search_config_rel n m next next'.
Proof.
  intros n m a b l next NM Rel W Step.
  eapply search_step_from_atomic; [|exact Rel|exact W|exact Step].
  intros x y lab dest A R T S.
  eapply search_rename_atomic_step; eauto.
Qed.

(** ** Попозиционная симуляция при поднятии счётчика *)

(** Связь двух заданных исполнений исходного и поднятого листа сводится к
    явно указанной предпосылке атомарной симуляции и корректности листа. *)
Theorem search_raised_streams_from_atomic : forall B d (e : environment B)
    level g s m tr tr',
    next_id s <= m -> leaf_wf d e level g s ->
    (forall a b l next,
      atomic_tree a -> search_tree_rel (next_id s) m a b ->
      tree_structural (next_id s) a -> step a l next ->
      exists l' next', step b l' next' /\
        search_label_rel (next_id s) m l l' /\
        search_config_rel (next_id s) m next next') ->
    executes (Running (Leaf d e level g s)) tr ->
    executes (Running (Leaf d e level g
      {| store := store s; next_id := m |})) tr' ->
    search_stream_rel (next_id s) m tr tr'.
Proof.
  intros B d e level g s m tr tr' NM W Atomic A B0.
  eapply search_stream_from_step; [| | |exact A|exact B0].
  - intros a b l next Rel Struct Step.
    eapply search_step_from_atomic; eauto.
  - constructor. now apply search_initial_leaf_rel.
  - simpl. now apply leaf_structural_initial.
Qed.

(** Попозиционная симуляция для поднятого счётчика не использует допущений
    о завершении поиска или существовании ответа. *)
Corollary search_raised_streams : forall B d (e : environment B)
    level g s m tr tr',
    next_id s <= m -> leaf_wf d e level g s ->
    executes (Running (Leaf d e level g s)) tr ->
    executes (Running (Leaf d e level g
      {| store := store s; next_id := m |})) tr' ->
    search_stream_rel (next_id s) m tr tr'.
Proof.
  intros B d e level g s m tr tr' NM W A B0.
  eapply search_raised_streams_from_atomic; eauto.
  intros a b l next Atom Rel Struct Step.
  eapply search_rename_atomic_step; eauto.
Qed.
