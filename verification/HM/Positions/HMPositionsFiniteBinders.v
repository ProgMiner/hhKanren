From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  Rule.RuleFormulas Rule.Search.RuleSearch.

Module RF := RuleFormulas.
Module RS := RuleSearch.

(** * Конечность типов связанных имён достижимых HM-узлов

    Конечность означает наличие полного списка, без предположения
    разрешимости равенства, функциональной экстенсиональности или
    ограничения на значения подстановки. *)

(** Конструктивно перечислимый конечный тип связанных имён. *)
Definition hm_binder_finite (B : Type) : Prop :=
  exists names : list B, forall b, In b names.

(** Пустое исходное пространство связанных имён конечно. *)
Lemma hm_binder_finite_empty : hm_binder_finite Empty_set.
Proof. exists []. intros x. destruct x. Qed.

(** Открытие одного квантора сохраняет конечность. *)
Lemma hm_binder_finite_option : forall B,
    hm_binder_finite B -> hm_binder_finite (option B).
Proof.
  intros B [names Complete]. exists (None :: map Some names).
  intros [b|]; simpl; [right; apply in_map, Complete|now left].
Qed.

(** Произвольный конечный телескоп [GRule] сохраняет конечность. *)
Lemma hm_binder_finite_telescope : forall n B,
    hm_binder_finite B -> hm_binder_finite (RF.binders n B).
Proof.
  induction n as [|n IH]; intros B Finite; simpl; auto.
  apply hm_binder_finite_option. now apply IH.
Qed.

(** При конечном типе связанных имён полный образ любого окружения
    содержится в конечном списке; значения остаются произвольными
    runtime-термами. *)
Lemma hm_finite_binder_environment_values :
    forall B (env : environment B),
    hm_binder_finite B ->
    exists values : list runtime_term, forall b, In (env b) values.
Proof.
  intros B env [names Complete].
  exists (map env names). intros b. now apply in_map, Complete.
Qed.

(** Максимум конечного списка натуральных идентификаторов. *)
Definition hm_finite_id_max (ids : list nat) : nat :=
  fold_right Nat.max 0 ids.

(** Каждый элемент конечного списка не превосходит вычисленного максимума. *)
Lemma hm_finite_id_max_member : forall ids i,
    In i ids -> i <= hm_finite_id_max ids.
Proof.
  induction ids as [|x xs IH]; intros i Member; simpl in Member.
  - contradiction.
  - unfold hm_finite_id_max in *. simpl in *.
    destruct Member as [<-|Member]; [apply Nat.le_max_l|].
    specialize (IH i Member). lia.
Qed.

(** У конечного списка runtime-термов имеется общая строгая граница
    всех логических и eigen-идентификаторов. *)
Lemma hm_finite_terms_bounded : forall values,
    exists bound, forall t, In t values -> ids_below bound t.
Proof.
  intros values. exists (S (hm_finite_id_max (flat_map term_ids values))).
  intros t Member i InTerm.
  assert (I : In i (flat_map term_ids values)).
  { apply in_flat_map. exists t. auto. }
  pose proof (hm_finite_id_max_member _ _ I). lia.
Qed.

(** Даже для произвольной, возможно бесконечно поддержанной [rho] все
    образы значений конечного окружения имеют общую конечную границу ID. *)
Lemma hm_finite_environment_solution_bound :
    forall B (env : environment B) rho,
    hm_binder_finite B ->
    exists bound, forall b, ids_below bound (instance rho (env b)).
Proof.
  intros B env rho Finite.
  destruct (hm_finite_binder_environment_values B env Finite) as [values All].
  destruct (hm_finite_terms_bounded (map (instance rho) values))
    as [bound Bounded].
  exists bound. intros b. apply Bounded. now apply in_map, All.
Qed.

(** Все замыкания контекста имеют конечные пространства связанных имён. *)
Definition hm_finite_closures (ctx : RF.context) : Prop :=
  Forall (fun c => hm_binder_finite (RF.closure_binders c)) ctx.

(** Все значения всех окружений конечного контекста после одной
    произвольной одновременной подстановки имеют общую границу ID. *)
Lemma hm_finite_context_solution_bound : forall ctx rho,
    hm_finite_closures ctx ->
    exists bound, forall c, In c ctx -> forall b,
      ids_below bound (instance rho (RF.closure_env c b)).
Proof.
  induction ctx as [|c ctx IH]; intros rho Finite.
  - exists 0. intros c Member. contradiction.
  - unfold hm_finite_closures in Finite. inversion Finite as [|? ? Head Tail].
    destruct (hm_finite_environment_solution_bound (RF.closure_binders c)
      (RF.closure_env c) rho Head) as [first First].
    destruct (IH rho Tail) as [rest Rest].
    exists (Nat.max first rest). intros selected Member b.
    simpl in Member. destruct Member as [<-|Member].
    + eapply ids_below_mono; [apply Nat.le_max_l|apply First].
    + eapply ids_below_mono; [apply Nat.le_max_r|]. now apply Rest.
Qed.

(** Продолжение обычной конъюнкции хранит конечный контекст и конечное
    пространство связующих текущей цели. *)
Definition hm_finite_continuation (k : RS.continuation) : Prop :=
  hm_finite_closures (RS.rcont_context k) /\
  hm_binder_finite (RS.rcont_binders k).

(** Продолжение [rule] сохраняет тот же тип связующих, что и текущий
    лист; открытая формула после подготовки не вводит произвольный тип. *)
Definition hm_finite_rule_continuation (k : RS.rule_continuation) : Prop :=
  hm_finite_closures (RS.rr_context k) /\
  hm_binder_finite (RS.rr_binders k).

(** Конечность всех активных листьев, контекстов и отложенных
    продолжений дерева поиска. *)
Fixpoint hm_finite_search_tree (tree : RS.search_tree) : Prop :=
  match tree with
  | @RS.RLeaf B ctx _ _ _ _ =>
      hm_finite_closures ctx /\ hm_binder_finite B
  | RS.RSelect ctx rest _ _ _ _ =>
      hm_finite_closures ctx /\ hm_finite_closures rest
  | @RS.RBackchain B ctx _ _ _ _ _ _ =>
      hm_finite_closures ctx /\ hm_binder_finite B
  | @RS.RPrepare B ctx _ _ _ _ _ _ _ _ =>
      hm_finite_closures ctx /\ hm_binder_finite B
  | RS.RSum a b => hm_finite_search_tree a /\ hm_finite_search_tree b
  | RS.RProduct a k =>
      hm_finite_search_tree a /\ hm_finite_continuation k
  | RS.RRuleProduct a k =>
      hm_finite_search_tree a /\ hm_finite_rule_continuation k
  end.

(** Остановленная конфигурация не содержит открытых окружений. *)
Definition hm_finite_search_configuration (cfg : RS.configuration) : Prop :=
  match cfg with
  | RS.RStop => True
  | RS.RRunning tree => hm_finite_search_tree tree
  end.

(** Возобновление обычного продолжения не создаёт новых типов связующих. *)
Lemma hm_finite_resume : forall k s,
    hm_finite_continuation k -> hm_finite_search_tree (RS.resume k s).
Proof. intros [ctx B env level goal] s H. exact H. Qed.

(** Производная [rule] использует тип связующих и окружение сохранённого
    продолжения; тип тела под кванторами не становится типом замыкания. *)
Lemma hm_finite_resume_rule : forall k s N,
    hm_finite_rule_continuation k ->
    hm_finite_search_tree (RS.resume_rule k s N).
Proof.
  intros [ctx B env level q a d fresh matching cont] s N [Context Finite].
  simpl in *. split; [constructor; auto|exact Finite].
Qed.

(** Один реальный переход поиска сохраняет конечность пространств
    связующих во всём результирующем дереве. Случаи выбора клаузы и
    возобновления [rule] используют конечность именно сохранённого
    контекста или продолжения. *)
Theorem hm_finite_search_step :
    forall tree label next, RS.step tree label next ->
    hm_finite_search_tree tree -> hm_finite_search_configuration next.
Proof.
  intros tree label next Step. induction Step;
    cbn [hm_finite_search_tree hm_finite_search_configuration
      hm_finite_continuation hm_finite_rule_continuation] in *;
    intros Finite; try tauto.
  all: cbn [hm_finite_continuation hm_finite_rule_continuation] in *.
  all: try tauto.
  all: try solve [destruct Finite as [Context TypeFinite]; split;
    [exact Context|now apply hm_binder_finite_option]].
  all: try solve [destruct Finite as [Context TypeFinite]; split;
    [constructor; assumption|exact TypeFinite]].
  all: try solve [destruct Finite as [Context Rest];
    inversion Rest; subst; simpl in *; tauto].
  all: try solve [apply hm_finite_resume_rule; tauto].
  all: try solve [split; [apply hm_finite_resume_rule; tauto|tauto]].
  all: try solve [unfold hm_finite_continuation; simpl; tauto].
  all: try solve [unfold hm_finite_rule_continuation; simpl; tauto].
Qed.

(** Конечность сохраняется на любом конечном достижимом префиксе, без
    утверждения об остановке или продуктивности поиска. *)
Theorem hm_finite_search_reachable :
    forall initial reached,
    RS.tree_reaches initial reached ->
    hm_finite_search_tree initial -> hm_finite_search_tree reached.
Proof.
  intros initial reached Reach. induction Reach; intros Finite; auto.
  apply IHReach. exact (hm_finite_search_step _ _ _ H Finite).
Qed.

(** Исходный статический контекст HM содержит только замыкания над
    [Empty_set]. *)
Lemma hm_initial_context_finite : hm_finite_closures hm_context.
Proof.
  unfold hm_finite_closures, hm_context.
  apply Forall_forall. intros c Member. apply in_map_iff in Member.
  destruct Member as (d & <- & InProgram). simpl. apply hm_binder_finite_empty.
Qed.

(** Начальный HM-лист имеет конечные пространства связующих независимо
    от выражения, типа, уровня и начального хранилища. *)
Lemma hm_initial_leaf_finite : forall e t level s,
    hm_finite_search_tree
      (RS.RLeaf hm_context closed_environment level (hm_query e t) s).
Proof.
  intros. simpl. split; [apply hm_initial_context_finite|].
  apply hm_binder_finite_empty.
Qed.

(** В любом достижимом HM-листе текущее пространство связующих конечно,
    а каждое замыкание контекста имеет конечное пространство и конечный
    полный образ окружения, а не только образ используемых имён. *)
Theorem hm_reachable_leaf_finite_environments :
    forall e t level s B ctx (env : environment B) l goal state,
    RS.tree_reaches
      (RS.RLeaf hm_context closed_environment level (hm_query e t) s)
      (RS.RLeaf ctx env l goal state) ->
    hm_binder_finite B /\
    (exists values, forall b, In (env b) values) /\
    forall c, In c ctx ->
      hm_binder_finite (RF.closure_binders c) /\
      exists values, forall b, In (RF.closure_env c b) values.
Proof.
  intros e t level s B ctx env l goal state Reach.
  pose proof (hm_finite_search_reachable _ _ Reach
    (hm_initial_leaf_finite e t level s)) as Finite.
  simpl in Finite. destruct Finite as [Context Binder].
  split; [exact Binder|]. split.
  - now apply hm_finite_binder_environment_values.
  - intros c Member. unfold hm_finite_closures in Context.
    apply Forall_forall with (x := c) in Context; [|exact Member].
    split; [exact Context|].
    now apply hm_finite_binder_environment_values.
Qed.

(** Аналогичное свойство действительно для достижимого обратного вывода:
    выбор клаузы из конечного контекста не может внести произвольный
    бесконечный тип связующих. *)
Theorem hm_reachable_backchain_finite_environments :
    forall e t level s B ctx (env : environment B) l clause p target state,
    RS.tree_reaches
      (RS.RLeaf hm_context closed_environment level (hm_query e t) s)
      (RS.RBackchain ctx env l clause p target state) ->
    hm_binder_finite B /\
    (exists values, forall b, In (env b) values) /\
    forall c, In c ctx ->
      hm_binder_finite (RF.closure_binders c) /\
      exists values, forall b, In (RF.closure_env c b) values.
Proof.
  intros e t level s B ctx env l clause p target state Reach.
  pose proof (hm_finite_search_reachable _ _ Reach
    (hm_initial_leaf_finite e t level s)) as Finite.
  simpl in Finite. destruct Finite as [Context Binder].
  split; [exact Binder|]. split.
  - now apply hm_finite_binder_environment_values.
  - intros c Member. unfold hm_finite_closures in Context.
    apply Forall_forall with (x := c) in Context; [|exact Member].
    split; [exact Context|].
    now apply hm_finite_binder_environment_values.
Qed.

(** После произвольной подстановки все значения текущего окружения и
    всех окружений контекста достижимого HM-листа имеют общую конечную
    границу ID. Это не утверждает равенства функций окружений и не даёт
    переноса рангового вывода с [GForall]. *)
Corollary hm_reachable_leaf_all_environment_values_bounded :
    forall e t level s B ctx (env : environment B) l goal state rho,
    RS.tree_reaches
      (RS.RLeaf hm_context closed_environment level (hm_query e t) s)
      (RS.RLeaf ctx env l goal state) ->
    exists bound,
      (forall b, ids_below bound (instance rho (env b))) /\
      forall c, In c ctx -> forall b,
        ids_below bound (instance rho (RF.closure_env c b)).
Proof.
  intros e t level s B ctx env l goal state rho Reach.
  pose proof (hm_finite_search_reachable _ _ Reach
    (hm_initial_leaf_finite e t level s)) as Finite.
  simpl in Finite. destruct Finite as [Context Binder].
  destruct (hm_finite_environment_solution_bound B env rho Binder)
    as [first First].
  destruct (hm_finite_context_solution_bound ctx rho Context) as [rest Rest].
  exists (Nat.max first rest). split.
  - intros b. eapply ids_below_mono; [apply Nat.le_max_l|apply First].
  - intros c Member b. eapply ids_below_mono; [apply Nat.le_max_r|].
    now apply Rest.
Qed.

(** Тип непосредственно получен из [Empty_set] конечным числом
    применений [option]. Равенство типов здесь является частью сильного
    синтаксического инварианта, а не выводится из одной лишь конечности. *)
Definition hm_binder_telescope (B : Type) : Prop :=
  exists n, B = RF.binders n Empty_set.

(** Исходный тип является пустым телескопом. *)
Lemma hm_binder_telescope_empty : hm_binder_telescope Empty_set.
Proof. exists 0. reflexivity. Qed.

(** Открытие квантора увеличивает глубину телескопа на единицу. *)
Lemma hm_binder_telescope_option : forall B,
    hm_binder_telescope B -> hm_binder_telescope (option B).
Proof. intros B [n ->]. exists (S n). reflexivity. Qed.

(** Все замыкания конкретного контекста имеют телескопическую базу. *)
Definition hm_telescope_closures (ctx : RF.context) : Prop :=
  Forall (fun c => hm_binder_telescope (RF.closure_binders c)) ctx.

(** Обычное продолжение сохраняет телескоп своего листа и контекста. *)
Definition hm_telescope_continuation (k : RS.continuation) : Prop :=
  hm_telescope_closures (RS.rcont_context k) /\
  hm_binder_telescope (RS.rcont_binders k).

(** Продолжение [rule] хранит телескоп исходного листа без изменения
    при вычислении производной. *)
Definition hm_telescope_rule_continuation (k : RS.rule_continuation) : Prop :=
  hm_telescope_closures (RS.rr_context k) /\
  hm_binder_telescope (RS.rr_binders k).

(** Сильный синтаксический инвариант всех узлов и продолжений поиска. *)
Fixpoint hm_telescope_search_tree (tree : RS.search_tree) : Prop :=
  match tree with
  | @RS.RLeaf B ctx _ _ _ _ =>
      hm_telescope_closures ctx /\ hm_binder_telescope B
  | RS.RSelect ctx rest _ _ _ _ =>
      hm_telescope_closures ctx /\ hm_telescope_closures rest
  | @RS.RBackchain B ctx _ _ _ _ _ _ =>
      hm_telescope_closures ctx /\ hm_binder_telescope B
  | @RS.RPrepare B ctx _ _ _ _ _ _ _ _ =>
      hm_telescope_closures ctx /\ hm_binder_telescope B
  | RS.RSum a b => hm_telescope_search_tree a /\ hm_telescope_search_tree b
  | RS.RProduct a k =>
      hm_telescope_search_tree a /\ hm_telescope_continuation k
  | RS.RRuleProduct a k =>
      hm_telescope_search_tree a /\ hm_telescope_rule_continuation k
  end.

(** Остановленная конфигурация не содержит новых связующих. *)
Definition hm_telescope_search_configuration (cfg : RS.configuration) : Prop :=
  match cfg with
  | RS.RStop => True
  | RS.RRunning tree => hm_telescope_search_tree tree
  end.

(** Возобновление обычного продолжения сохраняет тип его связующих. *)
Lemma hm_telescope_resume : forall k s,
    hm_telescope_continuation k -> hm_telescope_search_tree (RS.resume k s).
Proof. intros [ctx B env level goal] s H. exact H. Qed.

(** Производная [rule] помещается в замыкание над тем же телескопом,
    который хранится в сохранённом продолжении. *)
Lemma hm_telescope_resume_rule : forall k s N,
    hm_telescope_rule_continuation k ->
    hm_telescope_search_tree (RS.resume_rule k s N).
Proof.
  intros [ctx B env level q a d fresh matching cont] s N [Context Telescope].
  simpl in *. split; [constructor; auto|exact Telescope].
Qed.

(** Каждый шаг поиска сохраняет точную телескопическую форму типов
    связанных имён, включая выбор клаузы и обе формы произведения. *)
Theorem hm_telescope_search_step :
    forall tree label next, RS.step tree label next ->
    hm_telescope_search_tree tree -> hm_telescope_search_configuration next.
Proof.
  intros tree label next Step. induction Step;
    cbn [hm_telescope_search_tree hm_telescope_search_configuration
      hm_telescope_continuation hm_telescope_rule_continuation] in *;
    intros Telescope; try tauto.
  all: cbn [hm_telescope_continuation hm_telescope_rule_continuation] in *.
  all: try tauto.
  all: try solve [destruct Telescope as [Context TypeTel]; split;
    [exact Context|now apply hm_binder_telescope_option]].
  all: try solve [destruct Telescope as [Context TypeTel]; split;
    [constructor; assumption|exact TypeTel]].
  all: try solve [destruct Telescope as [Context Rest];
    inversion Rest; subst; simpl in *; tauto].
  all: try solve [apply hm_telescope_resume_rule; tauto].
  all: try solve [split; [apply hm_telescope_resume_rule; tauto|tauto]].
  all: try solve [unfold hm_telescope_continuation; simpl; tauto].
  all: try solve [unfold hm_telescope_rule_continuation; simpl; tauto].
Qed.

(** Сильный инвариант сохраняется на любом конечном достижимом префиксе. *)
Theorem hm_telescope_search_reachable :
    forall initial reached,
    RS.tree_reaches initial reached ->
    hm_telescope_search_tree initial -> hm_telescope_search_tree reached.
Proof.
  intros initial reached Reach. induction Reach; intros Telescope; auto.
  apply IHReach. exact (hm_telescope_search_step _ _ _ H Telescope).
Qed.

(** Все исходные программные замыкания HM имеют пустой телескоп. *)
Lemma hm_initial_context_telescope : hm_telescope_closures hm_context.
Proof.
  unfold hm_telescope_closures, hm_context.
  apply Forall_forall. intros c Member. apply in_map_iff in Member.
  destruct Member as (d & <- & InProgram). simpl. apply hm_binder_telescope_empty.
Qed.

(** Любой конечный HM-префикс сохраняет строгую форму типов связующих
    во всём результирующем дереве, включая сохранённые продолжения. *)
Theorem hm_reachable_tree_telescope :
    forall e t level s reached,
    RS.tree_reaches
      (RS.RLeaf hm_context closed_environment level (hm_query e t) s) reached ->
    hm_telescope_search_tree reached.
Proof.
  intros e t level s reached Reach.
  eapply hm_telescope_search_reachable; [exact Reach|].
  simpl. split; [apply hm_initial_context_telescope|apply hm_binder_telescope_empty].
Qed.
