From Stdlib Require Import List Arith Lia Bool Wellfounded.
Import ListNotations.
Require Import Terms Renaming.
Require Export Substitution.SubstitutionWalk.

(** * Полная нормализация

    Полная нормализация [normal] разыменовывает голову терма, затем, если
    получена пара, нормализует обе компоненты в том же хранилище. Всякая
    оставшаяся логическая переменная свободна в хранилище, то есть не
    имеет видимой записи. Нормальная форма, если она существует,
    единственна; циклические связи могут исключить её существование. *)
Inductive normal (s : StoreImpl.t) : runtime_term -> runtime_term -> Prop :=
(** После walk получена свободная логическая переменная. *)
| Normal_variable : forall t x,
    walk s t (LVar x) -> normal s t (LVar x)
(** После [walk] получена eigen-переменная. *)
| Normal_eigen : forall t x,
    walk s t (EVar x) -> normal s t (EVar x)
(** После walk получена константа. *)
| Normal_constant : forall t c,
    walk s t (Cst c) -> normal s t (Cst c)
(** После walk получена пара, затем нормализуются обе её компоненты. *)
| Normal_pair : forall t a b a' b',
    walk s t (Con a b) -> normal s a a' -> normal s b b' ->
    normal s t (Con a' b').

(** Полная нормализация не вводит посторонних листьев. *)
Lemma normal_leaves_in : forall L R s t u,
  normal s t u -> store_leaves_in L R s ->
  term_names_satisfy L R t -> term_names_satisfy L R u.
Proof.
  intros L R s t u N S. induction N; intros T;
    try solve [eapply walk_leaves_in; eauto].
  pose proof (walk_leaves_in _ _ _ _ _ H S T) as [A B].
  unfold term_names_satisfy in *. simpl. auto.
Qed.

(** Нормализация переименованного терма следует из нормализации исходного;
    индукция отдельно обходит обе компоненты пары. *)
Lemma search_normal_rename : forall st a b,
    normal st a b -> forall f st', search_store_rel f st st' ->
    normal st' (rename_free_term f a) (rename_free_term f b).
Proof.
  intros st a b N; induction N; intros f st' R; simpl.
  - apply Normal_variable.
    pose proof (search_walk_rename _ _ _ H f st' R) as W.
    exact W.
  - apply Normal_eigen.
    pose proof (search_walk_rename _ _ _ H f st' R) as W.
    exact W.
  - apply Normal_constant.
    pose proof (search_walk_rename _ _ _ H f st' R) as W.
    exact W.
  - eapply Normal_pair; [|apply IHN1|apply IHN2]; try exact R.
    exact (search_walk_rename _ _ _ H f st' R).
Qed.

(** Пара уже является головой для [walk], поэтому её нормализация не может
    превратиться в переменную или константу. Остаётся нормализовать обе
    компоненты; это разложение понадобится при рассуждении о вложенных термах. *)
Lemma normal_con_inv : forall s a b v,
    normal s (Con a b) v ->
    exists a' b', v = Con a' b' /\ normal s a a' /\ normal s b b'.
Proof.
  intros s a b v N; inversion N; subst;
    match goal with W : walk _ (Con _ _) _ |- _ => inversion W; subst end.
  eauto.
Qed.

(** Нормализация не выводит идентификаторы за общую границу хранилища и
    исходного терма. Сначала это свойство переносится на голову через [walk],
    затем в случае пары — на каждую нормализованную компоненту. *)
Lemma normal_ids_below : forall s t u n,
    normal s t u -> store_below n s -> ids_below n t -> ids_below n u.
Proof.
  intros s t u n H; induction H; intros B T.
  - eapply walk_ids_below; eauto.
  - eapply walk_ids_below; eauto.
  - eapply walk_ids_below; eauto.
  - apply ids_below_pair.
    pose proof (walk_ids_below _ _ _ _ H B T) as P.
    apply ids_below_pair in P as [A C]. split; auto.
Qed.

(** Нормальная форма единственна: совпадают головы walk и по индукции компоненты. *)
Lemma normal_deterministic : forall s t u v,
  normal s t u -> normal s t v -> u = v.
Proof.
  intros s t u v H. revert v.
  induction H; intros v Hv; inversion Hv; subst;
    match goal with
    | H1 : walk _ _ _, H2 : walk _ _ _ |- _ =>
        pose proof (walk_deterministic _ _ _ _ H1 H2) as E;
        inversion E; subst; try reflexivity; try congruence
    end.
  f_equal; eauto.
Qed.

(** В любой модели хранилища замена терма его нормальной формой не меняет
    образа. Разыменование сохраняет образ головы, а для пары индукционные
    предположения позволяют отдельно заменить обе компоненты. *)
Lemma normal_instance : forall s t u rho,
    normal s t u -> store_model rho s -> subst_logical rho t = subst_logical rho u.
Proof.
  intros s t u rho H; induction H; intros Hmodel.
  - eapply walk_instance; eauto.
  - eapply walk_instance; eauto.
  - eapply walk_instance; eauto.
  - transitivity (subst_logical rho (Con a b)).
    + eapply walk_instance; eauto.
    + simpl. now rewrite IHnormal1, IHnormal2 by assumption.
Qed.

(** Как и для [walk], существование результата следует оговорить отдельно:
    единственность нормальной формы ещё не гарантирует её существования. *)
Definition normalizes (s : StoreImpl.t) (t : runtime_term) : Prop :=
  exists u, normal s t u.

(** Если голова уже нормализована, путь разыменования до неё можно добавить
    перед выводом нормализации. Индукция по [walk] восстанавливает каждую
    пройденную связь, не требуя повторно нормализовать её значение. *)
Lemma normal_prepend_walk : forall s t h,
    walk s t h -> forall u, normal s h u -> normal s t u.
Proof.
  intros s t h W; induction W; intros v N; try assumption.
  apply IHW in N. inversion N; subst.
  - eapply Normal_variable, Walk_bound; eauto.
  - eapply Normal_eigen, Walk_bound; eauto.
  - eapply Normal_constant, Walk_bound; eauto.
  - eapply Normal_pair; eauto using Walk_bound.
Qed.

(** Если ни одна логическая переменная терма не имеет записи в хранилище,
    нормализация ничего не изменит. Индукция проверяет это и внутри пары. *)
Lemma unbound_normal_self : forall s t,
    unbound_term s t -> normal s t t.
Proof.
  intros s t; induction t as [x | x | z | c | a IA b IB]; intros U.
  - apply Normal_variable, Walk_free, U, Occurs_variable.
  - apply Normal_eigen, Walk_eigen.
  - destruct z.
  - apply Normal_constant, Walk_constant.
  - eapply Normal_pair; [constructor | apply IA | apply IB];
      intros x X; apply U; [apply Occurs_left | apply Occurs_right]; exact X.
Qed.

(** Нормализацию значения можно предварить логической переменной с этой записью;
    инверсия нормализации добавляет шаг Walk_bound. *)
Lemma normal_bound : forall s x u v,
    StoreImpl.lookup x s = Some u -> normal s u v -> normal s (LVar x) v.
Proof.
  intros s x u v L N; inversion N; subst;
    eauto using normal, Walk_bound.
Qed.

(** ** Обновление хранилища и нормализуемость *)

(** Новая нормальная форма получается подстановкой [u] вместо [x] в старую.
    Индукция по нормализации использует перенос [walk] и нормальность свободного
    терма [u] относительно расширенного хранилища. *)
Lemma normal_bind_root : forall s x u t v,
    StoreImpl.lookup x s = None -> unbound_term (StoreImpl.set x u s) u ->
    normal s t v ->
    normal (StoreImpl.set x u s) t (subst_logical (instance_single x u) v).
Proof.
  intros s x u t v Free U N; induction N; simpl.
  - pose proof (walk_bind_root _ _ _ _ _ Free U H) as W.
    simpl in W. unfold instance_single in *.
    destruct (variable_eq_dec x0 x).
    + eapply normal_prepend_walk; [exact W|].
      apply unbound_normal_self; exact U.
    + now apply Normal_variable.
  - eapply Normal_eigen. exact (walk_bind_root _ _ _ _ _ Free U H).
  - eapply Normal_constant. exact (walk_bind_root _ _ _ _ _ Free U H).
  - eapply Normal_pair.
    + exact (walk_bind_root _ _ _ _ _ Free U H).
    + exact IHN1.
    + exact IHN2.
Qed.

(** Если новое значение и старая голова нормализуются после обновления, то
    нормализуется и исходный терм; индукция разбирает встречу нового ключа. *)
Lemma normalizes_walk_cons : forall x u s,
    normalizes (StoreImpl.set x u s) u -> forall t h,
    walk s t h -> normalizes (StoreImpl.set x u s) h ->
    normalizes (StoreImpl.set x u s) t.
Proof.
  intros x u s [v V] t h W; induction W; intros [z Z];
    try solve [exists z; exact Z].
  destruct (variable_eq_dec x0 x) as [E | E].
  - subst x0; exists v; eapply normal_bound; [apply StoreImpl.lookup_set_eq | exact V].
  - destruct (IHW (ex_intro _ z Z)) as [q Q].
    exists q; eapply normal_bound;
      [rewrite StoreImpl.lookup_set_neq by congruence; eauto | exact Q].
Qed.

(** Если значение нормализуется в обновлённом хранилище, нормализуемость
    прежних термов сохраняется; индукция переносит [walk] и компоненты пары. *)
Lemma normalizes_cons : forall x u s,
    normalizes (StoreImpl.set x u s) u -> forall t,
    normalizes s t -> normalizes (StoreImpl.set x u s) t.
Proof.
  intros x u s [v V] t [n N].
  induction N as [t y W | t y W | t c W | t a b a' b' W A IA B IB].
  all: assert (P := normalizes_walk_cons x u s (ex_intro _ v V) t).
  - apply P with (h := LVar y); [exact W |].
    destruct (variable_eq_dec y x) as [E | E].
    + subst y; exists v; eapply normal_bound; [apply StoreImpl.lookup_set_eq | exact V].
    + exists (LVar y); apply Normal_variable, Walk_free;
        rewrite StoreImpl.lookup_set_neq by assumption; eapply walk_variable_free; eauto.
  - apply P with (h := EVar y); [exact W |].
    exists (EVar y); constructor; constructor.
  - apply P with (h := Cst c); [exact W |].
    exists (Cst c); constructor; constructor.
  - apply P with (h := Con a b); [exact W |].
    destruct IA as [aa AA]; destruct IB as [bb BB].
    exists (Con aa bb); eapply Normal_pair; eauto using Walk_pair.
Qed.

(** Свободное в обновлённом хранилище значение сохраняет нормализуемость:
    оно нормализуется в себя, после чего применяется normalizes_cons. *)
Corollary normalizes_cons_unbound : forall x u s,
    unbound_term (StoreImpl.set x u s) u -> forall t,
    normalizes s t -> normalizes (StoreImpl.set x u s) t.
Proof.
  intros x u s U; apply normalizes_cons.
  exists u; now apply unbound_normal_self.
Qed.

(** Хранилище нормализуемо, если каждый его видимый ключ имеет нормальную
    форму в этом же хранилище. У переменной без записи нормальная форма
    уже есть; для произвольного терма остаётся собрать формы его листьев. *)
Definition store_normalizes s :=
  forall x t, StoreImpl.lookup x s = Some t -> normalizes s (LVar x).

(** В пустом хранилище нет связей, требующих нормализации. *)
Lemma empty_store_normalizes : store_normalizes StoreImpl.empty.
Proof.
  intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
Qed.

(** ** Корректность исходного состояния и поднятие счётчика *)

(** Состояние поиска имеет свежий счётчик и нормализуемое хранилище,
    допустимое по уровням своих ключей. Условие общее для обоих поисков. *)
Definition search_state_wf (s : state) : Prop :=
  fresh_state s /\ store_normalizes (store s) /\ scoped_store (store s).

(** Увеличение одного только счётчика сохраняет корректность состояния. *)
Lemma search_raise_state_wf : forall s m,
    next_id s <= m -> search_state_wf s ->
    search_state_wf {| store := store s; next_id := m |}.
Proof.
  intros s m NM [Fresh [Norm Scope]]. split; [|now split].
  intros x t L. destruct (Fresh x t L) as [X T]. split; [simpl; lia|].
  eapply ids_below_mono; eauto.
Qed.

(** Увеличение счётчика без изменения хранилища сохраняет корректность
    состояния: прежние идентификаторы остаются ниже новой границы. *)
Corollary state_wf_allocate : forall s,
    search_state_wf s ->
    search_state_wf {| store := store s; next_id := S (next_id s) |}.
Proof.
  intros s W. apply (search_raise_state_wf s); [lia|exact W].
Qed.

(** Счётчики связаны тем же сдвигом; свежесть проверяется по каждому
    состоянию отдельно, поскольку состояния ветвей могут отличаться. *)
Definition search_state_rel n m (s s' : state) :=
  n <= next_id s /\ next_id s' = rename_shift n m (next_id s) /\
  search_state_wf s /\ search_state_wf s' /\
  search_store_rel (search_rename_var n m) (store s) (store s').

(** Полная связь состояний влечёт связь, нужную для переноса вычислений. *)
Lemma search_state_rel_raw : forall n m s s',
    search_state_rel n m s s' -> search_raw_state_rel n m s s'.
Proof. intros n m s s' [A [B [_ [_ C]]]]; split; [exact A|]. auto. Qed.

(** Исходное состояние связано с самим собой при поднятом счётчике. *)
Lemma search_raise_state_rel : forall s m,
    next_id s <= m -> search_state_wf s ->
    search_state_rel (next_id s) m s
      {| store := store s; next_id := m |}.
Proof.
  intros s m NM W. unfold search_state_rel; simpl. split; [lia|]. split.
  - unfold rename_shift. rewrite Nat.ltb_irrefl. lia.
  - split; [exact W|]. split; [now apply search_raise_state_wf|].
    apply search_old_store; [exact NM|exact (proj1 W)].
Qed.

(** Выделение без изменения хранилища сдвигает оба счётчика согласованно. *)
Lemma search_allocate_state_rel : forall n m s s',
    n <= m -> search_state_rel n m s s' ->
    search_state_rel n m
      {| store := store s; next_id := S (next_id s) |}
      {| store := store s'; next_id := S (next_id s') |}.
Proof.
  intros n m s s' NM [N [E [W [W' Stores]]]].
  unfold search_state_rel; simpl. split; [lia|]. split.
  - rewrite E. unfold rename_shift.
    assert (A : (next_id s <? n) = false) by (apply Nat.ltb_ge; lia).
    assert (B : (S (next_id s) <? n) = false) by (apply Nat.ltb_ge; lia).
    rewrite A, B. lia.
  - split; [now apply state_wf_allocate|].
    split; [now apply state_wf_allocate|exact Stores].
Qed.

(** Текущий счётчик выделения переименовывается в целевой, на любом уровне. *)
Lemma search_rename_counter : forall n m s s' level,
    n <= m -> search_state_rel n m s s' ->
    search_rename_var n m (next_id s, level) = (next_id s', level).
Proof.
  intros n m s s' level NM [N [E _]].
  unfold search_rename_var; simpl. now rewrite E.
Qed.

(** ** Вычисление с сертификатом нормальной формы *)

(** Условие на хранилище проверяет только переменные с записью, но этого
    достаточно и для произвольной переменной: если поиск не нашёл связи,
    она сама служит своей нормальной формой. *)
Lemma store_normalizes_variable : forall s,
    store_normalizes s -> forall x, normalizes s (LVar x).
Proof.
  intros s S x; destruct (StoreImpl.lookup x s) as [t|] eqn:L.
  - now apply S with (t := t).
  - exists (LVar x); apply Normal_variable, Walk_free; exact L.
Qed.

(** Нормализуемость связей распространяется на все конечные термы; индукция
    по терму использует нормализуемость переменных и строит пары. *)
Lemma store_normalizes_term : forall s,
    store_normalizes s -> forall t, normalizes s t.
Proof.
  intros s S t; induction t as [x|x|z|c|a [a' A] b [b' B]].
  - now apply store_normalizes_variable.
  - exists (EVar x); eapply Normal_eigen; constructor.
  - destruct z.
  - exists (Cst c); eapply Normal_constant; constructor.
  - exists (Con a' b'); eapply Normal_pair; [constructor|exact A|exact B].
Qed.

(** Конечный вывод нормализации даёт доступность рекурсивных вызовов; она
    позволяет построить тотальную нормализацию без численной границы. *)
Module Type NormalFormInterface.
  (** Вычисление нормальной формы при нормализуемости хранилища. *)
  Parameter normal_form : forall (s : StoreImpl.t),
    store_normalizes s -> runtime_term -> runtime_term.
  (** Вычисленная форма удовлетворяет отношению нормализации. *)
  Parameter normal_form_correct : forall s S t,
    normal s t (normal_form s S t).
End NormalFormInterface.

(** Реализация нормализации рекурсией по доказательству доступности. *)
Module NormalFormImplementation : NormalFormInterface.

(** Отношение рекурсивных вызовов: значение связи либо компонент пары
    предшествует исходному терму. *)
Inductive normal_step (s : StoreImpl.t) : runtime_term -> runtime_term -> Prop :=
(** Рекурсивный переход к значению логической переменной с записью. *)
| step_binding : forall x t, StoreImpl.lookup x s = Some t -> normal_step s t (LVar x)
(** Рекурсивный переход к левой компоненте. *)
| step_left : forall a b, normal_step s a (Con a b)
(** Рекурсивный переход к правой компоненте. *)
| step_right : forall a b, normal_step s b (Con a b).

(** Доступность головы переносится назад по walk; индукция обрабатывает связи. *)
Lemma walk_accessible : forall s t h,
    walk s t h -> Acc (normal_step s) h -> Acc (normal_step s) t.
Proof.
  intros s t h W; induction W; intros A; try assumption.
  constructor; intros y Step; inversion Step; subst; try congruence.
  match goal with
  | L : StoreImpl.lookup _ _ = Some _ |- _ => rewrite H in L; inversion L; subst
  end.
  now apply IHW.
Qed.

(** Конечный вывод normal обеспечивает доступность исходного терма;
    индукция использует доступность головы и компонент пары. *)
Lemma normal_accessible : forall s t u,
    normal s t u -> Acc (normal_step s) t.
Proof.
  intros s t u N; induction N.
  - eapply walk_accessible; [exact H|].
    constructor; intros y Step; inversion Step; subst.
    pose proof (walk_variable_free _ _ _ H); congruence.
  - eapply walk_accessible; [exact H|].
    constructor; intros y Step; inversion Step.
  - eapply walk_accessible; [exact H|].
    constructor; intros y Step; inversion Step.
  - eapply walk_accessible; [exact H|].
    constructor; intros y Step; inversion Step; subst; assumption.
Qed.

(** Нормализуемость хранилища даёт вывод [normal] для каждого терма, а
    предыдущая лемма превращает такой вывод в доступность рекурсивных вызовов. *)
Lemma store_accessible : forall s,
    store_normalizes s -> forall t, Acc (normal_step s) t.
Proof.
  intros s S t; destruct (store_normalizes_term s S t) as [u N].
  eapply normal_accessible; exact N.
Qed.

(** Строит нормальную форму с сертификатом рекурсией по доступности: следует
    связям и нормализует обе компоненты пары. *)
Fixpoint normal_form_accessible (s : StoreImpl.t) (t : runtime_term)
    (A : Acc (normal_step s) t) {struct A} :
    {u : runtime_term | normal s t u}.
Proof.
  destruct A as [A].
  destruct t as [x|x|z|c|a b].
  - destruct (StoreImpl.lookup x s) as [u|] eqn:L.
    + destruct (normal_form_accessible s u (A u (step_binding s x u L)))
        as [v V].
      exists v; eapply normal_bound; eauto.
    + exists (LVar x); constructor; constructor; exact L.
  - exists (EVar x); constructor; constructor.
  - destruct z.
  - exists (Cst c); constructor; constructor.
  - destruct (normal_form_accessible s a (A a (step_left s a b))) as [u U].
    destruct (normal_form_accessible s b (A b (step_right s a b))) as [v V].
    exists (Con u v); eapply Normal_pair; [constructor|exact U|exact V].
Defined.

(** Нормальная форма при доказанной нормализуемости хранилища получается
    первой проекцией сертификата, построенного рекурсией по доступности. *)
Definition normal_form (s : StoreImpl.t) (S : store_normalizes s)
    (t : runtime_term) : runtime_term :=
  proj1_sig (normal_form_accessible s t (store_accessible s S t)).

(** Вычисленная форма связана с термом отношением normal по сертификату. *)
Theorem normal_form_correct : forall s S t,
    normal s t (normal_form s S t).
Proof.
  intros; apply (proj2_sig (normal_form_accessible s t
    (store_accessible s S t))).
Qed.

End NormalFormImplementation.
Export NormalFormImplementation.

(** Нормальная форма в точности равна вычисленной: корректность и единственность. *)
Theorem normal_iff_normal_form : forall s S t u,
    normal s t u <-> normal_form s S t = u.
Proof.
  intros s S t u; split.
  - intro H. eapply normal_deterministic; [apply normal_form_correct|exact H].
  - intro E. rewrite <- E. apply normal_form_correct.
Qed.

(** ** Каноническая подстановка и её модели *)

(** [normalizes_variables s sigma] говорит не просто о выполнении связей
    хранилища: каждый образ [sigma x] должен быть именно нормальной формой
    переменной [LVar x] относительно [s]. В частности, свободная переменная
    остаётся собой: если [lookup x s = None], то её образ обязан быть [LVar x].

    Напротив, [store_model sigma s] требует лишь выполнения уравнений для
    имеющихся связей и сам по себе не фиксирует образы свободных переменных.
    Например, в пустом хранилище модель может отобразить свободную переменную
    в константу, но такой выбор не удовлетворяет [normalizes_variables].
    Любой выбор нормальных форм всё же является моделью: это показывает ниже
    [normal_substitution_model]. *)
Definition normalizes_variables (s : StoreImpl.t)
    (sigma : variable -> runtime_term) : Prop :=
  forall x, normal s (LVar x) (sigma x).

(** Нормальная подстановка отображает каждое логическое имя в вычисленную
    нормальную форму его листа [LVar]; для её построения требуется
    свидетельство нормализуемости хранилища. *)
Definition normal_substitution (s : StoreImpl.t) (S : store_normalizes s)
    (x : variable) : runtime_term := normal_form s S (LVar x).

(** Образ переменной является её нормальной формой по normal_form_correct. *)
Theorem normal_substitution_correct : forall s S x,
    normal s (LVar x) (normal_substitution s S x).
Proof. intros; apply normal_form_correct. Qed.

(** Нормализация сохраняет область видимости в scoped_store; индукция
    использует сохранение для walk и для обеих компонент пары. *)
Theorem normal_preserves_scope : forall s t u,
    normal s t u -> scoped_store s -> forall k,
    scoped_term k t -> scoped_term k u.
Proof.
  intros s t u N; induction N; intros S k T;
    try solve [eapply walk_preserves_scope; eauto].
  pose proof (walk_preserves_scope _ _ _ H S k T) as P.
  unfold scoped_term, term_names_satisfy in *.
  simpl in P |- *; destruct P; split; eauto.
Qed.

(** Нормальная подстановка сохраняет ограничения уровней хранилища. *)
Lemma normal_substitution_scoped : forall s (N : store_normalizes s),
  scoped_store s -> scoped_instance (normal_substitution s N).
Proof.
  intros s N Sc x.
  eapply normal_preserves_scope;
    [apply normal_substitution_correct|exact Sc|simpl; lia].
Qed.

(** В нормализующемся хранилище с корректными уровнями каждая переменная
    имеет нормальную форму, допустимую на её уровне: нормализация сохраняет
    ограничение уровней. *)
Corollary scoped_store_normal_forms : forall s,
    scoped_store s -> store_normalizes s ->
    forall x, exists u, normal s (LVar x) u /\ scoped_term (snd x) u.
Proof.
  intros s S N x.
  exists (normal_substitution s N x); split.
  - apply normal_substitution_correct.
  - exact (normal_substitution_scoped s N S x).
Qed.

(** Нормализуемость хранилища даёт конечный [walk] любого терма, даже не
    являющегося ключом: для переменной берётся голова её нормализации,
    остальные головы непосредственны. *)
Lemma store_normalizes_walkable : forall s,
    store_normalizes s -> forall t, walkable s t.
Proof.
  intros s Normal t; unfold walkable.
  destruct t as [x|x|z|c|a b].
  - destruct (store_normalizes_variable s Normal x) as [u N].
    inversion N; subst; eauto.
  - eauto using Walk_eigen.
  - destruct z.
  - eauto using Walk_constant.
  - eauto using Walk_pair.
Qed.

(** В нормальной форме нет логических переменных с записью в хранилище;
    индукция по [normal]. Связанных синтаксических переменных в runtime-термах
    вообще нет. *)
Lemma normal_result_unbound : forall s t u,
    normal s t u -> unbound_term s u.
Proof.
  intros s t u N; induction N; unfold unbound_term in *.
  - intros y O; inversion O; subst; eapply walk_variable_free; eauto.
  - intros y O; inversion O.
  - intros y O; inversion O.
  - intros y O; inversion O; subst; eauto.
Qed.

(** Выбор нормальных форм фиксирует свободную переменную по единственности. *)
Lemma normal_substitution_free : forall s sigma,
    normalizes_variables s sigma ->
    forall x, StoreImpl.lookup x s = None -> sigma x = LVar x.
Proof.
  intros s sigma N x L.
  eapply normal_deterministic; [apply N|].
  constructor; constructor; exact L.
Qed.

(** Выбор нормальных форм не меняет свободный терм; индукция по терму. *)
Lemma instance_unbound_normal_substitution : forall s sigma,
    normalizes_variables s sigma ->
    forall t, unbound_term s t -> subst_logical sigma t = t.
Proof.
  intros s sigma N t; induction t as [x|x|z|c|a IA b IB];
    intros U; simpl; try reflexivity.
  - apply normal_substitution_free with (s := s); auto.
    apply U, Occurs_variable.
  - destruct z.
  - f_equal.
    + apply IA; intros x O; apply U; now apply Occurs_left.
    + apply IB; intros x O; apply U; now apply Occurs_right.
Qed.

(** Применение выбранных нормальных форм даёт normal; индукция по терму
    использует единственность для переменных и инверсию walk для остальных. *)
Lemma instance_normal_substitution : forall s sigma,
    normalizes_variables s sigma ->
    forall t u, normal s t u -> subst_logical sigma t = u.
Proof.
  intros s sigma N t; induction t as [x|x|z|c|a IA b IB];
    intros u H; simpl.
  - eapply normal_deterministic; [apply N|exact H].
  - inversion H; subst; match goal with
      | W : walk s (EVar x) _ |- _ => inversion W; subst
      end; reflexivity.
  - destruct z.
  - inversion H; subst; match goal with
      | W : walk s (Cst c) _ |- _ => inversion W; subst
      end; reflexivity.
  - inversion H; subst; match goal with
      | W : walk s (Con a b) _ |- _ => inversion W; subst
      end; f_equal; eauto.
Qed.

(** Любой тотальный выбор нормальных форм моделирует хранилище без требования
    ограничения области видимости: инверсия связи и применение нормализующей
    подстановки дают уравнение. *)
Lemma normal_substitution_model : forall s sigma,
    normalizes_variables s sigma -> store_model sigma s.
Proof.
  intros s sigma N x t L.
  assert (NormalT : normal s t (sigma x)).
  { pose proof (N x) as Nx.
    inversion Nx; subst;
      match goal with
      | W : walk s (LVar x) _ |- _ =>
          inversion W; subst; try congruence;
          match goal with
          | L' : StoreImpl.lookup x s = Some _ |- _ =>
              rewrite L in L'; inversion L'; subst
          end
      end; eauto using normal. }
  symmetry.
  eapply instance_normal_substitution; eauto.
Qed.

(** Вычисленная нормальная подстановка является моделью хранилища: её образы
    удовлетворяют условию предыдущей леммы по [normal_substitution_correct]. *)
Lemma normal_substitution_is_model : forall s S,
    store_model (normal_substitution s S) s.
Proof.
  intros s S; apply normal_substitution_model.
  exact (normal_substitution_correct s S).
Qed.

(** Нормальная подстановка даёт свидетельство того, что наблюдаемый
    образ терма действительно получается хотя бы в одной модели. *)
Lemma state_observes_consistent : forall s t u,
  search_state_wf s ->
  state_observes s t u ->
  exists rho, subst_logical rho t = u.
Proof.
  intros s t u [_ [N _]] H.
  exists (normal_substitution (store s) N).
  apply H, normal_substitution_is_model.
Qed.

(** Применение модели нормализуемого хранилища к нормальной форме
    переменной даёт её образ в той же модели. Иными словами, всякая
    модель поглощает нормальную подстановку поточечно. *)
Lemma model_absorbs_normal_substitution :
  forall st (S : store_normalizes st) rho,
  store_model rho st ->
  forall x, subst_logical rho (normal_substitution st S x) = rho x.
Proof.
  intros st S rho Model x. symmetry.
  exact (normal_instance st (LVar x) (normal_substitution st S x) rho
    (normal_substitution_correct st S x) Model).
Qed.

(** Применение нормализующей подстановки не зависит от свидетельства
    нормализуемости: оба результата являются нормальными формами терма. *)
Lemma normal_substitution_instance_independent : forall s S S' t,
    subst_logical (normal_substitution s S) t =
    subst_logical (normal_substitution s S') t.
Proof.
  intros s S S' t.
  rewrite (instance_normal_substitution s (normal_substitution s S)
    (normal_substitution_correct s S) t (normal_form s S t)
    (normal_form_correct s S t)).
  rewrite (instance_normal_substitution s (normal_substitution s S')
    (normal_substitution_correct s S') t (normal_form s S' t)
    (normal_form_correct s S' t)).
  eapply normal_deterministic; apply normal_form_correct.
Qed.

(** Теперь посмотрим, как добавление связи влияет на полную нормальную форму.
    Пусть различные [old] и [fresh] свободны в исходном хранилище. По
    [walk_root_rename] связь [old] с [fresh] меняет только результат на голове;
    индукция по [normal] распространяет это изменение на компоненты пар.
    Поэтому новая нормальная форма получается применением
    [instance_single old (LVar fresh)] ко всей старой форме, а не только
    к её голове. В [SubstitutionLower] сохранение размера при таком
    переименовании позволит доказать завершение понижения. *)
Lemma normal_root_rename : forall s old fresh t u,
    old <> fresh -> StoreImpl.lookup old s = None -> StoreImpl.lookup fresh s = None ->
    normal s t u ->
    normal (StoreImpl.set old (LVar fresh) s) t
      (subst_logical (instance_single old (LVar fresh)) u).
Proof.
  intros s old fresh t u Ne Old Fresh N.
  induction N; simpl.
  - pose proof (walk_root_rename _ _ _ _ _ Ne Old Fresh H) as W.
    simpl in W. unfold instance_single in *.
    destruct (variable_eq_dec x old); eapply Normal_variable; exact W.
  - eapply Normal_eigen. exact (walk_root_rename _ _ _ _ _ Ne Old Fresh H).
  - eapply Normal_constant. exact (walk_root_rename _ _ _ _ _ Ne Old Fresh H).
  - eapply Normal_pair.
    + exact (walk_root_rename _ _ _ _ _ Ne Old Fresh H).
    + exact IHN1.
    + exact IHN2.
Qed.

(** При тех же условиях любые нормальные формы одного терма до и после
    добавления связи имеют одинаковый размер: предыдущая лемма строит новую
    форму переименованием, [normal_deterministic] отождествляет её с данной,
    а [rename_logical_var_size] сохраняет размер. *)
Corollary normal_root_rename_size : forall s old fresh t u v,
    old <> fresh -> StoreImpl.lookup old s = None -> StoreImpl.lookup fresh s = None ->
    normal s t u -> normal (StoreImpl.set old (LVar fresh) s) t v ->
    term_size u = term_size v.
Proof.
  intros s old fresh t u v Ne Old Fresh N N'.
  pose proof (normal_root_rename _ _ _ _ _ Ne Old Fresh N) as R.
  pose proof (normal_deterministic _ _ _ _ R N') as E.
  rewrite <- E, rename_logical_var_size; reflexivity.
Qed.

(** ** Представление решения нормальными формами

    Выходное состояние представляет подстановку [rho] ниже [bound], если
    для всех переменных с идентификатором ниже этой границы и на всех
    уровнях действует одна остаточная подстановка. Она допустима по
    уровням, моделирует выходное хранилище и переводит каждую имеющуюся
    нормальную форму такой переменной в её образ при [rho]. Определение
    не предполагает существования всех этих нормальных форм. *)
Definition represents_below (bound : nat) (rho : variable -> runtime_term)
    (out : state) : Prop :=
  exists residual, scoped_instance residual /\
    store_model residual (store out) /\
    forall x u, fst x < bound -> normal (store out) (LVar x) u ->
      rho x = subst_logical residual u.

(** Ниже границы образ переменной факторизуется через её каноническую
    нормальную форму с допустимой остаточной моделью. *)
Lemma represents_below_normal_result : forall bound q out rho
    (N : store_normalizes (store out)),
  fst q < bound ->
  represents_below bound rho out ->
  exists delta, scoped_instance delta /\ store_model delta (store out) /\
    subst_logical delta (normal_substitution (store out) N q) = rho q.
Proof.
  intros bound q out rho N Old [delta [Scoped [Model Factor]]].
  exists delta. split; [exact Scoped|]. split; [exact Model|].
  symmetry. exact (Factor q _ Old (normal_substitution_correct _ N q)).
Qed.

(** Любая допустимая модель уже представлена текущим хранилищем: нормальная
    форма не меняет значения терма в модели хранилища. *)
Lemma model_represents_itself : forall bound rho s,
    scoped_instance rho -> store_model rho (store s) ->
    represents_below bound rho s.
Proof.
  intros bound rho s SC M. exists rho; split; [exact SC|].
  split; [exact M|]. intros x u _ N.
  exact (normal_instance _ _ _ _ N M).
Qed.

(** Нормализуемость выходного хранилища позволяет восстановить поточечное
    совпадение решения с остатком на всей наблюдаемой границе. Для каждой
    переменной выбираем нормальную форму и применяем сохранение образа в модели;
    дополнительной границы на идентификаторы внутри образов не требуется. *)
Lemma represents_below_residual : forall bound rho s,
    store_normalizes (store s) -> represents_below bound rho s ->
    exists q, scoped_instance q /\ store_model q (store s) /\
      same_below bound rho q.
Proof.
  intros bound rho s N [q [SC [M R]]]. exists q; repeat split; try assumption.
  intros x X.
  destruct (store_normalizes_variable _ N x) as [u U].
  rewrite (R x u X U). symmetry. exact (normal_instance _ _ _ _ U M).
Qed.

(** Представление остатка на большей границе сохраняет представление
    исходного решения на меньшей, если решения совпадают на старой границе. *)
Lemma represents_below_same_trans : forall n m rho q out,
    n <= m -> same_below n rho q -> represents_below m q out ->
    represents_below n rho out.
Proof.
  intros n m rho q out Bound Same [r [SC [M R]]].
  exists r; repeat split; try assumption.
  intros x u X U. rewrite (Same x X). apply R; [lia|exact U].
Qed.

(** Представление на большей наблюдаемой границе сохраняется на меньшей;
    само решение и остаток не меняются. *)
Lemma represents_below_mono : forall n m rho out,
    n <= m -> represents_below m rho out -> represents_below n rho out.
Proof.
  intros n m rho out Bound R.
  eapply represents_below_same_trans; [exact Bound| |exact R].
  intros x X; reflexivity.
Qed.

(** Если целевое состояние представляет нормальную подстановку исходного
    хранилища, то оно представляет и каждую допустимую модель этого
    хранилища на той же границе. Единый остаток получается композицией
    исходного остатка с моделью. *)
Lemma answer_coverage_below : forall (rule_out pure_out : state)
    (S : store_normalizes (store rule_out)) (bound : nat),
  scoped_store (store rule_out) ->
  represents_below bound (normal_substitution (store rule_out) S) pure_out ->
  forall rho, scoped_instance rho -> store_model rho (store rule_out) ->
    represents_below bound rho pure_out.
Proof.
  intros rule_out pure_out S Bound Scoped Rep rho SC M.
  destruct Rep as [P [PSC [PM RepP]]].
  (** Единый остаток для всех переменных: композиция модели с [P]. *)
  exists (fun x => subst_logical rho (P x)).
  split.
  - (** Композиция допустимых подстановок допустима. *)
    exact (scoped_instance_compose rho P SC PSC).
  - split.
    + (** Композиция моделирует целевое хранилище: применение [rho]
        к обеим частям уравнения модели [P] даёт уравнение для композиции. *)
      intros x t L.
      change (subst_logical rho (P x) =
        subst_logical (fun y => subst_logical rho (P y)) t).
      rewrite <- (subst_logical_compose rho P t).
      now rewrite (PM x t L).
    + (** Каноническая нормальная форма исходного хранилища сохраняет образ
        в [rho]; сама форма раскрывается через [P] по предположению
        о представлении. *)
      intros x u X N.
      transitivity (subst_logical rho (normal_substitution (store rule_out) S x)).
      * exact (normal_instance (store rule_out) (LVar x)
          (normal_substitution (store rule_out) S x) rho
          (normal_substitution_correct (store rule_out) S x) M).
      * rewrite (RepP x u X N).
        exact (subst_logical_compose rho P u).
Qed.
