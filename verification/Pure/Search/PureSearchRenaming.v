From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Substitution.Substitution Substitution.SubstitutionNormal
  Unification.Unification
  Pure.PureFormulas Pure.Search.PureSearchInvariants Pure.Search.PureSearchSoundness
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformRenaming Pure.Search.PureSearchFairness
  Pure.Search.PureSearchPreparation.

(** * Переименование имён поиска при увеличении счётчика

    Фиксированный сдвиг вставляет промежуток перед исходной границей. Он
    действует одновременно на логические и eigen-переменные, но не на уровни.
    Это особенно важно для наблюдения всех уровней старого идентификатора.
    Связь хранилищ сформулирована через видимый [StoreImpl.lookup], а окружений —
    поточечно: ни равенство функций, ни история скрытых записей не нужны.
    Симуляция связывает любые два заданных исполнения позиция за позицией;
    сама по себе она ещё не переносит факторизацию решений между ответами. *)

(** Переименование полного имени сохраняет уровень. *)
Definition search_rename_var (n m : nat) (x : variable) : variable :=
  (rename_shift n m (fst x), snd x).

(** Сдвиг инъективен при увеличении границы. *)
Lemma search_rename_var_injective : forall n m x y,
    n <= m -> search_rename_var n m x = search_rename_var n m y -> x = y.
Proof.
  intros n m [i k] [j l] N E. unfold search_rename_var in E; simpl in E.
  injection E as A B. f_equal; [eapply rename_shift_injective; eauto|exact B].
Qed.

(** Любое старое имя неподвижно независимо от его уровня. *)
Lemma search_rename_var_old : forall n m x,
    fst x < n -> search_rename_var n m x = x.
Proof.
  intros n m [i l] I. unfold search_rename_var, rename_shift; simpl in *.
  assert (E : (i <? n) = true) by (apply Nat.ltb_lt; exact I).
  now rewrite E.
Qed.

(** Новый идентификатор в любой ветви переходит в соответствующий новый. *)
Lemma search_rename_var_fresh : forall n m r l,
    n <= m -> search_rename_var n m (n + r, l) = (m + r, l).
Proof.
  intros n m r l N. unfold search_rename_var, rename_shift; simpl.
  assert (E : (n + r <? n) = false) by (apply Nat.ltb_ge; lia).
  rewrite E. f_equal; lia.
Qed.

(** Переименование одинаково обрабатывает оба свободных пространства имён. *)
Fixpoint search_rename_term {B} (f : variable -> variable) (t : term B)
    : term B :=
  match t with
  | LVar x => LVar (f x)
  | EVar x => EVar (f x)
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (search_rename_term f a) (search_rename_term f b)
  end.

(** Инъективность имён сохраняет синтаксическое различие термов; связанные
    имена не переименовываются и не требуют разрешимого равенства. *)
Lemma search_rename_term_injective : forall B (a b : term B) f,
    (forall x y, f x = f y -> x = y) ->
    search_rename_term f a = search_rename_term f b -> a = b.
Proof.
  intros B a; induction a as [x|x|x|c|a IH b IH'];
    intros t f F E; destruct t; simpl in E; try discriminate;
    inversion E; subst; try reflexivity.
  - f_equal; apply F; congruence.
  - f_equal; apply F; congruence.
  - f_equal; eauto.
Qed.

(** Жёсткий конфликт сохраняется инъективным переименованием; в частности,
    различные eigen-переменные не могут слиться. *)
Lemma search_clash_rename : forall a b f,
    (forall x y, f x = f y -> x = y) -> clash a b ->
    clash (search_rename_term f a) (search_rename_term f b).
Proof.
  intros a b f Inj C. inversion C; subst; simpl; constructor; eauto.
Qed.

(** При сохранении уровней область видимости терма не меняется. *)
Lemma search_rename_scoped : forall t f l,
    (forall x, snd (f x) = snd x) ->
    (scoped_term l (search_rename_term f t) <-> scoped_term l t).
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros f l F; simpl;
    try (rewrite F; tauto); try tauto; try destruct x.
  rewrite IH, IH' by exact F. tauto.
Qed.

(** Окружения сравниваются поточечно после переименования значений. *)
Definition search_env_rel {B} (f : variable -> variable)
    (e e' : environment B) : Prop :=
  forall x, e' x = search_rename_term f (e x).

(** Инстанцирование коммутирует с переименованием связанных окружений. *)
Lemma search_instantiate_rel : forall B (t : term B) e e' f,
    search_env_rel f e e' ->
    instantiate e' (search_rename_term f t) =
      search_rename_term f (instantiate e t).
Proof.
  intros B t; induction t; intros e e' f E; simpl; try reflexivity.
  - apply E.
  - now rewrite (IHt1 e e' f E), (IHt2 e e' f E).
Qed.

(** Расширение окружений сохраняет их отношение без равенства функций. *)
Lemma search_env_rel_extend : forall B (e e' : environment B) f t,
    search_env_rel f e e' ->
    search_env_rel f (extend_environment t e)
      (extend_environment (search_rename_term f t) e').
Proof. intros B e e' f t E [x|]; simpl; auto. Qed.

(** Цели и программные формулы переименовываются под всеми связующими
    конструкциями. *)
Fixpoint search_rename_goal {B} f (g : goal B) : goal B :=
  match g with
  | GAtom p t => GAtom p (search_rename_term f t)
  | GEq a b => GEq (search_rename_term f a) (search_rename_term f b)
  | GTrue => GTrue
  | GFalse => GFalse
  | GAnd a b => GAnd (search_rename_goal f a) (search_rename_goal f b)
  | GOr a b => GOr (search_rename_goal f a) (search_rename_goal f b)
  | GExists a => GExists (search_rename_goal f a)
  | GForall a => GForall (search_rename_goal f a)
  | GImplies d a => GImplies (search_rename_clause f d)
                               (search_rename_goal f a)
  end
(** Программная часть преобразуется совместно с целями. *)
with search_rename_clause {B} f (d : clause B) : clause B :=
  match d with
  | DAtom p t => DAtom p (search_rename_term f t)
  | DImplies g p t => DImplies (search_rename_goal f g) p
                                (search_rename_term f t)
  | DForall a => DForall (search_rename_clause f a)
  | DAnd a b => DAnd (search_rename_clause f a) (search_rename_clause f b)
  end.

(** Старый типизированный терм неподвижен, в том числе связанные имена. *)
Lemma search_old_formula_term : forall B (t : term B) n m level,
    formula_term_wf n level t ->
    search_rename_term (search_rename_var n m) t = t.
Proof.
  intros B t; induction t; intros bound m level W; simpl in *; try reflexivity.
  - rewrite search_rename_var_old by tauto. reflexivity.
  - rewrite search_rename_var_old by tauto. reflexivity.
  - destruct W as [A C].
    now rewrite (IHt1 bound m level A), (IHt2 bound m level C).
Qed.

(** Старый runtime-терм неподвижен даже без ограничения уровней. *)
Lemma search_old_runtime : forall t n m,
    ids_below n t -> search_rename_term (search_rename_var n m) t = t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n m W; simpl in *;
    try reflexivity; try destruct x.
  - rewrite search_rename_var_old; [reflexivity|]. apply W; simpl; auto.
  - rewrite search_rename_var_old; [reflexivity|]. apply W; simpl; auto.
  - apply ids_below_pair in W as [A C]. now rewrite IH, IH' by assumption.
Qed.

(** Старые цели и программные формулы неподвижны на любой глубине кванторов. *)
Lemma search_old_formulas :
  (forall B (g : goal B) n m level, goal_wf n level g ->
    search_rename_goal (search_rename_var n m) g = g) /\
  (forall B (d : clause B) n m level, clause_wf n level d ->
    search_rename_clause (search_rename_var n m) d = d).
Proof.
  apply formula_mutual_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using search_old_formula_term.
Qed.

(** Замыкания сохраняют тип связанных имён, а окружения сравнивают поточечно. *)
Inductive search_closure_rel (f : variable -> variable) : closure -> closure -> Prop :=
| Search_closure_rel : forall B (d : clause B) (e e' : environment B),
    search_env_rel f e e' ->
    search_closure_rel f
      {| closure_binders := B; closure_clause := d; closure_env := e |}
      {| closure_binders := B; closure_clause := search_rename_clause f d;
         closure_env := e' |}.

(** Порядок и кратность замыканий существенны для планировщика. *)
Definition search_context_rel f := Forall2 (search_closure_rel f).

(** Корректный старый контекст связан сам с собой поточечно. *)
Lemma search_old_context : forall d n m level,
    context_wf n level d -> search_context_rel (search_rename_var n m) d d.
Proof.
  intros d n m level W. induction W as [|[B c e] d [E C] W IH].
  - constructor.
  - constructor; [|exact IH].
    rewrite <- (proj2 search_old_formulas B c n m level C) at 2.
    constructor. intros x. symmetry. apply search_old_runtime. exact (proj1 (E x)).
Qed.

(** В целевом хранилище нет лишних видимых ключей, в том числе в промежутке
    сдвига. В обе стороны сравниваются только видимые записи. *)
Definition search_store_rel (f : variable -> variable) (s s' : StoreImpl.t) :=
  (forall x, StoreImpl.lookup (f x) s' = option_map (search_rename_term f) (StoreImpl.lookup x s)) /\
  (forall y t, StoreImpl.lookup y s' = Some t -> exists x, y = f x).

(** Счётчики связаны тем же сдвигом; свежесть проверяется по каждому
    состоянию отдельно, поскольку состояния ветвей могут отличаться. *)
Definition search_state_rel n m (s s' : state) :=
  n <= next_id s /\ next_id s' = rename_shift n m (next_id s) /\
  state_wf s /\ state_wf s' /\
  search_store_rel (search_rename_var n m) (store s) (store s').

(** Хранилище, полностью лежащее ниже старой границы, связано само с собой;
    отсутствие записей выше границы исключает ключи в промежутке сдвига. *)
Lemma search_old_store : forall n m st,
    n <= m -> store_below n st ->
    search_store_rel (search_rename_var n m) st st.
Proof.
  intros n m st NM Below. split.
  - intros [i l]. destruct (lt_dec i n) as [Old|New].
    + rewrite search_rename_var_old by (simpl; lia).
      destruct (StoreImpl.lookup (i, l) st) as [t|] eqn:E; simpl; [|reflexivity].
      f_equal. symmetry. apply search_old_runtime. exact (proj2 (Below _ _ E)).
    + assert (F : n <= fst (search_rename_var n m (i, l))).
      { unfold search_rename_var, rename_shift; simpl.
        assert ((i <? n) = false) by (apply Nat.ltb_ge; lia).
        rewrite H; lia. }
      rewrite (lookup_above_bound n st _ Below F).
      rewrite (lookup_above_bound n st (i, l) Below) by (simpl; lia).
      reflexivity.
  - intros y t H. exists y. symmetry. apply search_rename_var_old.
    exact (proj1 (Below _ _ H)).
Qed.

(** Видимые обновления связанных хранилищ согласованы при инъективном
    переименовании; затенённые записи не рассматриваются. *)
Lemma search_store_set_rel : forall f st st' x t,
    (forall a b, f a = f b -> a = b) -> search_store_rel f st st' ->
    search_store_rel f (StoreImpl.set x t st) (StoreImpl.set (f x) (search_rename_term f t) st').
Proof.
  intros f st st' x t Inj [Forward Range]. split.
  - intros y. destruct (variable_eq_dec y x) as [->|N].
    + now rewrite !StoreImpl.lookup_set_eq.
    + rewrite !StoreImpl.lookup_set_neq; try exact N.
      * apply Forward.
      * intro E; apply N, Inj; exact E.
  - intros y u L. destruct (variable_eq_dec y (f x)) as [->|N].
    + exists x; reflexivity.
    + rewrite StoreImpl.lookup_set_neq in L by exact N. eauto.
Qed.

(** Конечное разыменование коммутирует с переименованием. Для этого не
    нужны ни нормализуемость, ни предположение о завершении произвольного walk. *)
Lemma search_walk_rename : forall st a b,
    walk st a b -> forall f st', search_store_rel f st st' ->
    walk st' (search_rename_term f a) (search_rename_term f b).
Proof.
  intros st a b W; induction W; intros f st' [F Range]; simpl.
  - apply Walk_free. now rewrite F, H.
  - eapply Walk_bound; [rewrite F, H; reflexivity|].
    apply IHW; now split.
  - constructor.
  - constructor.
  - constructor.
Qed.

(** Нормализация переименованного терма следует из нормализации исходного;
    индукция отдельно обходит обе компоненты пары. *)
Lemma search_normal_rename : forall st a b,
    normal st a b -> forall f st', search_store_rel f st st' ->
    normal st' (search_rename_term f a) (search_rename_term f b).
Proof.
  intros st a b N; induction N; intros f st' R; simpl.
  - apply Normal_variable. pose proof (search_walk_rename _ _ _ H f st' R) as W.
    exact W.
  - apply Normal_eigen. pose proof (search_walk_rename _ _ _ H f st' R) as W.
    exact W.
  - apply Normal_constant. pose proof (search_walk_rename _ _ _ H f st' R) as W.
    exact W.
  - eapply Normal_pair; [|apply IHN1|apply IHN2]; try exact R.
    exact (search_walk_rename _ _ _ H f st' R).
Qed.

(** Увеличение одного только счётчика сохраняет корректность состояния. *)
Lemma search_raise_state_wf : forall s m,
    next_id s <= m -> state_wf s ->
    state_wf {| store := store s; next_id := m |}.
Proof.
  intros s m NM [Fresh [Norm Scope]]. split; [|now split].
  intros x t L. destruct (Fresh x t L) as [X T]. split; [simpl; lia|].
  eapply ids_below_mono; eauto.
Qed.

(** Исходное состояние связано с самим собой при поднятом счётчике. *)
Lemma search_raise_state_rel : forall s m,
    next_id s <= m -> state_wf s ->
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

(** Для переноса конечных выводов алгоритма достаточно связи счётчиков и
    видимых записей. Корректность состояний здесь намеренно не предполагается:
    частичные вычисления [lower] могут обрабатываться отдельно от инварианта
    нормализуемости и области видимости. *)
Definition search_raw_state_rel n m (s s' : state) : Prop :=
  n <= next_id s /\ next_id s' = rename_shift n m (next_id s) /\
  search_store_rel (search_rename_var n m) (store s) (store s').

(** Полная связь состояний влечёт связь, нужную для переноса вычислений. *)
Lemma search_state_rel_raw : forall n m s s',
    search_state_rel n m s s' -> search_raw_state_rel n m s s'.
Proof. intros n m s s' [A [B [_ [_ C]]]]; split; [exact A|]. auto. Qed.

(** При обычном выделении сырая связь счётчиков сохраняется. *)
Lemma search_raw_allocate : forall n m s s',
    n <= m -> search_raw_state_rel n m s s' ->
    search_raw_state_rel n m
      {| store := store s; next_id := S (next_id s) |}
      {| store := store s'; next_id := S (next_id s') |}.
Proof.
  intros n m s s' NM [N [E Stores]]. unfold search_raw_state_rel; simpl.
  split; [lia|]. split; [|exact Stores]. rewrite E. unfold rename_shift.
  assert (A : (next_id s <? n) = false) by (apply Nat.ltb_ge; lia).
  assert (B : (S (next_id s) <? n) = false) by (apply Nat.ltb_ge; lia).
  rewrite A, B. lia.
Qed.

(** Одновременная запись переименованного значения сохраняет сырую связь. *)
Lemma search_raw_put : forall n m s s' x t,
    n <= m -> search_raw_state_rel n m s s' ->
    search_raw_state_rel n m (put x t s)
      (put (search_rename_var n m x)
        (search_rename_term (search_rename_var n m) t) s').
Proof.
  intros n m s s' x t NM [N [E Stores]].
  unfold search_raw_state_rel; simpl. split; [exact N|]. split; [exact E|].
  apply search_store_set_rel;
    [intros a b H; exact (search_rename_var_injective n m a b NM H)|].
  exact Stores.
Qed.

(** Сырая связь отображает свежее имя на соответствующее целевое имя. *)
Lemma search_raw_counter : forall n m s s' level,
    search_raw_state_rel n m s s' ->
    search_rename_var n m (next_id s, level) = (next_id s', level).
Proof.
  intros n m s s' level [_ [E _]]. unfold search_rename_var; simpl.
  now rewrite E.
Qed.

(** Оба исхода [lower] сравниваются без построения равенства хранилищ. *)
Definition search_lower_result_rel n m
    (a b : option (runtime_term * state)) : Prop :=
  match a, b with
  | None, None => True
  | Some (t, s), Some (u, s') =>
      u = search_rename_term (search_rename_var n m) t /\
      search_raw_state_rel n m s s'
  | _, _ => False
  end.

(** Одновременный перенос понижения и обработки головы должен учитывать
    последовательные выделения псевдонимов внутри пары. *)
Lemma search_lower_rename_mutual : forall n m x,
    n <= m ->
    (forall t s r, lower x t s r -> forall s',
      search_raw_state_rel n m s s' ->
      exists r', lower (search_rename_var n m x)
        (search_rename_term (search_rename_var n m) t) s' r' /\
        search_lower_result_rel n m r r') /\
    (forall t s r, lower_head x t s r -> forall s',
      search_raw_state_rel n m s s' ->
      exists r', lower_head (search_rename_var n m x)
        (search_rename_term (search_rename_var n m) t) s' r' /\
        search_lower_result_rel n m r r').
Proof.
  intros n m x NM. apply lower_mutind; intros.
  - destruct (H s' H0) as [r' [L R]]. exists r'; split; [|exact R].
    eapply Lower_walk; [|exact L].
    eapply search_walk_rename; [exact w|exact (proj2 (proj2 H0))].
  - exists None; split; [constructor|exact I].
  - exists (Some (LVar (search_rename_var n m y), s')); split.
    + apply Lower_variable.
      * intro E; apply n0; exact (search_rename_var_injective n m y x NM E).
      * exact l.
    + simpl; auto.
  - exists (Some (LVar (next_id s', snd x),
      put (search_rename_var n m y) (LVar (next_id s', snd x))
        {| store := store s'; next_id := S (next_id s') |})). split.
    + simpl. replace (snd x) with (snd (search_rename_var n m x))
        by reflexivity.
      apply Lower_younger.
      * intro E; apply n0; exact (search_rename_var_injective n m y x NM E).
      * exact l.
    + simpl. pose proof (search_raw_counter n m s s' (snd x) H) as C.
      rewrite <- C. split; [reflexivity|].
      change (search_raw_state_rel n m
        (put y (LVar (next_id s, snd x))
          {| store := store s; next_id := S (next_id s) |})
        (put (search_rename_var n m y)
          (search_rename_term (search_rename_var n m) (LVar (next_id s, snd x)))
          {| store := store s'; next_id := S (next_id s') |})).
      apply search_raw_put; [exact NM|]. now apply search_raw_allocate.
  - exists (Some (EVar (search_rename_var n m y), s')); split;
      [apply Lower_eigen; exact l|simpl; auto].
  - exists None; split; [apply Lower_escape; exact l|exact I].
  - exists (Some (Cst c, s')); split; [constructor|simpl; auto].
  - destruct (H s' H0) as [[p|] [L R]]; [destruct p; contradiction|].
    exists None; split; [eapply Lower_pair_left_failure; exact L|exact I].
  - destruct (H s'0 H1) as [[p|] [L R]];
      [destruct p as [v mid]|contradiction].
    simpl in R. destruct R as [-> Mid].
    destruct (H0 mid Mid) as [[p|] [R Rrel]]; [destruct p; contradiction|].
    exists None; split; [eapply Lower_pair_right_failure; eauto|exact I].
  - destruct (H s'0 H1) as [[p|] [L R]];
      [destruct p as [v mid]|contradiction].
    simpl in R. destruct R as [-> Mid].
    destruct (H0 mid Mid) as [[p|] [R Rrel]];
      [destruct p as [z out]|contradiction].
    simpl in Rrel. destruct Rrel as [-> Out].
    exists (Some (Con (search_rename_term (search_rename_var n m) a')
      (search_rename_term (search_rename_var n m) b'), out)).
    split; [eapply Lower_pair_success; eauto|simpl; auto].
Qed.

(** Список уравнений переименовывается по обеим сторонам, сохраняя порядок. *)
Definition search_rename_work n m (work : list equation) : list equation :=
  map (fun ab => (search_rename_term (search_rename_var n m) (fst ab),
                  search_rename_term (search_rename_var n m) (snd ab))) work.

(** Успех унификации сравнивает сырые состояния; отказ соответствует отказу. *)
Definition search_unify_result_rel n m (a b : option state) : Prop :=
  match a, b with
  | None, None => True
  | Some s, Some s' => search_raw_state_rel n m s s'
  | _, _ => False
  end.

(** Переименование не превращает жёсткую голову в логическую переменную. *)
Lemma search_rename_non_variable : forall t f,
    non_variable t -> non_variable (search_rename_term f t).
Proof. intros [x|x|x|c|a b] f H; simpl in *; auto; destruct x. Qed.

(** Взаимный перенос вычисления списка уравнений и обработки голов сохраняет
    точный исход [None] либо соответствие состояний успешного исхода. *)
Lemma search_unify_work_rename_mutual : forall n m,
    n <= m ->
    (forall work s r, unify_work work s r -> forall s',
      search_raw_state_rel n m s s' ->
      exists r', unify_work (search_rename_work n m work) s' r' /\
        search_unify_result_rel n m r r') /\
    (forall a b work s r, unify_heads a b work s r -> forall s',
      search_raw_state_rel n m s s' ->
      exists r', unify_heads (search_rename_term (search_rename_var n m) a)
        (search_rename_term (search_rename_var n m) b)
        (search_rename_work n m work) s' r' /\
        search_unify_result_rel n m r r').
Proof.
  intros n m NM.
  assert (Inj : forall x y, search_rename_var n m x = search_rename_var n m y ->
      x = y) by (intros; eapply (search_rename_var_injective n m); eauto).
  apply unify_mutind; intros.
  - exists (Some s'); split; [constructor|exact H].
  - destruct (H s' H0) as [r' [U R]]. exists r'; split; [|exact R].
    unfold search_rename_work in *; simpl in *.
    eapply Unify_walk.
    + eapply search_walk_rename; [exact w|exact (proj2 (proj2 H0))].
    + eapply search_walk_rename; [exact w0|exact (proj2 (proj2 H0))].
    + exact U.
  - destruct (H s' H0) as [r' [U R]]. exists r'; split;
      [now apply Unify_equal|exact R].
  - destruct (proj1 (search_lower_rename_mutual n m x NM) _ _ _ l s' H)
      as [[p|] [L R]]; [destruct p; contradiction|].
    exists None; split; [|exact I]. simpl. apply Unify_left_failure; [|exact L].
    intro E. apply n0. eapply search_rename_term_injective; [exact Inj|exact E].
  - destruct (proj1 (search_lower_rename_mutual n m x NM) _ _ _ l s'0 H0)
      as [[p|] [L R]]; [destruct p as [v mid]|contradiction].
    simpl in R. destruct R as [-> Mid].
    destruct (H (put (search_rename_var n m x)
      (search_rename_term (search_rename_var n m) u) mid)) as [r' [U RR]].
    + now apply search_raw_put.
    + exists r'; split; [|exact RR]. simpl. eapply Unify_left_success;
        [|exact L|exact U].
      intro E. apply n0. eapply search_rename_term_injective;
        [exact Inj|exact E].
  - destruct (proj1 (search_lower_rename_mutual n m x NM) _ _ _ l s' H)
      as [[p|] [L R]]; [destruct p; contradiction|].
    exists None; split; [|exact I]. simpl. apply Unify_right_failure;
      [now apply search_rename_non_variable|exact L].
  - destruct (proj1 (search_lower_rename_mutual n m x NM) _ _ _ l s'0 H0)
      as [[p|] [L R]]; [destruct p as [v mid]|contradiction].
    simpl in R. destruct R as [-> Mid].
    destruct (H (put (search_rename_var n m x)
      (search_rename_term (search_rename_var n m) u) mid)) as [r' [U RR]].
    + now apply search_raw_put.
    + exists r'; split; [|exact RR]. simpl. eapply Unify_right_success;
        [now apply search_rename_non_variable|exact L|exact U].
  - destruct (H s' H0) as [r' [U R]]. exists r'; split; [|exact R].
    simpl. eapply Unify_pair.
    + intro E. apply n0. eapply search_rename_term_injective;
        [exact Inj|exact E].
    + exact U.
  - exists None; split; [|exact I]. apply Unify_clash.
    now apply search_clash_rename.
Qed.

(** Предпосылка нормализуемости уравнений также переносится поэлементно. *)
Lemma search_normal_work_rename : forall work st st' n m,
    normal_work st work -> search_store_rel (search_rename_var n m) st st' ->
    normal_work st' (search_rename_work n m work).
Proof.
  intros work st st' n m W R. induction W as [|[a b] work [A B] W IH].
  - constructor.
  - unfold search_rename_work in *. simpl. constructor; [|exact IH].
    simpl in *. destruct A as [u U], B as [v V]. split; eexists;
      eapply search_normal_rename; eauto.
Qed.

(** Эквивариантность спецификации [unify] включает и конечный отказ, и успех;
    предпосылки корректности состояний для этого утверждения не нужны. *)
Theorem search_unify_rename : forall n m work s r s',
    n <= m -> search_raw_state_rel n m s s' -> unify work s r ->
    exists r', unify (search_rename_work n m work) s' r' /\
      search_unify_result_rel n m r r'.
Proof.
  intros n m work s r s' NM Rel [Norm U].
  destruct (proj1 (search_unify_work_rename_mutual n m NM) _ _ _ U s' Rel)
    as [r' [U' R]]. exists r'; split; [|exact R]. split; [|exact U'].
  eapply search_normal_work_rename; [exact Norm|exact (proj2 (proj2 Rel))].
Qed.

(** Сдвиг строго монотонен по идентификатору, включая границу вставки. *)
Lemma search_shift_lt : forall n m i j,
    n <= m -> i < j -> rename_shift n m i < rename_shift n m j.
Proof.
  intros n m i j NM IJ. unfold rename_shift.
  destruct (i <? n) eqn:I; destruct (j <? n) eqn:J;
    apply Nat.ltb_lt in I || apply Nat.ltb_ge in I;
    apply Nat.ltb_lt in J || apply Nat.ltb_ge in J; lia.
Qed.

(** Все идентификаторы ограниченного runtime-терма остаются ниже сдвинутой
    границы, независимо от уровней и конструктора переменной. *)
Lemma search_rename_ids : forall t n m bound,
    n <= m -> ids_below bound t ->
    ids_below (rename_shift n m bound)
      (search_rename_term (search_rename_var n m) t).
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n m bound NM B; simpl in *.
  - unfold ids_below in *. simpl in *. intros i [<-|[]].
    unfold search_rename_var; simpl. apply search_shift_lt; [exact NM|].
    apply B; auto.
  - unfold ids_below in *. simpl in *. intros i [<-|[]].
    unfold search_rename_var; simpl. apply search_shift_lt; [exact NM|].
    apply B; auto.
  - destruct x.
  - unfold ids_below; simpl; intuition.
  - apply ids_below_pair in B as [A B]. apply ids_below_pair; split; eauto.
Qed.

(** Для одного корректно ограниченного уравнения успешные состояния после
    унификации связаны уже полным отношением [search_state_rel]. *)
Theorem search_unify_pair_rename : forall n m a b s s' r,
    n <= m -> search_state_rel n m s s' ->
    ids_below (next_id s) a -> ids_below (next_id s) b ->
    unify [(a, b)] s r ->
    exists r', unify [(search_rename_term (search_rename_var n m) a,
                       search_rename_term (search_rename_var n m) b)] s' r' /\
      match r, r' with
      | None, None => True
      | Some out, Some out' => search_state_rel n m out out'
      | _, _ => False
      end.
Proof.
  intros n m a b s s' r NM Rel A B U.
  destruct (search_unify_rename n m [(a,b)] s r s' NM
    (search_state_rel_raw _ _ _ _ Rel) U) as [r' [U' Raw]].
  simpl in U'. exists r'; split; [exact U'|].
  destruct r as [out|], r' as [out'|]; simpl in Raw |- *; try contradiction;
    try exact I.
  destruct Rel as [N [Counter [SW [SW' StoreRel]]]].
  destruct (unification_state_wf a b s out SW A B U) as [OW _].
  assert (A' : ids_below (next_id s')
      (search_rename_term (search_rename_var n m) a)).
  { rewrite Counter. now apply search_rename_ids. }
  assert (B' : ids_below (next_id s')
      (search_rename_term (search_rename_var n m) b)).
  { rewrite Counter. now apply search_rename_ids. }
  destruct (unification_state_wf _ _ _ _ SW' A' B' U') as [OW' _].
  destruct Raw as [R0 [R1 R2]]. unfold search_state_rel.
  split; [exact R0|]. split; [exact R1|]. split; [exact OW|]. auto.
Qed.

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
      (Select d' r' level p (search_rename_term (search_rename_var n m) t) s')
| Search_back_rel : forall B d d' (e e' : environment B) level c p t s s',
    search_context_rel (search_rename_var n m) d d' ->
    search_env_rel (search_rename_var n m) e e' ->
    search_state_rel n m s s' ->
    search_tree_rel n m (Backchain d e level c p t s)
      (Backchain d' e' level (search_rename_clause (search_rename_var n m) c)
        p (search_rename_term (search_rename_var n m) t) s')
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
        (search_rename_term (search_rename_var n m) t) (snd (fresh level s'))).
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
    search_tree_rel n m (Select d d level p (instantiate e t) s)
      (Select d' d' level p
        (instantiate e' (search_rename_term (search_rename_var n m) t)) s').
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
      destruct (search_unify_pair_rename n m (instantiate e b) (instantiate e t)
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
        destruct (search_unify_pair_rename n m (instantiate e head) t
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
        destruct (search_unify_pair_rename n m (instantiate e head) t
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
