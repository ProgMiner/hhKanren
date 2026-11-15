From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Substitution.Substitution Substitution.SubstitutionNormal
  Unification.Unification Pure.PureFormulas Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformRenaming
  Pure.Search.PureSearchFairness Pure.Search.PureSearchPreparation.
Require Export Pure.Search.PureSearchRenaming.

(** * Старые зависимости и факторизация поднятого поиска

    Попозиционная симуляция ещё не переносит представление решения обратно:
    переименованную eigen-переменную нельзя в общем случае исправить одной
    остаточной подстановкой логических переменных. Контрпример ниже отделяет
    это препятствие от достаточного условия на старые нормальные формы.
    Для ответов корректного исходного листа условие доказывается через
    активность, заморозку старых ключей и область видимости. *)

(** Пример показывает, почему переименование eigen-переменной нельзя
    компенсировать остаточной логической подстановкой. Уровень старого ключа
    здесь равен нулю, а различие возникает уже на одном видимом связывании. *)
Lemma search_rigid_model_back_counterexample :
    exists s s' q,
      scoped_instance q /\ store_model q (store s') /\
      search_store_rel (search_rename_var 1 2) (store s) (store s') /\
      ~ (exists q', store_model q' (store s) /\ same_below 1 q q').
Proof.
  set (x := ((0, 0) : variable)).
  set (q := fun y => if variable_eq_dec y x
                     then (EVar (2, 0) : runtime_term) else LVar y).
  exists {| store := StoreImpl.set x (EVar (1, 0)) StoreImpl.empty; next_id := 2 |}.
  exists {| store := StoreImpl.set x (EVar (2, 0)) StoreImpl.empty; next_id := 3 |}.
  exists q. simpl. repeat split.
  - intros y. unfold q. destruct (variable_eq_dec y x) as [->|N]; simpl; lia.
  - intros y t H. destruct (variable_eq_dec y x) as [->|N].
    + rewrite StoreImpl.lookup_set_eq in H. inversion H; subst. unfold q.
      destruct (variable_eq_dec x x); [reflexivity|contradiction].
    + rewrite StoreImpl.lookup_set_neq in H by exact N. rewrite StoreImpl.lookup_empty in H.
      discriminate.
  - intros y. destruct (variable_eq_dec y x) as [->|N].
    + assert (E : search_rename_var 1 2 x = x).
      { apply search_rename_var_old. unfold x; simpl; lia. }
      rewrite E, !StoreImpl.lookup_set_eq. reflexivity.
    + assert (N' : search_rename_var 1 2 y <> x).
      { intro E. apply N. apply (search_rename_var_injective 1 2); [lia|].
        rewrite E, search_rename_var_old; [reflexivity|unfold x; simpl; lia]. }
      rewrite !StoreImpl.lookup_set_neq by assumption. now rewrite !StoreImpl.lookup_empty.
  - intros y t H. destruct (variable_eq_dec y x) as [->|N].
    + exists x. symmetry. apply search_rename_var_old. unfold x; simpl; lia.
    + rewrite StoreImpl.lookup_set_neq in H by exact N. rewrite StoreImpl.lookup_empty in H.
      discriminate.
  - intros [q' [M Same]].
    assert (A : q' x = EVar (1, 0)).
    { exact (M x (EVar (1, 0)) (StoreImpl.lookup_set_eq x (EVar (1, 0)) StoreImpl.empty)). }
    assert (B : q x = q' x) by (apply Same; unfold x; simpl; lia).
    unfold q in B. destruct (variable_eq_dec x x); [|contradiction].
    rewrite A in B. discriminate.
Qed.

(** Дополнительный контракт обратного переноса моделей: он охватывает все
    уровни старых идентификаторов и сохраняет буквальные значения, включая
    eigen-переменные. Этот контракт не следует из [search_state_rel] вообще. *)
Definition search_model_back n (s s' : state) : Prop :=
  forall q, scoped_instance q -> store_model q (store s') ->
    exists q', scoped_instance q' /\ store_model q' (store s) /\
      same_below n q q'.

(** В runtime-терме идентификаторы всех eigen-переменных принадлежат старой
    сигнатуре; логические переменные могут иметь произвольные идентификаторы
    и уровни. *)
Fixpoint search_eigens_below n (t : runtime_term) : Prop :=
  match t with
  | EVar x => fst x < n
  | Con a b => search_eigens_below n a /\ search_eigens_below n b
  | _ => True
  end.

(** На таком терме предподстановка логических переменных даёт тот же результат,
    что переименование терма с последующей подстановкой; eigen-переменные при
    этом остаются буквально теми же. *)
Lemma search_instance_precompose : forall t n m q,
    search_eigens_below n t ->
    instance (fun x => q (search_rename_var n m x)) t =
      instance q (search_rename_term (search_rename_var n m) t).
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n m q E; simpl in *;
    try reflexivity; try destruct x.
  - now rewrite search_rename_var_old by exact E.
  - destruct E as [A B]. now rewrite (IH n m q A), (IH' n m q B).
Qed.

(** Локальный инвариант зависимостей: после полной нормализации любой
    логической переменной со старым идентификатором могут встретиться только
    eigen-переменные со старыми идентификаторами.
    Он ничего не утверждает о других связях и свежих логических переменных. *)
Definition search_old_normal_eigens n (st : StoreImpl.t) : Prop :=
  forall x u, fst x < n -> normal st (LVar x) u -> search_eigens_below n u.

(** Защищённое имя либо имеет старый идентификатор, либо лежит не выше
    исходного уровня. В частности, новое имя высокого уровня не защищено. *)
Definition search_protected_var n level (x : variable) : Prop :=
  fst x < n \/ snd x <= level.

(** Безопасный runtime-терм содержит только защищённые логические переменные
    и eigen-переменные со старыми идентификаторами. Уровни старых переменных
    ничем не ограничиваются. *)
Fixpoint search_protected_term n level (t : runtime_term) : Prop :=
  match t with
  | LVar x => search_protected_var n level x
  | EVar x => fst x < n
  | BVar x => match x with end
  | Cst _ => True
  | Con a b => search_protected_term n level a /\
               search_protected_term n level b
  end.

(** Видимая связь защищённого ключа ведёт к безопасному терму. Связи новых
    высокоуровневых ключей намеренно не ограничиваются. *)
Definition search_protected_store n level st : Prop :=
  forall x t, search_protected_var n level x -> StoreImpl.lookup x st = Some t ->
    search_protected_term n level t.

(** Ограниченный терм безопасен при любом исходном уровне. *)
Lemma search_ids_protected : forall t n level,
    ids_below n t -> search_protected_term n level t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n level B; simpl.
  - left. apply B; simpl; auto.
  - apply B; simpl; auto.
  - destruct x.
  - exact I.
  - apply ids_below_pair in B as [A B]. split; auto.
Qed.

(** Любое первоначально ограниченное хранилище защищено. *)
Lemma search_protected_store_initial : forall n level st,
    store_below n st -> search_protected_store n level st.
Proof.
  intros n level st Bound x t X L. apply search_ids_protected.
  exact (proj2 (Bound x t L)).
Qed.

(** Безопасность сохраняется разыменованием: для каждой посещённой
    логической переменной применяется условие на её видимую связь. *)
Lemma search_walk_protected : forall st t u,
    walk st t u -> forall n level,
    search_protected_store n level st -> search_protected_term n level t ->
    search_protected_term n level u.
Proof.
  intros st t u W; induction W; intros n level Store Safe; simpl in *;
    try assumption.
  apply IHW; [exact Store|]. eapply Store; eauto.
Qed.

(** Полная нормализация сохраняет безопасность, включая обе ветви пары. *)
Lemma search_normal_protected : forall st t u,
    normal st t u -> forall n level,
    search_protected_store n level st -> search_protected_term n level t ->
    search_protected_term n level u.
Proof.
  intros st t u N; induction N; intros n level Store Safe;
    try solve [eapply search_walk_protected; eauto].
  pose proof (search_walk_protected _ _ _ H n level Store Safe) as Pair.
  simpl in Pair |- *. destruct Pair. split; eauto.
Qed.

(** В безопасном терме идентификаторы всех eigen-переменных старые; сведения о логических
    переменных при этом можно забыть. *)
Lemma search_protected_eigens : forall t n level,
    search_protected_term n level t -> search_eigens_below n t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n level P; simpl in *;
    try tauto; try destruct x. destruct P; split; eauto.
Qed.

(** Защищённое хранилище влечёт именно локальный инвариант, нужный для
    переноса факторизации на всех уровнях старых идентификаторов. *)
Lemma search_protected_store_old_normal : forall n level st,
    search_protected_store n level st -> search_old_normal_eigens n st.
Proof.
  intros n level st Store x u X N. eapply search_protected_eigens.
  eapply search_normal_protected; [exact N|exact Store|]. simpl; now left.
Qed.

(** Обновление сохраняет защиту, если новая связь безопасна всякий раз,
    когда её ключ защищён. Старые видимые записи проверяются через lookup. *)
Lemma search_protected_store_set : forall n level st x t,
    search_protected_store n level st ->
    (search_protected_var n level x -> search_protected_term n level t) ->
    search_protected_store n level (StoreImpl.set x t st).
Proof.
  intros n level st x t Store New y u Safe L.
  destruct (variable_eq_dec y x) as [->|Neq].
  - rewrite StoreImpl.lookup_set_eq in L. inversion L; subst; now apply New.
  - rewrite StoreImpl.lookup_set_neq in L by exact Neq. eapply Store; eauto.
Qed.

(** Контракт успешного понижения сохраняет защищённость хранилища и терма;
    конечный отказ не выдаёт промежуточного состояния. *)
Definition search_lower_protected_result n level
    (r : option (runtime_term * state)) : Prop :=
  match r with
  | None => True
  | Some (u, out) => search_protected_store n level (store out) /\
                       search_protected_term n level u
  end.

(** Понижение к уровню не выше исходного сохраняет защищённые зависимости.
    Это локальная лемма об алгоритме, не утверждение о достижимости вызова. *)
Lemma search_lower_protected_mutual : forall x n level,
    snd x <= level ->
    (forall t s r, lower x t s r ->
      search_protected_store n level (store s) ->
      search_protected_term n level t -> search_lower_protected_result n level r) /\
    (forall t s r, lower_head x t s r ->
      search_protected_store n level (store s) ->
      search_protected_term n level t -> search_lower_protected_result n level r).
Proof.
  intros x n level Low. apply lower_mutind; intros; simpl in *; auto.
  - apply H; [exact H0|]. eapply search_walk_protected; eauto.
  - split.
    + apply search_protected_store_set; [exact H|]. intros _.
      right; simpl; exact Low.
    + right; simpl; exact Low.
  - destruct H2 as [Pa Pb]. destruct (H H1 Pa) as [S Pa'].
    destruct (H0 S Pb) as [S' Pb']. auto.
Qed.

(** Активная логическая переменная либо новая, либо не выше исходного уровня.
    Старые переменные высоких уровней при этом не считаются активными. *)
Definition search_active_var n level (x : variable) : Prop :=
  n <= fst x \/ snd x <= level.

(** Активный терм не содержит старых высокоуровневых логических переменных,
    а все его новые eigen-переменные имеют уровень строго выше исходного. *)
Fixpoint search_active_term n level (t : runtime_term) : Prop :=
  match t with
  | LVar x => search_active_var n level x
  | EVar x => fst x < n \/ level < snd x
  | BVar x => match x with end
  | Cst _ => True
  | Con a b => search_active_term n level a /\ search_active_term n level b
  end.

(** Активное хранилище замкнуто относительно значений активных ключей;
    записи старых высокоуровневых ключей могут иметь любую корректную форму. *)
Definition search_active_store n level st : Prop :=
  forall x t, search_active_var n level x -> StoreImpl.lookup x st = Some t ->
    search_active_term n level t.

(** Если активный терм лежит не выше исходного уровня, все его логические
    переменные защищены, а новые eigen-переменные невозможны. *)
Lemma search_active_scoped_protected : forall t n level,
    search_active_term n level t -> scoped_term level t ->
    search_protected_term n level t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n level A S; simpl in *.
  - right; exact S.
  - destruct A; [assumption|lia].
  - destruct x.
  - exact I.
  - destruct A as [A B], S as [C D]. split; eauto.
Qed.

(** Старый ограниченный терм, допустимый на исходном уровне, активен. *)
Lemma search_old_scoped_active : forall t n level,
    ids_below n t -> scoped_term level t -> search_active_term n level t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n level B S; simpl in *.
  - right; exact S.
  - left. apply B; simpl; auto.
  - destruct x.
  - exact I.
  - apply ids_below_pair in B as [A B]. destruct S as [C D]. split; eauto.
Qed.

(** Изначальное хранилище активно благодаря ограничению идентификаторов и
    области видимости каждого значения относительно его ключа. *)
Lemma search_active_store_initial : forall n level st,
    store_below n st -> scoped_store st -> search_active_store n level st.
Proof.
  intros n level st Bound Scope x t Active L.
  destruct (Bound x t L) as [X T].
  assert (Lev : snd x <= level).
  { destruct Active as [A|A]; [lia|exact A]. }
  apply search_old_scoped_active; [exact T|].
  eapply scoped_term_mono; [exact Lev|]. eapply Scope; exact L.
Qed.

(** Старые ключи выше исходного уровня сохраняют видимый lookup буквально;
    это отдельное свойство происхождения переходов, не следующее из типов. *)
Definition search_frozen_old_high n level initial current : Prop :=
  forall x, fst x < n -> level < snd x ->
    StoreImpl.lookup x current = StoreImpl.lookup x initial.

(** Активность и область видимости защищают все низкоуровневые ключи;
    заморозка и начальная ограниченность защищают остальные старые ключи. *)
Lemma search_active_frozen_protected : forall n level initial current,
    store_below n initial -> scoped_store current ->
    search_active_store n level current ->
    search_frozen_old_high n level initial current ->
    search_protected_store n level current.
Proof.
  intros n level initial current Bound Scope Active Frozen x t Protected L.
  destruct (le_gt_dec (snd x) level) as [Low|High].
  - apply search_active_scoped_protected.
    + eapply Active; [right; exact Low|exact L].
    + eapply scoped_term_mono; [exact Low|]. eapply Scope; exact L.
  - destruct Protected as [Old|Low]; [|lia].
    rewrite (Frozen x Old High) in L. apply search_ids_protected.
    exact (proj2 (Bound x t L)).
Qed.

(** Разыменование активного терма остаётся активным в активном хранилище. *)
Lemma search_walk_active : forall st t u,
    walk st t u -> forall n level,
    search_active_store n level st -> search_active_term n level t ->
    search_active_term n level u.
Proof.
  intros st t u W; induction W; intros n level Store Term; simpl in *;
    try assumption.
  apply IHW; [exact Store|]. eapply Store; eauto.
Qed.

(** Запись активного терма сохраняет активность хранилища независимо от того,
    активен ли сам записываемый ключ. *)
Lemma search_active_store_set : forall n level st x t,
    search_active_store n level st ->
    (search_active_var n level x -> search_active_term n level t) ->
    search_active_store n level (StoreImpl.set x t st).
Proof.
  intros n level st x t Store New y u Active L.
  destruct (variable_eq_dec y x) as [->|Neq].
  - rewrite StoreImpl.lookup_set_eq in L. inversion L; subst; now apply New.
  - rewrite StoreImpl.lookup_set_neq in L by exact Neq. eapply Store; eauto.
Qed.

(** Активный ключ не является старым высокоуровневым, поэтому его обновление
    не меняет ни одной замороженной записи. *)
Lemma search_frozen_active_set : forall n level initial st x t,
    search_frozen_old_high n level initial st -> search_active_var n level x ->
    search_frozen_old_high n level initial (StoreImpl.set x t st).
Proof.
  intros n level initial st x t Frozen Active y Y High.
  rewrite StoreImpl.lookup_set_neq; [now apply Frozen|].
  intro E; subst y. destruct Active; lia.
Qed.

(** Заморозка транзитивна при последовательном выполнении операций. *)
Lemma search_frozen_trans : forall n level a b c,
    search_frozen_old_high n level a b ->
    search_frozen_old_high n level b c ->
    search_frozen_old_high n level a c.
Proof.
  intros n level a b c AB BC x X L. rewrite (BC x X L). apply AB; assumption.
Qed.

(** Успешное понижение сохраняет активность, замораживает старые высокие
    ключи и не опускает счётчик ниже исходной границы. *)
Definition search_lower_active_result n level (s : state)
    (r : option (runtime_term * state)) : Prop :=
  match r with
  | None => True
  | Some (u, out) =>
      n <= next_id out /\ search_active_store n level (store out) /\
      search_frozen_old_high n level (store s) (store out) /\
      search_active_term n level u
  end.

(** Понижение активного терма изменяет только активные ключи, в том числе
    при создании псевдонимов; для отказа промежуточное состояние скрыто. *)
Lemma search_lower_active_mutual : forall x n level,
    (forall t s r, lower x t s r -> n <= next_id s ->
      search_active_store n level (store s) -> search_active_term n level t ->
      search_lower_active_result n level s r) /\
    (forall t s r, lower_head x t s r -> n <= next_id s ->
      search_active_store n level (store s) -> search_active_term n level t ->
      search_lower_active_result n level s r).
Proof.
  intros x n level. apply lower_mutind; intros; simpl in *; try exact I.
  - apply H; auto. eapply search_walk_active; eauto.
  - repeat split; auto.
  - split; [lia|]. split.
    + apply search_active_store_set; [exact H0|]. intros _.
      left; simpl; exact H.
    + split.
      * eapply (search_frozen_active_set n level (store s) (store s) y);
          [unfold search_frozen_old_high; intros; reflexivity|exact H1].
      * left; simpl; exact H.
  - repeat split; auto.
  - repeat split; auto.
  - destruct H3 as [A B]. destruct (H H1 H2 A) as [N [S [F A']]].
    destruct (H0 N S B) as [N' [S' [F' B']]].
    split; [exact N'|]. split; [exact S'|].
    split; [eapply search_frozen_trans; eauto|]. auto.
Qed.

(** Уравнения активны по обеим сторонам; порядок списка не меняется. *)
Definition search_active_work n level (work : list equation) : Prop :=
  Forall (fun ab => search_active_term n level (fst ab) /\
                    search_active_term n level (snd ab)) work.

(** Успешная унификация сохраняет активность, нижнюю границу счётчика и
    заморозку старых высоких ключей; при отказе выходного состояния нет. *)
Definition search_unify_active_result n level (s : state) (r : option state)
    : Prop :=
  match r with
  | None => True
  | Some out => n <= next_id out /\ search_active_store n level (store out) /\
      search_frozen_old_high n level (store s) (store out)
  end.

(** Совместная индукция по унификации: активность голов после [walk],
    псевдонимы [lower] и запись целевого ключа разбираются последовательно. *)
Lemma search_unify_active_mutual : forall n level,
    (forall work s r, unify_work work s r -> n <= next_id s ->
      search_active_store n level (store s) -> search_active_work n level work ->
      search_unify_active_result n level s r) /\
    (forall a b work s r, unify_heads a b work s r -> n <= next_id s ->
      search_active_store n level (store s) -> search_active_term n level a ->
      search_active_term n level b -> search_active_work n level work ->
      search_unify_active_result n level s r).
Proof.
  intros n level. apply unify_mutind; intros; simpl in *; try exact I.
  - repeat split; auto.
  - inversion H2 as [|? ? AB Rest]; subst. simpl in AB. destruct AB as [AA BB].
    eapply H; eauto using search_walk_active.
  - eauto.
  - destruct (proj1 (search_lower_active_mutual x n level) _ _ _ l H0 H1 H3)
      as [N [S [F T]]].
    assert (P : search_active_store n level (store (put x u s'))).
    { simpl. apply search_active_store_set; [exact S|auto]. }
    assert (K : search_frozen_old_high n level (store s') (store (put x u s'))).
    { simpl. eapply (search_frozen_active_set n level (store s') (store s') x);
        [unfold search_frozen_old_high; intros; reflexivity|exact H2]. }
    specialize (H N P H4). destruct result as [out|]; simpl in *; auto.
    destruct H as [N' [S' F']]. split; [exact N'|]. split; [exact S'|].
    eapply search_frozen_trans; [exact F|]. eapply search_frozen_trans; eauto.
  - destruct (proj1 (search_lower_active_mutual x n level) _ _ _ l H0 H1 H2)
      as [N [S [F T]]].
    assert (P : search_active_store n level (store (put x u s'))).
    { simpl. apply search_active_store_set; [exact S|auto]. }
    assert (K : search_frozen_old_high n level (store s') (store (put x u s'))).
    { simpl. eapply (search_frozen_active_set n level (store s') (store s') x);
        [unfold search_frozen_old_high; intros; reflexivity|exact H3]. }
    specialize (H N P H4). destruct result as [out|]; simpl in *; auto.
    destruct H as [N' [S' F']]. split; [exact N'|]. split; [exact S'|].
    eapply search_frozen_trans; [exact F|]. eapply search_frozen_trans; eauto.
  - apply H; auto. unfold search_active_work in *.
    constructor; [simpl; tauto|]. constructor; [simpl; tauto|exact H4].
Qed.

(** Активность типизированного терма не ограничивает связанное имя: его
    runtime-значение проверяется отдельно в лексическом окружении. *)
Fixpoint search_active_formula_term {B} n level (t : term B) : Prop :=
  match t with
  | LVar x => search_active_var n level x
  | EVar x => fst x < n \/ level < snd x
  | BVar _ | Cst _ => True
  | Con a b => search_active_formula_term n level a /\
               search_active_formula_term n level b
  end.

(** Цели и программные формулы активны, когда активны все их термы;
    связанные имена под кванторами по-прежнему проверяются через окружения. *)
Fixpoint search_active_goal {B} n level (g : goal B) : Prop :=
  match g with
  | GAtom _ t => search_active_formula_term n level t
  | GEq a b => search_active_formula_term n level a /\
                search_active_formula_term n level b
  | GTrue | GFalse => True
  | GAnd a b | GOr a b => search_active_goal n level a /\
                          search_active_goal n level b
  | GExists a | GForall a => search_active_goal n level a
  | GImplies d a => search_active_clause n level d /\ search_active_goal n level a
  end
(** Для программной формулы проверяются тела, головы и вложенные формулы. *)
with search_active_clause {B} n level (d : clause B) : Prop :=
  match d with
  | DAtom _ t => search_active_formula_term n level t
  | DImplies g _ t => search_active_goal n level g /\
                       search_active_formula_term n level t
  | DForall a => search_active_clause n level a
  | DAnd a b => search_active_clause n level a /\ search_active_clause n level b
  end.

(** Активное окружение проверяется поточечно, без равенства функций. *)
Definition search_active_environment {B} n level (e : environment B) : Prop :=
  forall x, search_active_term n level (e x).

(** Замыкания сохраняют собственный тип связанных имён и окружение. *)
Definition search_active_closure n level (c : closure) : Prop :=
  search_active_clause n level (closure_clause c) /\
  search_active_environment n level (closure_env c).

(** Активный контекст проверяет каждое замыкание с сохранением порядка. *)
Definition search_active_context n level (d : context) : Prop :=
  Forall (search_active_closure n level) d.

(** Инстанцирование активного терма в активном окружении даёт активный
    runtime-терм, в том числе под произвольным типом связанных имён. *)
Lemma search_instantiate_active : forall B (t : term B) e n level,
    search_active_formula_term n level t -> search_active_environment n level e ->
    search_active_term n level (instantiate e t).
Proof.
  intros B t; induction t; intros e bound level T E; simpl in *; auto.
  destruct T; split; eauto.
Qed.

(** Корректный исходный типизированный терм активен относительно исходных
    границы и уровня, хотя активные термы позже могут содержать свежие имена. *)
Lemma search_formula_wf_active : forall B (t : term B) n level,
    formula_term_wf n level t -> search_active_formula_term n level t.
Proof.
  intros B t; induction t; intros bound level W; simpl in *; try tauto.
  - right; tauto.
  - destruct W; split; eauto.
Qed.

(** Корректные исходные цели и программные формулы активны одновременно. *)
Lemma search_formulas_wf_active :
  (forall B (g : goal B) n level,
    goal_wf n level g -> search_active_goal n level g) /\
  (forall B (c : clause B) n level,
    clause_wf n level c -> search_active_clause n level c).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using search_formula_wf_active.
Qed.

(** Исходный корректный контекст активен: здесь используются и программная формула,
    и все значения окружения каждого замыкания. *)
Lemma search_context_wf_active : forall d n level,
    context_wf n level d -> search_active_context n level d.
Proof.
  intros d n level D. induction D as [|[B c e] d [E C] D IH]; constructor; auto.
  split; simpl.
  - eapply (proj2 search_formulas_wf_active); exact C.
  - intros x. destruct (E x) as [Ids Scope].
    apply search_old_scoped_active; assumption.
Qed.

(** Расширение активного окружения активным значением сохраняет активность. *)
Lemma search_active_environment_extend : forall B (e : environment B) t n level,
    search_active_environment n level e -> search_active_term n level t ->
    search_active_environment n level (extend_environment t e).
Proof. intros B e t n level E T [x|]; simpl; auto. Qed.

(** Обе выделяемые переменные активны, если текущий уровень не ниже исходного;
    для eigen-переменной используется строгий рост уровня при всеобщности. *)
Lemma search_allocated_active : forall n level current s,
    n <= next_id s -> level <= current ->
    search_active_term n level (LVar (next_id s, current)) /\
    search_active_term n level (EVar (next_id s, S current)).
Proof. intros; simpl; split; [left|right]; simpl; lia. Qed.

(** Операционный инвариант состояния объединяет активность видимых связей,
    заморозку старых высоких ключей и нижнюю границу счётчика. *)
Definition search_active_state n level initial (s : state) : Prop :=
  n <= next_id s /\ search_active_store n level (store s) /\
  search_frozen_old_high n level initial (store s).

(** Сохранённое продолжение активно на своём уровне, который может быть
    меньше уровня левой ветви, но не меньше исходного уровня запроса. *)
Definition search_active_continuation n level (k : continuation) : Prop :=
  level <= cont_level k /\ search_active_context n level (cont_context k) /\
  search_active_environment n level (cont_env k) /\
  search_active_goal n level (cont_goal k).

(** Инвариант всего дерева проверяет обе ветви суммы и сохранённое
    продолжение произведения. Каждое состояние сравнивается с одним и тем же
    исходным видимым хранилищем, даже после восстановления продолжения. *)
Fixpoint search_active_tree n level initial (t : search_tree) : Prop :=
  match t with
  | Leaf d e l g s =>
      level <= l /\ search_active_context n level d /\
      search_active_environment n level e /\ search_active_goal n level g /\
      search_active_state n level initial s
  | Select d rem l _ target s =>
      level <= l /\ search_active_context n level d /\
      search_active_context n level rem /\ search_active_term n level target /\
      search_active_state n level initial s
  | Backchain d e l c _ target s =>
      level <= l /\ search_active_context n level d /\
      search_active_environment n level e /\ search_active_clause n level c /\
      search_active_term n level target /\ search_active_state n level initial s
  | Sum a b => search_active_tree n level initial a /\
               search_active_tree n level initial b
  | Product a k => search_active_tree n level initial a /\
                   search_active_continuation n level k
  end.

(** Каждый корректный исходный лист удовлетворяет активному инварианту с
    собственной границей и исходным хранилищем. *)
Lemma search_initial_active_tree : forall B d (e : environment B) level g s,
    leaf_wf d e level g s ->
    search_active_tree (next_id s) level (store s) (Leaf d e level g s).
Proof.
  intros B d e level g s [[Fresh [Norm Scoped]] [D [E G]]]. simpl.
  split; [lia|]. split; [now apply search_context_wf_active|]. split.
  - intros x. destruct (E x) as [Ids Scope].
    now apply search_old_scoped_active.
  - split; [now apply (proj1 search_formulas_wf_active)|].
    split; [lia|]. split.
    + now apply search_active_store_initial.
    + unfold search_frozen_old_high; intros; reflexivity.
Qed.

(** Выделение без записи сохраняет активный инвариант состояния. *)
Lemma search_active_state_allocate : forall n level initial s,
    search_active_state n level initial s ->
    search_active_state n level initial
      {| store := store s; next_id := S (next_id s) |}.
Proof.
  intros n level initial s [N [A F]]. unfold search_active_state; simpl.
  split; [lia|auto].
Qed.

(** Успешная унификация двух активных термов сохраняет активный инвариант
    относительно первоначального хранилища, компонуя заморозку lookup. *)
Lemma search_active_state_unify : forall n level initial a b s out,
    search_active_state n level initial s ->
    search_active_term n level a -> search_active_term n level b ->
    unify [(a, b)] s (Some out) -> search_active_state n level initial out.
Proof.
  intros n level initial a b s out [N [Store Frozen]] A B [_ U].
  assert (Work : search_active_work n level [(a, b)]).
  { constructor; [simpl; auto|constructor]. }
  pose proof (proj1 (search_unify_active_mutual n level) _ _ _ U N Store Work)
    as [N' [Store' Frozen']].
  split; [exact N'|]. split; [exact Store'|].
  eapply search_frozen_trans; eauto.
Qed.

(** Возобновлённый лист активен, если активны сохранённое продолжение и
    состояние ответа; область уровня вызывающей стороны восстанавливается. *)
Lemma search_active_resume : forall n level initial k s,
    search_active_continuation n level k -> search_active_state n level initial s ->
    search_active_tree n level initial (resume k s).
Proof.
  intros n level initial [d B e l g] s K S.
  unfold search_active_continuation in K. simpl in *. tauto.
Qed.

(** Один шаг сохраняет активность работающего преемника и состояния ответа;
    отказ и внутренний такт не налагают условий на несуществующий ответ. *)
Theorem search_active_step : forall tree lab next,
    step tree lab next -> forall n level initial,
    search_active_tree n level initial tree ->
    (match next with Stop => True | Running t => search_active_tree n level initial t end) /\
    (match lab with Tick => True | Answer s => search_active_state n level initial s end).
Proof.
  intros tree lab next Step.
  induction Step; intros n base initial W; simpl in *; try tauto.
  - destruct W as [L [D [E [[AA BB] S]]]]. split; [exact I|].
    eapply (search_active_state_unify n base initial a' b' s s');
      [exact S| | |exact H1].
    + subst a'; eapply search_instantiate_active; eauto.
    + subst b'; eapply search_instantiate_active; eauto.
  - unfold search_active_continuation; simpl; tauto.
  - destruct W as [L [D [E [G S]]]].
    assert (EA : search_active_environment n base
      (extend_environment (LVar (next_id s, level)) env)).
    { apply search_active_environment_extend; [exact E|].
      exact (proj1 (search_allocated_active n base level s (proj1 S) L)). }
    pose proof (search_active_state_allocate n base initial s S) as SA. tauto.
  - destruct W as [L [D [E [G S]]]].
    assert (EA : search_active_environment n base
      (extend_environment (EVar (next_id s, Datatypes.S level)) env)).
    { apply search_active_environment_extend; [exact E|].
      exact (proj2 (search_allocated_active n base level s (proj1 S) L)). }
    pose proof (search_active_state_allocate n base initial s S) as SA.
    split; [|exact I]. split; [lia|]. tauto.
  - destruct W as [L [D [E [[C G] S]]]].
    assert (DC : search_active_context n base
      ({| closure_binders := B; closure_clause := clause; closure_env := env |} :: d)).
    { constructor; [simpl; auto|exact D].
      unfold search_active_closure; simpl; auto. }
    tauto.
  - destruct W as [L [D [E [T S]]]].
    assert (T' : search_active_term n base t').
    { subst t'. eapply search_instantiate_active; eauto. }
    tauto.
  - destruct W as [L [D [R [T S]]]].
    inversion R as [|c cs C Rest]; subst.
    unfold search_active_closure in C; simpl in C. tauto.
  - destruct W as [L [D [E [C [T S]]]]].
    assert (EA : search_active_environment n base
      (extend_environment (LVar (next_id s, level)) env)).
    { apply search_active_environment_extend; [exact E|].
      exact (proj1 (search_allocated_active n base level s (proj1 S) L)). }
    pose proof (search_active_state_allocate n base initial s S) as SA. tauto.
  - destruct W as [L [D [E [Head [T S]]]]]. split; [exact I|].
    eapply (search_active_state_unify n base initial h t s s');
      [exact S| |exact T|exact H0].
    subst h; eapply search_instantiate_active; eauto.
  - destruct W as [L [D [E [[Body Head] [T S]]]]].
    assert (S' : search_active_state n base initial s').
    { eapply (search_active_state_unify n base initial h t s s');
        [exact S| |exact T|exact H0].
      subst h; eapply search_instantiate_active; eauto. }
    tauto.
  - destruct W as [L R]. destruct (IHStep n base initial L) as [_ Obs]. auto.
  - destruct W as [L R]. destruct (IHStep n base initial L) as [Left Obs]. auto.
  - destruct W as [L K]. destruct (IHStep n base initial L) as [_ Out].
    split; [apply search_active_resume; assumption|exact I].
  - destruct W as [L K]. destruct (IHStep n base initial L) as [Left _]. auto.
  - destruct W as [L K]. destruct (IHStep n base initial L) as [Left Out].
    split; [split|exact I].
    + apply search_active_resume; assumption.
    + auto.
Qed.

(** Активность сохраняется вдоль любого конечного продолжающегося префикса. *)
Lemma search_active_reaches : forall tree reached,
    tree_reaches tree reached -> forall n level initial,
    search_active_tree n level initial tree ->
    search_active_tree n level initial reached.
Proof.
  intros tree reached R; induction R; intros n level initial Active.
  - exact Active.
  - apply IHR. exact (proj1 (search_active_step _ _ _ H n level initial Active)).
Qed.

(** Граница всех идентификаторов ограничивает и идентификаторы
    eigen-переменных. *)
Lemma search_ids_imply_old_eigens : forall t n,
    ids_below n t -> search_eigens_below n t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n B; simpl; try exact I.
  - unfold ids_below in B; apply B; simpl; auto.
  - apply ids_below_pair in B as [A B]. split; auto.
Qed.

(** Начальное ограниченное хранилище удовлетворяет локальному инварианту:
    нормализация не выводит старую переменную за границу его записей. *)
Lemma search_old_normal_eigens_initial : forall n st,
    store_below n st -> search_old_normal_eigens n st.
Proof.
  intros n st Bound x u X N. apply search_ids_imply_old_eigens.
  eapply normal_ids_below; [exact N|exact Bound|].
  unfold ids_below; simpl; intros i [<-|[]]; exact X.
Qed.

(** Если старые логические переменные свободны, локальный инвариант
    выполняется даже при произвольных новых eigen-переменных в остальных
    записях хранилища. *)
Lemma search_old_normal_eigens_free : forall n st,
    (forall x, fst x < n -> StoreImpl.lookup x st = None) ->
    search_old_normal_eigens n st.
Proof.
  intros n st Free x u X N.
  assert (E : u = LVar x).
  { eapply normal_deterministic; [exact N|].
    apply Normal_variable, Walk_free, Free, X. }
  subst u. exact I.
Qed.

(** Одного расширения хранилища недостаточно для сохранения локального
    инварианта: произвольная запись старого ключа в новую eigen-переменную его
    нарушает. Следовательно, необходимо использовать происхождение записи
    из корректного поиска и барьер уровней, а не только монотонность lookup. *)
Lemma search_old_dependencies_not_store_monotone :
    search_old_normal_eigens 1 StoreImpl.empty /\
    ~ search_old_normal_eigens 1 (StoreImpl.set (0, 0) (EVar (1, 0)) StoreImpl.empty).
Proof.
  split.
  - apply search_old_normal_eigens_free. intros; apply StoreImpl.lookup_empty.
  - intro Old.
    assert (N : normal (StoreImpl.set (0, 0) (EVar (1, 0)) StoreImpl.empty)
      (LVar (0, 0)) (EVar (1, 0))).
    { eapply Normal_eigen. eapply Walk_bound; [apply StoreImpl.lookup_set_eq|constructor]. }
    specialize (Old (0, 0) (EVar (1, 0)) ltac:(simpl; lia) N).
    simpl in Old; lia.
Qed.

(** Локальный инвариант достаточен для обратного переноса всех допустимых
    моделей. Для новых ключей остаток сначала нормализует исходное хранилище,
    затем применяет целевую модель к переименованным свободным переменным.
    Поэтому не требуется условие на eigen-переменные в записях ключей,
    не связанных со старыми. *)
Theorem search_model_back_old_dependencies : forall n m s s',
    search_state_rel n m s s' -> search_old_normal_eigens n (store s) ->
    search_model_back n s s'.
Proof.
  intros n m s s' Rel Old q Scope Model.
  destruct Rel as [_ [_ [[Fresh [Norm Scoped]] [_ Stores]]]].
  set (sigma := normal_substitution (store s) Norm).
  set (r := fun x => q (search_rename_var n m x)).
  assert (Rscope : scoped_instance r).
  { intros x. unfold r. specialize (Scope (search_rename_var n m x)).
    unfold search_rename_var in Scope; simpl in Scope. exact Scope. }
  assert (Sscope : scoped_instance sigma).
  { intros x. unfold sigma. eapply normal_preserves_scope;
      [apply normal_substitution_correct|exact Scoped|simpl; lia]. }
  assert (Smodel : store_model sigma (store s)).
  { unfold sigma. apply normal_substitution_is_model. }
  exists (fun x => instance r (sigma x)). split.
  - now apply scoped_instance_compose.
  - split.
    + intros x t L. rewrite <- instance_compose, <- (Smodel x t L).
      reflexivity.
    + intros x X. unfold r at 1.
      rewrite <- (search_rename_var_old n m x X) at 1.
      pose proof (normal_substitution_correct (store s) Norm x) as N.
      change (normal (store s) (LVar x) (sigma x)) in N.
      pose proof (search_normal_rename _ _ _ N (search_rename_var n m)
        (store s') Stores) as N'.
      pose proof (normal_instance _ _ _ q N' Model) as Eq.
      change (q (search_rename_var n m x) =
        instance q (search_rename_term (search_rename_var n m) (sigma x))) in Eq.
      rewrite (search_instance_precompose (sigma x) n m q (Old x _ X N)).
      exact Eq.
Qed.

(** Любой ответ корректного исходного листа удовлетворяет локальному
    инварианту старых зависимостей. Активность и заморозка сохраняются вдоль
    поиска; корректность области видимости ответа следует из структурного
    инварианта. Вместе они защищают все старые нормальные формы. *)
Theorem search_reachable_old_normal_eigens : forall B d (e : environment B)
    level g s tree out next,
    leaf_wf d e level g s ->
    tree_reaches (Leaf d e level g s) tree -> step tree (Answer out) next ->
    search_old_normal_eigens (next_id s) (store out).
Proof.
  intros B d e level g s tree out next W Reach Step.
  pose proof (search_initial_active_tree B d e level g s W) as Start.
  pose proof (search_active_reaches _ _ Reach _ _ _ Start) as Active.
  pose proof (proj2 (search_active_step _ _ _ Step (next_id s) level
    (store s) Active)) as OutActive.
  pose proof (leaf_structural_initial d e level g s W) as Struct.
  pose proof (structural_answer_contract _ _ Struct tree out next Reach Step)
    as [OutWF _].
  destruct W as [[Fresh [Norm Scoped]] _].
  destruct OutWF as [_ [_ OutScoped]].
  destruct OutActive as [Bound [Store Frozen]].
  apply search_protected_store_old_normal with (level := level).
  eapply search_active_frozen_protected; eauto.
Qed.

(** Достаточный, но намеренно сильный инвариант: во всех видимых значениях
    хранилища встречаются лишь eigen-переменные со старыми идентификаторами.
    Новые логические переменные и произвольные уровни разрешены. *)
Definition search_store_old_eigens n (s : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x s = Some t -> search_eigens_below n t.

(** Локальный инвариант строго слабее глобального и при непустой старой
    границе: независимая новая связь может содержать новую eigen-переменную. *)
Lemma search_old_dependencies_strictly_weaker :
    search_old_normal_eigens 1 (StoreImpl.set (1, 1) (EVar (1, 1)) StoreImpl.empty) /\
    ~ search_store_old_eigens 1 (StoreImpl.set (1, 1) (EVar (1, 1)) StoreImpl.empty).
Proof.
  split.
  - apply search_old_normal_eigens_free. intros x X.
    rewrite StoreImpl.lookup_set_neq; [apply StoreImpl.lookup_empty|].
    intro E; subst x; simpl in X; lia.
  - intro Old. specialize (Old (1, 1) (EVar (1, 1)) (StoreImpl.lookup_set_eq _ _ _)).
    simpl in Old; lia.
Qed.

(** Этот проверяемый инвариант даёт конструктивный обратный перенос модели.
    Остаток переиндексирует только аргументы; его образы не изменяются, так
    что сохраняются любые внешние eigen-переменные и не требуется ограничивать
    идентификаторы в образах решения. Для достижимых ответов после [forall]
    сильный инвариант не следует считать автоматически выполненным. *)
Theorem search_model_back_old_eigens : forall n m s s',
    search_store_rel (search_rename_var n m) (store s) (store s') ->
    search_store_old_eigens n (store s) -> search_model_back n s s'.
Proof.
  intros n m s s' [Forward Range] Old q Scope Model.
  exists (fun x => q (search_rename_var n m x)). split.
  - intros x. specialize (Scope (search_rename_var n m x)).
    unfold search_rename_var in Scope; simpl in Scope. exact Scope.
  - split.
    + intros x t L.
      rewrite (search_instance_precompose t n m q (Old x t L)).
      apply Model. now rewrite Forward, L.
    + intros x X. now rewrite search_rename_var_old by exact X.
Qed.

(** Замкнутая цель порождает свежую eigen-переменную и связывает с ней свежую
    логическую переменную на том же уровне. *)
Definition search_fresh_eigen_goal : goal Empty_set :=
  GForall (GExists (GEq (BVar None) (BVar (Some None)))).

(** После двух шагов выделения остаётся указанное равенство. *)
Lemma search_fresh_eigen_reaches :
    exists e : environment (option (option Empty_set)),
      tree_reaches (Leaf [] closed_environment 0 search_fresh_eigen_goal
        pure_initial_state)
        (Leaf [] e 1 (GEq (BVar None) (BVar (Some None)))
          {| store := StoreImpl.empty; next_id := 2 |}) /\
      e None = LVar (1, 1) /\ e (Some None) = EVar (0, 1).
Proof.
  eexists; split.
  - eapply Reaches_step; [apply Step_forall|].
    eapply Reaches_step; [apply Step_exists|]. constructor.
  - split; reflexivity.
Qed.

(** Унификация указанных переменных действительно создаёт видимую связь с
    новой eigen-переменной; это конечный успех, а не отсутствие вывода. *)
Lemma search_fresh_eigen_unify :
    unify [(LVar (1, 1), EVar (0, 1))]
      {| store := StoreImpl.empty; next_id := 2 |}
      (Some {| store := StoreImpl.set (1, 1) (EVar (0, 1)) StoreImpl.empty; next_id := 2 |}).
Proof.
  split.
  - constructor; [|constructor]. simpl. split; eexists.
    + apply Normal_variable, Walk_free, StoreImpl.lookup_empty.
    + apply Normal_eigen, Walk_eigen.
  - eapply Unify_walk.
    + apply Walk_free, StoreImpl.lookup_empty.
    + apply Walk_eigen.
    + eapply Unify_left_success with (u := EVar (0, 1))
        (s' := {| store := StoreImpl.empty; next_id := 2 |}).
      * discriminate.
      * apply Lower_walk with (u := EVar (0, 1)); [constructor|].
        apply Lower_eigen; simpl; lia.
      * apply Unify_done.
Qed.

(** Поэтому сильное условие старых eigen-переменных нарушается уже в достижимом
    ответе замкнутого корректного начального листа. Это не контрпример к
    обратному переносу на старых ID: при границе ноль наблюдаемых ID нет. *)
Lemma search_old_eigens_not_invariant :
    leaf_wf [] closed_environment 0 search_fresh_eigen_goal pure_initial_state /\
    exists t (e : environment (option (option Empty_set))) (out : state),
      tree_reaches (Leaf [] closed_environment 0 search_fresh_eigen_goal
        pure_initial_state) t /\
      t = Leaf [] e 1 (GEq (BVar None) (BVar (Some None)))
        {| store := StoreImpl.empty; next_id := 2 |} /\
      step t (Answer out) Stop /\ ~ search_store_old_eigens 0 (store out).
Proof.
  split.
  - apply closed_initial_leaf_wf. unfold closed_goal, search_fresh_eigen_goal.
    simpl; auto.
  - destruct search_fresh_eigen_reaches as [e [Reach [A B]]].
    exists (Leaf [] e 1 (GEq (BVar None) (BVar (Some None)))
      {| store := StoreImpl.empty; next_id := 2 |}), e,
      {| store := StoreImpl.set (1, 1) (EVar (0, 1)) StoreImpl.empty; next_id := 2 |}.
    split; [exact Reach|]. split; [reflexivity|]. split.
    + eapply Step_eq_success; [exact A|exact B|exact search_fresh_eigen_unify].
    + intros H. specialize (H (1, 1) (EVar (0, 1)) (StoreImpl.lookup_set_eq _ _ _)).
      simpl in H; lia.
Qed.

(** При наличии именно этого дополнительного контракта представление
    переносится обратно; образы решения не ограничиваются по идентификаторам. *)
Theorem search_rename_represents_back : forall n s s' rho,
    store_normalizes (store s') -> search_model_back n s s' ->
    represents_below n rho s' -> represents_below n rho s.
Proof.
  intros n s s' rho Norm Back Rep.
  destruct (represents_below_residual n rho s' Norm Rep) as [q [Q [M Same]]].
  destruct (Back q Q M) as [q' [Q' [M' Same']]].
  exists q'; split; [exact Q'|]. split; [exact M'|].
  intros x u X U. rewrite (Same x X), (Same' x X).
  exact (normal_instance _ _ _ _ U M').
Qed.

(** На связанных потоках каждый представляющий целевой ответ имеет
    соответствующий исходный ответ; факторизация переносится при указанном
    дополнительном инварианте именно этой пары состояний. *)
Theorem search_stream_factor_back : forall n m tr tr' out' rho,
    search_stream_rel n m tr tr' -> in_stream (Answer out') tr' ->
    represents_below n rho out' ->
    exists out, in_stream (Answer out) tr /\ search_state_rel n m out out' /\
      (search_model_back n out out' -> represents_below n rho out).
Proof.
  intros n m tr tr' out' rho Streams In Rep.
  destruct (search_stream_answer_back n m tr tr' out' Streams In)
    as [out [Out Rel]].
  exists out; split; [exact Out|]. split; [exact Rel|].
  intros Back. eapply search_rename_represents_back; [|exact Back|exact Rep].
  destruct Rel as [_ [_ [_ [W' _]]]]. exact (proj1 (proj2 W')).
Qed.

(** Перенос представляющего ответа с поднятого счётчика на исходный следует
    из симуляции потоков и инварианта старых нормальных форм. Решение [rho]
    нигде не ограничивается по идентификаторам его образов. *)
Theorem search_raised_factorization : forall B d (e : environment B)
    level g s m tr tr' rho out',
    next_id s <= m -> leaf_wf d e level g s ->
    executes (Running (Leaf d e level g s)) tr ->
    executes (Running (Leaf d e level g
      {| store := store s; next_id := m |})) tr' ->
    in_stream (Answer out') tr' -> represents_below m rho out' ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d e level g s m tr tr' rho out' NM W Ex Ex' In Rep.
  pose proof (search_raised_streams B d e level g s m tr tr' NM W Ex Ex') as R.
  destruct (search_stream_answer_back _ _ _ _ _ R In) as [out [Out Rel]].
  destruct (executes_answer_reaches tr out Out _ Ex) as [tree [next [Reach Step]]].
  assert (Old : search_old_normal_eigens (next_id s) (store out)).
  { eapply search_reachable_old_normal_eigens; eauto. }
  assert (Back : search_model_back (next_id s) out out').
  { eapply search_model_back_old_dependencies; eauto. }
  exists out; split; [exact Out|].
  eapply search_rename_represents_back; [|exact Back|].
  - destruct Rel as [_ [_ [_ [WF _]]]]. exact (proj1 (proj2 WF)).
  - eapply represents_below_same_trans; [exact NM| |exact Rep].
    intros x X; reflexivity.
Qed.
