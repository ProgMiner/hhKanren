From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Renaming.

Require Export Store.

(** * Состояние поиска и модели хранилища

    Связи хранилища можно читать как уравнения, решениями которых служат
    тотальные синтаксические подстановки. Для сравнения таких решений
    воспользуемся композицией подстановок. *)

(** Подстановка [rho] факторизуется через [sigma], если существует одна
    остаточная подстановка, которая превращает каждый образ [sigma]
    в соответствующий образ [rho]. Это глобальное требование; при
    унификации со свежими псевдонимами понадобится его ограниченная форма. *)
Definition factors_through (rho sigma : variable -> runtime_term) : Prop :=
  exists residual, forall x, rho x = instance residual (sigma x).

(** Тождественная подстановка допускает произвольное решение как остаток. *)
Lemma factors_through_identity : forall rho,
    factors_through rho (fun x => LVar x).
Proof. intros rho; exists rho; reflexivity. Qed.

(** Остаточные подстановки компонуются при последовательной факторизации:
    подставляем одно равенство в другое и используем [instance_compose]. *)
Lemma factors_through_trans : forall rho sigma tau,
    factors_through rho sigma -> factors_through sigma tau ->
    factors_through rho tau.
Proof.
  intros rho sigma tau [r R] [q Q].
  exists (fun x => instance r (q x)); intro x.
  rewrite R, Q, instance_compose; reflexivity.
Qed.

(** Совпадение ниже [n] транзитивно, если второе совпадение задано до [m ≥ n];
    для каждого старого идентификатора составляем равенства. *)
Lemma same_below_trans : forall n m rho sigma tau,
    n <= m -> same_below n rho sigma -> same_below m sigma tau ->
    same_below n rho tau.
Proof. intros n m rho sigma tau L A B x X; rewrite A by exact X;
  apply B; lia. Qed.

(** ** Состояние подстановки

    Состояние дополняет хранилище счётчиком выделения. Записи сами по себе
    не задают единственной тотальной подстановки: их можно удовлетворить
    разными способами. Разыменование и нормализация, рассмотренные ниже,
    определят, как вычислять термы по цепочкам записей. *)

(** Состояние хранит видимые связи и следующий идентификатор. Сам тип
    не гарантирует свежести [next_id]: отдельно проверяются границы
    хранилища и обрабатываемых термов. Уровень выделяемого имени задаётся
    независимо от счётчика. *)
Record state : Type := {
  (** Текущее хранилище видимых связей. *)
  store : StoreImpl.t;
  (** Идентификатор для следующего выделения; свежесть является инвариантом. *)
  next_id : nat
}.

(** Обновляет связь, не изменяя счётчик выделения. *)
Definition put (x : variable) (t : runtime_term) (s : state) : state :=
  {| store := StoreImpl.set x t (store s); next_id := next_id s |}.

(** Выделяет логическую переменную заданного уровня и увеличивает счётчик.
    Свежесть результата относительно хранилища и входов зависит от отдельно
    предъявляемых инвариантов, а не от одного вызова [fresh]. *)
Definition fresh (level : nat) (s : state) : runtime_term * state :=
  (LVar (next_id s, level),
   {| store := store s; next_id := S (next_id s) |}).

(** Для переноса конечных выводов алгоритма достаточно связи счётчиков и
    видимых записей. Корректность состояний здесь намеренно не предполагается:
    частичные вычисления можно рассматривать отдельно от инварианта
    нормализуемости и области видимости. *)
Definition search_raw_state_rel n m (s s' : state) : Prop :=
  n <= next_id s /\ next_id s' = rename_shift n m (next_id s) /\
  search_store_rel (search_rename_var n m) (store s) (store s').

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

(** ** Синтаксические модели

    Подстановка [rho] моделирует хранилище, если для каждой видимой записи
    образ ключа синтаксически равен результату применения [rho] к записанному
    терму. Затенённые записи не накладывают уравнений. Это равенство термов,
    а не их значений в интерпретации. *)
Definition store_model (rho : variable -> runtime_term)
    (s : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x s = Some t -> rho x = instance rho t.

(** Счётчик превышает идентификаторы всех видимых связей хранилища. *)
Definition fresh_state s := store_below (next_id s) (store s).
(** Модель ограниченного хранилища переносится на совпадающую ниже границы
    подстановку: переписываются ключ и значение каждой видимой связи. *)
Lemma store_model_transport : forall n rho sigma s,
    store_below n s -> same_below n rho sigma -> store_model rho s ->
    store_model sigma s.
Proof.
  intros n rho sigma s B A M x t I.
  destruct (B x t I) as [X T].
  rewrite <- (A x X), <- (instance_same_below n rho sigma t T A).
  now apply M.
Qed.

(** Модель можно продолжить на свежий псевдоним, присвоив ему образ [y],
    допустимый на указанном уровне; идентификаторы в образе не обязаны быть
    ниже границы выделения. Старые значения сохраняются по свежести. *)
Lemma fresh_alias_extension : forall s y level rho,
    fresh_state s -> fst y < next_id s -> store_model rho (store s) ->
    scoped_instance rho -> scoped_term level (rho y) ->
    exists q,
      same_below (next_id s) rho q /\ scoped_instance q /\
      store_model q (store (put y (LVar (next_id s, level))
        (snd (fresh level s)))) /\
      q (next_id s, level) = rho y.
Proof.
  intros s y level rho FS Y M SC S.
  set (q := fun x => if variable_eq_dec x (next_id s, level)
                     then rho y else rho x).
  assert (A : same_below (next_id s) rho q).
  { intros x X; unfold q; destruct (variable_eq_dec x (next_id s, level));
      [subst; simpl in X; lia|reflexivity]. }
  assert (Q : q (next_id s, level) = rho y).
  { unfold q; destruct (variable_eq_dec (next_id s, level)
      (next_id s, level)); congruence. }
  exists q; split; [exact A|]. split.
  - intros x; unfold q; destruct (variable_eq_dec x (next_id s, level));
      [subst; exact S|apply SC].
  - split; [|exact Q].
    intros x t I.
    change (StoreImpl.lookup x (StoreImpl.set y (LVar (next_id s, level)) (store s)) = Some t) in I.
    destruct (variable_eq_dec x y) as [E|E].
    + subst x; rewrite StoreImpl.lookup_set_eq in I; inversion I; subst t.
      simpl; rewrite Q; symmetry; apply A; assumption.
    + rewrite StoreImpl.lookup_set_neq in I by exact E.
      eapply store_model_transport; eauto.
Qed.

(** put расширяет хранилище при отсутствующем ключе; применяется предыдущая лемма. *)
Lemma lookup_extends_put : forall x t s,
    StoreImpl.lookup x (store s) = None ->
    lookup_extends (store s) (store (put x t s)).
Proof. intros; now apply lookup_extends_cons. Qed.

(** При переходе к расширению появляются новые уравнения, но старые не исчезают.
    Поэтому модель расширенного хранилища можно ограничить исходным. *)
Lemma store_model_restrict : forall rho s out,
    lookup_extends s out -> store_model rho out -> store_model rho s.
Proof. unfold lookup_extends, store_model; eauto. Qed.

(** Состояние наблюдает [u] как образ [t], если всякая синтаксическая
    модель хранилища переводит [t] в один и тот же терм [u]. Определение
    не предполагает существования такой модели. *)
Definition state_observes (s : state) (t u : runtime_term) : Prop :=
  forall rho, store_model rho (store s) -> instance rho t = u.

(** Наблюдение наследуется при расширении хранилища. *)
Lemma state_observes_extend : forall s mid t u,
  lookup_extends (store s) (store mid) ->
  state_observes s t u -> state_observes mid t u.
Proof.
  intros s mid t u X H rho M.
  apply H. eapply store_model_restrict; eassumption.
Qed.

(** При свежем ключе модель обновления эквивалентна старой модели и новому
    уравнению; обратное направление разбирает равенство ключей. *)
Lemma store_model_cons : forall rho x t s,
    StoreImpl.lookup x s = None ->
    store_model rho (StoreImpl.set x t s) <->
    rho x = instance rho t /\ store_model rho s.
Proof.
  intros rho x t s Fresh; split.
  - intro H; split.
    + apply H, StoreImpl.lookup_set_eq.
    + eapply store_model_restrict; eauto using lookup_extends_cons.
  - intros [H M] y u L.
    destruct (variable_eq_dec y x) as [E | E].
    + subst y. rewrite StoreImpl.lookup_set_eq in L. inversion L; subst; exact H.
    + rewrite StoreImpl.lookup_set_neq in L by exact E. now apply M.
Qed.

(** Критерий модели для put при свободном ключе следует из store_model_cons. *)
Lemma store_model_put : forall rho x t s,
    StoreImpl.lookup x (store s) = None ->
    store_model rho (store (put x t s)) <->
    rho x = instance rho t /\ store_model rho (store s).
Proof. intros; now apply store_model_cons. Qed.

(** Значение каждой видимой связи допустимо в области видимости её ключа.
    Это отдельный инвариант, не вытекающий из свежести идентификаторов. *)
Definition scoped_store (s : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x s = Some t -> scoped_term (snd x) t.

(** Обновление сохраняет ограничение уровней, если новое значение допустимо;
    доказательство разбирает совпадение ключа с обновлённым. *)
Lemma scoped_store_cons : forall s x t,
    scoped_store s -> scoped_term (snd x) t -> scoped_store (StoreImpl.set x t s).
Proof.
  intros s x t S T y u L.
  destruct (variable_eq_dec y x) as [E | E].
  - subst y. rewrite StoreImpl.lookup_set_eq in L. inversion L; subst; exact T.
  - rewrite StoreImpl.lookup_set_neq in L by exact E. now apply S.
Qed.

(** Все логические переменные, встречающиеся в терме, свободны в хранилище:
    для каждой поиск не находит записи. Это условие далее позволяет показать,
    что терм уже является собственной нормальной формой. *)
Definition unbound_term (s : StoreImpl.t) (t : runtime_term) : Prop :=
  forall x, occurs x t -> StoreImpl.lookup x s = None.
