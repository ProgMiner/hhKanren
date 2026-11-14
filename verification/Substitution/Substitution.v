From Stdlib Require Import List Arith Bool Lia Sorting.Permutation
  Sorting.Sorted Sorting.Mergesort.
Import ListNotations.
Require Import Terms.

Require Export Store.

(** * Подстановки и состояние

    Глобальная факторизация применяет остаточную подстановку ко всем
    переменным; она не зависит от конкретного алгоритма унификации. Позднее
    для унификации с выделением псевдонимов потребуется также более слабая
    факторизация только на исходных идентификаторах. *)
Definition factors_through (rho sigma : variable -> runtime_term) : Prop :=
  exists residual, forall x, rho x = instance residual (sigma x).

(** Тождественная подстановка допускает произвольное решение как остаток. *)
Lemma factors_through_identity : forall rho,
    factors_through rho (fun x => LVar x).
Proof. intros rho; exists rho; reflexivity. Qed.

(** Остаточные подстановки компонуются при последовательной факторизации. *)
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

    Представим подстановку хранилищем видимых связей логических переменных
    с термами. Одного поиска в хранилище ещё недостаточно: далее разыменование
    проследует по цепочке связей, нормализация обойдёт весь терм, а понижение
    подготовит его к связыванию с переменной заданного уровня. Здесь же
    соберём общие определения состояния и его инвариантов. *)

(** Подстановка представлена выбранной реализацией хранилища. *)
Definition substitution := StoreImpl.t.
(** Пустое хранилище связей. *)
Definition empty := StoreImpl.empty.
(** Установка или замена видимой связи переменной. *)
Definition set := StoreImpl.set.
(** Поиск видимого значения переменной. *)
Definition lookup := StoreImpl.lookup.
(** Список видимых ключей хранилища. *)
Definition keys := StoreImpl.keys.

(** В пустом хранилище ключ отсутствует; применяется свойство реализации. *)
Lemma lookup_empty : forall x, lookup x empty = None.
Proof. exact StoreImpl.lookup_empty. Qed.

(** Установленное значение видно по своему ключу; свойство реализации. *)
Lemma lookup_set_eq : forall x u s, lookup x (set x u s) = Some u.
Proof. exact StoreImpl.lookup_set_eq. Qed.

(** Установка другого ключа не меняет поиск; свойство реализации. *)
Lemma lookup_set_neq : forall x y u s,
    x <> y -> lookup x (set y u s) = lookup x s.
Proof. exact StoreImpl.lookup_set_neq. Qed.

(** Перечисление ключей описывает именно видимые связи: оно позволяет перейти
    от успешного поиска к конечному списку и обратно, не обращаясь к устройству
    хранилища. *)
Lemma keys_spec : forall x s, In x (keys s) <->
    exists u, lookup x s = Some u.
Proof. exact StoreImpl.keys_spec. Qed.

(** В этом списке нет повторов. Вместе с предыдущим свойством это позволяет
    оценивать длину цепочки различных связанных переменных числом ключей. *)
Lemma keys_nodup : forall s, NoDup (keys s).
Proof. exact StoreImpl.keys_nodup. Qed.

(** Экстенсионально равные хранилища имеют одинаковые списки ключей;
    их канонический порядок обеспечен реализацией [StoreImpl]. *)
Lemma keys_ext_eq : forall s s',
    (forall x, lookup x s = lookup x s') -> keys s = keys s'.
Proof. exact StoreImpl.keys_ext_eq. Qed.

(** Состояние хранит подстановку и следующий идентификатор. Вторая компонента
    переменной задаёт её уровень. Вызывающий код обязан поддерживать свежесть
    [next_id] относительно входных термов и видимых связей; сам тип состояния
    этого не гарантирует. *)
Record state : Type := {
  (** Текущее хранилище видимых связей. *)
  store : substitution;
  (** Идентификатор для следующего выделения; свежесть является инвариантом. *)
  next_id : nat
}.

(** Обновляет связь, не изменяя счётчик выделения. *)
Definition put (x : variable) (t : runtime_term) (s : state) : state :=
  {| store := StoreImpl.set x t (store s); next_id := next_id s |}.

(** Выделяет переменную заданного уровня и увеличивает счётчик на единицу. *)
Definition fresh (level : nat) (s : state) : runtime_term * state :=
  (LVar (next_id s, level),
   {| store := store s; next_id := S (next_id s) |}).

(** Поиск установленного ключа возвращает его значение; свойство StoreImpl. *)
Lemma lookup_cons_eq : forall x t s, lookup x (StoreImpl.set x t s) = Some t.
Proof. exact StoreImpl.lookup_set_eq. Qed.

(** Поиск другого ключа не меняется при установке; свойство StoreImpl. *)
Lemma lookup_cons_neq : forall x y t s,
  x <> y -> lookup x (StoreImpl.set y t s) = lookup x s.
Proof. exact StoreImpl.lookup_set_neq. Qed.

(** Посмотрим на связи как на систему уравнений. Модель удовлетворяет каждой
    видимой через [lookup] связи; затенённые записи отдельно не проверяются. *)
Definition store_model (rho : variable -> runtime_term)
    (s : substitution) : Prop :=
  forall x t, lookup x s = Some t -> rho x = instance rho t.

(** Идентификаторы видимых ключей и переменных в их значениях строго меньше
    границы. Это ограничение понадобится при выделении свежей переменной. *)
Definition store_below n (s : substitution) :=
  forall x t, lookup x s = Some t -> fst x < n /\ ids_below n t.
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
    change (lookup x (StoreImpl.set y (LVar (next_id s, level)) (store s)) = Some t) in I.
    destruct (variable_eq_dec x y) as [E|E].
    + subst x; rewrite lookup_cons_eq in I; inversion I; subst t.
      simpl; rewrite Q; symmetry; apply A; assumption.
    + rewrite lookup_cons_neq in I by exact E.
      eapply store_model_transport; eauto.
Qed.

(** Граница ограничивает не только значения связей, но и их ключи. Поэтому
    переменная с идентификатором на границе или выше ещё не связана: в противном
    случае найденная запись противоречила бы [store_below]. *)
Lemma lookup_above_bound : forall n s x,
    store_below n s -> n <= fst x -> lookup x s = None.
Proof.
  intros n s x B X; destruct (lookup x s) as [u|] eqn:L; auto.
  destruct (B _ _ L); lia.
Qed.

(** Расширение сохраняет все прежние видимые связи без изменения значений. *)
Definition lookup_extends (s out : substitution) : Prop :=
  forall x t, lookup x s = Some t -> lookup x out = Some t.

(** Сохранение связей транзитивно; достаточно последовательно применить его. *)
Lemma lookup_extends_trans : forall s mid out,
    lookup_extends s mid -> lookup_extends mid out -> lookup_extends s out.
Proof. unfold lookup_extends; eauto. Qed.

(** Добавление свободного ключа действительно является расширением. Условие
    свободы существенно: иначе установка могла бы затенить старое значение.
    Для остальных ключей поиск не меняется. *)
Lemma lookup_extends_cons : forall x t s,
    lookup x s = None -> lookup_extends s (StoreImpl.set x t s).
Proof.
  intros x t s Fresh y u L.
  destruct (variable_eq_dec y x) as [E | E].
  - subst; congruence.
  - now rewrite lookup_cons_neq.
Qed.

(** put расширяет хранилище при отсутствующем ключе; применяется предыдущая лемма. *)
Lemma lookup_extends_put : forall x t s,
    lookup x (store s) = None ->
    lookup_extends (store s) (store (put x t s)).
Proof. intros; now apply lookup_extends_cons. Qed.

(** При переходе к расширению появляются новые уравнения, но старые не исчезают.
    Поэтому модель расширенного хранилища можно ограничить исходным. *)
Lemma store_model_restrict : forall rho s out,
    lookup_extends s out -> store_model rho out -> store_model rho s.
Proof. unfold lookup_extends, store_model; eauto. Qed.

(** При свежем ключе модель обновления эквивалентна старой модели и новому
    уравнению; обратное направление разбирает равенство ключей. *)
Lemma store_model_cons : forall rho x t s,
    lookup x s = None ->
    store_model rho (StoreImpl.set x t s) <->
    rho x = instance rho t /\ store_model rho s.
Proof.
  intros rho x t s Fresh; split.
  - intro H; split.
    + apply H, lookup_cons_eq.
    + eapply store_model_restrict; eauto using lookup_extends_cons.
  - intros [H M] y u L.
    destruct (variable_eq_dec y x) as [E | E].
    + subst y. rewrite lookup_cons_eq in L. inversion L; subst; exact H.
    + rewrite lookup_cons_neq in L by exact E. now apply M.
Qed.

(** Критерий модели для put при свободном ключе следует из store_model_cons. *)
Lemma store_model_put : forall rho x t s,
    lookup x (store s) = None ->
    store_model rho (store (put x t s)) <->
    rho x = instance rho t /\ store_model rho (store s).
Proof. intros; now apply store_model_cons. Qed.

(** Значение каждой видимой связи допустимо в области видимости её ключа.
    Это отдельный инвариант, не вытекающий из свежести идентификаторов. *)
Definition scoped_store (s : substitution) : Prop :=
  forall x t, lookup x s = Some t -> scoped_term (snd x) t.

(** Обновление сохраняет ограничение уровней, если новое значение допустимо;
    доказательство разбирает совпадение ключа с обновлённым. *)
Lemma scoped_store_cons : forall s x t,
    scoped_store s -> scoped_term (snd x) t -> scoped_store (StoreImpl.set x t s).
Proof.
  intros s x t S T y u L.
  destruct (variable_eq_dec y x) as [E | E].
  - subst y. rewrite lookup_cons_eq in L. inversion L; subst; exact T.
  - rewrite lookup_cons_neq in L by exact E. now apply S.
Qed.

(** Все логические переменные, встречающиеся в терме, свободны в хранилище. *)
Definition unbound_term (s : substitution) (t : runtime_term) : Prop :=
  forall x, occurs x t -> lookup x s = None.
