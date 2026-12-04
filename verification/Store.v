From Stdlib Require Import List Arith Bool Lia Sorting.Permutation
  Sorting.Sorted Sorting.Mergesort.
Import ListNotations.
Require Import Terms Renaming.

(** * Конечное хранилище связей

    В отличие от тотальной подстановки, хранилище содержит конечное
    множество записей для логических имён. Поиск по ключу возвращает
    только непосредственно записанный терм. Он не раскрывает цепочки
    связей и не вычисляет нормальную форму. На этом уровне допустимы
    циклы; условия нормализуемости вводятся отдельно. *)

(** Сравниваем обе составляющие имени: одного идентификатора недостаточно. *)
Definition variable_eqb (x y : variable) : bool :=
  Nat.eqb (fst x) (fst y) && Nat.eqb (snd x) (snd y).

(** Сравнение возвращает истину в точности для равных переменных;
    это следует из корректности сравнения натуральных компонентов. *)
Lemma variable_eqb_eq : forall x y, variable_eqb x y = true <-> x = y.
Proof.
  intros [a b] [c d]. unfold variable_eqb; simpl.
  rewrite andb_true_iff, !Nat.eqb_eq. split.
  - intros [-> ->]. reflexivity.
  - intro H. inversion H. auto.
Qed.

(** Ложный результат сравнения равносилен неравенству: разбираем булево
    значение и используем характеристику истинного результата. *)
Lemma variable_eqb_neq : forall x y, variable_eqb x y = false <-> x <> y.
Proof.
  intros x y. rewrite <- variable_eqb_eq.
  destruct (variable_eqb x y); split; congruence.
Qed.

(** ** Интерфейс хранилища и каноническое перечисление ключей *)

(** Интерфейс задаёт поиск, обновление и перечисление видимых ключей,
    не раскрывая представления. Перечисление канонично: если результаты
    поиска совпадают на всех ключах, совпадают и списки ключей, а не только
    множества их элементов. *)
Module Type STORE.
  (** Абстрактное представление хранилища. *)
  Parameter t : Type.
  (** Пустое хранилище. *)
  Parameter empty : t.
  (** Обновление значения заданной логической переменной. *)
  Parameter set : variable -> runtime_term -> t -> t.
  (** Поиск текущего значения переменной, если оно есть. *)
  Parameter lookup : variable -> t -> option runtime_term.
  (** Канонический список присутствующих переменных. *)
  Parameter keys : t -> list variable.
  (** В пустом хранилище поиск ничего не находит. *)
  Parameter lookup_empty : forall x, lookup x empty = None.
  (** Поиск обновлённого ключа возвращает новое значение. *)
  Parameter lookup_set_eq : forall x u s, lookup x (set x u s) = Some u.
  (** Обновление не меняет поиск другого ключа. *)
  Parameter lookup_set_neq : forall x y u s,
      x <> y -> lookup x (set y u s) = lookup x s.
  (** Список ключей содержит в точности ключи с успешным поиском. *)
  Parameter keys_spec : forall x s, In x (keys s) <->
      exists u, lookup x s = Some u.
  (** Каждый ключ перечисляется не более одного раза. *)
  Parameter keys_nodup : forall s, NoDup (keys s).
  (** Экстенсионально равные хранилища имеют одинаковые списки ключей. *)
  Parameter keys_ext_eq : forall s s',
      (forall x, lookup x s = lookup x s') -> keys s = keys s'.
End STORE.

(** Для реализации каноничности выберем лексикографический порядок и докажем
    его свойства, необходимые сортировке. *)
Module VariableOrder.
  (** Сортируем именно пары идентификатора и уровня. *)
  Definition t := variable.
  (** Сначала сравниваются идентификаторы, при равенстве — уровни. *)
  Definition leb (x y : t) : bool :=
    Nat.ltb (fst x) (fst y) ||
      (Nat.eqb (fst x) (fst y) && Nat.leb (snd x) (snd y)).

  (** Булев порядок соответствует лексикографическому; раскрываем
      спецификации булевых сравнений и связок. *)
  Lemma leb_spec : forall x y, leb x y = true <->
      fst x < fst y \/ fst x = fst y /\ snd x <= snd y.
  Proof.
    intros; unfold leb. rewrite orb_true_iff, andb_true_iff,
      Nat.ltb_lt, Nat.eqb_eq, Nat.leb_le. reflexivity.
  Qed.

  (** Любые две переменные сравнимы: после раскрытия спецификации достаточно
      линейной арифметики по компонентам. *)
  Lemma leb_total : forall x y, leb x y = true \/ leb y x = true.
  Proof.
    intros [a b] [c d]; rewrite !leb_spec; simpl; lia.
  Qed.

  (** Лексикографический порядок транзитивен; случаи по компонентам
      разрешаются линейной арифметикой. *)
  Lemma leb_trans : forall x y z,
      leb x y = true -> leb y z = true -> leb x z = true.
  Proof.
    intros [a b] [c d] [e f]; rewrite !leb_spec; simpl; lia.
  Qed.

  (** Взаимная сравнимость в обоих направлениях означает равенство пар;
      арифметика даёт равенство обеих компонент. *)
  Lemma leb_antisym : forall x y,
      leb x y = true -> leb y x = true -> x = y.
  Proof.
    intros [a b] [c d]; rewrite !leb_spec; simpl; intros; f_equal; lia.
  Qed.
End VariableOrder.

(** Сортировка слиянием по выбранному порядку переменных. *)
Module VariableSort := Mergesort.Sort VariableOrder.

(** Отсортированные перестановки совпадают: их головы взаимно ограничены,
    а после антисимметрии остаётся применить индукцию к хвостам. *)
Lemma variable_sorted_permutation_eq : forall l l',
    StronglySorted (fun x y => VariableOrder.leb x y = true) l ->
    StronglySorted (fun x y => VariableOrder.leb x y = true) l' ->
    Permutation l l' -> l = l'.
Proof.
  intros l l' S; revert l'.
  induction S as [|x xs S IH All]; intros l' S' P.
  - symmetry; now apply Permutation_nil.
  - destruct l' as [|y ys]; [symmetry in P; apply Permutation_nil in P;
      discriminate |].
    inversion S' as [|? ? Sy Ay]; subst.
    assert (x = y) as E.
    { apply VariableOrder.leb_antisym.
      - assert (In y (x :: xs)) as H by
          (eapply Permutation_in; [symmetry; exact P | left; reflexivity]).
        destruct H as [H | H].
        + subst; apply VariableOrder.leb_spec; right; split; [reflexivity | lia].
        + apply Forall_forall with (x := y) in All; assumption.
      - assert (In x (y :: ys)) as H by
          (eapply Permutation_in; [exact P | left; reflexivity]).
        destruct H as [H | H].
        + subst; apply VariableOrder.leb_spec; right; split; [reflexivity | lia].
        + apply Forall_forall with (x := x) in Ay; assumption. }
    subst y. f_equal. apply IH; [exact Sy | now apply Permutation_cons_inv in P].
Qed.

(** Список реализует обновление добавлением записи в начало: новая запись
    заслоняет прежние записи того же ключа. Видимой является только первая
    из них. Сортировка списка ключей после удаления повторов отделяет
    наблюдаемое перечисление от порядка вставок. *)
Module StoreImpl : STORE.
  (** Список записей допускает затенение старых значений новыми. *)
  Definition t := list (variable * runtime_term).
  (** Пустой список реализует пустое хранилище. *)
  Definition empty : t := [].
  (** Новая запись помещается перед прежними. *)
  Definition set (x : variable) (u : runtime_term) (s : t) : t :=
    (x, u) :: s.
  (** Поиск возвращает первое совпадение и тем самым учитывает затенение. *)
  Fixpoint lookup (x : variable) (s : t) : option runtime_term :=
    match s with
    | [] => None
    | (y, u) :: rest => if variable_eqb x y then Some u else lookup x rest
    end.
  (** Удаляем повторы и сортируем ключи независимо от истории вставок. *)
  Definition keys (s : t) : list variable :=
    VariableSort.sort (nodup variable_eq_dec (map fst s)).
  (** Поиск в пустом списке вычисляется в [None]. *)
  Lemma lookup_empty : forall x, lookup x empty = None.
  Proof. reflexivity. Qed.
  (** Первая запись находится по рефлексивности сравнения ключей. *)
  Lemma lookup_set_eq : forall x u s, lookup x (set x u s) = Some u.
  Proof. intros; simpl; now rewrite (proj2 (variable_eqb_eq x x) eq_refl). Qed.
  (** Для другого ключа сравнение ложно и поиск продолжается в хвосте. *)
  Lemma lookup_set_neq : forall x y u s,
      x <> y -> lookup x (set y u s) = lookup x s.
  Proof. intros; simpl; now rewrite (proj2 (variable_eqb_neq x y) H). Qed.
  (** Перечисление и поиск задают одну область: сортировка и удаление
      повторов сохраняют принадлежность, затем применяем индукцию по списку. *)
  Lemma keys_spec : forall x s, In x (keys s) <->
      exists u, lookup x s = Some u.
  Proof.
    intros x s; unfold keys.
    assert (P : forall l, In x (VariableSort.sort l) <-> In x l).
    { intro l; split; intro H; eapply Permutation_in; [|exact H| |exact H];
        [symmetry |]; apply VariableSort.Permuted_sort. }
    rewrite P, nodup_In.
    induction s as [|[y u] s IH]; simpl.
    - split; [contradiction|intros [v H]; discriminate].
    - destruct (variable_eqb x y) eqn:E.
      + apply variable_eqb_eq in E; subst y. split; eauto.
      + apply variable_eqb_neq in E. rewrite <- IH. intuition congruence.
  Qed.
  (** Сортировка сохраняет отсутствие повторов, обеспеченное [nodup]. *)
  Lemma keys_nodup : forall s, NoDup (keys s).
  Proof.
    intros s; unfold keys. eapply Permutation_NoDup;
      [apply VariableSort.Permuted_sort | apply NoDup_nodup].
  Qed.
  (** Экстенсионально равные хранилища дают равные списки ключей: по
      [keys_spec] они имеют одни и те же элементы, по [keys_nodup] являются
      перестановками, а сортировка и антисимметрия дают равенство списков. *)
  Lemma keys_ext_eq : forall s s',
      (forall x, lookup x s = lookup x s') -> keys s = keys s'.
  Proof.
    intros s s' H. apply variable_sorted_permutation_eq.
    - apply VariableSort.StronglySorted_sort.
      intros x y z; exact (VariableOrder.leb_trans x y z).
    - apply VariableSort.StronglySorted_sort.
      intros x y z; exact (VariableOrder.leb_trans x y z).
    - apply NoDup_Permutation; try apply keys_nodup.
      intro x; rewrite !keys_spec, H; reflexivity.
  Qed.
End StoreImpl.

(** ** Видимые связи и отслеживаемые имена

    Эти свойства зависят только от результатов [lookup], а не от скрытых
    записей реализации. Расширение сохраняет прежние видимые связи;
    отсутствие проверяет и ключи, и термы, на которые они указывают. *)

(** Идентификаторы видимых ключей и переменных в их значениях строго меньше
    границы. Это ограничение понадобится при выделении свежей переменной. *)
Definition store_below n (s : StoreImpl.t) :=
  forall x t, StoreImpl.lookup x s = Some t -> fst x < n /\ ids_below n t.

(** Ключи видимых записей допустимы как логические переменные,
    а листья их значений проверяются раздельно по двум предикатам. *)
Definition store_leaves_in L R (s : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x s = Some t ->
    L x /\ term_names_satisfy L R t.

(** Обновление допустимым ключом и значением сохраняет инвариант. *)
Lemma store_leaves_in_set : forall L R s x t,
  store_leaves_in L R s ->
  L x -> term_names_satisfy L R t ->
  store_leaves_in L R (StoreImpl.set x t s).
Proof.
  intros L R s x t S X T y u Lookup.
  destruct (variable_eq_dec y x) as [->|NE].
  - rewrite StoreImpl.lookup_set_eq in Lookup. inversion Lookup; subst. auto.
  - rewrite StoreImpl.lookup_set_neq in Lookup by exact NE. now apply S.
Qed.

(** Граница ограничивает не только значения связей, но и их ключи. Поэтому
    переменная с идентификатором на границе или выше ещё не связана: в противном
    случае найденная запись противоречила бы [store_below]. *)
Lemma lookup_above_bound : forall n s x,
    store_below n s -> n <= fst x -> StoreImpl.lookup x s = None.
Proof.
  intros n s x B X; destruct (StoreImpl.lookup x s) as [u|] eqn:L; auto.
  destruct (B _ _ L); lia.
Qed.

(** ** Согласование связей при переименовании *)

(** В целевом хранилище нет лишних видимых ключей, в том числе в промежутке
    сдвига. В обе стороны сравниваются только видимые записи. *)
Definition search_store_rel (f : variable -> variable)
    (s s' : StoreImpl.t) :=
  (forall x, StoreImpl.lookup (f x) s' =
    option_map (rename_free_term f) (StoreImpl.lookup x s)) /\
  (forall y t, StoreImpl.lookup y s' = Some t -> exists x, y = f x).

(** Видимые обновления связанных хранилищ согласованы при инъективном
    переименовании; затенённые записи не рассматриваются. *)
Lemma search_store_set_rel : forall f st st' x t,
    (forall a b, f a = f b -> a = b) -> search_store_rel f st st' ->
    search_store_rel f (StoreImpl.set x t st)
      (StoreImpl.set (f x) (rename_free_term f t) st').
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

(** Хранилище, полностью лежащее ниже старой границы, связано само с собой;
    отсутствие записей выше границы исключает ключи в промежутке сдвига. *)
Lemma search_old_store : forall n m st,
    n <= m -> store_below n st ->
    search_store_rel (search_rename_var n m) st st.
Proof.
  intros n m st NM Below. split.
  - intros [i l]. destruct (lt_dec i n) as [Old|New].
    + rewrite search_rename_var_old by (simpl; lia).
      destruct (StoreImpl.lookup (i, l) st) as [t|] eqn:E;
        simpl; [|reflexivity].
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

(** ** Расширение хранилища и отсутствие имён *)

(** Расширение сохраняет все прежние видимые связи без изменения значений. *)
Definition lookup_extends (s out : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x s = Some t -> StoreImpl.lookup x out = Some t.

(** Сохранение связей транзитивно; достаточно последовательно применить его. *)
Lemma lookup_extends_trans : forall s mid out,
    lookup_extends s mid -> lookup_extends mid out -> lookup_extends s out.
Proof. unfold lookup_extends; eauto. Qed.

(** Добавление свободного ключа действительно является расширением. Условие
    свободы существенно: иначе установка могла бы затенить старое значение.
    Для остальных ключей поиск не меняется. *)
Lemma lookup_extends_cons : forall x t s,
    StoreImpl.lookup x s = None -> lookup_extends s (StoreImpl.set x t s).
Proof.
  intros x t s Fresh y u L.
  destruct (variable_eq_dec y x) as [E | E].
  - subst; congruence.
  - now rewrite StoreImpl.lookup_set_neq.
Qed.

(** Ни одно отслеживаемое имя не встречается в ключах или в образах. *)
Definition store_absent (vs : list variable) (st : StoreImpl.t) : Prop :=
  (forall v, In v vs -> StoreImpl.lookup v st = None) /\
  (forall x t, StoreImpl.lookup x st = Some t ->
     forall v, In v vs -> ~ occurs v t).

(** Пустое хранилище не содержит ни одного имени. *)
Lemma store_absent_empty : forall vs, store_absent vs StoreImpl.empty.
Proof.
  intros vs; split.
  - intros v _; apply StoreImpl.lookup_empty.
  - intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate L.
Qed.

(** Если ключ [x] и образ [u] не содержат отслеживаемых имён, обновление
    сохраняет их отсутствие. Свобода [x] в хранилище не требуется: прежнее
    значение этого ключа может быть затенено, поиск других ключей неизменен. *)
Lemma store_absent_set : forall vs st x u,
    store_absent vs st ->
    ~ In x vs ->
    rt_absent vs u ->
    store_absent vs (StoreImpl.set x u st).
Proof.
  intros vs st x u [Keys Imgs] Xnotin Unot; split.
  - intros v I. destruct (variable_eq_dec v x) as [E|E].
    + subst v; exfalso; exact (Xnotin I).
    + rewrite StoreImpl.lookup_set_neq by exact E. apply Keys; exact I.
  - intros y t L v I.
    destruct (variable_eq_dec y x) as [E|E].
    + subst y; rewrite StoreImpl.lookup_set_eq in L; injection L as E2; subst t.
      exact (Unot v I).
    + rewrite StoreImpl.lookup_set_neq in L by exact E.
      exact (Imgs y t L v I).
Qed.

(** Одношаговый образ логической переменной: отсутствующая запись
    оставляет переменную на месте; найденный терм не разыменовывается. *)
Definition store_lookup_instance (sigma : StoreImpl.t)
    (x : variable) : runtime_term :=
  match StoreImpl.lookup x sigma with
  | Some t => t
  | None => LVar x
  end.
