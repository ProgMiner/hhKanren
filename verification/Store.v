From Stdlib Require Import List Arith Bool Lia Sorting.Permutation
  Sorting.Sorted Sorting.Mergesort.
Import ListNotations.
Require Import Terms.

(** * Конечное хранилище связей

    Одновременная подстановка из [Terms] является функцией на всех логических
    переменных; для поиска же нужны конечные записи, которые можно обновлять и
    перечислять. Сначала построим сравнение имён, затем отделим свойства такого
    хранилища от его списочной реализации. Цикличность записей здесь не
    исключается: соответствующие ограничения вводятся отдельно. *)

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

(** Интерфейс скрывает представление, но фиксирует поведение поиска и
    обновления. Каноничность списка ключей важнее простого перечисления:
    одинаковые по поиску хранилища должны давать один и тот же список. *)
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

(** Реализуем интерфейс списком с затенением. Закрытие модулем скрывает это
    представление при редукции ядра, но извлечение сохраняет исполняемые
    реализации операций. Клиенты могут опираться на законы интерфейса, не на
    историю вставок. *)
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
