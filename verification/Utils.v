From Stdlib Require Import List Arith Lia.

(** * Общие свойства библиотечных данных

    Этот модуль зависит только от Stdlib. Свойства термов, хранилищ
    и вывода формулируются рядом с соответствующими определениями. *)

(** Два отсутствующих значения согласуются. Два имеющихся значения
    сравниваются по заданному отношению; смешанные случаи не согласуются. *)
Definition option_outcome_rel {A B} (R : A -> B -> Prop)
    (x : option A) (y : option B) : Prop :=
  match x, y with
  | None, None => True
  | Some a, Some b => R a b
  | _, _ => False
  end.

(** Максимум конечного списка натуральных чисел; для пустого списка — ноль. *)
Definition finite_nat_max (xs : list nat) : nat := fold_right Nat.max 0 xs.

(** Каждый элемент списка не превосходит его максимума. *)
Lemma finite_nat_max_member : forall xs x,
    In x xs -> x <= finite_nat_max xs.
Proof.
  unfold finite_nat_max. induction xs as [|a xs IH]; intros x H;
    simpl in *; [contradiction|].
  destruct H as [<-|H]; [apply Nat.le_max_l|].
  eapply Nat.le_trans; [apply IH; exact H|apply Nat.le_max_r].
Qed.

(** Строгая верхняя граница конечного списка натуральных чисел. *)
Definition open_ids_bound (xs : list nat) : nat :=
  S (finite_nat_max xs).

(** Каждый элемент списка строго меньше вычисленной границы. *)
Lemma open_ids_bound_member : forall xs x,
    In x xs -> x < open_ids_bound xs.
Proof.
  intros xs x H. unfold open_ids_bound.
  apply Nat.lt_succ_r, finite_nat_max_member; exact H.
Qed.

(** Каждый элемент списка меньше границы и вне запрещённого списка. *)
Definition nat_list_bounded_avoiding (k : nat) (avoid xs : list nat) : Prop :=
  forall x, In x xs -> x < k /\ ~ In x avoid.

(** Повышение границы сохраняет свойство списка. *)
Lemma nat_list_bounded_avoiding_mono : forall n k a xs,
  n <= k -> nat_list_bounded_avoiding n a xs ->
  nat_list_bounded_avoiding k a xs.
Proof. unfold nat_list_bounded_avoiding; firstorder lia. Qed.

(** Ограничение на конкатенацию равносильно ограничению на оба списка. *)
Lemma nat_list_bounded_avoiding_app : forall k a xs ys,
  nat_list_bounded_avoiding k a (xs ++ ys) <->
  nat_list_bounded_avoiding k a xs /\ nat_list_bounded_avoiding k a ys.
Proof.
  unfold nat_list_bounded_avoiding; intros k a xs ys; split.
  - intros H; split; intros x X; apply H, in_or_app; auto.
  - intros [H K] x X; apply in_app_or in X; destruct X; auto.
Qed.

(** ** Свежие имена и преобразования индексов *)

(** Бесконечное инъективное семейство имён, свежих относительно данного
    конечного списка; оно вычисляется без выбора и функциональной
    экстенсиональности. *)
Definition fresh_name (avoid : list nat) (x : nat) : nat :=
  S (finite_nat_max avoid) + x.

(** Полученное имя отсутствует в заданном конечном множестве. *)
Lemma fresh_name_not_in : forall avoid x,
  ~ In (fresh_name avoid x) avoid.
Proof.
  intros avoid x I. apply finite_nat_max_member in I.
  unfold fresh_name in I. lia.
Qed.

(** Разные индексы дают разные свежие имена. *)
Lemma fresh_name_injective : forall avoid x y,
  fresh_name avoid x = fresh_name avoid y -> x = y.
Proof. intros; unfold fresh_name in *; lia. Qed.

(** Равенство свежих имён отражает равенство их индексов. *)
Lemma fresh_name_eqb : forall avoid x y,
  Nat.eqb (fresh_name avoid x) (fresh_name avoid y) = Nat.eqb x y.
Proof.
  intros avoid x y.
  destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst y. apply Nat.eqb_refl.
  - apply Nat.eqb_neq in E. apply Nat.eqb_neq.
    intros Eq. apply fresh_name_injective in Eq. contradiction.
Qed.

(** Переименование индексов под одним новым связыванием. *)
Definition rename_under (rho : nat -> nat) (x : nat) : nat :=
  match x with 0 => 0 | S n => S (rho n) end.

(** Переименование, сдвигающее индексы начиная с указанной глубины. *)
Definition lift_index (cutoff amount x : nat) : nat :=
  if x <? cutoff then x else amount + x.

(** Булева проверка принадлежности натурального числа списку. *)
Lemma existsb_nat_eqb_spec : forall x xs,
    existsb (Nat.eqb x) xs = true <-> In x xs.
Proof.
  intros x xs. rewrite existsb_exists. split.
  - intros [y [H E]]. apply Nat.eqb_eq in E. subst; exact H.
  - intros H. exists x. split; [exact H|apply Nat.eqb_refl].
Qed.

(** ** Итерации конструктора типа [option] *)

(** Добавляет к типу [B] ровно [n] слоёв [option] после рекурсивного
    вычисления. Каждый слой даёт новое значение [None]. *)
Fixpoint option_iter (n : nat) (B : Type) : Type :=
  match n with
  | O => B
  | S n' => option (option_iter n' B)
  end.

(** Вкладывает исходное значение, добавляя по одному [Some] на слой. *)
Fixpoint option_iter_embed (n : nat) {B : Type} (b : B) : option_iter n B :=
  match n with
  | O => b
  | S k => Some (option_iter_embed k b)
  end.

(** Хвостовая итерация: следующий слой [option] добавляется к текущему
    типу перед рекурсивным вызовом. *)
Fixpoint option_iter_tail k (B : Type) : Type :=
  match k with
  | 0 => B
  | S k => option_iter_tail k (option B)
  end.

(** ** Разрешимое равенство *)

(** Разрешимое равенство на произвольном типе. *)
Definition decidable_eq (B : Type) := forall x y : B, {x = y} + {x <> y}.

(** Равенство на пустом типе разрешимо без сравнения элементов. *)
Definition empty_eq_dec : decidable_eq Empty_set :=
  fun x => match x with end.

(** Сравнение значений [option] использует решатель для значений [Some]. *)
Definition option_eq_dec {B} (beq : decidable_eq B)
    : decidable_eq (option B).
Proof.
  intros [x|] [y|]; simpl.
  - destruct (beq x y) as [E|NE].
    + left. f_equal. exact E.
    + right. intro H. injection H as H1. exact (NE H1).
  - right; congruence.
  - right; congruence.
  - left; reflexivity.
Defined.

(** На каждом слое [option] поднимается один и тот же решатель. *)
Fixpoint option_iter_eq_dec {B} (beq : decidable_eq B) :
    forall n, decidable_eq (option_iter n B).
Proof.
  induction n as [|n IH]; simpl.
  - exact beq.
  - exact (option_eq_dec IH).
Defined.

(** ** Списки значений [option] *)

(** Отбрасывает [None] и извлекает значения [Some], сохраняя порядок
    и повторы. *)
Definition outer_binder_support {B} (xs : list (option B)) : list B :=
  flat_map (fun x => match x with Some b => b :: nil | None => nil end) xs.

(** Вхождение [Some b] даёт вхождение извлечённого значения [b]. *)
Lemma outer_binder_support_some : forall B (xs : list (option B)) b,
  In (Some b) xs -> In b (outer_binder_support xs).
Proof.
  intros B xs b H. unfold outer_binder_support.
  apply in_flat_map. exists (Some b); simpl; auto.
Qed.

(** Извлечение значений коммутирует с отображением элементов. *)
Lemma outer_binder_support_map : forall B C (f : B -> C) xs,
  outer_binder_support (map (option_map f) xs) =
  map f (outer_binder_support xs).
Proof.
  intros B C f xs; induction xs as [|[b|] xs IH]; simpl; auto.
  rewrite IH. reflexivity.
Qed.

(** Извлечённое значение входит в результат ровно тогда, когда его
    обёртка [Some] входит в исходный список. *)
Lemma outer_binder_support_iff : forall B (xs : list (option B)) b,
  In b (outer_binder_support xs) <-> In (Some b) xs.
Proof.
  intros B xs b. split; [|apply outer_binder_support_some].
  unfold outer_binder_support. intros I. apply in_flat_map in I.
  destruct I as [[c|] [X Y]]; simpl in Y; [|contradiction].
  destruct Y as [E|[]]. subst. exact X.
Qed.

(** ** Списки с разрешимым равенством *)

(** Удаляет из первого списка все элементы, входящие во второй.
    Порядок и повторы оставшихся элементов сохраняются. *)
Definition list_minus {A : Type}
    (eq_dec : forall x y : A, {x = y} + {x <> y})
    (xs ys : list A) : list A :=
  filter (fun x => if in_dec eq_dec x ys then false else true) xs.

(** В результате остаются ровно элементы первого списка, которых нет
    во втором. *)
Lemma list_minus_spec {A : Type}
    (eq_dec : forall x y : A, {x = y} + {x <> y}) :
  forall x xs ys, In x (list_minus eq_dec xs ys) <-> In x xs /\ ~ In x ys.
Proof.
  intros x xs ys. unfold list_minus.
  rewrite filter_In. destruct (in_dec eq_dec x ys) as [X|X];
    intuition congruence.
Qed.

(** Удаление элементов распределяется по конкатенации. *)
Lemma list_minus_app {A : Type} (eq_dec : decidable_eq A) :
  forall xs ys removed,
    list_minus eq_dec (xs ++ ys) removed =
    list_minus eq_dec xs removed ++ list_minus eq_dec ys removed.
Proof. intros; apply filter_app. Qed.

(** Вычитание не меняет список, не пересекающийся с удаляемыми элементами. *)
Lemma list_minus_disjoint {A : Type} (eq_dec : decidable_eq A) :
  forall xs ys, (forall x, In x xs -> ~ In x ys) ->
    list_minus eq_dec xs ys = xs.
Proof.
  intros xs ys Disjoint. unfold list_minus.
  apply forallb_filter_id, forallb_forall. intros x X.
  destruct (in_dec eq_dec x ys) as [Y|Y]; [|reflexivity].
  exact (False_rect _ (Disjoint x X Y)).
Qed.

(** Одинаковая фильтрация двух списков коммутирует с вычитанием,
    сохраняя порядок и повторы. *)
Lemma list_minus_filter {A : Type} (eq_dec : decidable_eq A) :
  forall keep xs ys,
    list_minus eq_dec (filter keep xs) (filter keep ys) =
    filter keep (list_minus eq_dec xs ys).
Proof.
  intros keep xs ys. induction xs as [|x xs IH]; [reflexivity|].
  unfold list_minus in *. cbn [filter]. destruct (keep x) eqn:Keep.
  - assert (Member : In x (filter keep ys) <-> In x ys).
    { rewrite filter_In, Keep. tauto. }
    simpl. destruct (in_dec eq_dec x (filter keep ys)), (in_dec eq_dec x ys);
      try tauto; simpl; now rewrite ?Keep, IH.
  - destruct (in_dec eq_dec x ys); simpl; now rewrite ?Keep, IH.
Qed.

(** Можно сначала удалить общий набор из аргументов вычитания или
    удалить его из результата. *)
Lemma list_minus_common_removal {A : Type} (eq_dec : decidable_eq A) :
  forall xs ys removed,
    list_minus eq_dec (list_minus eq_dec xs removed)
      (list_minus eq_dec ys removed) =
    list_minus eq_dec (list_minus eq_dec xs ys) removed.
Proof. intros; apply list_minus_filter. Qed.

(** ** Частичные отображения *)

(** На новом элементе [None] поднятое отображение возвращает [Some None].
    На старом элементе оно сохраняет неопределённость либо добавляет
    новый слой [Some] к результату. *)
Definition lift_pmap {A B} (pm : A -> option B)
    : option A -> option (option B) :=
  fun x => match x with
           | None => Some None
           | Some y => match pm y with
                       | None => None
                       | Some z => Some (Some z)
                       end
           end.

(** Подъём сохраняет левую обратную к отображению в [option]. *)
Lemma lift_pmap_option_map : forall A (det : option A -> option A)
    (f : A -> option A),
  (forall a, det (f a) = Some a) ->
  forall oa, lift_pmap det (option_map f oa) = Some oa.
Proof.
  intros A det f H [a|]; simpl.
  - rewrite (H a). reflexivity.
  - reflexivity.
Qed.

(** ** Общие свойства списков *)

(** Элемент сразу после префикса выбирается по длине этого префикса. *)
Lemma nth_error_after_prefix :
    forall (A : Type) (prefix : list A) x tail,
    nth_error (prefix ++ x :: tail) (length prefix) = Some x.
Proof.
  intros A prefix. induction prefix; intros x tail; simpl; auto.
Qed.

(** Два разреза одного списка на одной позиции имеют один элемент и
    одинаковый суффикс; равенство функций или доказательств не требуется. *)
Lemma list_split_unique :
    forall (A : Type) (left right : list A) x y xs ys,
    length left = length right ->
    left ++ x :: xs = right ++ y :: ys -> x = y /\ xs = ys.
Proof.
  intros A left. induction left as [|a left IH];
    intros [|b right] x y xs ys Length Equal; simpl in *;
    try discriminate.
  - now inversion Equal.
  - injection Equal as Head Tail.
    exact (IH right x y xs ys ltac:(lia) Tail).
Qed.

(** В префиксах одинаковой длины из списков, связанных [Forall2],
    каждому элементу второго префикса соответствует элемент первого. *)
Lemma forall2_prefix_member :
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
    apply Forall2_cons_iff in Aligned as [Head Tail].
    injection Length as SameLength.
    destruct Member as [<-|Member].
    + exists k. split; [now left|exact Head].
    + destruct (IH rest prefix suffix SameLength Tail c Member) as [x [I K]].
      exists x. split; [now right|exact K].
Qed.

(** ** Индексация списка с конца *)

(** Ищет первое вхождение от головы и возвращает его индекс от конца:
    индекс последнего элемента равен нулю. *)
Fixpoint reverse_index {A} (eq_dec : decidable_eq A)
    (xs : list A) (x : A) : option nat :=
  match xs with
  | nil => None
  | y :: rest =>
      if eq_dec x y then Some (length rest)
      else reverse_index eq_dec rest x
  end.

(** Индекс существует ровно для элементов списка, даже при повторах. *)
Lemma reverse_index_spec {A} (eq_dec : decidable_eq A) :
  forall xs x, In x xs <-> exists i, reverse_index eq_dec xs x = Some i.
Proof.
  induction xs as [|y xs IH]; intros x; simpl.
  - split; [contradiction|intros [i H]; discriminate].
  - destruct (eq_dec x y) as [E|E].
    + split; [intros _; eauto|intros _; now left].
    + rewrite IH. split.
      * intros [H|H]; [congruence|exact H].
      * intros H. now right.
Qed.

(** Найденный индекс строго меньше длины списка. *)
Lemma reverse_index_bound {A} (eq_dec : decidable_eq A) :
  forall xs x i, reverse_index eq_dec xs x = Some i -> i < length xs.
Proof.
  induction xs as [|y xs IH]; intros x i H; simpl in *; [discriminate|].
  destruct (eq_dec x y).
  - inversion H; subst. lia.
  - specialize (IH x i H). lia.
Qed.

(** В списке без повторов одному найденному индексу соответствует
    только один элемент. *)
Lemma reverse_index_injective {A} (eq_dec : decidable_eq A) :
  forall xs, NoDup xs -> forall x y i,
    reverse_index eq_dec xs x = Some i ->
    reverse_index eq_dec xs y = Some i -> x = y.
Proof.
  induction xs as [|z xs IH]; intros ND x y i X Y; simpl in *;
    [discriminate|].
  destruct (eq_dec x z) as [XZ|XZ]; destruct (eq_dec y z) as [YZ|YZ].
  - congruence.
  - inversion X; subst i.
    pose proof (reverse_index_bound eq_dec xs y _ Y). lia.
  - inversion Y; subst i.
    pose proof (reverse_index_bound eq_dec xs x _ X). lia.
  - inversion ND as [|? ? _ Tail]; subst.
    eapply IH; eauto.
Qed.
