From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Terms.

(** * Переименование имён и термов

    После введения уровней и границ в [Terms] требуется переносить имена в
    расширенную сигнатуру. Переименование действует только на пространство
    eigen-переменных: логические и связанные переменные остаются независимыми.
    Сначала построим преобразования пар, затем продолжим их на термы. *)

(** Равенство имён eigen-переменных сравнивает и идентификатор, и уровень. *)
Definition rename_variable_eq_dec : forall x y : variable, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

(** Обмен полных имён eigen-переменных может менять и идентификатор, и уровень. *)
Definition rename_exchange_variable (a b x : variable) : variable :=
  if rename_variable_eq_dec x a then b
  else if rename_variable_eq_dec x b then a else x.

(** Обмен полных имён является инволюцией, в том числе когда оба имени равны.
    Разбор сравнений доказывает это непосредственно и далее обеспечивает
    инъективность композиции с обменом. *)
Lemma rename_exchange_variable_involutive : forall a b x,
    rename_exchange_variable a b (rename_exchange_variable a b x) = x.
Proof.
  intros a b x; unfold rename_exchange_variable.
  destruct (rename_variable_eq_dec x a) as [E|E]; [subst x|].
  - destruct (rename_variable_eq_dec b a) as [K|K]; [subst b|];
      repeat destruct (rename_variable_eq_dec _ _); congruence.
  - destruct (rename_variable_eq_dec x b) as [K|K]; [subst x|];
      repeat destruct (rename_variable_eq_dec _ _); congruence.
Qed.

(** Свежую пару можно отобразить в целевую свежую пару, сохранив все образы
    старой сигнатуры. Уровни старых пар при этом также остаются неизменными
    относительно исходной функции. Это утверждение не обещает ограниченности
    уровней прочих пар с новым идентификатором. *)
Lemma rename_extend_variable_injection : forall f n m k l,
    (forall x y, f x = f y -> x = y) ->
    (forall x, fst x < n -> fst (f x) < m) ->
    exists h : variable -> variable,
      (forall x y, h x = h y -> x = y) /\
      (forall x, fst x < n -> h x = f x) /\
      h (n, S k) = (m, S l).
Proof.
  intros f n m k l Inj Bound.
  exists (fun x => rename_exchange_variable (f (n, S k)) (m, S l) (f x)).
  repeat split.
  - intros x y E. apply Inj.
    apply (f_equal (rename_exchange_variable (f (n, S k)) (m, S l))) in E.
    now rewrite !rename_exchange_variable_involutive in E.
  - intros x X. unfold rename_exchange_variable.
    destruct (rename_variable_eq_dec (f x) (f (n, S k))) as [E|E].
    + apply Inj in E. subst x; simpl in X; lia.
    + destruct (rename_variable_eq_dec (f x) (m, S l)) as [E'|E'];
        [specialize (Bound x X); rewrite E' in Bound; simpl in Bound; lia
        |reflexivity].
  - unfold rename_exchange_variable.
    destruct (rename_variable_eq_dec (f (n, S k)) (f (n, S k)));
      congruence.
Qed.

(** Вставка промежутка перед границей сохраняет все меньшие числа. *)
Definition rename_shift (n m i : nat) : nat :=
  if i <? n then i else i + (m - n).

(** При расширении границы вставка является инъекцией на всех числах. *)
Lemma rename_shift_injective : forall n m i j,
    n <= m -> rename_shift n m i = rename_shift n m j -> i = j.
Proof.
  intros n m i j N E. unfold rename_shift in E.
  destruct (i <? n) eqn:I; destruct (j <? n) eqn:J;
    apply Nat.ltb_lt in I || apply Nat.ltb_ge in I;
    apply Nat.ltb_lt in J || apply Nat.ltb_ge in J; lia.
Qed.

(** Имя eigen-переменной переносится независимо по идентификатору и уровню.
    Уровень [l] включён в старую сигнатуру, поэтому разрыв начинается с [S l]. *)
Definition rename_shift_variable (n m l k : nat) (x : variable) : variable :=
  (rename_shift n m (fst x), rename_shift (S l) (S k) (snd x)).

(** Парное переименование не склеивает ни старые, ни будущие имена. *)
Lemma rename_shift_variable_injective : forall n m l k x y,
    n <= m -> l <= k ->
    rename_shift_variable n m l k x =
      rename_shift_variable n m l k y -> x = y.
Proof.
  intros n m l k [i a] [j b] N L E.
  unfold rename_shift_variable in E; simpl in E.
  pose proof (f_equal (@fst nat nat) E) as E1.
  pose proof (f_equal (@snd nat nat) E) as E2. simpl in E1, E2.
  assert (i = j) by (eapply (rename_shift_injective n m); eauto).
  assert (a = b) by (eapply (rename_shift_injective (S l) (S k)); eauto; lia).
  congruence.
Qed.

(** Имена внутри старых границ сохраняются буквально. *)
Lemma rename_shift_variable_old : forall n m l k i j,
    i < n -> j <= l -> rename_shift_variable n m l k (i, j) = (i, j).
Proof.
  intros n m l k i j I J. unfold rename_shift_variable; cbn [fst snd].
  unfold rename_shift.
  assert (A : (i <? n) = true) by (apply Nat.ltb_lt; lia).
  assert (B : (j <? S l) = true) by (apply Nat.ltb_lt; lia).
  rewrite A, B. reflexivity.
Qed.

(** Свежая eigen-переменная переводится точно в свежую eigen-переменную
    нового применения правила [forall]. *)
Lemma rename_shift_variable_fresh : forall n m l k,
    n <= m -> l <= k ->
    rename_shift_variable n m l k (n, S l) = (m, S k).
Proof.
  intros n m l k N L. unfold rename_shift_variable; cbn [fst snd].
  unfold rename_shift.
  rewrite !Nat.ltb_irrefl. f_equal; lia.
Qed.

(** Одно и то же переименование работает на любой глубине вложенных
    кванторов и отображает каждую будущую свежую eigen-переменную в целевую. *)
Lemma rename_shift_variable_fresh_depth : forall n m l k r,
    n <= m -> l <= k ->
    rename_shift_variable n m l k (n + r, S (l + r)) =
      (m + r, S (k + r)).
Proof.
  intros n m l k r N L. unfold rename_shift_variable; cbn [fst snd].
  unfold rename_shift.
  assert (A : (n + r <? n) = false) by (apply Nat.ltb_ge; lia).
  assert (B : (S (l + r) <? S l) = false) by (apply Nat.ltb_ge; lia).
  rewrite A, B. f_equal; lia.
Qed.

(** Все имена в текущем сечении остаются в целевом сечении на любой глубине;
    это относится и к парам, не являющимся именами свежих eigen-переменных. *)
Lemma rename_shift_variable_bounds : forall n m l k r i j,
    n <= m -> l <= k -> i < n + r -> j <= l + r ->
    fst (rename_shift_variable n m l k (i, j)) < m + r /\
    snd (rename_shift_variable n m l k (i, j)) <= k + r.
Proof.
  intros n m l k r i j N L I J.
  unfold rename_shift_variable; cbn [fst snd]. unfold rename_shift.
  destruct (i <? n) eqn:A; destruct (j <? S l) eqn:B;
    apply Nat.ltb_lt in A || apply Nat.ltb_ge in A;
    apply Nat.ltb_lt in B || apply Nat.ltb_ge in B; lia.
Qed.

(** Переименование имён eigen-переменных не затрагивает логические и связанные
    переменные; оно определено для произвольного типа связанного имени. *)
Fixpoint rename_full_term {B} (f : variable -> variable) (t : term B)
    : term B :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar (f x)
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (rename_full_term f a)
                   (rename_full_term f b)
  end.

(** Инъективность переименования имён переносится на термы любого типа [B].
    Индукция сравнивает конструкторы; в случае eigen-переменной применяется
    инъективность функции, а в случае пары — предположения индукции. *)
Lemma rename_full_term_injective : forall B (a b : term B) f,
    (forall x y, f x = f y -> x = y) ->
    rename_full_term f a = rename_full_term f b -> a = b.
Proof.
  intros B a; induction a as [x|x|x|c|a IH b IH'];
    intros t f F E; destruct t; simpl in E; try discriminate;
    inversion E; subst; try reflexivity.
  - f_equal; apply F; congruence.
  - f_equal; eauto.
Qed.

(** Раскрытие связанных переменных коммутирует с полным переименованием,
    если переименовано и окружение. В индукции случай связанной переменной
    выполняется по определению, а случай пары следует из двух гипотез. *)
Lemma rename_full_instantiate : forall B (t : term B) e f,
    instantiate (fun x => rename_full_term f (e x))
      (rename_full_term f t) =
    rename_full_term f (instantiate e t).
Proof.
  intros B t; induction t; intros; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** На любой глубине допустимый runtime-свидетель остаётся допустимым;
    логические переменные сохраняются, имена eigen-переменных сдвигаются по
    обеим осям. *)
Lemma rename_shift_proof_term : forall t n m l k r,
    n <= m -> l <= k -> proof_term (n + r) (l + r) t ->
    proof_term (m + r) (k + r)
      (rename_full_term (rename_shift_variable n m l k) t).
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n m l k r N L [I S];
    simpl in *.
  - split.
    + unfold ids_below in *. simpl in *. intros i [E|[]].
      specialize (I (fst x) (or_introl eq_refl)). subst i; lia.
    + change (snd x <= k + r). change (snd x <= l + r) in S. lia.
  - destruct x as [i j]. unfold ids_below in I; simpl in I, S.
    specialize (I i (or_introl eq_refl)).
    pose proof (rename_shift_variable_bounds n m l k r i j N L I S) as H.
    split; [unfold ids_below; simpl; intros q [<-|[]]; exact (proj1 H)
          |exact (proj2 H)].
  - destruct x.
  - split; [unfold ids_below; simpl; intuition|exact S].
  - apply ids_below_pair in I as [A B]. destruct S as [C D].
    specialize (IH n m l k r N L (conj A C)).
    specialize (IH' n m l k r N L (conj B D)).
    destruct IH as [A' C'], IH' as [B' D']. split; simpl; auto.
    apply ids_below_pair; auto.
Qed.
(** Переименование, сохраняющее уровни eigen-переменных, не меняет допустимость. *)
Lemma rename_full_scoped : forall t f l,
    (forall x, snd (f x) = snd x) ->
    (scoped_term l (rename_full_term f t) <-> scoped_term l t).
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros f l F; simpl; try tauto.
  - now rewrite F.
  - rewrite IH, IH' by exact F; tauto.
Qed.

(** Ограниченность идентификаторов сохраняется, если образы всех старых имён
    eigen-переменных имеют идентификаторы ниже новой границы; логические имена
    остаются на месте. *)
Lemma rename_full_ids : forall t f n m,
    n <= m -> (forall x, fst x < n -> fst (f x) < m) -> ids_below n t ->
    ids_below m (rename_full_term f t).
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros f n m N F T; simpl in *.
  - unfold ids_below in *; simpl in *; intros i [<-|[]].
    specialize (T (fst x) (or_introl eq_refl)); lia.
  - unfold ids_below in *; simpl in *; intros i [<-|[]].
    apply F, T; auto.
  - destruct x.
  - eapply ids_below_mono; eauto.
  - apply ids_below_pair in T as [A B]. apply ids_below_pair; split; eauto.
Qed.

(** Допустимый свидетель остаётся допустимым после такого переименования и
    увеличения уровня. *)
Lemma rename_full_proof_term : forall t f n m k l,
    n <= m -> k <= l ->
    (forall x, fst x < n -> fst (f x) < m) ->
    (forall x, snd (f x) = snd x) ->
    proof_term n k t -> proof_term m l (rename_full_term f t).
Proof.
  intros t f n m k l N L F Level [I S]; split.
  - eapply rename_full_ids; eauto.
  - apply rename_full_scoped; auto. eapply scoped_term_mono; eauto.
Qed.
(** На старой сигнатуре допустимый runtime-терм неподвижен: в случае
    eigen-переменной обе границы позволяют применить [rename_shift_variable_old],
    а случай пары разбирается по индукции. *)
Lemma rename_shift_old_runtime : forall t n m l k,
    proof_term n l t ->
    rename_full_term (rename_shift_variable n m l k) t = t.
Proof.
  induction t as [x|[i j]|x|c|a IH b IH']; intros n m l k [I S];
    simpl in *; try reflexivity.
  - unfold ids_below in I; simpl in I.
    assert (i < n) by (apply I; auto).
    now rewrite rename_shift_variable_old by assumption.
  - apply ids_below_pair in I as [A B0]. destruct S as [C D].
    rewrite (IH n m l k (conj A C)), (IH' n m l k (conj B0 D)).
    reflexivity.
Qed.
