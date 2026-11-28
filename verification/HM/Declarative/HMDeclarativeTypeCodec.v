From Stdlib Require Import Arith Lia.
From Stdlib Require Arith.Cantor.
Require Import Terms Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeTypeEncoding.

(** * Кодирование монотипов с жёсткими параметрами

    Имена декларативного монотипа кодируют тег, идентификатор и уровень.
    Тег различает логический и жёсткий лист даже при совпадении пары
    «идентификатор, уровень». Это интерпретация типов, а не шаг унификации.
    Она одинакова для типов предоставленных схем и результата запроса. *)

(** Канторов код различает все пары «идентификатор, уровень» без
    предварительного выбора конечной поддержки. *)
Lemma hm_open_names_injective :
  forall x y, Cantor.of_nat x = Cantor.of_nat y -> x = y.
Proof.
  intros x y E.
  now rewrite <- (Cantor.cancel_to_of x), <- (Cantor.cancel_to_of y), E.
Qed.

(** Чётный идентификатор имени обозначает логический лист, нечётный —
    жёсткий. Уровень обоих листьев берётся из второй компоненты без изменений. *)
Definition hm_open_eigen_leaf (x : variable) : runtime_term :=
  let p := (Nat.div2 (fst x), snd x) in
  if Nat.odd (fst x) then Terms.EVar p else LVar p.

(** Код типа использует обычную грамматику HM и два сорта листьев. *)
Definition hm_open_eigen_encode_type (T : hm_type) : runtime_term :=
  Terms.instance hm_open_eigen_leaf (encode_type Cantor.of_nat T).

(** Восстановление логического листа из его чётного имени. *)
Lemma hm_open_eigen_leaf_logical : forall i l,
  hm_open_eigen_leaf (2 * i, l) = LVar (i, l).
Proof.
  intros i l. unfold hm_open_eigen_leaf. cbn [fst snd].
  rewrite Nat.odd_mul, Nat.div2_double. reflexivity.
Qed.

(** Восстановление жёсткого листа из его нечётного имени. *)
Lemma hm_open_eigen_leaf_rigid : forall i l,
  hm_open_eigen_leaf (S (2 * i), l) = Terms.EVar (i, l).
Proof.
  intros i l. unfold hm_open_eigen_leaf. cbn [fst snd].
  rewrite Nat.odd_succ, Nat.even_mul, Nat.div2_succ_double. reflexivity.
Qed.

(** Декларативное истолкование имени сохраняет область видимости. *)
Lemma hm_open_eigen_leaf_scoped : scoped_instance hm_open_eigen_leaf.
Proof.
  intros [i l]. unfold hm_open_eigen_leaf. simpl.
  destruct (Nat.odd i); apply Nat.le_refl.
Qed.

(** Эта интерпретация декларативного типа всегда даёт сортированный код. *)
Lemma hm_open_eigen_encode_sorted : forall T,
  hm_type_code (fun _ => True) (hm_open_eigen_encode_type T).
Proof.
  intros T. apply hm_type_code_instance.
  - apply encode_type_sorted.
  - intros [i l] _. unfold hm_open_eigen_leaf. simpl.
    destruct (Nat.odd i); constructor; exact I.
Qed.

(** Преобразование термов для доказательства инъективности: старые
    логические и eigen-имена
    получают чётные и нечётные идентификаторы ниже удвоенной границы.
    Новые имена остаются в своём сорте и сдвигаются на старую границу. *)
Fixpoint hm_open_eigen_abstract {B} (base : nat) (t : term B) : term B :=
  match t with
  | LVar (i, l) =>
      LVar ((if i <? base then 2 * i else base + i), l)
  | Terms.EVar (i, l) =>
      if i <? base then LVar (S (2 * i), l) else Terms.EVar (base + i, l)
  | BVar b => BVar b
  | Cst c => Cst c
  | Con a b => Con (hm_open_eigen_abstract base a)
                   (hm_open_eigen_abstract base b)
  end.

(** Если все листья старые, абстракция отменяет интерпретацию тега.
    Равенство идентификатора и уровня без равенства тега недостаточно. *)
Local Lemma hm_open_eigen_abstract_leaf : forall base x,
  ids_below base (hm_open_eigen_leaf x) ->
  hm_open_eigen_abstract base (hm_open_eigen_leaf x) = LVar x.
Proof.
  intros base [i l]. unfold hm_open_eigen_leaf. cbn [fst snd].
  pose proof (Nat.div2_odd i) as ICode.
  destruct (Nat.odd i) eqn:Odd; intros Bound; simpl in *;
    specialize (Bound (Nat.div2 i) (or_introl eq_refl)).
  all: assert (C : (Nat.div2 i <? base) = true) by now apply Nat.ltb_lt.
  all: rewrite C; do 2 f_equal; lia.
Qed.

(** Отмена интерпретации распространяется на всю грамматику монотипов. *)
Lemma hm_open_eigen_abstract_encode : forall base T,
  ids_below base (hm_open_eigen_encode_type T) ->
  hm_open_eigen_abstract base (hm_open_eigen_encode_type T) =
    encode_type Cantor.of_nat T.
Proof.
  intros base T. unfold hm_open_eigen_encode_type.
  induction T; cbn [encode_type Terms.instance tarrow tpair
    hm_open_eigen_abstract]; intros Bound; try reflexivity.
  - now apply hm_open_eigen_abstract_leaf.
  - apply ids_below_pair in Bound as [_ Bound].
    apply ids_below_pair in Bound as [Left Right].
    now rewrite (IHT1 Left), (IHT2 Right).
  - apply ids_below_pair in Bound as [_ Bound].
    apply ids_below_pair in Bound as [Left Right].
    now rewrite (IHT1 Left), (IHT2 Right).
Qed.

(** Однозначность декларативного представления. Одинаковый лист всегда
    получает то же имя, а разные листья не могут быть отождествлены. *)
Lemma hm_open_eigen_encode_injective : forall T U,
  hm_open_eigen_encode_type T = hm_open_eigen_encode_type U -> T = U.
Proof.
  intros T U Code.
  set (base := open_ids_bound (term_ids (hm_open_eigen_encode_type T))).
  assert (Bound : ids_below base (hm_open_eigen_encode_type T)).
  { intros i I. now apply open_ids_bound_member. }
  apply (encode_type_injective Cantor.of_nat hm_open_names_injective).
  rewrite <- (hm_open_eigen_abstract_encode base T Bound).
  rewrite Code. rewrite hm_open_eigen_abstract_encode; [reflexivity|].
  now rewrite <- Code.
Qed.

(** Декодируются ровно типовые конструкторы и листья двух сортов.
    Повторяющиеся листья используют одно и то же каноническое имя. *)
Lemma hm_open_eigen_decode_type : forall t,
  hm_type_code (fun _ => True) t ->
  exists T, t = hm_open_eigen_encode_type T.
Proof.
  intros t Sort. induction Sort.
  - destruct x as [i l]. exists (TVar (Cantor.to_nat (2 * i, l))).
    cbn [hm_open_eigen_encode_type encode_type Terms.instance].
    rewrite Cantor.cancel_of_to. symmetry. apply hm_open_eigen_leaf_logical.
  - destruct x as [i l]. exists (TVar (Cantor.to_nat (S (2 * i), l))).
    cbn [hm_open_eigen_encode_type encode_type Terms.instance].
    rewrite Cantor.cancel_of_to. symmetry. apply hm_open_eigen_leaf_rigid.
  - exists TInt. reflexivity.
  - exists TBool. reflexivity.
  - destruct IHSort1 as [A ->], IHSort2 as [B ->].
    exists (TArrow A B). reflexivity.
  - destruct IHSort1 as [A ->], IHSort2 as [B ->].
    exists (TPair A B). reflexivity.
Qed.

(** Временное кодирование листьев для сортировки образов типовой модели.
    Применяется только к образам в уравнениях layout, а не к формулам
    программы или лексическим ключам. *)
Fixpoint open_context_tag_type (t : runtime_term) : runtime_term :=
  match t with
  | LVar (i, l) => LVar (2 * i, l)
  | Terms.EVar (i, l) => LVar (S (2 * i), l)
  | BVar b => match b with end
  | Cst c => Cst c
  | Con a b => Con (open_context_tag_type a) (open_context_tag_type b)
  end.

(** Сортировка отбрасывает нетиповые части, сохраняя оба сорта листьев. *)
Definition open_context_repair_type t :=
  Terms.instance hm_open_eigen_leaf
    (hm_repair_type (open_context_tag_type t)).

(** Каждый исправленный образ декодируется как монотип. *)
Lemma open_context_repair_sorted : forall t,
  hm_type_code (fun _ => True) (open_context_repair_type t).
Proof.
  intros t. unfold open_context_repair_type.
  assert (Sort : forall u, hm_type_code (fun _ => False) u ->
    hm_type_code (fun _ => True) u).
  { intros u H. induction H; constructor; auto. }
  apply hm_type_code_instance; [apply Sort, hm_repair_sorted|].
  intros [i l] _. unfold hm_open_eigen_leaf. simpl.
  destruct (Nat.odd i); constructor; exact I.
Qed.

(** Исправление сохраняет уже типовые термы, включая жёсткие листья. *)
Lemma open_context_repair_fixed : forall t,
  hm_type_code (fun _ => True) t -> open_context_repair_type t = t.
Proof.
  intros t H. induction H; unfold open_context_repair_type in *.
  - destruct x as [i l]. change (hm_open_eigen_leaf (2 * i, l) = LVar (i, l)).
    apply hm_open_eigen_leaf_logical.
  - destruct x as [i l].
    change (hm_open_eigen_leaf (S (2 * i), l) = Terms.EVar (i, l)).
    apply hm_open_eigen_leaf_rigid.
  - reflexivity.
  - reflexivity.
  - change (tarrow (open_context_repair_type a) (open_context_repair_type b)
      = tarrow a b).
    unfold open_context_repair_type. now rewrite IHhm_type_code1,
      IHhm_type_code2.
  - change (tpair (open_context_repair_type a) (open_context_repair_type b)
      = tpair a b).
    unfold open_context_repair_type. now rewrite IHhm_type_code1,
      IHhm_type_code2.
Qed.
