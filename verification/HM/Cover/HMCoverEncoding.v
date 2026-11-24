From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms.

(** * Конечное кодирование молодых имён *)

(** При отдельном использовании закона тип может содержать имена более
    позднего мира. Их нельзя безусловно записать в старый слот допустимой
    подстановки. Вместо этого на конечной поддержке выбранные листья
    временно представляются константами; обратимость ниже требует, чтобы
    исходные константы терма не попадали в выделенный интервал. Это
    техническое кодирование, а не изменение синтаксиса HM-выражений. *)

(** Логическое и eigen-имя рассматриваются как разные листья даже при
    совпадении их числовых компонент. *)
Inductive hm_cover_leaf : Type :=
| hm_cover_logical : variable -> hm_cover_leaf
| hm_cover_eigen : variable -> hm_cover_leaf.

(** Разрешимое сравнение листьев необходимо лишь для конечного поиска. *)
Definition hm_cover_leaf_eq_dec :
    forall x y : hm_cover_leaf, {x = y} + {x <> y}.
Proof. decide equality; apply variable_eq_dec. Defined.

(** Исходный терм, представляемый листом. *)
Definition hm_cover_leaf_term (x : hm_cover_leaf) : runtime_term :=
  match x with
  | hm_cover_logical v => LVar v
  | hm_cover_eigen v => EVar v
  end.

(** Уровень листа не зависит от пространства имён. *)
Definition hm_cover_leaf_level (x : hm_cover_leaf) : nat :=
  match x with
  | hm_cover_logical v | hm_cover_eigen v => snd v
  end.

(** Первое положение в конечном списке листьев. *)
Fixpoint hm_cover_leaf_index (x : hm_cover_leaf) (xs : list hm_cover_leaf)
    : option nat :=
  match xs with
  | [] => None
  | y :: ys =>
      if hm_cover_leaf_eq_dec x y then Some 0
      else option_map S (hm_cover_leaf_index x ys)
  end.

(** Закодированными становятся только выбранные листья; остальные имена и
    исходные константы сохраняются. Значения констант начинаются с [base]. *)
Fixpoint hm_cover_encode (base : nat) (xs : list hm_cover_leaf)
    (t : runtime_term) : runtime_term :=
  match t with
  | LVar x =>
      match hm_cover_leaf_index (hm_cover_logical x) xs with
      | Some i => Cst (base + i) | None => LVar x end
  | EVar x =>
      match hm_cover_leaf_index (hm_cover_eigen x) xs with
      | Some i => Cst (base + i) | None => EVar x end
  | BVar x => match x with end
  | Cst c => Cst c
  | Con a b => Con (hm_cover_encode base xs a) (hm_cover_encode base xs b)
  end.

(** Декодирование распознаёт только выделенный интервал констант. *)
Fixpoint hm_cover_decode (base : nat) (xs : list hm_cover_leaf)
    (t : runtime_term) : runtime_term :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar x => match x with end
  | Cst c =>
      if base <=? c then
        match nth_error xs (c - base) with
        | Some x => hm_cover_leaf_term x | None => Cst c end
      else Cst c
  | Con a b => Con (hm_cover_decode base xs a) (hm_cover_decode base xs b)
  end.

(** Конечные поддержки имён и констант учитывают обе ветви любого [Con]. *)
Fixpoint hm_cover_term_leaves (t : runtime_term) : list hm_cover_leaf :=
  match t with
  | LVar x => [hm_cover_logical x]
  | EVar x => [hm_cover_eigen x]
  | BVar x => match x with end
  | Cst _ => []
  | Con a b => hm_cover_term_leaves a ++ hm_cover_term_leaves b
  end.

(** Константы терма, для которых необходимо обеспечить свежий диапазон. *)
Fixpoint hm_cover_term_constants (t : runtime_term) : list nat :=
  match t with
  | Cst c => [c]
  | Con a b => hm_cover_term_constants a ++ hm_cover_term_constants b
  | _ => []
  end.

(** Найденное положение действительно указывает на искомый лист. *)
Lemma hm_cover_leaf_index_sound :
    forall xs x i, hm_cover_leaf_index x xs = Some i -> nth_error xs i = Some x.
Proof.
  induction xs as [|y ys IH]; intros x i Found; simpl in Found;
    try discriminate.
  destruct (hm_cover_leaf_eq_dec x y) as [Equal|Different].
  - inversion Found; subst. now simpl.
  - destruct (hm_cover_leaf_index x ys) eqn:Index; simpl in Found;
      try discriminate.
    inversion Found; subst. simpl. now apply IH.
Qed.

(** Существование положения эквивалентно вхождению листа. *)
Lemma hm_cover_leaf_index_none :
    forall xs x, hm_cover_leaf_index x xs = None <-> ~ In x xs.
Proof.
  induction xs as [|y ys IH]; intros x; simpl.
  - tauto.
  - destruct (hm_cover_leaf_eq_dec x y) as [Equal|Different].
    + subst. split; [discriminate|intros H; exfalso; apply H; now left].
    + destruct (hm_cover_leaf_index x ys) eqn:Index; simpl.
      * split.
        -- discriminate.
        -- intros H; exfalso; apply H; right.
           apply nth_error_In with (n := n).
           now apply hm_cover_leaf_index_sound.
      * apply IH in Index. split; intros _; [|reflexivity].
        intros [Equal|Used]; [apply Different; symmetry; exact Equal|].
        now apply Index.
Qed.

(** Декодирование после кодирования восстанавливает каждый терм, если его
    старые константы не попадают в выделенный диапазон. Повторы листьев
    допустимы: используется первое найденное положение. *)
Theorem hm_cover_decode_encode :
    forall t base xs,
    (forall c, In c (hm_cover_term_constants t) ->
      c < base \/ base + length xs <= c) ->
    hm_cover_decode base xs (hm_cover_encode base xs t) = t.
Proof.
  induction t as [x|x|x|c|a IHa b IHb]; intros base xs Fresh; simpl in *.
  - destruct (hm_cover_leaf_index (hm_cover_logical x) xs) eqn:Index;
      simpl; [|reflexivity].
    assert (Test : (base <=? base + n) = true) by (apply Nat.leb_le; lia).
    rewrite Test.
    replace (base + n - base) with n by lia.
    rewrite (hm_cover_leaf_index_sound xs _ _ Index). reflexivity.
  - destruct (hm_cover_leaf_index (hm_cover_eigen x) xs) eqn:Index;
      simpl; [|reflexivity].
    assert (Test : (base <=? base + n) = true) by (apply Nat.leb_le; lia).
    rewrite Test.
    replace (base + n - base) with n by lia.
    rewrite (hm_cover_leaf_index_sound xs _ _ Index). reflexivity.
  - destruct x.
  - destruct (Fresh c (or_introl eq_refl)) as [Below|Above].
    + assert (Test : (base <=? c) = false) by (apply Nat.leb_gt; lia).
      now rewrite Test.
    + assert (Test : (base <=? c) = true) by (apply Nat.leb_le; lia).
      rewrite Test.
      assert (Outside : nth_error xs (c - base) = None).
      { apply nth_error_None. lia. }
      now rewrite Outside.
  - f_equal.
    + apply IHa. intros c Used. apply Fresh. apply in_or_app. now left.
    + apply IHb. intros c Used. apply Fresh. apply in_or_app. now right.
Qed.

(** Закодированные термы с защищёнными константами не отождествляются:
    левый обратный оператор даёт инъективность без функциональной
    экстенсиональности. *)
Corollary hm_cover_encode_injective :
    forall a b base xs,
    (forall c, In c (hm_cover_term_constants a) ->
      c < base \/ base + length xs <= c) ->
    (forall c, In c (hm_cover_term_constants b) ->
      c < base \/ base + length xs <= c) ->
    hm_cover_encode base xs a = hm_cover_encode base xs b -> a = b.
Proof.
  intros a b base xs FreshA FreshB Equal.
  apply (f_equal (hm_cover_decode base xs)) in Equal.
  now rewrite !hm_cover_decode_encode in Equal.
Qed.

(** Если все выбранные имена моложе уровня [level], кодирование не
    изменяет ни одного терма, допустимого на этом уровне. *)
Theorem hm_cover_encode_scoped_identity :
    forall t level base xs,
    scoped_term level t ->
    Forall (fun x => level < hm_cover_leaf_level x) xs ->
    hm_cover_encode base xs t = t.
Proof.
  induction t as [x|x|x|c|a IHa b IHb];
    intros level base xs Scoped Young; simpl in *.
  - assert (Absent : ~ In (hm_cover_logical x) xs).
    { intros Used. apply Forall_forall with (x := hm_cover_logical x) in Young;
        [simpl in Young; lia|exact Used]. }
    apply hm_cover_leaf_index_none in Absent. now rewrite Absent.
  - assert (Absent : ~ In (hm_cover_eigen x) xs).
    { intros Used. apply Forall_forall with (x := hm_cover_eigen x) in Young;
        [simpl in Young; lia|exact Used]. }
    apply hm_cover_leaf_index_none in Absent. now rewrite Absent.
  - destruct x.
  - reflexivity.
  - destruct Scoped as [Left Right]. f_equal; eauto.
Qed.

(** Если список содержит все листья терма, молодые относительно
    заданного уровня, результат допустим в этом уровне. *)
Theorem hm_cover_encode_scoped :
    forall t level base xs,
    (forall x, In x (hm_cover_term_leaves t) ->
      level < hm_cover_leaf_level x -> In x xs) ->
    scoped_term level (hm_cover_encode base xs t).
Proof.
  induction t as [x|x|x|c|a IHa b IHb]; intros level base xs Covers; simpl in *.
  - destruct (hm_cover_leaf_index (hm_cover_logical x) xs) eqn:Index;
      simpl; [exact I|].
    destruct (le_gt_dec (snd x) level); [assumption|].
    exfalso. apply hm_cover_leaf_index_none in Index. apply Index, Covers;
      simpl; auto.
  - destruct (hm_cover_leaf_index (hm_cover_eigen x) xs) eqn:Index;
      simpl; [exact I|].
    destruct (le_gt_dec (snd x) level); [assumption|].
    exfalso. apply hm_cover_leaf_index_none in Index. apply Index, Covers;
      simpl; auto.
  - destruct x.
  - exact I.
  - split.
    + apply IHa. intros x Used Young. apply Covers; [|exact Young].
      apply in_or_app. now left.
    + apply IHb. intros x Used Young. apply Covers; [|exact Young].
      apply in_or_app. now right.
Qed.

(** Любое конечное семейство термов имеет общую строгую границу констант;
    можно включить сюда только действительно прочитанные образы окружения. *)
Lemma hm_cover_constants_finite_bound :
    forall ts : list runtime_term, exists base,
      forall t c, In t ts -> In c (hm_cover_term_constants t) -> c < base.
Proof.
  intros ts.
  assert (Bound : forall cs : list nat, exists n,
    forall c, In c cs -> c < n).
  { induction cs as [|c cs [n IH]].
    - exists 0. intros x [].
    - exists (S (Nat.max c n)). intros x [Equal|Used].
      + subst. lia.
      + specialize (IH x Used). lia. }
  destruct (Bound (flat_map hm_cover_term_constants ts)) as [base Fresh].
  exists base. intros t c Used InTerm. apply Fresh.
  apply in_flat_map. exists t. auto.
Qed.

(** Кодирование коммутирует с одновременной логической подстановкой,
    если жёсткие eigen-листья самого сырого терма не кодируются. Это
    условие существенно: [instance] не заменяет eigen-имена. На образы
    подстановки никаких ограничений не накладывается. *)
Lemma hm_cover_encode_instance :
    forall t base xs model,
    (forall x, In (hm_cover_eigen x) (hm_cover_term_leaves t) ->
      ~ In (hm_cover_eigen x) xs) ->
    hm_cover_encode base xs (instance model t) =
      instance (fun x => hm_cover_encode base xs (model x)) t.
Proof.
  induction t as [x|x|x|c|a IHa b IHb];
    intros base xs model Protected; simpl.
  - reflexivity.
  - assert (Absent : ~ In (hm_cover_eigen x) xs).
    { apply Protected. simpl. now left. }
    apply hm_cover_leaf_index_none in Absent. now rewrite Absent.
  - destruct x.
  - reflexivity.
  - f_equal.
    + apply IHa. intros x Used. apply Protected. simpl.
      apply in_or_app. now left.
    + apply IHb. intros x Used. apply Protected. simpl.
      apply in_or_app. now right.
Qed.

(** Конечный список всех молодых листьев в заданных значениях таблицы.
    Повторные вхождения не мешают обратимости кодирования. *)
Definition hm_cover_young_values (level : nat)
    (values : list runtime_term) : list hm_cover_leaf :=
  filter (fun x => level <? hm_cover_leaf_level x)
    (flat_map hm_cover_term_leaves values).

(** Все выбранные имена действительно моложе фиксированного уровня. *)
Lemma hm_cover_young_values_levels :
    forall level values,
    Forall (fun x => level < hm_cover_leaf_level x)
      (hm_cover_young_values level values).
Proof.
  intros level values. apply Forall_forall. intros x Member.
  unfold hm_cover_young_values in Member. apply filter_In in Member.
  destruct Member as [_ Young]. now apply Nat.ltb_lt.
Qed.

(** Конечное семейство значений после кодирования допустимо на старом
    уровне, независимо от глубины и исходных уровней его листьев. *)
Lemma hm_cover_young_values_scoped :
    forall level values base t,
    In t values ->
    scoped_term level
      (hm_cover_encode base (hm_cover_young_values level values) t).
Proof.
  intros level values base t Used. apply hm_cover_encode_scoped.
  intros x Leaf Young. unfold hm_cover_young_values.
  apply filter_In. split.
  - apply in_flat_map. exists t. auto.
  - now apply Nat.ltb_lt.
Qed.

(** Таблица для старых слотов сохраняет ключи и кодирует только значения
    поздней модели; она не изменяет произвольную внешнюю модель. *)
Definition hm_cover_encode_table (base : nat) (xs : list hm_cover_leaf)
    (table : list (variable * runtime_term)) : list (variable * runtime_term) :=
  map (fun xt => (fst xt, hm_cover_encode base xs (snd xt))) table.

(** Ключи таблицы не зависят от кодирования. *)
Lemma hm_cover_encode_table_keys :
    forall base xs table,
    map fst (hm_cover_encode_table base xs table) = map fst table.
Proof.
  intros. unfold hm_cover_encode_table. rewrite map_map.
  apply map_ext. intros [x t]. reflexivity.
Qed.

(** Если уровень каждого слота не меньше заданного уровня, кодирование всех
    значений конечной таблицы даёт допустимое назначение каждому слоту. *)
Theorem hm_cover_encoded_table_scoped :
    forall level base table,
    Forall (fun xt => level <= snd (fst xt)) table ->
    Forall (fun xt => scoped_term (snd (fst xt)) (snd xt))
      (hm_cover_encode_table base
        (hm_cover_young_values level (map snd table)) table).
Proof.
  intros level base table Levels. apply Forall_forall.
  intros [x t] Member. unfold hm_cover_encode_table in Member.
  apply in_map_iff in Member. destruct Member as [[y u] [Equal Used]].
  simpl in Equal. inversion Equal; subst x t.
  simpl. eapply scoped_term_mono.
  - apply Forall_forall with (x := (y, u)) in Levels; [exact Levels|exact Used].
  - apply hm_cover_young_values_scoped.
    apply in_map_iff. exists (y, u). auto.
Qed.

(** Образ защищённого порта сохраняется без ограничений на его числовые
    идентификаторы и константы: достаточно допустимости исходной модели и
    того, что сам порт находится не выше старого мира. *)
Lemma hm_cover_young_preserves_port :
    forall rho level values base x,
    scoped_instance rho -> snd x <= level ->
    hm_cover_encode base (hm_cover_young_values level values) (rho x) = rho x.
Proof.
  intros rho level values base x Scoped Port.
  apply hm_cover_encode_scoped_identity with (level := level).
  - eapply scoped_term_mono; [exact Port|apply Scoped].
  - apply hm_cover_young_values_levels.
Qed.

(** Из факторизации закодированного выходного значения следует локальное
    равенство после декодирования. Эта операция над термами намеренно не
    объявляется глобально допустимой подстановкой. *)
Lemma hm_cover_decode_principal_output :
    forall base xs value (pi residual : variable -> runtime_term) slot,
    (forall c, In c (hm_cover_term_constants value) ->
      c < base \/ base + length xs <= c) ->
    hm_cover_encode base xs value = instance residual (pi slot) ->
    hm_cover_decode base xs (instance residual (pi slot)) = value.
Proof.
  intros base xs value pi residual slot Fresh Factor.
  rewrite <- Factor. now apply hm_cover_decode_encode.
Qed.
