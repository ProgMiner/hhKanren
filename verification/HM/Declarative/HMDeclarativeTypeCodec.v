From Stdlib Require Import List Arith Lia.
From Stdlib Require Arith.Cantor.
Import ListNotations.
Require Import Terms HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeSubstitution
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

(** * Восстановление конечной подстановки и экземпляра схемы *)

(** Конечному списку имён с декодируемыми образами можно конструктивно
    сопоставить конечную HM-подстановку. Вне списка поиск пуст;
    повторения имён не требуют единственности декодирующего свидетеля. *)
Lemma hm_decl_finite_decoded_substitution :
  forall (code : hm_type -> runtime_term) image xs,
  (forall x, In x xs -> exists t, code t = image x) ->
  exists theta,
    (forall x, In x xs ->
      exists t, subst_lookup x theta = Some t /\
        code t = image x) /\
    (forall x, ~ In x xs -> subst_lookup x theta = None).
Proof.
  intros code image xs. induction xs as [|a xs IH]; intros Decode.
  - exists []. simpl. split; [intros x []|auto].
  - destruct (Decode a ltac:(now left)) as [t T].
    destruct (IH ltac:(intros x X; apply Decode; now right))
      as [theta [Present Absent]].
    exists ((a, t) :: theta). split.
    + intros x [E|X].
      * subst x. simpl. rewrite Nat.eqb_refl. exists t. auto.
      * simpl. destruct (Nat.eqb x a) eqn:Equal.
        -- apply Nat.eqb_eq in Equal. subst x. exists t. auto.
        -- now apply Present.
    + intros x Out. simpl.
      assert (Ne : Nat.eqb x a = false).
      { apply Nat.eqb_neq. intro E. apply Out. now left. }
      rewrite Ne. apply Absent. intro X. apply Out. now right.
Qed.

(** Поточечное соответствие образов на свободных именах переносится на весь
    тип, без условий на прочие имена подстановки FOHH. *)
Lemma hm_decl_type_subst_encoded_agree : forall names t theta rho,
  (forall x, In x (type_fv t) ->
    rho (names x) = encode_type names (type_subst theta (TVar x))) ->
  Terms.instance rho (encode_type names t) =
    encode_type names (type_subst theta t).
Proof.
  intros names t. induction t; intros theta rho Agree; simpl in *.
  - apply Agree. now left.
  - reflexivity.
  - reflexivity.
  - unfold tarrow. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
  - unfold tpair. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
Qed.

(** Локальная проверка схемы: только связанные имена получают декодированные
    свидетели. Свободные имена трактуются одинаково во всех кадрах и типах. *)
Lemma open_context_factor_scheme : forall s result mu,
  Terms.instance mu (encode_type Cantor.of_nat (scheme_body s)) =
    hm_open_eigen_encode_type result ->
  (forall x, In x (scheme_fv s) ->
    mu (Cantor.of_nat x) = hm_open_eigen_leaf (Cantor.of_nat x)) ->
  HMDeclarativeSyntax.instance s result.
Proof.
  intros s result mu Equal Fixed.
  set (used := filter (fun x => existsb (Nat.eqb x) (scheme_bound s))
    (type_fv (scheme_body s))).
  destruct (hm_decl_finite_decoded_substitution hm_open_eigen_encode_type
    (fun x => mu (Cantor.of_nat x)) used) as [theta [Present _]].
  { intros x X. unfold used in X. apply filter_In in X as [InBody _].
    assert (Sorted : hm_type_code (fun _ => True) (mu (Cantor.of_nat x))).
    { eapply hm_type_code_instance_reflect with
        (t := encode_type Cantor.of_nat (scheme_body s)).
      - apply encode_type_sorted.
      - rewrite Equal. apply hm_open_eigen_encode_sorted.
      - apply encode_type_occurs; [apply hm_open_names_injective|exact InBody]. }
    destruct (hm_open_eigen_decode_type _ Sorted) as [T E].
    exists T. symmetry. exact E. }
  assert (Agree : forall x, In x (type_fv (scheme_body s)) ->
    mu (Cantor.of_nat x) =
      hm_open_eigen_encode_type
        (instantiate_type (scheme_bound s) theta (TVar x))).
  { intros x X. simpl.
    destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E.
    - assert (Member : In x used) by (unfold used; apply filter_In; auto).
      destruct (Present x Member) as [a [Lookup Code]]. now rewrite Lookup.
    - assert (Free : In x (scheme_fv s)).
      { apply scheme_fv_spec. split; [exact X|].
        intro B. apply hm_mem_spec in B. congruence. }
      exact (Fixed x Free). }
  assert (Code : forall t,
    (forall x, In x (type_fv t) ->
      mu (Cantor.of_nat x) =
        hm_open_eigen_encode_type
          (instantiate_type (scheme_bound s) theta (TVar x))) ->
    Terms.instance mu (encode_type Cantor.of_nat t) =
      hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t)).
  { induction t; intros A.
    - apply A. simpl. now left.
    - reflexivity.
    - reflexivity.
    - change (tarrow (Terms.instance mu (encode_type Cantor.of_nat t1))
          (Terms.instance mu (encode_type Cantor.of_nat t2)) =
        tarrow
          (hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t1))
          (hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t2))).
      rewrite IHt1, IHt2 by
        (intros x X; apply A; simpl; apply in_or_app; auto).
      reflexivity.
    - change (tpair (Terms.instance mu (encode_type Cantor.of_nat t1))
          (Terms.instance mu (encode_type Cantor.of_nat t2)) =
        tpair
          (hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t1))
          (hm_open_eigen_encode_type (instantiate_type (scheme_bound s) theta t2))).
      rewrite IHt1, IHt2 by
        (intros x X; apply A; simpl; apply in_or_app; auto).
      reflexivity. }
  exists theta. unfold HMDeclarativeSyntax.instantiate.
  apply hm_open_eigen_encode_injective.
  rewrite <- (Code (scheme_body s) Agree). exact Equal.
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

(** Стирание не повышает требуемый уровень: оно оставляет обе разновидности
    переменных на месте, а посторонние подтермы заменяет константой. *)
Lemma hm_w_repair_scoped : forall u level,
  scoped_term level u -> scoped_term level (open_context_repair_type u).
Proof.
  fix IH 1. intros u l Scope.
  destruct u as [x|x|[]|c|a b].
  - rewrite open_context_repair_fixed by constructor. exact Scope.
  - rewrite open_context_repair_fixed by (constructor; exact I). exact Scope.
  - destruct c as [|[|[|[|[|[|[|[|[|[|[|[|[|c]]]]]]]]]]]]]; exact I.
  - destruct a as [[i k]|[i k]|[]|c|a1 a2];
      try (destruct b as [[j m]|[j m]|[]|n|b1 b2]; exact I).
    destruct b as [[j m]|[j m]|[]|d|b1 b2];
      try (do 15 (destruct c as [|c]; [exact I|]); exact I).
    do 13 (destruct c as [|c]; [exact I|]).
    destruct c as [|[|c]]; [| |exact I].
    all: change (True /\ scoped_term l (open_context_repair_type b1) /\
      scoped_term l (open_context_repair_type b2));
      simpl in Scope; destruct Scope as [_ [A B]];
      split; [exact I|split; [exact (IH b1 l A)|exact (IH b2 l B)]].
Qed.

(** Если подстановка даёт собственное исправление терма, терм уже имеет
    типовой сорт. Гибкие теги и контейнеры аргументов исправляются в
    константу, тогда как подстановка не меняет внешний конструктор. *)
Lemma open_context_repair_reflect : forall u delta,
  Terms.instance delta u = open_context_repair_type u ->
  hm_type_code (fun _ => True) u.
Proof.
  fix IH 1. intros u d Eq.
  destruct u as [x|x|[]|c|a b].
  - constructor.
  - constructor. exact I.
  - do 11 (destruct c as [|c]; [discriminate|]).
    destruct c as [|[|c]]; try constructor; discriminate.
  - destruct a as [[i k]|[i k]|[]|c|a1 a2];
      try (destruct b as [[j m]|[j m]|[]|n|b1 b2]; discriminate).
    destruct b as [[j m]|[j m]|[]|n|b1 b2];
      try (do 15 (destruct c as [|c]; [discriminate|]); discriminate).
    do 13 (destruct c as [|c]; [discriminate|]).
    destruct c as [|[|c]]; [| |discriminate].
    + change (tarrow (Terms.instance d b1) (Terms.instance d b2) =
        tarrow (open_context_repair_type b1) (open_context_repair_type b2))
        in Eq.
      apply hm_tarrow_injective in Eq as [A B].
      apply HTC_arrow; [exact (IH b1 d A)|exact (IH b2 d B)].
    + change (tpair (Terms.instance d b1) (Terms.instance d b2) =
        tpair (open_context_repair_type b1) (open_context_repair_type b2))
        in Eq.
      apply hm_tpair_injective in Eq as [A B].
      apply HTC_pair; [exact (IH b1 d A)|exact (IH b2 d B)].
Qed.

(** * Жёсткие параметры и компактное кодирование гибких имён *)

(** Параметры Γ для режима вывода имеют жёсткие runtime-коды и доступны
    на уровне результата. Номера гибких типов можно выбирать независимо
    от этих имён, в том числе те же ID при отличающемся конструкторе. *)
Definition hm_w_rigid_query_env (gamma : hm_env) (level : nat) : Prop :=
  forall x, In x (env_fv gamma) ->
    exists v, hm_open_eigen_leaf (Cantor.of_nat x) = Terms.EVar v /\
      snd v <= level.

(** Достаточный уровень вычисляется по конечной поддержке Γ. Если её
    имена уже кодируются как eigen-параметры, никаких дополнительных
    требований к ним нет: внешний порт можно открыть на этом уровне. *)
Definition hm_w_parameter_level (gamma : hm_env) : nat :=
  finite_nat_max (map (fun x => snd (Cantor.of_nat x)) (env_fv gamma)).

(** Граница включает уровень каждого жёсткого параметра. *)
Lemma hm_w_rigid_query_env_at_level : forall gamma level,
  hm_w_parameter_level gamma <= level ->
  (forall x, In x (env_fv gamma) ->
    exists v, hm_open_eigen_leaf (Cantor.of_nat x) = Terms.EVar v) ->
  hm_w_rigid_query_env gamma level.
Proof.
  intros gamma level Bound Rigid x X.
  destruct (Rigid x X) as [v Eq].
  exists v. split; [exact Eq|].
  assert (Level : snd v = snd (Cantor.of_nat x)).
  { unfold hm_open_eigen_leaf in Eq.
    destruct (Nat.odd (fst (Cantor.of_nat x))); inversion Eq; reflexivity. }
  rewrite Level. eapply Nat.le_trans; [|exact Bound].
  unfold hm_w_parameter_level. apply finite_nat_max_member.
  apply in_map_iff. now exists x.
Qed.

(** Нормальная форма результата может принимать произвольный экземпляр
    HM через остаточную подстановку. Если свободный лист Γ жёсткий,
    декодирование такого остатка не меняет этот параметр. *)
Lemma hm_w_runtime_factor_is_instance : forall gamma level A B delta,
  hm_w_rigid_query_env gamma level ->
  Terms.instance delta (hm_open_eigen_encode_type A) =
    hm_open_eigen_encode_type B ->
  HMDeclarativeSyntax.instance (Gen gamma A) B.
Proof.
  intros gamma level A B delta R Eq.
  eapply open_context_factor_scheme with
    (mu := fun v => Terms.instance delta (hm_open_eigen_leaf v)).
  - change (Terms.instance (fun v => Terms.instance delta
        (hm_open_eigen_leaf v)) (encode_type Cantor.of_nat A) =
      hm_open_eigen_encode_type B).
    rewrite <- instance_compose. exact Eq.
  - intros x X. apply Gen_fv_spec in X as [_ X].
    destruct (R x X) as [v [-> _]]. reflexivity.
Qed.

(** Переиндексация только гибких имён типа: они получают различные ID
    на нулевом уровне, вне исходной границы. Параметры Γ не меняются. *)
Definition hm_w_compact_name gamma offset x : nat :=
  if in_dec Nat.eq_dec x (env_fv gamma) then x
  else Cantor.to_nat (2 * (offset + x), 0).

(** Переиндексация сохраняет все конструкторы и повторения листьев. *)
Definition hm_w_compact_type gamma offset :=
  hm_w_rename_type (hm_w_compact_name gamma offset).

(** Гибкое имя использует логическое пространство, имеет свежий ID
    и не отождествляется ни с одним другим гибким именем. *)
Lemma hm_w_compact_flex_code : forall gamma offset x,
  ~ In x (env_fv gamma) ->
  hm_open_eigen_leaf (Cantor.of_nat (hm_w_compact_name gamma offset x)) =
    LVar (offset + x, 0).
Proof.
  intros gamma offset x Free. unfold hm_w_compact_name.
  destruct (in_dec _ x (env_fv gamma)); [contradiction|].
  rewrite Cantor.cancel_of_to. apply hm_open_eigen_leaf_logical.
Qed.

(** Закреплённый лист никогда не равен новому гибкому имени. *)
Local Lemma hm_w_compact_flex_disjoint : forall gamma level x y,
  hm_w_rigid_query_env gamma level -> In y (env_fv gamma) ->
  Cantor.to_nat (2 * x, 0) <> y.
Proof.
  intros gamma level x y R Y Eq. subst y.
  destruct (R _ Y) as [v [Tag _]].
  rewrite Cantor.cancel_of_to, hm_open_eigen_leaf_logical in Tag.
  discriminate Tag.
Qed.

(** Закодированный компактный тип помещается на уровне запроса для
    любого исходного HM-типа, даже если буквальный код исходного типа
    использует переменные других уровней. *)
Lemma hm_w_compact_type_scoped : forall gamma level offset t,
  hm_w_rigid_query_env gamma level ->
  scoped_term level
    (hm_open_eigen_encode_type (hm_w_compact_type gamma offset t)).
Proof.
  intros gamma level offset t. induction t; intros R.
  - change (scoped_term level (hm_open_eigen_leaf
      (Cantor.of_nat (hm_w_compact_name gamma offset n)))).
    unfold hm_w_compact_name. destruct (in_dec _ n (env_fv gamma)) as [X|X].
    + destruct (R _ X) as [v [-> L]]. exact L.
    + rewrite Cantor.cancel_of_to, hm_open_eigen_leaf_logical.
      simpl. lia.
  - exact I.
  - exact I.
  - change (True /\ scoped_term level
      (hm_open_eigen_encode_type (hm_w_compact_type gamma offset t1)) /\
      scoped_term level
        (hm_open_eigen_encode_type (hm_w_compact_type gamma offset t2))).
    auto.
  - change (True /\ scoped_term level
      (hm_open_eigen_encode_type (hm_w_compact_type gamma offset t1)) /\
      scoped_term level
        (hm_open_eigen_encode_type (hm_w_compact_type gamma offset t2))).
    auto.
Qed.

(** Конечная таблица реализует отображение листьев на всей поддержке типа. *)
Local Lemma hm_w_finite_type_map : forall (image : nat -> hm_type) xs,
  exists theta,
    (forall x, In x xs -> subst_lookup x theta = Some (image x)) /\
    (forall x, ~ In x xs -> subst_lookup x theta = None).
Proof.
  intros image xs. exists (subst_assign xs image []).
  split; intros x X; rewrite subst_assign_lookup;
    destruct (in_dec Nat.eq_dec x xs); [reflexivity|contradiction|
      contradiction|reflexivity].
Qed.

(** Компактное переименование реализуется применением подстановки ко
    всем гибким листьям, не трогая ни одно свободное имя Γ. *)
Lemma hm_w_compact_instance : forall gamma offset t,
  HMDeclarativeSyntax.instance (Gen gamma t) (hm_w_compact_type gamma offset t).
Proof.
  intros gamma offset t.
  set (xs := gen_vars gamma t).
  destruct (hm_w_finite_type_map
    (fun x => TVar (hm_w_compact_name gamma offset x)) xs) as [theta [On Off]].
  apply Gen_instance_iff. exists theta. split.
  - intros x X. apply Off. unfold xs. rewrite gen_vars_spec. tauto.
  - symmetry. apply hm_w_rename_from_leaves.
    intros x X. destruct (in_dec Nat.eq_dec x (env_fv gamma)) as [G|G].
    + simpl. rewrite Off by (unfold xs; rewrite gen_vars_spec; tauto).
      unfold hm_w_compact_name. destruct (in_dec _ x (env_fv gamma));
        congruence.
    + simpl. rewrite On by (unfold xs; rewrite gen_vars_spec; tauto).
      reflexivity.
Qed.

(** Восстановление исходных имён из компактного слоя. Для закреплённых
    имён обратное отображение по-прежнему не используется. *)
Lemma hm_w_compact_instance_back : forall gamma level offset t,
  hm_w_rigid_query_env gamma level ->
  HMDeclarativeSyntax.instance (Gen gamma (hm_w_compact_type gamma offset t)) t.
Proof.
  intros gamma level offset t R.
  set (xs := map (hm_w_compact_name gamma offset) (gen_vars gamma t)).
  set (back := fun y => TVar (Nat.div2 (fst (Cantor.of_nat y)) - offset)).
  destruct (hm_w_finite_type_map back xs) as [theta [On Off]].
  assert (Disjoint : forall y, In y (env_fv gamma) -> ~ In y xs).
  { intros y Y S. unfold xs in S. apply in_map_iff in S as [x [<- X]].
    apply gen_vars_spec in X as [_ F].
    unfold hm_w_compact_name in Y. destruct (in_dec _ x (env_fv gamma));
      [contradiction|].
    eapply hm_w_compact_flex_disjoint; [exact R|exact Y|reflexivity]. }
  apply Gen_instance_iff. exists theta. split.
  - intros x X. now apply Off, Disjoint.
  - assert (Leaf : forall x, In x (type_fv t) ->
      type_subst theta (TVar (hm_w_compact_name gamma offset x)) = TVar x).
    { intros x X. destruct (in_dec Nat.eq_dec x (env_fv gamma)) as [G|G].
      - unfold hm_w_compact_name. destruct (in_dec _ x (env_fv gamma));
          [|contradiction].
        simpl. now rewrite Off by now apply Disjoint.
      - simpl. rewrite On by
          (unfold xs; apply in_map, gen_vars_spec; tauto).
        unfold back, hm_w_compact_name. destruct (in_dec _ x (env_fv gamma));
          [contradiction|].
        rewrite Cantor.cancel_of_to.
        change (TVar (Nat.div2 (2 * (offset + x)) - offset) = TVar x).
        rewrite Nat.div2_double. f_equal. lia. }
    destruct (hm_w_finite_type_map
      (fun x => TVar (hm_w_compact_name gamma offset x)) (type_fv t))
      as [forward [Forward _]].
    unfold hm_w_compact_type.
    rewrite (hm_w_rename_from_leaves _ _ forward) by
      (intros x X; simpl; now rewrite Forward).
    transitivity (type_subst [] t); [|apply type_subst_empty].
    rewrite type_subst_compose.
    apply hm_decl_type_subst_values_ext. intros x X.
    rewrite <- type_subst_compose. simpl. rewrite Forward by exact X.
    apply Leaf, X.
Qed.

(** * Кодирование монотипов при закреплённых именах на нулевом уровне

    Этот отдельный кодек выбирает полярность по списку закреплённых имён,
    а не кодирует полярность и уровень числами Кантора. У гибких и жёстких
    имён одинаковый уровень ноль, но разные конструкторы листьев.
    Эти конструкторы различны между собой и не пересекаются с константами,
    кодирующими типы и их конструкторы. *)

(** Булева проверка закрепления имени. *)
Definition hm_w_protected (p : list nat) (x : nat) : bool :=
  hm_mem x p.

(** Закреплённые имена кодируются eigen-листьями, прочие — логическими. *)
Definition hm_w_atom p x : runtime_term :=
  if hm_w_protected p x then Terms.EVar (x, 0) else LVar (x, 0).

(** Вложение свободной алгебры монотипов в runtime-термы. *)
Fixpoint hm_w_encode p (t : hm_type) : runtime_term :=
  match t with
  | TVar x => hm_w_atom p x
  | TInt => tint
  | TBool => tbool
  | TArrow a b => tarrow (hm_w_encode p a) (hm_w_encode p b)
  | TPair a b => tpair (hm_w_encode p a) (hm_w_encode p b)
  end.

(** На кодах декодирование обращает вложение. На посторонних формах оно
    произвольно возвращает [TInt]; отличие учитывается в леммах ниже. *)
Fixpoint hm_w_decode (t : runtime_term) : hm_type :=
  match t with
  | LVar x | Terms.EVar x => TVar (fst x)
  | BVar x => match x with end
  | Cst 12 => TBool
  | Con (Cst 13) (Con a b) => TArrow (hm_w_decode a) (hm_w_decode b)
  | Con (Cst 14) (Con a b) => TPair (hm_w_decode a) (hm_w_decode b)
  | _ => TInt
  end.

(** Декодирование любого входного кода точно. *)
Lemma hm_w_decode_encode : forall p t, hm_w_decode (hm_w_encode p t) = t.
Proof.
  induction t; simpl; try reflexivity.
  - unfold hm_w_atom. now destruct (hm_w_protected p n).
  - now rewrite IHt1, IHt2.
  - now rewrite IHt1, IHt2.
Qed.

(** Любой код монотипа допустим уже на нулевом уровне. *)
Lemma hm_w_encode_scoped : forall p t, scoped_term 0 (hm_w_encode p t).
Proof.
  induction t; cbn [hm_w_encode]; unfold hm_w_atom, tarrow, tpair; simpl;
    auto; destruct (hm_w_protected p n); simpl; lia.
Qed.

(** Гибкие листья соответствуют незакреплённым именам входного списка. *)
Definition hm_w_flex p xs (v : variable) : Prop :=
  snd v = 0 /\ In (fst v) xs /\ ~ In (fst v) p.

(** Жёсткие листья соответствуют закреплённым именам того же списка. *)
Definition hm_w_rigid p xs (v : variable) : Prop :=
  snd v = 0 /\ In (fst v) xs /\ In (fst v) p.

(** Код использует только допустимые имена, перечисленные в [xs]. *)
Lemma hm_w_encode_local : forall p xs t,
  incl (type_fv t) xs ->
  term_leaves_in (hm_w_flex p xs) (hm_w_rigid p xs) (hm_w_encode p t).
Proof.
  induction t; intros S; cbn [hm_w_encode type_fv] in *;
    unfold hm_w_atom, tarrow, tpair; simpl; auto.
  - pose proof (S n (or_introl eq_refl)) as X.
    unfold hm_w_protected, hm_mem. destruct (existsb (Nat.eqb n) p) eqn:B;
      cbn [term_leaves_in]; unfold hm_w_rigid, hm_w_flex; simpl;
      repeat split; auto.
    + now apply hm_mem_spec.
    + intros P. apply hm_mem_spec in P. congruence.
  - repeat split; auto; [apply IHt1|apply IHt2];
      intros x X; apply S, in_or_app; auto.
  - repeat split; auto; [apply IHt1|apply IHt2];
      intros x X; apply S, in_or_app; auto.
Qed.

(** Декодирование допустимого терма не вводит посторонних имён. *)
Lemma hm_w_decode_local : forall p xs t,
  term_leaves_in (hm_w_flex p xs) (hm_w_rigid p xs) t ->
  incl (type_fv (hm_w_decode t)) xs.
Proof.
  intros p xs. fix IH 1. intros t T.
  destruct t as [v|v|v|c|h z]; simpl in T.
  - destruct T as [_ [V _]]. simpl. intros x [<-|[]]. exact V.
  - destruct T as [_ [V _]]. simpl. intros x [<-|[]]. exact V.
  - destruct v.
  - destruct c as [|[|[|[|[|[|[|[|[|[|[|[|[|c]]]]]]]]]]]]];
      intros x X; inversion X.
  - destruct h as [v|v|v|c|a b]; try destruct v;
      try (destruct z; intros x X; inversion X).
    destruct z as [v|v|v|d|a b];
      try (do 15 (destruct c as [|c]; [intros x X; inversion X|]);
           intros x X; inversion X).
    do 13 (destruct c as [|c]; [intros x X; inversion X|]).
    destruct T as [_ [A B]]. destruct c as [|[|c]]; simpl;
      intros x X; try contradiction;
      apply in_app_or in X as [X|X];
      [exact (IH a A x X)|exact (IH b B x X)|
       exact (IH a A x X)|exact (IH b B x X)].
Qed.

(** Граница имён монотипа ограничивает идентификаторы его кода. *)
Lemma hm_w_encode_below : forall p t n,
  (forall x, In x (type_fv t) -> x < n) -> ids_below n (hm_w_encode p t).
Proof.
  induction t; intros k B; cbn [hm_w_encode] in *.
  - unfold hm_w_atom. destruct (hm_w_protected p n);
      intros x [<-|[]]; apply B; now left.
  - intros x [].
  - intros x [].
  - unfold tarrow. apply ids_below_pair. split; [intros x []|].
    apply ids_below_pair. split; [apply IHt1|apply IHt2];
      intros x X; apply B, in_or_app; auto.
  - unfold tpair. apply ids_below_pair. split; [intros x []|].
    apply ids_below_pair. split; [apply IHt1|apply IHt2];
      intros x X; apply B, in_or_app; auto.
Qed.

(** Применение runtime-подстановки к коду сводится к образам гибких имён.
    Жёсткие имена фиксированы обеими подстановками. *)
Lemma hm_w_encode_instance : forall p t theta rho,
  (forall x, In x (type_fv t) -> In x p ->
    type_subst theta (TVar x) = TVar x) ->
  (forall x, In x (type_fv t) -> ~ In x p ->
    rho (x, 0) = hm_w_encode p (type_subst theta (TVar x))) ->
  Terms.instance rho (hm_w_encode p t) = hm_w_encode p (type_subst theta t).
Proof.
  induction t; intros theta rho R L.
  - change (Terms.instance rho (hm_w_atom p n) =
      hm_w_encode p (type_subst theta (TVar n))).
    unfold hm_w_atom at 1. unfold hm_w_protected, hm_mem.
    destruct (existsb (Nat.eqb n) p) eqn:B; simpl Terms.instance.
    + rewrite (R n (or_introl eq_refl)) by now apply hm_mem_spec.
      cbn [hm_w_encode]. now unfold hm_w_atom, hm_w_protected, hm_mem;
        rewrite B.
    + apply L; [now left|]. intro P. apply hm_mem_spec in P. congruence.
  - reflexivity.
  - reflexivity.
  - cbn [hm_w_encode type_subst]. unfold tarrow. simpl.
    rewrite (IHt1 theta rho), (IHt2 theta rho); auto;
      intros x X P; (apply R || apply L); auto;
      simpl; apply in_or_app; auto.
  - cbn [hm_w_encode type_subst]. unfold tpair. simpl.
    rewrite (IHt1 theta rho), (IHt2 theta rho); auto;
      intros x X P; (apply R || apply L); auto;
      simpl; apply in_or_app; auto.
Qed.

(** Декодирование инстанцированного шаблона зависит лишь от декодированных
    образов его гибких листьев. Сорт этих образов не предполагается. *)
Lemma hm_w_decode_instance : forall p t theta rho,
  (forall x, In x (type_fv t) -> In x p ->
    type_subst theta (TVar x) = TVar x) ->
  (forall x, In x (type_fv t) -> ~ In x p ->
    hm_w_decode (rho (x, 0)) = type_subst theta (TVar x)) ->
  hm_w_decode (Terms.instance rho (hm_w_encode p t)) = type_subst theta t.
Proof.
  induction t; intros theta rho R L.
  - cbn [hm_w_encode]. unfold hm_w_atom, hm_w_protected, hm_mem.
    destruct (existsb (Nat.eqb n) p) eqn:B; simpl Terms.instance.
    + symmetry. apply R; [now left|now apply hm_mem_spec].
    + apply L; [now left|]. intro P. apply hm_mem_spec in P. congruence.
  - reflexivity.
  - reflexivity.
  - cbn [hm_w_encode type_subst]. unfold tarrow. simpl.
    rewrite (IHt1 theta rho), (IHt2 theta rho); auto;
      intros x X P; (apply R || apply L); auto;
      simpl; apply in_or_app; auto.
  - cbn [hm_w_encode type_subst]. unfold tpair. simpl.
    rewrite (IHt1 theta rho), (IHt2 theta rho); auto;
      intros x X P; (apply R || apply L); auto;
      simpl; apply in_or_app; auto.
Qed.

(** При уровне ноль и согласованной полярности листьев повторное кодирование
    вычисленного монотипа совпадает с открытой сортировкой. Уровень и
    полярность уже входят в инвариант допустимости. *)
Lemma hm_w_encode_decode_repair : forall p xs t,
  term_leaves_in (hm_w_flex p xs) (hm_w_rigid p xs) t ->
  hm_w_encode p (hm_w_decode t) = open_context_repair_type t.
Proof.
  intros p xs. fix IH 1. intros t T.
  destruct t as [[x k]|[x k]|[]|c|h z]; simpl in T.
  - destruct T as [K [_ N]]. simpl in K. subst k.
    rewrite open_context_repair_fixed by constructor.
    assert (hm_w_protected p x = false) as B.
    { unfold hm_w_protected, hm_mem.
      destruct (existsb (Nat.eqb x) p) eqn:E; auto.
      apply hm_mem_spec in E. contradiction. }
    simpl. unfold hm_w_atom. now rewrite B.
  - destruct T as [K [_ P]]. simpl in K, P. subst k.
    rewrite open_context_repair_fixed by (constructor; exact I).
    apply hm_mem_spec in P. simpl. unfold hm_w_atom, hm_w_protected, hm_mem.
    now rewrite P.
  - do 13 (destruct c as [|c]; [reflexivity|]). reflexivity.
  - destruct h as [[i l]|[i l]|[]|c|h1 h2];
      try (destruct z as [[j k]|[j k]|[]|d|a b]; reflexivity).
    destruct z as [[j k]|[j k]|[]|d|a b];
      try (do 15 (destruct c as [|c]; [reflexivity|]); reflexivity).
    do 13 (destruct c as [|c]; [reflexivity|]).
    destruct c as [|[|c]]; [| |reflexivity].
    all: destruct T as [_ [A B]]; cbn [hm_w_decode hm_w_encode];
      now rewrite (IH a A), (IH b B).
Qed.

(** Если терм превращается подстановкой в собственное сортирующее
    стирание, его жёсткая форма уже является типовым кодом. Допустимость
    листьев обеспечивает точность восстановления их конструкторов. *)
Lemma hm_w_repair_reflect : forall p xs t rho,
  term_leaves_in (hm_w_flex p xs) (hm_w_rigid p xs) t ->
  Terms.instance rho t = hm_w_encode p (hm_w_decode t) ->
  hm_w_encode p (hm_w_decode t) = t.
Proof.
  intros p xs t rho Local Equal.
  rewrite (hm_w_encode_decode_repair p xs t Local) in Equal |- *.
  apply open_context_repair_fixed.
  exact (open_context_repair_reflect t rho Equal).
Qed.
