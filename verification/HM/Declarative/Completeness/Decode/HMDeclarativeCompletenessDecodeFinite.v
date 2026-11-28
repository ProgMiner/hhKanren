From Stdlib Require Import List.
Import ListNotations.
Require Import Terms HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecode
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeReindex
  Rule.Search.Freshness.RuleSearchFreshness.

(** * Общее кодирование конечного семейства типовых слотов

    Одна таблица для всех слотов необходима, чтобы равенства ограничений
    оставались равенствами после декодирования. Независимый выбор имён
    для каждого слота такого согласования не гарантирует. *)

(** Для конечного семейства сортированных runtime-типов выбирается одно
    инъективное кодирование, позволяющее декодировать все его элементы.
    Коды целевого типа и всех схем представленного Γ сохраняются
    буквально, включая имена вакуумных кванторов. *)
Theorem hm_decl_reindex_finite_types :
  forall names g keys ctx target types,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  Forall (hm_type_code (fun _ => False)) types ->
  exists extended,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended target = encode_type names target /\
    (forall t, In t types -> exists a, encode_type extended a = t) /\
    (forall x, In x (type_fv target) -> extended x = names x) /\
    (forall s x, In s g -> In x (hm_decl_scheme_names s) ->
      extended x = names x).
Proof.
  intros names g keys ctx target types Inject Rep Sorted.
  set (protected := type_fv target ++ flat_map hm_decl_scheme_names g).
  destruct (hm_decl_extend_finite_names
    (flat_map term_logical_support types) names protected Inject)
    as [extended [ExtInject [Keep Cover]]].
  assert (TargetAgree : forall x, In x (type_fv target) ->
    extended x = names x).
  { intros x X. apply Keep. unfold protected. apply in_or_app. now left. }
  assert (ContextAgree : forall s x, In s g ->
    In x (hm_decl_scheme_names s) -> extended x = names x).
  { intros s x S X. apply Keep. unfold protected. apply in_or_app. right.
    apply in_flat_map. exists s. auto. }
  exists extended. split; [exact ExtInject|].
  split; [eapply hm_decl_context_finite_names; eauto|].
  split; [now apply hm_decl_encode_type_finite_names|].
  split.
  - intros t T. apply hm_decl_decode_sorted_type.
    + now apply Forall_forall with (x := t) in Sorted.
    + intros v Occ. apply Cover. apply in_flat_map.
      exists t. split; [exact T|]. now apply runtime_support_occurs.
  - now split.
Qed.

(** Одна таблица декодирует все значения конечного списка слотов. Благодаря
    инъективности равным runtime-типам не могут соответствовать различные
    декларативные типы; согласованность не зависит от порядка слотов. *)
Corollary hm_decl_reindex_finite_slots :
  forall names g keys ctx target (slots : list variable)
    (pi : variable -> runtime_term),
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  (forall x, In x slots -> hm_type_code (fun _ => False) (pi x)) ->
  exists extended,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended target = encode_type names target /\
    (forall x, In x slots -> exists a, encode_type extended a = pi x) /\
    (forall a b, encode_type extended a = encode_type extended b -> a = b).
Proof.
  intros names g keys ctx target slots pi Inject Rep Sorted.
  assert (All : Forall (hm_type_code (fun _ => False)) (map pi slots)).
  { apply Forall_forall. intros t T.
    apply in_map_iff in T as [x [<- X]]. now apply Sorted. }
  destruct (hm_decl_reindex_finite_types names g keys ctx target (map pi slots)
    Inject Rep All) as [extended [ExtInject [ExtRep [Target [Decode _]]]]].
  exists extended. split; [exact ExtInject|]. split; [exact ExtRep|].
  split; [exact Target|]. split.
  - intros x X. apply Decode. now apply in_map.
  - now apply encode_type_injective.
Qed.

(** Значения слотов можно собрать в конечный синхронный вектор. Повторное
    появление одного слота даёт буквально один и тот же декларативный тип;
    это сохраняет общие переменные между ветвями применения и пары. *)
Theorem hm_decl_reindex_slot_vector :
  forall names g keys ctx target (slots : list variable)
    (pi : variable -> runtime_term),
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  (forall x, In x slots -> hm_type_code (fun _ => False) (pi x)) ->
  exists extended values,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended target = encode_type names target /\
    Forall2 (fun x a => encode_type extended a = pi x) slots values /\
    (forall x a b,
      In (x, a) (combine slots values) ->
      In (x, b) (combine slots values) -> a = b).
Proof.
  intros names g keys ctx target slots pi Inject Rep Sorted.
  destruct (hm_decl_reindex_finite_slots names g keys ctx target slots pi
    Inject Rep Sorted) as [extended [ExtInject [ExtRep [Target [Decode Unique]]]]].
  assert (Vector : forall xs,
    (forall x, In x xs -> exists a, encode_type extended a = pi x) ->
    exists values, Forall2 (fun x a => encode_type extended a = pi x) xs values).
  { induction xs as [|x xs IH]; intros Available.
    - exists []. constructor.
    - destruct (Available x ltac:(now left)) as [a A].
      destruct (IH ltac:(intros y Y; apply Available; now right)) as [rest R].
      exists (a :: rest). now constructor. }
  destruct (Vector slots Decode) as [values Corresponds].
  exists extended, values. split; [exact ExtInject|].
  split; [exact ExtRep|]. split; [exact Target|]. split; [exact Corresponds|].
  intros x a b A B. apply Unique.
  assert (Lookup : forall xs ys,
    Forall2 (fun z t => encode_type extended t = pi z) xs ys ->
    forall z t, In (z, t) (combine xs ys) -> encode_type extended t = pi z).
  { intros xs ys Relation. induction Relation; intros z t Member; simpl in Member.
    - contradiction.
    - destruct Member as [Equal|Member].
      + inversion Equal; subst. exact H.
      + now apply IHRelation. }
  rewrite (Lookup slots values Corresponds x a A).
  symmetry. now apply (Lookup slots values Corresponds x b B).
Qed.
