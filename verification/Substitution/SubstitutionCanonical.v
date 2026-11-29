From Stdlib Require Import Arith Lia.
Require Import Terms Store Substitution.SubstitutionNormal.

(** * Каноническая подстановка на границе идентификаторов

    Иногда нужно охарактеризовать результат нормализации без обращения
    к состоянию поиска. Для этого зададим каноническую форму самой
    синтаксической подстановки относительно границы идентификаторов.
    Нормальная подстановка ограниченного и допустимого по уровням
    хранилища имеет такую форму. *)

(** Каноническая подстановка допустима по уровням; образы имён ниже
    [old] сами используют только идентификаторы ниже [old]. Остальные
    имена фиксируются при любом уровне. Повторное применение подстановки
    не меняет её образы. *)
Definition symbolic_canonical_shape (old : nat)
    (alpha : variable -> runtime_term) : Prop :=
  scoped_instance alpha /\
  (forall x, fst x < old -> ids_below old (alpha x)) /\
  (forall x, old <= fst x -> alpha x = LVar x) /\
  (forall x, instance alpha (alpha x) = alpha x).

(** Поглощение канонической подстановки зависит только от совпадения модели
    на старых именах. Образы самой модели ограничивать не требуется. *)
Lemma symbolic_canonical_absorbs_same_below : forall bound alpha rho model,
  symbolic_canonical_shape bound alpha ->
  instance_absorbs rho alpha ->
  same_below bound model rho ->
  instance_absorbs model alpha.
Proof.
  intros bound alpha rho model [_ [Images [Fresh _]]] Abs Same x.
  destruct (lt_dec (fst x) bound) as [Old|New].
  - rewrite (instance_same_below bound model rho (alpha x)).
    + rewrite (Same x Old). apply Abs.
    + now apply Images.
    + exact Same.
  - rewrite Fresh by lia. reflexivity.
Qed.

(** Тождественная подстановка на логических именах. *)
Definition symbolic_identity (x : variable) : runtime_term := LVar x.

(** Тождественная подстановка соблюдает уровни. *)
Lemma symbolic_identity_scoped : scoped_instance symbolic_identity.
Proof. intros x. unfold symbolic_identity. simpl. lia. Qed.

(** Тождественная подстановка канонична при любой границе. *)
Lemma symbolic_identity_canonical_shape :
  forall old, symbolic_canonical_shape old symbolic_identity.
Proof.
  intros old. unfold symbolic_canonical_shape.
  split; [apply symbolic_identity_scoped|]. split.
  - intros x X. unfold symbolic_identity, ids_below. simpl.
    intros i [<-|[]]. exact X.
  - split; reflexivity.
Qed.

(** Увеличение границы сохраняет каноническую форму: на новых старых именах
    исходная подстановка тождественна, а прежние образы остаются в границе. *)
Lemma symbolic_canonical_shape_bound_mono :
  forall old new alpha,
    old <= new -> symbolic_canonical_shape old alpha ->
    symbolic_canonical_shape new alpha.
Proof.
  intros old new alpha Bound [Scope [Support [Fresh Idem]]].
  unfold symbolic_canonical_shape.
  split; [exact Scope|]. split.
  - intros x X.
    destruct (Nat.lt_ge_cases (fst x) old) as [Old|New].
    + eapply ids_below_mono; [exact Bound|now apply Support].
    + rewrite Fresh by exact New.
      unfold ids_below. simpl. intros i [<-|[]]. exact X.
  - split.
    + intros x X. apply Fresh. lia.
    + exact Idem.
Qed.

(** Если входное хранилище ограничено [old], его каноническая подстановка
    фиксирует всякое имя с идентификатором от [old], независимо от уровня. *)
Lemma symbolic_canonical_fixes_fresh :
  forall old st (S : store_normalizes st) x,
    store_below old st -> old <= fst x ->
    normal_substitution st S x = LVar x.
Proof.
  intros old st S x Below X.
  apply (normal_substitution_free st (normal_substitution st S)
    (normal_substitution_correct st S)).
  eapply lookup_above_bound; eauto.
Qed.

(** Нормальная форма каждого старого имени по ограниченному хранилищу
    содержит только старые идентификаторы; это свойство хранилища, а не
    ограничение произвольных образов целевого решения. *)
Lemma symbolic_canonical_old_support :
  forall old st (S : store_normalizes st) x,
    store_below old st -> fst x < old ->
    ids_below old (normal_substitution st S x).
Proof.
  intros old st S x Below X.
  eapply normal_ids_below.
  - apply normal_substitution_correct.
  - exact Below.
  - unfold ids_below. simpl. intros i [<-|[]]. exact X.
Qed.

(** Все эти свойства следуют из нормализации корректного ограниченного
    хранилища; равенство доказательств нормализуемости не используется. *)
Lemma symbolic_canonical_shape_from_store :
  forall old st (S : store_normalizes st),
    store_below old st -> scoped_store st ->
    symbolic_canonical_shape old (normal_substitution st S).
Proof.
  intros old st S Below Scope.
  unfold symbolic_canonical_shape. repeat split.
  - now apply normal_substitution_scoped.
  - intros x X. eapply symbolic_canonical_old_support; eauto.
  - intros x X. eapply symbolic_canonical_fixes_fresh; eauto.
  - intros x.
    pose proof (normal_instance st (LVar x) (normal_substitution st S x)
      (normal_substitution st S) (normal_substitution_correct st S x)
      (normal_substitution_is_model st S)) as E.
    simpl in E. symmetry. exact E.
Qed.
