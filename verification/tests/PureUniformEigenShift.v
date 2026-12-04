From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.Uniform.PureUniformTransport.

(** * Альтернативный сдвиг только eigen-переменных *)

(** При расширении числовой границы переименовываются только eigen-переменные
    уровней выше исходного. Переменные старых уровней сохраняются независимо от
    величины идентификатора, в том числе внутри неограниченных образов решения. *)
Definition lifting_eigen_shift (n m level : nat) (x : variable) : variable :=
  if Nat.leb (snd x) level then x else (fst x + (m - n), snd x).

(** Переименование инъективно: оно сохраняет уровень и на каждом уровне
    является либо тождеством, либо прибавлением одной и той же константы. *)
Lemma lifting_eigen_shift_injective : forall n m level x y,
    lifting_eigen_shift n m level x = lifting_eigen_shift n m level y ->
    x = y.
Proof.
  intros n m level [i j] [k h] E.
  unfold lifting_eigen_shift in E; simpl in E.
  destruct (Nat.leb j level) eqn:J; destruct (Nat.leb h level) eqn:H;
    inversion E; subst; try reflexivity;
    apply Nat.leb_le in J || apply Nat.leb_gt in J;
    apply Nat.leb_le in H || apply Nat.leb_gt in H; f_equal; lia.
Qed.

(** Имена исходной области неподвижны без условия на идентификатор. *)
Lemma lifting_eigen_shift_old : forall n m level x,
    snd x <= level -> lifting_eigen_shift n m level x = x.
Proof.
  intros n m level x L. unfold lifting_eigen_shift.
  rewrite (proj2 (Nat.leb_le _ _) L). reflexivity.
Qed.

(** На любой глубине свежий параметр правила всеобщности переходит в
    соответствующий параметр увеличенной границы, сохраняя уровень. *)
Lemma lifting_eigen_shift_fresh : forall n m level depth,
    n <= m ->
    lifting_eigen_shift n m level (n + depth, S (level + depth)) =
      (m + depth, S (level + depth)).
Proof.
  intros n m level depth Bound. unfold lifting_eigen_shift; cbn [fst snd].
  assert (E : Nat.leb (S (level + depth)) level = false)
    by (apply Nat.leb_gt; lia).
  rewrite E. f_equal; lia.
Qed.

(** Терм исходной области видимости неподвижен при сдвиге, даже если его
    идентификаторы никак не ограничены. *)
Lemma lifting_rename_scoped_old : forall t n m level,
    scoped_term level t ->
    rename_eigen_term (lifting_eigen_shift n m level) t = t.
Proof.
  unfold rename_eigen_term.
  induction t as [x|x|x|c|a IH b IH']; intros n m level S;
    simpl in *; try reflexivity.
  - rewrite lifting_eigen_shift_old; [reflexivity|exact S].
  - destruct S as [A B]. now rewrite (IH n m level A), (IH' n m level B).
Qed.

(** Любой допустимый свидетель на данной глубине остаётся допустимым после
    переименования; логические переменные не сдвигаются, уровни сохраняются. *)
Lemma lifting_rename_proof_term : forall t n m level depth,
    n <= m -> runtime_term_wf (n + depth) (level + depth) t ->
    runtime_term_wf (m + depth) (level + depth)
      (rename_eigen_term (lifting_eigen_shift n m level) t).
Proof.
  induction t as [x|[i j]|x|c|a IH b IH'];
    intros n m level depth Bound [Ids Scoped]; simpl in *.
  - split.
    + unfold ids_below in *. simpl in *. intros k [<-|[]].
      specialize (Ids (fst x) (or_introl eq_refl)). lia.
    + exact Scoped.
  - unfold ids_below in Ids. simpl in Ids.
    specialize (Ids i (or_introl eq_refl)).
    unfold lifting_eigen_shift; cbn [fst snd].
    destruct (Nat.leb j level); split; simpl; try exact Scoped;
      unfold ids_below; simpl; intros k [<-|[]]; lia.
  - destruct x.
  - split; [unfold ids_below; simpl; intuition|exact Scoped].
  - apply ids_below_pair in Ids as [A B]. destruct Scoped as [C D].
    destruct (IH n m level depth Bound (conj A C)) as [A' C'].
    destruct (IH' n m level depth Bound (conj B D)) as [B' D'].
    split; simpl; auto. apply ids_below_pair; auto.
Qed.
