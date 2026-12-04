From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Import Substitution.SubstitutionCanonical.

(** * Точная арифметика рамки свежих идентификаторов

    Леммы ниже не утверждают, что фактический ответ запроса обладает этой
    рамкой. Для него необходимо отдельное сохранение отсутствия выделенного
    диапазона во всех образах старых имён. *)

(** Принадлежность выделенному списку задаёт диапазон ID и ровно один уровень. *)
Lemma hm_symbolic_fresh_shape : forall old level count x,
    In x (variable_block old level count) <->
    old <= fst x < old + count /\ snd x = level.
Proof.
  intros old level count [id lev]. unfold variable_block. split.
  - intros H. apply in_map_iff in H as [i [E I]].
    inversion E; subst. apply in_seq in I. simpl. lia.
  - intros [I E]. simpl in *. subst lev.
    apply in_map_iff. exists (id - old). split.
    + f_equal. lia.
    + apply in_seq. lia.
Qed.

(** Вторая часть рамки запрещает только логические пары выделенного уровня;
    она не запрещает одноимённые eigen-имена или другие уровни. *)
Lemma hm_guided_frame_iff : forall old count level mu,
    guided_fresh_frame old count level mu <->
    (forall x, In x (variable_block old level count) -> mu x = LVar x) /\
    (forall x v, fst x < old ->
      old <= fst v < old + count -> snd v = level -> ~ occurs v (mu x)).
Proof.
  unfold guided_fresh_frame. intros. split; intros [A B]; split; auto.
  - intros x v X I L. apply B; auto.
    apply hm_symbolic_fresh_shape. auto.
  - intros x v X I. apply hm_symbolic_fresh_shape in I.
    eapply B; intuition eauto.
Qed.

(** Каноничность уже относительно старой границы достаточна для рамки.
    Это сильное достаточное условие; каноничность относительно более
    поздней границы сама по себе не даёт указанного результата. *)
Lemma hm_guided_frame_from_old_canonical : forall old count level mu,
    symbolic_canonical_shape old mu -> guided_fresh_frame old count level mu.
Proof.
  intros old count level mu [S [Old [Fresh Idem]]].
  split.
  - intros x X. apply hm_symbolic_fresh_shape in X.
    apply Fresh. lia.
  - intros x v X V O.
    apply hm_symbolic_fresh_shape in V.
    pose proof (Old x X (fst v) (occurs_id_in_term_ids _ _ O)). lia.
Qed.
