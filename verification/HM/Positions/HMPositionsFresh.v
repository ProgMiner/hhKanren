From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution Store
  Substitution.SubstitutionNormal
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU.
Require Import Substitution.SubstitutionCanonical.

(** * Свежесть типового слота на символическом пути

    Теперь проследим форму индексированных позиций: они несут цель или
    выбранную клаузу, границу ID, уровень, канонический вход [alpha]
    и целевую подстановку [rho]. Прежде чем разбирать [let], выделим
    свойство шага [exists]: новый слот не встречается в старых образах
    [alpha] и остаётся свободным при расширении окружения.
    Это утверждение до выбора ответа; оно не описывает образы слота
    в целевой оценке или в нормальной подстановке состояния ответа. *)

(** Граница выделения запрещает идентификатор новой ячейки в любых старых
    образах и фиксирует все пары с этим идентификатором на всех уровнях. *)
Lemma hm_canonical_exists_fresh : forall old level alpha,
    symbolic_canonical_shape old alpha ->
    alpha (old, level) = LVar (old, level) /\
    (forall x, fst x < old -> ~ In old (term_ids (alpha x))) /\
    (forall k, alpha (old, k) = LVar (old, k)).
Proof.
  intros old level alpha [_ [Below [Fresh _]]]. repeat split.
  - apply Fresh. simpl. lia.
  - intros x X I. pose proof (Below x X old I). lia.
  - intros k. apply Fresh. simpl. lia.
Qed.

(** Сразу после синтаксического введения существования та же подстановка
    по-прежнему канонична на увеличенной границе, а новый элемент
    расширенного окружения раскрывается в незанятую логическую ячейку. *)
Lemma hm_canonical_exists_environment :
    forall B (env : environment B) old level alpha,
    symbolic_canonical_shape old alpha ->
    symbolic_canonical_shape (S old) alpha /\
    solution_environment alpha
      (extend_environment (LVar (old, level)) env) None = LVar (old, level) /\
    (forall b, solution_environment alpha
      (extend_environment (LVar (old, level)) env) (Some b) =
      solution_environment alpha env b).
Proof.
  intros B env old level alpha H. split.
  - apply (symbolic_canonical_shape_bound_mono old (S old) alpha); auto.
  - split.
    + cbn [solution_environment extend_environment subst_logical].
      exact (proj1 (hm_canonical_exists_fresh old level alpha H)).
    + intros b. reflexivity.
Qed.

(** Если вход получен нормализацией ограниченного scoped-хранилища, те же
    свойства следуют из него без гипотезы о результате типизации RHS. *)
Lemma hm_store_exists_fresh : forall old st (N : store_normalizes st) level,
    store_below old st -> scoped_store st ->
    normal_substitution st N (old, level) = LVar (old, level) /\
    (forall x, fst x < old ->
      ~ In old (term_ids (normal_substitution st N x))).
Proof.
  intros old st N level B S.
  pose proof (symbolic_canonical_shape_from_store old st N B S) as C.
  destruct (hm_canonical_exists_fresh old level _ C) as [F [I _]].
  auto.
Qed.
