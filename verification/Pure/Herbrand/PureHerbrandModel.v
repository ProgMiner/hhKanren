From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics
  Pure.Uniform.PureUniform.
Require Export Pure.Uniform.PureUniformRenaming
  Pure.Herbrand.PureHerbrandWorlds.

(** * Модель Крипке из равномерных выводов

    На построенных мирах определим интерпретацию атомов через выводимость.
    Проверка монотонности нетривиальна: при расширении мира могут измениться
    обе границы, поэтому используется перенос вывода с переименованием.

    Атом истинен, если имеется конечный равномерный вывод из контекста мира.
    Определение имеет смысл и вне области, как требует [kripke_model]. *)
Definition herbrand_predicate (p : nat) (t : herbrand_term)
    (w : herbrand_world) : Prop :=
  uniform (hw_bound w) (hw_level w) (hw_context w) Empty_set
    closed_environment (GAtom p (herbrand_runtime t)).

(** Вложение терма Эрбрана не содержит связанных переменных и не меняется
    при раскрытии пустого окружения. *)
Lemma herbrand_runtime_instantiate : forall t e,
    instantiate e (herbrand_runtime t) = herbrand_runtime t.
Proof.
  induction t; intros e; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Аргумент атома, выводимого из корректного контекста мира, принадлежит
    области, хотя определение предиката применяется к любому терму. *)
Lemma herbrand_predicate_domain : forall p t w,
    herbrand_predicate p t w -> herbrand_domain w t.
Proof.
  intros p t w H.
  pose proof (uniform_atomic_target_wf _ _ _ _ _ _ H
    (hw_context_wf w)) as T.
  simpl in T. rewrite herbrand_runtime_instantiate in T. exact T.
Qed.

(** Вне области предикат ложен, поэтому монотонность в этом случае
    выполняется независимо от свойств будущего мира. *)
Lemma herbrand_predicate_outside : forall p t w,
    ~ herbrand_domain w t -> ~ herbrand_predicate p t w.
Proof.
  intros p t w Outside H. apply Outside.
  exact (herbrand_predicate_domain p t w H).
Qed.

(** Атомарный вывод переносится в будущее по взаимному инварианту с глубиной
    ноль: старые корректные замыкания и аргумент атома неподвижны при сдвиге.
    Допустимость аргумента следует из [herbrand_predicate_domain], даже если
    предикат изначально рассматривается на произвольном терме. *)
Lemma herbrand_predicate_future : forall p t w v,
    herbrand_future w v -> herbrand_predicate p t w ->
    herbrand_predicate p t v.
Proof.
  intros p t w v [N [L Inc]] Der.
  pose proof (herbrand_predicate_domain p t w Der) as T.
  pose proof (proj1 uniform_shift_mutual _ _ _ _ _ _ Der
    (hw_bound w) (hw_bound v) (hw_level w) (hw_level v) 0
    (hw_context v) closed_environment) as H.
  simpl in H. rewrite !Nat.add_0_r in H.
  specialize (H eq_refl eq_refl N L (hw_context_wf w)).
  assert (E : environment_wf (hw_bound w) (hw_level w) closed_environment)
    by (intros []).
  specialize (H E (herbrand_runtime_formula_wf _ _ _ T) (hw_context_wf v)).
  assert (R : rename_context_rel
      (rename_shift_variable (hw_bound w) (hw_bound v)
        (hw_level w) (hw_level v)) (hw_context w) (hw_context v)).
  { intros c Ic. exists c; split; [apply Inc; exact Ic|].
    apply rename_shift_old_closure.
    pose proof (hw_context_wf w) as W.
    apply Forall_forall with (x := c) in W; assumption. }
  specialize (H R ltac:(intros [])).
  simpl in H.
  rewrite (rename_shift_old_runtime _ _ _ _ _ T) in H.
  exact H.
Qed.

(** Все поля структуры Крипке заданы без дополнительных предположений. *)
Definition herbrand_model : kripke_model.
Proof.
  refine {| world := herbrand_world; future := herbrand_future;
            future_refl := herbrand_future_refl;
            future_trans := herbrand_future_trans;
            individual := herbrand_term; domain := herbrand_domain;
            domain_future := herbrand_domain_future;
            constant := HConst; pair := HPair;
            constant_in_domain := herbrand_constant_in;
            pair_in_domain := herbrand_pair_in;
            predicate := herbrand_predicate;
            predicate_future := herbrand_predicate_future |}.
  intro w; exists (HConst 0); apply herbrand_constant_in.
Defined.
