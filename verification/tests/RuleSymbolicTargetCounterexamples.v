From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Substitution.Substitution Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformObservations
  Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparationSymbolicInterface
  tests.RuleBoundCounterexample
  Rule.Reduction.Symbolic.RuleReductionSymbolicTarget.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module SI := RulePreparationSymbolicInterface.
Module RF := RuleFormulas.
Module RT := RuleTranslation.

(** Чистый перевод правила может быть выводим даже при отказе начального
    matcher. Поэтому полное извлечение символического конструктора с
    обязательным успешным [symbolic_prepare] требует отдельного условия
    допуска matching, а не следует из одного [uniform]. *)
Lemma symbolic_uniform_does_not_imply_matching :
  uniform 0 0 [] Empty_set closed_environment
    (RT.translate_goal
      (RF.GRule RF.GTrue 0 RF.GFalse (RF.DAtom 0 (Cst 0)) RF.GTrue)) /\
  ~ symbolic_root_matchable 0 0 (fun x => LVar x) closed_environment
      RF.GTrue 0 RF.GFalse (RF.DAtom 0 (Cst 0)).
Proof.
  split.
  - simpl. apply U_and; [apply U_true|]. apply U_implies. apply U_true.
  - intros [vs [a' [d' [sigma Prep]]]]. discriminate Prep.
Qed.

(** Допустимая подстановка, у которой старый образ ссылается на новое имя,
    а само новое имя отображается в константу. *)
Definition symbolic_interference (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then LVar (100, 0)
  else if variable_eq_dec x (100, 0) then Cst 7
  else LVar x.

(** Уровни соблюдаются, несмотря на выход старого образа за границу один. *)
Lemma symbolic_interference_scoped : scoped_instance symbolic_interference.
Proof.
  intros x. unfold symbolic_interference.
  destruct (variable_eq_dec x (0, 0)) as [E|E]; [subst; simpl; lia|].
  destruct (variable_eq_dec x (100, 0)) as [F|F]; [subst; simpl; auto|].
  simpl; lia.
Qed.

(** Исходная факторизация примера выполнена; её выполнение не означает,
    что образ старого имени ограничен прежней границей. Последний образ
    буквально совпадает с образом из [RuleBoundCounterexample]. *)
Lemma symbolic_interference_factor_and_unbounded :
  SI.symbolic_factor 1 symbolic_interference symbolic_interference
    (fun x => LVar x) /\
  symbolic_interference (0, 0) = boundary_solution (0, 0) /\
  ~ ids_below 1 (symbolic_interference (0, 0)).
Proof.
  split.
  - intros x _. apply instance_identity.
  - split; [reflexivity|].
    unfold symbolic_interference, ids_below. simpl. intros H.
    specialize (H 100 (or_introl eq_refl)). lia.
Qed.

(** Само построение сохраняет старый образ, но повторное применение новой
    целевой подстановки изменяет его. Поэтому однократный перенос исходного
    синтаксиса нельзя заменить повторной нормализацией без отдельной теоремы. *)
Lemma symbolic_extended_target_not_idempotent :
  let t := symbolic_extended_target 1 symbolic_interference
    symbolic_interference (fun x => LVar x) in
  t (0, 0) = LVar (100, 0) /\
  instance t (t (0, 0)) = Cst 7.
Proof. vm_compute. auto. Qed.

(** Цель, непосредственно использующая имя за старой границей, может
    зависеть от того, как именно на нём задана целевая подстановка. *)
Definition symbolic_fresh_goal : PureFormulas.goal Empty_set :=
  PureFormulas.GEq (LVar (100, 0)) (Cst 7).

(** На старых именах эта подстановка тождественна, на одном новом —
    константна. *)
Definition symbolic_fresh_target (x : variable) : runtime_term :=
  if variable_eq_dec x (100, 0) then Cst 7 else LVar x.

(** Исходное условие факторизации и scopedness выполняются. *)
Lemma symbolic_fresh_target_conditions :
  scoped_instance symbolic_fresh_target /\
  SI.symbolic_factor 1 symbolic_fresh_target
    (fun x => LVar x) (fun x => LVar x).
Proof.
  split.
  - intros x. unfold symbolic_fresh_target.
    destruct (variable_eq_dec x (100, 0)); simpl; auto; lia.
  - intros x X. simpl. unfold symbolic_fresh_target.
    destruct (variable_eq_dec x (100, 0)) as [E|E].
    + subst x. simpl in X. lia.
    + reflexivity.
Qed.

(** Для прежней цели равенство выводимо, но после предложенной замены
    оно становится равенством свободной переменной и константы. Следовательно,
    сохранение произвольной уже нормализованной цели без условия поддержки
    действительно неверно; это не контрпример полноте поиска. *)
Lemma symbolic_fresh_target_goal_changes :
  uniform 101 0 [] Empty_set closed_environment
    (solution_goal symbolic_fresh_target symbolic_fresh_goal) /\
  ~ uniform 101 0 [] Empty_set closed_environment
    (solution_goal
      (symbolic_extended_target 1 symbolic_fresh_target
        (fun x => LVar x) (fun x => LVar x)) symbolic_fresh_goal).
Proof.
  split.
  - apply U_eq. reflexivity.
  - intro U.
    pose proof (uniform_equality_observation _ _ _ _ _ _ U) as E.
    discriminate E.
Qed.

Print Assumptions symbolic_extended_target_scoped.
Print Assumptions symbolic_extended_target_factor_bound.
Print Assumptions symbolic_extended_target_old_model.
Print Assumptions symbolic_extended_target_query_model.
Print Assumptions symbolic_extended_target_uniform.
Print Assumptions symbolic_extended_target_bounded_uniform.
Print Assumptions symbolic_extended_target_is_residual.
Print Assumptions symbolic_actual_answer_extension.
Print Assumptions symbolic_nested_bounded_transport.
Print Assumptions symbolic_pure_continuation_absorb.
Print Assumptions symbolic_uniform_does_not_imply_matching.
Print Assumptions symbolic_actual_answer_support.
Print Assumptions symbolic_actual_nested_support.
Print Assumptions symbolic_resume_exact.
Print Assumptions symbolic_interference_scoped.
Print Assumptions symbolic_interference_factor_and_unbounded.
Print Assumptions symbolic_extended_target_not_idempotent.
Print Assumptions symbolic_fresh_target_conditions.
Print Assumptions symbolic_fresh_target_goal_changes.
