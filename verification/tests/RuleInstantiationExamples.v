Require Import tests.RuleInstantiationSemantics.
From Stdlib Require Import List Lia Setoid.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas.
Require Rule.RuleFormulas Rule.RuleTranslation.

Module RF := RuleFormulas.
Module RT := RuleTranslation.

Require Import Rule.RuleInstantiation.

(** ** Примеры открытия *)

(** Открытие внешнего связанного имени под внутренним квантором не захватывает
    внутреннее имя: в теле внутреннего квантора открываемое имя лежит на
    глубине один, поэтому заменяется только оно, а связанное имя внутреннего
    квантора сохраняется. *)
Example open_goal_avoids_capture : forall t0 : runtime_term,
  open_goal (B := nat) t0 (RF.GExists (RF.GEq (BVar None) (BVar (Some None)))) =
  RF.GExists (RF.GEq (BVar None) (lift_runtime t0)).
Proof. reflexivity. Qed.

(** Открытие внешнего слоя вокруг вложенного [GRule]: имя на глубине [n]
    внутри посылки и заключения заменяется вставленным термом, а собственное
    связанное имя [GRule] (внешний слой телескопа) и запрос с продолжением
    сохраняются. *)
Example open_goal_nested_rule : forall t0 : runtime_term,
  open_goal (B := nat) t0
    (RF.GRule RF.GTrue 1
       (RF.GEq (BVar (Some None)) (BVar None))
       (RF.DAtom 5 (BVar (Some None)))
       RF.GTrue) =
  RF.GRule RF.GTrue 1
    (RF.GEq (lift_runtime t0) (BVar None))
    (RF.DAtom 5 (lift_runtime t0))
    RF.GTrue.
Proof. reflexivity. Qed.

(** Телескоп из двух свежих переменных открывает оба слоя в порядке
    внешнего слоя первым: [None] получает голову списка, [Some None] — хвост. *)
Example open_telescope_two_layers : forall t0 t1 : runtime_term,
  open_layers RF.goal (@open_goal) (B := nat) (Cst 0) [t0; t1] 2
    (RF.GEq (BVar None) (BVar (Some None))) =
  RF.GEq (lift_runtime t0) (lift_runtime t1).
Proof.
  intros t0 t1.
  change (RF.GEq (B := nat) (rename_open_term (fun b => b) t1 (lift_runtime t0))
    (lift_runtime t1) = RF.GEq (lift_runtime t0) (lift_runtime t1)).
  now rewrite rename_open_term_lift_runtime.
Qed.

(** Телескопическое открытие вокруг внутреннего квантора не захватывает его
    имя: квантор внутри посылки [GRule] добавляет новый внешний слой, под
    которым связанное имя [GRule] оказывается на глубине один и заменяется,
    а имя внутреннего квантора сохраняется. *)
Example open_telescope_avoids_capture : forall t0 : runtime_term,
  open_layers RF.goal (@open_goal) (B := nat) (Cst 0) [t0] 1
    (RF.GExists (RF.GEq (BVar None) (BVar (Some None)))) =
  RF.GExists (RF.GEq (BVar None) (lift_runtime t0)).
Proof. reflexivity. Qed.

(** Отчёт об аксиомах: все основные утверждения модуля построены без
    аксиом и без функциональной экстенсиональности. *)
Print Assumptions rename_open_wf.
Print Assumptions open_telescope_goal_wf.
Print Assumptions open_telescope_clause_wf.
Print Assumptions rename_open_semantics.
Print Assumptions open_goal_semantics.
Print Assumptions open_clause_semantics.
Print Assumptions open_telescope_goal_semantics.
Print Assumptions open_telescope_clause_semantics.
