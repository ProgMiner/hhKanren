Require Import tests.RuleInstantiationSemantics.
From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas.
Require Rule.RuleFormulas Rule.RuleInstantiation.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.

(** * Клиентские проверки открытия связанных имён и телескопа

    Здесь слой [RuleInstantiation] применяется к конкретным формулам:
    единичное открытие и телескоп вычисляются на примерах, открытие
    корректных формул корректными runtime-термами сохраняет корректность,
    а отчёт об аксиомах подтверждает, что все утверждения построены без
    аксиом. *)

(** Единичное открытие корректной цели корректным runtime-термом сохраняет
    корректность: подставляемая константа корректна при любых границах. *)
Example opened_goal_stays_wf : forall (t : runtime_term),
  PureFormulas.runtime_wf 0 0 t ->
  RF.goal_wf 0 0 (RI.open_goal (B := Empty_set) t (RF.GExists (RF.GEq (BVar None) (Cst 0)))).
Proof.
  intros t RW. exact (RI.open_goal_wf Empty_set t
    (RF.GExists (RF.GEq (BVar None) (Cst 0))) 0 0 RW (conj I I)).
Qed.

(** Телескоп из двух свежих переменных открывает оба слоя цели; результат
    вычисляется до термов без связанных имён и остаётся корректным при
    границе, покрывающей оба образа. *)
Example opened_telescope_stays_wf :
  RF.goal_wf 1 0
    (RI.open_telescope_goal (B := Empty_set) (Cst 0) [LVar (0, 0); Cst 7] 2
       (RF.GEq (BVar None) (BVar (Some None)))).
Proof.
  apply RI.open_telescope_goal_wf.
  - reflexivity.
  - exact (RI.runtime_wf_cst 1 0 0).
  - constructor; [|constructor; [|constructor]].
    + unfold PureFormulas.runtime_wf, proof_term; simpl; split.
      * intros j [E|[]]; subst; auto.
      * simpl; auto.
    + unfold PureFormulas.runtime_wf, proof_term; simpl; split; [intros j []|exact I].
  - split; exact I.
Qed.

(** Проверка вычисления телескопа на конкретных термах: первый элемент
    замещает внешний слой, второй — глубинный, константы сохраняются. *)
Example telescope_computes :
  RI.open_telescope_goal (B := nat) (Cst 0) [Cst 1; Cst 2] 2
    (RF.GEq (BVar None) (Con (BVar (Some None)) (Cst 3))) =
  RF.GEq (Cst 1) (Con (Cst 2) (Cst 3)).
Proof.
  cbn [RI.open_telescope_goal tl hd RI.open_goal RI.rename_open_goal
    RI.rename_open_term].
  now rewrite RI.rename_open_term_lift_runtime.
Qed.

(** Отчёт об аксиомах: все утверждения слоя [RuleInstantiation] построены
    без аксиом и без функциональной экстенсиональности. *)
Print Assumptions RI.rename_open_wf.
Print Assumptions RI.rename_open_term_lift_runtime.
Print Assumptions RI.open_goal_wf.
Print Assumptions RI.open_clause_wf.
Print Assumptions RI.open_telescope_goal_wf.
Print Assumptions RI.open_telescope_clause_wf.
Print Assumptions RuleInstantiationSemantics.rename_open_semantics.
Print Assumptions RuleInstantiationSemantics.open_goal_semantics.
Print Assumptions RuleInstantiationSemantics.open_clause_semantics.
Print Assumptions RuleInstantiationSemantics.open_telescope_goal_semantics.
Print Assumptions RuleInstantiationSemantics.open_telescope_clause_semantics.
