From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RSD := RuleSearchSchedulingStepDeterminism.

Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge tests.RuleAnswerDecompositionExamples.
(** ** 7. Ответ без потока: точная роль гипотезы [executes]

    Существование потока исполнения не следует из [emits] безусловно.
    Контрпример использует застрявший узел подготовки с циклическим
    хранилищем из [Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition]: сумма истинного листа с
    ним выдаёт ответ первым шагом (правило суммы передаёт метку передней
    ветви), но после этого шага исполнение обязано продолжать застрявший
    узел — и потока нет. *)

(** Существует дерево с конечной выдачей ответа, для которого не существует
    ни одного потока, удовлетворяющего отношению исполнения. *)
Theorem emits_without_stream :
  exists (t : RS.search_tree) (out : state),
    emits t out /\
    ~ (exists tr : @stream RS.label, RS.executes (RS.RRunning t) tr).
Proof.
  exists (RS.RSum witness_true_leaf blocked_tree), witness_state. split.
  - (* ответ выдаётся первым шагом суммы *)
    eapply Emits_answer. eapply RS.Step_sum_stop. apply RS.Step_true.
  - (* потока нет: иначе застрявший достижимый узел обязан был бы шагнуть *)
    intros [tr Ex].
    assert (Reach : RS.tree_reaches (RS.RSum witness_true_leaf blocked_tree)
        blocked_tree).
    { eapply RS.Reaches_step.
      - eapply RS.Step_sum_stop. apply RS.Step_true.
      - apply RS.Reaches_refl. }
    destruct (executes_future_live (RS.RSum witness_true_leaf blocked_tree) tr Ex
      blocked_tree Reach) as [lab [next Stp]].
    exact (blocked_no_step lab next Stp).
Qed.

