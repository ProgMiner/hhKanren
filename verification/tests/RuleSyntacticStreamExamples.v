From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge.

Module RF := RuleFormulas.
Module RS := RuleSearch.

Require Import tests.RuleAnswerDecompositionExamples.

(** Положительная проверка: сборка действительно работает. Сумма двух
    листов истины выдаёт ответ по доказанному правилу
    [emits_sum_back_ready]. *)
Theorem composition_example_succeeds :
  emits (RS.RSum witness_true_leaf witness_true_leaf) witness_state.
Proof.
  eapply emits_sum_back_ready.
  - apply witness_true_future_ready.
  - apply witness_true_emits.
Qed.

(** ** 8. Конкретные потоки: пустой префикс, [RTick]-префикс, второй ответ

    Примеры проверяют, что мост применим к реально построенным потокам и
    что [in_stream] корректно проходит через [RTick] и через другой ответ,
    стоящий до целевого. *)

(** Поток листа истины: один ответ и остановка. *)
Definition witness_true_stream : @stream RS.label :=
  Cons (RS.RAnswer witness_state) Nil.

(** Исполнение листа истины: ответ и остановка. *)
Lemma executes_witness_true_stream :
  RS.executes (RS.RRunning witness_true_leaf) witness_true_stream.
Proof.
  unfold witness_true_stream, witness_true_leaf.
  eapply RS.Executes_step.
  - apply RS.Step_true.
  - apply RS.Executes_stop.
Qed.

(** В этом потоке нет ничего, кроме единственного ответа: у листа истины
    нет другого шага. *)
Lemma witness_true_emits_unique : forall (out : state),
  emits witness_true_leaf out -> out = witness_state.
Proof.
  intros out E. apply emits_iff_reaches in E.
  destruct E as [u [next [R Stp]]].
  pose proof (witness_true_reaches_self u R) as Eu. subst u.
  unfold witness_true_leaf in Stp. inversion Stp. reflexivity.
Qed.

(** Значит, принадлежность ответа этому потоку равносильна равенству
    состояния ответа исходному. *)
Corollary witness_true_stream_iff : forall (out : state),
  in_stream (RS.RAnswer out) witness_true_stream <-> out = witness_state.
Proof.
  intros out. split.
  - intros IN.
    exact (witness_true_emits_unique out
      (in_stream_answer_emits out witness_true_stream witness_true_leaf IN
        executes_witness_true_stream)).
  - intros E. subst out. apply inHead.
Qed.

(** Поток листа конъюнкции: два внутренних такта и затем ответ. *)
Definition witness_pair_stream : @stream RS.label :=
  Cons RS.RTick (Cons RS.RTick (Cons (RS.RAnswer witness_state) Nil)).

(** Исполнение листа конъюнкции: два [RTick] и затем ответ. *)
Lemma executes_witness_pair_stream :
  RS.executes (RS.RRunning witness_pair_leaf) witness_pair_stream.
Proof.
  unfold witness_pair_stream, witness_pair_leaf.
  eapply RS.Executes_step.
  - apply RS.Step_and.
  - eapply RS.Executes_step.
    + eapply RS.Step_product_answer_stop. apply RS.Step_true.
    + eapply RS.Executes_step.
      * apply RS.Step_true.
      * apply RS.Executes_stop.
Qed.

(** Ответ стоит после двух [RTick]; мост его находит. *)
Corollary witness_pair_answer_in_stream :
  in_stream (RS.RAnswer witness_state) witness_pair_stream.
Proof.
  eapply emits_in_stream.
  - apply witness_pair_emits.
  - apply executes_witness_pair_stream.
Qed.

(** Поток суммы двух листов истины в разных состояниях: сначала ответ
    левой ветви, затем ответ правой. *)
Definition second_state : state :=
  {| store := StoreImpl.empty; next_id := 3 |}.

(** Лист истины во втором состоянии (для второго ответа в потоке). *)
Definition witness_true_leaf_second : RS.search_tree :=
  RS.RLeaf (B := Empty_set) [] closed_environment 0 RF.GTrue second_state.

(** Поток из двух разных ответов подряд. *)
Definition witness_two_answer_stream : @stream RS.label :=
  Cons (RS.RAnswer witness_state) (Cons (RS.RAnswer second_state) Nil).

(** Исполнение суммы двух листов истины: сначала ответ левой ветви,
    затем ответ правой. *)
Lemma executes_witness_two_answer_stream :
  RS.executes (RS.RRunning (RS.RSum witness_true_leaf
    witness_true_leaf_second)) witness_two_answer_stream.
Proof.
  unfold witness_two_answer_stream, witness_true_leaf,
    witness_true_leaf_second.
  eapply RS.Executes_step.
  - eapply RS.Step_sum_stop. apply RS.Step_true.
  - eapply RS.Executes_step.
    + apply RS.Step_true.
    + apply RS.Executes_stop.
Qed.

(** Целевой ответ стоит ВТОРЫМ: его принадлежность проходит через хвост,
    после другого ответа. *)
Corollary second_answer_in_stream :
  in_stream (RS.RAnswer second_state) witness_two_answer_stream.
Proof. apply inTail. apply inHead. Qed.

(** И, по мосту, он является индуктивным ответом суммы. *)
Corollary second_answer_emits :
  emits (RS.RSum witness_true_leaf witness_true_leaf_second) second_state.
Proof.
  exact (in_stream_answer_emits second_state witness_two_answer_stream
    (RS.RSum witness_true_leaf witness_true_leaf_second) second_answer_in_stream
    executes_witness_two_answer_stream).
Qed.

(** ** 10. Композиция с реальным потоком

    Сборка ответа суммы требует будущей готовности передней ветви
    ([emits_sum_back_ready]). Здесь она ВЫВЕДЕНА, а не предположена:
    [witness_true_future_ready] доказана в
    [Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition] из локальной корректности листа.
    Композиция даёт [emits], а мост — принадлежность ответа реальному
    потоку суммы. *)

(** Поток суммы двух листов истины. *)
Definition witness_sum_stream : @stream RS.label :=
  Cons (RS.RAnswer witness_state) (Cons (RS.RAnswer witness_state) Nil).

(** Исполнение суммы двух одинаковых листов истины. *)
Lemma executes_witness_sum_stream :
  RS.executes (RS.RRunning (RS.RSum witness_true_leaf witness_true_leaf))
    witness_sum_stream.
Proof.
  unfold witness_sum_stream, witness_true_leaf.
  eapply RS.Executes_step.
  - eapply RS.Step_sum_stop. apply RS.Step_true.
  - eapply RS.Executes_step.
    + apply RS.Step_true.
    + apply RS.Executes_stop.
Qed.

(** Ответ этого потока получен композицией с ВЫВЕДЕННОЙ готовностью. *)
Corollary witness_sum_stream_composition :
  in_stream (RS.RAnswer witness_state) witness_sum_stream.
Proof.
  eapply emits_in_stream.
  - (* сборка: готовность передней ветви выведена, а не предположена *)
    eapply emits_sum_back_ready.
    + apply witness_true_future_ready.
    + apply witness_true_emits.
  - apply executes_witness_sum_stream.
Qed.

