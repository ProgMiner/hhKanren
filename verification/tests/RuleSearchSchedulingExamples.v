From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Streams
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchSchedulingFairness
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RSF := RuleSearchSchedulingFairness.
Module RSD := RuleSearchSchedulingStepDeterminism.

Require Import Rule.Search.Scheduling.RuleSearchScheduling.
(** ** Точный блокер для обращения суммы на уровне листа

    Для трассы начального листа [GOr a b] обратное включение
    "[in_stream r out -> in_stream r lt \/ in_stream r rt]" неверно:
    первый шаг листа имеет собственную метку [RTick], которой может не
    быть ни в одной из трасс ветвей. Ниже приведён конкретный
    контрпример: [GOr GTrue GTrue] в корректном состоянии с пустым
    хранилищем. *)

Definition scheduling_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

Definition scheduling_true_leaf : search_tree :=
  RLeaf (B := Empty_set) [] closed_environment 0 RF.GTrue scheduling_state.

Definition scheduling_or_leaf : search_tree :=
  RLeaf (B := Empty_set) [] closed_environment 0
    (RF.GOr RF.GTrue RF.GTrue) scheduling_state.

Definition scheduling_true_trace : @stream label :=
  Cons (RAnswer scheduling_state) Nil.

Definition scheduling_or_trace : @stream label :=
  Cons RTick (Cons (RAnswer scheduling_state)
    (Cons (RAnswer scheduling_state) Nil)).

Lemma executes_scheduling_true :
  executes (RRunning scheduling_true_leaf) scheduling_true_trace.
Proof.
  unfold scheduling_true_leaf, scheduling_true_trace.
  eapply Executes_step.
  - apply Step_true.
  - apply Executes_stop.
Qed.

Lemma executes_scheduling_or :
  executes (RRunning scheduling_or_leaf) scheduling_or_trace.
Proof.
  unfold scheduling_or_leaf, scheduling_or_trace.
  eapply Executes_step.
  - apply Step_or.
  - eapply Executes_step.
    + eapply Step_sum_stop. apply Step_true.
    + apply executes_scheduling_true.
Qed.

(** Начальный лист контрпримера корректен. *)
Lemma scheduling_or_leaf_wf :
  leaf_wf (B := Empty_set) [] closed_environment 0
    (RF.GOr RF.GTrue RF.GTrue) scheduling_state.
Proof.
  unfold leaf_wf, state_wf, fresh_state, store_below, store_normalizes,
    scoped_store, scheduling_state. simpl.
  split.
  - split.
    + intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate.
    + split;
      intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate.
  - split.
    + constructor.
    + split.
      * intros x. destruct x.
      * simpl. split; exact I.
Qed.

(** Разбор принадлежности голове потока: элемент либо совпадает с головой,
    либо принадлежит хвосту. *)
Lemma in_stream_cons_inv : forall (x h : label) t,
  in_stream x (Cons h t) -> x = h \/ in_stream x t.
Proof.
  intros x h t H. inversion H; auto.
Qed.

(** [RTick] лежит в трассе листа, но не лежит ни в одной из трасс ветвей. *)
Lemma or_leaf_reverse_inclusion_fails :
  in_stream RTick scheduling_or_trace /\
  ~ (in_stream RTick scheduling_true_trace \/
     in_stream RTick scheduling_true_trace).
Proof.
  split.
  - unfold scheduling_or_trace. constructor.
  - unfold scheduling_true_trace. intros [H|H].
    + apply in_stream_cons_inv in H as [E|H].
      * discriminate E.
      * inversion H.
    + apply in_stream_cons_inv in H as [E|H].
      * discriminate E.
      * inversion H.
Qed.

(** Сводка контрпримера: все предпосылки [or_leaf_scheduling_fair]
    выполнены, [RTick] принадлежит трассе листа, но не принадлежит ни
    одной из трасс ветвей. Следовательно, обратное включение к
    [or_leaf_scheduling_fair] ложно. *)
Theorem or_leaf_converse_counterexample :
  leaf_wf (B := Empty_set) [] closed_environment 0
    (RF.GOr RF.GTrue RF.GTrue) scheduling_state /\
  executes (RRunning scheduling_true_leaf) scheduling_true_trace /\
  executes (RRunning scheduling_true_leaf) scheduling_true_trace /\
  executes (RRunning scheduling_or_leaf) scheduling_or_trace /\
  in_stream RTick scheduling_or_trace /\
  ~ (in_stream RTick scheduling_true_trace \/
     in_stream RTick scheduling_true_trace).
Proof.
  split.
  - apply scheduling_or_leaf_wf.
  - split.
    + apply executes_scheduling_true.
    + split.
      * apply executes_scheduling_true.
      * split.
        -- apply executes_scheduling_or.
        -- split.
           ++ apply (proj1 or_leaf_reverse_inclusion_fails).
           ++ apply (proj2 or_leaf_reverse_inclusion_fails).
Qed.

