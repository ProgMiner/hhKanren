From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Streams Pure.PureFormulas Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchProgress Unification.Unification Terms.
Require Export Pure.Search.PureSearchStepDeterminism.

(** * Справедливость чередования конечных наблюдений

    Справедливость выражается принадлежностью меток конечным позициям трасс.
    Однозначность шага даёт поэлементное совпадение исполнений одной
    конфигурации; чередование сохраняет конечные наблюдения обеих ветвей.
    Для произведения дополнительно нужна структурная корректность, чтобы
    построить вспомогательные исполнения продолжений. Справедливость не
    утверждает, что произвольная ветвь когда-либо выдаст ответ. *)

(** Структурно корректное дерево имеет исполнение благодаря будущей
    готовности; на некорректные деревья это утверждение не распространяется. *)
Lemma structural_execution_exists : forall t bound,
    tree_structural bound t -> exists tr, executes (Running t) tr.
Proof.
  intros t bound W.
  pose proof (structural_future_ready t bound W) as F.
  exists (ready_trace (Running t) F). apply ready_trace_executes.
Qed.

Section Fairness.

  (** Исполнения одной конфигурации совпадают поэлементно. *)
  Lemma executes_unique : forall c a b,
      executes c a -> executes c b -> equal_streams a b.
  Proof.
    cofix CIH. intros c a b A B.
    inversion A; inversion B; subst; try discriminate.
    - constructor.
    - injection H5 as E; subst tree0. match goal with
      | X : step ?t ?l ?c, Y : step ?t ?l' ?c' |- _ =>
          destruct (step_unique _ _ _ _ _ X Y) as [E C]; subst
      end.
      constructor; [reflexivity|]. eapply CIH; eassumption.
  Qed.

  (** Чередование с пустым вторым потоком сохраняет первый поток. *)
  Lemma interleave_right_nil : forall (a b : @stream label),
      equal_streams a b -> interleave a Nil b.
  Proof.
    intros a b E. inversion E; subst.
    - constructor. constructor.
    - constructor. constructor. assumption.
  Qed.

  (** Поток суммы чередует потоки её двух ветвей. *)
  Lemma sum_executes_interleave : forall left right a b out,
      executes (Running left) a -> executes (Running right) b ->
      executes (Running (Sum left right)) out -> interleave a b out.
  Proof.
    cofix CIH. intros left right a b out A B O.
    inversion A; subst. inversion O; subst.
    inversion H2; subst;
      match goal with
      | X : step left ?l ?c, Y : step left ?l' ?c' |- _ =>
          destruct (step_unique _ _ _ _ _ X Y) as [E C]; subst
      end; constructor.
    - match goal with X : executes Stop _ |- _ => inversion X; subst end.
      apply interleave_right_nil. eapply executes_unique; eassumption.
    - eapply CIH; eassumption.
  Qed.

  (** В сумме встречаются в точности конечные наблюдения обеих ветвей. *)
  Theorem sum_executes_in : forall left right a b out r,
      executes (Running left) a -> executes (Running right) b ->
      executes (Running (Sum left right)) out ->
      (in_stream r out <-> in_stream r a \/ in_stream r b).
  Proof.
    intros. apply interleave_in. eapply sum_executes_interleave; eauto.
  Qed.

  (** Если первый шаг левой ветви выдаёт ответ, каждое конечное наблюдение
      возобновлённого типизированного продолжения встречается в произведении. *)
  Lemma product_first_answer_in : forall left k s next out resumed r bound,
      tree_structural bound (Product left k) ->
      step left (Answer s) next ->
      executes (Running (Product left k)) out ->
      executes (Running (resume k s)) resumed -> in_stream r resumed ->
      in_stream r out.
  Proof.
    intros left k s next out resumed r bound W S O R I.
    inversion O; subst. match goal with
      | H : step (Product _ _) _ _ |- _ => inversion H; subst
      end;
      match goal with
      | X : step left (Answer s) next, Y : step left ?l ?c |- _ =>
          destruct (step_unique _ _ _ _ _ X Y) as [E C];
          inversion E; subst
      end.
    - constructor. eapply in_equal_streams; [|exact I].
      eapply equal_streams_symmetry, executes_unique; eassumption.
    - constructor.
      assert (SW : tree_structural bound
        (Sum (resume k s0) (Product left' k))).
      { eapply (proj1 (structural_step _ _ _ _ W H0)). }
      destruct (structural_execution_exists (Product left' k) bound (proj2 SW))
        as [other Other].
      apply (proj2 (sum_executes_in _ _ _ _ _ r R Other H1)). auto.
  Qed.

  (** Всякое конечное наблюдение продолжения ответа, появляющегося на
      конечной позиции левой трассы, встречается и в трассе произведения.
      Структурная корректность обеспечивает существование вспомогательных
      трасс после каждого шага, а не для произвольных деревьев. *)
  Theorem product_executes_in : forall left k s a resumed out r bound,
      tree_structural bound (Product left k) ->
      executes (Running left) a ->
      executes (Running (resume k s)) resumed ->
      executes (Running (Product left k)) out ->
      in_stream (Answer s) a -> in_stream r resumed -> in_stream r out.
  Proof.
    intros left k s a resumed out r bound W A R O I J.
    remember (Answer s) as target eqn:E.
    revert left out W A O E.
    induction I; intros left out W A O E; subst.
    - inversion A; subst; try discriminate.
      eapply product_first_answer_in; eauto.
    - inversion A; subst; try discriminate.
      inversion O; subst; try discriminate.
      match goal with
      | H : step (Product _ _) _ _ |- _ => inversion H; subst
      end;
      match goal with
      | X : step left ?l ?c, Y : step left ?l' ?c' |- _ =>
          destruct (step_unique _ _ _ _ _ X Y) as [Eq C];
          subst
      end.
      + match goal with H : executes Stop ?tr, J : in_stream _ ?tr |- _ =>
          inversion H; subst; inversion J end.
      + match goal with H : executes Stop ?tr, J : in_stream _ ?tr |- _ =>
          inversion H; subst; inversion J end.
      + constructor. eapply (IHI left'); eauto.
        exact (proj1 (structural_step _ _ _ _ W H0)).
      + constructor.
        assert (SW : tree_structural bound
          (Sum (resume k s0) (Product left' k))).
        { eapply (proj1 (structural_step _ _ _ _ W H0)). }
        destruct (structural_execution_exists (resume k s0) bound (proj1 SW))
          as [first First].
        destruct (structural_execution_exists (Product left' k) bound (proj2 SW))
          as [other Other].
        match goal with
        | H : executes (Running (Sum _ _)) _ |- _ =>
            apply (proj2 (sum_executes_in _ _ _ _ _ r First Other H)); right
        end.
        eapply (IHI left'); eauto. exact (proj2 SW).
  Qed.

End Fairness.

(** Для корректной исходной конъюнкции каждый конечный ответ продолжения
    ответа левой цели присутствует в исполнении полного начального листа. *)
Theorem conjunction_fair : forall B d (env : environment B) level a b s
    left_trace right_trace out answer r,
    leaf_wf d env level (GAnd a b) s ->
    executes (Running (Leaf d env level a s)) left_trace ->
    executes (Running (Leaf d env level b answer)) right_trace ->
    executes (Running (Leaf d env level (GAnd a b) s)) out ->
    in_stream (Answer answer) left_trace -> in_stream r right_trace ->
    in_stream r out.
Proof.
  intros B d env level a b s lt rt out answer r W L R O I J.
  inversion O; subst.
  match goal with
  | H : step (Leaf d env level (GAnd a b) s) _ _ |- _ =>
      let E := fresh in let C := fresh in
      destruct (step_unique _ _ _ _ _ H (Step_and B d env level a b s))
        as [E C]; subst
  end.
  constructor.
  eapply (product_executes_in (Leaf d env level a s)
    {| cont_context := d; cont_binders := B; cont_env := env;
       cont_level := level; cont_goal := b |} answer lt rt rest r (next_id s)).
  - apply structural_and_successor, leaf_structural_initial; exact W.
  - exact L.
  - exact R.
  - exact H1.
  - exact I.
  - exact J.
Qed.
