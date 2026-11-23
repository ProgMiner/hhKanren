From Stdlib Require Import Lia.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformTransport
  Pure.Search.PureSearchLifting.
Module PF := PureFormulas.

(** Возможное усиление для индукции по высоте: если вывод продолжения с
    законом имеет высоту [h], вывод с производной укладывается в [S h].
    У внешней конъюнкции и импликации остаются два уровня; поэтому такая
    оценка дала бы строгое уменьшение при переходе к продолжению.

    Это отдельное, слишком сильное локальное свойство: в
    [RuleRankedConcreteExamples] приведена конкретная производная, для которой оно
    ложно. Оно не включено в основной инвариант. Оценка на индекс высоты
    не является вычислительным fuel поиска. *)
Definition productive_continuation {B} (bound level : nat)
    (law_context derived_context : PF.context)
    (law_env derived_env : environment B) (law_goal derived_goal : PF.goal B)
    : Prop :=
  forall h,
  bounded_uniform h bound level law_context B law_env law_goal ->
  bounded_uniform (S h) bound level derived_context B derived_env derived_goal.

(** Предложенная оценка действительно даёт меньшую границу, чем два
    внешних правила; сама разрешимость предпосылки здесь не утверждается. *)
Lemma productive_continuation_decreases :
  forall B bound level lc dc (le de : environment B)
    (lg dg : PF.goal B) h,
  productive_continuation bound level lc dc le de lg dg ->
  bounded_uniform h bound level lc B le lg ->
  exists h', h' < S (S h) /\ bounded_uniform h' bound level dc B de dg.
Proof.
  intros. exists (S h). split; [lia|]. eauto.
Qed.

