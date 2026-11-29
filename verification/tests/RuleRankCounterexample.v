Require Import tests.RuleRankedProductivity.
From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.

(** * Общезначимость замены не ограничивает высоту

    Этот пример касается чистого локального переноса и не утверждает, что
    показанная пара обязательно возникает как закон и [symbolic_derived]
    некоторой конструкции. Он показывает только, что из существования
    uniform-вывода результата нельзя формально получить требуемый запас
    высоты без использования дополнительной структуры правила. *)

(** Исходная программа содержит факт [1(0)]. *)
Definition rank_source : closure :=
  {| closure_binders := Empty_set;
     closure_clause := DAtom 1 (Cst 0);
     closure_env := closed_environment |}.

(** Целевая программа выводит тот же факт через конъюнкцию истин. *)
Definition rank_target : closure :=
  {| closure_binders := Empty_set;
     closure_clause := DImplies (GAnd GTrue GTrue) 1 (Cst 0);
     closure_env := closed_environment |}.

(** Целевой вывод существует, независимо от предъявленного исходного. *)
Lemma rank_uniform_transfer :
  uniform 0 0 [rank_source] Empty_set closed_environment (GAtom 1 (Cst 0)) ->
  uniform 0 0 [rank_target] Empty_set closed_environment (GAtom 1 (Cst 0)).
Proof.
  intros _. eapply U_atom with (c := rank_target); [now left|].
  unfold rank_target; simpl. apply UB_rule; [reflexivity|].
  apply U_and; constructor.
Qed.

(** Исходный факт имеет высоту не более единицы. *)
Lemma rank_source_height :
  bounded_uniform 1 0 0 [rank_source] Empty_set closed_environment
    (GAtom 1 (Cst 0)).
Proof.
  eapply BU_atom with (c := rank_source); [now left|].
  unfold rank_source; simpl. apply BUB_fact. reflexivity.
Qed.

(** Целевой вывод не помещается в высоту два: в нём необходимо раскрыть
    атом, правило и конъюнкцию. *)
Lemma rank_target_not_height_two :
  ~ bounded_uniform 2 0 0 [rank_target] Empty_set closed_environment
    (GAtom 1 (Cst 0)).
Proof.
  intro U.
  pose proof (bounded_uniform_atom_observation _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct (Obs 1 eq_refl) as [c [[E|[]] Back]].
  subst c. unfold rank_target in Back. simpl in Back.
  pose proof (bounded_uniform_back_rule_observation _ _ _ _ _ _ _ _ _ Back)
    as Rule.
  simpl in Rule. destruct (Rule 0 eq_refl) as [_ [_ Body]].
  exact (bounded_uniform_zero_observation _ _ _ _ _ _ _ Body eq_refl).
Qed.

(** Следовательно, предложенное свойство [productive_continuation] строго
    сильнее неограниченного логического переноса в этом общем виде. *)
Lemma rank_transfer_not_productive :
  ~ productive_continuation 0 0 [rank_source] [rank_target]
      closed_environment closed_environment (GAtom 1 (Cst 0))
      (GAtom 1 (Cst 0)).
Proof.
  intros H. apply rank_target_not_height_two.
  exact (H 1 rank_source_height).
Qed.
