From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Reduction.Demand.RuleReductionDemandAnnotations.

(** * Смена выбранной ветви при замене закона

    Этот конечный пример относится к чистой части локального контракта.
    Он показывает, что доказательство продолжения после замены закона не
    обязано сохранять выбранную ветвь исходного вывода. Пример не утверждает
    ни нарушения полноты поиска, ни существования ранга нормализации. *)

(** Вторая ветвь использует другой экземпляр закона, чем запрос. *)
Definition origin_branch_goal : goal Empty_set :=
  GOr GTrue (GAtom 1 (Cst 1)).

(** Существует исходный вывод, выбирающий вторую ветвь и обращающийся
    к отмеченному закону ровно один раз. *)
Lemma origin_source_right_demand :
  demand_uniform 0 0
    [(true, counterexample_law); (false, counterexample_query_fact);
     (false, counterexample_input)]
    Empty_set closed_environment origin_branch_goal 1.
Proof.
  unfold origin_branch_goal. apply DU_or_r.
  change (demand_uniform 0 0
    [(true, counterexample_law); (false, counterexample_query_fact);
     (false, counterexample_input)]
    Empty_set closed_environment (GAtom 1 (Cst 1)) (demand_cost true + 0)).
  eapply DU_atom with (mark := true) (c := counterexample_law).
  - now left.
  - unfold counterexample_law; simpl.
    eapply DB_forall with (witness := Cst 1).
    + split; [intros i H; contradiction|exact I].
    + eapply DB_rule; [reflexivity|].
      change (demand_uniform 0 0
        [(true, counterexample_law); (false, counterexample_query_fact);
         (false, counterexample_input)]
        (option Empty_set) (extend_environment (Cst 1) closed_environment)
        (GAtom 0 (BVar None)) (demand_cost false + 0)).
      eapply DU_atom with (mark := false) (c := counterexample_input).
      * now right; right; left.
      * unfold counterexample_input; simpl. constructor. reflexivity.
Qed.

(** После замены закона конкретной производной вторая ветвь недоказуема. *)
Lemma origin_derived_right_impossible :
  ~ uniform 0 0
      [counterexample_derived; counterexample_query_fact; counterexample_input]
      Empty_set closed_environment (GAtom 1 (Cst 1)).
Proof. exact counterexample_derived_insufficient. Qed.

(** Тем не менее всё продолжение имеет вывод: выбирается первая ветвь,
    не обращающаяся к отмеченной производной. *)
Lemma origin_derived_left_demand :
  demand_uniform 0 0
    [(true, counterexample_derived); (false, counterexample_query_fact);
     (false, counterexample_input)]
    Empty_set closed_environment origin_branch_goal 0.
Proof. unfold origin_branch_goal. apply DU_or_l. constructor. Qed.
