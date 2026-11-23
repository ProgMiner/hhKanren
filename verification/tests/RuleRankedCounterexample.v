From Stdlib Require Import List.
Require Import Terms Store Streams Substitution.Substitution
  Pure.Uniform.PureUniformStructural
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessRanked
  tests.RuleCounterexampleSearch
  tests.RuleCounterexampleInvariant
  tests.RuleCounterexampleFinal.

Module CE := RuleCounterexampleSearch.
Module CI := RuleCounterexampleInvariant.
Module CF := RuleCounterexampleFinal.

(** * Ранговый кандидат не выполняется на контрпримере

    Отрицание использует доказанную условную полноту и независимую трассу
    без ответов. Оно не использует опровергнутую безусловную полноту и
    не утверждает следования рангового условия из прежнего инварианта. *)

(** На данном исходном правиле и программе ранговый символический
    инвариант ложен, хотя прежний символический инвариант выполняется. *)
Theorem counterexample_not_ranked_symbolic_invariant :
  ~ ranked_symbolic_invariant CI.ci_rule CI.ci_program.
Proof.
  intro Ranked.
  rewrite <- CF.counterexample_rule_equal,
    <- CF.counterexample_program_equal in Ranked.
  destruct CF.counterexample_all_hypotheses as
    (tr & WF & Inv & Matching & Model & Scoped & Pure & Run & NoAnswer).
  destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ Pure) as [h Bound].
  destruct (ranked_query_lift_unbounded_rank _ _ _ _ _ _ _ _ Bound)
    as [rank Marked].
  destruct (ranked_conditional_leaf_complete _ _ _ _ _ _ _ _ _ _
    Inv Ranked WF Matching Model Scoped Marked Run) as [out [Answer _]].
  apply NoAnswer. now exists out.
Qed.

Print Assumptions counterexample_not_ranked_symbolic_invariant.
