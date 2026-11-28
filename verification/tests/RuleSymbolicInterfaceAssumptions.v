(** Проверка предположений производственного модуля. *)
Require Import Rule.Preparation.RulePreparationSymbolicInterface
  tests.RuleSymbolicInterfaceExamples.

Print Assumptions symbolic_factor_old_name.
Print Assumptions symbolic_matching_not_rejected.
Print Assumptions counterexample_specific_fact.
Print Assumptions counterexample_match_succeeds.
Print Assumptions counterexample_query_succeeds.
Print Assumptions counterexample_law_applies.
Print Assumptions counterexample_derived_insufficient.
