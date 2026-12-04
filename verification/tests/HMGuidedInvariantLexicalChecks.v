Require Import HM.Lexical.HMLexicalStack.
Require Terms.

(** * Проверка общих лексических обязательств *)

Print Assumptions Terms.apply_bound_env_lift_runtime.
Print Assumptions hm_let_law_lexical.
Print Assumptions hm_binder_fact_tree_substitution.
Print Assumptions hm_binder_fact_tree_close.
Print Assumptions hm_binder_fact_tree_close_many.
Print Assumptions hm_binder_fact_tree_translate_solution.
Print Assumptions hm_symbolic_derived_lexical_fact.
Print Assumptions hm_lexical_push_lambda.
Print Assumptions hm_lexical_push_symbolic_derived.
Print Assumptions hm_lexical_stack_keys_unique.
Print Assumptions hm_lexical_fact_tree_keyed.
Print Assumptions hm_lexical_law_instance_keyed.
Print Assumptions hm_lexical_law_keyed.
Print Assumptions hm_lexical_stack_keyed.
Print Assumptions hm_ordered_stack_lookup_replay.

(** Полная теорема типизации намеренно остаётся открытой. *)
Print Assumptions hm_ranked_typing_delete_later.
