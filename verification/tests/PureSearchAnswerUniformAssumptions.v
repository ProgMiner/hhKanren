Require Import Pure.Search.PureSearchAnswerUniform.
Require Terms TermBinders.

(** Проверка оснований результатов о равномерности ответов чистого поиска. *)
Print Assumptions TermBinders.lift_runtime_wf.
Print Assumptions rho_image_ids_below.
Print Assumptions rho_image_scoped.
Print Assumptions rho_term_wf.
Print Assumptions rho_solution_term_wf.
Print Assumptions solution_formulas_wf_both.
Print Assumptions answer_environment_wf.
Print Assumptions answer_goal_wf.
Print Assumptions Terms.apply_bound_env_solution_term.
Print Assumptions instantiate_solution_term_eq.
Print Assumptions equations_model_single.
Print Assumptions unify_equation_equality.
Print Assumptions unify_canonical_instantiate_eq.
Print Assumptions unify_canonical_head_eq.
Print Assumptions uniform_bound_raise.
Print Assumptions leaf_eq_uniform.
