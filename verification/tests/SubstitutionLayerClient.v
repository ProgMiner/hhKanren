(** Общие инварианты доступны без импорта унификации. *)
Require Import Substitution.SubstitutionLower.

Check bind_preserves_normalization.
Check scoped_store_normal_forms.
Check lower_preserves_scoped_store.
Check fresh_alias_extension.
Check same_below_trans.
Check factors_through_trans.
Check lower_extension_property.
Check lower_extension_mutual.
Check bind_solution_extension.
Check lower_failure_small.
Check lower_failure_smaller.
Check lower_failure_no_solution.
Check Terms.lift_runtime.
Check Terms.solution_term.
Check Terms.apply_bound_env_solution_term.
Check represents_below.
Check represents_below_residual.

(** Импорт слоя подстановок не загружает отношение унификации. *)
Fail Check unify_work.
