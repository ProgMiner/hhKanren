Require Import Terms Substitution.SubstitutionWalk
  Unification.Unification Unification.UnificationCompleteness.

(** Отказ поиска исключает решение, согласованное с хранилищем и уровнями,
    при свежести и ограниченности входа; берём компоненту списка инварианта. *)
Corollary unify_work_none_excludes_scoped_solution : forall work s rho,
    unify_work work s None -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> ~ equations_model rho work.
Proof.
  intros work s rho U FS B M SC EM.
  pose proof (proj1 unify_failure_complete work s None U) as F.
  exact (F rho FS B M SC EM).
Qed.
