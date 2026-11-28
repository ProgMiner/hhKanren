Require Import Terms Substitution.SubstitutionWalk.

(** Петля на себе не допускает конечного walk: индукция по выводу приводит
    к тому же случаю с меньшим выводом. *)
Theorem walk_self_loop_no_result : forall s x,
    StoreImpl.lookup x s = Some (LVar x) -> forall u, ~ walk s (LVar x) u.
Proof.
  intros s x L u W.
  remember (LVar x) as t eqn:E.
  induction W; inversion E; subst; try congruence.
  apply IHW; congruence.
Qed.
