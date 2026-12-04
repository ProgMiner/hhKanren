Require Import Terms Pure.PureFormulas Pure.PureSemantics Pure.Search.PureSearchInvariants.

(* Semantic clients can use executions without loading termination proofs. *)
Check forces_goal.
Check step.
Check executes.
Check product_step_ready.

Definition client_closed_goal : goal Empty_set :=
  GExists (GEq (BVar None) (BVar None)).

Check (Leaf nil closed_environment 0 client_closed_goal).
Fail Check Unification.UnificationTermination.unify_terminates.
Fail Check Pure.Search.PureSearchProgress.ready_trace.
