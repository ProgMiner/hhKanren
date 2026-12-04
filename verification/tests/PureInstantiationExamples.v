Require Import Terms.

Definition two_bindings : environment (option (option Empty_set)) :=
  fun n => match n with
           | None => Cst 3
           | Some None => EVar (1, 2)
           | Some (Some x) => match x with end
           end.

Example instantiate_nested_term :
  apply_bound_env two_bindings
    (Con (BVar (Some None)) (Con (LVar (4, 5)) (BVar None))) =
  Con (EVar (1, 2)) (Con (LVar (4, 5)) (Cst 3)).
Proof. reflexivity. Qed.

(** There is no missing-index case: an environment covers its whole type. *)
Fail Definition missing_index : term (option Empty_set) := BVar (Some None).
