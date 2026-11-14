Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics.

Section UnaryAtoms.
  Context (M : kripke_model) (B : Type) (w : world M)
    (rho : valuation M B).

  Example goal_and_fact_agree p t :
    forces_goal M w rho (GAtom p t) <->
    forces_program M w rho (DAtom p t).
  Proof. reflexivity. Qed.

  Example implication_uses_future_worlds g p t :
    forces_program M w rho (DImplies g p t) <->
    forall v, future M w v -> forces_goal M v rho g ->
      predicate M p (eval M rho t) v.
  Proof. reflexivity. Qed.

  Example atom_persists p t v :
    future M w v -> forces_goal M w rho (GAtom p t) ->
    forces_goal M v rho (GAtom p t).
  Proof. apply predicate_future. Qed.

  Example paired_argument p t u :
    forces_goal M w rho (GAtom p (Con t u)) <->
    predicate M p (pair M (eval M rho t) (eval M rho u)) w.
  Proof. reflexivity. Qed.
End UnaryAtoms.

(** A closed formula acquires exactly one name beneath each binder. *)
Example nested_binders : goal Empty_set :=
  GForall (GExists (GEq (BVar None) (BVar (Some None)))).

Fail Definition unbound_in_closed_formula : goal Empty_set :=
  GAtom 0 (BVar None).

Definition agreement_model : kripke_model.
Proof.
  refine {| world := unit; future := fun _ _ => True;
            individual := bool; domain := fun _ _ => True;
            constant := fun _ => false; pair := andb;
            predicate := fun _ _ _ => True |}; try solve [firstorder].
  intros; exists false; exact I.
Defined.

Definition agreement_valuation (b : bool) : valuation agreement_model unit :=
  @Build_valuation agreement_model unit (fun _ => false) (fun _ => false)
    (fun _ => b).

Example free_agreement_does_not_determine_bound_values :
  term_free_agrees agreement_model (agreement_valuation false)
    (agreement_valuation true) (BVar tt) /\
  eval agreement_model (agreement_valuation false) (BVar tt) <>
    eval agreement_model (agreement_valuation true) (BVar tt).
Proof. split; [exact I|discriminate]. Qed.

Example unused_bound_value_does_not_matter :
  term_free_agrees agreement_model (agreement_valuation false)
    (agreement_valuation true) (LVar (0, 0) : term unit) /\
  eval agreement_model (agreement_valuation false) (LVar (0, 0)) =
    eval agreement_model (agreement_valuation true) (LVar (0, 0)).
Proof. split; reflexivity. Qed.

Example runtime_environment_ignores_bound_values :
  let env : environment unit := fun _ => LVar (0, 0) in
  term_free_agrees agreement_model (agreement_valuation false)
    (agreement_valuation true) (env tt) /\
  eval_runtime agreement_model (agreement_valuation false) (env tt) =
    eval_runtime agreement_model (agreement_valuation true) (env tt).
Proof. simpl; split; reflexivity. Qed.
