From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Formulas.

(** Increasing-domain first-order Kripke models. Elements live in a common
    carrier; [domain w] selects the elements available at world [w]. Constants
    and pairing are rigid, and predicates are persistent. Predicate symbols
    accept argument lists without a fixed arity in the syntax. This is a class
    of models, not a canonical model: pairing need not form a free algebra. *)
Record kripke_model : Type := {
  world : Type;
  future : world -> world -> Prop;
  future_refl : forall w, future w w;
  future_trans : forall u v w, future u v -> future v w -> future u w;
  individual : Type;
  domain : world -> individual -> Prop;
  domain_nonempty : forall w, exists x, domain w x;
  domain_future : forall w v x, future w v -> domain w x -> domain v x;
  constant : nat -> individual;
  pair : individual -> individual -> individual;
  constant_in_domain : forall w c, domain w (constant c);
  pair_in_domain : forall w x y,
      domain w x -> domain w y -> domain w (pair x y);
  predicate : nat -> list individual -> world -> Prop;
  predicate_future : forall p xs w v,
      future w v -> predicate p xs w -> predicate p xs v
}.

Section Semantics.
  Context (M : kripke_model).

  (** Logical and eigen variables are free and have separate valuations.
      Only the de Bruijn environment is extended under a quantifier. *)
  Record valuation : Type := {
    logical_value : variable -> individual M;
    eigen_value : variable -> individual M;
    bound_value : nat -> individual M
  }.

  Definition extend (x : individual M) (rho : valuation) : valuation :=
    {| logical_value := logical_value rho;
       eigen_value := eigen_value rho;
       bound_value := fun n =>
         match n with 0 => x | S k => bound_value rho k end |}.

  Definition valuation_in (w : world M) (rho : valuation) : Prop :=
    (forall x, domain M w (logical_value rho x)) /\
    (forall x, domain M w (eigen_value rho x)) /\
    (forall n, domain M w (bound_value rho n)).

  Fixpoint eval (rho : valuation) (t : formula_term) : individual M :=
    match t with
    | LVar x => logical_value rho x
    | EVar x => eigen_value rho x
    | BVar n => bound_value rho n
    | Cst c => constant M c
    | Con t u => pair M (eval rho t) (eval rho u)
    end.

  (** Implication and universal quantification range over all future worlds;
      existential witnesses must already belong to the current domain.
      Equality is identity in the common carrier. *)
  Fixpoint forces_goal (w : world M) (rho : valuation) (g : goal) : Prop :=
    match g with
    | GAtom p ts => predicate M p (map (eval rho) ts) w
    | GEq t u => eval rho t = eval rho u
    | GTrue => True
    | GFalse => False
    | GAnd g h => forces_goal w rho g /\ forces_goal w rho h
    | GOr g h => forces_goal w rho g \/ forces_goal w rho h
    | GExists g => exists x, domain M w x /\ forces_goal w (extend x rho) g
    | GForall g => forall v x, future M w v -> domain M v x ->
                              forces_goal v (extend x rho) g
    | GImplies d g => forall v, future M w v ->
        forces_program v rho d -> forces_goal v rho g
    end
  with forces_program (w : world M) (rho : valuation)
      (d : program_formula) : Prop :=
    match d with
    | DAtom p ts => predicate M p (map (eval rho) ts) w
    | DImplies g p ts => forall v, future M w v ->
        forces_goal v rho g -> predicate M p (map (eval rho) ts) v
    | DForall d => forall v x, future M w v -> domain M v x ->
                              forces_program v (extend x rho) d
    | DAnd d e => forces_program w rho d /\ forces_program w rho e
    end.
End Semantics.
