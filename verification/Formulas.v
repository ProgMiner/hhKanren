From Stdlib Require Import List.
Require Import Terms.

(** Goals and program formulas are distinct syntactic categories. Quantifiers
    bind index 0 and increase the indices of the surrounding variables. *)
Inductive goal : Type :=
| GAtom : nat -> list formula_term -> goal
| GEq : formula_term -> formula_term -> goal
| GTrue : goal
| GFalse : goal
| GAnd : goal -> goal -> goal
| GOr : goal -> goal -> goal
| GExists : goal -> goal
| GForall : goal -> goal
| GImplies : program_formula -> goal -> goal
with program_formula : Type :=
| DAtom : nat -> list formula_term -> program_formula
| DImplies : goal -> nat -> list formula_term -> program_formula
| DForall : program_formula -> program_formula
| DAnd : program_formula -> program_formula -> program_formula.
