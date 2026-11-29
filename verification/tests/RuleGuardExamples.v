From Stdlib Require Import List.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemanticsCore.

Require Import Rule.RuleGuard.

(** Внешнее имя под новым квантором остаётся внешним, а уже связанное
    внутри условия имя не сдвигается и не захватывается. *)
Example pure_guard_avoids_capture : forall B (b : B),
    pure_guard (GForall (GEq (BVar None) (BVar (Some b))))
      (DForall (DAtom 0 (BVar None))) =
    DForall (DImplies
      (GForall (GEq (BVar None) (BVar (Some (Some b)))))
      0 (BVar None)).
Proof. reflexivity. Qed.


