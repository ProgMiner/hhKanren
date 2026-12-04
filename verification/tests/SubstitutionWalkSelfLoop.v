Require Import Terms Substitution.SubstitutionWalk.

(** Единственная запись связывает переменную с собой; разыменование
    из неё не даёт конечного результата. *)
Example cyclic_store_has_no_walk : forall x u,
    ~ walk (StoreImpl.set x (LVar x) StoreImpl.empty) (LVar x) u.
Proof. intros; apply walk_self_loop_no_result, StoreImpl.lookup_set_eq. Qed.
