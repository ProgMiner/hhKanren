From Stdlib Require Import List.
Require Import Renaming.

(** Ранний слой предоставляет операции над именами и термами отдельно. *)
Check rename_shift_proof_term.
Check rename_full_term_injective.
Check rename_full_proof_term.

Require Import Pure.PureRenaming.

(** Синтаксический слой предоставляет отношения и корректность контекстов. *)
Check rename_closure_rel.
Check rename_shift_context_wf.
Check rename_shift_old_closure.
Check rename_full_formulas_wf.
Check rename_full_context_wf.
