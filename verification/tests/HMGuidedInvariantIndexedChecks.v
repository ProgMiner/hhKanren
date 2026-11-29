Require Import
  tests.HMProgramEmptyKripke.

Require Import tests.HMPositionsIndexedFixedRule tests.HMPositionsIndexedHistory.

(** * Проверка свежести входа для индексированного узла HM [let] *)

Print Assumptions hm_indexed_exists_direct_rule.
Print Assumptions hm_indexed_exists_direct_rule_identity_target.
Print Assumptions hm_indexed_family_exists_direct_rule.
Print Assumptions hm_indexed_family_root.
Print Assumptions hm_indexed_family_closed.
Print Assumptions hm_indexed_let_body_exact.
Print Assumptions hm_indexed_let_fresh_rhs.
