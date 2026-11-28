(** * Проверка предположений для направляемого открытого поиска HM *)

Require Import
  HM.Invariant.HMInvariantOpenEnvGround
  HM.Invariant.HMInvariantTargetNames
  HM.Invariant.HMInvariantOpenEnv
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  HM.Theorem.HMTheoremProgramCompleteness.

Print Assumptions open_context_prepared_let_ground_names_quantified.
Print Assumptions open_context_prepared_let_ground_names_derived.
Print Assumptions open_context_ground_canonical.
Print Assumptions open_context_ground_refinement.
Print Assumptions open_context_prepared_let_same_payload.
Print Assumptions open_context_prepared_let_ground_names_solved_derived.
Print Assumptions open_context_ground_ranked_transport.

Print Assumptions hm_target_origin_step.

Print Assumptions hm_open_env_literal_local.
Print Assumptions hm_open_env_family_protocol.

Print Assumptions guided_indexed_protocol_permuted.

Print Assumptions hm_kripke_valid_iff_represented_answer.
