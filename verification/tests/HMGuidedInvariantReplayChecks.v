Require Import HM.Program.HMProgram HM.Lexical.HMLexicalReplay.

(** * Проверка общих лемм переноса, без отдельных примеров программ *)

Print Assumptions hm_ground_expression_instance.
Print Assumptions hm_ranked_atomic_focus.
Print Assumptions hm_marked_context_weaken_cons.
Print Assumptions hm_marked_context_weaken_mono.
Print Assumptions hm_ranked_context_weaken_mutual.
Print Assumptions hm_marked_context_weaken_later.
Print Assumptions hm_ranked_replay_to_later.
Print Assumptions hm_old_binding_focus.
Print Assumptions hm_saved_variable_binding_focus.
Print Assumptions hm_old_binding_replay_step.
