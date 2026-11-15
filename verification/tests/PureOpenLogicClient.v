Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics
  Pure.Uniform.PureUniform Pure.Herbrand.PureHerbrandOpenCompleteness.

(** Открытая логическая полнота доступна без импорта модуля поиска. *)
Example open_logic_client : forall B d (e : environment B)
    (g : goal B) n level,
    context_wf n level d -> environment_wf n level e -> goal_wf n level g ->
    sequent_valid d e g -> uniform n level d B e g.
Proof. exact open_sequent_logical_completeness. Qed.

Print Assumptions open_sequent_logical_completeness.
Print Assumptions open_ground_sequent_reflection.
Print Assumptions open_rectangle_solution_context_wf.
Print Assumptions open_encode_forcing.
Print Assumptions open_encode_sequent_valid.
Print Assumptions open_codes_injective.
Print Assumptions open_decode_encode_term.
Print Assumptions open_decode_fresh_eigen.
Print Assumptions open_decode_encode_formulas.
Print Assumptions open_decode_encode_environment.
Print Assumptions open_decode_proof_term.
Print Assumptions open_decode_context_wf.
Print Assumptions open_decode_environment_fresh.
Print Assumptions open_decode_encode_context.
Print Assumptions open_decode_uniform_mutual.
