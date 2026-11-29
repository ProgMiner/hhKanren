Require Import Terms Pure.PureSolution
  Pure.PureSemanticsSolution Pure.Uniform.PureUniformKripke
  Pure.Uniform.PureUniformTransport
  Rule.Reduction.Ranked.RuleReductionRankedTranslation.
Require Rule.RuleFormulas Rule.RuleTranslation Rule.RuleTranslationContext.

(** * От рангового вывода Rule к общезначимости экземпляра *)

(** Стирание помеченного рангового вывода и семантическая корректность
    равномерного вывода дают общезначимость того же экземпляра секвенции. *)
Lemma ranked_open_valid :
  forall B (ctx : RuleFormulas.context) (env : environment B)
    (g : RuleFormulas.goal B) rho n level h rank,
  ranked_uniform h rank n level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal g)) ->
  open_solution_valid (RuleTranslationContext.translate_context ctx) env
    (RuleTranslation.translate_goal g) rho.
Proof.
  intros B ctx env g rho n level h rank D.
  apply (proj1 uniform_kripke_mutual) with (n := n) (l := level).
  apply (proj1 bounded_uniform_forget) with (h := h).
  pose proof (proj1 ranked_uniform_erase _ _ _ _ _ _ _ _ D) as U.
  rewrite erase_solution_context, erase_marked_translate_context in U.
  rewrite (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U.
  exact U.
Qed.
