Require Import Terms Store Substitution.Substitution Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformWorldBounds.
Require Rule.Search.RuleSearch Rule.RuleTranslationSyntax Rule.RuleFormulas.

(** * Малая модель для чистого перевода листа Rule *)

(** Для любого корректного исходного Rule-листа вывод чистого перевода на
    произвольной границе даёт малую scoped-модель того же хранилища и вывод
    на [next_id s]. Это инструмент условной полноты, а не шаг сведения
    ответа к чистому выводу в доказательстве корректности. В
    [ranked_wide_prepare_via_small_world] он позволяет применить
    [matching_well_formed] на текущем [next_id s]. Малая модель не обязана
    совпадать с [rho]: помеченный вывод и утверждение о представлении
    сохраняют исходную целевую подстановку. *)
Corollary small_world_rule_leaf : forall B
    (ctx : RuleFormulas.context) (env : environment B) level
    (g : RuleFormulas.goal B) s rho bound,
  RuleSearch.leaf_wf ctx env level g s ->
  store_model rho (store s) -> scoped_instance rho ->
  uniform bound level
    (solution_context rho (RuleTranslationSyntax.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslationSyntax.translate_goal g)) ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 (store s) /\
    uniform (next_id s) level
      (solution_context rho0 (RuleTranslationSyntax.translate_context ctx)) B
      (solution_environment rho0 env)
      (solution_goal rho0 (RuleTranslationSyntax.translate_goal g)).
Proof.
  intros B ctx env level g s rho bound W Model Scoped U.
  destruct W as [[Fresh State] [C [E G]]].
  eapply small_world_uniform_at_old;
    [exact Fresh|exact Model|exact Scoped| | | |exact U].
  - now apply RuleTranslationSyntax.translate_context_wf.
  - exact E.
  - apply (proj2 (proj1
      RuleTranslationSyntax.translate_wf B g (next_id s) level)).
    exact G.
Qed.
