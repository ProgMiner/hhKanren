From Stdlib Require Import List.
Require Import Terms Store Streams Substitution.SubstitutionNormal
  Pure.PureSolution Pure.PureSemantics
  Pure.Herbrand.PureHerbrandOpenCompleteness
  Pure.Search.PureSearchCompleteness
  Rule.RuleTranslation Rule.Search.RuleSearchBridge
  Rule.Search.Completeness.RuleSearchCompletenessWide
  tests.RuleCounterexampleSearch
  tests.RuleCounterexampleInvariant
  tests.RuleCounterexampleFinal
  tests.RuleCounterexampleSemantic.

Module CE := RuleCounterexampleSearch.
Module CI := RuleCounterexampleInvariant.
Module CF := RuleCounterexampleFinal.
Module CS := RuleCounterexampleSemantic.
Module RS := RuleSearch.
Module RT := RuleTranslation.
Module RSound := RuleSearchBridge.

(** * Контрпример к широкому ранговому инварианту

    В широком контракте граница двух исходных выводов произвольна и не
    меньше [old], а граница заключения может быть больше и этой границы,
    и [m]. В фиксированном контракте исходная граница равна [old],
    а выходная в точности равна [m]. Одно сравнение определений само по
    себе не устанавливает импликацию ни в одну сторону. *)

(** Общезначимость исходной секвенции даёт общезначимость её экземпляра
    при тождественной подстановке без функциональной экстенсиональности. *)
Lemma counterexample_open_identity_valid :
  open_solution_valid (RSound.translate_context (CE.ce_context 0))
    closed_environment (RT.translate_goal (@CE.ce_rule Empty_set))
    (fun x => LVar x).
Proof.
  unfold open_solution_valid.
  rewrite (proj1 solution_formula_identity).
  intros M w rho Valid Context.
  apply (proj1 (proj1 (free_support_semantics M) Empty_set _ _
    (environment_valuation M rho closed_environment)
    (environment_valuation M rho
      (solution_environment (fun x => LVar x) closed_environment))
    ltac:(eapply (proj1 (formula_free_agrees_components M) _ _ _
        (environment_valuation M rho closed_environment)
        (environment_valuation M rho closed_environment));
      try (intro; reflexivity); apply (proj1 (formula_free_agrees_refl M)))
    ltac:(intros []))).
  eapply CS.counterexample_sequent_valid; [exact Valid|].
  inversion Context as [|c cs C Rest]; subst.
  constructor; [|constructor].
  unfold forces_closure, closure_valuation in *.
  cbn [RSound.translate_context CE.ce_context CE.ce_program_clause
    RSound.translate_closure solution_context solution_closure map] in C |- *.
  eapply (proj1 (proj2 (free_support_semantics M) Empty_set _ _ _ _
    ltac:(eapply (proj2 (formula_free_agrees_components M) _ _ _
        (environment_valuation M rho closed_environment)
        (environment_valuation M rho closed_environment));
      try (intro; reflexivity); apply (proj2 (formula_free_agrees_refl M)))
    ltac:(intros []))).
  exact C.
Qed.

(** Широкий контракт ложен на конкретной программе, несмотря на выполнение
    прежнего символического инварианта и условия корректности matching. *)
Theorem counterexample_not_ranked_symbolic_invariant_wide :
  ~ ranked_symbolic_invariant_wide CI.ci_rule CI.ci_program.
Proof.
  intro Wide.
  rewrite <- CF.counterexample_rule_equal,
    <- CF.counterexample_program_equal in Wide.
  destruct CS.counterexample_semantic_all_executions as
    (WF & Inv & Matching & Model & Scoped & Semantic & NoAnswer).
  destruct CF.counterexample_execution_exists as [tr Run].
  destruct (ranked_wide_kripke_completeness Empty_set
    (CE.ce_context 0) closed_environment 0 CE.ce_rule CE.ce_initial
    (fun x => LVar x) tr WF Inv Wide Matching Model Scoped
    counterexample_open_identity_valid Run) as [out [Answer _]].
  apply (NoAnswer tr Run). now exists out.
Qed.

Print Assumptions counterexample_open_identity_valid.
Print Assumptions counterexample_not_ranked_symbolic_invariant_wide.
