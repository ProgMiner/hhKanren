From Stdlib Require Import List Lia.
Require Import Terms Store Pure.PureFormulas
  HM.Program.HMProgram HM.Positions.HMPositionsFamily
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module RSI := RuleSearchInvariants.
Module FI := RuleMatchingSyntaxFullInvariant.
Module RP := RulePreparation.

Require Import HM.Positions.HMPositionsRawContext.
Require Import tests.HMPositionsFamilyHistory.
Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsIndexedFixedRule.
Require Import Substitution.SubstitutionCanonical.

(** * Специализации старого семейства с фиксированным корнем *)

(** Единственная предпосылка о запросе корня — его исходная корректность;
    она не требует синтаксической замкнутости выражения. *)
Lemma hm_raw_root_wf : forall e t old level alpha rho,
    RF.goal_wf old level (hm_query e t) ->
    hm_raw_position_wf
      (Guided_indexed_goal Empty_set hm_context closed_environment old level
        alpha rho (hm_query e t)).
Proof.
  intros e t old level alpha rho Goal.
  split; [apply hm_raw_program_wf|].
  split; [intros []|exact Goal].
Qed.

(** Из корректного исходного запроса сырая корректность наследуется всеми
    достижимыми индексированными позициями, без условия успешности поиска. *)
Theorem hm_raw_reachable_wf :
    forall e t old level alpha rho,
    RF.goal_wf old level (hm_query e t) ->
    forall p, hm_indexed_family e t old level alpha rho p ->
      hm_raw_position_wf p.
Proof.
  intros e t old level alpha rho Root p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - now apply hm_raw_root_wf.
  - eapply hm_raw_step_wf; eauto.
Qed.

(** До выделения логической переменной текущий полный контекст ограничен
    её идентификатором; переход [exists] не изменяет этот контекст. *)
Corollary hm_raw_reachable_exists_preallocation :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (g : RF.goal (option B)),
    RF.goal_wf root_old root_level (hm_query e t) ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GExists g)) ->
    RF.context_wf old level ctx.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho g Root Reach.
  exact (proj1 (hm_raw_reachable_wf e t root_old root_level root_alpha
    root_rho Root _ Reach)).
Qed.

(** Непосредственно перед типовой ячейкой достижимого [let] полный
    контекст ограничен её идентификатором [S old]; тот же контекст
    сохраняется в полученной после выделения позиции [rule]. *)
Corollary hm_raw_reachable_let_preallocation :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment (option (option (option (option B)))))
      old level alpha rho,
    RF.goal_wf root_old root_level (hm_query e t) ->
    symbolic_canonical_shape root_old root_alpha ->
    scoped_instance rho ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env old level alpha rho hm_indexed_let_body) ->
    RF.context_wf (S old) (S level) ctx /\
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _
        ctx
        (extend_environment (LVar (S old, S level))
          (extend_environment (EVar (old, S level)) env))
        (S (S old)) (S level) alpha rho
        (RF.GRule (typeof v5 v3 v0) 1
          (typeof v6 v4 v0) (binding_fact v2 v0)
          (typeof v4 (hcons v1 v3) v2))).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho Root Canon Scope Reach.
  pose proof (hm_raw_reachable_wf e t root_old root_level root_alpha root_rho
    Root _ Reach) as [Context _].
  split.
  - eapply RSI.context_wf_mono with (n := old) (level := level);
      [lia|lia|exact Context].
  - destruct (hm_family_reachable_let_fresh_rhs e t root_old root_level
      root_alpha root_rho B ctx env old level alpha rho Canon Scope Reach)
      as [Rule _]. exact Rule.
Qed.
