From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge Rule.Search.RuleSearchBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Search.Invariants.RuleSearchInvariantsSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.Invariants.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

Require Export Rule.Derived.RuleDerivedTelescope.

Require Import Rule.Derived.RuleDerivedActualWitnesses.
Require Import tests.RuleDerivedCutExamples.

(** Нельзя отождествлять свидетель закрытого имени с результатом применения
    подстановки свидетелей после нормализации: [rho] уже заменила само имя
    константой, тогда как раскрытие закрытого имени возвращает свидетель.
    Это контрпример к перестановке операций, а не к forward-теореме. *)
Example closed_witness_after_normalization_differs :
  let x := (0, 0) in
  let tau := generalization_substitution 1 0 [x]
    (quantified_witness_assignment [x] [Cst 1]) in
  quantified_witness_assignment [x] [Cst 1] x = Cst 1 /\
  subst_logical tau ((fun _ => Cst 0) x) = Cst 0 /\
  quantified_witness_assignment [x] [Cst 1] x <>
    subst_logical tau ((fun _ => Cst 0) x).
Proof. simpl. repeat split; discriminate. Qed.

(** Расширение хранилища может внести имя в нормализованную поддержку
    программы: [mid] пусто, а в [out] переменная контекста связана с новым
    именем. Следовательно, свежесть поддержки на [mid] нельзя просто
    перенести на поддержку [out]. Это не контрпример к forward-теореме. *)
Example context_support_grows_after_store_extension :
  exists (Sout : store_normalizes
    (StoreImpl.set (1, 0) (LVar (0, 0)) StoreImpl.empty)),
    lookup_extends StoreImpl.empty
      (StoreImpl.set (1, 0) (LVar (0, 0)) StoreImpl.empty) /\
    ~ In (0, 0)
      (clause_logical_support
        (solution_clause (normal_substitution StoreImpl.empty
          derived_example_normalizes)
          (DAtom 0 (LVar (1, 0)) : clause Empty_set))) /\
    In (0, 0)
      (clause_logical_support
        (solution_clause
          (normal_substitution
            (StoreImpl.set (1, 0) (LVar (0, 0)) StoreImpl.empty) Sout)
          (DAtom 0 (LVar (1, 0)) : clause Empty_set))).
Proof.
  assert (S : store_normalizes
    (StoreImpl.set (1, 0) (LVar (0, 0)) StoreImpl.empty)).
  { intros v u L.
    destruct (variable_eq_dec v (1, 0)) as [->|N].
    - exists (LVar (0, 0)). eapply normal_bound.
      + apply StoreImpl.lookup_set_eq.
      + apply Normal_variable, Walk_free.
        rewrite StoreImpl.lookup_set_neq; [apply StoreImpl.lookup_empty|].
        discriminate.
    - rewrite StoreImpl.lookup_set_neq in L by exact N.
      rewrite StoreImpl.lookup_empty in L. discriminate. }
  exists S. split.
  - intros v u L. rewrite StoreImpl.lookup_empty in L. discriminate.
  - assert (E0 : normal_substitution StoreImpl.empty
      derived_example_normalizes (1, 0) = LVar (1, 0)).
    { exact (normal_substitution_free StoreImpl.empty
        (normal_substitution StoreImpl.empty derived_example_normalizes)
        (normal_substitution_correct StoreImpl.empty derived_example_normalizes)
        (1, 0) (StoreImpl.lookup_empty (1, 0))). }
    assert (E1 : normal_substitution
      (StoreImpl.set (1, 0) (LVar (0, 0)) StoreImpl.empty) S (1, 0) =
      LVar (0, 0)).
    { eapply normal_deterministic.
      - apply normal_substitution_correct.
      - eapply normal_bound.
        + apply StoreImpl.lookup_set_eq.
        + apply Normal_variable, Walk_free.
          rewrite StoreImpl.lookup_set_neq; [apply StoreImpl.lookup_empty|].
          discriminate. }
    cbn [solution_clause solution_term]. rewrite E0, E1.
    simpl. split; [intuition discriminate|auto].
Qed.

(** Схема ошибки повторной подстановки в запрос [P(z) ∨ P(x)]:
    после связи [z ↦ x] контекст содержит [P(x)]. Правильная параллельная
    замена [z ↦ x, x ↦ 1] сохраняет вывод левой ветви, тогда как повторная
    замена внутри образа [z] превращает обе ветви в недоказуемое [P(1)].
    Это локальный контрпример к транспорту, не к полной forward-теореме. *)
Example final_query_resubstitution_loses_proof :
  let fact :=
    {| closure_binders := Empty_set;
       closure_clause := DAtom 0 (LVar (0, 0));
       closure_env := closed_environment |} in
  uniform 2 0 [fact] Empty_set closed_environment
    (GOr (GAtom 0 (LVar (0, 0))) (GAtom 0 (Cst 1))) /\
  ~ uniform 2 0 [fact] Empty_set closed_environment
    (GOr (GAtom 0 (Cst 1)) (GAtom 0 (Cst 1))).
Proof.
  intros fact. split.
  - apply U_or_l. eapply U_atom with (c := fact).
    + simpl. auto.
    + unfold fact. simpl. apply UB_fact. reflexivity.
  - assert (NoConstant :
      ~ uniform 2 0 [fact] Empty_set closed_environment (GAtom 0 (Cst 1))).
    { intro U.
      destruct (herbrand_uniform_atomic_back 2 0 [fact] Empty_set
        closed_environment (GAtom 0 (Cst 1)) U) as [c [I Back]].
      simpl in I. destruct I as [E|[]]. subst c.
      unfold fact in Back. simpl in Back.
      pose proof (uniform_back_fact_head 2 0 [fact] Empty_set
        closed_environment 0 (LVar (0, 0)) 0 (Cst 1) Back) as E.
      discriminate E. }
    intro U.
    destruct (uniform_or_observation 2 0 [fact] Empty_set closed_environment
      (GOr (GAtom 0 (Cst 1)) (GAtom 0 (Cst 1))) U); contradiction.
Qed.

Print Assumptions context_support_grows_after_store_extension.

Print Assumptions final_query_resubstitution_loses_proof.
