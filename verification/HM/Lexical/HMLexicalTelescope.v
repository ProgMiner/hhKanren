From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Lexical.HMLexicalStack
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.

(** * Открытие заключения [binding] под телескопом [rule] *)

(** Имя внешнего окружения, поднятое через все связующие телескопа. *)
Definition hm_telescope_outer {B} (n : nat) : B -> RF.binders n B :=
  RF.binders_outer n.

(** Открытие произвольного числа имён не меняет внешнее имя ключа
    заключения. Тип может зависеть от любых открываемых имён и открывается
    с произвольными runtime-термами, включая значение по умолчанию. *)
Lemma hm_telescope_open_binding :
    forall n B (b : B) (typ : term (RF.binders n B)) dflt ts,
    exists typ' : term B,
      RI.open_telescope_clause dflt ts n
        (binding_fact (BVar (hm_telescope_outer n b)) typ) =
      binding_fact (BVar b) typ'.
Proof.
  induction n as [|n IH]; intros B b typ dflt ts.
  - exists typ. reflexivity.
  - cbn [RI.open_telescope_clause hm_telescope_outer RF.binders_outer].
    change (exists typ' : term B,
      RI.open_telescope_clause dflt (tl ts) n
        (binding_fact (BVar (hm_telescope_outer n b))
          (RI.rename_open_term (fun x => x) (hd dflt ts) typ)) =
      binding_fact (BVar b) typ').
    apply IH.
Qed.

(** Символическая подготовка раскрывает именно указанное заключение;
    matcher может вернуть любую допустимую таблицу, но ключ заключения
    остаётся внешним связанным именем исходного окружения. *)
Lemma hm_prepare_open_binding :
    forall B (env : environment B) old level alpha (q : RF.goal B) n
      (a : RF.goal (RF.binders n B)) b
      (typ : term (RF.binders n B)) vs a' d' matching,
    RulePreparationSymbolic.symbolic_prepare old level alpha env q n a
      (binding_fact (BVar (hm_telescope_outer n b)) typ) =
        Some (vs, a', d', matching) ->
    exists typ' : term B, d' = binding_fact (BVar b) typ'.
Proof.
  intros B env old level alpha q n a b typ vs a' d' matching Prepare.
  unfold RulePreparationSymbolic.symbolic_prepare in Prepare.
  destruct (RuleMatchingSyntax.match_goal_full
    closed_environment RulePreparation.empty_binder_eq
    (Terms.symbolic_fresh old level n)
    (RulePreparationDerive.sigma_subst_goal alpha
      (RulePreparation.close_goal env
        (RI.open_telescope_goal (Cst 0)
          (map LVar (Terms.symbolic_fresh old level n)) n a)))
    (RulePreparationDerive.sigma_subst_goal alpha
      (RulePreparation.close_goal env q)) StoreImpl.empty)
    eqn:Match; try discriminate.
  inversion Prepare; subst.
  apply hm_telescope_open_binding.
Qed.

(** Для фактической производной подготовленного заключения сохраняется
    тот же eigen-ключ в замыкании после произвольной оценки. Полный старый
    контекст [ctx] передаётся в обобщение без проекции. *)
Theorem hm_prepared_binding_derived_lexical :
    forall B (env : environment B) old level alpha (q : RF.goal B) n
      (a : RF.goal (RF.binders n B)) b
      (typ : term (RF.binders n B)) vs a' d' matching
      key theta beta ctx,
    env b = EVar key ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env q n a
      (binding_fact (BVar (hm_telescope_outer n b)) typ) =
        Some (vs, a', d', matching) ->
    hm_lexical_fact_tree key (solution_environment beta env)
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived theta
          (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx))).
Proof.
  intros B env old level alpha q n a b typ vs a' d' matching
    key theta beta ctx Key Prepare.
  destruct (hm_prepare_open_binding _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Prepare) as [typ' Open].
  subst d'.
  eapply hm_symbolic_derived_lexical_fact; [|exact Key].
  apply hm_binding_fact_is_binder_tree.
Qed.

(** Заключение непосредственно вложенного в [type_let] правила — частный
    случай общего телескопа: [v2] обозначает eigen-имя из окружения, а
    [v0] — открываемый типовой параметр. Утверждение касается настоящих
    [q], [a] и [d] исходной программы и не требует вывода запроса. *)
Theorem hm_type_let_prepared_derived_lexical :
    forall B (env : environment
      (option (option (option (option (option (option B)))))))
      old level alpha vs a' d' matching key theta beta ctx,
    env (Some None) = EVar key ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env
      (typeof v5 v3 v0) 1 (typeof v6 v4 v0) (binding_fact v2 v0) =
        Some (vs, a', d', matching) ->
    let derived :=
      {| RF.closure_binders :=
           option (option (option (option (option (option B)))));
         RF.closure_clause :=
           SG.symbolic_derived theta
             (fun x => StoreImpl.lookup x matching)
             env (typeof v5 v3 v0) a' d' vs ctx;
         RF.closure_env := env |} in
    hm_lexical_fact_tree key
      (solution_environment beta (RF.closure_env derived))
      (marked_solution_clause beta
        (marked_translate_clause (RF.closure_clause derived))).
Proof.
  intros B env old level alpha vs a' d' matching key theta beta ctx
    Key Prepare. cbn zeta.
  eapply hm_prepared_binding_derived_lexical with
    (n := 1) (a := typeof v6 v4 v0) (b := Some None) (typ := v0);
    [exact Key|exact Prepare].
Qed.

(** После настоящих переходов [forall] и [exists] ключ раскрывается из
    замыкания определением окружения. Следовательно, его совпадение с
    eigen-именем не добавляется отдельной предпосылкой. *)
Corollary hm_type_let_eigen_derived_lexical :
    forall B (env : environment
      (option (option (option (option B)))))
      old level alpha vs a' d' matching theta beta ctx,
    let env' :=
      extend_environment (LVar (S old, S level))
        (extend_environment (EVar (old, S level)) env) in
    RulePreparationSymbolic.symbolic_prepare (S (S old)) (S level) alpha env'
      (typeof v5 v3 v0) 1 (typeof v6 v4 v0) (binding_fact v2 v0) =
        Some (vs, a', d', matching) ->
    hm_lexical_fact_tree (old, S level) (solution_environment beta env')
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived theta
          (fun x => StoreImpl.lookup x matching) env'
          (typeof v5 v3 v0) a' d' vs ctx))).
Proof.
  intros B env old level alpha vs a' d' matching theta beta ctx.
  cbn zeta. intros Prepare.
  eapply hm_type_let_prepared_derived_lexical;
    [reflexivity|exact Prepare].
Qed.
