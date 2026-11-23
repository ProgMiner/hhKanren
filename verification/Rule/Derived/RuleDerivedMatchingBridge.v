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

Require Export Rule.Derived.RuleDerivedActualWitnesses.

Require Export Rule.Derived.RuleDerivedEnvironmentUniform.

(** * Перевод подстановок и сопоставления в чистые формулы *)

(** Структурный перевод коммутирует с раскрытием связанных имён во всех
    формулах. Вложенный [GRule] использует натуральность охраны и телескопа. *)
Theorem full_env_translate_formulas :
  (forall B (g : RF.goal B), forall C (f : B -> term C),
    RT.translate_goal (RP.subst_binders_goal f g) =
    full_env_goal f (RT.translate_goal g)) /\
  (forall B (d : RF.clause B), forall C (f : B -> term C),
    RT.translate_clause (RP.subst_binders_clause f d) =
    full_env_clause f (RT.translate_clause d)).
Proof.
  apply RF.formula_mutual_ind; intros; simpl;
    try reflexivity; try solve [f_equal; eauto].
  rewrite full_env_law.
  repeat f_equal; eauto.
Qed.

(** Полное раскрытие окружения коммутирует с открытием всего телескопа:
    соответствие значений задаётся порядком [nth], как в исполнении закона. *)
Lemma full_env_law_telescope :
  forall n B (g : RF.goal (RF.binders n B)) (e : environment B) dflt ts,
    full_env_goal e
      (RT.translate_goal (RuleInstantiation.open_telescope_goal dflt ts n g)) =
    full_env_goal
      (law_binders_environment n (fun i => nth i ts dflt) e)
      (RT.translate_goal g).
Proof.
  induction n as [|n IH]; intros B g e dflt ts.
  - reflexivity.
  - cbn [RuleInstantiation.open_telescope_goal].
    rewrite IH.
    unfold RuleInstantiation.open_goal.
    rewrite (proj1 pure_open_translate), (proj1 full_env_close_open).
    apply (proj1 full_env_formulas_pointwise).
    intros [b|]; cbn [RuleReductionSyntacticBridge.env_of_pmap
      law_binders_environment extend_environment].
    + apply law_binders_environment_pointwise. intros i I.
      destruct ts as [|v ts]; [destruct i|]; reflexivity.
    + destruct ts; reflexivity.
Qed.

(** Равномерный вывод перевода произвольной FOHH-цели сохраняется и
    отражается при раскрытии внешнего окружения. *)
Corollary full_rule_close_uniform :
  forall B (g : RF.goal B) n l D (e : environment B),
  context_wf n l D -> environment_wf n l e ->
  goal_wf n l (RT.translate_goal g) ->
  (uniform n l D B e (RT.translate_goal g) <->
   uniform n l D Empty_set closed_environment
     (RT.translate_goal (RP.close_goal e g))).
Proof.
  intros B g n l D e CW EW GW.
  unfold RP.close_goal.
  rewrite (proj1 full_env_translate_formulas B g Empty_set e).
  exact (proj1 full_env_close_uniform n l D B e (RT.translate_goal g)
    CW EW GW).
Qed.

(** Два независимых обхода runtime-подстановки совпадают на полном
    синтаксисе, включая программные формулы и вложенные правила. *)
Lemma full_match_substitution_agrees :
  (forall B (g : RF.goal B) rho,
    RuleMatchingSyntaxFormulas.sigma_subst_goal rho g =
    RD.sigma_subst_goal rho g) /\
  (forall B (d : RF.clause B) rho,
    RuleMatchingSyntaxFormulas.sigma_subst_clause rho d =
    RD.sigma_subst_clause rho d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl; try reflexivity;
    f_equal; auto.
Qed.

(** Перевод полного формульного образа коммутирует с одновременной
    runtime-подстановкой. Связанные имена и телескопы остаются типизированными. *)
Lemma full_match_translate_substitution :
  (forall B (g : RF.goal B) rho,
    RT.translate_goal (RuleMatchingSyntaxFormulas.sigma_subst_goal rho g) =
    solution_goal rho (RT.translate_goal g)) /\
  (forall B (d : RF.clause B) rho,
    RT.translate_clause (RuleMatchingSyntaxFormulas.sigma_subst_clause rho d) =
    solution_clause rho (RT.translate_clause d)).
Proof.
  split; intros.
  - rewrite (proj1 full_match_substitution_agrees).
    apply (proj1 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
  - rewrite (proj2 full_match_substitution_agrees).
    apply (proj2 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
Qed.

(** Равенство фактической посылки и запроса после ответа сохраняется
    переводом в чистый синтаксис для всех форм исходной FOHH-цели. *)
Lemma prepare_answer_match_translated :
  forall B (ctx : RF.context) level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B))
    vs a' d' sigma prepared u out next
    (Sout : store_normalizes (store out)) tau,
  RP.prepare level s S env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  fresh_state s ->
  RuleSearch.tree_reaches (RuleSearch.RLeaf ctx env level q prepared) u ->
  RuleSearch.step u (RuleSearch.RAnswer out) next ->
  solution_goal
    (fun x => instance tau (normal_substitution (store out) Sout x))
    (solution_goal (Matching.Matching.match_image vs sigma)
      (RT.translate_goal (RP.close_goal env a'))) =
  solution_goal
    (fun x => instance tau (normal_substitution (store out) Sout x))
    (RT.translate_goal (RP.close_goal env q)).
Proof.
  intros B ctx level s S env q n a d vs a' d' sigma prepared u out next
    Sout tau Prep Fresh Reach Step.
  pose proof (prepare_answer_match_witnesses B ctx level s S env q n a d
    vs a' d' sigma prepared u out next Sout tau Prep Fresh Reach Step) as E.
  apply (f_equal (@RT.translate_goal Empty_set)) in E.
  now rewrite !((proj1 full_match_translate_substitution) Empty_set) in E.
Qed.

(** Тот же мост для конечного состояния, расширяющего промежуточный ответ:
    нормальная подстановка берётся именно из конечного состояния. *)
Lemma prepare_mid_final_match_translated :
  forall B (ctx : RF.context) level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B))
    vs a' d' sigma prepared mid out
    (Sout : store_normalizes (store out)) tau,
  RP.prepare level s S env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  fresh_state s ->
  RuleReductionSyntacticTrace.emits (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
  solution_goal
    (fun x => instance tau (normal_substitution (store out) Sout x))
    (solution_goal (Matching.Matching.match_image vs sigma)
      (RT.translate_goal (RP.close_goal env a'))) =
  solution_goal
    (fun x => instance tau (normal_substitution (store out) Sout x))
    (RT.translate_goal (RP.close_goal env q)).
Proof.
  intros B ctx level s S env q n a d vs a' d' sigma prepared mid out Sout tau
    Prep Fresh Emits Ext.
  pose proof (prepare_mid_final_match_witnesses B ctx level s S env q n a d
    vs a' d' sigma prepared mid out Sout tau Prep Fresh Emits Ext) as E.
  apply (f_equal (@RT.translate_goal Empty_set)) in E.
  now rewrite !((proj1 full_match_translate_substitution) Empty_set) in E.
Qed.

