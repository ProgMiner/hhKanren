From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemanticsContext Pure.PureSemanticsBounded
  Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness Pure.Search.PureSearchFairness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.Search.RuleSearchBridge Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction Rule.Derived.RuleDerivedUniform.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RS := RuleSearch.
Module RSound := RuleSearchBridge.
Module PS := PureSearch.
Module PI := PureSearchInvariants.
Module UR := RuleReductionSyntacticUniformReduction.

(** * Семантическая корректность фактического ответа Rule-поиска

    Исходная секвенция состоит из цели, её окружения связанных имён и
    контекста замыканий программных формул. Перевод [RuleTranslation]
    сопоставляет ей чистую секвенцию: конструкция [rule] становится
    конъюнкцией запроса и импликации с локально добавленным законом.
    Истинность перевода эквивалентна истинности исходной Rule-формулы.

    Здесь рассматривается произвольная модель Крипке, а не только модель
    Эрбрана. [valuation_in] требует, чтобы значения всех логических,
    eigen- и связанных переменных принадлежали области выбранного мира.
    Логическая подстановка сопоставляет переменным runtime-термы; оценка
    Крипке сопоставляет переменным элементы носителя модели. Применение
    подстановки к оценке сначала вычисляет эти термы в исходной оценке.

    [RuleDerivedUniform] снимает локальное обязательство сведения: для
    заданных исполнений один чистый ответ выбирается до квантора по всем
    допустимым по уровням подстановкам, моделирующим хранилище Rule-ответа.
    [represents_below] выражает представление такой подстановки чистым
    ответом через остаточную подстановку только ниже исходного счётчика.
    Этот результат опирается на полноту чистого поиска, но не утверждает
    полноту Rule-поиска.

    Ниже строится чистое исполнение и используется его семантическая
    корректность. Согласие оценок ниже старой границы и на всех
    eigen-переменных позволяет вернуть истинность контекста и цели к
    первоначальной оценке. Равенство оценок на новых логических именах
    не требуется и не утверждается. *)

(** Нормальная подстановка сохраняет ограничения уровней хранилища. *)
Lemma normal_substitution_scoped : forall s (N : store_normalizes s),
  scoped_store s -> scoped_instance (normal_substitution s N).
Proof.
  intros s N Sc x.
  destruct (scoped_store_normal_forms s Sc N x) as [u [H U]].
  rewrite (normal_deterministic s (LVar x) (normal_substitution s N x) u
    (normal_substitution_correct s N x) H).
  exact U.
Qed.

(** Синтаксическая подстановка в допустимую оценку сохраняет допустимость:
    значения её runtime-термов принадлежат области мира, а значения
    eigen-переменных и связанных имён остаются прежними. *)
Lemma substituted_valuation_admissible : forall (M : kripke_model) B w
    (rho : valuation M B) sigma,
  valuation_in M w rho ->
  valuation_in M w (substituted_valuation M rho sigma).
Proof.
  intros M B w rho sigma [L [E D]]; split; [|split]; simpl.
  - intro x. exact (eval_runtime_in_domain M B w rho (sigma x)
      (conj L (conj E D))).
  - exact E.
  - exact D.
Qed.

(** Синтаксическая модель хранилища задаёт реализующую его оценку Крипке:
    уравнения подстановки интерпретируются вычислением runtime-термов. *)
Lemma store_model_realizes : forall (M : kripke_model) B
    (rho : valuation M B) sigma s,
  store_model sigma s -> realizes M (substituted_valuation M rho sigma) s.
Proof.
  intros M B rho sigma s H x t L.
  change (eval_runtime M rho (sigma x) =
    eval_runtime M (substituted_valuation M rho sigma) t).
  rewrite <- eval_runtime_instance, (H x t L). reflexivity.
Qed.

(** Контекст Rule — список замыканий программных формул с окружениями.
    Он истинен, когда каждая формула истинна при оценке связанных имён
    вычислением её собственного окружения в исходной оценке. *)
Definition rule_forces_context (M : kripke_model) w
    (rho : valuation M Empty_set) (ctx : RF.context) : Prop :=
  Forall (fun c =>
    RT.rule_forces_clause M w
      (environment_valuation M rho (RF.closure_env c))
      (RF.closure_clause c)) ctx.

(** Поэлементный перевод сохраняет истинность контекста в обе стороны:
    окружения не меняются, а истинность каждой программной формулы
    переносится по семантической теореме перевода. *)
Lemma translate_context_semantics : forall M w rho ctx,
  forces_context M w rho (RSound.translate_context ctx) <->
  rule_forces_context M w rho ctx.
Proof.
  intros M w rho ctx. unfold RSound.translate_context, rule_forces_context.
  induction ctx as [|c ctx IH]; simpl.
  - split; constructor.
  - unfold forces_context in *. simpl.
    rewrite Forall_cons_iff, Forall_cons_iff, IH.
    unfold forces_closure, RSound.translate_closure; simpl.
    rewrite (proj2 (RT.translate_semantics M)). tauto.
Qed.

(** Фактический ответ корректного листа семантически корректен в любой
    модели Крипке: если оценка допустима в мире, реализует выходное
    хранилище и делает исходный контекст истинным, то выходное состояние
    корректно, входное хранилище реализовано и исходная цель истинна.

    Идея доказательства: структурная корректность строит чистое исполнение,
    а равномерное покрытие выбирает в нём один ответ. Применяя покрытие к
    нормальной подстановке Rule-ответа, получаем остаточную подстановку,
    моделирующую чистое хранилище. Она задаёт допустимую оценку, согласную
    с исходной на логических именах ниже [next_id s] и на всех
    eigen-переменных. Корректность чистого поиска и ограниченный перенос
    истинности возвращают результат к исходной секвенции; семантика перевода
    восстанавливает Rule-цель. Расширение хранилища даёт реализацию входа.
    Ни чистый ответ, ни остаточная подстановка не предполагаются извне.
    Это корректность уже наблюдённого ответа, не существование ответа и не
    полнота Rule-поиска. *)
Theorem rule_execution_semantic_sound : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s out
    (trace : @stream RS.label) (M : kripke_model) w
    (rho : valuation M Empty_set),
  RS.leaf_wf ctx env level g s ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) trace ->
  in_stream (RS.RAnswer out) trace ->
  valuation_in M w rho -> realizes M rho (store out) ->
  rule_forces_context M w rho ctx ->
  RS.state_wf out /\ realizes M rho (store s) /\
  RT.rule_forces_goal M w (environment_valuation M rho env) g.
Proof.
  intros B ctx env level g s out trace M w rho W Ex In V Real Context.
  pose proof (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_iff
    (RS.RLeaf ctx env level g s) out trace Ex) In) as Em.
  destruct (UR.emits_has_bound _ _ Em) as [fuel EmBound].
  destruct (UR.bounded_leaf_answer_safe _ _ _ _ _ _ _ _ W EmBound)
    as [OutW Count].
  destruct OutW as [Fresh [Norm Scoped]].
  pose proof (RSound.rule_leaf_wf_translate B ctx env level g s W) as PW.
  destruct (PureSearchFairness.structural_execution_exists
    (PS.Leaf (RSound.translate_context ctx) env level (RT.translate_goal g) s)
    (next_id s)
    (PI.leaf_structural_initial (RSound.translate_context ctx) env level
      (RT.translate_goal g) s PW)) as [tr PEx].
  destruct (UR.rule_execution_uniform_answer_coverage
    RuleDerivedUniform.concrete_forward_uniform_complete
    B ctx env level g s out trace tr W Ex In PEx) as [pout [PIn Cover]].
  destruct (PureSearchSoundness.executes_answer_reaches tr pout PIn _ PEx)
    as [u [next [Reach Step]]].
  destruct (PureSearchSoundness.leaf_answer_sound M B
    (RSound.translate_context ctx) env level (RT.translate_goal g) s
    u pout next PW Reach Step) as [POutW Den].
  destruct POutW as [_ [PNorm PScoped]].
  destruct (represents_below_residual (next_id s)
    (normal_substitution (store out) Norm) pout PNorm
    (Cover _ (normal_substitution_scoped _ Norm Scoped)
      (normal_substitution_is_model _ Norm)))
    as [tau [TauScoped [TauModel Same]]].
  assert (Agree : forall x, fst x < next_id s ->
    logical_value M rho x =
    logical_value M (substituted_valuation M rho tau) x).
  { intros x X. simpl. rewrite <- (Same x X).
    symmetry. apply normalized_valuation_agrees. exact Real. }
  assert (Eig : forall x, eigen_value M rho x =
    eigen_value M (substituted_valuation M rho tau) x).
  { reflexivity. }
  assert (PC : forces_context M w (substituted_valuation M rho tau)
    (RSound.translate_context ctx)).
  { apply (proj1 (bounded_context_semantics M _ w rho
      (substituted_valuation M rho tau) (next_id s) level
      (proj1 (proj2 PW)) Agree Eig)).
    apply (proj2 (translate_context_semantics M w rho ctx)). exact Context. }
  destruct (PureSearchSoundness.executes_answer_sound M B
    (RSound.translate_context ctx) env level (RT.translate_goal g) s tr pout
    w (substituted_valuation M rho tau) PW PEx PIn
    (substituted_valuation_admissible M Empty_set w rho tau V)
    (store_model_realizes M Empty_set rho tau (store pout) TauModel) PC)
    as [_ [_ Goal]].
  split; [exact (conj Fresh (conj Norm Scoped))|].
  split.
  - destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
      (RS.RLeaf ctx env level g s) out trace Ex) In) as [v [n [R S]]].
    pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends
      B ctx env level g s v out n R S) as Ext.
    intros x t L. apply Real, Ext, L.
  - apply (proj1 (proj1 (RT.translate_semantics M) B g w _)).
    apply (proj2 (bounded_goal_semantics M B (RT.translate_goal g) env w rho
      (substituted_valuation M rho tau) (next_id s) level
      (proj2 (proj2 (proj2 PW))) (proj1 (proj2 (proj2 PW))) Agree Eig)).
    exact Goal.
Qed.
