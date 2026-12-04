From Stdlib Require Import List Lia Arith.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalTelescope
  HM.Positions.HMPositionsFamily HM.Positions.HMPositionsSaved
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.

Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsSavedHistory.
Require Import Substitution.SubstitutionCanonical.

(** * Конструктивная посылочная часть индексированного HM-контракта *)

(** Для любого чистого рангового вывода запроса допустимо выбрать саму
    целевую оценку в качестве [pi], а тождество — в качестве остатка.
    Высота и ранг не меняются; граница увеличивается при необходимости.
    Лемма не утверждает универсального покрытия последующих ответов. *)
Theorem hm_indexed_query_witness :
    forall B (q : RF.goal B) (ctx : RF.context) (env : environment B)
      old n level alpha rho bound hq rq rk,
    scoped_instance rho ->
    guided_absorbs rho alpha ->
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho (marked_translate_goal q)) ->
    exists pi delta bpi hpi rpi,
      scoped_instance pi /\ scoped_instance delta /\
      old + n <= bpi /\ rpi < S (Nat.max rq rk) /\
      guided_absorbs pi alpha /\
      SI.symbolic_factor (old + n) rho pi delta /\
      ranked_uniform hpi rpi bpi level
        (marked_solution_context pi (marked_translate_context ctx)) B
        (solution_environment pi env)
        (marked_solution_goal pi (marked_translate_goal q)).
Proof.
  intros B q ctx env old n level alpha rho bound hq rq rk Scoped Abs Query.
  exists rho, (fun x => LVar x), (Nat.max bound (old + n)), hq, rq.
  repeat split; auto using scoped_identity.
  - lia.
  - lia.
  - intros x _. apply subst_logical_identity.
  - eapply (proj1 ranked_bound_mutual); [exact Query|]. lia.
Qed.

(** На любой достижимой позиции HM-правила с запросом типизации одна
    и та же старая среда используется и в захваченном контексте, и в
    каноническом входе запроса. Чистый запрос имеет явного scoped-свидетеля
    [pi] с факторизацией цели на всей области до [old + n].

    Универсальная часть локального контракта для всех [mu] и [gamma]
    здесь не предполагается и не выводится: для неё необходимо отдельно
    связать фактическую производную с принципиальной моделью ограничений. *)
Theorem hm_reachable_indexed_rule_query_witness :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho (arg : term B)
      n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k bound hq rq rk,
    symbolic_canonical_shape root_old root_alpha ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho
        (RF.GRule (RF.GAtom hm_typeof arg) n a d k)) ->
    scoped_instance rho -> guided_absorbs rho alpha ->
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (RF.GAtom hm_typeof arg))) ->
    exists names locals key b typ value result pi delta bpi hpi rpi,
      ctx = locals ++ hm_context /\
      hm_family_origin_stack names locals /\
      d = binding_fact (BVar (RuleFormulas.binders_outer n b)) typ /\
      env b = EVar key /\
      subst_logical alpha (apply_bound_env env arg) =
        args3 value (hm_names names) result /\
      hm_saved_goal (key :: names) None env alpha k /\
      scoped_instance pi /\ scoped_instance delta /\
      old + n <= bpi /\ rpi < S (Nat.max rq rk) /\
      guided_absorbs pi alpha /\ SI.symbolic_factor (old + n) rho pi delta /\
      ranked_uniform hpi rpi bpi level
        (marked_solution_context pi (marked_translate_context ctx)) B
        (solution_environment pi env)
        (marked_solution_goal pi
          (marked_translate_goal (RF.GAtom hm_typeof arg))).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho arg n a d k bound hq rq rk Canon Reach Scoped Abs Query.
  destruct (hm_saved_reachable_rule_typeof_capture e t root_old root_level
    root_alpha root_rho B ctx env old level alpha rho arg n a d k Canon Reach)
    as (names & locals & key & b & typ & value & result &
      Context & Origin & Shape & Key & Saved & Continue).
  destruct (hm_indexed_query_witness B (RF.GAtom hm_typeof arg) ctx env
    old n level alpha rho bound hq rq rk Scoped Abs Query)
    as (pi & delta & bpi & hpi & rpi & Witness).
  exists names, locals, key, b, typ, value, result, pi, delta, bpi, hpi, rpi.
  repeat split; auto. all: try solve [tauto].
Qed.
