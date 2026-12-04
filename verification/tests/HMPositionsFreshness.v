From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.SubstitutionNormal
  Pure.PureFormulas HM.Constraints.HMConstraintsLinear
  Rule.Derived.RuleDerivedGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Rule.RuleFormulas Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationSymbolicGeneralization Rule.Search.RuleSearch.
Require Import Rule.Preparation.RulePreparation.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module SG := RulePreparationSymbolicGeneralization.
Module RS := RuleSearch.

(** * Свежесть фактического ответа относительно полного HM-контекста

    В отличие от свежести ячейки при выделении, здесь проверяется
    нормальная подстановка после фактического [RS.step] с [RAnswer].
    Утверждение условно по успешной подготовке и этому ответу: оно
    не строит ответ и не опирается на направляющий инвариант. *)

(** Успешная подготовка возвращает точный список исходной аллокации,
    включая уровни; для этого не требуется существования ответа запроса. *)
Lemma hm_actual_prepare_allocated_vs :
    forall B level (s : state) (S : store_normalizes (store s))
      (env : environment B) (q : RF.goal B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      vs a' d' matching prepared,
    RP.prepare level s S env q n a d =
      Some (vs, a', d', matching, prepared) ->
    vs = variable_block (next_id s) level n.
Proof.
  intros B level s S env q n a d vs a' d' matching prepared Prepare.
  rewrite symbolic_fresh_allocate.
  unfold RP.prepare in Prepare.
  destruct (RP.allocate_fresh level n s) as [xs st] eqn:E.
  cbn in Prepare.
  repeat match type of Prepare with
  | context [match ?x with Some _ => _ | None => _ end] => destruct x
  end; try discriminate.
  inversion Prepare. reflexivity.
Qed.

(** При успешной подготовке и действительном конечном ответе нормальная
    подстановка ответа имеет точный frame для исходного диапазона, а [vs]
    не пересекается с поддержкой полного контекста. Предполагаются свежесть
    состояния и корректность цели, окружения и контекста. [ctx] может
    содержать вложенные локальные законы: обход охватывает всю формулу FOHH. *)
Theorem hm_actual_query_frame_and_context_fresh :
    forall B level (s : state) (S : store_normalizes (store s))
      (env : environment B) (ctx : RF.context) (q : RF.goal B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      (k : RF.goal B) vs a' d' matching prepared u out next
      (Sout : store_normalizes (store out)),
    RP.prepare level s S env q n a d =
      Some (vs, a', d', matching, prepared) ->
    fresh_state s -> RF.goal_wf (next_id s) level q ->
    environment_wf (next_id s) level env ->
    RF.context_wf (next_id s) level ctx ->
    RS.tree_reaches (RS.RLeaf ctx env level q prepared) u ->
    RS.step u (RS.RAnswer out) next ->
    guided_fresh_frame (next_id s) n level
      (normal_substitution (store out) Sout) /\
    forall x, In x vs ->
      ~ In x (SG.symbolic_context_support
        (normal_substitution (store out) Sout) ctx).
Proof.
  intros B level s S env ctx q n a d k vs a' d' matching prepared u out next
    Sout Prepare State Query Env Context Reach Step.
  split.
  - eapply guided_actual_query_fresh_frame; eauto.
  - intros x InVs.
    rewrite (SG.symbolic_context_support_normal (store out) Sout ctx).
    exact (proj2 (query_answer_free_norm_fresh B level s S env ctx q n a d k
      vs a' d' matching prepared u out next Sout
      Prepare State Query Env Context Reach Step x InVs)).
Qed.

(** В частности, фактический список закрытия не захватывает свободных
    имён ни одного замыкания полного контекста, в том числе вложенного
    локального закона. Для символического заключения используется именно
    фактическая нормальная подстановка ответа и matcher подготовки. *)
Theorem hm_actual_query_excludes_local_support :
    forall B level (s : state) (S : store_normalizes (store s))
      (env : environment B) (ctx : RF.context) (q : RF.goal B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      (k : RF.goal B) vs a' d' matching prepared u out next
      (Sout : store_normalizes (store out)) c x,
    RP.prepare level s S env q n a d =
      Some (vs, a', d', matching, prepared) ->
    fresh_state s -> RF.goal_wf (next_id s) level q ->
    environment_wf (next_id s) level env ->
    RF.context_wf (next_id s) level ctx ->
    RS.tree_reaches (RS.RLeaf ctx env level q prepared) u ->
    RS.step u (RS.RAnswer out) next ->
    In c ctx ->
    In x (SG.symbolic_clause_support (normal_substitution (store out) Sout)
      (RF.closure_env c) (RF.closure_clause c)) ->
    ~ In x (hm_symbolic_quantified (normal_substitution (store out) Sout)
      (fun y => StoreImpl.lookup y matching) env q a' d' vs ctx).
Proof.
  intros B level s S env ctx q n a d k vs a' d' matching prepared u out next
    Sout c x Prepare State Query Env Context Reach Step Member Support.
  destruct (hm_actual_query_frame_and_context_fresh B level s S env ctx q n
    a d k vs a' d' matching prepared u out next Sout
    Prepare State Query Env Context Reach Step) as [Frame Fresh].
  eapply hm_symbolic_quantified_excludes_local; eauto.
Qed.
