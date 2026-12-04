From Stdlib Require Import List.
Require Import Terms Store Substitution.Substitution
  Rule.RuleFormulas Rule.Search.RuleSearch
  Rule.Search.Freshness.RuleSearchFreshness.

Module RF := RuleFormulas.
Module RS := RuleSearch.

(** * Исторический инвариант свежести

    Этот инвариант проверяет активные узлы, но не все данные, которые
    могут стать активными позже. Он сохранён для формулировки
    контрпримера в [RuleSearchFreshnessExamples]. *)

(** Проверяются формулы и окружение продолжения [GRule], но не выделенные
    имена и не образы подстановки сопоставления. *)
Definition rule_continuation_fresh (vs : list variable)
    (k : RS.rule_continuation) : Prop :=
  ctx_fresh vs (RS.rr_context k) /\
  env_fresh vs (RS.rr_env k) /\
  goal_fresh vs (RS.rr_query k) /\
  goal_fresh vs (RS.rr_open_premise k) /\
  clause_fresh vs (RS.rr_open_conclusion k) /\
  goal_fresh vs (RS.rr_continuation k).

(** Слабый инвариант проверяет обе ветви суммы, но у обычного произведения
    проверяет только левую ветвь, не сохранённое продолжение. *)
Fixpoint tree_fresh (vs : list variable) (t : RS.search_tree) : Prop :=
  match t with
  | RS.RLeaf ctx env level g s => leaf_fresh vs ctx env g s
  | RS.RSelect ctx rest level _ target s =>
      select_node_fresh vs ctx rest target s
  | RS.RBackchain ctx env level d _ target s =>
      backchain_node_fresh vs ctx env d target s
  | RS.RPrepare ctx env level q n a d k s =>
      prepare_node_fresh vs ctx env q n a d k s
  | RS.RSum lhs rhs => tree_fresh vs lhs /\ tree_fresh vs rhs
  | RS.RProduct lhs _ => tree_fresh vs lhs
  | RS.RRuleProduct lhs k =>
      tree_fresh vs lhs /\ rule_continuation_fresh vs k
  end.

(** ** Условный перенос по трассе

    Прежнее обязательство требовало свежести как следующей конфигурации,
    так и хранилища ответа. Оно опровергается возобновлением продолжения
    обычного произведения. Следствия ниже доказаны только при явной
    гипотезе об этом обязательстве. *)

Definition step_fresh_obligation : Prop :=
  forall (vs : list variable) (t : RS.search_tree) (l : RS.label)
    (next : RS.configuration),
  tree_fresh vs t -> RS.step t l next ->
  (match l with
   | RS.RAnswer s => store_absent vs (store s)
   | _ => True
   end) /\
  (match next with
   | RS.RStop => True
   | RS.RRunning u => tree_fresh vs u
   end).

Section FreshTrace.
  Variable Obl : step_fresh_obligation.

  (** При условии [Obl] инвариант переносится по любому конечному
      продолжению. *)
  Lemma tree_fresh_reaches : forall (vs : list variable)
      (t u : RS.search_tree),
      tree_fresh vs t -> RS.tree_reaches t u -> tree_fresh vs u.
  Proof.
    intros vs t u Inv R; revert Inv.
    induction R as [t|t l v w Stp R IH]; intro Inv.
    - exact Inv.
    - apply IH.
      exact (proj2 (Obl vs t l (RS.RRunning v) Inv Stp)).
  Qed.

  (** Для ответа из начального листа [Obl] применяется к шагу,
      выдающему ответ, после переноса инварианта на его источник. *)
  Theorem answer_store_absent : forall (vs : list variable) B
      (ctx : RF.context) (env : environment B) level (g : RF.goal B)
      (s : state) (u : RS.search_tree) (out : state)
      (next : RS.configuration),
    tree_fresh vs (RS.RLeaf ctx env level g s) ->
    RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
    RS.step u (RS.RAnswer out) next ->
    store_absent vs (store out).
  Proof.
    intros vs B ctx env level g s u out next Inv R Stp.
    exact (proj1 (Obl vs u (RS.RAnswer out) next
      (tree_fresh_reaches vs _ _ Inv R) Stp)).
  Qed.
End FreshTrace.
