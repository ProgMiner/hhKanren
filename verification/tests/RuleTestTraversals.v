From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Rule.RuleFormulas.

(** * Общие обходы формул для тестов *)

(** Список непосредственных подформул расширенного синтаксиса. *)
Definition test_symbolic_children (f : symbolic_formula)
    : list symbolic_formula :=
  match f with
  | Symbolic_goal _ g =>
      match g with
      | RuleFormulas.GAnd a b | RuleFormulas.GOr a b =>
          [Symbolic_goal _ a; Symbolic_goal _ b]
      | RuleFormulas.GExists a | RuleFormulas.GForall a => [Symbolic_goal _ a]
      | RuleFormulas.GImplies d a => [Symbolic_clause _ d; Symbolic_goal _ a]
      | RuleFormulas.GRule q _ a d k =>
          [Symbolic_goal _ q; Symbolic_goal _ a; Symbolic_clause _ d;
           Symbolic_goal _ k]
      | _ => []
      end
  | Symbolic_clause _ d =>
      match d with
      | RuleFormulas.DImplies g _ _ => [Symbolic_goal _ g]
      | RuleFormulas.DForall a => [Symbolic_clause _ a]
      | RuleFormulas.DAnd a b => [Symbolic_clause _ a; Symbolic_clause _ b]
      | _ => []
      end
  end.

(** Каждая непосредственная подформула входит в вычисленный список. *)
Lemma test_symbolic_child_in_children : forall parent child,
  symbolic_child parent child -> In child (test_symbolic_children parent).
Proof. intros parent child H. destruct H; simpl; auto. Qed.

(** Список предикатов в головах чистой программной формулы. *)
Fixpoint test_pure_heads {B} (d : PureFormulas.clause B) : list nat :=
  match d with
  | PureFormulas.DAtom p _ | PureFormulas.DImplies _ p _ => [p]
  | PureFormulas.DForall body => test_pure_heads body
  | PureFormulas.DAnd a b => test_pure_heads a ++ test_pure_heads b
  end.

(** Обратный вывод выбирает предикат только из списка голов. *)
Lemma test_uniform_back_head :
  forall bound level ctx B (env : environment B) d p t,
  uniform_back bound level ctx B env d p t -> In p (test_pure_heads d).
Proof.
  intros bound level ctx B env d p t H.
  induction H; simpl; auto using in_or_app.
Qed.

(** Активная программная формула является фактом. *)
Definition test_clause_is_fact {B} (d : RuleFormulas.clause B) : Prop :=
  match d with RuleFormulas.DAtom _ _ => True | _ => False end.

(** Каждый элемент активного контекста является фактом. *)
Definition test_context_has_only_facts (ctx : RuleFormulas.context) : Prop :=
  Forall (fun c => test_clause_is_fact (RuleFormulas.closure_clause c)) ctx.
