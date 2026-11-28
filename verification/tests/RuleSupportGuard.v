From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.

Module RF := RuleFormulas.
Module SG := RulePreparationSymbolicGeneralization.
Module RT := RuleTranslation.
Module RS := RuleTranslationContext.

(** * Недостижимость произвольного защитного факта

    Единственный исходный факт несёт имя [(0, 0)] и одновременно является
    единственным способом доказать одноимённую атомарную цель. В программе
    нет [GRule], поэтому символическое замыкание не создаёт новых формул. *)

(** Исходная атомарная цель. *)
Definition guard_goal : RF.goal Empty_set := RF.GAtom 0 (LVar (0, 0)).

(** Исходное замыкание и одноэлементная программа. *)
Definition guard_source : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 0 (LVar (0, 0));
     RF.closure_env := closed_environment |}.

(** Исходный контекст. *)
Definition guard_program : RF.context := [guard_source].

(** Пример удовлетворяет обычным ограничениям имён и окружения. *)
Lemma guard_well_formed :
  RF.goal_wf 1 0 guard_goal /\ RF.context_wf 1 0 guard_program.
Proof.
  split; [simpl; auto|].
  constructor; [|constructor].
  split; [intros []|simpl; auto].
Qed.

(** Синтаксический инвариант для обеих категорий формул. *)
Definition guard_shape (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      match g with
      | RF.GAtom p t => p = 0 /\ t = LVar (0, 0)
      | _ => False
      end
  | Symbolic_clause B d =>
      match d with
      | RF.DAtom p t => p = 0 /\ t = LVar (0, 0)
      | _ => False
      end
  end.

(** Ни подформулы, ни производные не расширяют данный синтаксис. *)
Lemma guard_reachable_shape :
  forall f, symbolic_reachable guard_goal guard_program f -> guard_shape f.
Proof.
  intros f Reach. induction Reach.
  - simpl. auto.
  - unfold guard_program in H. simpl in H.
    destruct H as [<-|[]]. simpl. auto.
  - destruct f as [B g|B d]; destruct g || destruct d;
      simpl in IHReach; try contradiction; inversion H.
  - simpl in IHReach. contradiction.
Qed.

(** Всякое достижимое замыкание — тот же факт, независимо от окружения. *)
Lemma guard_reachable_fact :
  forall c, symbolic_reachable guard_goal guard_program
    (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c)) ->
  RF.closure_clause c = RF.DAtom 0 (LVar (0, 0)).
Proof.
  intros [B d env] Reach.
  pose proof (guard_reachable_shape _ Reach) as Shape.
  destruct d; simpl in Shape; try contradiction.
  destruct Shape as [-> ->]. reflexivity.
Qed.

(** Поддержка исходного контекста содержит выделенное имя. *)
Lemma guard_source_support :
  In (0, 0) (SG.symbolic_context_support (fun x => LVar x) guard_program).
Proof. simpl. auto. Qed.

(** Если достижимый контекст сохраняет это имя, он обязательно позволяет
    доказать исходную цель. В частности, его нельзя считать семантически
    инертным относительно этой цели. *)
Theorem guard_support_forces_proof :
  forall ctx,
  (forall c, In c ctx ->
    symbolic_reachable guard_goal guard_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  In (0, 0) (SG.symbolic_context_support (fun x => LVar x) ctx) ->
  uniform 1 0 (RS.translate_context ctx) Empty_set closed_environment
    (RT.translate_goal guard_goal).
Proof.
  intros ctx Reach Support.
  destruct ctx as [|c ctx]; [simpl in Support; contradiction|].
  assert (Fact := guard_reachable_fact c (Reach c (or_introl eq_refl))).
  eapply U_atom with (c := RS.translate_closure c).
  - simpl. auto.
  - destruct c as [B d env]. simpl in Fact. subst d.
    simpl. apply UB_fact. reflexivity.
Qed.

(** Пустой контекст не доказывает исходную цель. *)
Lemma guard_empty_cannot_prove :
  ~ uniform 1 0 (RS.translate_context []) Empty_set closed_environment
      (RT.translate_goal guard_goal).
Proof.
  intro H. apply herbrand_uniform_atomic_back in H.
  destruct H as [c [InC _]]. inversion InC.
Qed.

(** Невозможно одновременно сохранить поддержку, достижимость всех фактов
    и инертность контекста относительно исходной цели. *)
Theorem guard_no_inert_support_context :
  ~ exists ctx,
    (forall c, In c ctx ->
      symbolic_reachable guard_goal guard_program
        (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) /\
    In (0, 0) (SG.symbolic_context_support (fun x => LVar x) ctx) /\
    ~ uniform 1 0 (RS.translate_context ctx) Empty_set closed_environment
        (RT.translate_goal guard_goal).
Proof.
  intros [ctx [Reach [Support NoProof]]].
  apply NoProof. now apply guard_support_forces_proof.
Qed.

Print Assumptions guard_reachable_shape.
Print Assumptions guard_well_formed.
Print Assumptions guard_support_forces_proof.
Print Assumptions guard_empty_cannot_prove.
Print Assumptions guard_no_inert_support_context.
