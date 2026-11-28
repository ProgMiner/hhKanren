From Stdlib Require Import List Lia Wf_nat.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  Rule.Reduction.Symbolic.RuleReductionSymbolicSupport
  Rule.Search.Freshness.RuleSearchFreshness Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization HM.Lexical.HMLexical
  HM.Lexical.HMLexicalHeads HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalLookupReplay
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalEnvironment
  HM.Lexical.HMLexicalStack HM.Declarative.HMDeclarativeContext
  Rule.Reduction.Ranked.RuleReductionRankedUniform Pure.Uniform.PureUniformStructural.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization.
Import ListNotations.
Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.

(** * Частные свойства пустого окружения HM *)

(** Пустое окружение представляется пустым лексическим контекстом. *)
Lemma hm_decl_context_representation_nil : forall names,
  hm_decl_context_representation names [] [] [].
Proof. intros; repeat split; constructor. Qed.

(** Подстановка не меняет статическую программу HM: тела замыканий
    совпадают буквально, а их пустые окружения сравниваются поточечно. *)
Lemma hm_kripke_static_context_pointwise : forall rho,
  marked_context_pointwise
    (marked_solution_context rho (marked_translate_context hm_context))
    (marked_translate_context hm_context).
Proof.
  intros rho.
  assert (Each : forall d, In d hm_program ->
    marked_closure_pointwise (hm_static_solved_closure rho d)
      (marked_translate_closure
        {| RuleFormulas.closure_binders := Empty_set;
           RuleFormulas.closure_clause := d;
           RuleFormulas.closure_env := closed_environment |})).
  { intros d Member. unfold hm_program in Member. simpl in Member.
    repeat destruct Member as [<-|Member]; try contradiction;
      unfold hm_static_solved_closure, marked_solution_closure,
        marked_translate_closure;
      cbn [lookup_zero lookup_succ type_int type_bool type_var type_lam type_app
        type_pair type_let marked_translate_clause marked_translate_goal
        marked_solution_clause marked_solution_goal solution_term];
      constructor; intros []. }
  unfold marked_context_pointwise, marked_solution_context,
    marked_translate_context, hm_context.
  split; intros c Member.
  - apply in_map_iff in Member as [a [<- Member]].
    apply in_map_iff in Member as [b [<- Member]].
    apply in_map_iff in Member as [d [<- Member]].
    exists (marked_translate_closure
      {| RuleFormulas.closure_binders := Empty_set;
         RuleFormulas.closure_clause := d;
         RuleFormulas.closure_env := closed_environment |}).
    split.
    + apply in_map_iff. eexists. split; [reflexivity|].
      apply in_map_iff. exists d. auto.
    + now apply Each.
  - apply in_map_iff in Member as [b [<- Member]].
    apply in_map_iff in Member as [d [<- Member]].
    exists (hm_static_solved_closure rho d).
    split.
    + unfold hm_static_solved_closure. apply in_map_iff. eexists.
      split; [reflexivity|]. apply in_map_iff. eexists.
      split; [reflexivity|]. apply in_map_iff. exists d. auto.
    + destruct (Each d Member). constructor. intros x. symmetry. auto.
Qed.
