From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalLookup HM.Positions.HMPositionsFresh.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import Rule.Reduction.Symbolic.RuleReductionSymbolicMGU.
Require Import Substitution.SubstitutionCanonical.
From Stdlib Require Import Arith Lia.

(** * Независимые проверки поиска по сохранённому окружению *)

(** Если ранговый вывод ищет второй элемент, он возвращает именно его;
    локальные клаузы при этом могут иметь произвольные тела и конъюнкции. *)
Example hm_lookup_second_from_uniform :
    forall rho local h r n l name,
    (forall c, In c local ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_lookup
        (args3 (hm_index 1) (hm_names [(3, 5); (8, 9)]) name)) ->
    name = EVar (8, 9).
Proof.
  intros rho local h r n l name H D.
  destruct (hm_lexical_lookup_nth rho local h r n l
    [(3, 5); (8, 9)] 1 name H D) as [x [E Name]].
  simpl in E. congruence.
Qed.

(** Подстановка может связывать выделенную ячейку, хотя совпадает со старой
    ниже нулевой границы. Один лишь [same_below] не выражает сохранение
    входной [alpha] через административный переход [exists]. *)
Definition hm_exists_bad_alpha (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then tint else LVar x.

(** Свидетель показывает необходимость явно переносить входную оценку
    или отдельно требовать неподвижность новой ячейки. *)
Example hm_exists_same_below_not_fresh :
    symbolic_canonical_shape 1 hm_exists_bad_alpha /\
    same_below 0 (fun x => LVar x) hm_exists_bad_alpha /\
    hm_exists_bad_alpha (0, 0) <> LVar (0, 0).
Proof.
  split.
  - unfold symbolic_canonical_shape, scoped_instance, hm_exists_bad_alpha.
    repeat split.
    + intros x. destruct (variable_eq_dec x (0, 0)) as [->|E]; simpl; lia.
    + intros x X. destruct (variable_eq_dec x (0, 0)) as [->|E].
      * unfold ids_below. simpl. intros i [].
      * unfold ids_below. simpl. intros i [<-|[]]. exact X.
    + intros x X. destruct (variable_eq_dec x (0, 0)) as [E|E].
      * subst. simpl in X. lia.
      * reflexivity.
    + intros x. destruct (variable_eq_dec x (0, 0)) as [->|E]; simpl.
      * reflexivity.
      * destruct (variable_eq_dec x (0, 0)); congruence.
  - split.
    + unfold same_below. intros x H. lia.
    + unfold hm_exists_bad_alpha, tint.
      destruct (variable_eq_dec (0, 0) (0, 0)); congruence.
Qed.

Print Assumptions hm_ranked_lookup_mutual.
Print Assumptions hm_lookup_zero_spec.
Print Assumptions hm_lookup_succ_spec.
Print Assumptions hm_lookup_other_head_spec.
Print Assumptions hm_program_lookup_spec.
Print Assumptions hm_context_lookup_spec.
Print Assumptions hm_ranked_lookup_syntax.
Print Assumptions hm_ranked_lookup_nth.
Print Assumptions hm_keyed_tree_lookup_spec.
Print Assumptions hm_lexical_lookup_context.
Print Assumptions hm_lexical_lookup_nth.
Print Assumptions hm_index_instance.
Print Assumptions hm_lexical_lookup_nth_solution.
Print Assumptions hm_lexical_lookup_uniform_unique.
Print Assumptions hm_environment_keyed_tree_back.
Print Assumptions hm_environment_keyed_tree_no_lookup.
Print Assumptions hm_environment_keyed_tree_fresh.
Print Assumptions hm_rule_binder_tree_substitution.
Print Assumptions hm_rule_binder_tree_close.
Print Assumptions hm_rule_binder_tree_close_many.
Print Assumptions hm_rule_binder_tree_translate_solution.
Print Assumptions hm_symbolic_derived_tree_solution.
Print Assumptions hm_symbolic_derived_tree_excludes_old.
Print Assumptions hm_canonical_exists_fresh.
Print Assumptions hm_canonical_exists_environment.
Print Assumptions hm_store_exists_fresh.
Print Assumptions hm_lookup_second_from_uniform.
Print Assumptions hm_exists_same_below_not_fresh.
