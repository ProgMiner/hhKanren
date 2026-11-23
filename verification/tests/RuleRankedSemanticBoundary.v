From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.Uniform.PureUniformTransport
  Pure.Uniform.PureUniformObservations Pure.Search.PureSearchLifting
  Kripke Pure.PureSemantics.
Require Import Rule.Search.Completeness.RuleSearchCompletenessRanked.
Require Pure.Herbrand.PureHerbrandOpenCompleteness.

(** Корректный на границе один запрос требует свидетеля, равного образу
    старой логической переменной. *)
Definition ranked_semantic_boundary_goal : goal Empty_set :=
  GExists (GEq (BVar None) (LVar (0, 0))).

(** Допустимое решение переносит старую переменную на идентификатор сто;
    на остальных именах оно тождественно. *)
Definition ranked_semantic_boundary_solution (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then LVar (100, 0) else LVar x.

(** Даже для общезначимой экземпляризованной цели и scoped-решения
    равномерный вывод на исходной границе может отсутствовать. Поэтому
    существующую логическую полноту нельзя применить на этой границе,
    просто опустив проверку корректности её преобразованных данных.
    Это не контрпример полноте поиска и не отрицание существования другого
    факторизующего представителя решения. *)
Theorem ranked_semantic_fixed_bound_obstruction :
  goal_wf 1 0 ranked_semantic_boundary_goal /\
  scoped_instance ranked_semantic_boundary_solution /\
  PureHerbrandOpenCompleteness.open_solution_valid [] closed_environment
    ranked_semantic_boundary_goal ranked_semantic_boundary_solution /\
  ~ uniform 1 0 [] Empty_set
    (solution_environment ranked_semantic_boundary_solution closed_environment)
    (solution_goal ranked_semantic_boundary_solution ranked_semantic_boundary_goal).
Proof.
  assert (Image : solution_goal ranked_semantic_boundary_solution
    ranked_semantic_boundary_goal =
    GExists (GEq (BVar None) (LVar (100, 0)))) by reflexivity.
  split.
  - unfold ranked_semantic_boundary_goal. simpl. lia.
  - split.
    + intros x. unfold ranked_semantic_boundary_solution.
      destruct (variable_eq_dec x (0, 0)) as [Eq|Ne];
        [subst x|]; simpl; lia.
    + split.
      * unfold PureHerbrandOpenCompleteness.open_solution_valid,
          PureSemanticsContext.sequent_valid.
        rewrite Image. intros M w valuation V _.
        simpl. exists (logical_value M valuation (100, 0)).
        split; [exact (proj1 V (100, 0))|reflexivity].
      * rewrite Image. intro U.
        pose proof (uniform_exists_observation _ _ _ _ _ _ U) as Obs.
        simpl in Obs. destruct Obs as [w [WF Body]].
        pose proof (uniform_equality_observation _ _ _ _ _ _ Body) as Eq.
        simpl in Eq. subst w.
        destruct WF as [Ids _]. unfold ids_below in Ids. simpl in Ids.
        specialize (Ids 100 (or_introl eq_refl)). lia.
Qed.

(** В том же примере тождественный представитель имеет вывод на малой
    границе, а исходное решение получается его посткомпозицией на всех
    переменных, включая любые уровни. Это иллюстрирует альтернативу с
    факторизацией, но не доказывает её для произвольной секвенции. *)
Lemma ranked_semantic_boundary_proxy :
  (forall x, ranked_semantic_boundary_solution x =
    instance ranked_semantic_boundary_solution ((fun y => LVar y) x)) /\
  uniform 1 0 [] Empty_set closed_environment ranked_semantic_boundary_goal.
Proof.
  split; [reflexivity|].
  unfold ranked_semantic_boundary_goal.
  eapply U_exists with (t := LVar (0, 0)).
  - split; [unfold ids_below; simpl; intros i [E|[]]; subst; lia|simpl; lia].
  - apply U_eq. reflexivity.
Qed.
