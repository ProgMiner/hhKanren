From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.Unification
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.Preparation.RulePreparationSymbolicInterface.

Module SI := RulePreparationSymbolicInterface.

(** * Поточечный перенос принципиальной композиции

    При сборке инварианта используются две записи одного решения: уже
    построенный представитель [pi] и буквальная композиция входной
    подстановки [alpha] с последующей подстановкой. Сравнивать их как
    функции не нужно: достаточно равенства на каждом логическом имени.

    Сначала это равенство переносит модель уравнений, контекст и ранговый
    вывод. Затем оно переносит свойства принципиального представителя,
    включая факторизацию других моделей через него. Такая принципиальность
    относится к указанной системе уравнений и заданной границе, а не
    утверждает существования главного типа всей программы. *)

(** Модель конечной системы зависит лишь от поточечных значений оценки;
    равенство функций при этом не требуется. *)
Lemma hm_complete_equations_pointwise :
    forall pi tau work,
    (forall x, pi x = tau x) ->
    equations_model pi work -> equations_model tau work.
Proof.
  intros pi tau work Eq Model.
  unfold equations_model in *.
  eapply Forall_impl; [|exact Model].
  intros [a b] Equal. simpl in *.
  rewrite <- (symbolic_runtime_instance_pointwise pi tau Eq a).
  rewrite <- (symbolic_runtime_instance_pointwise pi tau Eq b).
  exact Equal.
Qed.

(** Поточечно равные оценки дают соответствующие помеченные контексты;
    окружения замыканий сравниваются по значениям, а не как функции.
    Соответствие устроено в обе стороны: каждой формуле одного контекста
    сопоставляется формула другого. *)
Lemma hm_complete_solution_context_pointwise :
    forall raw pi tau,
    (forall x, pi x = tau x) ->
    marked_context_pointwise (marked_solution_context pi raw)
      (marked_solution_context tau raw).
Proof.
  intros raw pi tau Eq.
  assert (Rel : forall c,
    marked_closure_pointwise (marked_solution_closure pi c)
      (marked_solution_closure tau c)).
  { intros [B body env].
    unfold marked_solution_closure. cbn.
    rewrite (proj2 marked_solution_formulas_pointwise B body pi tau Eq).
    constructor. intros b. unfold solution_environment.
    now apply symbolic_runtime_instance_pointwise. }
  unfold marked_solution_context.
  split; intros c Used; apply in_map_iff in Used;
    destruct Used as [original [<- Member]].
  - exists (marked_solution_closure tau original).
    split; [now apply in_map|apply Rel].
  - exists (marked_solution_closure pi original).
    split; [now apply in_map|apply Rel].
Qed.

(** Поточечная замена оценки сохраняет высоту и ранг чистого вывода. *)
Lemma hm_complete_ranked_solution_pointwise :
    forall h r bound level raw B (env : environment B) (g : marked_goal B)
      pi tau,
    (forall x, pi x = tau x) ->
    ranked_uniform h r bound level (marked_solution_context pi raw) B
      (solution_environment pi env) (marked_solution_goal pi g) ->
    ranked_uniform h r bound level (marked_solution_context tau raw) B
      (solution_environment tau env) (marked_solution_goal tau g).
Proof.
  intros h r bound level raw B env g pi tau Eq Derivation.
  rewrite <- (proj1 marked_solution_formulas_pointwise B g pi tau Eq).
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact Derivation| |].
  - now apply hm_complete_solution_context_pointwise.
  - intros b. unfold solution_environment.
    now apply symbolic_runtime_instance_pointwise.
Qed.

(** Поглощение входа означает, что повторное применение [alpha] перед [pi]
    не меняет значения имени. Поэтому буквальную композицию можно
    использовать в ранговом выводе с теми же высотой и рангом. *)
Corollary hm_complete_absorbing_ranked_composition :
    forall h r bound level raw B (env : environment B) (g : marked_goal B)
      alpha pi,
    guided_absorbs pi alpha ->
    ranked_uniform h r bound level (marked_solution_context pi raw) B
      (solution_environment pi env) (marked_solution_goal pi g) ->
    let tau := fun x => subst_logical pi (alpha x) in
    ranked_uniform h r bound level (marked_solution_context tau raw) B
      (solution_environment tau env) (marked_solution_goal tau g).
Proof.
  intros h r bound level raw B env g alpha pi Abs Derivation. cbn zeta.
  eapply hm_complete_ranked_solution_pointwise; [|exact Derivation].
  intros x. symmetry. apply Abs.
Qed.

(** Если существующий принципиальный представитель поточечно равен
    композиции, все модельные свойства переносятся на буквально заданную
    композицию. Остаток и ограничение относятся ко всем уровням имён. *)
Theorem hm_complete_principal_literal_composition :
    forall alpha pi sigma delta rho work bound expr value,
    (forall x, pi x = subst_logical sigma (alpha x)) ->
    scoped_instance sigma -> scoped_instance pi -> scoped_instance delta ->
    guided_absorbs pi alpha -> SI.symbolic_factor bound rho pi delta ->
    subst_logical pi expr = value -> equations_model pi work ->
    (forall model, scoped_instance model -> guided_absorbs model alpha ->
      equations_model model ((expr, value) :: work) ->
      exists residual, scoped_instance residual /\
        SI.symbolic_factor bound model pi residual) ->
    let tau := fun x => subst_logical sigma (alpha x) in
    scoped_instance tau /\ guided_absorbs tau alpha /\
    SI.symbolic_factor bound rho tau delta /\
    subst_logical tau expr = value /\ equations_model tau work /\
    (forall model, scoped_instance model -> guided_absorbs model alpha ->
      equations_model model ((expr, value) :: work) ->
      exists residual, scoped_instance residual /\
        SI.symbolic_factor bound model tau residual).
Proof.
  intros alpha pi sigma delta rho work bound expr value Eq Sigma Pi Delta
    Abs Factor Expr Model Principal. cbn zeta.
  set (tau := fun x => subst_logical sigma (alpha x)).
  assert (Same : forall x, pi x = tau x) by exact Eq.
  assert (SameTerm : forall t, subst_logical pi t = subst_logical tau t).
  { apply symbolic_runtime_instance_pointwise. exact Same. }
  split.
  - intros x. rewrite <- Same. apply Pi.
  - split.
    + intros x. rewrite <- SameTerm, <- Same. apply Abs.
    + split.
      * intros x Bound. rewrite <- Same. now apply Factor.
      * split.
        -- rewrite <- SameTerm. exact Expr.
        -- split.
           ++ eapply hm_complete_equations_pointwise; eauto.
           ++ intros model Scoped AbsModel Equations.
              destruct (Principal model Scoped AbsModel Equations)
                as (residual & Residual & ResidualFactor).
              exists residual. split; [exact Residual|].
              intros x Bound. rewrite <- Same. now apply ResidualFactor.
Qed.

(** В частности, отдельную подстановку [sigma] можно выбрать равной уже
    полученной [pi]: её поглощение [alpha] даёт нужное поточечное равенство.
    Это не требует сравнивать функции на равенство. *)
Corollary hm_complete_absorbing_principal_composition :
    forall alpha pi delta rho work bound expr value,
    scoped_instance pi -> scoped_instance delta ->
    guided_absorbs pi alpha -> SI.symbolic_factor bound rho pi delta ->
    subst_logical pi expr = value -> equations_model pi work ->
    (forall model, scoped_instance model -> guided_absorbs model alpha ->
      equations_model model ((expr, value) :: work) ->
      exists residual, scoped_instance residual /\
        SI.symbolic_factor bound model pi residual) ->
    let tau := fun x => subst_logical pi (alpha x) in
    scoped_instance tau /\ guided_absorbs tau alpha /\
    SI.symbolic_factor bound rho tau delta /\
    subst_logical tau expr = value /\ equations_model tau work /\
    (forall model, scoped_instance model -> guided_absorbs model alpha ->
      equations_model model ((expr, value) :: work) ->
      exists residual, scoped_instance residual /\
        SI.symbolic_factor bound model tau residual).
Proof.
  intros alpha pi delta rho work bound expr value Scoped Delta Abs Factor
    Expr Model Principal.
  eapply hm_complete_principal_literal_composition with (pi := pi); eauto.
Qed.
