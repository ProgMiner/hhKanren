From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSolution
  Pure.PureSemantics
  Rule.RuleInstantiation Store Substitution.Substitution
  Substitution.SubstitutionNormal.
Require Rule.Preparation.RulePreparationSymbolicInterface Rule.RuleFormulas
  Rule.RuleTranslation Rule.RuleTranslationContext Rule.Search.RuleSearch.

(** * Препятствие факторизации через малую семантическую секвенцию

    Пример касается только вспомогательного представителя решения. Он не
    утверждает неполноту поиска и не изменяет условие сопоставления. *)

(** Старая переменная должна быть парой значений двух связанных переменных. *)
Definition obstacle_goal : goal Empty_set :=
  GExists (GExists
    (GEq (LVar (0, 0)) (Con (BVar (Some None)) (BVar None)))).

(** Образ старой переменной содержит два различных новых логических имени. *)
Definition obstacle_solution (K : nat) (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then
    Con (LVar (K, 0)) (LVar (S K, 0))
  else LVar x.

(** Исходная формула корректна на границе один и уровне ноль. *)
Lemma obstacle_goal_wf : goal_wf 1 0 obstacle_goal.
Proof. unfold obstacle_goal; simpl; lia. Qed.

(** Решение корректно по уровням независимо от величины новых идентификаторов. *)
Lemma obstacle_solution_scoped : forall K, scoped_instance (obstacle_solution K).
Proof.
  intros K x. unfold obstacle_solution.
  destruct (variable_eq_dec x (0, 0)) as [E|E]; [subst x|]; simpl; lia.
Qed.

(** Экземпляр запроса общезначим во всех моделях: свидетелями являются
    значения двух свежих логических переменных в допустимой оценке. *)
Lemma obstacle_solution_valid : forall K,
  open_solution_valid [] closed_environment obstacle_goal (obstacle_solution K).
Proof.
  intros K. unfold open_solution_valid, sequent_valid.
  intros M w valuation V _.
  unfold obstacle_goal. cbn [solution_goal solution_term obstacle_solution].
  destruct (variable_eq_dec (0, 0) (0, 0)); [|contradiction].
  simpl. exists (logical_value M valuation (K, 0)).
  split; [exact (proj1 V (K, 0))|].
  exists (logical_value M valuation (S K, 0)).
  split; [exact (proj1 V (S K, 0))|reflexivity].
Qed.

(** Если подстановка даёт логическую переменную, исходный runtime-терм
    обязательно сам является логической переменной. *)
Lemma obstacle_instance_variable : forall t delta x,
  subst_logical delta t = LVar x -> exists y, t = LVar y.
Proof.
  intros t delta x E. destruct t; simpl in E; try discriminate.
  - eauto.
  - destruct e.
Qed.

(** На границе один и уровне ноль допустима только логическая переменная
    [(0,0)]. *)
Lemma obstacle_only_old_variable : forall x,
  ids_below 1 (LVar x) -> scoped_term 0 (LVar x) -> x = (0, 0).
Proof.
  intros [i l] Id Sc. unfold ids_below in Id. simpl in *.
  specialize (Id i (or_introl eq_refl)). f_equal; lia.
Qed.

(** Если ограниченный терм факторизует пару разных новых переменных, он
    обязан быть старой переменной: сама пара на этой границе имела бы две
    одинаковые компоненты. *)
Lemma obstacle_factor_shape : forall t delta K,
  ids_below 1 t -> scoped_term 0 t ->
  subst_logical delta t = Con (LVar (K, 0)) (LVar (S K, 0)) ->
  t = LVar (0, 0).
Proof.
  intros t delta K Id Sc Eq.
  destruct t as [x|x|x|c|left right]; simpl in Eq; try discriminate.
  - f_equal. now apply obstacle_only_old_variable.
  - destruct x.
  - apply ids_below_pair in Id as [IL IR]. destruct Sc as [SL SR].
    injection Eq as EL ER.
    destruct (obstacle_instance_variable left delta (K, 0) EL) as [x Ex].
    destruct (obstacle_instance_variable right delta (S K, 0) ER) as [y Ey].
    subst left right.
    assert (X : x = (0, 0)) by (eapply obstacle_only_old_variable; eauto).
    assert (Y : y = (0, 0)) by (eapply obstacle_only_old_variable; eauto).
    subst x y. simpl in EL, ER. rewrite EL in ER.
    inversion ER. lia.
Qed.

(** Одномировая модель с двумя элементами: значение любой пары равно [false],
    поэтому [true] не является парой. *)
Definition obstacle_model : kripke_model.
Proof.
  refine {| world := unit; future := fun _ _ => True;
    individual := bool; domain := fun _ _ => True;
    constant := fun _ => false; pair := fun _ _ => false;
    predicate := fun _ _ _ => False |}; firstorder.
  exact false.
Defined.

(** Оценка назначает свободным именам непарное значение [true]. *)
Definition obstacle_valuation : valuation obstacle_model Empty_set :=
  @Build_valuation obstacle_model Empty_set (fun _ => true)
    (fun _ => true) (fun x => match x with end).

(** Оценка допустима в единственном мире модели. *)
Lemma obstacle_valuation_in :
  valuation_in obstacle_model tt obstacle_valuation.
Proof. repeat split; intros; exact I. Qed.

(** При тождественном образе старой переменной экземпляр формулы не
    общезначим: в модели [obstacle_model] её значение не является парой. *)
Lemma obstacle_identity_not_valid : forall base,
  base (0, 0) = LVar (0, 0) ->
  ~ open_solution_valid [] closed_environment obstacle_goal base.
Proof.
  intros base E Valid.
  unfold open_solution_valid, sequent_valid in Valid.
  specialize (Valid obstacle_model tt obstacle_valuation obstacle_valuation_in).
  assert (C : forces_context obstacle_model tt obstacle_valuation
    (solution_context base [])) by (simpl; constructor).
  specialize (Valid C).
  unfold obstacle_goal in Valid. cbn [solution_goal solution_term] in Valid.
  rewrite E in Valid. simpl in Valid.
  destruct Valid as [y [_ [z [_ Absurd]]]]. discriminate.
Qed.

(** Независимо от выбора остатка никакой представитель, корректный на
    исходной границе и общезначимый во всех моделях, не факторизует указанное
    решение даже на одном старом имени. *)
Theorem obstacle_no_small_semantic_factor : forall K base delta,
  goal_wf 1 0 (solution_goal base obstacle_goal) ->
  open_solution_valid [] closed_environment obstacle_goal base ->
  obstacle_solution K (0, 0) = subst_logical delta (base (0, 0)) ->
  False.
Proof.
  intros K base delta W Valid Factor.
  unfold obstacle_goal in W. simpl in W.
  destruct W as [W _].
  apply (proj1 (PureFormulas.formula_term_wf_lift_runtime
    (option (option Empty_set)) 1 0 (base (0, 0)))) in W.
  destruct W as [Ids Scoped].
  unfold obstacle_solution in Factor.
  destruct (variable_eq_dec (0, 0) (0, 0)); [|contradiction].
  symmetry in Factor.
  pose proof (obstacle_factor_shape (base (0, 0)) delta K Ids Scoped Factor)
    as Identity.
  exact (obstacle_identity_not_valid base Identity Valid).
Qed.

(** Состояние примера содержит пустое хранилище и исходную границу один. *)
Definition obstacle_state : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Реальный исходный Rule-лист примера корректен, включая пустое
    хранилище, замкнутое окружение и исходную границу идентификаторов. *)
Lemma obstacle_rule_leaf_wf :
  RuleSearch.leaf_wf [] closed_environment 0
    (RuleFormulas.embed_goal obstacle_goal) obstacle_state.
Proof.
  unfold RuleSearch.leaf_wf, RuleSearch.state_wf. split.
  - unfold fresh_state, store_below, store_normalizes, scoped_store,
      obstacle_state. simpl. split.
    + intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
    + split; intros x t H; rewrite StoreImpl.lookup_empty in H; discriminate.
  - split; [constructor|]. split.
    + intros [].
    + change (RuleFormulas.goal_wf 1 0 (RuleFormulas.embed_goal obstacle_goal)).
      apply (proj2 (proj1 RuleFormulas.embed_wf Empty_set obstacle_goal 1 0)).
      exact obstacle_goal_wf.
Qed.

(** Пустому хранилищу удовлетворяет любое решение, в частности выбранное. *)
Lemma obstacle_solution_model : forall K,
  store_model (obstacle_solution K) (store obstacle_state).
Proof.
  intros K x t H. simpl in H. rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** Точная предпосылка факторизующего представителя из семантического моста
    несовместна с этим примером. Факторизация квантифицирует все уровни старых
    идентификаторов; противоречие использует даже одно имя [(0,0)]. *)
Theorem obstacle_refutes_factor_premise : forall K,
  ~ exists base delta,
    scoped_instance base /\ scoped_instance delta /\
    store_model base (store obstacle_state) /\
    (forall x, fst x < next_id obstacle_state ->
      obstacle_solution K x = subst_logical delta (base x)) /\
    context_wf (next_id obstacle_state) 0 (solution_context base []) /\
    environment_wf (next_id obstacle_state) 0
      (solution_environment base closed_environment) /\
    goal_wf (next_id obstacle_state) 0 (solution_goal base obstacle_goal) /\
    open_solution_valid [] closed_environment obstacle_goal base.
Proof.
  intros K [base [delta [_ [_ [_ [Factor [_ [_ [GoalW Valid]]]]]]]]].
  eapply (obstacle_no_small_semantic_factor K base delta); [exact GoalW|exact Valid|].
  apply Factor. simpl. lia.
Qed.

(** Аналогичное отрицание записано непосредственно через [symbolic_factor],
    с тем же остатком на всех уровнях исходной границы. *)
Corollary obstacle_refutes_symbolic_factor : forall K base delta,
  goal_wf 1 0 (solution_goal base obstacle_goal) ->
  open_solution_valid [] closed_environment obstacle_goal base ->
  RulePreparationSymbolicInterface.symbolic_factor 1 (obstacle_solution K) base delta ->
  False.
Proof.
  intros K base delta W V F.
  eapply (obstacle_no_small_semantic_factor K base delta); [exact W|exact V|].
  symmetry. apply F. simpl. lia.
Qed.

(** Та же несовместность для точного перевода Rule-цели и пустой программы:
    здесь буквально записаны все поля существовательной предпосылки
    [ranked_kripke_completeness_from_factor]. *)
Theorem obstacle_refutes_rule_factor_premise : forall K,
  ~ exists base delta,
    scoped_instance base /\ scoped_instance delta /\
    store_model base (store obstacle_state) /\
    (forall x, fst x < next_id obstacle_state ->
      obstacle_solution K x = subst_logical delta (base x)) /\
    context_wf (next_id obstacle_state) 0
      (solution_context base (RuleTranslationContext.translate_context [])) /\
    environment_wf (next_id obstacle_state) 0
      (solution_environment base closed_environment) /\
    goal_wf (next_id obstacle_state) 0
      (solution_goal base (RuleTranslation.translate_goal
        (RuleFormulas.embed_goal obstacle_goal))) /\
    open_solution_valid (RuleTranslationContext.translate_context []) closed_environment
      (RuleTranslation.translate_goal (RuleFormulas.embed_goal obstacle_goal)) base.
Proof.
  intros K [base [delta [SB [SD [Model [Factor [C [E [G V]]]]]]]]].
  apply (obstacle_refutes_factor_premise K).
  exists base, delta. split; [exact SB|]. split; [exact SD|].
  split; [exact Model|]. split; [exact Factor|]. split.
  - change (context_wf 1 0 (solution_context base [])) in C. exact C.
  - split.
    + change (environment_wf 1 0 (solution_environment base closed_environment))
      in E. exact E.
    + split.
      * change (goal_wf 1 0 (solution_goal base
          (RuleTranslation.translate_goal (RuleFormulas.embed_goal obstacle_goal)))) in G.
        rewrite (proj1 RuleTranslation.translate_embed) in G. exact G.
      * change (open_solution_valid [] closed_environment
          (RuleTranslation.translate_goal (RuleFormulas.embed_goal obstacle_goal)) base)
          in V.
        rewrite (proj1 RuleTranslation.translate_embed) in V. exact V.
Qed.

(** Все свойства исходного примера собраны вместе: корректный Rule-лист,
    scoped-модель пустого хранилища, общезначимый экземпляр перевода и
    отсутствие малого факторизующего представителя. Никакое свойство ответа
    поиска здесь не отрицается. *)
Theorem obstacle_rule_semantic_representative_gap : forall K,
  RuleSearch.leaf_wf [] closed_environment 0
    (RuleFormulas.embed_goal obstacle_goal) obstacle_state /\
  scoped_instance (obstacle_solution K) /\
  store_model (obstacle_solution K) (store obstacle_state) /\
  open_solution_valid (RuleTranslationContext.translate_context []) closed_environment
    (RuleTranslation.translate_goal (RuleFormulas.embed_goal obstacle_goal))
    (obstacle_solution K) /\
  ~ exists base delta,
    scoped_instance base /\ scoped_instance delta /\
    store_model base (store obstacle_state) /\
    (forall x, fst x < next_id obstacle_state ->
      obstacle_solution K x = subst_logical delta (base x)) /\
    context_wf (next_id obstacle_state) 0
      (solution_context base (RuleTranslationContext.translate_context [])) /\
    environment_wf (next_id obstacle_state) 0
      (solution_environment base closed_environment) /\
    goal_wf (next_id obstacle_state) 0
      (solution_goal base (RuleTranslation.translate_goal
        (RuleFormulas.embed_goal obstacle_goal))) /\
    open_solution_valid (RuleTranslationContext.translate_context []) closed_environment
      (RuleTranslation.translate_goal (RuleFormulas.embed_goal obstacle_goal)) base.
Proof.
  intros K. split; [apply obstacle_rule_leaf_wf|].
  split; [apply obstacle_solution_scoped|].
  split; [apply obstacle_solution_model|]. split.
  - change (open_solution_valid [] closed_environment
      (RuleTranslation.translate_goal (RuleFormulas.embed_goal obstacle_goal))
      (obstacle_solution K)).
    rewrite (proj1 RuleTranslation.translate_embed).
    apply obstacle_solution_valid.
  - apply obstacle_refutes_rule_factor_premise.
Qed.
