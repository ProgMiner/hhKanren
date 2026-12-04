From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Search.RuleSearch Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module RSound := RuleTranslationContext.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.

(** * Конструктивный выбор для одного чистого применения rule

    Следующая лемма выбирает [alpha = target] и тождественный [beta] только
    в чистом символическом рассуждении. Она не утверждает, что [alpha]
    является фактическим ответом поиска, и не строит продуктивное поддерево
    Rule. Вложенные [GRule] в любых компонентах разрешены.

    Различие важно для последующего lifting: чистое решение запроса можно
    выбрать равным целевому, но фактический ответ запроса должен быть
    получен из исполнения и связан с целью факторизацией. Кроме того,
    конечность нового вывода продолжения не ограничивает его высоту или
    ранг; соответствующая ранговая оценка вводится отдельно как условие. *)

(** Для нормализованного scoped-хранилища совместимость выбора
    [alpha = target] следует из условия модели: модель поточечно поглощает
    нормальную подстановку хранилища. Факторизация ограничена старыми
    идентификаторами, но не ограничивает их уровни. *)
Lemma chosen_target_initial_compatible :
  forall old st (S : store_normalizes st) target,
  scoped_store st -> store_model target st ->
  scoped_instance (normal_substitution st S) /\
  SI.symbolic_factor old target (normal_substitution st S) target.
Proof.
  intros old st S target StoreScoped Model. split.
  - now apply SubstitutionNormal.normal_substitution_scoped.
  - intros x _. now apply model_absorbs_normal_substitution.
Qed.

(** Простое пустое состояние для проверки выбранной символической
    подстановки. *)
Definition chosen_empty_state : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Целевая подстановка сопоставляет каждой переменной одну константу. *)
Definition chosen_constant_target (_ : variable) : runtime_term := Cst 7.

(** Выбранное решение соблюдает уровни и моделирует пустой store. *)
Lemma chosen_constant_is_empty_model :
  scoped_instance chosen_constant_target /\
  store_model chosen_constant_target (store chosen_empty_state).
Proof.
  split.
  - intros x. exact I.
  - intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** Для запроса [GTrue] первый фактический ответ не меняет состояние.
    Его каноническая подстановка на старом имени отличается от допустимого
    выбора [alpha = chosen_constant_target]. Таким образом, чистый выбор
    [alpha] ниже нельзя без отдельной теоремы считать фактическим
    обобщённым ответом поиска. Равенство функций не используется. *)
Lemma chosen_target_not_true_query_answer :
  forall (ctx : RF.context) level out next,
  RuleSearch.step
    (RuleSearch.RLeaf ctx closed_environment level RF.GTrue chosen_empty_state)
    (RuleSearch.RAnswer out) next ->
  forall N : store_normalizes (store out),
  normal_substitution (store out) N (0, 0) <> chosen_constant_target (0, 0).
Proof.
  intros ctx level out next Step N.
  destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step
    (RuleSearch.Step_true Empty_set ctx closed_environment level
      chosen_empty_state)) as [Labels Config].
  inversion Labels; subst out.
  pose proof (normal_substitution_free (store chosen_empty_state)
    (normal_substitution (store chosen_empty_state) N)
    (normal_substitution_correct _ N) (0, 0) (StoreImpl.lookup_empty _)) as E.
  unfold chosen_constant_target. rewrite E. discriminate.
Qed.

(** Из конечного исходного вывода, успешного символического matching и
    локального контракта конструктивно извлекаются два строго меньших
    подвывода исходного дерева и конечный вывод продолжения с конкретной
    символической производной. Совместимость исходной и целевой
    подстановок требуется только на старых идентификаторах всех уровней.

    Высота нового вывода [derived_height] никак не ограничена исходной:
    строго убывают только пути к запросу и продолжению с *исходным законом*.
    Доказательство сначала наблюдает конъюнкцию и импликацию чистого
    перевода, затем применяет локальный контракт к выбранным [target] и
    тождественному остатку. Поэтому утверждение само по себе не является
    well-founded сертификатом для повторного применения к производному
    продолжению. *)
Theorem selected_pure_rule_step :
  forall B (ctx : RF.context) (env : environment B) old level bound
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    initial vs a' d' matching target,
  local_symbolic_rule q n a d k ctx env old level ->
  scoped_instance initial -> scoped_instance target ->
  SI.symbolic_factor old target initial target ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  uniform bound level
    (solution_context target (RSound.translate_context ctx)) B
    (solution_environment target env)
    (solution_goal target (RT.translate_goal (RF.GRule q n a d k))) ->
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RT.law n (RT.translate_goal a)
      (RT.translate_clause d); PF.closure_env := env |} in
  let derived := {| PF.closure_binders := B;
    PF.closure_clause := RT.translate_clause
      (SG.symbolic_derived target (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx); PF.closure_env := env |} in
  exists h derived_height,
    bounded_uniform (S (S h)) bound level
      (solution_context target (RSound.translate_context ctx)) B
      (solution_environment target env)
      (solution_goal target (RT.translate_goal (RF.GRule q n a d k))) /\
    bounded_uniform (S h) bound level
      (solution_context target (RSound.translate_context ctx)) B
      (solution_environment target env)
      (solution_goal target (RT.translate_goal q)) /\
    bounded_uniform h bound level
      (solution_context target (law :: RSound.translate_context ctx)) B
      (solution_environment target env)
      (solution_goal target (RT.translate_goal k)) /\
    bounded_uniform derived_height bound level
      (solution_context (fun x => LVar x)
        (derived :: solution_context target (RSound.translate_context ctx))) B
      (solution_environment (fun x => LVar x) (solution_environment target env))
      (solution_goal (fun x => LVar x)
        (solution_goal target (RT.translate_goal k))).
Proof.
  cbn zeta.
  intros B ctx env old level bound q n a d k initial vs a' d' matching target
    Local Initial Scoped Compatible Prepared Source.
  destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ Source) as [height H].
  destruct height as [|height].
  - pose proof (bounded_uniform_zero_observation _ _ _ _ _ _ _ H eq_refl)
      as Impossible.
    simpl in Impossible. contradiction.
  - destruct height as [|h].
    + pose proof (bounded_uniform_and_observation _ _ _ _ _ _ _ H) as Obs.
      simpl in Obs. destruct (Obs 0 eq_refl) as [_ Imp].
      pose proof (bounded_uniform_zero_observation _ _ _ _ _ _ _ Imp eq_refl)
        as Impossible.
      simpl in Impossible. contradiction.
    + pose proof (bounded_uniform_and_observation _ _ _ _ _ _ _ H) as Obs.
      simpl in Obs. destruct (Obs (S h) eq_refl) as [Query Imp].
      pose proof (bounded_uniform_implies_observation _ _ _ _ _ _ _ Imp) as I.
      simpl in I. specialize (I h eq_refl).
      assert (Factor : SI.symbolic_factor old target target (fun x => LVar x)).
      { intros x _. apply subst_logical_identity. }
      pose proof (Local initial vs a' d' matching Initial Prepared bound target
        target (fun x => LVar x) Scoped Scoped scoped_identity Compatible Factor
        ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ Query)
        ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ I)) as Derived.
      destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ Derived)
        as [derived_height D].
      exists h, derived_height. repeat split; assumption.
Qed.
