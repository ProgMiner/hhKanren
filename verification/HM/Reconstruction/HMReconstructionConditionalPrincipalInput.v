From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Constraints.HMConstraintsLocalPrincipal
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsModelInduction
  HM.Constraints.HMConstraintsObservation Unification.Unification
  Store Substitution.Substitution
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.Preparation.RulePreparationSymbolicInterface.

Module SI := RulePreparationSymbolicInterface.

(** * Связь сохранённой головы и принципиального входа

    Поглощение входа переносит сохранённый атом к любой модели без
    предположения о равенстве функций оценок. Сначала построенная из
    заданного рангового вывода модель решает уравнения layout; затем
    условный результат унификации даёт факторизацию на старой границе.
    Дополнительное уравнение [W+] фиксирует ground-образ выражения и
    сужает класс моделей, для которого заявлена принципиальность. *)

(** Если сохранённая голова имеет ground-выражение, список eigen-имён
    и символический тип, то любая поглощающая вход модель сохраняет
    первые два поля и применяет модель только к типу. *)
Lemma hm_application_saved_head_absorption :
    forall B (env : environment B) (arg : term B)
      alpha pi names value result,
    guided_absorbs pi alpha ->
    hm_ground_expression value ->
    instance alpha (instantiate env arg) = args3 value (hm_names names) result ->
    instance pi (instantiate env arg) =
      args3 value (hm_names names) (instance pi result).
Proof.
  intros B env arg alpha pi names value result Abs Ground Saved.
  rewrite <- (symbolic_satisfies_instance alpha pi Abs (instantiate env arg)).
  rewrite Saved. cbn [args3 instance].
  rewrite (hm_ground_expression_instance value Ground pi), hm_names_instance.
  reflexivity.
Qed.

(** Открытая компонента выражения не обязана иметь ground-образ при
    [alpha]: её ground-образ при [pi] задаётся отдельным уравнением.
    Сохранённая среда имён переносится поглощением входа. *)
Lemma hm_application_open_query_head :
    forall B (env : environment B) (expr ns typ : term B)
      alpha pi names value,
    guided_absorbs pi alpha ->
    instance alpha (instantiate env ns) = hm_names names ->
    instance pi (instantiate env expr) = value ->
    instance pi (instantiate env (args3 expr ns typ)) =
      args3 value (hm_names names) (instance pi (instantiate env typ)).
Proof.
  intros B env expr ns typ alpha pi names value Abs Names Expr.
  cbn [args3 instantiate instance]. rewrite Expr.
  rewrite <- (symbolic_satisfies_instance alpha pi Abs (instantiate env ns)).
  rewrite Names, hm_names_instance. reflexivity.
Qed.

(** Если образ открытого выражения при покрываемой модели ground,
    остаточная подстановка не может изменить его в другой ground-образ. *)
Lemma hm_application_ground_image_cover :
    forall expr value model residual,
    hm_ground_expression (instance model expr) ->
    instance residual (instance model expr) = value ->
    instance model expr = value.
Proof.
  intros expr value model residual Ground Factor.
  now rewrite (hm_ground_expression_instance (instance model expr)
    Ground residual) in Factor.
Qed.

(** Факторизация на сырой поддержке и ground-отражение покрываемого запроса
    заставляют всякую покрываемую модель удовлетворять уравнению [W+]. *)
Lemma hm_application_cover_model_ground_equation :
    forall bound expr value model pi residual,
    ids_below bound expr ->
    SI.symbolic_factor bound pi model residual ->
    instance pi expr = value ->
    hm_ground_expression (instance model expr) ->
    instance model expr = value.
Proof.
  intros bound expr value model pi residual Below Factor Image Ground.
  apply hm_application_ground_image_cover with (residual := residual); auto.
  rewrite instance_compose.
  rewrite (instance_same_below bound
    (fun x => instance residual (model x)) pi expr); auto.
Qed.

(** Совпадение со старой моделью на её сырой границе сохраняет
    поглощение канонического входа; образы старой модели не ограничены. *)
Lemma hm_application_absorbs_same_below :
    forall bound alpha rho model,
    symbolic_canonical_shape bound alpha ->
    guided_absorbs rho alpha ->
    same_below bound model rho ->
    guided_absorbs model alpha.
Proof.
  intros bound alpha rho model [_ [Images [Fresh Idem]]] Abs Same x.
  unfold guided_absorbs in Abs |- *.
  destruct (lt_dec (fst x) bound) as [Old|New].
  - rewrite (instance_same_below bound model rho (alpha x)).
    + rewrite (Same x Old). apply Abs.
    + now apply Images.
    + exact Same.
  - rewrite Fresh by lia. reflexivity.
Qed.

(** Новая модель остаётся моделью исходного хранилища, когда все его
    фактические связи находятся ниже границы выделения layout. *)
Lemma hm_application_old_store_model :
    forall s start rho model,
    store_below start (store s) ->
    store_model rho (store s) -> same_below start model rho ->
    store_model model (store s).
Proof.
  intros s start rho model Below Model Same.
  eapply store_model_transport; [exact Below| |exact Model].
  intros x X. symmetry. now apply Same.
Qed.

(** Табличная модель layout сохраняет поглощение исходной канонической
    оценки, если все новые слоты выделяются не раньше старой границы.
    Это связывает полученную из чистого вывода совместность уравнений
    с требованием принципиального входа; никаких ответов поиска нет. *)
Theorem hm_application_observed_layout_absorbing_model :
    forall source h r bound level rho alpha old names frames local
      value target start out,
    old <= start ->
    symbolic_canonical_shape old alpha ->
    guided_absorbs rho alpha ->
    scoped_instance rho ->
    hm_observed_stack rho names frames local ->
    hm_lexical_stack names local ->
    hm_layout_stack_linear frames ->
    hm_ground_expression value ->
    ids_below start target ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    ranked_uniform h r bound level
      (local ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 value (hm_names names) (instance rho target))) ->
    hm_layout_expr frames value target start level out ->
    exists table model,
      model = hm_constraint_extend table rho /\
      map fst table = hm_layout_slots out /\
      Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) table /\
      scoped_instance model /\
      guided_absorbs model alpha /\
      same_below start model rho /\
      hm_observed_stack model names frames local /\
      equations_model model (hm_layout_work out).
Proof.
  intros source h r bound level rho alpha old names frames local value target
    start out Old Canon Abs Scoped Stack Lexical Linear Ground Target Frames
    Derivation Layout.
  destruct (hm_observed_canonical_layout_model source h r bound level rho
    names frames local value target start out Scoped Stack Lexical Linear
    Ground Target Frames Derivation Layout)
    as (table & Slots & TableScoped & ModelScoped & Same & Observed & Model).
  exists table, (hm_constraint_extend table rho).
  repeat split; auto.
  eapply hm_application_absorbs_same_below; [exact Canon|exact Abs|].
  intros x Below. apply Same. lia.
Qed.

(** Принципиальный вход нормализованной системы можно выбрать по модели,
    извлечённой из чистого вывода. Модель расширяет [rho] только за
    границей, поэтому полученная факторизация относится и к исходной [rho].
    Происхождение наблюдательного стека и ground-формы явно задано. *)
Theorem hm_application_observed_principal_input :
    forall source h r bound level rho alpha old n names frames local
      value target start out s,
    old + n <= next_id s -> old + n <= start ->
    symbolic_canonical_shape old alpha -> guided_absorbs rho alpha ->
    fresh_state s -> store_below start (store s) ->
    equations_below (next_id s)
      (hm_local_normalize_work alpha (hm_layout_work out)) ->
    scoped_store (store s) -> store_normalizes (store s) ->
    scoped_instance rho -> store_model rho (store s) ->
    hm_observed_stack rho names frames local ->
    hm_lexical_stack names local ->
    hm_layout_stack_linear frames ->
    hm_ground_expression value ->
    ids_below start target ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    ranked_uniform h r bound level
      (local ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 value (hm_names names) (instance rho target))) ->
    hm_layout_expr frames value target start level out ->
    exists result sigma delta pi,
      unify (hm_local_normalize_work alpha (hm_layout_work out)) s
        (Some result) /\
      scoped_instance sigma /\ scoped_instance delta /\ scoped_instance pi /\
      guided_absorbs pi alpha /\
      SI.symbolic_factor (old + n) rho pi delta /\
      (forall x, pi x = instance sigma (alpha x)) /\
      equations_model pi (hm_layout_work out).
Proof.
  intros source h r bound level rho alpha old n names frames local value
    target start out s Limit Start Canon Abs Fresh StoreBelow Below StoreScoped Normal
    Scoped StoreModel Stack Lexical Linear Ground Target Frames Derivation Layout.
  destruct (hm_application_observed_layout_absorbing_model source h r bound
    level rho alpha old names frames local value target start out ltac:(lia)
    Canon Abs Scoped Stack Lexical Linear Ground Target Frames Derivation Layout)
    as (table & model & Eq & Slots & TableScoped & ModelScoped & ModelAbs &
      Same & Observed & Model).
  assert (StoreModel' : store_model model (store s)).
  { eapply hm_application_old_store_model; eauto. }
  destruct (hm_local_normalized_principal_input (hm_layout_work out) s old n
    alpha model Limit Canon ModelAbs Fresh Below StoreScoped Normal ModelScoped
    StoreModel' Model)
    as (result & sigma & delta & pi & Run & Sigma & Delta & Pi & PiAbs &
      Factor & PiEq & PiModel & Principal).
  exists result, sigma, delta, pi.
  split; [exact Run|].
  split; [exact Sigma|]. split; [exact Delta|]. split; [exact Pi|].
  split; [exact PiAbs|]. split.
  - intros x X. rewrite <- (Same x) by lia. now apply Factor.
  - split; assumption.
Qed.

(** Принципиальный вход для системы, дополненной уравнением открытого
    выражения [expr] с его ground-образом [value]. Нормализация [alpha]
    применяется ровно один раз ко всей расширенной системе. Универсальная
    факторизация относится именно к её моделям, а не ко всем моделям
    прежней системы layout. *)
Theorem hm_application_observed_principal_input_ground_image :
    forall source h r bound level rho alpha old n names frames local
      expr value target start out s,
    old + n <= next_id s -> old + n <= start ->
    symbolic_canonical_shape old alpha -> guided_absorbs rho alpha ->
    fresh_state s -> store_below start (store s) ->
    equations_below (next_id s)
      (hm_local_normalize_work alpha
        ((expr, value) :: hm_layout_work out)) ->
    scoped_store (store s) -> store_normalizes (store s) ->
    scoped_instance rho -> store_model rho (store s) ->
    hm_observed_stack rho names frames local ->
    hm_lexical_stack names local ->
    hm_layout_stack_linear frames ->
    hm_ground_expression value -> instance rho expr = value ->
    ids_below start expr -> ids_below start target ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
    ranked_uniform h r bound level
      (local ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 value (hm_names names) (instance rho target))) ->
    hm_layout_expr frames value target start level out ->
    exists result sigma delta pi,
      unify (hm_local_normalize_work alpha
        ((expr, value) :: hm_layout_work out)) s (Some result) /\
      scoped_instance sigma /\ scoped_instance delta /\ scoped_instance pi /\
      guided_absorbs pi alpha /\
      SI.symbolic_factor (old + n) rho pi delta /\
      (forall x, pi x = instance sigma (alpha x)) /\
      instance pi expr = value /\
      equations_model pi (hm_layout_work out) /\
      (forall model, store_model model (store s) -> scoped_instance model ->
        guided_absorbs model alpha ->
        equations_model model ((expr, value) :: hm_layout_work out) ->
        exists residual, scoped_instance residual /\
          store_model residual (store result) /\
          SI.symbolic_factor (old + n) model pi residual).
Proof.
  intros source h r bound level rho alpha old n names frames local expr value
    target start out s Limit Start Canon Abs Fresh StoreBelow Below StoreScoped
    Normal Scoped StoreModel Stack Lexical Linear Ground ExprValue ExprBound
    TargetBound Frames Derivation Layout.
  destruct (hm_application_observed_layout_absorbing_model source h r bound
    level rho alpha old names frames local value target start out ltac:(lia)
    Canon Abs Scoped Stack Lexical Linear Ground TargetBound Frames Derivation Layout)
    as (table & model & Eq & Slots & TableScoped & ModelScoped & ModelAbs &
      Same & Observed & Model).
  assert (StoreModel' : store_model model (store s)).
  { eapply hm_application_old_store_model; eauto. }
  assert (ModelPlus : equations_model model ((expr, value) :: hm_layout_work out)).
  { constructor; [|exact Model]. simpl.
    rewrite (instance_same_below start model rho expr ExprBound Same).
    rewrite ExprValue. symmetry. now apply hm_ground_expression_instance. }
  destruct (hm_local_normalized_principal_input
    ((expr, value) :: hm_layout_work out) s old n alpha model
    Limit Canon ModelAbs Fresh Below StoreScoped Normal ModelScoped
    StoreModel' ModelPlus)
    as (result & sigma & delta & pi & Run & Sigma & Delta & Pi & PiAbs &
      Factor & PiEq & PiModel & Principal).
  assert (PiExpr : instance pi expr = value).
  { inversion PiModel as [|? ? Head Tail]. simpl in Head.
    rewrite (hm_ground_expression_instance value Ground pi) in Head.
    exact Head. }
  assert (PiWork : equations_model pi (hm_layout_work out)).
  { inversion PiModel; assumption. }
  exists result, sigma, delta, pi.
  split; [exact Run|].
  split; [exact Sigma|]. split; [exact Delta|]. split; [exact Pi|].
  split; [exact PiAbs|]. split.
  - intros x X. rewrite <- (Same x) by lia. now apply Factor.
  - repeat split; assumption.
Qed.
