From Stdlib Require Import List Arith Lia
  Wellfounded.Lexicographic_Product Wellfounded.Inverse_Image.
Import ListNotations.
Require Rule.RuleTranslationContext.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Reduction.Demand.RuleReductionDemandAnnotations
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Demand.RuleReductionDemandResidual
  Rule.Reduction.Demand.RuleReductionDemandQuantitativeCut
  tests.RuleLexicalSaturation
  tests.RuleDependencyGraphExamples
  Rule.Reduction.Lexical.RuleReductionLexicalInduction
  Rule.Reduction.Lexical.RuleReductionLexicalSymbolicOrigin
  Rule.Reduction.Lexical.RuleReductionLexicalDependencyGraph.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module SG := RulePreparationSymbolicGeneralization.
Require tests.RuleSymbolicInterfaceExamples.
Require Import Rule.Preparation.RulePreparationSymbolic.
Module SIE := RuleSymbolicInterfaceExamples.
Module SI := RulePreparationSymbolicInterface.
Module Lex := RuleLexicalSaturation.
Module Sound := RuleTranslationContext.
Module DG := RuleDependencyGraphExamples.
Module Base := RuleReductionLexicalDependencyGraph.
Module LI := RuleReductionLexicalInduction.

(** * Обратный разрез не уменьшает число обращений к закону

    Этот пример проверяет конкретную нормализацию, а не опровергает
    полноту. Запрос и образец истинны, заключение и продолжение равны
    одному замкнутому атому. Производная является фактом этого атома,
    а закон — тем же фактом под истинной охраной. *)

(** Продолжение и заключение используют один предикат и константу. *)
Definition plus_atom : RF.goal Empty_set := RF.GAtom 0 (Cst 0).

(** Полная конструкция с пустым телескопом связанных имён. *)
Definition plus_rule : RF.goal Empty_set :=
  RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) plus_atom.

(** Чистый закон, полученный структурным переводом конструкции. *)
Definition plus_law : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DImplies PF.GTrue 0 (Cst 0);
     PF.closure_env := closed_environment |}.

(** Конкретная производная успешного запроса. *)
Definition plus_derived : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DAtom 0 (Cst 0);
     PF.closure_env := closed_environment |}.

(** Полный matcher успешно подготавливает правило при любой подстановке. *)
Lemma plus_prepare : forall old level initial,
  symbolic_prepare old level initial closed_environment
    RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) =
  Some ([], RF.GTrue, RF.DAtom 0 (Cst 0), StoreImpl.empty).
Proof. reflexivity. Qed.

(** Настоящая подготовка на любом нормализуемом хранилище тоже успешна
    и не изменяет состояние: здесь не требуется обещание ответа запроса. *)
Lemma plus_actual_prepare :
  forall level s (S : store_normalizes (store s))
    (env : environment Empty_set),
  RulePreparation.prepare level s S env RF.GTrue 0 RF.GTrue
    (RF.DAtom 0 (Cst 0)) =
  Some ([], RF.GTrue, RF.DAtom 0 (Cst 0), StoreImpl.empty, s).
Proof. reflexivity. Qed.

(** Символическое вычисление действительно возвращает атомарный факт,
    независимо от контекста и решения запроса. *)
Lemma plus_symbolic_derived : forall theta matching ctx,
  SG.symbolic_derived theta matching closed_environment RF.GTrue RF.GTrue
    (RF.DAtom 0 (Cst 0)) [] ctx = RF.DAtom 0 (Cst 0).
Proof. reflexivity. Qed.

(** Точный локальный контракт выполняется для любого корректного или
    некорректного контекста, любой области имён и всех требуемых
    подстановок: производная непосредственно доказывает продолжение. *)
Lemma plus_local_contract :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0))
    plus_atom ctx env old level.
Proof.
  intros ctx env old level.
  unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepared bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  assert (Prepare :
    symbolic_prepare old level initial env RF.GTrue 0 RF.GTrue
      (RF.DAtom 0 (Cst 0)) =
    Some ([], RF.GTrue, RF.DAtom 0 (Cst 0), StoreImpl.empty)).
  { reflexivity. }
  rewrite Prepare in Prepared. inversion Prepared; subst.
  cbn zeta.
  unfold plus_atom. simpl.
  eapply U_atom; [now left|].
  simpl. constructor. reflexivity.
Qed.

(** Тот же локальный контракт не зависит от типа связанных имён. *)
Lemma plus_local_contract_any :
  forall B ctx (env : environment B) old level,
  local_symbolic_rule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0))
    (RF.GAtom 0 (Cst 0)) ctx env old level.
Proof.
  intros B ctx env old level.
  unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepared bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  unfold symbolic_prepare in Prepared. cbn in Prepared.
  inversion Prepared; subst.
  cbn zeta. unfold SG.symbolic_derived.
  cbn [SG.symbolic_goal_support SG.symbolic_clause_support
    SG.symbolic_term_support SG.symbolic_context_support SG.RD.list_minus].
  cbn [RuleTranslation.translate_clause solution_context solution_closure
    solution_goal solution_term].
  eapply U_atom; [now left|]. apply UB_fact. reflexivity.
Qed.

(** Единственный возможный вид достижимых формул этого примера: истина,
    нужный атом, исходное правило или константный программный факт. *)
Definition plus_reachable_shape (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      match g with
      | RF.GTrue => True
      | RF.GAtom p t => p = 0 /\ t = Cst 0
      | RF.GRule q n a d k =>
          n = 0 /\ q = RF.GTrue /\ a = RF.GTrue /\
          d = RF.DAtom 0 (Cst 0) /\ k = RF.GAtom 0 (Cst 0)
      | _ => False
      end
  | Symbolic_clause B d => d = RF.DAtom 0 (Cst 0)
  end.

(** Замыкание по подформулам и всем допустимым символическим производным
    сохраняет указанную форму: пустой телескоп всегда даёт тот же факт. *)
Lemma plus_reachable_shape_proof :
  forall f, symbolic_reachable plus_rule [] f -> plus_reachable_shape f.
Proof.
  intros f Reach. induction Reach.
  - simpl. auto.
  - inversion H.
  - destruct f as [B g|B d].
    + destruct g; simpl in IHReach; try contradiction;
        try solve [inversion H].
      destruct IHReach as [N [Q [A [D K]]]].
      subst. inversion H; subst; simpl; auto.
      * change ((fun z : {X : Type & RF.goal X} =>
          plus_reachable_shape (Symbolic_goal _ (projT2 z)))
          (existT _ B q0)).
        rewrite H3. simpl. auto.
      * change ((fun z : {X : Type & {n : nat & RF.goal (RF.binders n X)}} =>
          plus_reachable_shape (Symbolic_goal _ (projT2 (projT2 z))))
          (existT _ B (existT _ 0 a0))).
        rewrite H5. simpl. auto.
      * change ((fun z : {X : Type & {n : nat & RF.clause (RF.binders n X)}} =>
          plus_reachable_shape (Symbolic_clause _ (projT2 (projT2 z))))
          (existT _ B (existT _ 0 d0))).
        rewrite H6. reflexivity.
      * change ((fun z : {X : Type & RF.goal X} =>
          plus_reachable_shape (Symbolic_goal _ (projT2 z)))
          (existT _ B k0)).
        rewrite H7. simpl. auto.
    + destruct d; simpl in IHReach; try discriminate; inversion H.
  - simpl in IHReach.
    destruct IHReach as [N [Q [A [D K]]]].
    subst n q a d k.
    match goal with
    | Prep : symbolic_prepare _ _ _ _ _ _ _ _ = Some _ |- _ =>
        unfold symbolic_prepare in Prep; cbn in Prep; inversion Prep; subst
    end.
    unfold plus_reachable_shape, SG.symbolic_derived.
    cbn [SG.symbolic_goal_support SG.symbolic_clause_support
      SG.symbolic_term_support SG.symbolic_context_support SG.RD.list_minus].
    reflexivity.
Qed.

(** Полный глобальный символический инвариант выполняется, а не только
    локальный контракт корневого правила. *)
Theorem plus_symbolic_invariant : symbolic_invariant plus_rule [].
Proof.
  intros B q n a d k ctx env old level Reach Context CW EW GW.
  pose proof (plus_reachable_shape_proof _ Reach) as Shape.
  simpl in Shape. destruct Shape as [N [Q [A [D K]]]].
  subst n q a d k. apply plus_local_contract_any.
Qed.

(** Чистый закон из обратного cut не является достижимой программной
    подформулой расширенного синтаксиса: в замыкании есть лишь факт.
    Поэтому к чистому префиксу с этим законом нельзя непосредственно
    применить [symbolic_invariant] как к достижимому Rule-контексту. *)
Theorem plus_reverse_law_not_symbolically_reachable :
  ~ symbolic_reachable plus_rule []
    (Symbolic_clause Empty_set (RF.DImplies RF.GTrue 0 (Cst 0))).
Proof.
  intro Reach.
  pose proof (plus_reachable_shape_proof _ Reach) as Shape.
  simpl in Shape. discriminate.
Qed.


(** * Внешний ghost-закон в запросе вложенного правила

    Внешний запрос [P(0)] сопоставляется с образцом [P(X)] и даёт
    конкретный факт [Q(0)]. Исходный чистый закон, напротив, позволяет
    получить [Q(1)] из программного факта [P(1)]. Продолжение выбирает
    вложенное правило с запросом [Q(1)]. Другая ветвь продолжения истинна:
    пример не опровергает существование другого продуктивного вывода. *)

(** Вложенное правило запрашивает именно другой экземпляр заключения. *)
Definition plus_ghost_inner : RF.goal Empty_set :=
  RF.GRule Lex.lexical_right 0 Lex.lexical_right
    (RF.DAtom 2 (Cst 0)) RF.GTrue.

(** Внешнее продолжение допускает смену ветви, необходимую инварианту. *)
Definition plus_ghost_continuation : RF.goal Empty_set :=
  RF.GOr RF.GTrue plus_ghost_inner.

(** Внешнее правило использует существующий проверенный полный matcher. *)
Definition plus_ghost_outer : RF.goal Empty_set :=
  RF.GRule Lex.lexical_query 1 Lex.lexical_premise Lex.lexical_conclusion
    plus_ghost_continuation.

(** Внутренний локальный контракт верен для любого контекста: его
    продолжение истинно, а вывод запроса не предполагается заранее. *)
Lemma plus_ghost_inner_local :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule Lex.lexical_right 0 Lex.lexical_right
    (RF.DAtom 2 (Cst 0)) RF.GTrue ctx env old level.
Proof.
  intros ctx env old level. unfold local_symbolic_rule.
  intros. cbn zeta. simpl. constructor.
Qed.

(** Внешний локальный контракт также выполнен во всех контекстах:
    продолжение может выбрать истинную левую альтернативу. *)
Lemma plus_ghost_outer_local :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule Lex.lexical_query 1 Lex.lexical_premise
    Lex.lexical_conclusion plus_ghost_continuation ctx env old level.
Proof.
  intros ctx env old level. unfold local_symbolic_rule.
  intros. cbn zeta. unfold plus_ghost_continuation. simpl.
  apply U_or_l. constructor.
Qed.

(** Полный matcher действительно принимает вложенный вызов при пустом
    телескопе; этот факт не утверждает существование ответа запроса. *)
Lemma plus_ghost_inner_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    Lex.lexical_right 0 Lex.lexical_right (RF.DAtom 2 (Cst 0)) =
  Some ([], Lex.lexical_right, RF.DAtom 2 (Cst 0), StoreImpl.empty).
Proof. reflexivity. Qed.

(** Та же подготовка действительно успешна на любом нормализуемом
    хранилище; она не удостоверяет, что вложенный запрос разрешим. *)
Lemma plus_ghost_inner_actual_prepare :
  forall level s (S : store_normalizes (store s)),
  RulePreparation.prepare level s S closed_environment
    Lex.lexical_right 0 Lex.lexical_right (RF.DAtom 2 (Cst 0)) =
  Some ([], Lex.lexical_right, RF.DAtom 2 (Cst 0), StoreImpl.empty, s).
Proof. reflexivity. Qed.

(** Чистый исходный вывод действительно выбирает правую ветвь, и запрос
    вложенного правила доказывается с использованием внешнего закона. *)
Lemma plus_ghost_selected_source :
  uniform 0 0 (Sound.translate_context Lex.lexical_program)
    Empty_set closed_environment (RuleTranslation.translate_goal plus_ghost_outer).
Proof.
  unfold plus_ghost_outer. simpl. apply U_and.
  - exact SIE.counterexample_query_succeeds.
  - apply U_implies. unfold plus_ghost_continuation, plus_ghost_inner.
    simpl. apply U_or_r. apply U_and.
    + exact SIE.counterexample_law_applies.
    + apply U_implies. constructor.
Qed.

(** После точного символического push внешний ghost-закон нельзя просто
    удалить из выбранного запроса вложенного правила: конкретная производная
    и оба исходных факта не выводят [Q(1)]. Обобщённый инвариант под
    произвольным ghost-префиксом не следует из этого примера и не вводится. *)
Theorem plus_ghost_query_not_admissible :
  ~ uniform 0 0
      (Sound.translate_context (Lex.lexical_derived_closure ::
        Lex.lexical_program))
      Empty_set closed_environment (RuleTranslation.translate_goal Lex.lexical_right).
Proof. exact Lex.lexical_pushed_right_impossible. Qed.

(** То же препятствие возникает после настоящей подготовки и конкретного
    конечного ответа внешнего запроса. Этот ответ представляет тождественное
    решение, а [derive_ctx] уже вычислена по нему; невозможность вложенного
    запроса сохраняется на произвольных границах и уровнях. Наличие другого
    вывода внешнего продолжения не исключается. *)
Theorem plus_ghost_actual_outer_query :
  RulePreparation.prepare 0 DG.dependency_rank_state
    DG.dependency_rank_state_normal closed_environment Lex.lexical_query 1
    Lex.lexical_premise Lex.lexical_conclusion =
  Some ([(0, 0)], Lex.lexical_open_premise, Lex.lexical_open_conclusion,
    Lex.lexical_matching, DG.dependency_long_prepared_state) /\
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf Lex.lexical_program closed_environment 0
      Lex.lexical_query DG.dependency_long_prepared_state)
    DG.dependency_long_prepared_state /\
  represents_below (next_id DG.dependency_long_prepared_state)
    (fun x => LVar x) DG.dependency_long_prepared_state /\
  forall bound level,
  ~ uniform bound level (Sound.translate_context DG.dependency_long_actual_context)
      Empty_set closed_environment (RuleTranslation.translate_goal Lex.lexical_right).
Proof.
  split; [exact DG.dependency_long_actual_prepare|].
  split.
  - apply RuleReductionCertificateFinite.finite_certificate_emits.
    exact DG.dependency_long_query_certificate.
  - split; [exact DG.dependency_long_query_represents_identity|].
    intros bound level.
    rewrite DG.dependency_long_actual_context_translation.
    exact (DG.dependency_long_right_impossible_all_bounds bound level).
Qed.

(** * Неограниченный запас при смене всей ветви

    В этих формулах меняется только длина истинной альтернативы.
    Исходный чистый вывод всегда выбирает короткую правую альтернативу.
    После фактического push правая альтернатива невозможна, и любой вывод
    обязан пройти всю левую. Это исключает равномерный бюджет, зависящий
    только от фиксированных высот исходного вывода и запроса, но не бюджет,
    учитывающий полный синтаксис или иную информацию о доказательстве. *)

(** Длинная истинная альтернатива и короткий другой экземпляр закона. *)
Definition plus_budget_continuation (depth : nat) : RF.goal Empty_set :=
  RF.GOr (Base.dependency_truth_spine depth) Lex.lexical_right.

(** Правило с неизменными запросом, образцом и заключением. *)
Definition plus_budget_rule (depth : nat) : RF.goal Empty_set :=
  RF.GRule Lex.lexical_query 1 Lex.lexical_premise Lex.lexical_conclusion
    (plus_budget_continuation depth).

(** Свободная логическая поддержка обеих альтернатив пуста для любой
    подстановки, независимо от длины истинной цепочки. *)
Lemma plus_budget_support_empty :
  forall depth theta,
  SG.symbolic_goal_support theta closed_environment
    (plus_budget_continuation depth) = [].
Proof.
  intros depth theta. unfold plus_budget_continuation, Lex.lexical_right.
  simpl. induction depth as [|depth IH]; simpl in *; auto.
Qed.

(** Точный локальный контракт выполняется для любой длины и любого
    контекста: целиком выбирается истинная альтернатива. *)
Lemma plus_budget_local :
  forall depth ctx (env : environment Empty_set) old level,
  local_symbolic_rule Lex.lexical_query 1 Lex.lexical_premise
    Lex.lexical_conclusion (plus_budget_continuation depth) ctx env old level.
Proof.
  intros depth ctx env old level. unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepare bound target theta residual
    Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  cbn zeta. unfold plus_budget_continuation. simpl.
  apply U_or_l. apply Base.dependency_truth_spine_uniform.
Qed.

(** Высота исходного перевода ограничена одним и тем же числом при любой
    длине другой альтернативы: доказательство выбирает правую ветвь. *)
Lemma plus_budget_source :
  forall depth,
  bounded_uniform 7 0 0 (Sound.translate_context Lex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal (plus_budget_rule depth)).
Proof.
  intro depth. unfold plus_budget_rule. simpl. apply BU_and.
  - eapply BU_atom with (c := SIE.counterexample_query_fact).
    + simpl. now left.
    + unfold SIE.counterexample_query_fact. simpl.
      apply BUB_fact. reflexivity.
  - apply BU_implies. unfold plus_budget_continuation. simpl.
    apply BU_or_r.
    eapply BU_atom with (c := SIE.counterexample_law); [now left|].
    unfold SIE.counterexample_law. simpl.
    eapply BUB_forall with (witness := Cst 1).
    + split; [intros i []|exact I].
    + eapply BUB_rule; [reflexivity|].
      eapply BU_atom with (c := SIE.counterexample_input).
      * simpl. now right; right; left.
      * unfold SIE.counterexample_input. simpl. apply BUB_fact. reflexivity.
Qed.

(** Сам запрос после фактического ответа имеет высоту один при его
    канонической подстановке. Эта оценка не зависит от длины продолжения. *)
Lemma plus_budget_actual_query_height :
  bounded_uniform 1 1 0
    (solution_context
      (normal_substitution (store DG.dependency_long_prepared_state)
        DG.dependency_long_prepared_normal)
      (Sound.translate_context Lex.lexical_program))
    Empty_set
    (solution_environment
      (normal_substitution (store DG.dependency_long_prepared_state)
        DG.dependency_long_prepared_normal) closed_environment)
    (solution_goal
      (normal_substitution (store DG.dependency_long_prepared_state)
        DG.dependency_long_prepared_normal)
      (RuleTranslation.translate_goal Lex.lexical_query)).
Proof.
  eapply BU_atom.
  - simpl. now left.
  - simpl. apply BUB_fact. reflexivity.
Qed.

(** Ни один вывод продолжения после реального ответа не помещается в
    высоту, не превосходящую длину левой цепочки. Правая ветвь недоказуема
    при любой границе; левая требует собственной структурной глубины. *)
Lemma plus_budget_actual_lower :
  forall depth height bound level, height <= depth ->
  ~ bounded_uniform height bound level
      (Sound.translate_context DG.dependency_long_actual_context)
      Empty_set closed_environment
      (RuleTranslation.translate_goal (plus_budget_continuation depth)).
Proof.
  intros depth height bound level Le U.
  rewrite DG.dependency_long_actual_context_translation in U.
  unfold plus_budget_continuation in U.
  cbn [RuleTranslation.translate_goal] in U.
  rewrite Base.dependency_truth_spine_translation in U.
  destruct height as [|height].
  - exact (bounded_uniform_zero_observation _ _ _ _ _ _ _ U eq_refl).
  - pose proof (bounded_uniform_or_observation _ _ _ _ _ _ _ U) as Obs.
    simpl in Obs. destruct (Obs height eq_refl) as [Left|Right].
    + eapply (Base.dependency_truth_spine_height_lower depth height);
        [lia|exact Left].
    + apply (DG.dependency_long_right_impossible_all_bounds bound level).
      exact ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ Right).
Qed.

(** Для любого предложенного натурального бюджета существует правило с
    фиксированным чистым исходным бюджетом семь, фактическим ответом того же
    запроса и точным локальным контрактом, но без вывода продолжения в
    предложенном бюджете. Условия глобального инварианта и matching для
    целой задачи здесь не утверждаются. *)
Theorem plus_no_syntax_blind_budget :
  forall budget,
  (forall ctx (env : environment Empty_set) old level,
    local_symbolic_rule Lex.lexical_query 1 Lex.lexical_premise
      Lex.lexical_conclusion (plus_budget_continuation budget)
      ctx env old level) /\
  bounded_uniform 7 0 0 (Sound.translate_context Lex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal (plus_budget_rule budget)) /\
  (forall theta, SG.symbolic_goal_support theta closed_environment
    (plus_budget_continuation budget) = []) /\
  RulePreparation.prepare 0 DG.dependency_rank_state
    DG.dependency_rank_state_normal closed_environment Lex.lexical_query 1
    Lex.lexical_premise Lex.lexical_conclusion =
  Some ([(0, 0)], Lex.lexical_open_premise, Lex.lexical_open_conclusion,
    Lex.lexical_matching, DG.dependency_long_prepared_state) /\
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf Lex.lexical_program closed_environment 0
      Lex.lexical_query DG.dependency_long_prepared_state)
    DG.dependency_long_prepared_state /\
  bounded_uniform 1 1 0
    (solution_context
      (normal_substitution (store DG.dependency_long_prepared_state)
        DG.dependency_long_prepared_normal)
      (Sound.translate_context Lex.lexical_program))
    Empty_set
    (solution_environment
      (normal_substitution (store DG.dependency_long_prepared_state)
        DG.dependency_long_prepared_normal) closed_environment)
    (solution_goal
      (normal_substitution (store DG.dependency_long_prepared_state)
        DG.dependency_long_prepared_normal)
      (RuleTranslation.translate_goal Lex.lexical_query)) /\
  represents_below (next_id DG.dependency_long_prepared_state)
    (fun x => LVar x) DG.dependency_long_prepared_state /\
  ~ bounded_uniform budget 1 0
      (Sound.translate_context DG.dependency_long_actual_context)
      Empty_set closed_environment
      (RuleTranslation.translate_goal (plus_budget_continuation budget)).
Proof.
  intro budget. split; [apply plus_budget_local|].
  split; [apply plus_budget_source|].
  split; [apply plus_budget_support_empty|].
  split; [exact DG.dependency_long_actual_prepare|]. split.
  - apply RuleReductionCertificateFinite.finite_certificate_emits.
    exact DG.dependency_long_query_certificate.
  - split; [exact plus_budget_actual_query_height|].
    split; [exact DG.dependency_long_query_represents_identity|].
    apply plus_budget_actual_lower. reflexivity.
Qed.

(** Исходный чистый перевод выводим из пустой программы. *)
Lemma plus_pure :
  uniform 0 0 [] Empty_set closed_environment
    (RuleTranslation.translate_goal plus_rule).
Proof.
  simpl. apply U_and; [constructor|].
  apply U_implies. eapply U_atom; [now left|].
  simpl. apply UB_rule; [reflexivity|constructor].
Qed.

(** Закон необходим: в пустой программе атом не выводится. *)
Lemma plus_atom_no_base : forall n l,
  ~ uniform n l [] Empty_set closed_environment (PF.GAtom 0 (Cst 0)).
Proof.
  intros n l U.
  destruct (herbrand_uniform_atomic_back _ _ _ _ _ _ U)
    as [c [Member _]].
  inversion Member.
Qed.

(** Исходное продолжение обращается к отмеченному закону ровно один раз. *)
Lemma plus_law_demand :
  demand_uniform 0 0 [(true, plus_law)] Empty_set closed_environment
    (PF.GAtom 0 (Cst 0)) 1.
Proof.
  change (demand_uniform 0 0 [(true, plus_law)] Empty_set closed_environment
    (PF.GAtom 0 (Cst 0)) (demand_cost true + 0)).
  eapply DU_atom with (mark := true) (c := plus_law); [now left|].
  unfold plus_law; simpl. apply DB_rule; [reflexivity|constructor].
Qed.

(** Продолжение с конкретной производной также обращается к ней один раз;
    это обращение внутреннее: его обратная цепочка не содержит обращений. *)
Lemma plus_derived_demand :
  demand_uniform 0 0 [(true, plus_derived)] Empty_set closed_environment
    (PF.GAtom 0 (Cst 0)) 1 /\
  demand_back 0 0 [(true, plus_derived)] Empty_set closed_environment
    (PF.DAtom 0 (Cst 0)) 0 (Cst 0) 0.
Proof.
  split.
  - change (demand_uniform 0 0 [(true, plus_derived)] Empty_set
      closed_environment (PF.GAtom 0 (Cst 0)) (demand_cost true + 0)).
    eapply DU_atom with (mark := true) (c := plus_derived); [now left|].
    unfold plus_derived; simpl. constructor. reflexivity.
  - constructor. reflexivity.
Qed.

(** Ни один из этих счётчиков нельзя уменьшить до нуля, сохранив контекст
    и цель: удаление единственного отмеченного вхождения оставляет пустую
    программу. Поэтому повторный перенос через закон не является строгим
    убыванием числа обращений даже при внутреннем обращении. *)
Lemma plus_no_zero_demand :
  ~ demand_uniform 0 0 [(true, plus_law)] Empty_set closed_environment
      (PF.GAtom 0 (Cst 0)) 0 /\
  ~ demand_uniform 0 0 [(true, plus_derived)] Empty_set closed_environment
      (PF.GAtom 0 (Cst 0)) 0.
Proof.
  split; intro D; apply (plus_atom_no_base 0 0).
  - exact (derived_zero_demand_elimination 0 0 plus_law [] _ _ _ D).
  - exact (derived_zero_demand_elimination 0 0 plus_derived [] _ _ _ D).
Qed.

(** * Обратный разрез фактической производной

    Существование ответа требуется только для уже разобранного запроса.
    Это не существование ответа продолжения и не построение вывода
    uniform+rule. Полученная оценка служит чистому обратному переносу,
    но не является убывающей мерой. *)

(** На конструктивно выбранной границе любую корректную чистую секвенцию
    с фактической производной перед исходным законом можно заменить
    секвенцией без производной. Лексический префикс произволен; он не
    объявляется достижимым операционным контекстом. *)
Theorem plus_actual_reverse_cut :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    s (Sin : store_normalizes (store s)) vs a' d' sigma prepared
    mid (Smid : store_normalizes (store mid)) rho base_bound hq,
  let dc := {| RF.closure_binders := B;
    RF.closure_clause :=
      RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx;
    RF.closure_env := env |} in
  let derived := solution_closure rho
    (RuleTranslationContext.translate_closure dc) in
  let law := solution_closure rho {| PF.closure_binders := B;
    PF.closure_clause := RuleTranslation.law n
      (RuleTranslation.translate_goal a) (RuleTranslation.translate_clause d);
    PF.closure_env := env |} in
  let base := solution_context rho
    (RuleTranslationContext.translate_context ctx) in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.leaf_wf (dc :: ctx) env level k mid ->
  store_model rho (store mid) -> scoped_instance rho ->
  next_id s <= base_bound -> next_id mid <= base_bound ->
  bounded_uniform hq base_bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleTranslationContext.translate_context ctx)) B
    (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q)) ->
  exists bound, base_bound <= bound /\
    forall h m lev prefix C (e : environment C) (g : PF.goal C),
    bound <= m -> level <= lev ->
    PF.context_wf m lev (prefix ++ derived :: law :: base) ->
    PF.environment_wf m lev e -> PF.goal_wf m lev g ->
    bounded_uniform h m lev (prefix ++ derived :: law :: base) C e g ->
    bounded_uniform (h * S (hq + 2 + n)) m lev
      (prefix ++ law :: base) C e g.
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    rho base_bound hq. cbn zeta.
  intros WF Prepare Emits Leaf Model Scoped Bs Bm Query.
  destruct (residual_actual_atomic_realizer_exists B ctx env level q n a d k
    s Sin vs a' d' sigma prepared mid Smid rho base_bound hq
    WF Prepare Emits Leaf Model Scoped Bs Bm Query) as [bound [Bound [_ Real]]].
  exists bound. split; [exact Bound|].
  intros h m lev prefix C e g M L CW EW GW Proof.
  eapply (proj1 (quantitative_cut_wf_mutual _ _ bound level _ Real));
    [exact Proof|exact M|exact L|exact CW|exact EW|exact GW|reflexivity].
Qed.
