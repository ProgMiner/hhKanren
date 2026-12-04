Require Import tests.PureUniformAllBoundCut.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformObservations
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformStructural
  Pure.Uniform.PureUniformLemmaReuse
  Substitution.Substitution Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination.
Require Utils Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparationDerive
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge
  Rule.Derived.RuleDerivedEnvironment Rule.Derived.RuleDerivedTelescope
  Rule.Derived.RuleDerivedActualWitnesses
  Rule.RuleInstantiation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Search.Freshness.RuleSearchFreshnessSupport
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Search.RuleSearchSoundness
  Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.

Require Export tests.RuleReductionSymbolicSupportOpening.
Require Import tests.RuleSymbolicStrongFrame.
Require Import Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RD := RulePreparationDerive.
Module Bridge := RuleReductionSyntacticBridge.
Module Sound := RuleTranslationContext.
Module SG := RulePreparationSymbolicGeneralization.
Module PF := PureFormulas.
Module RP := RulePreparation.
Module RI := RuleInstantiation.
Module DE := RuleDerivedEnvironment.
Module DT := RuleDerivedTelescope.
Module SC := RuleSearchCompletenessSymbolic.
Module SI := RulePreparationSymbolicInterface.
Module RS := RuleSearch.
Module RSI := RuleSearchInvariants.
Module Sched := RuleSearchScheduling.

Print Assumptions symbolic_translate_solution_closure.
Print Assumptions symbolic_translate_solution_context.
Print Assumptions symbolic_translate_chosen_context.
Print Assumptions symbolic_chosen_uniform.


Print Assumptions symbolic_solution_binders_env.
Print Assumptions symbolic_solution_binders_formulas.
Print Assumptions symbolic_close_solution_goal.
Print Assumptions symbolic_open_telescope_solution.
Print Assumptions symbolic_prepare_after_solution.

(** * Кандидат конечного символического вывода

    Параметр [target] — отдельная оценка свободных логических имён;
    она применяется при наблюдении листьев и не переписывает входной
    контекст. Взаимные отношения содержат все конструкторы Rule-синтаксиса.
    Это определение конечных деревьев, а не утверждение о продуктивности,
    полноте или существовании ответа поиска. *)

(** Цель с оценкой [target] и сфокусированная обратная цепочка.
    В [SU_rule] явно предъявляются начальная оценка, результат полного
    matcher, решение запроса [alpha], остаток [beta] и следующая граница.
    Производная вычисляется один раз; в продолжении только старый контекст
    предварительно инстанцирован. *)
Inductive symbolic_uniform : nat -> nat -> RF.context -> forall B,
    environment B -> RF.goal B -> (variable -> runtime_term) -> Prop :=
| SU_true : forall old level ctx B (env : environment B) target,
    symbolic_uniform old level ctx B env RF.GTrue target
| SU_eq : forall old level ctx B (env : environment B) a b target,
    apply_bound_env (solution_environment target env) (solution_term target a) =
    apply_bound_env (solution_environment target env) (solution_term target b) ->
    symbolic_uniform old level ctx B env (RF.GEq a b) target
| SU_and : forall old level ctx B (env : environment B) a b target,
    symbolic_uniform old level ctx B env a target ->
    symbolic_uniform old level ctx B env b target ->
    symbolic_uniform old level ctx B env (RF.GAnd a b) target
| SU_or_l : forall old level ctx B (env : environment B) a b target,
    symbolic_uniform old level ctx B env a target ->
    symbolic_uniform old level ctx B env (RF.GOr a b) target
| SU_or_r : forall old level ctx B (env : environment B) a b target,
    symbolic_uniform old level ctx B env b target ->
    symbolic_uniform old level ctx B env (RF.GOr a b) target
| SU_exists : forall old level ctx B (env : environment B) g witness target,
    runtime_term_wf old level (subst_logical target witness) ->
    symbolic_uniform old level ctx (option B)
      (extend_environment witness env) g target ->
    symbolic_uniform old level ctx B env (RF.GExists g) target
| SU_forall : forall old level ctx B (env : environment B) g target,
    RF.context_wf old level (symbolic_solution_context target ctx) ->
    environment_wf old level (solution_environment target env) ->
    RF.goal_wf old level (RD.sigma_subst_goal target (RF.GForall g)) ->
    symbolic_uniform (S old) (S level) ctx (option B)
      (extend_environment (EVar (old, S level)) env) g target ->
    symbolic_uniform old level ctx B env (RF.GForall g) target
| SU_implies : forall old level ctx B (env : environment B) d g target,
    symbolic_uniform old level
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: ctx) B env g target ->
    symbolic_uniform old level ctx B env (RF.GImplies d g) target
| SU_atom : forall old level ctx B (env : environment B) p t c target,
    In c ctx ->
    symbolic_back old level ctx (RF.closure_binders c) (RF.closure_env c)
      (RF.closure_clause c) p
      (apply_bound_env (solution_environment target env) (solution_term target t))
      target ->
    symbolic_uniform old level ctx B env (RF.GAtom p t) target
| SU_rule : forall old level ctx B (env : environment B)
    q count (a : RF.goal (RF.binders count B))
    (d : RF.clause (RF.binders count B)) k
    initial target alpha beta vs a' d' matching next_old,
    scoped_instance initial -> scoped_instance target ->
    scoped_instance alpha -> scoped_instance beta ->
    SI.symbolic_factor old alpha initial alpha ->
    SI.symbolic_factor old target alpha beta ->
    RulePreparationSymbolic.symbolic_prepare old level initial env q count a d =
      Some (vs, a', d', matching) ->
    old + count <= next_old ->
    symbolic_uniform (old + count) level ctx B env q alpha ->
    symbolic_uniform next_old level
      (symbolic_chosen_context alpha (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx)
      B (solution_environment alpha env) (RD.sigma_subst_goal alpha k) beta ->
    symbolic_uniform old level ctx B env (RF.GRule q count a d k) target
with symbolic_back : nat -> nat -> RF.context -> forall B,
    environment B -> RF.clause B -> nat -> runtime_term ->
    (variable -> runtime_term) -> Prop :=
| SB_fact : forall old level ctx B (env : environment B) p h t target,
    apply_bound_env (solution_environment target env) (solution_term target h) = t ->
    symbolic_back old level ctx B env (RF.DAtom p h) p t target
| SB_rule : forall old level ctx B (env : environment B) g p h t target,
    apply_bound_env (solution_environment target env) (solution_term target h) = t ->
    symbolic_uniform old level ctx B env g target ->
    symbolic_back old level ctx B env (RF.DImplies g p h) p t target
| SB_and_l : forall old level ctx B (env : environment B) a b p t target,
    symbolic_back old level ctx B env a p t target ->
    symbolic_back old level ctx B env (RF.DAnd a b) p t target
| SB_and_r : forall old level ctx B (env : environment B) a b p t target,
    symbolic_back old level ctx B env b p t target ->
    symbolic_back old level ctx B env (RF.DAnd a b) p t target
| SB_forall : forall old level ctx B (env : environment B) d p t witness target,
    runtime_term_wf old level (subst_logical target witness) ->
    symbolic_back old level ctx (option B)
      (extend_environment witness env) d p t target ->
    symbolic_back old level ctx B env (RF.DForall d) p t target.





(** Подстановка, нарушающая неподвижность первого свежего имени. *)
Definition symbolic_fresh_interference (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then Cst 0 else LVar x.

(** Наблюдается именно содержимое хранилища matcher, а не только успешность
    подготовки. Предварительная подстановка не видит ещё не созданного
    имени, тогда как композиция после открытия заменяет его константой:
    matcher соответственно записывает связь либо оставляет хранилище пустым.
    Это контрпример перестановке без условия неподвижности, не контрпример
    утверждению о полноте или продуктивности поиска. *)
Example symbolic_prepare_fresh_interference :
  let q := @RF.GAtom Empty_set 0 (Cst 0) in
  let a := @RF.GAtom (option Empty_set) 0 (BVar None) in
  let d := @RF.DAtom (option Empty_set) 0 (Cst 0) in
  (match RulePreparationSymbolic.symbolic_prepare 0 0 (fun x => LVar x)
     (solution_environment symbolic_fresh_interference closed_environment)
     (RD.sigma_subst_goal symbolic_fresh_interference q) 1
     (RD.sigma_subst_goal symbolic_fresh_interference a)
     (RD.sigma_subst_clause symbolic_fresh_interference d) with
   | Some (_, _, _, matching) => StoreImpl.lookup (0, 0) matching
   | None => None
   end) = Some (Cst 0) /\
  (match RulePreparationSymbolic.symbolic_prepare 0 0
     (fun x => subst_logical (fun y => LVar y) (symbolic_fresh_interference x))
     closed_environment q 1 a d with
   | Some (_, _, _, matching) => StoreImpl.lookup (0, 0) matching
   | None => None
   end) = None.
Proof.
  vm_compute. rewrite !StoreImpl.lookup_empty. cbn.
  now rewrite StoreImpl.lookup_set_eq.
Qed.

(** Старая переменная запроса заменяется константой, а свежее имя остаётся
    неподвижным. Поэтому преобразованный matcher правомерен, но его результат
    не равен результату matcher до подстановки: сравниваются фактические
    записи, а не лишь факт успеха. *)
Definition symbolic_old_interference (x : variable) : runtime_term :=
  if variable_eq_dec x (1, 0) then Cst 7 else LVar x.

(** Неподвижность действительно выполняется на выделяемом имени. *)
Lemma symbolic_old_interference_fresh :
  forall x, In x (Terms.variable_block 2 0 1) ->
    symbolic_old_interference x = LVar x.
Proof.
  intros x I. cbn [Terms.variable_block] in I.
  destruct I as [<-|[]]. reflexivity.
Qed.

(** Пример сравнивает две независимые подготовки, не отождествляя их
    результирующие хранилища после нетождественной подстановки. *)
Example symbolic_prepare_matcher_changes :
  let q := @RF.GAtom Empty_set 0 (LVar (1, 0)) in
  let a := @RF.GAtom (option Empty_set) 0 (BVar None) in
  let d := @RF.DAtom (option Empty_set) 0 (Cst 0) in
  (match RulePreparationSymbolic.symbolic_prepare 2 0 (fun x => LVar x) closed_environment
     q 1 a d with
   | Some (_, _, _, matching) => StoreImpl.lookup (2, 0) matching
   | None => None
   end) = Some (LVar (1, 0)) /\
  (match RulePreparationSymbolic.symbolic_prepare 2 0 (fun x => LVar x)
     (solution_environment symbolic_old_interference closed_environment)
     (RD.sigma_subst_goal symbolic_old_interference q) 1
     (RD.sigma_subst_goal symbolic_old_interference a)
     (RD.sigma_subst_clause symbolic_old_interference d) with
   | Some (_, _, _, matching) => StoreImpl.lookup (2, 0) matching
   | None => None
   end) = Some (Cst 7).
Proof.
  vm_compute. rewrite !StoreImpl.lookup_empty. cbn.
  now rewrite !StoreImpl.lookup_set_eq.
Qed.

Print Assumptions symbolic_fresh_fixed_above.
Print Assumptions symbolic_initial_identity_composition.
Print Assumptions symbolic_prepare_fresh_interference.
Print Assumptions symbolic_old_interference_fresh.
Print Assumptions symbolic_prepare_matcher_changes.

(** * Проверка нетривиальности и границы корректности кандидата

    Следующие примеры непосредственно используют определённые выше
    конструкторы. Они не вводят дополнительных посылок о поиске и не
    утверждают существование ответов LTS. *)


(** В конкретной подготовке совпадают оба входа полного matcher; нулевой
    телескоп не выделяет имён, а matcher не меняет внутреннее хранилище. *)
Lemma symbolic_bad_prepare :
  RulePreparationSymbolic.symbolic_prepare 0 0 symbolic_identity closed_environment
    (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)) 0
    (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0))
    (@RF.DAtom Empty_set 0 (Cst 0)) =
  Some ([], RF.GEq (LVar (0, 0)) (Cst 0),
    RF.DAtom 0 (Cst 0), StoreImpl.empty).
Proof. vm_compute. reflexivity. Qed.

(** Неоднозначность за пустой границей: это допустимая по уровням
    подстановка, но она изменяет имя, отсутствующее в области факторизации. *)
Lemma symbolic_fresh_interference_scoped :
  scoped_instance symbolic_fresh_interference.
Proof.
  intros x. unfold symbolic_fresh_interference.
  destruct (variable_eq_dec x (0, 0)); simpl; auto; lia.
Qed.

(** Конкретное применение [SU_rule] с успешной подготовкой. Посылка
    запроса доказана под [alpha], а факторизация при границе ноль пуста. *)
Lemma symbolic_bad_rule_derivation :
  symbolic_uniform 0 0 [] Empty_set closed_environment
    (RF.GRule (RF.GEq (LVar (0, 0)) (Cst 0)) 0
      (RF.GEq (LVar (0, 0)) (Cst 0))
      (RF.DAtom 0 (Cst 0)) RF.GTrue) symbolic_identity.
Proof.
  eapply SU_rule with
    (initial := symbolic_identity) (alpha := symbolic_fresh_interference)
    (beta := symbolic_identity) (vs := [])
    (a' := RF.GEq (LVar (0, 0)) (Cst 0))
    (d' := RF.DAtom 0 (Cst 0)) (matching := StoreImpl.empty) (next_old := 0).
  - apply scoped_identity.
  - apply scoped_identity.
  - apply symbolic_fresh_interference_scoped.
  - apply scoped_identity.
  - intros x X. simpl in X. lia.
  - intros x X. simpl in X. lia.
  - exact symbolic_bad_prepare.
  - lia.
  - apply SU_eq. reflexivity.
  - apply SU_true.
Qed.

(** Однако чистый перевод такой цели не выводится: в целевой оценке запрос
    требует равенства свободной переменной и константы. Контрпример нарушает
    ограниченность исходного запроса границей ноль; он не опровергает
    условную корректность на корректных состояниях. *)
Theorem symbolic_uniform_not_unconditionally_sound :
  symbolic_uniform 0 0 [] Empty_set closed_environment
    (RF.GRule (RF.GEq (LVar (0, 0)) (Cst 0)) 0
      (RF.GEq (LVar (0, 0)) (Cst 0))
      (RF.DAtom 0 (Cst 0)) RF.GTrue) symbolic_identity /\
  ~ uniform 0 0 (solution_context symbolic_identity (Sound.translate_context []))
      Empty_set (solution_environment symbolic_identity closed_environment)
      (solution_goal symbolic_identity
        (RT.translate_goal
          (RF.GRule (RF.GEq (LVar (0, 0)) (Cst 0)) 0
            (RF.GEq (LVar (0, 0)) (Cst 0))
            (RF.DAtom 0 (Cst 0)) RF.GTrue))).
Proof.
  split; [apply symbolic_bad_rule_derivation|].
  intro U.
  pose proof (uniform_and_observation _ _ _ _ _ _ U) as [Q _].
  pose proof (uniform_equality_observation _ _ _ _ _ _ Q) as E.
  discriminate E.
Qed.

Print Assumptions scoped_identity.
Print Assumptions symbolic_bad_prepare.
Print Assumptions symbolic_fresh_interference_scoped.
Print Assumptions symbolic_bad_rule_derivation.
Print Assumptions symbolic_uniform_not_unconditionally_sound.

(** Нулевой телескоп и истинная посылка дают успешное полное сопоставление
    для произвольного лексического окружения. *)
Lemma symbolic_true_prepare :
  forall old level B (env : environment B),
    RulePreparationSymbolic.symbolic_prepare old level symbolic_identity env RF.GTrue 0 RF.GTrue
      (RF.DAtom 0 (Cst 0)) =
    Some ([], RF.GTrue, RF.DAtom 0 (Cst 0), StoreImpl.empty).
Proof. reflexivity. Qed.

(** Нетождественность типа окружения и наличие произвольного контекста не
    препятствуют конкретному правилу: его продолжение предъявляется явно,
    в точности в контексте с вычисленной производной. *)
Lemma symbolic_true_rule :
  forall old level ctx B (env : environment B) (k : RF.goal B),
    symbolic_uniform old level
      (symbolic_chosen_context symbolic_identity
        (fun x => StoreImpl.lookup x StoreImpl.empty)
        env RF.GTrue RF.GTrue (RF.DAtom 0 (Cst 0)) [] ctx)
      B (solution_environment symbolic_identity env)
      (RD.sigma_subst_goal symbolic_identity k) symbolic_identity ->
    symbolic_uniform old level ctx B env
      (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) k)
      symbolic_identity.
Proof.
  intros old level ctx B env k K.
  eapply SU_rule with
    (initial := symbolic_identity) (alpha := symbolic_identity)
    (beta := symbolic_identity) (vs := [])
    (a' := RF.GTrue) (d' := RF.DAtom 0 (Cst 0))
    (matching := StoreImpl.empty) (next_old := old).
  - apply scoped_identity.
  - apply scoped_identity.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x _. reflexivity.
  - intros x _. reflexivity.
  - apply symbolic_true_prepare.
  - lia.
  - replace (old + 0) with old by lia. apply SU_true.
  - exact K.
Qed.

(** Конечный пример с двумя настоящими вложенными [GRule]: внутреннее
    правило выводится уже в динамическом контексте, расширенном конкретной
    производной внешнего правила, и со своим продолженным окружением.
    Это синтаксический пример, не сертификат исполнения поисковой LTS. *)
Example symbolic_two_nested_rules :
  symbolic_uniform 0 0 [] Empty_set closed_environment
    (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0))
      (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue))
    symbolic_identity.
Proof.
  apply symbolic_true_rule.
  cbn [RD.sigma_subst_goal RD.sigma_subst_clause solution_term].
  apply symbolic_true_rule.
  cbn [RD.sigma_subst_goal].
  apply SU_true.
Qed.

(** Чистый перевод того же конкретного примера также выводим независимо от
    символического кандидата: дважды применяются правила конъюнкции и
    локальной импликации. *)
Example symbolic_two_nested_rules_pure :
  uniform 0 0 [] Empty_set closed_environment
    (RT.translate_goal
      (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0))
        (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue))).
Proof.
  simpl. apply U_and; [apply U_true|].
  apply U_implies. apply U_and; [apply U_true|].
  apply U_implies. apply U_true.
Qed.

Print Assumptions symbolic_true_prepare.
Print Assumptions symbolic_true_rule.
Print Assumptions symbolic_two_nested_rules.
Print Assumptions symbolic_two_nested_rules_pure.

(** Контрпример выше действительно выходит за границу поддержки и потому
    не удовлетворяет обычному инварианту корректного входного состояния. *)
Lemma symbolic_bad_query_not_wf :
  ~ RF.goal_wf 0 0 (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)).
Proof. simpl. intros [[H _] _]. lia. Qed.

(** Оценка, заменяющая каждую логическую переменную одной константой. *)
Definition symbolic_constant_target (_ : variable) : runtime_term := Cst 0.

(** У [SU_exists] и [SB_forall] свидетель результата обязан лежать в образе
    целевой подстановки. Следующий runtime-терм в этот образ не попадает:
    это ограничение на свидетеля, само по себе ещё не контрпример полноте
    всего отношения. *)
Lemma symbolic_witness_image_is_restricted :
  forall w, subst_logical symbolic_constant_target w <> LVar (0, 0).
Proof.
  intros w. destruct w as [x|x|b|c|a b]; simpl; try discriminate.
  destruct b.
Qed.

(** Полная подготовка действительно сравнивает вложенную конструкцию
    [GRule] как запрос и образец, а не заменяет её чистым переводом. *)
Example symbolic_prepare_nested_rule :
  RulePreparationSymbolic.symbolic_prepare 0 0 symbolic_identity closed_environment
    (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue) 0
    (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue)
    (RF.DAtom 0 (Cst 0)) =
  Some ([],
    RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue,
    RF.DAtom 0 (Cst 0), StoreImpl.empty).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions symbolic_bad_query_not_wf.
Print Assumptions symbolic_witness_image_is_restricted.
Print Assumptions symbolic_prepare_nested_rule.

(** Здесь все имена запроса ограничены границей один. При свободном выборе
    начальной подстановки образец и запрос совпадают. *)
Lemma symbolic_chosen_initial_matches :
  RulePreparationSymbolic.symbolic_prepare 1 0 symbolic_fresh_interference closed_environment
    (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)) 0
    (@RF.GEq Empty_set (Cst 0) (Cst 0))
    (@RF.DAtom Empty_set 0 (Cst 0)) =
  Some ([], RF.GEq (Cst 0) (Cst 0), RF.DAtom 0 (Cst 0), StoreImpl.empty).
Proof. vm_compute. reflexivity. Qed.

(** При тождественной начальной подстановке тот же полный matcher отказывает:
    нулевой телескоп не разрешает связывать переменную запроса. *)
Lemma symbolic_actual_identity_rejects :
  RulePreparationSymbolic.symbolic_prepare 1 0 symbolic_identity closed_environment
    (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)) 0
    (@RF.GEq Empty_set (Cst 0) (Cst 0))
    (@RF.DAtom Empty_set 0 (Cst 0)) = None.
Proof. vm_compute. reflexivity. Qed.

(** Неидемпотентность не используется: подстановка примера идемпотентна
    поточечно. *)
Lemma symbolic_interference_idempotent :
  forall x, subst_logical symbolic_fresh_interference
    (symbolic_fresh_interference x) = symbolic_fresh_interference x.
Proof.
  intros x. unfold symbolic_fresh_interference.
  destruct (variable_eq_dec x (0, 0)) as [E|E].
  - reflexivity.
  - simpl. destruct (variable_eq_dec x (0, 0)); [contradiction|reflexivity].
Qed.

(** Даже при ограниченном запросе [SU_rule] допускает собственную начальную
    оценку; она не является параметром заключения и потому не связывается
    автоматически с канонической оценкой входного хранилища поиска. *)
Lemma symbolic_wf_rule_chosen_initial :
  RF.goal_wf 1 0
    (@RF.GRule Empty_set (RF.GEq (LVar (0, 0)) (Cst 0)) 0
      (RF.GEq (Cst 0) (Cst 0)) (RF.DAtom 0 (Cst 0)) RF.GTrue) /\
  symbolic_uniform 1 0 [] Empty_set closed_environment
    (RF.GRule (RF.GEq (LVar (0, 0)) (Cst 0)) 0
      (RF.GEq (Cst 0) (Cst 0)) (RF.DAtom 0 (Cst 0)) RF.GTrue)
    symbolic_fresh_interference.
Proof.
  split.
  - simpl. repeat split; lia.
  - eapply SU_rule with
      (initial := symbolic_fresh_interference)
      (alpha := symbolic_fresh_interference) (beta := symbolic_identity)
      (vs := []) (a' := RF.GEq (Cst 0) (Cst 0))
      (d' := RF.DAtom 0 (Cst 0)) (matching := StoreImpl.empty)
      (next_old := 1).
    + apply symbolic_fresh_interference_scoped.
    + apply symbolic_fresh_interference_scoped.
    + apply symbolic_fresh_interference_scoped.
    + apply scoped_identity.
    + intros x _. apply symbolic_interference_idempotent.
    + intros x _. apply subst_logical_identity.
    + exact symbolic_chosen_initial_matches.
    + lia.
    + apply SU_eq. reflexivity.
    + apply SU_true.
Qed.

Print Assumptions symbolic_chosen_initial_matches.
Print Assumptions symbolic_actual_identity_rejects.
Print Assumptions symbolic_interference_idempotent.
Print Assumptions symbolic_wf_rule_chosen_initial.


(** Реальное входное состояние рассматриваемого корректного примера. *)
Definition symbolic_empty_state : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** При реальной канонической оценке подготовка отказывает. Доказательство
    использует существующий мост успешной фактической подготовки к
    [symbolic_prepare] и вычисляет наблюдаемый единственный свободный лист;
    предполагаемое равенство функций оценок нигде не используется. *)
Lemma symbolic_actual_prepare_rejects :
  RP.prepare 0 symbolic_empty_state empty_store_normalizes closed_environment
    (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)) 0
    (@RF.GEq Empty_set (Cst 0) (Cst 0))
    (@RF.DAtom Empty_set 0 (Cst 0)) = None.
Proof.
  destruct (RP.prepare 0 symbolic_empty_state empty_store_normalizes
    closed_environment (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)) 0
    (@RF.GEq Empty_set (Cst 0) (Cst 0))
    (@RF.DAtom Empty_set 0 (Cst 0))) as [[[[[vs a] d] matching] prepared]|]
    eqn:Prepare; [|reflexivity].
  pose proof (RulePreparationSymbolic.symbolic_prepare_prepare Empty_set 0 symbolic_empty_state
    empty_store_normalizes closed_environment
    (RF.GEq (LVar (0, 0)) (Cst 0)) 0 (RF.GEq (Cst 0) (Cst 0))
    (RF.DAtom 0 (Cst 0)) vs a d matching prepared Prepare) as P.
  cbn [symbolic_empty_state] in P.
  unfold RulePreparationSymbolic.symbolic_prepare in P.
  cbn [Terms.variable_block RI.open_telescope_goal RI.open_layers
    RP.close_goal RP.subst_binders_goal TermBinders.subst_binders_term
    Terms.term_fold RD.sigma_subst_goal solution_term symbolic_empty_state]
    in P.
  rewrite symbolic_empty_normal_pointwise in P.
  discriminate P.
Qed.

Print Assumptions SubstitutionNormal.empty_store_normalizes.
Print Assumptions symbolic_empty_normal_pointwise.
Print Assumptions symbolic_actual_prepare_rejects.

(** Исходный лист примера корректен в смысле реальной системы поиска:
    пустое хранилище удовлетворяет всем инвариантам, а тип окружения пуст. *)
Lemma symbolic_wf_actual_leaf :
  RS.leaf_wf [] closed_environment 0
    (@RF.GRule Empty_set (RF.GEq (LVar (0, 0)) (Cst 0)) 0
      (RF.GEq (Cst 0) (Cst 0)) (RF.DAtom 0 (Cst 0)) RF.GTrue)
    symbolic_empty_state.
Proof.
  unfold RS.leaf_wf. split.
  - unfold RS.state_wf. split.
    + unfold fresh_state, store_below, symbolic_empty_state. simpl.
      intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
    + split; [exact empty_store_normalizes|].
      unfold scoped_store, symbolic_empty_state. simpl.
      intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
  - split; [constructor|]. split.
    + intros [].
    + exact (proj1 symbolic_wf_rule_chosen_initial).
Qed.

(** Реальный шаг узла подготовки выдаёт именно метку отказа, тогда как
    [symbolic_wf_rule_chosen_initial] построил для той же корректной цели
    символический вывод с другой начальной оценкой. *)
Lemma symbolic_actual_reject_step :
  RS.step
    (RS.RPrepare [] closed_environment 0
      (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)) 0
      (@RF.GEq Empty_set (Cst 0) (Cst 0))
      (@RF.DAtom Empty_set 0 (Cst 0)) RF.GTrue symbolic_empty_state)
    RS.RPrepareReject RS.RStop.
Proof.
  eapply RS.Step_prepare_reject with (S := empty_store_normalizes).
  apply symbolic_actual_prepare_rejects.
Qed.

Print Assumptions symbolic_wf_actual_leaf.
Print Assumptions symbolic_actual_reject_step.

(** Отказ — единственный переход этого узла, включая выбор любого
    сертификата нормализуемости; следовательно, выбор альтернативной
    успешной подготовки не скрыт недетерминизмом отношения шагов. *)
Lemma symbolic_actual_reject_unique :
  forall label next,
    RS.step
      (RS.RPrepare [] closed_environment 0
        (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)) 0
        (@RF.GEq Empty_set (Cst 0) (Cst 0))
        (@RF.DAtom Empty_set 0 (Cst 0)) RF.GTrue symbolic_empty_state)
      label next ->
    label = RS.RPrepareReject /\ next = RS.RStop.
Proof.
  intros label next Step.
  eapply RuleSearchSchedulingStepDeterminism.step_unique;
    [exact Step|exact symbolic_actual_reject_step].
Qed.

Print Assumptions symbolic_actual_reject_unique.

(** Целевая оценка примера моделирует фактическое пустое хранилище; это
    не принуждает отдельно выбранную начальную оценку совпадать с его
    канонической нормальной подстановкой. *)
Lemma symbolic_actual_target_model :
  store_model symbolic_fresh_interference (store symbolic_empty_state).
Proof.
  intros x t H. cbn [symbolic_empty_state] in H.
  rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** Чистый перевод корректного примера также выводим под целевой оценкой.
    Поэтому отказ реальной подготовки в этом примере нельзя объяснить
    отсутствием чистого вывода или некорректностью исходного листа. *)
Lemma symbolic_wf_rule_pure :
  uniform 1 0
    (solution_context symbolic_fresh_interference (Sound.translate_context []))
    Empty_set (solution_environment symbolic_fresh_interference closed_environment)
    (solution_goal symbolic_fresh_interference
      (RT.translate_goal
        (@RF.GRule Empty_set (RF.GEq (LVar (0, 0)) (Cst 0)) 0
          (RF.GEq (Cst 0) (Cst 0)) (RF.DAtom 0 (Cst 0)) RF.GTrue))).
Proof.
  cbn [Sound.translate_context solution_context RT.translate_goal
    solution_goal solution_term symbolic_fresh_interference].
  apply U_and.
  - apply U_eq. reflexivity.
  - apply U_implies. apply U_true.
Qed.

Print Assumptions symbolic_actual_target_model.
Print Assumptions symbolic_wf_rule_pure.

(** Для узла из контрпримера нельзя выбрать успешный следующий шаг
    подготовки: уникальный переход уже доказан как отказ с остановкой. *)
Lemma symbolic_actual_no_success_step :
  ~ exists tree,
    RS.step
      (RS.RPrepare [] closed_environment 0
        (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)) 0
        (@RF.GEq Empty_set (Cst 0) (Cst 0))
        (@RF.DAtom Empty_set 0 (Cst 0)) RF.GTrue symbolic_empty_state)
      RS.RTick (RS.RRunning tree).
Proof.
  intros [tree Step].
  destruct (symbolic_actual_reject_unique _ _ Step) as [E _].
  discriminate E.
Qed.

(** Фактический [prepare] с вложенным [GRule] в запросе и образце успешно
    вычисляется на пустом хранилище; это отдельная проверка реализации,
    а не постулирование ответа вложенного поиска. *)
Example symbolic_actual_nested_prepare :
  RP.prepare 0 symbolic_empty_state empty_store_normalizes closed_environment
    (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue) 0
    (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue)
    (RF.DAtom 0 (Cst 0)) =
  Some ([],
    RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue,
    RF.DAtom 0 (Cst 0), StoreImpl.empty, symbolic_empty_state).
Proof. reflexivity. Qed.

(** Из вычисленного результата получается настоящий переход LTS,
    запускающий вложенный запрос. Дальнейший ответ им не предполагается. *)
Example symbolic_actual_nested_prepare_step :
  exists tree,
    RS.step
      (RS.RPrepare [] closed_environment 0
        (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue) 0
        (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue)
        (RF.DAtom 0 (Cst 0)) RF.GTrue symbolic_empty_state)
      RS.RTick (RS.RRunning tree).
Proof.
  eexists. eapply RS.Step_prepare_success with (S := empty_store_normalizes).
  exact symbolic_actual_nested_prepare.
Qed.

Print Assumptions symbolic_actual_no_success_step.
Print Assumptions symbolic_actual_nested_prepare.
Print Assumptions symbolic_actual_nested_prepare_step.


Print Assumptions symbolic_solution_term_pointwise.
Print Assumptions symbolic_solution_rule_pointwise.
Print Assumptions symbolic_prepare_initial_pointwise.
Print Assumptions symbolic_prepare_instantiated_identity.


Print Assumptions symbolic_continuation_after_exact.
Print Assumptions symbolic_continuation_nested_prepare.

(** Для конкретного продолжения с тождественным ответом нельзя незаметно
    выбрать прежнюю постороннюю оценку: передаваемая начальная оценка
    действительно приводит к отказу из контрпримера. *)
Example symbolic_continuation_rejects_unrelated_initial :
  let v := symbolic_continuation_after symbolic_identity
    (fun x => StoreImpl.lookup x StoreImpl.empty) [] closed_environment
    (@RF.GTrue Empty_set) RF.GTrue (RF.DAtom 0 (Cst 0)) [] RF.GTrue in
  RulePreparationSymbolic.symbolic_prepare 1 0 (view_initial Empty_set v) (view_source_env Empty_set v)
    (RF.GEq (LVar (0, 0)) (Cst 0)) 0
    (RF.GEq (Cst 0) (Cst 0)) (RF.DAtom 0 (Cst 0)) = None.
Proof. exact symbolic_actual_identity_rejects. Qed.

(** Успешная подготовка вложенного правила сохраняется в продолжении:
    начальная оценка не подменяется и полный matcher действительно вызывается. *)
Example symbolic_continuation_nested_succeeds :
  let v := symbolic_continuation_after symbolic_identity
    (fun x => StoreImpl.lookup x StoreImpl.empty) [] closed_environment
    (@RF.GTrue Empty_set) RF.GTrue (RF.DAtom 0 (Cst 0)) [] RF.GTrue in
  RulePreparationSymbolic.symbolic_prepare 0 0 (view_initial Empty_set v) (view_source_env Empty_set v)
    (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue) 0
    (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue)
    (RF.DAtom 0 (Cst 0)) =
  Some ([],
    RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue,
    RF.DAtom 0 (Cst 0), StoreImpl.empty).
Proof. exact symbolic_prepare_nested_rule. Qed.

Print Assumptions symbolic_continuation_rejects_unrelated_initial.
Print Assumptions symbolic_continuation_nested_succeeds.


(** Допустимый свидетель, уже находящийся в вычисленном окружении. *)
Lemma symbolic_post_witness_wf :
  runtime_term_wf 1 0 (LVar (0, 0)).
Proof.
  unfold runtime_term_wf, ids_below. simpl. split.
  - intros i [<-|[]]. lia.
  - lia.
Qed.

(** Даже допустимый свидетель может не иметь прообраза при конкретной
    допустимой, идемпотентной подстановке входного хранилища.
    Следовательно, произвольное расширение вычисленного окружения нельзя
    в общем представить как [solution_environment initial source]. *)
Lemma symbolic_post_witness_no_preimage :
  ~ exists t, subst_logical symbolic_fresh_interference t = LVar (0, 0).
Proof.
  intros [t E].
  destruct t as [x|x|b|c|a b]; simpl in E; try discriminate.
  - unfold symbolic_fresh_interference in E.
    destruct (variable_eq_dec x (0, 0)) as [Eq|Ne]; [discriminate|].
    injection E as Eq. contradiction.
  - destruct b.
Qed.

(** Невозможность относится и к зависимым окружениям: при добавлении
    свидетеля через [None] не существует исходного окружения, чьё
    покомпонентное вычисление дало бы тот же новый слой. *)
Lemma symbolic_post_environment_no_preimage :
  forall B (env : environment B),
    ~ exists source : environment (option B),
      forall x,
        solution_environment symbolic_fresh_interference source x =
        extend_environment (LVar (0, 0)) env x.
Proof.
  intros B env [source Equal].
  apply symbolic_post_witness_no_preimage.
  exists (source None).
  exact (Equal None).
Qed.

Print Assumptions symbolic_prepare_evaluated_source.
Print Assumptions symbolic_post_witness_wf.
Print Assumptions symbolic_post_witness_no_preimage.
Print Assumptions symbolic_post_environment_no_preimage.

(** Подстановка с уже вычисленным свидетелем внутри окружения [None].
    При повторной подстановке прежний интерфейс принимает образец,
    поскольку свободное имя свидетеля превращается в константу.
    Интерфейс для вычисленного окружения правильно оставляет свидетель
    неизменным и тот же полный matcher отказывает. *)
Example symbolic_post_witness_changes_prepare :
  let env := extend_environment (LVar (0, 0)) closed_environment in
  let q := @RF.GEq (option Empty_set) (Cst 0) (Cst 0) in
  let a := @RF.GEq (option Empty_set) (BVar None) (Cst 0) in
  let d := @RF.DAtom (option Empty_set) 0 (Cst 0) in
  RulePreparationSymbolic.symbolic_prepare 1 0 symbolic_fresh_interference env q 0 a d =
    Some ([], a, d, StoreImpl.empty) /\
  symbolic_prepare_evaluated 1 0 symbolic_fresh_interference env q 0 a d = None.
Proof. vm_compute. auto. Qed.

Print Assumptions symbolic_post_witness_changes_prepare.


Print Assumptions symbolic_evaluated_extend_new.
Print Assumptions symbolic_evaluated_extend_old.
Print Assumptions symbolic_evaluated_extend_residual.


Print Assumptions symbolic_prepare_evaluated_actual.

Print Assumptions symbolic_assign_witness_old.
Print Assumptions symbolic_assign_witness_new.
Print Assumptions symbolic_assign_witness_scoped.
Print Assumptions symbolic_canonical_fixes_fresh.
Print Assumptions symbolic_canonical_old_support.
Print Assumptions symbolic_fresh_witness_factor.


Print Assumptions symbolic_witness_target_extension.
Print Assumptions symbolic_witness_target_environment.
Print Assumptions symbolic_forall_eigen_stable.
Print Assumptions symbolic_fresh_operational_steps.

(** Ограничение нормальных форм предыдущей оценки существенно: эта
    допустимая подстановка переводит старое имя в свежее, хотя само свежее
    имя остаётся неподвижным. *)
Definition symbolic_cross_boundary (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then LVar (1, 0) else LVar x.

(** Уровни в перекрёстной подстановке соблюдаются. *)
Lemma symbolic_cross_boundary_scoped : scoped_instance symbolic_cross_boundary.
Proof.
  intros x. unfold symbolic_cross_boundary.
  destruct (variable_eq_dec x (0, 0)) as [E|E]; [subst x|]; simpl; lia.
Qed.

(** Простого свойства «[alpha] фиксирует свежее имя» недостаточно:
    переназначение остатка меняет образ старого имени, если это имя
    ссылается на свежее внутри [alpha]. Это контрпример для произвольной
    scoped [alpha], а не для канонической подстановки ограниченного store. *)
Lemma symbolic_fresh_factor_without_canonical_fails :
  symbolic_cross_boundary (1, 0) = LVar (1, 0) /\
  SI.symbolic_factor 1 symbolic_cross_boundary symbolic_cross_boundary
    symbolic_identity /\
  ~ SI.symbolic_factor 1 symbolic_cross_boundary symbolic_cross_boundary
      (symbolic_assign_witness 1 0 (Cst 0) symbolic_identity).
Proof.
  split; [reflexivity|]. split.
  - intros x _. apply subst_logical_identity.
  - intro F. specialize (F (0, 0) ltac:(simpl; lia)).
    discriminate F.
Qed.

(** В отличие от предыдущего примера, образ старого имени может содержать
    свежее имя внутри самого остатка и целевой оценки. Одновременная
    подстановка сохраняет этот образ буквально: повторное применение
    остатка дало бы другой результат и здесь не выполняется. *)
Lemma symbolic_fresh_target_image_unbounded :
  let beta := symbolic_assign_witness 1 0 (Cst 0) symbolic_cross_boundary in
  SI.symbolic_factor 1 symbolic_cross_boundary symbolic_identity beta /\
  beta (0, 0) = LVar (1, 0) /\
  beta (1, 0) = Cst 0 /\
  subst_logical beta (beta (0, 0)) = Cst 0 /\
  ~ ids_below 1 (symbolic_cross_boundary (0, 0)).
Proof.
  cbn zeta. split.
  - intros x X. simpl.
    symmetry. apply symbolic_assign_witness_old. exact X.
  - repeat split; try reflexivity.
    unfold ids_below. simpl. intros H. specialize (H 1 (or_introl eq_refl)).
    lia.
Qed.

Print Assumptions symbolic_cross_boundary_scoped.
Print Assumptions symbolic_fresh_factor_without_canonical_fails.
Print Assumptions symbolic_fresh_target_image_unbounded.

Print Assumptions symbolic_fresh_witness_bounded_body.


Print Assumptions symbolic_fresh_witness_bounded_back.


Print Assumptions symbolic_fresh_witness_factor_abstract.
Print Assumptions symbolic_fresh_absent_store.
Print Assumptions symbolic_fresh_absent_environment.


Print Assumptions symbolic_forall_environment.
Print Assumptions symbolic_forall_eigen_absent_scoped_images.
Print Assumptions RuleSearch.Step_forall.


(** Оценка с одной старой связью также имеет каноническую форму при
    границе один; это не делает её ответом произвольного запроса. *)
Lemma symbolic_interference_canonical_shape :
  symbolic_canonical_shape 1 symbolic_fresh_interference.
Proof.
  unfold symbolic_canonical_shape.
  split; [apply symbolic_fresh_interference_scoped|]. split.
  - intros x X. unfold symbolic_fresh_interference, ids_below.
    destruct (variable_eq_dec x (0, 0)) as [E|E]; simpl.
    + intros i [].
    + intros i [<-|[]]. exact X.
  - split.
    + intros x X. unfold symbolic_fresh_interference.
      destruct (variable_eq_dec x (0, 0)) as [E|E].
      * subst. simpl in X. lia.
      * reflexivity.
    + apply symbolic_interference_idempotent.
Qed.

(** Для истинного запроса чистая выводимость при [alphaOut], каноническая
    форма обеих оценок и факторизация совместимы даже тогда, когда
    [alphaOut] отличается от входной оценки. Поэтому такие предпосылки
    нельзя принимать за доказательство того, что запрос *выдал*
    [alphaOut]. *)
Lemma symbolic_true_valuation_not_an_answer :
  symbolic_canonical_shape 1 symbolic_identity /\
  symbolic_canonical_shape 1 symbolic_fresh_interference /\
  SI.symbolic_factor 1 symbolic_fresh_interference
    symbolic_identity symbolic_fresh_interference /\
  symbolic_uniform 1 0 [] Empty_set closed_environment RF.GTrue
    symbolic_fresh_interference /\
  symbolic_identity (0, 0) <> symbolic_fresh_interference (0, 0).
Proof.
  split; [apply symbolic_identity_canonical_shape|].
  split; [apply symbolic_interference_canonical_shape|].
  split; [intros x _; reflexivity|].
  split; [apply SU_true|discriminate].
Qed.

(** Реальный шаг истинного запроса на пустом состоянии возвращает
    неизменённое состояние. Эта отдельная проверка не включается в
    символический инвариант и не требует допущения о продуктивности. *)
Lemma symbolic_true_actual_answer_unchanged :
  RS.step (RS.RLeaf [] closed_environment 0 (@RF.GTrue Empty_set)
    symbolic_empty_state) (RS.RAnswer symbolic_empty_state) RS.RStop /\
  normal_substitution (store symbolic_empty_state) empty_store_normalizes
    (0, 0) <>
    symbolic_fresh_interference (0, 0).
Proof.
  split; [apply RS.Step_true|].
  rewrite symbolic_empty_normal_pointwise. discriminate.
Qed.

Print Assumptions symbolic_canonical_shape_from_store.
Print Assumptions symbolic_identity_canonical_shape.
Print Assumptions symbolic_interference_canonical_shape.
Print Assumptions symbolic_true_valuation_not_an_answer.
Print Assumptions symbolic_true_actual_answer_unchanged.


Print Assumptions symbolic_canonical_shape_bound_mono.
Print Assumptions symbolic_canonical_witness_factor.


(** Корректность входа цели: типизированный контекст, окружение и полный
    Rule-синтаксис ограничены текущей границей; начальная оценка канонична. *)
Definition symbolic_plus_goal_wf {B} old level (ctx : RF.context)
    (env : environment B) (g : RF.goal B) initial : Prop :=
  RF.context_wf old level ctx /\ environment_wf old level env /\
  RF.goal_wf old level g /\ symbolic_canonical_shape old initial.

(** Корректность входа обратного вывода включает ограниченность аргумента
    атома, который будет унифицирован с головой программной формулы. *)
Definition symbolic_plus_back_wf {B} old level (ctx : RF.context)
    (env : environment B) (d : RF.clause B) (t : runtime_term) initial : Prop :=
  RF.context_wf old level ctx /\ environment_wf old level env /\
  RF.clause_wf old level d /\ runtime_term_wf old level t /\
  symbolic_canonical_shape old initial.

(** Символический вывод и обратная цепочка явно индексируются начальной и
    итоговой оценками, границами и уровнями. [target] — отдельное допустимое
    решение, факторизуемое через выбранную выходную оценку; оно не является
    входным состоянием поиска. Для [GRule] начальная оценка сопоставления —
    в точности входная [initial], а оценка производной — именно выход
    подвывода запроса. Все конструкторы конечны как индуктивные выводы, но
    их существование или существование исполнения не предполагается. *)
Inductive symbolic_uniform_plus : nat -> nat -> RF.context -> forall B,
    environment B -> RF.goal B -> (variable -> runtime_term) ->
    (variable -> runtime_term) -> nat -> nat -> (variable -> runtime_term) -> Prop :=
(** Истина не меняет ни границу, ни оценку. *)
| SUP_true : forall old level ctx B (env : environment B) initial target beta,
    symbolic_plus_goal_wf old level ctx env RF.GTrue initial ->
    scoped_instance target -> scoped_instance beta ->
    SI.symbolic_factor old target initial beta ->
    symbolic_uniform_plus old level ctx B env RF.GTrue initial target
      old level initial
(** Равенство решается общим scoped MGU, а не произвольной специализацией. *)
| SUP_eq : forall old level ctx B (env : environment B) a b initial target
    new out beta,
    symbolic_plus_goal_wf old level ctx env (RF.GEq a b) initial ->
    symbolic_pair_mgu old new initial (apply_bound_env env a) (apply_bound_env env b) out ->
    scoped_instance target -> scoped_instance beta ->
    SI.symbolic_factor old target out beta ->
    symbolic_uniform_plus old level ctx B env (RF.GEq a b) initial target
      new level out
(** Конъюнкция передаёт точный выход первой ветви второй ветви. *)
| SUP_and : forall old level ctx B (env : environment B) a b initial target
    mid middle new out,
    symbolic_plus_goal_wf old level ctx env (RF.GAnd a b) initial ->
    symbolic_uniform_plus old level ctx B env a initial middle mid level middle ->
    symbolic_uniform_plus mid level ctx B env b middle target new level out ->
    symbolic_uniform_plus old level ctx B env (RF.GAnd a b) initial target
      new level out
(** Левая ветвь дизъюнкции. *)
| SUP_or_l : forall old level ctx B (env : environment B) a b initial target
    new out,
    symbolic_plus_goal_wf old level ctx env (RF.GOr a b) initial ->
    symbolic_uniform_plus old level ctx B env a initial target new level out ->
    symbolic_uniform_plus old level ctx B env (RF.GOr a b) initial target
      new level out
(** Правая ветвь дизъюнкции. *)
| SUP_or_r : forall old level ctx B (env : environment B) a b initial target
    new out,
    symbolic_plus_goal_wf old level ctx env (RF.GOr a b) initial ->
    symbolic_uniform_plus old level ctx B env b initial target new level out ->
    symbolic_uniform_plus old level ctx B env (RF.GOr a b) initial target
      new level out
(** Экзистенциальная цель вводит свежее логическое имя; семантический
    свидетель назначается целевой оценке, а не ищется в образе [initial]. *)
| SUP_exists : forall old level ctx B (env : environment B) g initial target
    target' witness new out,
    symbolic_plus_goal_wf old level ctx env (RF.GExists g) initial ->
    runtime_term_wf old level witness -> scoped_instance target' ->
    same_below old target target' -> target' (old, level) = witness ->
    symbolic_uniform_plus (S old) level ctx (option B)
      (extend_environment (LVar (old, level)) env) g initial target'
      new level out ->
    symbolic_uniform_plus old level ctx B env (RF.GExists g) initial target
      new level out
(** Всеобщая цель вводит жёсткое eigen-имя и восстанавливает внешний уровень. *)
| SUP_forall : forall old level ctx B (env : environment B) g initial target
    new out,
    symbolic_plus_goal_wf old level ctx env (RF.GForall g) initial ->
    symbolic_uniform_plus (S old) (S level) ctx (option B)
      (extend_environment (EVar (old, S level)) env) g initial target
      new (S level) out ->
    symbolic_uniform_plus old level ctx B env (RF.GForall g) initial target
      new level out
(** Импликация добавляет исходное зависимое замыкание к контексту. *)
| SUP_implies : forall old level ctx B (env : environment B) d g initial target
    new out,
    symbolic_plus_goal_wf old level ctx env (RF.GImplies d g) initial ->
    symbolic_uniform_plus old level
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: ctx)
      B env g initial target new level out ->
    symbolic_uniform_plus old level ctx B env (RF.GImplies d g) initial target
      new level out
(** Атом выбирает конкретное вхождение гетерогенного замыкания и запускает
    обратную цепочку с неинстанцированным аргументом. *)
| SUP_atom : forall old level ctx B (env : environment B) p t c initial target
    new out,
    symbolic_plus_goal_wf old level ctx env (RF.GAtom p t) initial ->
    In c ctx ->
    symbolic_back_plus old level ctx (RF.closure_binders c) (RF.closure_env c)
      (RF.closure_clause c) p (apply_bound_env env t) initial target new level out ->
    symbolic_uniform_plus old level ctx B env (RF.GAtom p t) initial target
      new level out
(** Сопоставление явно успешно на текущей оценке; запрос выдаёт точные
    [mid] и [answer], после чего конкретная производная добавляется в
    исходный контекст. Один остаток факторизует выбранную цель на прежней
    границе; старые и новые окружения не смешиваются. *)
| SUP_rule : forall old level ctx B (env : environment B) q count
    (a : RF.goal (RF.binders count B)) (d : RF.clause (RF.binders count B))
    k initial target vs a' d' matching mid answer beta new out,
    symbolic_plus_goal_wf old level ctx env (RF.GRule q count a d k) initial ->
    RulePreparationSymbolic.symbolic_prepare old level initial env q count a d =
      Some (vs, a', d', matching) ->
    symbolic_uniform_plus (old + count) level ctx B env q initial answer
      mid level answer ->
    scoped_instance target -> scoped_instance beta ->
    SI.symbolic_factor old target answer beta ->
    symbolic_uniform_plus mid level
      ({| RF.closure_binders := B;
          RF.closure_clause := SG.symbolic_derived answer
            (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
          RF.closure_env := env |} :: ctx)
      B env k answer target new level out ->
    symbolic_uniform_plus old level ctx B env (RF.GRule q count a d k)
      initial target new level out
with symbolic_back_plus : nat -> nat -> RF.context -> forall B,
    environment B -> RF.clause B -> nat -> runtime_term ->
    (variable -> runtime_term) -> (variable -> runtime_term) ->
    nat -> nat -> (variable -> runtime_term) -> Prop :=
(** Факт унифицирует голову с аргументом через scoped MGU. *)
| SBP_fact : forall old level ctx B (env : environment B) p h t initial target
    new out beta,
    symbolic_plus_back_wf old level ctx env (RF.DAtom p h) t initial ->
    symbolic_pair_mgu old new initial (apply_bound_env env h) t out ->
    scoped_instance target -> scoped_instance beta ->
    SI.symbolic_factor old target out beta ->
    symbolic_back_plus old level ctx B env (RF.DAtom p h) p t initial target
      new level out
(** Программное правило сначала унифицирует голову, затем передаёт точную
    промежуточную оценку в вывод своего тела. *)
| SBP_rule : forall old level ctx B (env : environment B) g p h t initial target
    mid middle new out,
    symbolic_plus_back_wf old level ctx env (RF.DImplies g p h) t initial ->
    symbolic_pair_mgu old mid initial (apply_bound_env env h) t middle ->
    symbolic_uniform_plus mid level ctx B env g middle target new level out ->
    symbolic_back_plus old level ctx B env (RF.DImplies g p h) p t initial target
      new level out
(** Левая компонента программной конъюнкции. *)
| SBP_and_l : forall old level ctx B (env : environment B) a b p t initial target
    new out,
    symbolic_plus_back_wf old level ctx env (RF.DAnd a b) t initial ->
    symbolic_back_plus old level ctx B env a p t initial target new level out ->
    symbolic_back_plus old level ctx B env (RF.DAnd a b) p t initial target
      new level out
(** Правая компонента программной конъюнкции. *)
| SBP_and_r : forall old level ctx B (env : environment B) a b p t initial target
    new out,
    symbolic_plus_back_wf old level ctx env (RF.DAnd a b) t initial ->
    symbolic_back_plus old level ctx B env b p t initial target new level out ->
    symbolic_back_plus old level ctx B env (RF.DAnd a b) p t initial target
      new level out
(** Программный квантор выделяет свежее логическое имя и отражает
    произвольный допустимый свидетель через отдельное целевое продолжение. *)
| SBP_forall : forall old level ctx B (env : environment B) d p t initial target
    target' witness new out,
    symbolic_plus_back_wf old level ctx env (RF.DForall d) t initial ->
    runtime_term_wf old level witness -> scoped_instance target' ->
    same_below old target target' -> target' (old, level) = witness ->
    symbolic_back_plus (S old) level ctx (option B)
      (extend_environment (LVar (old, level)) env) d p t initial target'
      new level out ->
    symbolic_back_plus old level ctx B env (RF.DForall d) p t initial target
      new level out.

(** Наблюдение для истины не обращает зависимое равенство типов связанных
    имён: в любом таком выводе граница, уровень и оценка сохраняются. *)
Lemma symbolic_plus_true_observation :
  forall old level ctx B (env : environment B) g initial target new outlevel out,
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    match g with
    | RF.GTrue =>
        new = old /\ outlevel = level /\ forall x, out x = initial x
    | _ => True
    end.
Proof.
  intros old level ctx B env g initial target new outlevel out D.
  destruct D; simpl; auto.
Qed.

(** При заданной корректности входа истина действительно выводима и её
    чистый перевод выводим при любой целевой оценке. *)
Lemma symbolic_plus_true_sound :
  forall old level ctx B (env : environment B) initial target beta,
    symbolic_plus_goal_wf old level ctx env RF.GTrue initial ->
    scoped_instance target -> scoped_instance beta ->
    SI.symbolic_factor old target initial beta ->
    symbolic_uniform_plus old level ctx B env RF.GTrue initial target
      old level initial /\
    uniform old level (solution_context target (Sound.translate_context ctx))
      B (solution_environment target env)
      (solution_goal target (RT.translate_goal RF.GTrue)).
Proof.
  intros. split; [eapply SUP_true; eauto|apply U_true].
Qed.

Print Assumptions symbolic_pair_mgu_reflexive.
Print Assumptions symbolic_plus_true_observation.
Print Assumptions symbolic_plus_true_sound.

(** Для истинного запроса и константного заключения конкретная производная
    сводится к тому же факту независимо от неоднородного старого контекста. *)
Lemma symbolic_plus_true_derived :
  forall B alpha matching (env : environment B) ctx,
    SG.symbolic_derived alpha matching env RF.GTrue RF.GTrue
      (RF.DAtom 0 (Cst 0)) [] ctx = RF.DAtom 0 (Cst 0).
Proof. reflexivity. Qed.

(** Добавление константного факта сохраняет корректность контекста и его
    собственное лексическое окружение. *)
Lemma symbolic_plus_const_context_wf :
  forall B old level (env : environment B) ctx,
    environment_wf old level env -> RF.context_wf old level ctx ->
    RF.context_wf old level
      ({| RF.closure_binders := B;
          RF.closure_clause := RF.DAtom 0 (Cst 0);
          RF.closure_env := env |} :: ctx).
Proof.
  intros B old level env ctx EW CW. constructor; [|exact CW].
  split; [exact EW|exact I].
Qed.

(** Истина с тождественными входной и целевой оценками выводима в любом
    корректном контексте и буквально сохраняет оценку и обе границы. *)
Lemma symbolic_plus_identity_true :
  forall B old level ctx (env : environment B),
    RF.context_wf old level ctx -> environment_wf old level env ->
    symbolic_uniform_plus old level ctx B env RF.GTrue symbolic_identity
      symbolic_identity old level symbolic_identity.
Proof.
  intros B old level ctx env CW EW.
  eapply SUP_true with (beta := symbolic_identity).
  - unfold symbolic_plus_goal_wf. split; [exact CW|].
    split; [exact EW|]. split; [exact I|].
    apply symbolic_identity_canonical_shape.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x _. reflexivity.
Qed.

(** Правило с истинным запросом получает именно выход его вывода,
    тождественную оценку; для продолжения передаётся конкретная производная. *)
Lemma symbolic_plus_identity_rule :
  forall B old level ctx (env : environment B) (k : RF.goal B) new out,
    RF.context_wf old level ctx -> environment_wf old level env ->
    RF.goal_wf old level k ->
    symbolic_uniform_plus old level
      ({| RF.closure_binders := B;
          RF.closure_clause := RF.DAtom 0 (Cst 0);
          RF.closure_env := env |} :: ctx)
      B env k symbolic_identity symbolic_identity new level out ->
    symbolic_uniform_plus old level ctx B env
      (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) k)
      symbolic_identity symbolic_identity new level out.
Proof.
  intros B old level ctx env k new out CW EW KW Continue.
  eapply SUP_rule with
    (vs := []) (a' := RF.GTrue) (d' := RF.DAtom 0 (Cst 0))
    (matching := StoreImpl.empty) (mid := old)
    (answer := symbolic_identity) (beta := symbolic_identity).
  - unfold symbolic_plus_goal_wf. split; [exact CW|].
    split; [exact EW|]. split.
    + simpl. repeat split; auto.
    + apply symbolic_identity_canonical_shape.
  - apply symbolic_true_prepare.
  - replace (old + 0) with old by lia.
    now apply symbolic_plus_identity_true.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x _. reflexivity.
  - rewrite symbolic_plus_true_derived. exact Continue.
Qed.

(** Два вложенных правила проверяются полным matcher и выводятся с двумя
    последовательно добавленными зависимыми замыканиями. *)
Example symbolic_plus_nested_rules :
  symbolic_uniform_plus 0 0 [] Empty_set closed_environment
    (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0))
      (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue))
    symbolic_identity symbolic_identity 0 0 symbolic_identity.
Proof.
  assert (EW : environment_wf 0 0 closed_environment) by (intros []).
  assert (C0 : RF.context_wf 0 0 []) by constructor.
  assert (C1 : RF.context_wf 0 0
    [{| RF.closure_binders := Empty_set;
        RF.closure_clause := RF.DAtom 0 (Cst 0);
        RF.closure_env := closed_environment |}]).
  { apply symbolic_plus_const_context_wf; assumption. }
  assert (C2 : RF.context_wf 0 0
    [{| RF.closure_binders := Empty_set;
        RF.closure_clause := RF.DAtom 0 (Cst 0);
        RF.closure_env := closed_environment |};
     {| RF.closure_binders := Empty_set;
        RF.closure_clause := RF.DAtom 0 (Cst 0);
        RF.closure_env := closed_environment |}]).
  { apply symbolic_plus_const_context_wf; assumption. }
  eapply symbolic_plus_identity_rule; [exact C0|exact EW| |].
  - simpl. tauto.
  - eapply symbolic_plus_identity_rule; [exact C1|exact EW|exact I|].
    now apply symbolic_plus_identity_true.
Qed.

Print Assumptions symbolic_plus_true_derived.
Print Assumptions symbolic_plus_const_context_wf.
Print Assumptions symbolic_plus_identity_true.
Print Assumptions symbolic_plus_identity_rule.
Print Assumptions symbolic_plus_nested_rules.

(** Любой символический вывод цели несёт корректность её исходного
    контекста, окружения, синтаксиса и входной оценки. *)
Lemma symbolic_plus_goal_input_wf :
  forall old level ctx B (env : environment B) g initial target new outlevel out,
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    symbolic_plus_goal_wf old level ctx env g initial.
Proof. intros old level ctx B env g initial target new outlevel out D.
  destruct D; assumption. Qed.

(** Любой вывод корневого [GRule] содержит успешный полный matcher с точной
    входной оценкой. Зависимый разбор сохраняет типы телескопа без [Eqdep]. *)
Lemma symbolic_plus_rule_prepare_observation :
  forall old level ctx B (env : environment B) g initial target new outlevel out,
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    match g in RF.goal C return environment C -> Prop with
    | RF.GRule q n a d _ => fun e =>
        exists vs a' d' matching,
          RulePreparationSymbolic.symbolic_prepare old level initial e q n a d =
            Some (vs, a', d', matching)
    | _ => fun _ => True
    end env.
Proof.
  intros old level ctx B env g initial target new outlevel out D.
  destruct D; simpl; eauto.
Qed.

(** Предыдущий контрпример с именем за границей не может удовлетворить
    входной корректности нового отношения. *)
Lemma symbolic_plus_rejects_out_of_bound :
  forall target new outlevel out,
    ~ symbolic_uniform_plus 0 0 [] Empty_set closed_environment
      (RF.GRule (RF.GEq (LVar (0, 0)) (Cst 0)) 0
        (RF.GEq (LVar (0, 0)) (Cst 0))
        (RF.DAtom 0 (Cst 0)) RF.GTrue)
      symbolic_identity target new outlevel out.
Proof.
  intros target new outlevel out D.
  pose proof (symbolic_plus_goal_input_wf _ _ _ _ _ _ _ _ _ _ _ D)
    as [_ [_ [W _]]].
  simpl in W. destruct W as [W _].
  exact (symbolic_bad_query_not_wf W).
Qed.

(** Второй прежний контрпример также исключён: matcher при тождественной
    входной оценке отказывает и конструктор не вправе выбрать другую
    начальную оценку. *)
Lemma symbolic_plus_rejects_disconnected_initial :
  forall target new outlevel out,
    ~ symbolic_uniform_plus 1 0 [] Empty_set closed_environment
      (RF.GRule (RF.GEq (LVar (0, 0)) (Cst 0)) 0
        (RF.GEq (Cst 0) (Cst 0)) (RF.DAtom 0 (Cst 0)) RF.GTrue)
      symbolic_identity target new outlevel out.
Proof.
  intros target new outlevel out D.
  pose proof (symbolic_plus_rule_prepare_observation
    _ _ _ _ _ _ _ _ _ _ _ D) as [vs [a' [d' [matching Prepare]]]].
  change (RulePreparationSymbolic.symbolic_prepare 1 0 symbolic_identity closed_environment
    (@RF.GEq Empty_set (LVar (0, 0)) (Cst 0)) 0
    (@RF.GEq Empty_set (Cst 0) (Cst 0))
    (@RF.DAtom Empty_set 0 (Cst 0)) = Some (vs, a', d', matching)) in Prepare.
  rewrite symbolic_actual_identity_rejects in Prepare.
  discriminate Prepare.
Qed.

Print Assumptions symbolic_plus_goal_input_wf.
Print Assumptions symbolic_plus_rule_prepare_observation.
Print Assumptions symbolic_plus_rejects_out_of_bound.
Print Assumptions symbolic_plus_rejects_disconnected_initial.


(** Частный случай чистой корректности конструктора [SUP_eq]:
    ограниченность раскрытых термов следует из корректности формулы и
    лексического окружения, а равенство — из scoped MGU и факторизации. *)
Lemma symbolic_plus_eq_sound :
  forall B old level ctx (env : environment B) a b initial target new out beta,
    symbolic_plus_goal_wf old level ctx env (RF.GEq a b) initial ->
    symbolic_pair_mgu old new initial (apply_bound_env env a) (apply_bound_env env b) out ->
    SI.symbolic_factor old target out beta ->
    uniform old level (solution_context target (Sound.translate_context ctx))
      B (solution_environment target env)
      (solution_goal target (RT.translate_goal (RF.GEq a b))).
Proof.
  intros B old level ctx env a b initial target new out beta
    [_ [EW [[AW BW] _]]] MGU Factor.
  cbn [RT.translate_goal solution_goal]. apply U_eq.
  rewrite !apply_bound_env_solution_term.
  eapply symbolic_pair_mgu_target_equality; [exact MGU| | |exact Factor].
  - exact (proj1 (instantiate_wf a env old level (apply_bound_env env a)
      AW EW eq_refl)).
  - exact (proj1 (instantiate_wf b env old level (apply_bound_env env b)
      BW EW eq_refl)).
Qed.

Print Assumptions symbolic_pair_mgu_target_equality.
Print Assumptions symbolic_plus_eq_sound.

(** Взаимные схемы индукции одновременно рассматривают полный вывод цели и
    сфокусированный обратный вывод. *)
Scheme symbolic_uniform_plus_induction := Induction for symbolic_uniform_plus Sort Prop
with symbolic_back_plus_induction := Induction for symbolic_back_plus Sort Prop.
(** Объединённая схема индукции по двум категориям выводов. *)
Combined Scheme symbolic_plus_mutind from
  symbolic_uniform_plus_induction, symbolic_back_plus_induction.

(** В каждом конечном символическом выводе граница монотонна, а лексический
    уровень после возврата совпадает с входным. Это включает вложенные
    кванторы, конъюнкции, MGU и оба подвывода [GRule]. *)
Theorem symbolic_plus_bounds_levels :
  (forall old level ctx B env g initial target new outlevel out,
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    old <= new /\ outlevel = level) /\
  (forall old level ctx B env d p t initial target new outlevel out,
    symbolic_back_plus old level ctx B env d p t initial target new outlevel out ->
    old <= new /\ outlevel = level).
Proof.
  apply symbolic_plus_mutind; intros;
    repeat match goal with
    | H : symbolic_pair_mgu _ _ _ _ _ _ |- _ =>
        destruct H as [? _]
    | H : _ /\ _ |- _ => destruct H
    end; split; try lia; reflexivity.
Qed.

Print Assumptions symbolic_plus_bounds_levels.

(** Выходная оценка всякого конечного символического вывода остаётся
    канонической на его выходной границе; для конъюнкции и [GRule] это
    выход последнего подвывода, а для атомарной унификации — свойство MGU. *)
Theorem symbolic_plus_output_canonical :
  (forall old level ctx B env g initial target new outlevel out,
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    symbolic_canonical_shape new out) /\
  (forall old level ctx B env d p t initial target new outlevel out,
    symbolic_back_plus old level ctx B env d p t initial target new outlevel out ->
    symbolic_canonical_shape new out).
Proof.
  apply symbolic_plus_mutind; intros;
    unfold symbolic_plus_goal_wf, symbolic_plus_back_wf, symbolic_pair_mgu in *;
    intuition.
Qed.

Print Assumptions symbolic_plus_output_canonical.


Print Assumptions symbolic_runtime_instance_pointwise.
Print Assumptions symbolic_satisfies_normal_model.
Print Assumptions symbolic_pair_mgu_actual.

(** Отсоединённый выход из ранее рассмотренного примера невозможен даже
    для самого запроса [GTrue]: подстановка выхода обязана совпасть с
    входом поточечно. *)
Lemma symbolic_plus_true_rejects_fabricated_output :
  ~ symbolic_uniform_plus 1 0 [] Empty_set closed_environment RF.GTrue
      symbolic_identity symbolic_fresh_interference 1 0
      symbolic_fresh_interference.
Proof.
  intro D.
  pose proof (symbolic_plus_true_observation _ _ _ _ _ _ _ _ _ _ _ D)
    as [_ [_ E]].
  specialize (E (0, 0)). discriminate E.
Qed.

(** Рефлексивное равенство действительно строится новым конструктором MGU
    и сохраняет входную оценку и границу. *)
Example symbolic_plus_reflexive_equality :
  symbolic_uniform_plus 0 0 [] Empty_set closed_environment
    (RF.GEq (Cst 0) (Cst 0)) symbolic_identity symbolic_identity
    0 0 symbolic_identity.
Proof.
  eapply SUP_eq with (beta := symbolic_identity).
  - unfold symbolic_plus_goal_wf. split; [constructor|].
    split; [intros []|]. split; [simpl; auto|].
    apply symbolic_identity_canonical_shape.
  - apply symbolic_pair_mgu_reflexive.
    apply symbolic_identity_canonical_shape.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x _. reflexivity.
Qed.

Print Assumptions symbolic_plus_true_rejects_fabricated_output.
Print Assumptions symbolic_plus_reflexive_equality.





(** Граница полного вывода цели не уменьшается. *)
Lemma symbolic_plus_goal_bound :
  forall old level ctx B env g initial target new outlevel out,
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    old <= new.
Proof.
  intros. exact (proj1 (proj1 symbolic_plus_bounds_levels _ _ _ _ _ _ _ _ _ _ _ H)).
Qed.

(** Граница полного обратного вывода не уменьшается. *)
Lemma symbolic_plus_back_bound :
  forall old level ctx B env d p t initial target new outlevel out,
    symbolic_back_plus old level ctx B env d p t initial target new outlevel out ->
    old <= new.
Proof.
  intros. exact (proj1 (proj2 symbolic_plus_bounds_levels _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
Qed.

(** Каждый вывод несёт один допустимый остаток, который факторизует его
    заданную целевую оценку через фактический символический выход на всей
    входной границе. В случаях кванторов целевая оценка подвывода может
    отличаться от внешней только за старой границей. *)
Theorem symbolic_plus_output_factor :
  (forall old level ctx B env g initial target new outlevel out,
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    exists beta, scoped_instance beta /\ SI.symbolic_factor old target out beta) /\
  (forall old level ctx B env d p t initial target new outlevel out,
    symbolic_back_plus old level ctx B env d p t initial target new outlevel out ->
    exists beta, scoped_instance beta /\ SI.symbolic_factor old target out beta).
Proof.
  apply symbolic_plus_mutind; intros;
    eauto 8 using symbolic_factor_weaken, symbolic_factor_target_same,
      symbolic_plus_goal_bound, symbolic_plus_back_bound.
  all: repeat match goal with
  | IH : exists r, scoped_instance r /\ SI.symbolic_factor _ _ _ r |- _ =>
      destruct IH as [? [? ?]]
  end.
  all: match goal with
  | F : SI.symbolic_factor _ _ ?output ?residual,
    R : scoped_instance ?residual
    |- exists r, scoped_instance r /\ SI.symbolic_factor _ _ ?output r =>
      exists residual; split; [exact R|]
  end.
  all: try match goal with
  | F : SI.symbolic_factor ?mid _ _ _,
    H : symbolic_uniform_plus ?start _ _ _ _ _ _ _ ?mid _ _ |- _ =>
      let Bound := fresh "Bound" in
      pose proof (symbolic_plus_goal_bound _ _ _ _ _ _ _ _ _ _ _ H) as Bound
  end.
  all: try match goal with
  | H : symbolic_pair_mgu _ _ _ _ _ _ |- _ =>
      let Bound := fresh "Bound" in
      pose proof (proj1 H) as Bound
  end.
  all: unfold SI.symbolic_factor in *; intros fresh_var fresh_below.
  all: try match goal with
  | H : same_below ?bound ?left ?right |- _ =>
      rewrite (H fresh_var fresh_below)
  end.
  all: match goal with
  | |- subst_logical ?residual (?output ?v) = ?value ?v =>
      match goal with
      | H : forall y, fst y < _ -> subst_logical residual (output y) = value y |- _ =>
          apply H; lia
      end
  end.
Qed.

Print Assumptions symbolic_factor_weaken.
Print Assumptions symbolic_factor_target_same.
Print Assumptions symbolic_plus_goal_bound.
Print Assumptions symbolic_plus_back_bound.
Print Assumptions symbolic_plus_output_factor.

(** Из символического вывода равенства извлекается чистый вывод его
    перевода при той же целевой оценке. Для остальных форм наблюдение
    тривиально; зависимый разбор не требует равенства типов имён. *)
Lemma symbolic_plus_equality_observation :
  forall old level ctx B (env : environment B) g initial target new outlevel out,
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    match g in RF.goal C return environment C -> Prop with
    | RF.GEq a b => fun e =>
        uniform old level (solution_context target (Sound.translate_context ctx))
          _ (solution_environment target e)
          (solution_goal target (RT.translate_goal (RF.GEq a b)))
    | _ => fun _ => True
    end env.
Proof.
  intros old level ctx B env g initial target new outlevel out D.
  destruct D; simpl; try exact I.
  match goal with
  | M : symbolic_pair_mgu ?n ?m ?i (apply_bound_env ?e ?a) (apply_bound_env ?e ?b) ?o,
    F : SI.symbolic_factor ?n ?rho ?o ?beta |- _ =>
      eapply (symbolic_plus_eq_sound _ n _ _ e a b i rho m o beta);
      eassumption
  end.
Qed.

(** Операционный базовый случай для истины: любое корректное исполнение
    выдаёт ответ, представляющий одну и ту же целевую оценку на всех старых
    идентификаторах. Эта теорема не предполагает равенства фактического
    ответа какой-либо выбранной символической подстановке. *)
Lemma symbolic_plus_lifting_true :
  forall B ctx (env : environment B) level s target initial new outlevel out tr,
    symbolic_uniform_plus (next_id s) level ctx B env RF.GTrue initial target
      new outlevel out ->
    store_model target (store s) -> scoped_instance target ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level RF.GTrue s)) tr ->
    exists actual, in_stream (RS.RAnswer actual) tr /\
      represents_below (next_id s) target actual.
Proof.
  intros B ctx env level s target initial new outlevel out tr D Model Scope Exec.
  eapply SC.rule_search_true_complete; eauto.
Qed.

(** Операционный базовый случай для равенства использует конкретную
    полноту унификатора и чистое наблюдение символического вывода.
    Фактический выход унификации может отличаться от [out]; сохраняется
    только указанная факторизация целевой оценки на входной границе. *)
Lemma symbolic_plus_lifting_equality :
  forall B ctx (env : environment B) level a b s target initial
    new outlevel out tr,
    RS.leaf_wf ctx env level (RF.GEq a b) s ->
    symbolic_uniform_plus (next_id s) level ctx B env (RF.GEq a b)
      initial target new outlevel out ->
    store_model target (store s) -> scoped_instance target ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level (RF.GEq a b) s)) tr ->
    exists actual, in_stream (RS.RAnswer actual) tr /\
      represents_below (next_id s) target actual.
Proof.
  intros B ctx env level a b s target initial new outlevel out tr
    W D Model Scope Exec.
  pose proof (symbolic_plus_equality_observation _ _ _ _ _ _ _ _ _ _ _ D)
    as U.
  eapply SC.rule_search_equality_complete; eauto.
Qed.

Print Assumptions symbolic_plus_equality_observation.
Print Assumptions symbolic_plus_lifting_true.
Print Assumptions symbolic_plus_lifting_equality.

(** Наблюдение для программного факта извлекает равенство раскрытой головы
    и аргумента при целевой оценке из фактического символического MGU.
    Идентификаторы в целевых образах не ограничиваются. *)
Lemma symbolic_plus_fact_observation :
  forall old level ctx B (env : environment B) d p t initial target
    new outlevel out,
    symbolic_back_plus old level ctx B env d p t initial target
      new outlevel out ->
    match d in RF.clause C return environment C -> Prop with
    | RF.DAtom _ head => fun e =>
        subst_logical target (apply_bound_env e head) = subst_logical target t
    | _ => fun _ => True
    end env.
Proof.
  intros old level ctx B env d p t initial target new outlevel out D.
  destruct D; simpl; try exact I.
  match goal with
  | W : symbolic_plus_back_wf ?n ?l ?ctx ?e (RF.DAtom ?p ?h) ?t ?i,
    M : symbolic_pair_mgu ?n ?m ?i (apply_bound_env ?e ?h) ?t ?o,
    F : SI.symbolic_factor ?n ?rho ?o ?beta |- _ =>
      destruct W as [_ [EW [HW [TW _]]]];
      eapply (symbolic_pair_mgu_target_equality n m i (apply_bound_env e h) t
        o rho beta); [exact M| |exact (proj1 TW)|exact F];
      exact (proj1 (instantiate_wf h e n l (apply_bound_env e h) HW EW eq_refl))
  end.
Qed.

(** Операционный случай программного факта: символический и фактический
    MGU могут быть разными представителями. Полнота унификатора даёт ответ,
    представляющий общую целевую оценку на всей входной границе. *)
Lemma symbolic_plus_lifting_fact :
  forall B ctx (env : environment B) level p head t s target initial
    new outlevel out tr,
    RS.backchain_wf ctx env level (RF.DAtom p head) t s ->
    symbolic_back_plus (next_id s) level ctx B env (RF.DAtom p head) p t
      initial target new outlevel out ->
    store_model target (store s) -> scoped_instance target ->
    RS.executes (RS.RRunning (RS.RBackchain ctx env level
      (RF.DAtom p head) p t s)) tr ->
    exists actual, in_stream (RS.RAnswer actual) tr /\
      represents_below (next_id s) target actual.
Proof.
  intros B ctx env level p head t s target initial new outlevel out tr
    W D Model Scope Exec.
  pose proof (symbolic_plus_fact_observation _ _ _ _ _ _ _ _ _ _ _ _ _ D)
    as Eq.
  eapply SC.rule_backchain_fact_complete; eauto.
Qed.

Print Assumptions symbolic_plus_fact_observation.
Print Assumptions symbolic_plus_lifting_fact.

(** Явная индукционная цель для одного фиксированного подвывода: при любой
    реализации прежней границы справедливое исполнение содержит ответ,
    представляющий выбранную целевую оценку. Это обозначение не
    предполагается для всех формул и не является предпосылкой полного
    обязательства ниже. *)
Definition symbolic_goal_lifting_at {B} old level (ctx : RF.context)
    (env : environment B) (g : RF.goal B) (target : variable -> runtime_term)
    : Prop :=
  forall s tr, next_id s = old ->
    RS.leaf_wf ctx env level g s ->
    RuleSearchCompletenessMatchingEligibility.matching_well_formed (RS.RLeaf ctx env level g s) ->
    store_model target (store s) -> scoped_instance target ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
    exists actual, in_stream (RS.RAnswer actual) tr /\
      represents_below old target actual.

(** Индукционный переход для выбранной левой ветви дизъюнкции: справедливое
    чередование переносит ответ из исполнения ветви в произвольное
    исполнение общей суммы. Вторая ветвь нужна только как корректная готовая
    ветвь планировщика; её успех не предполагается. *)
Lemma symbolic_goal_lifting_or_left :
  forall B old level ctx (env : environment B) (a b : RF.goal B) target,
    symbolic_goal_lifting_at old level ctx env a target ->
    symbolic_goal_lifting_at old level ctx env (RF.GOr a b) target.
Proof.
  intros B old level ctx env a b target IH s tr Bound W Match Model Scope Exec.
  assert (WA : RS.leaf_wf ctx env level a s) by
    (unfold RS.leaf_wf in *; simpl in *; tauto).
  assert (WB : RS.leaf_wf ctx env level b s) by
    (unfold RS.leaf_wf in *; simpl in *; tauto).
  assert (Step : RS.step (RS.RLeaf ctx env level (RF.GOr a b) s)
    RS.RTick (RS.RRunning (RS.RSum (RS.RLeaf ctx env level a s)
      (RS.RLeaf ctx env level b s)))) by apply RS.Step_or.
  pose proof (RuleSearchCompletenessMatchingEligibility.matching_well_formed_step _ _ _ Match Step) as MSum.
  assert (MA : RuleSearchCompletenessMatchingEligibility.matching_well_formed (RS.RLeaf ctx env level a s)).
  { eapply RuleSearchCompletenessMatchingEligibility.matching_well_formed_sum_left;
      [eapply RSI.leaf_future_ready; exact WB|exact MSum]. }
  destruct (Sched.structural_execution_exists _ _
    (RSI.leaf_structural_initial _ _ _ _ _ _ WA)) as [lt L].
  destruct (Sched.structural_execution_exists _ _
    (RSI.leaf_structural_initial _ _ _ _ _ _ WB)) as [rt R].
  destruct (IH s lt Bound WA MA Model Scope L) as [out [In Rep]].
  inversion Exec; subst.
  match goal with
  | Other : RS.step (RS.RLeaf ctx env level (RF.GOr a b) s) _ _ |- _ =>
      destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
        as [E C]; subst
  end.
  exists out. split; [|exact Rep]. constructor.
  eapply (proj2 (Sched.or_sum_executes_in
    _ ctx env level a b s lt rt rest (RS.RAnswer out) W L R H1)).
  now left.
Qed.

(** Симметричный переход для правой ветви: левый сосед остаётся готовым,
    но не обязан иметь ответ. *)
Lemma symbolic_goal_lifting_or_right :
  forall B old level ctx (env : environment B) (a b : RF.goal B) target,
    symbolic_goal_lifting_at old level ctx env b target ->
    symbolic_goal_lifting_at old level ctx env (RF.GOr a b) target.
Proof.
  intros B old level ctx env a b target IH s tr Bound W Match Model Scope Exec.
  assert (WA : RS.leaf_wf ctx env level a s) by
    (unfold RS.leaf_wf in *; simpl in *; tauto).
  assert (WB : RS.leaf_wf ctx env level b s) by
    (unfold RS.leaf_wf in *; simpl in *; tauto).
  assert (Step : RS.step (RS.RLeaf ctx env level (RF.GOr a b) s)
    RS.RTick (RS.RRunning (RS.RSum (RS.RLeaf ctx env level a s)
      (RS.RLeaf ctx env level b s)))) by apply RS.Step_or.
  pose proof (RuleSearchCompletenessMatchingEligibility.matching_well_formed_step _ _ _ Match Step) as MSum.
  assert (MB : RuleSearchCompletenessMatchingEligibility.matching_well_formed (RS.RLeaf ctx env level b s)).
  { eapply RuleSearchCompletenessMatchingEligibility.matching_well_formed_sum_right;
      [eapply RSI.leaf_future_ready; exact WA|exact MSum]. }
  destruct (Sched.structural_execution_exists _ _
    (RSI.leaf_structural_initial _ _ _ _ _ _ WA)) as [lt L].
  destruct (Sched.structural_execution_exists _ _
    (RSI.leaf_structural_initial _ _ _ _ _ _ WB)) as [rt R].
  destruct (IH s rt Bound WB MB Model Scope R) as [out [In Rep]].
  inversion Exec; subst.
  match goal with
  | Other : RS.step (RS.RLeaf ctx env level (RF.GOr a b) s) _ _ |- _ =>
      destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step Other)
        as [E C]; subst
  end.
  exists out. split; [|exact Rep]. constructor.
  eapply (proj2 (Sched.or_sum_executes_in
    _ ctx env level a b s lt rt rest (RS.RAnswer out) W L R H1)).
  now right.
Qed.

Print Assumptions symbolic_goal_lifting_or_left.
Print Assumptions symbolic_goal_lifting_or_right.

(** Переименование старого имени в новое тоже удовлетворяет канонической
    форме, если новое имя уже включено в выходную границу. *)
Lemma symbolic_cross_boundary_canonical_two :
  symbolic_canonical_shape 2 symbolic_cross_boundary.
Proof.
  unfold symbolic_canonical_shape.
  split; [apply symbolic_cross_boundary_scoped|]. split.
  - intros x X. unfold symbolic_cross_boundary, ids_below.
    destruct (variable_eq_dec x (0, 0)); simpl.
    + intros i [<-|[]]. lia.
    + intros i [<-|[]]. exact X.
  - split.
    + intros x X. unfold symbolic_cross_boundary.
      destruct (variable_eq_dec x (0, 0)) as [E|E].
      * subst. simpl in X. lia.
      * reflexivity.
    + intros x. unfold symbolic_cross_boundary.
      destruct (variable_eq_dec x (0, 0)) as [E|E]; simpl.
      * reflexivity.
      * destruct (variable_eq_dec x (0, 0)); [contradiction|reflexivity].
Qed.

(** Нетривиальный представитель MGU рефлексивного уравнения: старое
    [(0,0)] заменено свежим [(1,0)], которое затем может быть восстановлено
    одним остатком для любого допустимого решения. *)
Lemma symbolic_pair_mgu_fresh_alias :
  symbolic_pair_mgu 1 2 symbolic_identity (Cst 0) (Cst 0)
    symbolic_cross_boundary.
Proof.
  unfold symbolic_pair_mgu. split; [lia|].
  split; [apply symbolic_cross_boundary_canonical_two|].
  split.
  - intros x. reflexivity.
  - split; [reflexivity|].
    intros rho Scope Abs Equal.
    set (beta := symbolic_assign_witness 1 0 (rho (0, 0)) rho).
    exists beta. split.
    + unfold beta. apply symbolic_assign_witness_scoped; [exact Scope|].
      exact (Scope (0, 0)).
    + split.
      * intros x. unfold symbolic_cross_boundary.
        destruct (variable_eq_dec x (0, 0)) as [E|E].
        -- subst x. simpl. unfold beta.
           rewrite symbolic_assign_witness_new.
           apply symbolic_assign_witness_old. simpl. lia.
        -- reflexivity.
      * intros x X. unfold symbolic_cross_boundary.
        destruct (variable_eq_dec x (0, 0)) as [E|E].
        -- subst x. simpl. unfold beta.
           apply symbolic_assign_witness_new.
        -- simpl. unfold beta. symmetry.
           apply symbolic_assign_witness_old. exact X.
Qed.

(** Тождественная оценка является вторым представителем того же MGU на
    одинаковой выходной границе два: никаких лишних связей она не вносит. *)
Lemma symbolic_pair_mgu_fresh_identity :
  symbolic_pair_mgu 1 2 symbolic_identity (Cst 0) (Cst 0) symbolic_identity.
Proof.
  unfold symbolic_pair_mgu. split; [lia|].
  split; [apply symbolic_identity_canonical_shape|].
  split; [intros x; reflexivity|]. split; [reflexivity|].
  intros rho Scope Abs Equal. exists rho. split; [exact Scope|].
  split; [intros x; reflexivity|].
  intros x _. reflexivity.
Qed.

(** Оба эквивалентных на исходной задаче представителя MGU могут порождать
    разные буквальные результаты полного matcher. Сопоставление успешно с
    обеих сторон, но в свежую переменную записываются разные имена.
    Следовательно, перенос продолжения не может требовать равенства store
    matcher или буквального равенства символического и фактического MGU. *)
Example symbolic_mgu_representatives_match_differently :
  let q := @RF.GAtom Empty_set 0 (LVar (0, 0)) in
  let a := @RF.GAtom (option Empty_set) 0 (BVar None) in
  let d := @RF.DAtom (option Empty_set) 0 (Cst 0) in
  symbolic_pair_mgu 1 2 symbolic_identity (Cst 0) (Cst 0) symbolic_identity /\
  symbolic_pair_mgu 1 2 symbolic_identity (Cst 0) (Cst 0)
    symbolic_cross_boundary /\
  (match RulePreparationSymbolic.symbolic_prepare 2 0 symbolic_identity closed_environment q 1 a d with
   | Some (_, _, _, matching) => StoreImpl.lookup (2, 0) matching
   | None => None
   end) = Some (LVar (0, 0)) /\
  (match RulePreparationSymbolic.symbolic_prepare 2 0 symbolic_cross_boundary
     closed_environment q 1 a d with
   | Some (_, _, _, matching) => StoreImpl.lookup (2, 0) matching
   | None => None
   end) = Some (LVar (1, 0)).
Proof.
  cbn zeta. split; [apply symbolic_pair_mgu_fresh_identity|].
  split; [apply symbolic_pair_mgu_fresh_alias|].
  vm_compute. rewrite !StoreImpl.lookup_empty. cbn.
  now rewrite !StoreImpl.lookup_set_eq.
Qed.

Print Assumptions symbolic_cross_boundary_canonical_two.
Print Assumptions symbolic_pair_mgu_fresh_alias.
Print Assumptions symbolic_pair_mgu_fresh_identity.
Print Assumptions symbolic_mgu_representatives_match_differently.

(** * Сравнение представителей конкретного MGU

    Следующая алгебра сравнивает две декларативные реализации одной пары
    уравнений. Она не отождествляет их matcher и не переносит автоматически
    производную: её обобщение зависит также от поддержек и домена matcher. *)




Print Assumptions symbolic_pair_mgu_bifactor.
Print Assumptions symbolic_canonical_same_pointwise.
Print Assumptions symbolic_pair_mgu_initial_pointwise.
Print Assumptions symbolic_pair_mgu_actual_bifactor.


Print Assumptions symbolic_store_model_postcompose.
Print Assumptions symbolic_rule_query_residual_compose.


Print Assumptions symbolic_prepare_canonical_to_actual.
Print Assumptions symbolic_rule_initial_prepare_actual.


Print Assumptions symbolic_rule_actual_components.

(** Даже при одном и том же пустом matcher и двух допустимых MGU исходной
    рефлексивной задачи буквальные производные могут различаться.
    Различается и поддержка открытого заключения: [(0,0)] против [(1,0)].
    Это не опровергает возможный семантический перенос через остаток. *)
Example symbolic_equivalent_mgu_derived_not_equal :
  let q := @RF.GEq Empty_set (Cst 0) (Cst 0) in
  let d := @RF.DAtom Empty_set 1 (LVar (0, 0)) in
  symbolic_pair_mgu 1 2 symbolic_identity (Cst 0) (Cst 0) symbolic_identity /\
  symbolic_pair_mgu 1 2 symbolic_identity (Cst 0) (Cst 0)
    symbolic_cross_boundary /\
  SG.symbolic_derived symbolic_identity (fun x => StoreImpl.lookup x StoreImpl.empty)
    closed_environment q q d [] [] = RF.DAtom 1 (LVar (0, 0)) /\
  SG.symbolic_derived symbolic_cross_boundary
    (fun x => StoreImpl.lookup x StoreImpl.empty)
    closed_environment q q d [] [] = RF.DAtom 1 (LVar (1, 0)).
Proof.
  cbn zeta. split; [apply symbolic_pair_mgu_fresh_identity|].
  split; [apply symbolic_pair_mgu_fresh_alias|].
  vm_compute. rewrite !StoreImpl.lookup_empty. split; reflexivity.
Qed.

Print Assumptions symbolic_equivalent_mgu_derived_not_equal.

(** В конкретном предыдущем примере один остаток сопоставляет различные
    производные после перевода и инстанцирования. Это проверка частного
    случая, а не общая теорема о сохранении поддержек или matcher. *)
Example symbolic_equivalent_derived_single_residual_example :
  let q := @RF.GEq Empty_set (Cst 0) (Cst 0) in
  let d := @RF.DAtom Empty_set 1 (LVar (0, 0)) in
  solution_clause symbolic_cross_boundary
    (RT.translate_clause
      (SG.symbolic_derived symbolic_identity
        (fun x => StoreImpl.lookup x StoreImpl.empty)
        closed_environment q q d [] [])) =
  solution_clause symbolic_cross_boundary
    (RT.translate_clause
      (SG.symbolic_derived symbolic_cross_boundary
        (fun x => StoreImpl.lookup x StoreImpl.empty)
        closed_environment q q d [] [])).
Proof.
  cbn zeta. vm_compute. rewrite !StoreImpl.lookup_empty. reflexivity.
Qed.

Print Assumptions symbolic_equivalent_derived_single_residual_example.

(** * Односторонняя логическая связь производных

    Буквальное равенство программных формул не необходимо: фактическая
    производная может быть строго более общей и иметь другое число
    кванторов. Для чистого продолжения достаточно реализуемости
    символического замыкания в фактическом контексте при всех лексических
    расширениях. Это свойство явно вынесено в следующую лемму и пока не
    объявляется следствием факторизации ответов. *)



Print Assumptions symbolic_derived_realizable_continuation.

(** Частичный matcher, связывающий свежее имя [(1,0)] с именем запроса
    [(0,0)]. Он используется в обеих вычисляемых производных. *)
Definition symbolic_generalization_match : StoreImpl.t :=
  StoreImpl.set (1, 0) (LVar (0, 0)) StoreImpl.empty.

(** Открытый запрос, посылка и заключение конкретного примера. *)
Definition symbolic_generalization_query : RF.goal Empty_set :=
  RF.GAtom 0 (LVar (0, 0)).
(** Посылка после открытия одного свежего связанного имени. *)
Definition symbolic_generalization_open_premise : RF.goal Empty_set :=
  RF.GAtom 0 (LVar (1, 0)).
(** Заключение после открытия того же имени. *)
Definition symbolic_generalization_open_conclusion : RF.clause Empty_set :=
  RF.DAtom 1 (LVar (1, 0)).

(** При тождественном ответе исходное имя запроса обобщается; при ответе,
    сопоставляющем ему константу, оно исчезает из поддержки. Поэтому
    конкретные производные имеют соответственно один и ноль кванторов. *)
Example symbolic_generalization_changes_binder_count :
  SG.symbolic_derived symbolic_identity
    (fun x => StoreImpl.lookup x symbolic_generalization_match)
    closed_environment symbolic_generalization_query
    symbolic_generalization_open_premise symbolic_generalization_open_conclusion
    [(1, 0)] [] = RF.DForall (RF.DAtom 1 (BVar None)) /\
  SG.symbolic_derived symbolic_fresh_interference
    (fun x => StoreImpl.lookup x symbolic_generalization_match)
    closed_environment symbolic_generalization_query
    symbolic_generalization_open_premise symbolic_generalization_open_conclusion
    [(1, 0)] [] = RF.DAtom 1 (Cst 0).
Proof.
  unfold symbolic_generalization_match.
  vm_compute. rewrite !StoreImpl.lookup_set_eq.
  split; reflexivity.
Qed.

Print Assumptions symbolic_generalization_changes_binder_count.

(** Этот matcher действительно получается начальной подготовкой: запрос и
    образец обрабатываются до выбора одного из двух ответов запроса. *)
Example symbolic_generalization_prepare_exact :
  RulePreparationSymbolic.symbolic_prepare 1 0 symbolic_identity closed_environment
    symbolic_generalization_query 1
    (@RF.GAtom (option Empty_set) 0 (BVar None))
    (@RF.DAtom (option Empty_set) 1 (BVar None)) =
  Some ([(1, 0)], symbolic_generalization_open_premise,
    symbolic_generalization_open_conclusion, symbolic_generalization_match).
Proof.
  unfold symbolic_generalization_match.
  vm_compute. rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** Всеобщий факт покрывает конкретный факт в любом лексическом расширении
    контекста. Проверяется настоящая реализуемость обратных цепочек, а не
    равенство программных формул или числа их кванторов. *)
Lemma symbolic_generalization_forall_covers_fact :
  forall (fact_env all_env : environment Empty_set) base,
    clause_realizable_below
      {| PF.closure_binders := Empty_set;
         PF.closure_clause := PF.DAtom 1 (Cst 0);
         PF.closure_env := fact_env |}
      ({| PF.closure_binders := Empty_set;
          PF.closure_clause := PF.DForall (PF.DAtom 1 (BVar None));
          PF.closure_env := all_env |} :: base).
Proof.
  intros fact_env all_env base n l prefix B e p t Back.
  cbn in Back.
  pose proof (uniform_back_fact_pred _ _ _ _ _ _ _ _ _ Back) as Pred.
  pose proof (uniform_back_fact_head _ _ _ _ _ _ _ _ _ Back) as Head.
  subst p.
  eapply U_atom with
    (c := {| PF.closure_binders := Empty_set;
             PF.closure_clause := PF.DForall (PF.DAtom 1 (BVar None));
             PF.closure_env := all_env |}).
  - apply in_or_app. right. now left.
  - cbn. eapply UB_forall with (witness := Cst 0).
    + unfold runtime_term_wf, ids_below. simpl. split; [intros i []|exact I].
    + apply UB_fact. simpl. exact Head.
Qed.

(** Конкретная вычисленная производная с одним квантором реализует
    вычисленную производную без кванторов при любых двух остаточных
    оценках и любом оставшемся контексте. В этом примере условие логического
    переноса доказано, а не постулировано; наличие фактического ответа
    запроса этим вычислением не утверждается. *)
Theorem symbolic_generalization_actual_covers_symbolic :
  forall target residual base,
    clause_realizable_below
      (solution_closure target
        (Sound.translate_closure
          {| RF.closure_binders := Empty_set;
             RF.closure_clause :=
               SG.symbolic_derived symbolic_fresh_interference
                 (fun x => StoreImpl.lookup x symbolic_generalization_match)
                 closed_environment symbolic_generalization_query
                 symbolic_generalization_open_premise
                 symbolic_generalization_open_conclusion [(1, 0)] [];
             RF.closure_env := closed_environment |}))
      (solution_closure residual
        (Sound.translate_closure
          {| RF.closure_binders := Empty_set;
             RF.closure_clause :=
               SG.symbolic_derived symbolic_identity
                 (fun x => StoreImpl.lookup x symbolic_generalization_match)
                 closed_environment symbolic_generalization_query
                 symbolic_generalization_open_premise
                 symbolic_generalization_open_conclusion [(1, 0)] [];
             RF.closure_env := closed_environment |}) :: base).
Proof.
  intros target residual base.
  destruct symbolic_generalization_changes_binder_count as [General Specific].
  cbn [Sound.translate_closure].
  rewrite Specific, General.
  cbn [RT.translate_clause solution_closure solution_clause solution_term].
  apply symbolic_generalization_forall_covers_fact.
Qed.

Print Assumptions symbolic_generalization_prepare_exact.
Print Assumptions symbolic_generalization_forall_covers_fact.
Print Assumptions symbolic_generalization_actual_covers_symbolic.

(** Замыкание конкретной производной после специализирующего ответа. *)
Definition symbolic_generalization_specific_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause :=
       SG.symbolic_derived symbolic_fresh_interference
         (fun x => StoreImpl.lookup x symbolic_generalization_match)
         closed_environment symbolic_generalization_query
         symbolic_generalization_open_premise
         symbolic_generalization_open_conclusion [(1, 0)] [];
     RF.closure_env := closed_environment |}.

(** Замыкание выбранной более общей производной с тем же matcher; её
    вычисление само по себе не утверждает существования ответа поиска. *)
Definition symbolic_generalization_general_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause :=
       SG.symbolic_derived symbolic_identity
         (fun x => StoreImpl.lookup x symbolic_generalization_match)
         closed_environment symbolic_generalization_query
         symbolic_generalization_open_premise
         symbolic_generalization_open_conclusion [(1, 0)] [];
     RF.closure_env := closed_environment |}.

(** В конкретном примере переведённая общая производная корректна при любой
    границе и уровне: её единственное имя связано всеобщим квантором. *)
Lemma symbolic_generalization_general_closure_wf :
  forall bound level residual,
    closure_wf bound level
      (solution_closure residual
        (Sound.translate_closure symbolic_generalization_general_closure)).
Proof.
  intros bound level residual.
  destruct symbolic_generalization_changes_binder_count as [General Specific].
  unfold symbolic_generalization_general_closure.
  cbn [Sound.translate_closure]. rewrite General.
  cbn [RT.translate_clause solution_closure solution_clause solution_term
    closure_wf clause_wf].
  split; [intros []|exact I].
Qed.

(** Для вычисленных в примере производных чистое продолжение действительно
    переносится: выбранная более общая программная формула имеет один
    дополнительный квантор. Это полный проверенный конкретный случай
    логического отношения, не общая теорема для произвольных поддержек. *)
Theorem symbolic_generalization_concrete_continuation :
  forall level bound target residual (k : RF.goal Empty_set),
    RF.goal_wf 1 level k -> same_below 1 target residual ->
    uniform bound level
      (solution_context target
        (Sound.translate_context [symbolic_generalization_specific_closure]))
      Empty_set (solution_environment target closed_environment)
      (solution_goal target (RT.translate_goal k)) ->
    uniform bound level
      (solution_context residual
        (Sound.translate_context [symbolic_generalization_general_closure]))
      Empty_set (solution_environment residual closed_environment)
      (solution_goal residual (RT.translate_goal k)).
Proof.
  intros level bound target residual k KW Same U.
  eapply (symbolic_derived_realizable_continuation Empty_set []
    closed_environment k 1 level bound target residual
    symbolic_generalization_specific_closure
    symbolic_generalization_general_closure).
  - constructor.
  - intros [].
  - exact KW.
  - exact Same.
  - apply symbolic_generalization_general_closure_wf.
  - change (clause_realizable_below
      (solution_closure target
        (Sound.translate_closure symbolic_generalization_specific_closure))
      (solution_closure residual
        (Sound.translate_closure symbolic_generalization_general_closure) :: [])).
    apply symbolic_generalization_actual_covers_symbolic.
  - exact U.
Qed.

Print Assumptions symbolic_generalization_general_closure_wf.
Print Assumptions symbolic_generalization_concrete_continuation.



Print Assumptions symbolic_rule_actual_continuation_if_realizable.







Print Assumptions symbolic_factor_bounded_term.
Print Assumptions symbolic_bifactor_bounded_equations.
Print Assumptions symbolic_actual_mgu_same_old_equations.







Print Assumptions symbolic_roundtrip_live_variable.
Print Assumptions symbolic_instance_live_variable.
Print Assumptions symbolic_bifactor_live_renaming.





Print Assumptions symbolic_bifactor_term_live_renaming.
Print Assumptions symbolic_actual_mgu_live_renaming.







Print Assumptions symbolic_in_map_finite_inverse.
Print Assumptions Utils.list_minus_spec.
Print Assumptions symbolic_generalization_finite_rename_membership.

(** Конкретная подготовка выделяет [(0,0)] до выполнения рефлексивного
    запроса. Посылка не использует выделенное имя, поэтому matcher пуст,
    а заключение содержит именно это имя. *)
Example symbolic_fixed_fresh_prepare :
  RulePreparationSymbolic.symbolic_prepare 0 0 symbolic_identity closed_environment
    (@RF.GEq Empty_set (Cst 0) (Cst 0)) 1
    (@RF.GEq (option Empty_set) (Cst 0) (Cst 0))
    (@RF.DAtom (option Empty_set) 1 (BVar None)) =
  Some ([(0, 0)], RF.GEq (Cst 0) (Cst 0),
    RF.DAtom 1 (LVar (0, 0)), StoreImpl.empty).
Proof. reflexivity. Qed.

(** В подготовленном запросе выделенное имя уже старое относительно
    границы [1]. Оба взаимно факторизуемых MGU являются действительными
    символическими ответами одного рефлексивного запроса с одной целью;
    второй переименовывает именно это выделенное имя. *)
Example symbolic_fixed_fresh_query_two_answers :
  symbolic_uniform_plus 1 0 [] Empty_set closed_environment
    (RF.GEq (Cst 0) (Cst 0)) symbolic_identity symbolic_cross_boundary
    2 0 symbolic_identity /\
  symbolic_uniform_plus 1 0 [] Empty_set closed_environment
    (RF.GEq (Cst 0) (Cst 0)) symbolic_identity symbolic_cross_boundary
    2 0 symbolic_cross_boundary.
Proof.
  split.
  - eapply SUP_eq with (beta := symbolic_cross_boundary).
    + unfold symbolic_plus_goal_wf. split; [constructor|].
      split; [intros []|]. split; [simpl; auto|].
      apply symbolic_identity_canonical_shape.
    + apply symbolic_pair_mgu_fresh_identity.
    + apply symbolic_cross_boundary_scoped.
    + apply symbolic_cross_boundary_scoped.
    + intros x _. reflexivity.
  - eapply SUP_eq with (beta := symbolic_identity).
    + unfold symbolic_plus_goal_wf. split; [constructor|].
      split; [intros []|]. split; [simpl; auto|].
      apply symbolic_identity_canonical_shape.
    + apply symbolic_pair_mgu_fresh_alias.
    + apply symbolic_cross_boundary_scoped.
    + apply scoped_identity.
    + intros x _. apply subst_logical_identity.
Qed.

(** При неизменённом matcher и буквальном списке [(0,0)] вычисленные
    производные существенно различаются: первый квантор связывает
    переменную в заключении, второй остаётся неиспользованным, а новое имя
    [(1,0)] свободно. Обычное alpha-переименование связанных имён не
    превращает свободное вхождение в связанное.

    Это контрпример буквальной alpha-эквивалентности производных двух
    символических ответов, но не контрпример полной теореме lifting: в ней
    требуется также конкретный фактический ответ и общий остаток цели. *)
Example symbolic_fixed_fresh_derived_binding_differs :
  SG.symbolic_derived symbolic_identity
    (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
    (@RF.GEq Empty_set (Cst 0) (Cst 0))
    (@RF.GEq Empty_set (Cst 0) (Cst 0))
    (@RF.DAtom Empty_set 1 (LVar (0, 0))) [(0, 0)] [] =
      RF.DForall (RF.DAtom 1 (BVar None)) /\
  SG.symbolic_derived symbolic_cross_boundary
    (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
    (@RF.GEq Empty_set (Cst 0) (Cst 0))
    (@RF.GEq Empty_set (Cst 0) (Cst 0))
    (@RF.DAtom Empty_set 1 (LVar (0, 0))) [(0, 0)] [] =
      RF.DForall (RF.DAtom 1 (LVar (1, 0))).
Proof.
  vm_compute. rewrite !StoreImpl.lookup_empty. split; reflexivity.
Qed.

Print Assumptions symbolic_fixed_fresh_prepare.
Print Assumptions symbolic_fixed_fresh_query_two_answers.
Print Assumptions symbolic_fixed_fresh_derived_binding_differs.

(** Начальное состояние того же примера до выделения единственного имени. *)
Definition symbolic_fixed_fresh_initial_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Символическая подготовка выше совпадает с фактической, а получившееся
    состояние в точности имеет границу один и пустой store. *)
Example symbolic_fixed_fresh_actual_prepare :
  RP.prepare 0 symbolic_fixed_fresh_initial_state empty_store_normalizes
    closed_environment (@RF.GEq Empty_set (Cst 0) (Cst 0)) 1
    (@RF.GEq (option Empty_set) (Cst 0) (Cst 0))
    (@RF.DAtom (option Empty_set) 1 (BVar None)) =
  Some ([(0, 0)], RF.GEq (Cst 0) (Cst 0),
    RF.DAtom 1 (LVar (0, 0)), StoreImpl.empty, symbolic_empty_state).
Proof.
  change (RP.prepare 0 symbolic_fixed_fresh_initial_state empty_store_normalizes
    closed_environment (@RF.GEq Empty_set (Cst 0) (Cst 0)) 1
    (@RF.GEq (option Empty_set) (Cst 0) (Cst 0))
    (@RF.DAtom (option Empty_set) 1 (BVar None)) =
    Some ([(0, 0)], RF.GEq (Cst 0) (Cst 0),
      RF.DAtom 1 (LVar (0, 0)), StoreImpl.empty,
      snd (RP.allocate_fresh 0 1 symbolic_fixed_fresh_initial_state))).
  eapply symbolic_rule_initial_prepare_actual with (initial := symbolic_identity).
  - unfold RS.state_wf. split.
    + unfold fresh_state, store_below, symbolic_fixed_fresh_initial_state.
      simpl. intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
    + split; [exact empty_store_normalizes|].
      unfold scoped_store, symbolic_fixed_fresh_initial_state.
      simpl. intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
  - apply symbolic_identity_canonical_shape.
  - intros x _. symmetry. apply symbolic_empty_normal_pointwise.
  - exact symbolic_fixed_fresh_prepare.
Qed.

(** Фактическая унификация рефлексивного запроса не меняет подготовленное
    состояние. В частности, его канонический ответ фиксирует выделенное
    имя, в отличие от допустимого символического представителя выше. *)
Example symbolic_fixed_fresh_actual_query :
  RS.step
    (RS.RLeaf [] closed_environment 0
      (@RF.GEq Empty_set (Cst 0) (Cst 0)) symbolic_empty_state)
    (RS.RAnswer symbolic_empty_state) RS.RStop /\
  normal_substitution (store symbolic_empty_state) empty_store_normalizes
    (0, 0) = LVar (0, 0).
Proof.
  split.
  - eapply RS.Step_eq_success; [reflexivity|reflexivity|].
    split.
    + apply store_normalizes_normal_work. exact empty_store_normalizes.
    + eapply Unify_walk; [constructor|constructor|].
      apply Unify_equal. apply Unify_done.
  - apply symbolic_empty_normal_pointwise.
Qed.

Print Assumptions symbolic_fixed_fresh_actual_prepare.
Print Assumptions symbolic_fixed_fresh_actual_query.

(** Для каждого корректного атомарного аргумента всеобщая фактическая
    производная обслуживает обратную цепочку в любом лексическом префиксе.
    Свидетель существует конструктивно: это сам аргумент. Условие
    [runtime_term_wf] необходимо для правила [UB_forall]; здесь оно не
    распространяется молча на произвольные границы и уровни. *)
Lemma symbolic_fixed_fresh_general_covers_wf_atom :
  forall bound level (prefix base : PF.context)
    (env : environment Empty_set) t,
    runtime_term_wf bound level t ->
    uniform bound level
      (prefix ++
        {| PF.closure_binders := Empty_set;
           PF.closure_clause := PF.DForall (PF.DAtom 1 (BVar None));
           PF.closure_env := env |} :: base)
      Empty_set closed_environment (PF.GAtom 1 t).
Proof.
  intros bound level prefix base env t WT.
  eapply U_atom with
    (c := {| PF.closure_binders := Empty_set;
             PF.closure_clause := PF.DForall (PF.DAtom 1 (BVar None));
             PF.closure_env := env |}).
  - apply in_or_app. right. now left.
  - cbn. eapply UB_forall with (witness := t); [exact WT|].
    apply UB_fact. simpl. symmetry. apply apply_bound_env_runtime.
Qed.

Print Assumptions symbolic_fixed_fresh_general_covers_wf_atom.



Print Assumptions symbolic_rule_actual_answer_preserves_allocated.






Print Assumptions Terms.subst_logical_idempotent.
Print Assumptions symbolic_fixed_term_live.
Print Assumptions symbolic_factor_fixed_fresh_noninterference.



Print Assumptions symbolic_rule_factored_answer_no_allocated_capture.

(** Индукционная гипотеза запроса применяется к его уже заданной цели:
    в конструкторе [SUP_rule] целью запроса является сама выходная
    [answer], поэтому переиндексировать готовый вывод не требуется.
    Каноничность выхода даёт scoped-корректность этой цели.

    Выбранный фактический ответ представляет [answer] на всей границе
    подготовленного состояния. Поэтому [answer] факторизуется через
    каноническую оценку фактического ответа одним остатком; для внешней
    цели композиция остатков работает на всей исходной границе правила.
    Направление факторизации существенно: обратное не следует из
    [represents_below]. Нормализуемость фактического ответа здесь
    запрашивается только при использовании его канонической оценки.

    [QueryIH] — точно ограниченная индукционная гипотеза для данного
    подвывода, а не новое утверждение о продуктивности поиска. Модель
    входного store символическим ответом предъявляется явно: она не
    выводится одной только выходной каноничностью. *)
Theorem symbolic_rule_query_ih_representation :
  forall B prepared level ctx (env : environment B) q initial answer
    mid outlevel tr old target beta
    (Sin : store_normalizes (store prepared)),
    symbolic_uniform_plus (next_id prepared) level ctx B env q initial answer
      mid outlevel answer ->
    (forall s (S : store_normalizes (store s)) stream,
      next_id s = next_id prepared ->
      same_below (next_id prepared) initial (normal_substitution (store s) S) ->
      RS.leaf_wf ctx env level q s ->
      RuleSearchCompletenessMatchingEligibility.matching_well_formed (RS.RLeaf ctx env level q s) ->
      store_model answer (store s) -> scoped_instance answer ->
      RS.executes (RS.RRunning (RS.RLeaf ctx env level q s)) stream ->
      exists actual, in_stream (RS.RAnswer actual) stream /\
        represents_below (next_id prepared) answer actual) ->
    same_below (next_id prepared) initial
      (normal_substitution (store prepared) Sin) ->
    RS.leaf_wf ctx env level q prepared ->
    RuleSearchCompletenessMatchingEligibility.matching_well_formed (RS.RLeaf ctx env level q prepared) ->
    store_model answer (store prepared) ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level q prepared)) tr ->
    old <= next_id prepared -> scoped_instance beta ->
    SI.symbolic_factor old target answer beta ->
    exists actual,
      in_stream (RS.RAnswer actual) tr /\
      represents_below (next_id prepared) answer actual /\
      forall Sactual : store_normalizes (store actual),
        (exists query_residual,
          scoped_instance query_residual /\
          store_model query_residual (store actual) /\
          SI.symbolic_factor (next_id prepared) answer
            (normal_substitution (store actual) Sactual) query_residual) /\
        (exists residual,
          scoped_instance residual /\ store_model residual (store actual) /\
          SI.symbolic_factor old target
            (normal_substitution (store actual) Sactual) residual /\
          same_below old target residual).
Proof.
  intros B prepared level ctx env q initial answer mid outlevel tr old target
    beta Sin Query QueryIH Same WF Good Model Exec Bound Beta Factor.
  assert (Scope : scoped_instance answer).
  { exact (proj1 (proj1 symbolic_plus_output_canonical _ _ _ _ _ _ _ _ _ _ _
      Query)). }
  destruct (QueryIH prepared Sin tr eq_refl Same WF Good Model Scope Exec)
    as [actual [In Rep]].
  exists actual. split; [exact In|]. split; [exact Rep|]. intros Sactual.
  split.
  - exact (SC.rule_query_answer_single_factor (next_id prepared) prepared
      actual answer Sactual (Nat.le_refl _) Rep).
  - eapply symbolic_rule_query_residual_compose;
      [exact Bound|exact Rep|exact Beta|exact Factor].
Qed.

(** Направление предыдущей факторизации вообще нельзя обратить только из
    представимости, даже при канонических scoped оценках и пустом
    фактическом хранилище. Символическая оценка специализирует старую
    переменную константой, а фактическая оставляет её свободной.
    Это контрпример предлагаемому промежуточному выводу, не контрпример
    полной теореме о конкретном выводе запроса. *)
Example symbolic_representation_not_reverse_factor :
  symbolic_canonical_shape 1 symbolic_fresh_interference /\
  represents_below 1 symbolic_fresh_interference symbolic_empty_state /\
  ~ exists residual,
    SI.symbolic_factor 1
      (normal_substitution (store symbolic_empty_state) empty_store_normalizes)
      symbolic_fresh_interference residual.
Proof.
  split; [apply symbolic_interference_canonical_shape|]. split.
  - apply model_represents_itself.
    + apply symbolic_fresh_interference_scoped.
    + apply symbolic_actual_target_model.
  - intros [residual Factor].
    specialize (Factor (0, 0) ltac:(simpl; lia)).
    rewrite symbolic_empty_normal_pointwise in Factor.
    unfold symbolic_fresh_interference in Factor. simpl in Factor.
    destruct (variable_eq_dec (0, 0) (0, 0)); [discriminate|contradiction].
Qed.

Print Assumptions symbolic_rule_query_ih_representation.
Print Assumptions symbolic_representation_not_reverse_factor.


(** Взаимная индукция по полному символическому выводу: выход поглощает
    входную оценку и для прямого вывода, и для обратной цепочки. В случаях
    конъюнкции, правила и программного правила применяется транзитивность;
    свежие свидетели и целевые оценки не подменяют входную оценку. *)
Theorem symbolic_plus_output_refines_initial :
  (forall old level ctx B env g initial target new outlevel out,
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    Terms.instance_absorbs out initial) /\
  (forall old level ctx B env d p t initial target new outlevel out,
    symbolic_back_plus old level ctx B env d p t initial target new outlevel out ->
    Terms.instance_absorbs out initial).
Proof.
  apply symbolic_plus_mutind; intros;
    eauto 8 using symbolic_satisfies_trans, symbolic_pair_mgu_satisfies_initial.
  - unfold symbolic_plus_goal_wf, symbolic_canonical_shape,
       Terms.instance_absorbs in *. intuition.
Qed.

(** Согласованная каноническая входная оценка и её уточнение дают модель
    исходного конкретного store. Совпадение функций не предполагается:
    две канонические оценки, совпадающие ниже границы, совпадают поточечно
    и на остальных именах, поскольку там они тождественны. *)
Theorem symbolic_plus_output_models_input :
  forall B old level ctx (env : environment B) g initial target new outlevel out
    s (S : store_normalizes (store s)),
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out ->
    RS.state_wf s -> next_id s = old ->
    same_below old initial (normal_substitution (store s) S) ->
    store_model out (store s).
Proof.
  intros B old level ctx env g initial target new outlevel out s S
    Der SW Bound Same.
  assert (Initial : symbolic_canonical_shape old initial).
  { exact (proj2 (proj2 (proj2
      (symbolic_plus_goal_input_wf _ _ _ _ _ _ _ _ _ _ _ Der)))). }
  assert (Normal : symbolic_canonical_shape old (normal_substitution (store s) S)).
  { destruct SW as [Fresh [_ Scoped]]. subst old.
    apply symbolic_canonical_shape_from_store; assumption. }
  assert (Eq : forall x, initial x = normal_substitution (store s) S x).
  { eapply symbolic_canonical_same_pointwise; eauto. }
  apply symbolic_satisfies_normal_model with (S := S).
  pose proof (proj1 symbolic_plus_output_refines_initial _ _ _ _ _ _ _ _ _ _ _
    Der) as Refine.
  intros x. rewrite <- Eq. apply Refine.
Qed.

(** Аналогичная модель входного store для обратной цепочки; корректность
    входной оценки извлекается из самого её конструктора. *)
Theorem symbolic_back_plus_output_models_input :
  forall B old level ctx (env : environment B) d p t initial target
    new outlevel out s (S : store_normalizes (store s)),
    symbolic_back_plus old level ctx B env d p t initial target
      new outlevel out ->
    RS.state_wf s -> next_id s = old ->
    same_below old initial (normal_substitution (store s) S) ->
    store_model out (store s).
Proof.
  intros B old level ctx env d p t initial target new outlevel out s S
    Der SW Bound Same.
  assert (Initial : symbolic_canonical_shape old initial).
  { destruct Der; unfold symbolic_plus_back_wf in *; intuition. }
  assert (Normal : symbolic_canonical_shape old (normal_substitution (store s) S)).
  { destruct SW as [Fresh [_ Scoped]]. subst old.
    apply symbolic_canonical_shape_from_store; assumption. }
  assert (Eq : forall x, initial x = normal_substitution (store s) S x).
  { eapply symbolic_canonical_same_pointwise; eauto. }
  apply symbolic_satisfies_normal_model with (S := S).
  pose proof (proj2 symbolic_plus_output_refines_initial _ _ _ _ _ _ _ _ _ _ _
    _ _ Der) as Refine.
  intros x. rewrite <- Eq. apply Refine.
Qed.

Print Assumptions Terms.instance_absorbs_term.
Print Assumptions symbolic_satisfies_trans.
Print Assumptions symbolic_plus_output_refines_initial.
Print Assumptions symbolic_plus_output_models_input.
Print Assumptions symbolic_back_plus_output_models_input.

(** Декларативный MGU уравнения [(0,0)=0] специализирует ровно старое
    имя [(0,0)]. Его главный остаток — произвольное scoped решение этого
    уравнения; никакой новой записи фактического store здесь не требуется. *)
Lemma symbolic_constant_equation_mgu :
  symbolic_pair_mgu 2 2 symbolic_identity (LVar (0, 0)) (Cst 0)
    symbolic_fresh_interference.
Proof.
  unfold symbolic_pair_mgu. split; [lia|]. split.
  - destruct symbolic_interference_canonical_shape as [A [B [C D]]].
    split; [exact A|]. split.
    + intros x X. unfold symbolic_fresh_interference.
      destruct (variable_eq_dec x (0, 0)); simpl.
      * unfold ids_below. simpl. intuition.
      * unfold ids_below. simpl. intros i [<-|[]]. exact X.
    + split.
      * intros x X. unfold symbolic_fresh_interference.
        destruct (variable_eq_dec x (0, 0)) as [E|E]; [subst; simpl in X; lia|].
        reflexivity.
      * exact D.
  - split; [intros x; reflexivity|]. split; [reflexivity|].
    intros rho Scope Abs Equation.
    simpl in Equation.
    exists rho. split; [exact Scope|]. split.
    + intros x. unfold symbolic_fresh_interference.
      destruct (variable_eq_dec x (0, 0)) as [E|E].
      * subst x. simpl. symmetry. exact Equation.
      * reflexivity.
    + intros x _. unfold symbolic_fresh_interference.
      destruct (variable_eq_dec x (0, 0)) as [E|E].
      * subst x. simpl. symmetry. exact Equation.
      * reflexivity.
Qed.

(** Запрос с двумя ветвями: первая специализирует старое имя, вторая
    возвращает его без ограничений. *)
Definition symbolic_instance_branch_query : RF.goal Empty_set :=
  RF.GOr (RF.GEq (LVar (0, 0)) (Cst 0)) RF.GTrue.

(** Открытая посылка той же формы использует выделенное имя вместо старого;
    один matcher связывает это имя со старым до запуска обеих ветвей. *)
Definition symbolic_instance_branch_premise : RF.goal Empty_set :=
  RF.GOr (RF.GEq (LVar (1, 0)) (Cst 0)) RF.GTrue.

(** Реальная символическая подготовка возвращает один и тот же matcher,
    независимо от последующего выбора ветви запроса. *)
Example symbolic_instance_branch_prepare :
  RulePreparationSymbolic.symbolic_prepare 1 0 symbolic_identity closed_environment
    symbolic_instance_branch_query 1
    (@RF.GOr (option Empty_set)
      (RF.GEq (BVar None) (Cst 0)) RF.GTrue)
    (@RF.DAtom (option Empty_set) 1 (BVar None)) =
  Some ([(1, 0)], symbolic_instance_branch_premise,
    symbolic_generalization_open_conclusion, symbolic_generalization_match).
Proof.
  unfold symbolic_generalization_match. vm_compute.
  rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** Обе вычисленные производные используют точные [q], открытую посылку,
    заключение и matcher предыдущей подготовки. Фактический тождественный
    ответ даёт всеобщий факт, специализация — факт для константы. *)
Example symbolic_instance_branch_derived :
  SG.symbolic_derived symbolic_identity
    (fun x => StoreImpl.lookup x symbolic_generalization_match)
    closed_environment symbolic_instance_branch_query
    symbolic_instance_branch_premise symbolic_generalization_open_conclusion
    [(1, 0)] [] = RF.DForall (RF.DAtom 1 (BVar None)) /\
  SG.symbolic_derived symbolic_fresh_interference
    (fun x => StoreImpl.lookup x symbolic_generalization_match)
    closed_environment symbolic_instance_branch_query
    symbolic_instance_branch_premise symbolic_generalization_open_conclusion
    [(1, 0)] [] = RF.DAtom 1 (Cst 0).
Proof.
  unfold symbolic_generalization_match. vm_compute.
  rewrite !StoreImpl.lookup_set_eq. split; reflexivity.
Qed.

Print Assumptions symbolic_constant_equation_mgu.
Print Assumptions symbolic_instance_branch_prepare.
Print Assumptions symbolic_instance_branch_derived.

(** Символический запрос действительно может выбрать специализирующую
    ветвь и вернуть указанную оценку на всей подготовленной границе [2].
    Это не произвольная подстановка, добавленная после вывода. *)
Example symbolic_instance_branch_symbolic_query :
  symbolic_uniform_plus 2 0 [] Empty_set closed_environment
    symbolic_instance_branch_query symbolic_identity
    symbolic_fresh_interference 2 0 symbolic_fresh_interference.
Proof.
  unfold symbolic_instance_branch_query.
  eapply SUP_or_l.
  - unfold symbolic_plus_goal_wf. split; [constructor|].
    split; [intros []|]. split.
    + simpl. repeat split; try exact I; try lia;
        try (unfold ids_below; simpl; intros i [<-|[]]; lia).
    + apply symbolic_identity_canonical_shape.
  - eapply SUP_eq with (beta := symbolic_identity).
    + unfold symbolic_plus_goal_wf. split; [constructor|].
      split; [intros []|]. split.
      * simpl. repeat split; try exact I; try lia;
          try (unfold ids_below; simpl; intros i [<-|[]]; lia).
      * apply symbolic_identity_canonical_shape.
    + exact symbolic_constant_equation_mgu.
    + apply symbolic_fresh_interference_scoped.
    + apply scoped_identity.
    + intros x _. apply subst_logical_identity.
Qed.

(** Подготовленное пустое состояние с границей после одного выделения. *)
Definition symbolic_instance_branch_prepared_state : state :=
  {| store := StoreImpl.empty; next_id := 2 |}.

(** Вторая ветвь имеет настоящий фактический ответ без связывания старого
    имени; он представляет символическую специализацию одним scoped
    остатком на всех идентификаторах ниже подготовленной границы. Здесь
    наблюдается шаг именно листа второй ветви, а не утверждается отдельно
    существование конкретного полного потока расписания. *)
Example symbolic_instance_branch_actual_true :
  RS.step (RS.RLeaf [] closed_environment 0 (@RF.GTrue Empty_set)
    symbolic_instance_branch_prepared_state)
    (RS.RAnswer symbolic_instance_branch_prepared_state) RS.RStop /\
  represents_below 2 symbolic_fresh_interference
    symbolic_instance_branch_prepared_state.
Proof.
  split; [apply RS.Step_true|].
  apply model_represents_itself.
  - apply symbolic_fresh_interference_scoped.
  - intros x t H. cbn [symbolic_instance_branch_prepared_state] in H.
    rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

Print Assumptions symbolic_instance_branch_symbolic_query.
Print Assumptions symbolic_instance_branch_actual_true.

(** Для конкретной пары производных найденного запроса всеобщая фактическая
    формула реализует специализированную символическую во всех
    лексических расширениях и при любых остаточных оценках. Покрытие
    доказано через обратные цепочки, а не через равенство формул.
    Это частный случай и не переносится здесь на произвольный [GRule]. *)
Theorem symbolic_instance_branch_actual_covers_symbolic :
  forall target residual base,
    clause_realizable_below
      (solution_closure target
        (Sound.translate_closure
          {| RF.closure_binders := Empty_set;
             RF.closure_clause := SG.symbolic_derived symbolic_fresh_interference
               (fun x => StoreImpl.lookup x symbolic_generalization_match)
               closed_environment symbolic_instance_branch_query
               symbolic_instance_branch_premise
               symbolic_generalization_open_conclusion [(1, 0)] [];
             RF.closure_env := closed_environment |}))
      (solution_closure residual
        (Sound.translate_closure
          {| RF.closure_binders := Empty_set;
             RF.closure_clause := SG.symbolic_derived symbolic_identity
               (fun x => StoreImpl.lookup x symbolic_generalization_match)
               closed_environment symbolic_instance_branch_query
               symbolic_instance_branch_premise
               symbolic_generalization_open_conclusion [(1, 0)] [];
             RF.closure_env := closed_environment |}) :: base).
Proof.
  intros target residual base.
  destruct symbolic_instance_branch_derived as [General Specific].
  cbn [Sound.translate_closure]. rewrite Specific, General.
  cbn [RT.translate_clause solution_closure solution_clause solution_term].
  apply symbolic_generalization_forall_covers_fact.
Qed.

Print Assumptions symbolic_instance_branch_actual_covers_symbolic.








Print Assumptions symbolic_instance_support_flat_map.
Print Assumptions symbolic_support_exclusion_propagates.
Print Assumptions symbolic_generalized_image_origin.
Print Assumptions symbolic_generalized_term_image_origin.

(** Нельзя без дополнительного рассуждения заменить в предыдущей теореме
    образ готового захвата на пересчитанный захват
    [images captured \ vs] с неизменным [vs]. Здесь исходное имя
    [(0,0)] захвачено, но его образ [(1,0)] вычитается из пересчитанного
    захвата и потому появляется в общем списке.

    Подстановка scoped и канонична, а факторизация через тождественную
    оценку выполняется на всей границе [2]. Пример касается алгебры
    поддержек: он не предъявляет символический вывод конкретного запроса
    и не является контрпримером полному lifting. *)
Example symbolic_fixed_vs_capture_origin_failure :
  symbolic_canonical_shape 2 symbolic_cross_boundary /\
  SI.symbolic_factor 2 symbolic_cross_boundary symbolic_identity
    symbolic_cross_boundary /\
  ~ In (0, 0)
      (RD.list_minus
        (RD.list_minus [(0, 0)] [])
        (RD.list_minus [(0, 0)] [(1, 0)])) /\
  In (1, 0)
    (RD.list_minus
      (RD.list_minus
        (flat_map (fun x => term_logical_support (symbolic_cross_boundary x))
          [(0, 0)]) [])
      (RD.list_minus
        (flat_map (fun x => term_logical_support (symbolic_cross_boundary x))
          [(0, 0)]) [(1, 0)])).
Proof.
  split; [apply symbolic_cross_boundary_canonical_two|]. split.
  - intros x _. reflexivity.
  - vm_compute. intuition.
Qed.

Print Assumptions symbolic_fixed_vs_capture_origin_failure.

(** Полная цель правила, в запросе и посылке которой нет свободных имён.
    Единственное выделенное имя используется в заключении, но не в запросе. *)
Definition symbolic_nonlocal_rule : RF.goal Empty_set :=
  RF.GRule (RF.GEq (Cst 0) (Cst 0)) 1
    (RF.GEq (Cst 0) (Cst 0)) (RF.DAtom 1 (BVar None)) RF.GTrue.

(** Текущее суждение допускает не просто отдельный нелокальный MGU, но
    полный вывод [SUP_rule], чей фактический символический подвывод запроса
    переименовывает только что выделенное, отсутствующее в запросе имя.
    Входная цель корректна при нулевой границе, подготовка вычислена точно,
    а продолжение проверено с конкретной пересчитанной производной.

    Поэтому неподвижность неиспользованного выделенного имени не является
    инвариантом существующего [symbolic_uniform_plus]. Это не опровержение
    его fair lifting: данный пример не утверждает отсутствия фактического
    ответа и не доказывает [matching_well_formed] для всего поиска. *)
Theorem symbolic_nonlocal_full_rule_derivation :
  symbolic_uniform_plus 0 0 [] Empty_set closed_environment
    symbolic_nonlocal_rule symbolic_identity symbolic_cross_boundary
    2 0 symbolic_cross_boundary /\
  symbolic_cross_boundary (0, 0) = LVar (1, 0) /\
  ~ In (0, 0)
      (SG.symbolic_goal_support symbolic_identity closed_environment
        (@RF.GEq Empty_set (Cst 0) (Cst 0))).
Proof.
  split.
  - unfold symbolic_nonlocal_rule.
    eapply SUP_rule with
      (vs := [(0, 0)])
      (a' := RF.GEq (Cst 0) (Cst 0))
      (d' := RF.DAtom 1 (LVar (0, 0)))
      (matching := StoreImpl.empty)
      (mid := 2) (answer := symbolic_cross_boundary)
      (beta := symbolic_identity).
    + unfold symbolic_plus_goal_wf. split; [constructor|].
      split; [intros []|]. split; [simpl; auto|].
      apply symbolic_identity_canonical_shape.
    + exact symbolic_fixed_fresh_prepare.
    + exact (proj2 symbolic_fixed_fresh_query_two_answers).
    + apply symbolic_cross_boundary_scoped.
    + apply scoped_identity.
    + intros x X. simpl in X. lia.
    + destruct symbolic_fixed_fresh_derived_binding_differs as [_ Derived].
      rewrite Derived.
      eapply SUP_true with (beta := symbolic_identity).
      * unfold symbolic_plus_goal_wf. split.
        -- constructor; [|constructor].
           cbn. split; [intros []|].
           simpl. unfold ids_below. simpl.
           split; lia.
        -- split; [intros []|]. split; [exact I|].
           apply symbolic_cross_boundary_canonical_two.
      * apply symbolic_cross_boundary_scoped.
      * apply scoped_identity.
      * intros x _. apply subst_logical_identity.
  - split.
    + reflexivity.
    + simpl. tauto.
Qed.

Print Assumptions symbolic_nonlocal_full_rule_derivation.


Print Assumptions symbolic_actual_pair_mgu_allocated_frame.


Print Assumptions symbolic_select_actual_local_mgu.


Print Assumptions symbolic_framed_mgu_select_from_store.






(** Каноническая оценка, которая на каждом уровне связывает идентификатор
    ноль с одной и той же константой, а остальные имена оставляет прежними.
    Её область изменений бесконечна, хотя все идентификаторы изменений
    меньше единицы. *)
Definition symbolic_infinite_levels (x : variable) : runtime_term :=
  if Nat.eq_dec (fst x) 0 then Cst 0 else LVar x.

(** Бесконечность множества уровней совместима со всеми четырьмя пунктами
    [symbolic_canonical_shape], включая scoped-правильность и
    идемпотентность. *)
Lemma symbolic_infinite_levels_canonical :
  symbolic_canonical_shape 1 symbolic_infinite_levels.
Proof.
  unfold symbolic_canonical_shape. split.
  - intros x. unfold symbolic_infinite_levels.
    destruct (Nat.eq_dec (fst x) 0); simpl; lia.
  - split.
    + intros x X. unfold symbolic_infinite_levels.
      destruct (Nat.eq_dec (fst x) 0); unfold ids_below; simpl.
      * intros i [].
      * intros i [<-|[]]. exact X.
    + split.
      * intros x X. unfold symbolic_infinite_levels.
        destruct (Nat.eq_dec (fst x) 0); [lia|reflexivity].
      * intros x. unfold symbolic_infinite_levels.
        destruct (Nat.eq_dec (fst x) 0); simpl.
        -- reflexivity.
        -- destruct (Nat.eq_dec (fst x) 0); [contradiction|reflexivity].
Qed.

(** Ни один конечный список не содержит все изменённые имена оценки:
    выбираем уровень строго выше уровней списка и проверяем [(0,level)]. *)
Theorem symbolic_infinite_levels_not_finitely_changed :
  ~ symbolic_finitely_changed symbolic_infinite_levels.
Proof.
  intros [keys Fixed].
  destruct (symbolic_finite_names_level_bound keys) as [bound Bound].
  assert (NotIn : ~ In (0, bound) keys).
  { intro H. specialize (Bound (0, bound) H). simpl in Bound. lia. }
  specialize (Fixed (0, bound) NotIn).
  unfold symbolic_infinite_levels in Fixed. simpl in Fixed.
  destruct (Nat.eq_dec 0 0); [discriminate|contradiction].
Qed.

(** Даже совпадение только ниже границы [1], но на *всех* её уровнях,
    невозможно для канонической оценки любого конечного нормализуемого
    store. Следовательно, выбор через конкретный store из предыдущего
    раздела не покрывает все допустимые входы нынешнего суждения.

    Это не препятствует конечной реификации наблюдаемых термов с отдельным
    символическим продолжением на остальных именах; такое продолжение и
    его полная MGU-факторизация здесь ещё не построены. *)
Theorem symbolic_infinite_levels_not_store_representable :
  forall st (S : store_normalizes st),
    ~ same_below 1 symbolic_infinite_levels (normal_substitution st S).
Proof.
  intros st S Same.
  destruct (symbolic_finite_names_level_bound (StoreImpl.keys st))
    as [bound Bound].
  assert (NotIn : ~ In (0, bound) (StoreImpl.keys st)).
  { intro H. specialize (Bound (0, bound) H). simpl in Bound. lia. }
  assert (Lookup : StoreImpl.lookup (0, bound) st = None).
  { destruct (StoreImpl.lookup (0, bound) st) as [t|] eqn:L; [|reflexivity].
    exfalso. apply NotIn. apply StoreImpl.keys_spec. now exists t. }
  assert (Normal : normal_substitution st S (0, bound) = LVar (0, bound)).
  { eapply normal_substitution_free; [intro x; apply normal_substitution_correct|].
    exact Lookup. }
  specialize (Same (0, bound) ltac:(simpl; lia)).
  rewrite Normal in Same. unfold symbolic_infinite_levels in Same.
  simpl in Same. destruct (Nat.eq_dec 0 0); [discriminate|contradiction].
Qed.

Print Assumptions symbolic_normal_store_finitely_changed.
Print Assumptions symbolic_infinite_levels_canonical.
Print Assumptions symbolic_infinite_levels_not_finitely_changed.
Print Assumptions symbolic_infinite_levels_not_store_representable.


Print Assumptions symbolic_reflexive_framed_mgu_direct.


Print Assumptions symbolic_compose_idempotent_if_alpha_stable.
Print Assumptions symbolic_evaluated_mgu_compose.

(** Одна конечная подстановка связывает имя [(1,0)] с именем [(0,0)].
    Она используется только для проверки алгебры композиции, не
    объявляется результатом унификации уже оценённых термов. *)
Definition symbolic_reverse_alias (x : variable) : runtime_term :=
  if variable_eq_dec x (1, 0) then LVar (0, 0) else LVar x.

(** Обратный alias сам по себе удовлетворяет полной канонической форме. *)
Lemma symbolic_reverse_alias_canonical :
  symbolic_canonical_shape 2 symbolic_reverse_alias.
Proof.
  unfold symbolic_canonical_shape. split.
  - intros x. unfold symbolic_reverse_alias.
    destruct (variable_eq_dec x (1, 0)) as [E|E].
    + subst x. simpl. lia.
    + simpl. lia.
  - split.
    + intros x X. unfold symbolic_reverse_alias.
      destruct (variable_eq_dec x (1, 0)); unfold ids_below; simpl.
      * intros i [<-|[]]. lia.
      * intros i [<-|[]]. exact X.
    + split.
      * intros x X. unfold symbolic_reverse_alias.
        destruct (variable_eq_dec x (1, 0)) as [E|E].
        -- subst x. simpl in X. lia.
        -- reflexivity.
      * intros x. unfold symbolic_reverse_alias.
        destruct (variable_eq_dec x (1, 0)) as [E|E]; simpl.
        -- destruct (variable_eq_dec (0, 0) (1, 0)); [discriminate|reflexivity].
        -- destruct (variable_eq_dec x (1, 0)); [contradiction|reflexivity].
Qed.

(** Две произвольные канонические оценки не обязаны иметь идемпотентную
    композицию: первая связывает [(0,0)] с константой, вторая переводит
    [(1,0)] в [(0,0)]. При повторном применении композиции её результат
    меняется с переменной на константу.

    Это препятствие для слишком общей алгебраической леммы, но не
    контрпример предложенной конструкции на *уже оценённых* уравнениях:
    здесь не утверждается, что второй представитель получен её унификатором. *)
Example symbolic_canonical_composition_not_always_idempotent :
  symbolic_canonical_shape 2 symbolic_fresh_interference /\
  symbolic_canonical_shape 2 symbolic_reverse_alias /\
  let composed := fun x =>
    subst_logical symbolic_reverse_alias (symbolic_fresh_interference x) in
  subst_logical composed (composed (1, 0)) <> composed (1, 0).
Proof.
  split.
  - exact (proj1 (proj2 symbolic_constant_equation_mgu)).
  - split; [apply symbolic_reverse_alias_canonical|].
    cbn zeta. unfold symbolic_reverse_alias, symbolic_fresh_interference.
    vm_compute. discriminate.
Qed.

Print Assumptions symbolic_reverse_alias_canonical.
Print Assumptions symbolic_canonical_composition_not_always_idempotent.





Print Assumptions symbolic_gamma_preserves_alpha_normal.
Print Assumptions symbolic_compose_idempotent_from_fixed_images.

(** Выход конкретной унификации двух свободных переменных разных уровней.
    Понижение создаёт свежее имя [(2,0)] и связывает с ним оба старых. *)
Definition symbolic_lowering_fresh_example_out : state :=
  put (0, 0) (LVar (2, 0))
    (put (1, 1) (LVar (2, 0))
      (snd (fresh 0 symbolic_instance_branch_prepared_state))).

(** Это настоящий вывод алгоритма унификации из пустого store, а не
    произвольный декларативный MGU. Обе стороны находятся ниже входной
    границы [2] и нормальны относительно тождественной входной оценки. *)
Lemma symbolic_lowering_fresh_example_unifies :
  unify [(LVar (0, 0), LVar (1, 1))]
    symbolic_instance_branch_prepared_state
    (Some symbolic_lowering_fresh_example_out).
Proof.
  split.
  - apply store_normalizes_normal_work. exact empty_store_normalizes.
  - eapply Unify_walk with (a' := LVar (0, 0)) (b' := LVar (1, 1)).
    + apply Walk_free. apply StoreImpl.lookup_empty.
    + apply Walk_free. apply StoreImpl.lookup_empty.
    + unfold symbolic_lowering_fresh_example_out.
      eapply Unify_left_success with
        (u := LVar (2, 0))
        (s' := put (1, 1) (LVar (2, 0))
          (snd (fresh 0 symbolic_instance_branch_prepared_state))).
      * discriminate.
      * eapply Lower_walk.
        -- apply Walk_free. apply StoreImpl.lookup_empty.
        -- change (lower_head (0, 0) (LVar (1, 1))
            symbolic_instance_branch_prepared_state
            (Some (LVar (2, 0),
              put (1, 1) (LVar (2, 0))
                (snd (fresh 0 symbolic_instance_branch_prepared_state))))).
           apply Lower_younger; [discriminate|simpl; lia].
      * apply Unify_done.
Qed.

(** Полученная нормальная подстановка действительно содержит свежее имя
    [(2,0)] в образе исходного имени: его не было ни в одной исходной
    стороне. Поэтому буквальная оценка поддержки «только исходные имена»
    ложна даже для фактического унификатора пустого store.

    Свежее имя лежит вне исходной границы, и потому каждая каноническая
    входная оценка при этой границе фиксирует его на всех уровнях. Этот
    пример не опровергает сохранение alpha-нормальности с учётом свежих
    имён; напротив, показывает необходимую поправку к её инварианту. *)
Theorem symbolic_lowering_introduces_fresh_support :
  exists S : store_normalizes (store symbolic_lowering_fresh_example_out),
    normal_substitution (store symbolic_lowering_fresh_example_out) S
      (0, 0) = LVar (2, 0) /\
    ~ In (2, 0)
      (term_logical_support (LVar (0, 0) : runtime_term) ++
       term_logical_support (LVar (1, 1) : runtime_term)) /\
    (forall alpha, symbolic_canonical_shape 2 alpha ->
      alpha (2, 0) = LVar (2, 0)).
Proof.
  assert (Fresh : fresh_state symbolic_instance_branch_prepared_state).
  { unfold fresh_state, store_below, symbolic_instance_branch_prepared_state.
    simpl. intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate. }
  assert (Bounds : equations_below 2 [(LVar (0, 0), LVar (1, 1))]).
  { constructor; [|constructor]. simpl. split;
      unfold ids_below; simpl; intros i [<-|[]]; lia. }
  destruct (unify_preserves_store_normalization
    [(LVar (0, 0), LVar (1, 1))]
    symbolic_instance_branch_prepared_state symbolic_lowering_fresh_example_out
    symbolic_lowering_fresh_example_unifies Fresh Bounds empty_store_normalizes)
    as [_ [_ [S _]]].
  exists S. split.
  - eapply normal_deterministic.
    + apply normal_substitution_correct.
    + apply Normal_variable.
      eapply Walk_bound with (t := LVar (2, 0)).
      * unfold symbolic_lowering_fresh_example_out, put. simpl.
        apply StoreImpl.lookup_set_eq.
      * apply Walk_free.
        unfold symbolic_lowering_fresh_example_out, put, fresh,
          symbolic_instance_branch_prepared_state. simpl.
        rewrite !StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty.
  - split.
    + simpl. intros [E|[E|[]]]; discriminate.
    + intros alpha [_ [_ [Fixed _]]]. apply Fixed. simpl. lia.
Qed.

Print Assumptions symbolic_lowering_fresh_example_unifies.
Print Assumptions symbolic_lowering_introduces_fresh_support.



Print Assumptions symbolic_evaluated_term_live_fixed.




Print Assumptions symbolic_term_fixed_by_live_names.
Print Assumptions symbolic_evaluated_unifier_preserves_alpha_normal.





Print Assumptions symbolic_instance_ids_below_transfer.
Print Assumptions symbolic_evaluated_actual_compose_canonical.



Print Assumptions symbolic_select_store_free_framed_mgu.




(** Локальный выбор MGU строит настоящий конструктор [SUP_eq] с заданной
    целевой оценкой и сильным frame. Успех вычисления правила или
    [matching_well_formed] не предполагается: единственное семантическое
    условие выбора — предъявленная scoped-модель данного равенства,
    поглощающая входную оценку.

    Frame выделен в выводе отдельно от существующего суждения: сохранение
    такого сертификата через остальные конструкторы ещё требуется доказать. *)
Theorem symbolic_plus_equality_framed_choice :
  forall B old level ctx (env : environment B) a b initial target protected,
    symbolic_plus_goal_wf old level ctx env (RF.GEq a b) initial ->
    Terms.variable_ids_below protected old ->
    (forall v, In v protected -> initial v = LVar v) ->
    Terms.rt_absent protected
      (subst_logical initial (apply_bound_env env a)) ->
    Terms.rt_absent protected
      (subst_logical initial (apply_bound_env env b)) ->
    scoped_instance target -> Terms.instance_absorbs target initial ->
    subst_logical target (apply_bound_env env a) = subst_logical target (apply_bound_env env b) ->
    exists new out,
      symbolic_uniform_plus old level ctx B env (RF.GEq a b) initial target
        new level out /\
      (forall v, In v protected -> out v = LVar v) /\
      symbolic_frame_extension protected initial out.
Proof.
  intros B old level ctx env a b initial target protected W Below Fixed
    FA FB Scope Abs Eq.
  destruct W as [CW [EW [[AW BW] Canon]]].
  assert (AB : ids_below old (apply_bound_env env a)).
  { exact (proj1 (instantiate_wf a env old level (apply_bound_env env a)
      AW EW eq_refl)). }
  assert (BB : ids_below old (apply_bound_env env b)).
  { exact (proj1 (instantiate_wf b env old level (apply_bound_env env b)
      BW EW eq_refl)). }
  destruct (symbolic_select_store_free_framed_mgu old initial
    (apply_bound_env env a) (apply_bound_env env b) protected target
    Canon AB BB Below Fixed FA FB Scope Abs Eq)
    as [new [out [residual [[MGU Frame] [RScope [RAbs [Factor Preserves]]]]]]].
  exists new, out. split.
  - eapply SUP_eq with (beta := residual).
    + unfold symbolic_plus_goal_wf. split; [exact CW|].
      split; [exact EW|]. split; [split; assumption|exact Canon].
    + exact MGU.
    + exact Scope.
    + exact RScope.
    + exact Factor.
  - split; assumption.
Qed.

Print Assumptions symbolic_frame_extension_trans.
Print Assumptions symbolic_plus_equality_framed_choice.

(** Тот же локальный выбор для атомарной программной формулы: головной
    терм раскрывается в её лексическом окружении, а цель обратной цепочки
    уже является runtime-термом. [SBP_fact] получает исходную целевую
    оценку и тот же сильный frame. *)
Theorem symbolic_back_fact_framed_choice :
  forall B old level ctx (env : environment B) p h t initial target protected,
    symbolic_plus_back_wf old level ctx env (RF.DAtom p h) t initial ->
    Terms.variable_ids_below protected old ->
    (forall v, In v protected -> initial v = LVar v) ->
    Terms.rt_absent protected
      (subst_logical initial (apply_bound_env env h)) ->
    Terms.rt_absent protected (subst_logical initial t) ->
    scoped_instance target -> Terms.instance_absorbs target initial ->
    subst_logical target (apply_bound_env env h) = subst_logical target t ->
    exists new out,
      symbolic_back_plus old level ctx B env (RF.DAtom p h) p t initial target
        new level out /\
      (forall v, In v protected -> out v = LVar v) /\
      symbolic_frame_extension protected initial out.
Proof.
  intros B old level ctx env p h t initial target protected W Below Fixed
    FH FT Scope Abs Eq.
  destruct W as [CW [EW [HW [TW Canon]]]].
  assert (HB : ids_below old (apply_bound_env env h)).
  { exact (proj1 (instantiate_wf h env old level (apply_bound_env env h)
      HW EW eq_refl)). }
  destruct (symbolic_select_store_free_framed_mgu old initial
    (apply_bound_env env h) t protected target
    Canon HB (proj1 TW) Below Fixed FH FT Scope Abs Eq)
    as [new [out [residual [[MGU Frame] [RScope [RAbs [Factor Preserves]]]]]]].
  exists new, out. split.
  - eapply SBP_fact with (beta := residual).
    + unfold symbolic_plus_back_wf.
      split; [exact CW|]. split; [exact EW|]. split; [exact HW|].
      split; [exact TW|exact Canon].
    + exact MGU.
    + exact Scope.
    + exact RScope.
    + exact Factor.
  - split; assumption.
Qed.

Print Assumptions symbolic_back_fact_framed_choice.



(** Структурный шаг [GRule] для сильного frame. Если уже построены
    конкретные подвыводы запроса и продолжения и оба несут один и тот же
    внешний frame, то их последовательная композиция даёт полный
    [SUP_rule] с тем же frame и той же пользовательской целью.

    Это ровно условный индукционный шаг, не теорема существования
    подвыводов: в частности, он не доказывает сохранение внешнего frame
    через построение вложенной производной и не предполагает её равенства
    другой производной. [matching_well_formed] не изменяется. *)
Theorem symbolic_rule_framed_structural_step :
  forall old level ctx B (env : environment B) q count
    (a : RF.goal (RF.binders count B)) (d : RF.clause (RF.binders count B))
    k initial target vs a' d' matching mid answer beta new out protected,
    symbolic_plus_goal_wf old level ctx env (RF.GRule q count a d k) initial ->
    RulePreparationSymbolic.symbolic_prepare old level initial env q count a d =
      Some (vs, a', d', matching) ->
    symbolic_uniform_plus (old + count) level ctx B env q initial answer
      mid level answer ->
    scoped_instance target -> scoped_instance beta ->
    SI.symbolic_factor old target answer beta ->
    symbolic_uniform_plus mid level
      ({| RF.closure_binders := B;
          RF.closure_clause := SG.symbolic_derived answer
            (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
          RF.closure_env := env |} :: ctx)
      B env k answer target new level out ->
    symbolic_frame_extension protected initial answer ->
    symbolic_frame_extension protected answer out ->
    (forall v, In v protected -> out v = LVar v) ->
    symbolic_uniform_plus old level ctx B env (RF.GRule q count a d k)
      initial target new level out /\
    (forall v, In v protected -> out v = LVar v) /\
    symbolic_frame_extension protected initial out.
Proof.
  intros old level ctx B env q count a d k initial target vs a' d' matching
    mid answer beta new out protected W Prep Query Scope Beta Factor
    Continuation QueryFrame ContinuationFrame Fixed.
  split.
  - eapply SUP_rule; eauto.
  - split; [exact Fixed|].
    eapply symbolic_frame_extension_trans; eauto.
Qed.

(** В экзистенциальном шаге входная оценка тела остаётся прежней. Поэтому
    frame конкретного подвывода тела без изменения переносится на полный
    [SUP_exists]; отдельное целевое продолжение и его свидетель передаются
    точно по исходному конструктору. *)
Theorem symbolic_exists_framed_structural_step :
  forall old level ctx B (env : environment B) g initial target target'
    witness new out protected,
    symbolic_plus_goal_wf old level ctx env (RF.GExists g) initial ->
    runtime_term_wf old level witness -> scoped_instance target' ->
    same_below old target target' -> target' (old, level) = witness ->
    symbolic_uniform_plus (S old) level ctx (option B)
      (extend_environment (LVar (old, level)) env) g initial target'
      new level out ->
    (forall v, In v protected -> out v = LVar v) ->
    symbolic_frame_extension protected initial out ->
    symbolic_uniform_plus old level ctx B env (RF.GExists g) initial target
      new level out /\
    (forall v, In v protected -> out v = LVar v) /\
    symbolic_frame_extension protected initial out.
Proof.
  intros. split; [eapply SUP_exists; eauto|]. split; assumption.
Qed.

Print Assumptions symbolic_framed_nested_allocation.
Print Assumptions symbolic_rule_framed_structural_step.
Print Assumptions symbolic_exists_framed_structural_step.





Print Assumptions symbolic_frame_extension_preserves_clean_images.
Print Assumptions symbolic_derived_strong_frame_fresh.



Print Assumptions symbolic_derived_prepared_store_frame_fresh.





Print Assumptions symbolic_prepare_outer_frame_fresh.
Print Assumptions symbolic_derived_store_free_prepared_frame_fresh.





Print Assumptions symbolic_closed_query_strong_frame_fresh.
Print Assumptions symbolic_derived_source_frame_fresh.



Print Assumptions symbolic_derived_strong_frame_after_answer.

(** Ослабление защитного списка: если сильный frame сохраняет все имена
    объединения, то он сохраняет и любую его часть, при условии отдельной
    чистоты входных термов относительно полного списка. Поэтому для
    произвольного сильного frame такое ослабление не является немедленным:
    ниже индукция использует отдельный внешний сертификат запроса. *)


(** * Явные framed-сертификаты для полного символического синтаксиса

    Каждая вершина хранит исходный вывод plus той же секвенции: это
    обеспечивает прямое стирание сертификата без изменения старого
    суждения. Дочерние сертификаты показывают выбранную структуру frame;
    сами по себе эти определения не устанавливают существование
    сертификата для произвольного старого или чистого вывода.

    В правиле запрос несёт [protected ++ vs] и дополнительно отдельный
    внешний frame: первый обеспечивает неподвижность вновь выделенных
    имён, второй сохраняет отсутствие внешних имён в произвольных термах
    даже когда входной терм содержит [vs]. Продолжение несёт только
    внешний frame. *)
Inductive framed_uniform_plus :
    list variable -> nat -> nat -> RF.context -> forall B,
    environment B -> RF.goal B -> (variable -> runtime_term) ->
    (variable -> runtime_term) -> nat -> nat -> (variable -> runtime_term) -> Prop :=
(** Истина не меняет оценку и фиксирует защищённые имена. *)
| FUP_true : forall protected old level ctx B (env : environment B) initial target,
    symbolic_uniform_plus old level ctx B env RF.GTrue initial target
      old level initial ->
    (forall v, In v protected -> initial v = LVar v) ->
    framed_uniform_plus protected old level ctx B env RF.GTrue initial target
      old level initial
(** Равенство использует локальный MGU с сильным frame. *)
| FUP_eq : forall protected old level ctx B (env : environment B) a b initial target new out,
    symbolic_uniform_plus old level ctx B env (RF.GEq a b) initial target
      new level out ->
    symbolic_strong_framed_mgu old new initial (apply_bound_env env a)
      (apply_bound_env env b) protected out ->
    framed_uniform_plus protected old level ctx B env (RF.GEq a b)
      initial target new level out
(** Конъюнкция передаёт выход и frame между обоими подвыводами. *)
| FUP_and : forall protected old level ctx B (env : environment B) a b initial target
    mid middle new out,
    symbolic_uniform_plus old level ctx B env (RF.GAnd a b) initial target
      new level out ->
    framed_uniform_plus protected old level ctx B env a initial middle
      mid level middle ->
    framed_uniform_plus protected mid level ctx B env b middle target
      new level out ->
    framed_uniform_plus protected old level ctx B env (RF.GAnd a b)
      initial target new level out
(** Левая ветвь сохраняет тот же frame. *)
| FUP_or_l : forall protected old level ctx B (env : environment B) a b initial target new out,
    symbolic_uniform_plus old level ctx B env (RF.GOr a b) initial target
      new level out ->
    framed_uniform_plus protected old level ctx B env a initial target new level out ->
    framed_uniform_plus protected old level ctx B env (RF.GOr a b)
      initial target new level out
(** Правая ветвь сохраняет тот же frame. *)
| FUP_or_r : forall protected old level ctx B (env : environment B) a b initial target new out,
    symbolic_uniform_plus old level ctx B env (RF.GOr a b) initial target
      new level out ->
    framed_uniform_plus protected old level ctx B env b initial target new level out ->
    framed_uniform_plus protected old level ctx B env (RF.GOr a b)
      initial target new level out
(** Экзистенциальный свидетель и целевое продолжение сохраняются явно. *)
| FUP_exists : forall protected old level ctx B (env : environment B) g initial target
    target' witness new out,
    symbolic_uniform_plus old level ctx B env (RF.GExists g) initial target
      new level out ->
    runtime_term_wf old level witness -> scoped_instance target' ->
    same_below old target target' -> target' (old, level) = witness ->
    framed_uniform_plus protected (S old) level ctx (option B)
      (extend_environment (LVar (old, level)) env) g initial target'
      new level out ->
    framed_uniform_plus protected old level ctx B env (RF.GExists g)
      initial target new level out
(** Eigen-переменная повышает уровень тела и восстанавливает внешний. *)
| FUP_forall : forall protected old level ctx B (env : environment B) g initial target new out,
    symbolic_uniform_plus old level ctx B env (RF.GForall g) initial target
      new level out ->
    framed_uniform_plus protected (S old) (S level) ctx (option B)
      (extend_environment (EVar (old, S level)) env) g initial target
      new (S level) out ->
    framed_uniform_plus protected old level ctx B env (RF.GForall g)
      initial target new level out
(** Импликация добавляет исходное лексическое замыкание. *)
| FUP_implies : forall protected old level ctx B (env : environment B) d g initial target new out,
    symbolic_uniform_plus old level ctx B env (RF.GImplies d g) initial target
      new level out ->
    framed_uniform_plus protected old level
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: ctx)
      B env g initial target new level out ->
    framed_uniform_plus protected old level ctx B env (RF.GImplies d g)
      initial target new level out
(** Атом передаёт frame в обратную цепочку выбранного замыкания. *)
| FUP_atom : forall protected old level ctx B (env : environment B) p t c initial target new out,
    symbolic_uniform_plus old level ctx B env (RF.GAtom p t) initial target
      new level out ->
    In c ctx ->
    framed_back_plus protected old level ctx (RF.closure_binders c)
      (RF.closure_env c) (RF.closure_clause c) p (apply_bound_env env t)
      initial target new level out ->
    framed_uniform_plus protected old level ctx B env (RF.GAtom p t)
      initial target new level out
(** Правило защищает новый телескоп при запросе, затем возвращается к
    внешнему frame. Внешний frame запроса хранится отдельно от объединения. *)
| FUP_rule : forall protected old level ctx B (env : environment B) q count
    (a : RF.goal (RF.binders count B)) (d : RF.clause (RF.binders count B))
    k initial target vs a' d' matching mid answer new out,
    symbolic_uniform_plus old level ctx B env (RF.GRule q count a d k)
      initial target new level out ->
    RulePreparationSymbolic.symbolic_prepare old level initial env q count a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus (protected ++ vs) (old + count) level ctx B env q
      initial answer mid level answer ->
    symbolic_frame_extension protected initial answer ->
    framed_uniform_plus protected mid level
      ({| RF.closure_binders := B;
          RF.closure_clause := SG.symbolic_derived answer
            (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
          RF.closure_env := env |} :: ctx)
      B env k answer target new level out ->
    framed_uniform_plus protected old level ctx B env (RF.GRule q count a d k)
      initial target new level out
with framed_back_plus :
    list variable -> nat -> nat -> RF.context -> forall B, environment B -> RF.clause B ->
    nat -> runtime_term -> (variable -> runtime_term) ->
    (variable -> runtime_term) -> nat -> nat -> (variable -> runtime_term) -> Prop :=
(** Факт использует локальный MGU с сильным frame. *)
| FBP_fact : forall protected old level ctx B (env : environment B) p h t initial target new out,
    symbolic_back_plus old level ctx B env (RF.DAtom p h) p t initial target
      new level out ->
    symbolic_strong_framed_mgu old new initial (apply_bound_env env h) t protected out ->
    framed_back_plus protected old level ctx B env (RF.DAtom p h) p t
      initial target new level out
(** Программное правило компонуeт локальный MGU головы и frame тела. *)
| FBP_rule : forall protected old level ctx B (env : environment B) g p h t initial target
    mid middle new out,
    symbolic_back_plus old level ctx B env (RF.DImplies g p h) p t initial target
      new level out ->
    symbolic_strong_framed_mgu old mid initial (apply_bound_env env h) t
      protected middle ->
    framed_uniform_plus protected mid level ctx B env g middle target new level out ->
    framed_back_plus protected old level ctx B env (RF.DImplies g p h) p t
      initial target new level out
(** Левая программная компонента. *)
| FBP_and_l : forall protected old level ctx B (env : environment B) a b p t initial target new out,
    symbolic_back_plus old level ctx B env (RF.DAnd a b) p t initial target
      new level out ->
    framed_back_plus protected old level ctx B env a p t initial target new level out ->
    framed_back_plus protected old level ctx B env (RF.DAnd a b) p t
      initial target new level out
(** Правая программная компонента. *)
| FBP_and_r : forall protected old level ctx B (env : environment B) a b p t initial target new out,
    symbolic_back_plus old level ctx B env (RF.DAnd a b) p t initial target
      new level out ->
    framed_back_plus protected old level ctx B env b p t initial target new level out ->
    framed_back_plus protected old level ctx B env (RF.DAnd a b) p t
      initial target new level out
(** Программный квантор сохраняет точный свидетель целевого продолжения. *)
| FBP_forall : forall protected old level ctx B (env : environment B) d p t initial target
    target' witness new out,
    symbolic_back_plus old level ctx B env (RF.DForall d) p t initial target
      new level out ->
    runtime_term_wf old level witness -> scoped_instance target' ->
    same_below old target target' -> target' (old, level) = witness ->
    framed_back_plus protected (S old) level ctx (option B)
      (extend_environment (LVar (old, level)) env) d p t initial target'
      new level out ->
    framed_back_plus protected old level ctx B env (RF.DForall d) p t
      initial target new level out.

(** Взаимная схема для проверки обоих видов framed-сертификатов. *)
Scheme framed_uniform_plus_induction := Induction for framed_uniform_plus Sort Prop
with framed_back_plus_induction := Induction for framed_back_plus Sort Prop.
(** Объединённая схема, включая вложенный вызов запроса с расширенным frame. *)
Combined Scheme framed_plus_mutind from
  framed_uniform_plus_induction, framed_back_plus_induction.

(** Стирание frame сохраняет исходный точный вывод и целевую оценку.
    Никакое свойство исполнения или [matching_well_formed] не добавлено. *)
Theorem framed_plus_erasure :
  (forall protected old level ctx B env g initial target new outlevel out,
    framed_uniform_plus protected old level ctx B env g initial target new outlevel out ->
    symbolic_uniform_plus old level ctx B env g initial target new outlevel out) /\
  (forall protected old level ctx B env d p t initial target new outlevel out,
    framed_back_plus protected old level ctx B env d p t initial target new outlevel out ->
    symbolic_back_plus old level ctx B env d p t initial target new outlevel out).
Proof.
  apply framed_plus_mutind; intros; assumption.
Qed.

Print Assumptions framed_plus_erasure.

(** Всякий framed-сертификат прямого или обратного вывода фиксирует
    защищённые имена и сохраняет их отсутствие во всех термах. В случае
    правила используется именно отдельный внешний frame запроса, а не
    некорректное ослабление сильного frame для [protected ++ vs]. *)
Theorem framed_plus_strong_frame :
  (forall protected old level ctx B env g initial target new outlevel out,
    framed_uniform_plus protected old level ctx B env g initial target new outlevel out ->
    (forall v, In v protected -> out v = LVar v) /\
    symbolic_frame_extension protected initial out) /\
  (forall protected old level ctx B env d p t initial target new outlevel out,
    framed_back_plus protected old level ctx B env d p t initial target new outlevel out ->
    (forall v, In v protected -> out v = LVar v) /\
    symbolic_frame_extension protected initial out).
Proof.
  apply framed_plus_mutind; intros;
    unfold symbolic_strong_framed_mgu, symbolic_framed_pair_mgu in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    split; eauto 8 using symbolic_frame_extension_trans.
  intros t T. exact T.
Qed.

Print Assumptions framed_plus_strong_frame.

(** Выбор framed-равенства конструктивен из scoped-модели, канонического
    входа и явно заданного свежего frame. Никакой запуск поиска цели не
    предполагается. *)
Theorem framed_plus_equality_choice :
  forall protected B old level ctx (env : environment B) a b initial target,
    symbolic_plus_goal_wf old level ctx env (RF.GEq a b) initial ->
    Terms.variable_ids_below protected old ->
    (forall v, In v protected -> initial v = LVar v) ->
    Terms.rt_absent protected
      (subst_logical initial (apply_bound_env env a)) ->
    Terms.rt_absent protected
      (subst_logical initial (apply_bound_env env b)) ->
    scoped_instance target -> Terms.instance_absorbs target initial ->
    subst_logical target (apply_bound_env env a) = subst_logical target (apply_bound_env env b) ->
    exists new out,
      framed_uniform_plus protected old level ctx B env (RF.GEq a b)
        initial target new level out.
Proof.
  intros protected B old level ctx env a b initial target W Below Fixed
    FA FB Scope Abs Eq.
  destruct W as [CW [EW [[AW BW] Canon]]].
  assert (AB : ids_below old (apply_bound_env env a)).
  { exact (proj1 (instantiate_wf a env old level (apply_bound_env env a)
      AW EW eq_refl)). }
  assert (BB : ids_below old (apply_bound_env env b)).
  { exact (proj1 (instantiate_wf b env old level (apply_bound_env env b)
      BW EW eq_refl)). }
  destruct (symbolic_select_store_free_framed_mgu old initial
    (apply_bound_env env a) (apply_bound_env env b) protected target
    Canon AB BB Below Fixed FA FB Scope Abs Eq)
    as [new [out [residual [FM [RS [RA [Factor Frame]]]]]]].
  exists new, out. apply FUP_eq.
  - eapply SUP_eq with (beta := residual).
    + unfold symbolic_plus_goal_wf. split; [exact CW|].
      split; [exact EW|]. split; [split; assumption|exact Canon].
    + exact (proj1 FM).
    + exact Scope.
    + exact RS.
    + exact Factor.
  - split; assumption.
Qed.

(** Симметричный выбор framed-факта в обратной цепочке. *)
Theorem framed_back_fact_choice :
  forall protected B old level ctx (env : environment B) p h t initial target,
    symbolic_plus_back_wf old level ctx env (RF.DAtom p h) t initial ->
    Terms.variable_ids_below protected old ->
    (forall v, In v protected -> initial v = LVar v) ->
    Terms.rt_absent protected
      (subst_logical initial (apply_bound_env env h)) ->
    Terms.rt_absent protected (subst_logical initial t) ->
    scoped_instance target -> Terms.instance_absorbs target initial ->
    subst_logical target (apply_bound_env env h) = subst_logical target t ->
    exists new out,
      framed_back_plus protected old level ctx B env (RF.DAtom p h) p t
        initial target new level out.
Proof.
  intros protected B old level ctx env p h t initial target W Below Fixed
    FH FT Scope Abs Eq.
  destruct W as [CW [EW [HW [TW Canon]]]].
  assert (HB : ids_below old (apply_bound_env env h)).
  { exact (proj1 (instantiate_wf h env old level (apply_bound_env env h)
      HW EW eq_refl)). }
  destruct (symbolic_select_store_free_framed_mgu old initial
    (apply_bound_env env h) t protected target Canon HB (proj1 TW)
    Below Fixed FH FT Scope Abs Eq)
    as [new [out [residual [FM [RS [RA [Factor Frame]]]]]]].
  exists new, out. apply FBP_fact.
  - eapply SBP_fact with (beta := residual).
    + unfold symbolic_plus_back_wf. split; [exact CW|].
      split; [exact EW|]. split; [exact HW|]. split; assumption.
    + exact (proj1 FM).
    + exact Scope.
    + exact RS.
    + exact Factor.
  - split; assumption.
Qed.

(** Если запрос правила защищает объединение внешнего frame и своего
    телескопа, его выход фиксирует каждое имя этого телескопа. Это
    следствие взаимной индукции, а не предпосылка о фактическом поиске. *)
Corollary framed_query_fixes_allocated :
  forall protected vs old level ctx B (env : environment B) q initial answer
    mid outlevel,
    framed_uniform_plus (protected ++ vs) old level ctx B env q initial answer
      mid outlevel answer ->
    forall v, In v vs -> answer v = LVar v.
Proof.
  intros protected vs old level ctx B env q initial answer mid outlevel D v V.
  apply (proj1 (proj1 framed_plus_strong_frame _ _ _ _ _ _ _ _ _ _ _ _ D)).
  apply in_or_app. now right.
Qed.

Print Assumptions framed_plus_equality_choice.
Print Assumptions framed_back_fact_choice.
Print Assumptions framed_query_fixes_allocated.

(** Тождественная истина несёт произвольный конечный frame. *)
Lemma framed_plus_identity_true :
  forall protected B old level ctx (env : environment B),
    RF.context_wf old level ctx -> environment_wf old level env ->
    framed_uniform_plus protected old level ctx B env RF.GTrue
      symbolic_identity symbolic_identity old level symbolic_identity.
Proof.
  intros protected B old level ctx env CW EW. apply FUP_true.
  - now apply symbolic_plus_identity_true.
  - intros v _. reflexivity.
Qed.

(** Правило без новых имён с истинным запросом сохраняет произвольный
    frame и передаёт в продолжение именно вычисленную производную.
    Лемма является конкретным конструктором сертификата, не общей
    теоремой [pure -> framed]. *)
Lemma framed_plus_identity_rule :
  forall protected B old level ctx (env : environment B) (k : RF.goal B) new out,
    RF.context_wf old level ctx -> environment_wf old level env ->
    RF.goal_wf old level k ->
    framed_uniform_plus protected old level
      ({| RF.closure_binders := B;
          RF.closure_clause := RF.DAtom 0 (Cst 0);
          RF.closure_env := env |} :: ctx)
      B env k symbolic_identity symbolic_identity new level out ->
    framed_uniform_plus protected old level ctx B env
      (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) k)
      symbolic_identity symbolic_identity new level out.
Proof.
  intros protected B old level ctx env k new out CW EW KW Continue.
  eapply FUP_rule with
    (vs := []) (a' := RF.GTrue) (d' := RF.DAtom 0 (Cst 0))
    (matching := StoreImpl.empty) (mid := old) (answer := symbolic_identity).
  - apply symbolic_plus_identity_rule; try assumption.
    eapply (proj1 framed_plus_erasure); exact Continue.
  - apply symbolic_true_prepare.
  - rewrite app_nil_r. replace (old + 0) with old by lia.
    now apply framed_plus_identity_true.
  - intros t T. exact T.
  - rewrite symbolic_plus_true_derived. exact Continue.
Qed.

(** Два вложенных правила имеют framed-сертификат без предположения о
    фактическом исполнении и без дополнительного требования matching. *)
Example framed_plus_nested_rules :
  framed_uniform_plus [] 0 0 [] Empty_set closed_environment
    (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0))
      (RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue))
    symbolic_identity symbolic_identity 0 0 symbolic_identity.
Proof.
  assert (EW : environment_wf 0 0 closed_environment) by (intros []).
  assert (C0 : RF.context_wf 0 0 []) by constructor.
  assert (C1 : RF.context_wf 0 0
    [{| RF.closure_binders := Empty_set;
        RF.closure_clause := RF.DAtom 0 (Cst 0);
        RF.closure_env := closed_environment |}]).
  { apply symbolic_plus_const_context_wf; assumption. }
  assert (C2 : RF.context_wf 0 0
    [{| RF.closure_binders := Empty_set;
        RF.closure_clause := RF.DAtom 0 (Cst 0);
        RF.closure_env := closed_environment |};
     {| RF.closure_binders := Empty_set;
        RF.closure_clause := RF.DAtom 0 (Cst 0);
        RF.closure_env := closed_environment |}]).
  { apply symbolic_plus_const_context_wf; assumption. }
  eapply framed_plus_identity_rule; [exact C0|exact EW| |].
  - simpl. tauto.
  - eapply framed_plus_identity_rule; [exact C1|exact EW|exact I|].
    now apply framed_plus_identity_true.
Qed.

Print Assumptions framed_plus_identity_true.
Print Assumptions framed_plus_identity_rule.
Print Assumptions framed_plus_nested_rules.

(** Для конкретного framed-подвывода запроса и конкретного фактического
    ответа, представляющего его символическую оценку, один scoped остаток
    одновременно:

    - моделирует фактический store;
    - факторизует символический ответ через фактический на всей границе
      подготовленного запроса и на всех уровнях;
    - фиксирует каждый выделенный [vs].

    При этом и фактическая каноническая оценка, и символическая оценка
    фиксируют [vs], а сильный frame символического вывода сохраняет
    отсутствие [protected ++ vs] в любом терме, чистом на входе. Свежесть
    фактического store получается из достижения ответа запроса и включает
    вложенные правила. Оценки, matcher и производные не отождествляются.

    Это ещё не доказательство покрытия одной производной другой: остаток
    может специализировать остальные переменные и менять их поддержки. *)
Theorem framed_rule_query_actual_shared_frame :
  forall protected B ctx (env : environment B) level (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (Sin : store_normalizes (store s)) initial vs a' d' matching
    answer mid outlevel actual (Sactual : store_normalizes (store actual)) qt,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus (protected ++ vs)
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) qt ->
    in_stream (RS.RAnswer actual) qt ->
    represents_below (next_id (snd (RP.allocate_fresh level n s))) answer actual ->
    Store.store_absent vs (store actual) /\
    (forall v, In v vs -> answer v = LVar v) /\
    (forall v, In v vs ->
      normal_substitution (store actual) Sactual v = LVar v) /\
    symbolic_frame_extension (protected ++ vs) initial answer /\
    exists residual,
      scoped_instance residual /\ store_model residual (store actual) /\
      SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s))) answer
        (normal_substitution (store actual) Sactual) residual /\
      (forall v, In v vs -> residual v = LVar v).
Proof.
  intros protected B ctx env level q n a d k s Sin initial vs a' d' matching
    answer mid outlevel actual Sactual qt W Canon Same Prep Query Exec AnswerIn Rep.
  pose proof (symbolic_rule_actual_answer_preserves_allocated B ctx env level
    q n a d k s Sin initial vs a' d' matching actual Sactual qt W Canon Same
    Prep Exec AnswerIn) as [Absent [ActualFixed ActualClean]].
  pose proof (proj1 framed_plus_strong_frame _ _ _ _ _ _ _ _ _ _ _ _ Query)
    as [SymbolicFixed Frame].
  assert (Fixed : forall v, In v vs -> answer v = LVar v).
  { intros v V. apply SymbolicFixed. apply in_or_app. now right. }
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  pose proof (RuleSearchFreshness.prepare_vs_below B level s Sin env q n a d
    vs a' d' matching (snd (RP.allocate_fresh level n s)) ActualPrep) as Below.
  destruct (SC.rule_query_answer_single_factor
    (next_id (snd (RP.allocate_fresh level n s)))
    (snd (RP.allocate_fresh level n s)) actual answer Sactual (Nat.le_refl _) Rep)
    as [residual [ResidualScope [ResidualModel Factor]]].
  assert (SameResidual : same_below
    (next_id (snd (RP.allocate_fresh level n s))) answer residual).
  { eapply SC.rule_query_factor_same_below; eauto. }
  split; [exact Absent|]. split; [exact Fixed|].
  split; [exact ActualFixed|]. split; [exact Frame|].
  exists residual. split; [exact ResidualScope|].
  split; [exact ResidualModel|]. split; [exact Factor|].
  intros v V. rewrite <- (SameResidual v (Below v V)). now apply Fixed.
Qed.

Print Assumptions framed_rule_query_actual_shared_frame.

(** Операционные базовые случаи framed lifting не используют общую
    незавершённую теорему: сертификат стирается в уже доказанный базовый
    случай обычного plus. Справедливое исполнение и модель store те же,
    что и в полной формулировке; условия matching не ослабляются. *)
Theorem framed_plus_lifting_true :
  forall protected B ctx (env : environment B) level s target initial
    new outlevel out tr,
    framed_uniform_plus protected (next_id s) level ctx B env RF.GTrue
      initial target new outlevel out ->
    store_model target (store s) -> scoped_instance target ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level RF.GTrue s)) tr ->
    exists actual, in_stream (RS.RAnswer actual) tr /\
      represents_below (next_id s) target actual.
Proof.
  intros protected B ctx env level s target initial new outlevel out tr
    D Model Scope Exec.
  eapply symbolic_plus_lifting_true; eauto.
  eapply (proj1 framed_plus_erasure); exact D.
Qed.

(** Базовый framed-случай равенства не отождествляет фактический MGU с
    локальным символическим представителем. *)
Theorem framed_plus_lifting_equality :
  forall protected B ctx (env : environment B) level a b s target initial
    new outlevel out tr,
    RS.leaf_wf ctx env level (RF.GEq a b) s ->
    framed_uniform_plus protected (next_id s) level ctx B env (RF.GEq a b)
      initial target new outlevel out ->
    store_model target (store s) -> scoped_instance target ->
    RS.executes (RS.RRunning (RS.RLeaf ctx env level (RF.GEq a b) s)) tr ->
    exists actual, in_stream (RS.RAnswer actual) tr /\
      represents_below (next_id s) target actual.
Proof.
  intros protected B ctx env level a b s target initial new outlevel out tr
    W D Model Scope Exec.
  eapply symbolic_plus_lifting_equality; eauto.
  eapply (proj1 framed_plus_erasure); exact D.
Qed.

(** Базовый framed-случай обратной цепочки факта сохраняет одну целевую
    оценку на всех уровнях исходной границы. *)
Theorem framed_back_lifting_fact :
  forall protected B ctx (env : environment B) level p head t s target initial
    new outlevel out tr,
    RS.backchain_wf ctx env level (RF.DAtom p head) t s ->
    framed_back_plus protected (next_id s) level ctx B env (RF.DAtom p head) p t
      initial target new outlevel out ->
    store_model target (store s) -> scoped_instance target ->
    RS.executes (RS.RRunning (RS.RBackchain ctx env level
      (RF.DAtom p head) p t s)) tr ->
    exists actual, in_stream (RS.RAnswer actual) tr /\
      represents_below (next_id s) target actual.
Proof.
  intros protected B ctx env level p head t s target initial new outlevel out tr
    W D Model Scope Exec.
  eapply symbolic_plus_lifting_fact; eauto.
  eapply (proj2 framed_plus_erasure); exact D.
Qed.

Print Assumptions framed_plus_lifting_true.
Print Assumptions framed_plus_lifting_equality.
Print Assumptions framed_back_lifting_fact.



(** Для конкретного framed-запроса факторизация через фактическую оценку
    переносит сильную свежесть на результат применения остатка к любому
    ограниченному входному терму. Это действует на полной подготовленной
    границе, включая все уровни, и не ограничивает ID в образах остатка. *)
Lemma framed_query_factor_preserves_reserved :
  forall protected vs old level ctx B (env : environment B) q initial answer
    mid outlevel actual residual t,
    framed_uniform_plus (protected ++ vs) old level ctx B env q initial answer
      mid outlevel answer ->
    SI.symbolic_factor old answer actual residual ->
    ids_below old t ->
    Terms.rt_absent (protected ++ vs) (subst_logical initial t) ->
    Terms.rt_absent (protected ++ vs)
      (subst_logical residual (subst_logical actual t)).
Proof.
  intros protected vs old level ctx B env q initial answer mid outlevel actual
    residual t Query Factor Bound Fresh.
  rewrite <- (symbolic_factor_bounded_term old answer actual residual t
    Factor Bound).
  apply (proj2 (proj1 framed_plus_strong_frame _ _ _ _ _ _ _ _ _ _ _ _ Query)).
  exact Fresh.
Qed.

(** Следствие для термовой поддержки запроса и точной формулы
    пересчитываемого захвата: подстановка остатка не может породить
    обобщаемое имя, не имеющее источника в фактическом обобщении.
    Списки контекста и сырого захвата заданы фактическими поддержками;
    теорема не утверждает пока перенос их для произвольной формулы или
    логическое покрытие производной. *)
Theorem framed_query_recomputed_capture_origin :
  forall protected vs old level ctx B (env : environment B) q initial answer
    mid outlevel actual residual t context capture y,
    framed_uniform_plus (protected ++ vs) old level ctx B env q initial answer
      mid outlevel answer ->
    SI.symbolic_factor old answer actual residual ->
    ids_below old t ->
    Terms.rt_absent (protected ++ vs) (subst_logical initial t) ->
    In y (RD.list_minus
      (RD.list_minus
        (term_logical_support (subst_logical residual (subst_logical actual t)))
        (flat_map (fun x => term_logical_support (residual x)) context))
      (RD.list_minus
        (flat_map (fun x => term_logical_support (residual x)) capture) vs)) ->
    exists x,
      In x (RD.list_minus
        (RD.list_minus (term_logical_support (subst_logical actual t)) context)
        (RD.list_minus capture vs)) /\
      In y (term_logical_support (residual x)).
Proof.
  intros protected vs old level ctx B env q initial answer mid outlevel actual
    residual t context capture y Query Factor Bound Fresh General.
  pose proof (framed_query_factor_preserves_reserved protected vs old level
    ctx B env q initial answer mid outlevel actual residual t
    Query Factor Bound Fresh) as OutputFresh.
  assert (QFresh : forall v, In v vs ->
    ~ In v (term_logical_support (subst_logical residual (subst_logical actual t)))).
  { intros v V InSupport.
    apply (OutputFresh v).
    - apply in_or_app. now right.
    - apply (proj1 (Terms.runtime_support_occurs _ _)).
      exact InSupport. }
  rewrite symbolic_instance_support_flat_map in QFresh, General.
  eapply symbolic_recomputed_capture_general_origin; eauto.
Qed.

Print Assumptions symbolic_recomputed_capture_general_origin.
Print Assumptions framed_query_factor_preserves_reserved.
Print Assumptions framed_query_recomputed_capture_origin.


Print Assumptions symbolic_term_support_compose.
Print Assumptions symbolic_formula_support_compose.
Print Assumptions symbolic_context_support_compose.



Print Assumptions symbolic_derived_generalization_composite_origin.


Print Assumptions symbolic_term_support_instantiated.
Print Assumptions symbolic_term_support_same_below.
Print Assumptions symbolic_dummy_binders_environment_wf.
Print Assumptions symbolic_formula_support_same_below.
Print Assumptions symbolic_context_support_same_below.


Print Assumptions symbolic_goal_support_bounded_factor.
Print Assumptions symbolic_clause_support_bounded_factor.
Print Assumptions symbolic_context_support_bounded_factor.



Print Assumptions symbolic_prepared_rule_supports_bounded_factor.



Print Assumptions symbolic_prepared_rule_generalization_bounded_origin.








Print Assumptions symbolic_term_support_frame_absent.
Print Assumptions symbolic_formula_support_frame_absent.

(** Framed-запрос сохраняет свежесть своей символической поддержки: если
    исходная поддержка свободна от всего [protected ++ vs], то после
    запроса в ней нет ни одного выделенного [vs]. Предпосылка касается
    только исходной оценки; свежесть выходной оценки не постулируется. *)
Lemma framed_query_support_avoids_reserved :
  forall protected vs old level ctx B (env : environment B) q initial answer
    mid outlevel,
    framed_uniform_plus (protected ++ vs) old level ctx B env q initial answer
      mid outlevel answer ->
    symbolic_support_absent (protected ++ vs)
      (SG.symbolic_goal_support initial env q) ->
    forall v, In v vs -> ~ In v (SG.symbolic_goal_support answer env q).
Proof.
  intros protected vs old level ctx B env q initial answer mid outlevel
    Query Fresh v V.
  pose proof (proj2 (proj1 framed_plus_strong_frame _ _ _ _ _ _ _ _ _ _ _ _
    Query)) as Frame.
  pose proof (proj1 symbolic_formula_support_frame_absent B q env
    (protected ++ vs) initial answer Frame Fresh) as AnswerFresh.
  apply AnswerFresh. apply in_or_app. now right.
Qed.

(** Свежесть *выходной* поддержки запроса в теореме происхождения
    обобщаемых имён выводится из framed-сертификата. Входная свежесть
    полного внешнего и выделенного frame оставлена явно: в текущем
    определении framed-суждения она сама не является индексом и её
    получение из исходных формул и окружений требует отдельной индукции.
    Это не условие на произвольного пользователя и не теорема
    существования framed-сертификата. *)
Theorem framed_prepared_rule_generalization_bounded_origin :
  forall protected B level s (Sin : store_normalizes (store s))
    (env : environment B) ctx (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k initial vs a' d' matching answer mid outlevel actual residual y,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus (protected ++ vs)
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    symbolic_support_absent (protected ++ vs)
      (SG.symbolic_goal_support initial env q) ->
    SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
      answer actual residual ->
    In y (RD.list_minus
      (RD.list_minus (SG.symbolic_goal_support answer env q)
        (SG.symbolic_context_support answer ctx))
      (RD.list_minus
        (SG.symbolic_goal_support answer env a' ++
         SG.symbolic_clause_support answer env d') vs)) ->
    exists x,
      In x (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support actual env q)
          (SG.symbolic_context_support actual ctx))
        (RD.list_minus
          (SG.symbolic_goal_support actual env a' ++
           SG.symbolic_clause_support actual env d') vs)) /\
      In y (term_logical_support (residual x)).
Proof.
  intros protected B level s Sin env ctx q n a d k initial vs a' d' matching
    answer mid outlevel actual residual y W Canon Same Prep Query Fresh Factor
    General.
  eapply symbolic_prepared_rule_generalization_bounded_origin; eauto.
  eapply framed_query_support_avoids_reserved; eauto.
Qed.

Print Assumptions framed_query_support_avoids_reserved.
Print Assumptions framed_prepared_rule_generalization_bounded_origin.





Print Assumptions symbolic_term_support_canonical_below.
Print Assumptions symbolic_formula_support_canonical_below.

(** Для корневого правила с пустым внешним frame свежесть символической
    поддержки запроса относительно выделенных [vs] следует из имеющихся
    гипотез: исходная поддержка ниже старой границы, [vs] выделены не ниже
    неё, а framed-запрос сохраняет их отсутствие.

    Для непустого внешнего frame аналогичный шаг дополнительно требует
    доказанного инварианта свежести исходной поддержки относительно этого
    frame: само определение framed-сертификата его не содержит. *)
Theorem framed_root_prepared_query_support_fresh :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching answer
    mid outlevel,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus vs
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    forall v, In v vs -> ~ In v (SG.symbolic_goal_support answer env q).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching answer
    mid outlevel W Canon Same Prep Query.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  pose proof (RuleSearchFreshness.prepare_vs_above B level s Sin env q n a d
    vs a' d' matching (snd (RP.allocate_fresh level n s)) ActualPrep) as Above.
  destruct W as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  pose proof (proj1 symbolic_formula_support_canonical_below B q env
    (next_id s) level initial QW EW Canon) as Bounded.
  assert (InputFresh : symbolic_support_absent vs
    (SG.symbolic_goal_support initial env q)).
  { intros v V Support.
    pose proof Bounded as VBound.
    apply Forall_forall with (x := v) in VBound; [|exact Support].
    specialize (Above v V). lia. }
  change (framed_uniform_plus ([] ++ vs)
    (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
    initial answer mid outlevel answer) in Query.
  eapply framed_query_support_avoids_reserved; eauto.
Qed.

Print Assumptions framed_root_prepared_query_support_fresh.

(** Для корневого framed-запроса точная теорема происхождения обобщаемых
    имён больше не требует отдельной предпосылки свежести поддержки:
    она следует из подготовки, корректности исходного листа и frame.
    Логическая реализуемость квантифицированных тел здесь не утверждается. *)
Corollary framed_root_prepared_generalization_origin :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching answer
    mid outlevel actual residual y,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus vs
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
      answer actual residual ->
    In y (RD.list_minus
      (RD.list_minus (SG.symbolic_goal_support answer env q)
        (SG.symbolic_context_support answer ctx))
      (RD.list_minus
        (SG.symbolic_goal_support answer env a' ++
         SG.symbolic_clause_support answer env d') vs)) ->
    exists x,
      In x (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support actual env q)
          (SG.symbolic_context_support actual ctx))
        (RD.list_minus
          (SG.symbolic_goal_support actual env a' ++
           SG.symbolic_clause_support actual env d') vs)) /\
      In y (term_logical_support (residual x)).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching answer
    mid outlevel actual residual y W Canon Same Prep Query Factor General.
  eapply symbolic_prepared_rule_generalization_bounded_origin;
    [exact W|exact Canon|exact Same|exact Prep|exact Factor| |exact General].
  eapply framed_root_prepared_query_support_fresh; eauto.
Qed.

Print Assumptions framed_root_prepared_generalization_origin.


Print Assumptions Utils.reverse_index_spec.
Print Assumptions Utils.reverse_index_bound.
Print Assumptions Utils.reverse_index_injective.
Print Assumptions symbolic_open_eigen_avoiding.
Print Assumptions symbolic_quantified_assignment_map.
Print Assumptions symbolic_quantified_eigen_witnesses_bounded.


Print Assumptions symbolic_quantified_eigen_witnesses_fresh.







Print Assumptions symbolic_term_support_scoped.
Print Assumptions symbolic_formula_support_scoped.
Print Assumptions symbolic_derived_quantified_levels.



Print Assumptions symbolic_prepared_actual_quantified_witnesses.





Print Assumptions symbolic_close_many_eigen_parallel.
Print Assumptions symbolic_eigen_open_environment_avoiding.





Print Assumptions symbolic_close_many_open_own_eigen.
Print Assumptions symbolic_two_close_many_eigen_open_if_body_agrees.



Print Assumptions symbolic_factored_open_body_agreement.





Print Assumptions symbolic_prepared_matching_body_wf.
Print Assumptions symbolic_prepared_factored_body_agreement.



Print Assumptions symbolic_prepared_two_eigen_open_if_avoiding.







Print Assumptions symbolic_quantified_contains_remaining.
Print Assumptions symbolic_general_image_noninterference.
Print Assumptions symbolic_remaining_image_noninterference.



(** В корневом framed-правиле остаток не вносит выделенные имена в образы
    *фактически живых имён запроса*. Это следует из framed-свежести
    символического запроса и факторизации, а не из одной неподвижности
    [vs]. Результат допускает свежие алиасы фактического ответа и не
    навязывает глобальную свежесть остатка. *)
Theorem framed_root_query_residual_live_avoids_reserved :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching answer
    mid outlevel actual residual,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus vs
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
      answer actual residual ->
    forall x v, In x (SG.symbolic_goal_support actual env q) ->
      In v vs -> ~ In v (term_logical_support (residual x)).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching answer
    mid outlevel actual residual W Canon Same Prep Query Factor x v X V.
  pose proof (framed_root_prepared_query_support_fresh B level s Sin env ctx
    q n a d k initial vs a' d' matching answer mid outlevel
    W Canon Same Prep Query) as Fresh.
  destruct W as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  assert (Bound : next_id s <=
    next_id (snd (RP.allocate_fresh level n s))).
  { rewrite RP.allocate_fresh_next. lia. }
  eapply (symbolic_factored_goal_live_images_absent B q env
    (next_id (snd (RP.allocate_fresh level n s))) level answer actual
    residual vs).
  - exact (proj1 RF.formulas_wf_mono B q (next_id s)
      (next_id (snd (RP.allocate_fresh level n s))) level level
      Bound (Nat.le_refl _) QW).
  - exact (RSI.environment_wf_mono B env (next_id s)
      (next_id (snd (RP.allocate_fresh level n s))) level level
      Bound (Nat.le_refl _) EW).
  - exact Factor.
  - exact Fresh.
  - exact X.
  - exact V.
Qed.

Print Assumptions symbolic_factored_goal_live_images_absent.
Print Assumptions framed_root_query_residual_live_avoids_reserved.







(** Для любой исходной программной формулы, корректной до выделения имён,
    framed-запрос обеспечивает отсутствие выделенных имён в образах всех
    её фактически живых имён. Свежесть исходной поддержки выводится из
    каноничности и диапазона allocator; отдельная гипотеза о свежести
    остатка не используется. Формулу можно применять под телескопом с
    соответствующим корректным окружением.

    Это не утверждение о раскрытом заключении после matcher: само раскрытие
    может внести имена [vs], и для него требуется отдельный разбор. *)
Lemma framed_query_old_clause_residual_live_avoids_reserved :
  forall protected old level ctx B (env : environment B) q initial answer
    mid outlevel actual residual C (d : RF.clause C) (denv : environment C)
    source,
    framed_uniform_plus protected old level ctx B env q initial answer
      mid outlevel answer ->
    source <= old ->
    RF.clause_wf source level d -> environment_wf source level denv ->
    symbolic_canonical_shape source initial ->
    (forall v, In v protected -> source <= fst v) ->
    SI.symbolic_factor old answer actual residual ->
    forall x v, In x (SG.symbolic_clause_support actual denv d) ->
      In v protected -> ~ In v (term_logical_support (residual x)).
Proof.
  intros protected old level ctx B env q initial answer mid outlevel actual
    residual C d denv source Query Bound DW EW Canon Above Factor x v X V.
  pose proof (proj2 symbolic_formula_support_canonical_below C d denv source
    level initial DW EW Canon) as InitialBound.
  assert (InitialFresh : symbolic_support_absent protected
    (SG.symbolic_clause_support initial denv d)).
  { intros z Z InSupport.
    apply Forall_forall with (x := z) in InitialBound; [|exact InSupport].
    specialize (Above z Z). lia. }
  pose proof (proj2 (proj1 framed_plus_strong_frame _ _ _ _ _ _ _ _ _ _ _ _
    Query)) as Frame.
  pose proof (proj2 symbolic_formula_support_frame_absent C d denv protected
    initial answer Frame InitialFresh) as AnswerFresh.
  eapply (symbolic_factored_clause_live_images_absent C d denv old level
    answer actual residual protected).
  - exact (proj2 RF.formulas_wf_mono C d source old level level
      Bound (Nat.le_refl _) DW).
  - exact (RSI.environment_wf_mono C denv source old level level
      Bound (Nat.le_refl _) EW).
  - exact Factor.
  - exact AnswerFresh.
  - exact X.
  - exact V.
Qed.

Print Assumptions symbolic_factored_clause_live_images_absent.
Print Assumptions symbolic_factored_context_live_images_absent.
Print Assumptions symbolic_context_support_frame_absent.
Print Assumptions framed_query_old_clause_residual_live_avoids_reserved.







Print Assumptions symbolic_pure_solution_support_origin.
Print Assumptions symbolic_matched_body_support_origin.
Print Assumptions symbolic_unmatched_reserved_body_name_quantified.











Print Assumptions symbolic_match_formula_good_from_support.
Print Assumptions symbolic_closed_match_range_support.
Print Assumptions symbolic_prepare_match_range_support.
Print Assumptions symbolic_prepare_evaluated_match_range_support.



Print Assumptions symbolic_query_live_full_quantifier_noninterference.



Print Assumptions symbolic_open_telescope_clause_syntactic_fresh.







Print Assumptions symbolic_open_term_support_environment.
Print Assumptions symbolic_open_term_support_origin.
Print Assumptions symbolic_open_term_support_origin_fixed.





Print Assumptions symbolic_open_binders_environment.
Print Assumptions symbolic_formula_support_rename_open.








Print Assumptions symbolic_support_open_goal.
Print Assumptions symbolic_support_open_clause.
Print Assumptions symbolic_support_open_telescope.



Print Assumptions symbolic_environment_support_binders_inclusion.



Print Assumptions symbolic_telescope_environment_fixed_support.



Print Assumptions symbolic_formula_environment_support_inclusion.





Print Assumptions symbolic_open_telescope_goal_support_fixed.
Print Assumptions symbolic_open_telescope_clause_support_fixed.



Print Assumptions symbolic_prepare_opened_clause_support_fixed.



Print Assumptions symbolic_term_support_norm_model.



Print Assumptions symbolic_formula_support_norm_model.





Print Assumptions symbolic_prepared_query_answer_models_input.
Print Assumptions symbolic_prepared_answer_norm_support.



Print Assumptions symbolic_prepared_answer_match_live_closed_query.







Print Assumptions symbolic_formula_support_subst_binders.
Print Assumptions symbolic_closed_query_support.



Print Assumptions symbolic_prepared_answer_match_live_query.

(** Для реального framed-запроса один и тот же scoped-остаток, полученный
    из представимости ответа, не допускает ни одного символического
    кванторного имени в образе живого имени matcher вне фактических
    кванторов. Учитываются обе части списка: [general] и [remain].
    Оценки и хранилища ответов не отождествляются. *)
Theorem framed_root_match_live_quantifier_noninterference :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching answer
    mid outlevel actual (Sactual : store_normalizes (store actual)) tr,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus vs
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) tr ->
    in_stream (RS.RAnswer actual) tr ->
    represents_below (next_id (snd (RP.allocate_fresh level n s))) answer actual ->
    let alpha := normal_substitution (store actual) Sactual in
    let quant := fun valuation => nodup variable_eq_dec
      (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support valuation env q)
          (SG.symbolic_context_support valuation ctx))
        (RD.list_minus
          (SG.symbolic_goal_support valuation env a' ++
           SG.symbolic_clause_support valuation env d') vs) ++
       filter (fun z => match StoreImpl.lookup z matching with
                        | None => true | Some _ => false end) vs) in
    exists residual,
      scoped_instance residual /\ store_model residual (store actual) /\
      SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
        answer alpha residual /\
      (forall v, In v vs -> residual v = LVar v) /\
      forall key t x,
        StoreImpl.lookup key matching = Some t ->
        In x (term_logical_support (subst_logical alpha t)) ->
        ~ In x (quant alpha) ->
        forall y, In y (quant answer) ->
          ~ In y (term_logical_support (residual x)).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching answer
    mid outlevel actual Sactual tr W Canon Same Prep Query Exec Answer Rep.
  cbn zeta.
  change (framed_uniform_plus ([] ++ vs)
    (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
    initial answer mid outlevel answer) in Query.
  destruct (framed_rule_query_actual_shared_frame [] B ctx env level q n a d k s
    Sin initial vs a' d' matching answer mid outlevel actual Sactual tr
    W Canon Same Prep Query Exec Answer Rep)
    as [_ [_ [_ [_ [residual [Scope [Model [Factor Fixed]]]]]]]].
  exists residual. split; [exact Scope|]. split; [exact Model|].
  split; [exact Factor|]. split; [exact Fixed|].
  intros key t x Lookup Live NotXs y Ys.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  pose proof (symbolic_prepared_answer_match_live_query B level ctx env q n s tr
    actual Sin Sactual a d vs a' d' matching
    (snd (RP.allocate_fresh level n s)) key t x
    ActualPrep Lookup Exec Answer Live) as QueryLive.
  destruct (symbolic_prepared_rule_supports_bounded_factor B level s Sin env
    ctx q n a d k initial vs a' d' matching answer
    (normal_substitution (store actual) Sactual) residual
    W Canon Same Prep Factor) as [Q [C [A [D Rest]]]].
  pose proof (framed_root_prepared_query_support_fresh B level s Sin env ctx
    q n a d k initial vs a' d' matching answer mid outlevel
    W Canon Same Prep Query) as Fresh.
  rewrite Q, C, A, D, <- flat_map_app in Ys.
  eapply (symbolic_query_live_full_quantifier_noninterference
    (fun z => term_logical_support (residual z))
    (SG.symbolic_goal_support (normal_substitution (store actual) Sactual) env q)
    (SG.symbolic_context_support (normal_substitution (store actual) Sactual) ctx)
    (SG.symbolic_goal_support (normal_substitution (store actual) Sactual) env a' ++
     SG.symbolic_clause_support (normal_substitution (store actual) Sactual) env d')
    vs matching x);
    [| |exact QueryLive|exact NotXs|exact Ys].
  - intros v V. rewrite (Fixed v V). reflexivity.
  - intros v V. rewrite <- Q. apply Fresh. exact V.
Qed.

Print Assumptions framed_root_match_live_quantifier_noninterference.



Print Assumptions symbolic_translation_solution_support_inclusion.





Print Assumptions symbolic_pure_solution_support_image.
Print Assumptions symbolic_unmatched_body_live_in_opened_support.

(** Для точного тела фактической производной ни один свободный лист вне
    фактических кванторов не содержит в образе остатка символического
    имени из части [general]. Источник листа разбирается по реальной
    записи matcher: её образ входит в поддержку фактического запроса;
    отсутствие записи помещает лист в поддержку раскрытого заключения.

    Часть [remain], состоящая из выделенных имён, этим результатом не
    покрывается; для неё отдельно требуется отсутствие выделенных имён в
    образах остатка на оставшихся листьях исходного заключения. *)
Theorem framed_root_derived_body_general_noninterference :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching answer
    mid outlevel actual (Sactual : store_normalizes (store actual)) tr,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus vs
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) tr ->
    in_stream (RS.RAnswer actual) tr ->
    represents_below (next_id (snd (RP.allocate_fresh level n s))) answer actual ->
    let alpha := normal_substitution (store actual) Sactual in
    let general := fun valuation =>
      RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support valuation env q)
          (SG.symbolic_context_support valuation ctx))
        (RD.list_minus
          (SG.symbolic_goal_support valuation env a' ++
           SG.symbolic_clause_support valuation env d') vs) in
    let xs := nodup variable_eq_dec
      (general alpha ++ filter
        (fun z => match StoreImpl.lookup z matching with
                  | None => true | Some _ => false end) vs) in
    let body := RD.sigma_subst_clause alpha
      (RD.sigma_subst_clause
        (fun z => match StoreImpl.lookup z matching with
                  | None => LVar z | Some t => t end) d') in
    exists residual,
      scoped_instance residual /\ store_model residual (store actual) /\
      SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
        answer alpha residual /\
      (forall v, In v vs -> residual v = LVar v) /\
      forall x,
        In x (PF.clause_logical_support (RT.translate_clause body)) ->
        ~ In x xs ->
        forall y, In y (general answer) ->
          ~ In y (term_logical_support (residual x)).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching answer
    mid outlevel actual Sactual tr W Canon Same Prep Query Exec Answer Rep.
  cbn zeta.
  change (framed_uniform_plus ([] ++ vs)
    (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
    initial answer mid outlevel answer) in Query.
  destruct (framed_rule_query_actual_shared_frame [] B ctx env level q n a d k s
    Sin initial vs a' d' matching answer mid outlevel actual Sactual tr
    W Canon Same Prep Query Exec Answer Rep)
    as [_ [_ [_ [_ [residual [Scope [Model [Factor Fixed]]]]]]]].
  exists residual. split; [exact Scope|]. split; [exact Model|].
  split; [exact Factor|]. split; [exact Fixed|].
  intros x Body NotXs y General.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  assert (Source :
    In x (SG.symbolic_goal_support (normal_substitution (store actual) Sactual) env q ++
      (SG.symbolic_goal_support (normal_substitution (store actual) Sactual) env a' ++
       SG.symbolic_clause_support (normal_substitution (store actual) Sactual) env d'))).
  { destruct (symbolic_matched_body_support_origin B d' matching
      (normal_substitution (store actual) Sactual) x Body)
      as [z [Z [[NoMatch Image]|[t [Lookup Image]]]]].
    - apply in_or_app. right. apply in_or_app. right.
      eapply symbolic_unmatched_body_live_in_opened_support; eauto.
    - apply in_or_app. left.
      eapply symbolic_prepared_answer_match_live_query; eauto. }
  destruct (symbolic_prepared_rule_supports_bounded_factor B level s Sin env
    ctx q n a d k initial vs a' d' matching answer
    (normal_substitution (store actual) Sactual) residual
    W Canon Same Prep Factor) as [Q [C [A [D Rest]]]].
  pose proof (framed_root_prepared_query_support_fresh B level s Sin env ctx
      q n a d k initial vs a' d' matching answer mid outlevel
      W Canon Same Prep Query) as Fresh.
  rewrite Q, C, A, D, <- flat_map_app in General.
  eapply (symbolic_general_image_noninterference
      (fun z => term_logical_support (residual z))
      (SG.symbolic_goal_support (normal_substitution (store actual) Sactual) env q)
      (SG.symbolic_context_support (normal_substitution (store actual) Sactual) ctx)
      (SG.symbolic_goal_support (normal_substitution (store actual) Sactual) env a' ++
       SG.symbolic_clause_support (normal_substitution (store actual) Sactual) env d')
      vs x y);
    [ intros v V; rewrite (Fixed v V); reflexivity
    | intros v V; rewrite <- Q; apply Fresh; exact V
    | exact Source
    | intro G; apply NotXs; apply nodup_In; apply in_or_app; now left
    | exact General ].
Qed.

Print Assumptions framed_root_derived_body_general_noninterference.

(** Для любого фактически живого имени исходного заключения, прочитанного
    в фиктивном окружении телескопа, остаток не вносит выделенные [vs].
    Утверждение выводится из исходной корректности, диапазона allocator,
    сильного frame запроса и ограниченной факторизации; от остатка не
    требуется глобальной свежести. *)
Theorem framed_root_source_clause_residual_avoids_reserved :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching answer
    mid outlevel actual residual,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus vs
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
      answer actual residual ->
    forall x v,
      In x (SG.symbolic_clause_support actual (RD.env_binders n env) d) ->
      In v vs -> ~ In v (term_logical_support (residual x)).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching answer
    mid outlevel actual residual W Canon Same Prep Query Factor x v X V.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual;
      [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
  pose proof (RuleSearchFreshness.prepare_vs_above B level s Sin env q n a d
    vs a' d' matching (snd (RP.allocate_fresh level n s)) ActualPrep) as Above.
  destruct W as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  eapply (framed_query_old_clause_residual_live_avoids_reserved vs
    (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q initial
    answer mid outlevel actual residual (RF.binders n B) d
    (RD.env_binders n env) (next_id s)).
  - exact Query.
  - rewrite RP.allocate_fresh_next. lia.
  - exact DW.
  - apply symbolic_dummy_binders_environment_wf. exact EW.
  - exact Canon.
  - exact Above.
  - exact Factor.
  - exact X.
  - exact V.
Qed.

Print Assumptions framed_root_source_clause_residual_avoids_reserved.

(** Полное eigen-невмешательство для точного фактического тела: остаток,
    выбранный из представимости framed-ответа, не вносит ни одного имени
    полного символического списка кванторов в образ свободного имени тела
    вне фактического списка. Для [remain] выделенное имя либо поступает из
    matcher и исключается свежестью запроса, либо происходит из исходного
    заключения и исключается сильным frame; несопоставленное выделенное
    имя уже связано фактическим квантором. *)
Theorem framed_root_derived_body_quantifier_noninterference :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching answer
    mid outlevel actual (Sactual : store_normalizes (store actual)) tr,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus vs
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) tr ->
    in_stream (RS.RAnswer actual) tr ->
    represents_below (next_id (snd (RP.allocate_fresh level n s))) answer actual ->
    let alpha := normal_substitution (store actual) Sactual in
    let general := fun valuation =>
      RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support valuation env q)
          (SG.symbolic_context_support valuation ctx))
        (RD.list_minus
          (SG.symbolic_goal_support valuation env a' ++
           SG.symbolic_clause_support valuation env d') vs) in
    let quant := fun valuation => nodup variable_eq_dec
      (general valuation ++ filter
        (fun z => match StoreImpl.lookup z matching with
                  | None => true | Some _ => false end) vs) in
    let body := RD.sigma_subst_clause alpha
      (RD.sigma_subst_clause
        (fun z => match StoreImpl.lookup z matching with
                  | None => LVar z | Some t => t end) d') in
    exists residual,
      scoped_instance residual /\ store_model residual (store actual) /\
      SI.symbolic_factor (next_id (snd (RP.allocate_fresh level n s)))
        answer alpha residual /\
      (forall v, In v vs -> residual v = LVar v) /\
      forall x,
        In x (PF.clause_logical_support (RT.translate_clause body)) ->
        ~ In x (quant alpha) ->
        forall y, In y (quant answer) ->
          ~ In y (term_logical_support (residual x)).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching answer
    mid outlevel actual Sactual tr W Canon Same Prep Query Exec Answer Rep.
  cbn zeta.
  destruct (framed_root_derived_body_general_noninterference B level s Sin env
    ctx q n a d k initial vs a' d' matching answer mid outlevel actual Sactual tr
    W Canon Same Prep Query Exec Answer Rep)
    as [residual [Scope [Model [Factor [Fixed General]]]]].
  exists residual. split; [exact Scope|]. split; [exact Model|].
  split; [exact Factor|]. split; [exact Fixed|].
  intros x Body NotXs y Ys.
  apply nodup_In in Ys. apply in_app_or in Ys. destruct Ys as [G|Remain].
  - eapply General; eauto.
  - apply filter_In in Remain. destruct Remain as [Y _].
    assert (ActualPrep : RP.prepare level s Sin env q n a d =
      Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
    { eapply symbolic_rule_initial_prepare_actual;
        [exact (proj1 W)|exact Canon|exact Same|exact Prep]. }
    destruct (symbolic_rule_actual_answer_preserves_allocated B ctx env level q
      n a d k s Sin initial vs a' d' matching actual Sactual tr
      W Canon Same Prep Exec Answer) as [_ [ActualFixed ActualClean]].
    destruct (symbolic_matched_body_support_origin B d' matching
      (normal_substitution (store actual) Sactual) x Body)
      as [z [Z [[NoMatch Image]|[t [Lookup Image]]]]].
    + assert (Outside : ~ In x vs).
      { intro Xvs.
        destruct (in_dec variable_eq_dec z vs) as [Zvs|Zvs].
        - rewrite (ActualFixed z Zvs) in Image. simpl in Image.
          destruct Image as [E|[]]. subst x. apply NotXs.
          eapply symbolic_quantified_contains_remaining; eauto.
        - assert (Absent : Terms.rt_absent vs (LVar z)).
          { intros v V O. inversion O; subst. contradiction. }
          pose proof (ActualClean (LVar z) Absent x Xvs) as No.
          apply No. apply (proj1 (Terms.runtime_support_occurs _ _)).
          exact Image. }
      pose proof (symbolic_unmatched_body_live_in_opened_support B d' env
        (normal_substitution (store actual) Sactual) z x Z Image) as Opened.
      destruct (symbolic_prepare_opened_clause_support_fixed B level s Sin env q n
        a d vs a' d' matching (snd (RP.allocate_fresh level n s))
        (normal_substitution (store actual) Sactual) x ActualPrep ActualFixed Opened)
        as [Source|Reserved]; [|contradiction].
      eapply framed_root_source_clause_residual_avoids_reserved;
        [exact W|exact Canon|exact Same|exact Prep|exact Query|exact Factor|
         exact Source|exact Y].
    + assert (QueryLive :
        In x (SG.symbolic_goal_support
          (normal_substitution (store actual) Sactual) env q)).
      { eapply symbolic_prepared_answer_match_live_query; eauto. }
      eapply framed_root_query_residual_live_avoids_reserved;
        [exact W|exact Canon|exact Same|exact Prep|exact Query|exact Factor|
         exact QueryLive|exact Y].
Qed.

Print Assumptions framed_root_derived_body_quantifier_noninterference.

(** Параллельные раскрытия точных фактической и символической производных
    корневого framed-правила совпадают для построенного scoped-остатка.
    Свидетель фактического квантора — образ остатка с одновременным
    eigen-раскрытием символических имён; длина и порядок двух списков
    кванторов могут различаться. Это синтаксическое равенство раскрытий,
    а не утверждение логической реализуемости продолжения. *)
Theorem framed_root_derived_parallel_open_agreement :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching answer
    mid outlevel actual (Sactual : store_normalizes (store actual)) tr
    base eigen_level,
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus vs
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) tr ->
    in_stream (RS.RAnswer actual) tr ->
    represents_below (next_id (snd (RP.allocate_fresh level n s))) answer actual ->
    let alpha := normal_substitution (store actual) Sactual in
    let quant := fun valuation => nodup variable_eq_dec
      (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support valuation env q)
          (SG.symbolic_context_support valuation ctx))
        (RD.list_minus
          (SG.symbolic_goal_support valuation env a' ++
           SG.symbolic_clause_support valuation env d') vs) ++
       filter (fun z => match StoreImpl.lookup z matching with
                        | None => true | Some _ => false end) vs) in
    let matched := RD.sigma_subst_clause
      (fun z => match StoreImpl.lookup z matching with
                | None => LVar z | Some t => t end) d' in
    exists residual,
      scoped_instance residual /\ store_model residual (store actual) /\
      (forall v, In v vs -> residual v = LVar v) /\
      RuleDerivedOpening.pure_open_many
        (map (fun x => subst_logical
          (symbolic_open_eigen_assignment (quant answer) base eigen_level)
          (residual x)) (quant alpha))
        (solution_clause residual
          (RT.translate_clause (RD.close_many (quant alpha)
            (RD.sigma_subst_clause alpha matched)))) =
      RuleDerivedOpening.pure_open_many
        (map (symbolic_open_eigen_assignment (quant answer) base eigen_level)
          (quant answer))
        (solution_clause symbolic_identity
          (RT.translate_clause (RD.close_many (quant answer)
            (RD.sigma_subst_clause answer matched)))).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching answer
    mid outlevel actual Sactual tr base eigen_level
    W Canon Same Prep Query Exec Answer Rep.
  cbn zeta.
  destruct (framed_root_derived_body_quantifier_noninterference B level s Sin
    env ctx q n a d k initial vs a' d' matching answer mid outlevel actual
    Sactual tr W Canon Same Prep Query Exec Answer Rep)
    as [residual [Scope [Model [Factor [Fixed Avoid]]]]].
  exists residual. split; [exact Scope|]. split; [exact Model|].
  split; [exact Fixed|].
  eapply symbolic_prepared_two_eigen_open_if_avoiding;
    [exact W|exact Canon|exact Same|exact Prep|exact Factor|
     apply NoDup_nodup|apply NoDup_nodup|exact Avoid].
Qed.

Print Assumptions framed_root_derived_parallel_open_agreement.

(** Для точных производных корневого framed-правила одновременно
    выбираются один scoped-остаток, свежий диапазон eigen-ID и корректные
    фактические свидетели. Те же свидетели дают равенство двух
    параллельных раскрытий, несмотря на различие длины и порядка списков
    кванторов. Свежесть заявляется относительно предъявленного конечного
    списка [avoid]; глобальной границы остатка или окружения нет.

    Результат ещё не является [uniform_back]-покрытием: для произвольной
    обратной цепочки символических кванторов необходимо перенести её
    произвольные свидетели через полученное eigen-раскрытие. *)
Theorem framed_root_derived_fresh_witness_open_agreement :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    ctx (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k initial vs a' d' matching answer
    mid outlevel actual (Sactual : store_normalizes (store actual)) tr
    minimum (avoid : list runtime_term),
    RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
    RS.state_wf actual ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    framed_uniform_plus vs
      (next_id (snd (RP.allocate_fresh level n s))) level ctx B env q
      initial answer mid outlevel answer ->
    RS.executes (RS.RRunning
      (RS.RLeaf ctx env level q (snd (RP.allocate_fresh level n s)))) tr ->
    in_stream (RS.RAnswer actual) tr ->
    represents_below (next_id (snd (RP.allocate_fresh level n s))) answer actual ->
    let alpha := normal_substitution (store actual) Sactual in
    let quant := fun valuation => nodup variable_eq_dec
      (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support valuation env q)
          (SG.symbolic_context_support valuation ctx))
        (RD.list_minus
          (SG.symbolic_goal_support valuation env a' ++
           SG.symbolic_clause_support valuation env d') vs) ++
       filter (fun z => match StoreImpl.lookup z matching with
                        | None => true | Some _ => false end) vs) in
    let matched := RD.sigma_subst_clause
      (fun z => match StoreImpl.lookup z matching with
                | None => LVar z | Some t => t end) d' in
    exists residual base bound ws,
      scoped_instance residual /\ store_model residual (store actual) /\
      (forall v, In v vs -> residual v = LVar v) /\
      minimum <= base /\ Forall (ids_below base) avoid /\
      base + length (quant answer) <= bound /\
      ws = map (fun x => subst_logical
        (symbolic_open_eigen_assignment (quant answer) base (S level))
        (residual x)) (quant alpha) /\
      length ws = length (quant alpha) /\
      Forall (runtime_term_wf bound (S level)) ws /\
      RuleDerivedOpening.pure_open_many ws
        (solution_clause residual
          (RT.translate_clause (RD.close_many (quant alpha)
            (RD.sigma_subst_clause alpha matched)))) =
      RuleDerivedOpening.pure_open_many
        (map (symbolic_open_eigen_assignment (quant answer) base (S level))
          (quant answer))
        (solution_clause symbolic_identity
          (RT.translate_clause (RD.close_many (quant answer)
            (RD.sigma_subst_clause answer matched)))).
Proof.
  intros B level s Sin env ctx q n a d k initial vs a' d' matching answer
    mid outlevel actual Sactual tr minimum avoid
    W ActualWF Canon Same Prep Query Exec Answer Rep.
  cbn zeta.
  destruct (framed_root_derived_body_quantifier_noninterference B level s Sin
    env ctx q n a d k initial vs a' d' matching answer mid outlevel actual
    Sactual tr W Canon Same Prep Query Exec Answer Rep)
    as [residual [Scope [Model [Factor [Fixed Avoid]]]]].
  destruct (symbolic_prepared_actual_quantified_witnesses B level s Sin env ctx
    q n a d k initial vs a' d' matching actual Sactual residual
    (nodup variable_eq_dec
      (RD.list_minus
        (RD.list_minus (SG.symbolic_goal_support answer env q)
          (SG.symbolic_context_support answer ctx))
        (RD.list_minus (SG.symbolic_goal_support answer env a' ++
          SG.symbolic_clause_support answer env d') vs) ++
       filter (fun z => match StoreImpl.lookup z matching with
                        | None => true | Some _ => false end) vs))
    minimum avoid W ActualWF Canon Same Prep Scope)
    as [base [bound [ws [Min [Fresh [Bound [Ws [Len [Witnesses Assign]]]]]]]]].
  exists residual, base, bound, ws.
  split; [exact Scope|]. split; [exact Model|]. split; [exact Fixed|].
  split; [exact Min|]. split; [exact Fresh|]. split; [exact Bound|].
  split; [exact Ws|]. split; [exact Len|]. split; [exact Witnesses|].
  rewrite Ws.
  eapply symbolic_prepared_two_eigen_open_if_avoiding;
    [exact W|exact Canon|exact Same|exact Prep|exact Factor|
     apply NoDup_nodup|apply NoDup_nodup|exact Avoid].
Qed.

Print Assumptions framed_root_derived_fresh_witness_open_agreement.



Print Assumptions symbolic_open_eigen_assignment_list_wf.
