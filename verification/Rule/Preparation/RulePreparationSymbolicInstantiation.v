From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformObservations
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformStructural
  Pure.Uniform.PureUniformLemmaReuse
  Substitution.Substitution Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination.
Require Rule.RuleFormulas Rule.RuleTranslation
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
  Rule.Search.RuleSearchBridge
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Search.Completeness.RuleSearchCompleteness.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RD := RulePreparationDerive.
Module Bridge := RuleReductionSyntacticBridge.
Module Sound := RuleSearchBridge.
Module SG := RulePreparationSymbolicGeneralization.
Module PF := PureFormulas.
Module RP := RulePreparation.
Module RI := RuleInstantiation.
Module DE := RuleDerivedEnvironment.
Module DT := RuleDerivedTelescope.
Module SC := RuleSearchCompleteness.
Module SI := RulePreparationSymbolicInterface.
Module RS := RuleSearch.
Module RSI := RuleSearchInvariants.
Module Sched := RuleSearchScheduling.

(** * Инстанцирование символической секвенции

    Подстановка действует на свободные логические имена, не затрагивая
    связанные имена, в том числе под телескопами вложенных [GRule].
    Каждое замыкание хранит собственный тип имён и собственное окружение. *)

(** Поэлементная подстановка в расширенное замыкание одновременно изменяет
    формулу и его лексическое окружение, сохраняя тип связанных имён. *)
Definition symbolic_solution_closure (rho : variable -> runtime_term)
    (c : RF.closure) : RF.closure :=
  {| RF.closure_binders := RF.closure_binders c;
     RF.closure_clause := RD.sigma_subst_clause rho (RF.closure_clause c);
     RF.closure_env := solution_environment rho (RF.closure_env c) |}.

(** Контекст преобразуется без изменения порядка и кратности замыканий. *)
Definition symbolic_solution_context (rho : variable -> runtime_term)
    (ctx : RF.context) : RF.context :=
  map (symbolic_solution_closure rho) ctx.

(** Перевод одного замыкания коммутирует с подстановкой; равенство
    окружений здесь вычислительное, функциональная экстенсиональность не нужна. *)
Lemma symbolic_translate_solution_closure :
  forall rho c,
    Sound.translate_closure (symbolic_solution_closure rho c) =
    solution_closure rho (Sound.translate_closure c).
Proof.
  intros rho [B d env].
  unfold Sound.translate_closure, symbolic_solution_closure, solution_closure.
  simpl. now rewrite (proj2 Bridge.bridge_translate_sigma_subst).
Qed.


(** Коммутация распространяется на произвольный гетерогенный контекст. *)
Lemma symbolic_translate_solution_context :
  forall rho ctx,
    Sound.translate_context (symbolic_solution_context rho ctx) =
    solution_context rho (Sound.translate_context ctx).
Proof.
  intros rho ctx. unfold Sound.translate_context, symbolic_solution_context,
    solution_context.
  induction ctx as [|c ctx IH]; simpl; [reflexivity|].
  now rewrite symbolic_translate_solution_closure, IH.
Qed.

(** Новая производная уже вычислена по решению запроса [alpha]. Её нельзя
    подставлять повторно: только старый контекст получает [alpha], а новая
    формула сохраняет исходное окружение [env]. *)
Definition symbolic_chosen_context {B}
    (alpha : variable -> runtime_term) matching
    (env : environment B) (q a : RF.goal B) (d : RF.clause B)
    vs (ctx : RF.context) : RF.context :=
  {| RF.closure_binders := B;
     RF.closure_clause := SG.symbolic_derived alpha matching env q a d vs ctx;
     RF.closure_env := env |} :: symbolic_solution_context alpha ctx.

(** Точное равенство следующего контекста после выбора ответа: старые
    замыкания инстанцированы, а новая производная и её окружение оставлены
    как есть. Фактическое наличие ответа этим равенством не утверждается. *)
Lemma symbolic_translate_chosen_context :
  forall B alpha matching (env : environment B) q a d vs ctx,
    Sound.translate_context
      (symbolic_chosen_context alpha matching env q a d vs ctx) =
    {| PF.closure_binders := B;
       PF.closure_clause :=
         RT.translate_clause (SG.symbolic_derived alpha matching env q a d vs ctx);
       PF.closure_env := env |} ::
      solution_context alpha (Sound.translate_context ctx).
Proof.
  intros. unfold symbolic_chosen_context, Sound.translate_context at 1.
  simpl. now rewrite symbolic_translate_solution_context.
Qed.

(** Остаточное решение применяется к каждому компоненту полученной
    секвенции ровно один раз. Таким образом результат локального контракта
    можно читать как вывод секвенции с полным Rule-синтаксисом, пригодной
    для отдельной вложенной подготовки с явно заданной начальной подстановкой. *)
Lemma symbolic_chosen_uniform :
  forall B alpha matching (env : environment B) q a d vs ctx k
    residual bound level,
    uniform bound level
      (solution_context residual
        ({| PF.closure_binders := B;
            PF.closure_clause :=
              RT.translate_clause
                (SG.symbolic_derived alpha matching env q a d vs ctx);
            PF.closure_env := env |} ::
          solution_context alpha (Sound.translate_context ctx))) B
      (solution_environment residual (solution_environment alpha env))
      (solution_goal residual (solution_goal alpha (RT.translate_goal k))) ->
    uniform bound level
      (solution_context residual
        (Sound.translate_context
          (symbolic_chosen_context alpha matching env q a d vs ctx))) B
      (solution_environment residual (solution_environment alpha env))
      (solution_goal residual
        (RT.translate_goal (RD.sigma_subst_goal alpha k))).
Proof.
  intros. rewrite symbolic_translate_chosen_context.
  rewrite (proj1 Bridge.bridge_translate_sigma_subst). assumption.
Qed.


(** Согласование подстановки логических имён и раскрытия связанных имён
    сохраняется под любым числом слоёв телескопа. *)
Lemma symbolic_solution_binders_env :
  forall n B C (f h : B -> term C) rho,
    (forall b, f b = solution_term rho (h b)) ->
    forall b, RP.binders_term_env n f b =
      solution_term rho (RP.binders_term_env n h b).
Proof.
  induction n as [|n IH]; intros B C f h rho Agree b; simpl.
  - apply Agree.
  - apply DE.full_env_solution_lift. apply IH. exact Agree.
Qed.

(** Раскрытие внешних имён коммутирует с подстановкой в полном
    Rule-синтаксисе, включая все четыре компоненты вложенного [GRule]. *)
Lemma symbolic_solution_binders_formulas :
  (forall B (g : RF.goal B) C (f h : B -> term C) rho,
    (forall b, f b = solution_term rho (h b)) ->
    RP.subst_binders_goal f (RD.sigma_subst_goal rho g) =
      RD.sigma_subst_goal rho (RP.subst_binders_goal h g)) /\
  (forall B (d : RF.clause B) C (f h : B -> term C) rho,
    (forall b, f b = solution_term rho (h b)) ->
    RP.subst_binders_clause f (RD.sigma_subst_clause rho d) =
      RD.sigma_subst_clause rho (RP.subst_binders_clause h d)).
Proof.
  apply RF.formula_mutual_ind; intros; simpl;
    try reflexivity;
    try solve [f_equal; eauto using DE.full_env_solution_term,
      DE.full_env_solution_lift, symbolic_solution_binders_env].
Qed.

(** Закрытие окружением учитывает образы связанных имён поточечно; равенства
    функций и функциональная экстенсиональность не используются. *)
Lemma symbolic_close_solution_goal :
  forall B (g : RF.goal B) (env : environment B) rho,
    RP.close_goal (solution_environment rho env) (RD.sigma_subst_goal rho g) =
    RD.sigma_subst_goal rho (RP.close_goal env g).
Proof.
  intros. unfold RP.close_goal.
  apply (proj1 symbolic_solution_binders_formulas).
  intros b. unfold solution_environment.
  symmetry. apply RuleReductionSyntacticMatching.solution_term_runtime.
Qed.

(** Если все имена телескопа неподвижны для [rho], то открытие до и после
    подстановки совпадает. Список может быть произвольной длины: при его
    исчерпании используется неизменная константа по умолчанию. *)
Lemma symbolic_open_telescope_solution :
  (forall n B (g : RF.goal (RF.binders n B)) ts rho,
    (forall t, In t ts -> instance rho t = t) ->
    RI.open_telescope_goal (Cst 0) ts n
      (RD.sigma_subst_goal rho g) =
    RD.sigma_subst_goal rho
      (RI.open_telescope_goal (Cst 0) ts n g)) /\
  (forall n B (d : RF.clause (RF.binders n B)) ts rho,
    (forall t, In t ts -> instance rho t = t) ->
    RI.open_telescope_clause (Cst 0) ts n
      (RD.sigma_subst_clause rho d) =
    RD.sigma_subst_clause rho
      (RI.open_telescope_clause (Cst 0) ts n d)).
Proof.
  split; intros n; induction n as [|n IH]; intros B f ts rho Fix;
    [reflexivity| |reflexivity|];
    cbn [RI.open_telescope_goal RI.open_telescope_clause];
    rewrite <- IH by (intros y Y; apply Fix;
      destruct ts; simpl in *; auto);
    unfold RI.open_goal, RI.open_clause;
    rewrite <- (proj1 DT.rename_open_sigma_subst) ||
      rewrite <- (proj2 DT.rename_open_sigma_subst);
    destruct ts as [|t ts]; simpl in *; try reflexivity;
    rewrite (Fix t (or_introl eq_refl)); reflexivity.
Qed.

(** Подготовка после предварительной подстановки эквивалентна подготовке
    исходной формулы с композицией [initial ∘ alpha], если [alpha] фиксирует
    именно имена, выделяемые этой подготовкой. Совпадает полный результат
    matcher, включая явные тождественные записи его хранилища. Открытые
    формулы результата, в отличие от matcher, преобразуются с помощью
    [alpha]. Равенство функций и идемпотентность не предполагаются. *)
Theorem symbolic_prepare_after_solution :
  forall B old level (initial alpha : variable -> runtime_term)
    (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)),
    (forall x, In x (SC.symbolic_fresh old level n) -> alpha x = LVar x) ->
    SC.symbolic_prepare old level initial (solution_environment alpha env)
      (RD.sigma_subst_goal alpha q) n (RD.sigma_subst_goal alpha a)
      (RD.sigma_subst_clause alpha d) =
    match SC.symbolic_prepare old level
      (fun x => instance initial (alpha x)) env q n a d with
    | Some (vs, a', d', matching) =>
        Some (vs, RD.sigma_subst_goal alpha a',
          RD.sigma_subst_clause alpha d', matching)
    | None => None
    end.
Proof.
  intros B old level initial alpha env q n a d Fix.
  set (vs := SC.symbolic_fresh old level n) in *.
  set (ts := map (fun x => @LVar Empty_set x) vs).
  assert (Fixed : forall t, In t ts -> instance alpha t = t).
  { intros t InT. unfold ts in InT.
    apply in_map_iff in InT as [x [<- InX]]. simpl. now rewrite Fix. }
  pose proof (proj1 symbolic_open_telescope_solution n B a ts alpha Fixed) as A.
  pose proof (proj2 symbolic_open_telescope_solution n B d ts alpha Fixed) as D.
  unfold SC.symbolic_prepare. fold vs. fold ts.
  rewrite A, D, !symbolic_close_solution_goal.
  rewrite !(proj1 Bridge.bridge_sigma_subst_comp).
  destruct (RuleMatchingSyntax.match_goal_full closed_environment
    RP.empty_binder_eq vs
    (RD.sigma_subst_goal (fun x => instance initial (alpha x))
      (RP.close_goal env (RI.open_telescope_goal (Cst 0) ts n a)))
    (RD.sigma_subst_goal (fun x => instance initial (alpha x))
      (RP.close_goal env q)) StoreImpl.empty); reflexivity.
Qed.

(** Тождественная оценка свободных имён. *)
Definition symbolic_identity (x : variable) : runtime_term := LVar x.

(** Тождественная оценка соблюдает уровни. *)
Lemma symbolic_identity_scoped : scoped_instance symbolic_identity.
Proof. intros x. unfold symbolic_identity. simpl. lia. Qed.

(** Пустое хранилище конструктивно нормализуется. *)
Lemma symbolic_empty_normal : store_normalizes StoreImpl.empty.
Proof.
  intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
Qed.

(** Каноническая нормальная подстановка пустого хранилища поточечно
    тождественна. Это следует из единственности наблюдения нормальной формы
    в тождественной модели, а не из равенства функций или доказательств. *)
Lemma symbolic_empty_normal_pointwise :
  forall (S : store_normalizes StoreImpl.empty) x,
    normal_substitution StoreImpl.empty S x = LVar x.
Proof.
  intros S x.
  assert (M : store_model symbolic_identity StoreImpl.empty).
  { intros y t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  pose proof (normal_instance _ _ _ symbolic_identity
    (normal_substitution_correct StoreImpl.empty S x) M) as E.
  unfold symbolic_identity in E.
  simpl in E. rewrite instance_identity in E. symmetry. exact E.
Qed.

(** * Поточечные оценки и продолжение после выбора

    Лексические имена и среды зависимых замыканий остаются неизменными.
    Оценки считаются равными поточечно: равенство функций не требуется. *)

(** Поточечно равные оценки одинаково действуют на синтаксический терм. *)
Lemma symbolic_solution_term_pointwise :
  forall B (t : term B) rho sigma,
    (forall x, rho x = sigma x) ->
    solution_term rho t = solution_term sigma t.
Proof.
  intros B t. induction t; intros rho sigma Eq; simpl; try reflexivity.
  - now rewrite Eq.
  - now rewrite (IHt1 rho sigma Eq), (IHt2 rho sigma Eq).
Qed.

(** Поточечное равенство сохраняется при обходе всех частей вложенного
    [GRule], включая телескоп и тела программных формул. *)
Lemma symbolic_solution_rule_pointwise :
  (forall B (g : RF.goal B) rho sigma,
    (forall x, rho x = sigma x) ->
    RD.sigma_subst_goal rho g = RD.sigma_subst_goal sigma g) /\
  (forall B (d : RF.clause B) rho sigma,
    (forall x, rho x = sigma x) ->
    RD.sigma_subst_clause rho d = RD.sigma_subst_clause sigma d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl;
    try reflexivity;
    try solve [f_equal; eauto using symbolic_solution_term_pointwise].
Qed.

(** [symbolic_prepare] зависит от начальной оценки только через её
    поточечное действие. Результат matcher сравнивается буквально. *)
Lemma symbolic_prepare_initial_pointwise :
  forall B old level rho sigma (env : environment B) q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)),
    (forall x, rho x = sigma x) ->
    SC.symbolic_prepare old level rho env q n a d =
      SC.symbolic_prepare old level sigma env q n a d.
Proof.
  intros B old level rho sigma env q n a d Eq.
  unfold SC.symbolic_prepare.
  rewrite (proj1 symbolic_solution_rule_pointwise _ _ rho sigma Eq).
  rewrite (proj1 symbolic_solution_rule_pointwise _ _ rho sigma Eq).
  reflexivity.
Qed.

(** После инстанцирования секвенции по [alpha] её вложенная подготовка с
    тождественной начальной оценкой даёт тот же matcher, что подготовка
    исходной секвенции с начальной оценкой [alpha]. Свежие имена должны
    быть неподвижны для [alpha]. Возвращаемые открытые формулы при этом
    инстанцируются, а не отождествляются с исходными. *)
Theorem symbolic_prepare_instantiated_identity :
  forall B old level alpha (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)),
    (forall x, In x (SC.symbolic_fresh old level n) -> alpha x = LVar x) ->
    SC.symbolic_prepare old level symbolic_identity
      (solution_environment alpha env) (RD.sigma_subst_goal alpha q) n
      (RD.sigma_subst_goal alpha a) (RD.sigma_subst_clause alpha d) =
    match SC.symbolic_prepare old level alpha env q n a d with
    | Some (vs, a', d', matching) =>
        Some (vs, RD.sigma_subst_goal alpha a',
          RD.sigma_subst_clause alpha d', matching)
    | None => None
    end.
Proof.
  intros. rewrite symbolic_prepare_after_solution by exact H.
  rewrite (symbolic_prepare_initial_pointwise B old level
    (fun x => instance symbolic_identity (alpha x)) alpha env q n a d).
  - reflexivity.
  - intro x. apply instance_identity.
Qed.

(** * Два представления продолжения

    Для вложенной подготовки важно различать исходное представление узла,
    где [alpha] передаётся как начальная оценка, и представление доказательства,
    где [alpha] уже применена к прежнему контексту, цели и окружению.
    Производная в обоих представлениях хранится уже готовой и потому не
    подвергается этому применению второй раз. *)

(** Пара представлений одного продолжения и его явная начальная оценка.
    Среды [B] и среды отдельных замыканий контекста независимы. *)
Record symbolic_continuation_view (B : Type) := {
  (** Синтаксический контекст для подготовки следующего узла. *)
  view_source_context : RF.context;
  (** Контекст после однократной подстановки для чистого вывода. *)
  view_proof_context : RF.context;
  (** Исходное лексическое окружение следующей цели. *)
  view_source_env : environment B;
  (** Окружение после однократного применения оценки ответа. *)
  view_proof_env : environment B;
  (** Исходная цель продолжения. *)
  view_source_goal : RF.goal B;
  (** Цель после однократной подстановки. *)
  view_proof_goal : RF.goal B;
  (** Оценка, подаваемая в следующую символическую подготовку. *)
  view_initial : variable -> runtime_term
}.

(** В продолжении исходный контекст расширяется производной, а в
    представлении вывода подстановка действует только на старый контекст.
    Имена [matching] заданы частичной функцией без состояния поиска. *)
Definition symbolic_continuation_after {B}
    (alpha : variable -> runtime_term) matching
    (ctx : RF.context) (env : environment B) (q a : RF.goal B)
    (d : RF.clause B) vs (k : RF.goal B) : symbolic_continuation_view B :=
  let derived :=
    {| RF.closure_binders := B;
       RF.closure_clause := SG.symbolic_derived alpha matching env q a d vs ctx;
       RF.closure_env := env |} in
  {| view_source_context := derived :: ctx;
     view_proof_context :=
       symbolic_chosen_context alpha matching env q a d vs ctx;
     view_source_env := env;
     view_proof_env := solution_environment alpha env;
     view_source_goal := k;
     view_proof_goal := RD.sigma_subst_goal alpha k;
     view_initial := alpha |}.

(** Следующая начальная оценка буквально равна выбранной оценке ответа;
    контекст для вывода строится отдельно, и производная не нормализуется
    повторно. Равенство оценок здесь определительное. *)
Lemma symbolic_continuation_after_exact :
  forall B alpha matching (ctx : RF.context) (env : environment B)
    (q a : RF.goal B) (d : RF.clause B) vs k,
    let v := symbolic_continuation_after alpha matching ctx env q a d vs k in
    view_initial B v = alpha /\
    view_source_context B v =
      {| RF.closure_binders := B;
         RF.closure_clause := SG.symbolic_derived alpha matching env q a d vs ctx;
         RF.closure_env := env |} :: ctx /\
    view_proof_context B v =
      symbolic_chosen_context alpha matching env q a d vs ctx.
Proof. intros; repeat split; reflexivity. Qed.

(** Вложенная подготовка источника с [alpha] согласуется с подготовкой
    инстанцированного представления с тождественной оценкой. Эта лемма
    не отождествляет два контекста, не предполагает ответ поиска и не
    переписывает уже вычисленную производную. *)
Lemma symbolic_continuation_nested_prepare :
  forall B alpha matching (ctx : RF.context) (env : environment B)
    (q a : RF.goal B) (d : RF.clause B) vs
    old level (nested_q : RF.goal B) n
    (nested_a : RF.goal (RF.binders n B))
    (nested_d : RF.clause (RF.binders n B)) nested_k,
    (forall x, In x (SC.symbolic_fresh old level n) -> alpha x = LVar x) ->
    let v := symbolic_continuation_after alpha matching ctx env q a d vs
      (RF.GRule nested_q n nested_a nested_d nested_k) in
    SC.symbolic_prepare old level symbolic_identity (view_proof_env B v)
      (RD.sigma_subst_goal alpha nested_q) n
      (RD.sigma_subst_goal alpha nested_a)
      (RD.sigma_subst_clause alpha nested_d) =
    match SC.symbolic_prepare old level (view_initial B v) (view_source_env B v)
      nested_q n nested_a nested_d with
    | Some (fresh, opened_a, opened_d, m) =>
        Some (fresh, RD.sigma_subst_goal alpha opened_a,
          RD.sigma_subst_clause alpha opened_d, m)
    | None => None
    end.
Proof.
  intros. cbn [symbolic_continuation_after].
  apply symbolic_prepare_instantiated_identity. exact H.
Qed.

(** * Подготовка с уже вычисленным окружением

    Оценка [initial] применяется к свободным логическим именам синтаксиса.
    Окружение [evaluated] уже содержит значения связанных имён и потому
    раскрывается после этой подстановки. Сам полный matcher и его внутреннее
    пустое хранилище остаются без изменений. *)

(** Подготовка при явно вычисленном лексическом окружении. Телескоп
    открывается до синтаксической подстановки, как в [symbolic_prepare];
    открытые формулы и само хранилище matcher возвращаются без изменений. *)
Definition symbolic_prepare_evaluated {B} (old level : nat)
    (initial : variable -> runtime_term) (evaluated : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) :=
  let vs := SC.symbolic_fresh old level n in
  let ts := map (fun x => LVar x) vs in
  let a' := RI.open_telescope_goal (Cst 0) ts n a in
  let d' := RI.open_telescope_clause (Cst 0) ts n d in
  match RuleMatchingSyntax.match_goal_full closed_environment RP.empty_binder_eq
    vs (RP.close_goal evaluated (RD.sigma_subst_goal initial a'))
    (RP.close_goal evaluated (RD.sigma_subst_goal initial q))
    StoreImpl.empty with
  | Some matching => Some (vs, a', d', matching)
  | None => None
  end.

(** При реально вычисленном из исходной среды окружении новый интерфейс
    буквально совпадает со старым: используется та же пара закрытых целей
    и ровно тот же полный matcher, включая его результат. *)
Lemma symbolic_prepare_evaluated_source :
  forall B old level initial (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)),
    symbolic_prepare_evaluated old level initial
      (solution_environment initial env) q n a d =
    SC.symbolic_prepare old level initial env q n a d.
Proof.
  intros. unfold symbolic_prepare_evaluated, SC.symbolic_prepare.
  now rewrite !symbolic_close_solution_goal.
Qed.

(** Уже вычисленный свидетель добавляется непосредственно к вычисленному
    окружению; никакого прообраза свидетеля относительно [initial] здесь
    не выбирается. Это применимо и к телу цели, и к телу программного
    квантора обратной цепочки. *)
Definition symbolic_evaluated_extend {B} (initial : variable -> runtime_term)
    (env : environment B) (witness : runtime_term) : environment (option B) :=
  extend_environment witness (solution_environment initial env).

(** Новый связанный лист обозначает ровно переданный свидетель. *)
Lemma symbolic_evaluated_extend_new :
  forall B initial (env : environment B) witness,
    symbolic_evaluated_extend initial env witness None = witness.
Proof. reflexivity. Qed.

(** Прежние связанные листья подвергаются исходной подстановке ровно один раз. *)
Lemma symbolic_evaluated_extend_old :
  forall B initial (env : environment B) witness b,
    symbolic_evaluated_extend initial env witness (Some b) =
      instance initial (env b).
Proof. reflexivity. Qed.

(** Последующее остаточное решение применяется к свидетелю только тогда,
    когда оно явно применяется ко всему расширенному окружению. Равенство
    формулируется поточечно и не требует функциональной экстенсиональности. *)
Lemma symbolic_evaluated_extend_residual :
  forall B initial residual (env : environment B) witness x,
    solution_environment residual (symbolic_evaluated_extend initial env witness)
      x =
    extend_environment (instance residual witness)
      (solution_environment residual (solution_environment initial env)) x.
Proof. intros B initial residual env witness [b|]; reflexivity. Qed.

(** При фактической успешной подготовке и окружении, вычисленном из её
    исходного окружения канонической подстановкой, интерфейс вычисленного
    окружения возвращает буквально тот же matcher и те же открытые формулы.
    В отличие от чистых определений, эта лемма явно упоминает состояние
    реализации и не постулирует существование ответа. *)
Lemma symbolic_prepare_evaluated_actual :
  forall B level s (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs a' d' matching prepared,
    RP.prepare level s S env q n a d =
      Some (vs, a', d', matching, prepared) ->
    symbolic_prepare_evaluated (next_id s) level
      (normal_substitution (store s) S)
      (solution_environment (normal_substitution (store s) S) env) q n a d =
      Some (vs, a', d', matching).
Proof.
  intros. rewrite symbolic_prepare_evaluated_source.
  eapply SC.symbolic_prepare_prepare; exact H.
Qed.
