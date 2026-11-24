From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Positions.HMPositionsFamily
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalTelescope HM.Positions.HMPositionsIndexed
  HM.Constraints.HMConstraintsLocalPrincipal
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsObservation
  Unification.Unification Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.

(** * Универсальное покрытие продолжения HM [let] *)

(** В этом разделе фиксируется алгебра общего остатка и форма локального
    правила [let]. Одной композиции подстановок достаточно для переноса
    старого сырого контекста при указанных факторизациях, но она сама не
    заменяет закон его производной. Для последнего далее нужны анализ
    конкретных использований и парная индукция. *)

(** Общая алгебра единого остатка [beta = delta ∘ gamma]. Факторизация и
    совпадение ниже границы относятся ко всем уровням; идентификаторы в
    образах оценок не ограничиваются. *)
Lemma hm_cover_composed_factor :
    forall p rho pi mu delta gamma,
    scoped_instance delta -> scoped_instance gamma ->
    SI.symbolic_factor p rho pi delta ->
    SI.symbolic_factor p pi mu gamma ->
    guided_absorbs gamma mu ->
    let beta := fun x => instance delta (gamma x) in
    scoped_instance beta /\ guided_absorbs beta mu /\
    SI.symbolic_factor p rho mu beta /\ same_below p rho beta.
Proof.
  intros p rho pi mu delta gamma Delta Gamma First Second Abs. cbn zeta.
  assert (Scope : scoped_instance (fun x => instance delta (gamma x))).
  { now apply scoped_instance_compose. }
  assert (AbsBeta : guided_absorbs (fun x => instance delta (gamma x)) mu).
  { intros x. rewrite <- instance_compose, Abs. reflexivity. }
  assert (Factor : SI.symbolic_factor p rho mu
    (fun x => instance delta (gamma x))).
  { intros x X. rewrite <- instance_compose, (Second x X). now apply First. }
  split; [exact Scope|]. split; [exact AbsBeta|]. split; [exact Factor|].
  intros x X. rewrite <- (Factor x X). apply AbsBeta.
Qed.

(** Необобщённый сырой терм со старой поддержкой разделяется с исходной
    оценкой: одна и та же [beta] используется для всех его вхождений. *)
Lemma hm_cover_composed_old_term :
    forall p rho pi mu delta gamma t,
    scoped_instance delta -> scoped_instance gamma ->
    SI.symbolic_factor p rho pi delta ->
    SI.symbolic_factor p pi mu gamma ->
    guided_absorbs gamma mu -> ids_below p t ->
    instance (fun x => instance delta (gamma x)) t = instance rho t.
Proof.
  intros p rho pi mu delta gamma t Delta Gamma First Second Abs Below.
  destruct (hm_cover_composed_factor p rho pi mu delta gamma
    Delta Gamma First Second Abs) as [_ [_ [_ Same]]].
  symmetry. now apply instance_same_below with (n := p).
Qed.

(** Совпадения оценок ниже границы сырой формулы достаточно для переноса
    рангового вывода даже когда граница самого вывода больше. Здесь
    сравниваются помеченные замыкания поточечно, без равенства функций. *)
Lemma hm_cover_ranked_same_raw_bound :
    forall h rank raw_bound proof_bound level ctx B
      (env : environment B) (g : marked_goal B) rho beta,
    context_wf raw_bound level (erase_context ctx) ->
    environment_wf raw_bound level env ->
    goal_wf raw_bound level (erase_goal g) ->
    same_below raw_bound rho beta ->
    ranked_uniform h rank proof_bound level (marked_solution_context rho ctx) B
      (solution_environment rho env) (marked_solution_goal rho g) ->
    ranked_uniform h rank proof_bound level (marked_solution_context beta ctx) B
      (solution_environment beta env) (marked_solution_goal beta g).
Proof.
  intros h rank raw_bound proof_bound level ctx B env g rho beta
    Context Env Goal Same Derivation.
  rewrite <- (proj1 marked_solution_formulas_same_below B g raw_bound level
    rho beta Goal Same).
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact Derivation| |].
  - eapply marked_solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.

(** Для единого [beta = delta ∘ gamma] прежний ранговый вывод переносится
    на [beta] без изменения ранга и высоты до отдельной замены самого
    локального закона. Ограничивается сырой синтаксис, но не образы оценок. *)
Theorem hm_cover_composed_ranked_transport :
    forall h rank old n p proof_bound level ctx B (env : environment B)
      (g : marked_goal B) rho pi mu delta gamma,
    old + n <= p ->
    context_wf old level (erase_context ctx) ->
    environment_wf old level env ->
    goal_wf old level (erase_goal g) ->
    scoped_instance delta -> scoped_instance gamma ->
    SI.symbolic_factor (old + n) rho pi delta ->
    SI.symbolic_factor p pi mu gamma -> guided_absorbs gamma mu ->
    ranked_uniform h rank proof_bound level (marked_solution_context rho ctx) B
      (solution_environment rho env) (marked_solution_goal rho g) ->
    let beta := fun x => instance delta (gamma x) in
    ranked_uniform h rank proof_bound level (marked_solution_context beta ctx) B
      (solution_environment beta env) (marked_solution_goal beta g).
Proof.
  intros h rank old n p proof_bound level ctx B env g rho pi mu delta gamma
    Bound Context Env Goal Delta Gamma First Second Abs Derivation.
  cbn zeta.
  assert (Second' : SI.symbolic_factor (old + n) pi mu gamma).
  { intros x X. apply Second. lia. }
  destruct (hm_cover_composed_factor (old + n) rho pi mu delta gamma
    Delta Gamma First Second' Abs) as [_ [_ [_ Same]]].
  eapply hm_cover_ranked_same_raw_bound; [exact Context|exact Env|exact Goal| |exact Derivation].
  intros x X. apply Same. lia.
Qed.

(** Факторизация до [old+n] переносит любой сырой терм с поддержкой ниже
    [old] из [rho] в последовательное применение [pi] и [delta]. *)
Lemma hm_cover_factor_old_term :
    forall old n rho pi delta t,
    SI.symbolic_factor (old + n) rho pi delta ->
    ids_below old t ->
    instance rho t = instance delta (instance pi t).
Proof.
  intros old n rho pi delta t Factor Below.
  rewrite instance_compose.
  eapply (instance_same_below (old + n)).
  - apply (ids_below_mono old (old + n) t); [lia|exact Below].
  - intros x X. symmetry. now apply Factor.
Qed.

(** Сырой корректный терм в корректном окружении раскрывается ниже [old].
    Если его образ при [pi] — ground HM-выражение, то образ при [rho]
    совпадает с ним буквально. Это следует из факторизации, а не из
    предположения, что произвольные [rho] и [pi] действуют одинаково. *)
Lemma hm_cover_factor_ground_expression :
    forall B (env : environment B) (expr : term B)
      old n level rho pi delta value,
    environment_wf old level env -> formula_term_wf old level expr ->
    SI.symbolic_factor (old + n) rho pi delta ->
    instance pi (instantiate env expr) = value ->
    hm_ground_expression value ->
    instance rho (instantiate env expr) = value.
Proof.
  intros B env expr old n level rho pi delta value Env Expr Factor Value Ground.
  assert (Below : ids_below old (instantiate env expr)).
  { pose proof (instantiate_wf expr env old level (instantiate env expr)
      Expr Env eq_refl) as WF. exact (proj1 WF). }
  rewrite (hm_cover_factor_old_term old n rho pi delta
    (instantiate env expr) Factor Below), Value.
  now apply hm_ground_expression_instance.
Qed.

(** Для реальной цели типизации корректность сырого выражения извлекается
    непосредственно из корректности всей цели. *)
Corollary hm_cover_goal_factor_ground_expression :
    forall B (env : environment B) (expr ns typ : term B)
      old n level rho pi delta value,
    environment_wf old level env ->
    RF.goal_wf old level (RF.GAtom hm_typeof (args3 expr ns typ)) ->
    SI.symbolic_factor (old + n) rho pi delta ->
    instance pi (instantiate env expr) = value ->
    hm_ground_expression value ->
    instance rho (instantiate env expr) = value.
Proof.
  intros B env expr ns typ old n level rho pi delta value
    Env Goal Factor Value Ground.
  cbn [RF.goal_wf args3 formula_term_wf] in Goal.
  destruct Goal as [Expr _].
  eapply hm_cover_factor_ground_expression; eauto.
Qed.

(** Шесть связанных имён тела действительной статической клаузы [type_let]
    после её четырёх программных кванторов, [forall] и [exists]. *)
Definition hm_cover_let_binders (B : Type) : Type :=
  option (option (option (option (option (option B))))).

(** Открытый запрос правила [let]. *)
Definition hm_cover_let_query {B} : RF.goal (hm_cover_let_binders B) :=
  typeof v5 v3 v0.

(** Открытая посылка локального закона [let]. *)
Definition hm_cover_let_premise {B} :
    RF.goal (RF.binders 1 (hm_cover_let_binders B)) :=
  typeof v6 v4 v0.

(** Открытое заключение локального закона [let]. *)
Definition hm_cover_let_binding {B} :
    RF.clause (RF.binders 1 (hm_cover_let_binders B)) :=
  binding_fact v2 v0.

(** Продолжение [let] в среде с новым eigen-именем. *)
Definition hm_cover_let_continuation {B} : RF.goal (hm_cover_let_binders B) :=
  typeof v4 (hcons v1 v3) v2.

(** Два административных шага настоящего [let] дают свежий типовой слот
    и новый eigen-ключ до входа в [rule]. Каноничность предъявляется на
    границе до выделения слота, а не только на последующей границе.
    Этот результат не утверждает свойств matcher или layout. *)
Theorem hm_cover_reachable_let_allocation :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment (option (option (option (option B)))))
      old level alpha rho,
    symbolic_canonical_shape root_old root_alpha ->
    scoped_instance rho ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env old level alpha rho hm_indexed_let_body) ->
    let slot := (S old, S level) in
    let key := (old, S level) in
    let env' := extend_environment (LVar slot)
      (extend_environment (EVar key) env) in
    exists names locals,
      ctx = locals ++ hm_context /\
      hm_family_origin_stack names locals /\ ~ In key names /\
      symbolic_canonical_shape (fst slot) alpha /\
      alpha slot = LVar slot /\
      (forall x, fst x < fst slot -> ~ occurs slot (alpha x)) /\
      instantiate env' v0 = LVar slot /\ env' (Some None) = EVar key /\
      hm_indexed_family e t root_old root_level root_alpha root_rho
        (Guided_indexed_goal _ ctx env' (S (S old)) (S level) alpha rho
          (RF.GRule (typeof v5 v3 v0) 1 (typeof v6 v4 v0)
            (binding_fact v2 v0) (typeof v4 (hcons v1 v3) v2))).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level alpha rho
    Canon Scope Reach. cbn zeta.
  pose proof (hm_family_reachable_input_canonical e t root_old root_level
    root_alpha root_rho Canon _ Reach) as Input.
  cbn [hm_family_input_canonical] in Input.
  destruct (hm_indexed_let_fresh_rhs B ctx env old level alpha rho Input Scope)
    as [First [Second [Fixed Absent]]].
  destruct (hm_family_reachable_position_origin e t root_old root_level
    root_alpha root_rho _ Reach) as [names [locals [Context Origin]]].
  cbn [hm_family_position_context] in Context.
  assert (Fresh : ~ In (old, S level) names).
  { eapply hm_family_reachable_forall_fresh_raw_stack;
      [exact Reach|exact Context|now apply hm_family_origin_is_raw]. }
  exists names, locals. split; [exact Context|].
  split; [exact Origin|]. split; [exact Fresh|].
  split.
  - apply (symbolic_canonical_shape_bound_mono old (S old) alpha); [lia|exact Input].
  - split; [exact Fixed|]. split.
    + intros x X Occurs.
      eapply (Absent x X). now apply occurs_id_in_term_ids in Occurs.
    + split; [reflexivity|]. split; [reflexivity|].
      eapply hm_indexed_step; [|exact Second].
      eapply hm_indexed_step; eauto.
Qed.

(** Фактическая производная [let], включая matcher и полный старый
    контекст, не может связать имя из сохранённого старого списка. Это
    относится к произвольным [mu] и [beta] и не требует ответа поиска. *)
Theorem hm_cover_let_derived_excludes_saved :
    forall B (env : environment (hm_cover_let_binders B))
      old level alpha vs a' d' matching mu beta ctx key names saved_key
      h r bound proof_level mctx ty,
    env (Some None) = EVar key -> ~ In key names -> In saved_key names ->
    RuleSearchCompleteness.symbolic_prepare old level alpha env
      (@hm_cover_let_query B) 1 (@hm_cover_let_premise B)
      (@hm_cover_let_binding B) = Some (vs, a', d', matching) ->
    ~ ranked_uniform_back h r bound proof_level mctx _
      (solution_environment beta env)
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching)
          env (@hm_cover_let_query B) a' d' vs ctx)))
      hm_binding (Con (EVar saved_key) ty).
Proof.
  intros B env old level alpha vs a' d' matching mu beta ctx key names saved_key
    h r bound proof_level mctx ty Key Fresh Member Prepare Back.
  pose proof (hm_type_let_prepared_derived_lexical B env old level alpha
    vs a' d' matching key mu beta ctx Key Prepare) as Fact.
  cbn zeta in Fact.
  apply hm_lexical_fact_tree_keyed in Fact.
  pose proof (hm_environment_keyed_tree_back _ _ _ _ _ _ _ _ _ _ _ Back Fact)
    as [_ [result Equal]].
  assert (key = saved_key) by congruence. subst key. contradiction.
Qed.
