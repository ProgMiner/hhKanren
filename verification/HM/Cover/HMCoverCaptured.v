From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Cover.HMCoverGeneralization
  HM.Cover.HMCover HM.Cover.HMCoverResidual
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationDerive
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleInstantiation Rule.Preparation.RulePreparationSymbolicInterface.
Require Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport.
Require Rule.Preparation.RulePreparationSymbolic.

Module SG := RulePreparationSymbolicGeneralization.
Module RD := RulePreparationDerive.
Module SC := RuleSearchCompletenessSymbolic.
Module RI := RuleInstantiation.
Module SI := RulePreparationSymbolicInterface.

(** * Захваченные имена открытого HM-закона *)

(** Общая формула захвата из предыдущего раздела специализируется к
    открытому закону [let]. Пустота захваченной поддержки ниже зависит от
    ground-правой части, жёсткого списка имён и eigen-ключа, а также от
    принадлежности фиксированного свежего имени телескопу. Она не является
    свойством произвольного открытого закона. *)

(** Ground-выражение HM не содержит свободных логических имён. *)
Lemma hm_cover_ground_expression_logical_empty :
    forall t, hm_ground_expression t -> term_logical_support t = [].
Proof.
  unfold term_logical_support.
  intros t Ground. induction Ground;
    cbn [hint hbool hvar hlam happ hpair hlet term_fold] in *;
    try reflexivity; try now rewrite ?IHGround, ?IHGround1, ?IHGround2.
  induction i; cbn [hm_index hzero hsucc term_fold] in *;
    [reflexivity|exact IHi].
Qed.

(** Список eigen-имён исходной лексической среды не содержит логических
    переменных, независимо от уровней его ключей. *)
Lemma hm_cover_names_logical_empty :
    forall names, term_logical_support (hm_names names) = [].
Proof.
  unfold term_logical_support.
  induction names; cbn [hm_names hnil hcons term_fold] in *; auto.
Qed.

(** У открытого закона с ground RHS, жёсткими именами среды и жёстким
    eigen-ключом единственный логический порт посылки и заключения —
    явно выделенный телескопом [v]. После его исключения captured пуст.
    Это утверждение не использует matcher и не отождествляет свежий [v]
    со старым выходным слотом до применения matcher. *)
Theorem hm_cover_open_let_captured_empty :
    forall B (env : environment B) (expr names key : B) v vs
      (mu : variable -> runtime_term) ground saved eigen,
    In v vs ->
    mu v = LVar v ->
    subst_logical mu (env expr) = ground ->
    hm_ground_expression ground ->
    subst_logical mu (env names) = hm_names saved ->
    env key = EVar eigen ->
    hm_cover_captured mu env
      (typeof (BVar expr) (BVar names) (LVar v))
      (binding_fact (BVar key) (LVar v)) vs = [].
Proof.
  intros B env expr names key v vs mu ground saved eigen
    InVS Fresh Expr Ground Names Key.
  assert (GroundSupport : term_logical_support ground = []).
  { now apply hm_cover_ground_expression_logical_empty. }
  assert (NamesSupport : term_logical_support (hm_names saved) = []).
  { apply hm_cover_names_logical_empty. }
  destruct (hm_cover_captured mu env
    (typeof (BVar expr) (BVar names) (LVar v))
    (binding_fact (BVar key) (LVar v)) vs) as [|x tail] eqn:CapturedList;
    [reflexivity|].
  assert (Captured : In x (hm_cover_captured mu env
    (typeof (BVar expr) (BVar names) (LVar v))
    (binding_fact (BVar key) (LVar v)) vs)).
  { rewrite CapturedList. now left. }
  exfalso.
  unfold hm_cover_captured in Captured.
  apply RD.list_minus_spec in Captured as [Used Absent].
  unfold typeof, binding_fact, args3 in Used.
  cbn [SG.symbolic_goal_support SG.symbolic_clause_support
    RuleSupport.goal_support_by RuleSupport.clause_support_by
    RuleSupport.term_support_by term_fold] in Used.
  cbv beta in Used.
  rewrite Expr, Names, Key, Fresh in Used.
  cbn [subst_logical term_logical_support term_fold] in Used.
  rewrite GroundSupport, NamesSupport in Used.
  simpl in Used. destruct Used as [Equal|[Equal|[]]];
    subst x; contradiction.
Qed.

(** Успешная символическая подготовка действительного одноарного правила
    раскрывает ровно его свежий слот, сохраняя сырые внешние поля. *)
Lemma hm_cover_prepare_let_open_exact :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    vs = [(old, level)] /\
    a' = typeof v5 v3 (LVar (old, level)) /\
    d' = binding_fact v1 (LVar (old, level)).
Proof.
  intros B env old level alpha vs a' d' matching Prepare.
  unfold RulePreparationSymbolic.symbolic_prepare in Prepare.
  match type of Prepare with
  | context [match ?run with Some _ => _ | None => _ end] =>
      destruct run eqn:Match
  end; try discriminate.
  inversion Prepare; subst.
  cbn [Terms.variable_block RI.open_layers
    RI.open_goal RI.open_clause RI.rename_open_goal RI.rename_open_clause
    Terms.term_fold hm_cover_let_premise hm_cover_let_binding
    typeof binding_fact args3 v0 v1 v2 v3 v4 v5 v6].
  unfold Terms.variable_block. cbn [seq map lift_runtime].
  unfold typeof, binding_fact, args3, v1, v3, v5.
  simpl. now rewrite Nat.add_0_r.
Qed.

(** Для действительно подготовленных [a', d'] при ground RHS и сохранённых
    eigen-именах лексической среды множество captured пусто. Свежая
    переменная телескопа фиксируется покрывающей [mu] и удаляется из
    поддержки до вычисления обобщения. *)
Theorem hm_cover_prepared_let_captured_empty :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu ground saved eigen,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    mu (old, level) = LVar (old, level) ->
    subst_logical mu (apply_bound_env env v5) = ground ->
    hm_ground_expression ground ->
    subst_logical mu (apply_bound_env env v3) = hm_names saved ->
    env (Some None) = EVar eigen ->
    hm_cover_captured mu env a' d' vs = [].
Proof.
  intros B env old level alpha vs a' d' matching mu ground saved eigen
    Prepare Fresh Expr Ground Names Key.
  destruct (hm_cover_prepare_let_open_exact B env old level alpha vs a' d'
    matching Prepare) as (Slots & Premise & Binding).
  subst vs a' d'.
  eapply hm_cover_open_let_captured_empty
    with (expr := Some (Some (Some (Some (Some None)))))
      (names := Some (Some (Some None))) (key := Some None)
      (ground := ground) (saved := saved) (eigen := eigen).
  - now left.
  - exact Fresh.
  - exact Expr.
  - exact Ground.
  - exact Names.
  - exact Key.
Qed.

(** Поглощение входной [alpha] на старых ID сохраняет фактический список
    eigen-имён среды при покрывающей [mu]. Образы старых имён не обязаны
    быть ограниченными по идентификаторам. *)
Lemma hm_cover_factor_saved_names :
    forall t old alpha mu saved,
    ids_below old t ->
    SI.symbolic_factor old mu alpha mu ->
    subst_logical alpha t = hm_names saved ->
    subst_logical mu t = hm_names saved.
Proof.
  intros t old alpha mu saved Below Factor Names.
  assert (Same : subst_logical mu (subst_logical alpha t) = subst_logical mu t).
  { rewrite subst_logical_compose.
    apply subst_logical_same_below with (n := old); [exact Below|exact Factor]. }
  rewrite Names, hm_names_instance in Same. symmetry. exact Same.
Qed.

(** В достижимом интерфейсе свежая рамка фиксирует единственное имя
    подготовленного телескопа, а факторизация сохраняет сырую среду имён.
    Поэтому пустота captured следует без дополнительной гипотезы о ней. *)
Corollary hm_cover_prepared_let_fresh_captured_empty :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu ground saved eigen,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    guided_fresh_frame old 1 level mu ->
    SI.symbolic_factor old mu alpha mu ->
    ids_below old (apply_bound_env env v3) ->
    subst_logical alpha (apply_bound_env env v3) = hm_names saved ->
    subst_logical mu (apply_bound_env env v5) = ground ->
    hm_ground_expression ground ->
    env (Some None) = EVar eigen ->
    hm_cover_captured mu env a' d' vs = [].
Proof.
  intros B env old level alpha vs a' d' matching mu ground saved eigen
    Prepare Fresh Factor Bound Names Expr Ground Key.
  eapply hm_cover_prepared_let_captured_empty; [exact Prepare| |exact Expr|
    exact Ground| |exact Key].
  - apply (proj1 Fresh). unfold Terms.variable_block. simpl.
    rewrite Nat.add_0_r. now left.
  - eapply hm_cover_factor_saved_names; eauto.
Qed.

(** Выходной слот действительно входит в поддержку исходного запроса
    типизации: это полное имя после [mu], а не только его ID. *)
Lemma hm_cover_let_query_slot_support :
    forall B (env : environment (hm_cover_let_binders B)) mu slot x,
    apply_bound_env env v0 = LVar slot ->
    In x (term_logical_support (mu slot)) ->
    In x (SG.symbolic_goal_support mu env (@hm_cover_let_query B)).
Proof.
  intros B env mu slot x Output Used.
  unfold hm_cover_let_query, typeof, args3.
  cbn [SG.symbolic_goal_support RuleSupport.goal_support_by
    RuleSupport.term_support_by v0 term_fold].
  cbn [apply_bound_env v0] in Output.
  rewrite Output. simpl.
  apply in_or_app. right. apply in_or_app. now right.
Qed.

(** В действительном подготовленном [let] всякое необобщённое имя образа
    выходного слота происходит из полного старого контекста: альтернативу
    captured исключает предыдущая теорема. *)
Theorem hm_cover_let_nonquantified_slot_context :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu ground saved eigen slot ctx x,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    guided_fresh_frame old 1 level mu ->
    SI.symbolic_factor old mu alpha mu ->
    ids_below old (apply_bound_env env v3) ->
    subst_logical alpha (apply_bound_env env v3) = hm_names saved ->
    subst_logical mu (apply_bound_env env v5) = ground ->
    hm_ground_expression ground ->
    env (Some None) = EVar eigen ->
    apply_bound_env env v0 = LVar slot ->
    In x (term_logical_support (mu slot)) ->
    ~ In x (hm_cover_quantified mu
      (fun y => StoreImpl.lookup y matching) env (@hm_cover_let_query B)
      a' d' vs ctx) ->
    In x (SG.symbolic_context_support mu ctx).
Proof.
  intros B env old level alpha vs a' d' matching mu ground saved eigen slot ctx x
    Prepare Fresh Factor Bound Names Expr Ground Key Output Used NotQuantified.
  pose proof (hm_cover_prepared_let_fresh_captured_empty B env old level alpha
    vs a' d' matching mu ground saved eigen Prepare Fresh Factor Bound Names Expr
    Ground Key) as Empty.
  destruct (hm_cover_nonquantified_query_origin _ mu
    (fun y => StoreImpl.lookup y matching) env (@hm_cover_let_query B)
    a' d' vs ctx x) as [Context|Captured].
  - eapply hm_cover_let_query_slot_support; eauto.
  - exact NotQuantified.
  - exact Context.
  - now rewrite Empty in Captured.
Qed.

(** Действительная производная после точного matcher закрывает атом с
    внешним связанным ключом и типом [mu slot]. Список закрываемых имён
    остаётся буквально тем, который вычислен из полного контекста. *)
Lemma hm_cover_prepared_derived_binding_exact :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu slot ctx,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching) env
      (@hm_cover_let_query B) a' d' vs ctx =
    RD.close_many
      (hm_cover_quantified mu (fun x => StoreImpl.lookup x matching) env
        (@hm_cover_let_query B) a' d' vs ctx)
      (binding_fact v1 (lift_runtime (mu slot))).
Proof.
  intros B env old level alpha vs a' d' matching mu slot ctx Prepare Matcher.
  rewrite hm_cover_symbolic_derived_exact.
  destruct (hm_cover_prepare_let_open_exact B env old level alpha vs a' d'
    matching Prepare) as (Slots & Premise & Binding).
  assert (Match : StoreImpl.lookup (old, level) matching = Some (LVar slot)).
  { apply Matcher. rewrite Slots. now left. }
  rewrite Binding. cbn [binding_fact RD.sigma_subst_clause solution_term v1].
  rewrite Match. cbn [solution_term].
  rewrite RuleReductionSyntacticMatchTransport.solution_term_lift_runtime.
  cbn [subst_logical]. reflexivity.
Qed.
