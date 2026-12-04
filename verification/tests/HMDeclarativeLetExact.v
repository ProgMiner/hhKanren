From Stdlib Require Import List Arith Lia.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Reduction.Symbolic.RuleReductionSymbolicSupport
  tests.RuleReductionSymbolicSupportOpening
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Cover.HMCover HM.Cover.HMCoverGeneralization
  HM.Cover.HMCoverCaptured HM.Cover.HMCoverOpening
  Rule.Reduction.Ranked.RuleReductionRankedUniform Rule.Derived.RuleDerivedWitnesses.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.
Require Import Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.
Import ListNotations.
Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.
Module SI := RulePreparationSymbolicInterface.

(** * Буквальная производная let при заданной подготовке *)

(** Свободные имена старого контекста используют единую [beta] при каждом
    инстанцировании, если выделенный телескоп не пересекается с контекстом. *)
Lemma hm_cover_parallel_context_fixed :
    forall B mu matching (env : environment B) q a d vs ctx beta witness x,
    (forall y, In y vs -> ~ In y (SG.symbolic_context_support mu ctx)) ->
    In x (SG.symbolic_context_support mu ctx) ->
    hm_cover_parallel (hm_cover_quantified mu matching env q a d vs ctx)
      beta witness x = beta x.
Proof.
  intros B mu matching env q a d vs ctx beta witness x Disjoint Context.
  unfold hm_cover_parallel. destruct (in_dec variable_eq_dec x
    (hm_cover_quantified mu matching env q a d vs ctx)) as [Quantified|Not].
  - destruct (hm_cover_quantified_context_overlap B mu matching env q a d vs ctx x
      Context Quantified) as [InVS _].
    exfalso. exact (Disjoint x InVS Context).
  - reflexivity.
Qed.

(** При тождественной оценке поддержка корректного контекста лежит
    ниже исходной границы, включая зависимые окружения его замыканий. *)
Lemma hm_cover_context_identity_support_below :
    forall ctx old level,
    RF.context_wf old level ctx ->
    Forall (fun x => fst x < old)
      (SG.symbolic_context_support symbolic_identity ctx).
Proof.
  intros ctx old level WF.
  unfold SG.symbolic_context_support.
  induction WF as [|c ctx [Env Clause] Tail IH]; simpl.
  - constructor.
  - apply Forall_app. split; [|exact IH].
    eapply (proj2 symbolic_formula_support_canonical_below);
      [exact Clause|exact Env|apply symbolic_identity_canonical_shape].
Qed.

(** Свежий телескоп правила не встречается в поддержке всего старого
    контекста после любого канонического ответа, удовлетворяющего frame.
    Ограничиваются сырой контекст и старые аргументы [mu], но не образы
    произвольной остаточной оценки. *)
Theorem hm_cover_fresh_frame_context_disjoint :
    forall ctx old level count mu,
    RF.context_wf old level ctx ->
    guided_fresh_frame old count level mu ->
    forall v, In v (variable_block old level count) ->
      ~ In v (SG.symbolic_context_support mu ctx).
Proof.
  intros ctx old level count mu WF [_ Frame] v Fresh Member.
  pose proof (hm_cover_context_identity_support_below ctx old level WF) as Below.
  assert (Factor : RulePreparationSymbolicInterface.symbolic_factor old
    mu symbolic_identity mu).
  { intros x _. reflexivity. }
  rewrite (symbolic_context_support_bounded_factor ctx old level
    mu symbolic_identity mu WF Factor) in Member.
  apply in_flat_map in Member. destruct Member as [x [InOld InImage]].
  apply Forall_forall with (x := x) in Below; [|exact InOld].
  eapply (Frame x v Below Fresh).
  now apply (proj1 (Terms.runtime_support_occurs _ _)).
Qed.

(** При реальном [fresh_frame] все свободные имена старого контекста
    сохраняют единую остаточную оценку при каждом раскрытии [Dμ]. *)
Corollary hm_cover_parallel_old_context_fixed :
    forall B (env : environment B) ctx old level count mu matching
      q a d beta witness x,
    RF.context_wf old level ctx -> guided_fresh_frame old count level mu ->
    In x (SG.symbolic_context_support mu ctx) ->
    hm_cover_parallel
      (hm_cover_quantified mu matching env q a d
        (variable_block old level count) ctx) beta witness x = beta x.
Proof.
  intros B env ctx old level count mu matching q a d beta witness x WF Frame X.
  eapply hm_cover_parallel_context_fixed; [|exact X].
  intros y Y. eapply hm_cover_fresh_frame_context_disjoint; eauto.
Qed.

(** Для фактического результата подготовки и любого ответа с [fresh_frame]
    свободные имена полного старого контекста разделяют одну [beta] при
    любых индивидуальных свидетелях обобщения. *)
Theorem hm_cover_prepared_parallel_old_context :
    forall B old level alpha (env : environment B) (q : RF.goal B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      vs a' d' matching ctx mu beta witness x,
    symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    RF.context_wf old level ctx -> guided_fresh_frame old n level mu ->
    In x (SG.symbolic_context_support mu ctx) ->
    hm_cover_parallel
      (hm_cover_quantified mu (fun y => StoreImpl.lookup y matching)
        env q a' d' vs ctx) beta witness x = beta x.
Proof.
  intros B old level alpha env q n a d vs a' d' matching ctx mu beta witness x
    Prepare WF Frame X.
  pose proof (hm_cover_prepare_fresh_names B old level alpha env q n a d
    vs a' d' matching Prepare) as Names. subst vs.
  eapply hm_cover_parallel_old_context_fixed; eauto.
Qed.

(** Для действительного открытого [let] и записанного matcher точный список
    кванторов получается из свободных имён типа слота вычитанием поддержки
    образа полного старого контекста. Ground-выражение и сохранённые имена
    не добавляют поддержки; свежий телескоп не добавляется повторно. *)
Theorem hm_declarative_let_quantified_exact :
  forall B (env : environment (hm_cover_let_binders B)) old level alpha
    vs a' d' matching mu ground saved eigen slot ctx,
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
  (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
  hm_cover_quantified mu (fun y => StoreImpl.lookup y matching)
    env (@hm_cover_let_query B) a' d' vs ctx =
  nodup variable_eq_dec
    (RD.list_minus (term_logical_support (mu slot))
      (SG.symbolic_context_support mu ctx)).
Proof.
  intros B env old level alpha vs a' d' matching mu ground saved eigen slot ctx
    Prepare Fresh Factor Bound Names Expr Ground Key Slot Matcher.
  pose proof (hm_cover_prepared_let_fresh_captured_empty B env old level alpha
    vs a' d' matching mu ground saved eigen Prepare Fresh Factor Bound Names Expr
    Ground Key) as Captured.
  pose proof (hm_cover_factor_saved_names (apply_bound_env env v3) old alpha mu saved
    Bound Factor Names) as Saved.
  assert (Query : SG.symbolic_goal_support mu env (@hm_cover_let_query B) =
      term_logical_support (mu slot)).
  { unfold hm_cover_let_query, typeof, args3.
    cbn [SG.symbolic_goal_support RuleSupport.goal_support_by
      RuleSupport.term_support_by v5 v3 v0 term_fold].
    cbn [apply_bound_env v5] in Expr.
    cbn [apply_bound_env v3] in Saved.
    cbn [apply_bound_env v0] in Slot.
    rewrite Expr, Saved, Slot.
    cbn [subst_logical].
    rewrite (hm_cover_ground_expression_logical_empty ground Ground),
      hm_cover_names_logical_empty.
    reflexivity. }
  assert (Remain : filter
    (fun x => match StoreImpl.lookup x matching with
              | None => true | Some _ => false end) vs = []).
  { destruct (filter
      (fun x => match StoreImpl.lookup x matching with
                | None => true | Some _ => false end) vs) as [|x xs]
      eqn:F; [reflexivity|].
    assert (In x (filter
      (fun x => match StoreImpl.lookup x matching with
                | None => true | Some _ => false end) vs)) as X.
    { rewrite F. now left. }
    apply filter_In in X as [InVS Present].
    rewrite (Matcher x InVS) in Present. discriminate. }
  unfold hm_cover_quantified. rewrite Captured, Query, Remain, app_nil_r.
  assert (MinusNil : forall xs, RD.list_minus xs [] = xs).
  { intro xs. induction xs as [|x xs IH]; [reflexivity|].
    unfold Utils.list_minus in *. cbn in *. now rewrite IH. }
  now rewrite MinusNil.
Qed.

(** При реальной подготовке и свежей рамке все свободные имена старого
    контекста сохраняют общую оценку при любом выборе свидетелей. *)
Theorem hm_declarative_let_old_context_preserved :
  forall B old level alpha (env : environment (hm_cover_let_binders B))
    vs a' d' matching ctx mu beta witness x,
  RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
    (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
      Some (vs, a', d', matching) ->
  RF.context_wf old level ctx -> guided_fresh_frame old 1 level mu ->
  In x (SG.symbolic_context_support mu ctx) ->
  hm_cover_parallel
    (hm_cover_quantified mu (fun y => StoreImpl.lookup y matching)
      env (@hm_cover_let_query B) a' d' vs ctx) beta witness x = beta x.
Proof. intros; eapply hm_cover_prepared_parallel_old_context; eauto. Qed.

(** Буквальная производная закрывает атом связывания именно этим списком;
    запись matcher существенна даже в случае тождественного образа. *)
Corollary hm_declarative_let_derived_exact :
  forall B (env : environment (hm_cover_let_binders B)) old level alpha
    vs a' d' matching mu ground saved eigen slot ctx,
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
  (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
  SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching) env
    (@hm_cover_let_query B) a' d' vs ctx =
  RD.close_many
    (nodup variable_eq_dec
      (RD.list_minus (term_logical_support (mu slot))
        (SG.symbolic_context_support mu ctx)))
    (binding_fact v1 (lift_runtime (mu slot))).
Proof.
  intros B env old level alpha vs a' d' matching mu ground saved eigen slot ctx
    Prepare Fresh Factor Bound Names Expr Ground Key Slot Matcher.
  rewrite (hm_cover_prepared_derived_binding_exact B env old level alpha
    vs a' d' matching mu slot ctx Prepare Matcher).
  rewrite (hm_declarative_let_quantified_exact B env old level alpha
    vs a' d' matching mu ground saved eigen slot ctx Prepare Fresh Factor Bound
    Names Expr Ground Key Slot Matcher).
  reflexivity.
Qed.
