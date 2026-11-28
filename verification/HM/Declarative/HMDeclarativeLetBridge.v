From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Cover.HMCover HM.Cover.HMCoverGeneralization
  HM.Cover.HMCoverCaptured HM.Cover.HMCoverOpening
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Derived.RuleDerivedWitnesses
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompleteness
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompleteness.
Module SI := RulePreparationSymbolicInterface.

(** * Фактическое обобщение локального закона [let]

    Здесь используется полный сохранённый контекст FOHH. Вычитание его
    поддержки — операционный аналог вычитания свободных имён Γ при [Gen];
    отождествлять их можно только через представление окружения. Равенства
    списков учитывают порядок и кратность до применения [nodup]. *)

(** Для действительного открытого [let] и записанного matcher точный список
    кванторов получается из свободных имён типа слота вычитанием поддержки
    образа полного старого контекста. Ground-выражение и сохранённые имена
    не добавляют поддержки; свежий телескоп не добавляется повторно. *)
Theorem hm_declarative_let_quantified_exact :
  forall B (env : environment (hm_cover_let_binders B)) old level alpha
    vs a' d' matching mu ground saved eigen slot ctx,
  SC.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
    (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
      Some (vs, a', d', matching) ->
  guided_fresh_frame old 1 level mu ->
  SI.symbolic_factor old mu alpha mu ->
  ids_below old (instantiate env v3) ->
  instance alpha (instantiate env v3) = hm_names saved ->
  instance mu (instantiate env v5) = ground ->
  hm_ground_expression ground ->
  env (Some None) = EVar eigen ->
  instantiate env v0 = LVar slot ->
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
  pose proof (hm_cover_factor_saved_names (instantiate env v3) old alpha mu saved
    Bound Factor Names) as Saved.
  assert (Query : SG.symbolic_goal_support mu env (@hm_cover_let_query B) =
      term_logical_support (mu slot)).
  { unfold hm_cover_let_query, typeof, args3.
    cbn [SG.symbolic_goal_support SG.symbolic_term_support].
    cbn [instantiate v5] in Expr.
    cbn [instantiate v3] in Saved.
    cbn [instantiate v0] in Slot.
    cbn [v5 v3 v0 SG.symbolic_term_support].
    rewrite Expr, Saved, Slot.
    simpl.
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
    unfold RD.list_minus in *. cbn in *. now rewrite IH. }
  now rewrite MinusNil.
Qed.

(** Любые допустимые индивидуальные свидетели открывают закрытую голову
    в произвольном позднем мире; остальные имена получают одну [beta].
    Это синтаксическое инстанцирование, не вывод произвольного RHS. *)
Theorem hm_declarative_let_instantiate :
  forall xs ws n level ctx B (env : environment B)
    (head : term B) pred beta,
  NoDup xs -> length ws = length xs ->
  Forall (proof_term n level) ws ->
  ranked_uniform_back (length ws) 0 n level ctx B env
    (marked_solution_clause beta
      (marked_translate_clause (RD.close_many xs (RF.DAtom pred head))))
    pred
    (instantiate env
      (solution_term
        (fun x => if in_dec variable_eq_dec x xs
          then quantified_witness_assignment xs ws x else beta x) head)).
Proof. exact hm_cover_close_many_atomic_back. Qed.

(** При реальной подготовке и свежей рамке все свободные имена старого
    контекста сохраняют общую оценку при любом выборе свидетелей. *)
Theorem hm_declarative_let_old_context_preserved :
  forall B old level alpha (env : environment (hm_cover_let_binders B))
    vs a' d' matching ctx mu beta witness x,
  SC.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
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
  SC.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
    (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
      Some (vs, a', d', matching) ->
  guided_fresh_frame old 1 level mu ->
  SI.symbolic_factor old mu alpha mu ->
  ids_below old (instantiate env v3) ->
  instance alpha (instantiate env v3) = hm_names saved ->
  instance mu (instantiate env v5) = ground ->
  hm_ground_expression ground ->
  env (Some None) = EVar eigen ->
  instantiate env v0 = LVar slot ->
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
