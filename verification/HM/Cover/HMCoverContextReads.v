From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Cover.HMCoverGeneralization
  HM.Cover.HMCoverEncoding HM.Cover.HMCoverResidual
  HM.Cover.HMCover HM.Cover.HMCoverCaptured
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Reduction.Symbolic.RuleReductionSymbolicSupport.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.
Require Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.
Module SC := RuleSearchCompletenessSymbolic.

(** * Конечные сырые чтения полного контекста *)

(** Свободное имя производной может происходить из полного старого
    контекста, а не только из наблюдаемых кадров. Поэтому здесь
    перечисляются конечные сырые чтения всех его формул и их поддержка.
    При сырой корректности и перечисленных факторизациях они позволяют
    согласовать локальное декодирование с общей остаточной подстановкой. *)

(** Конечный список термов, которые синтаксическая поддержка реально
    читает при обходе цели. Новые связанные имена заменяются константой;
    старые значения окружения сохраняются. *)
Fixpoint hm_cover_goal_reads {B} (g : RF.goal B) :
    environment B -> list runtime_term :=
  match g in RF.goal C return environment C -> list runtime_term with
  | RF.GAtom _ t => fun e => [apply_bound_env e t]
  | RF.GEq a b => fun e => [apply_bound_env e a; apply_bound_env e b]
  | RF.GTrue | RF.GFalse => fun _ => []
  | RF.GAnd a b | RF.GOr a b => fun e =>
      hm_cover_goal_reads a e ++ hm_cover_goal_reads b e
  | RF.GExists a | RF.GForall a => fun e =>
      hm_cover_goal_reads a (extend_environment (Cst 0) e)
  | RF.GImplies d a => fun e =>
      hm_cover_clause_reads d e ++ hm_cover_goal_reads a e
  | RF.GRule q n a d k => fun e =>
      hm_cover_goal_reads q e ++
      hm_cover_goal_reads a (RD.env_binders n e) ++
      hm_cover_clause_reads d (RD.env_binders n e) ++
      hm_cover_goal_reads k e
  end
with hm_cover_clause_reads {B} (d : RF.clause B) :
    environment B -> list runtime_term :=
  match d in RF.clause C return environment C -> list runtime_term with
  | RF.DAtom _ t => fun e => [apply_bound_env e t]
  | RF.DImplies g _ t => fun e =>
      hm_cover_goal_reads g e ++ [apply_bound_env e t]
  | RF.DForall body => fun e =>
      hm_cover_clause_reads body (extend_environment (Cst 0) e)
  | RF.DAnd a b => fun e =>
      hm_cover_clause_reads a e ++ hm_cover_clause_reads b e
  end.

(** Читаются все вхождения полного сырого контекста, а не только его
    символические кадры или текущая лексическая подсреда. *)
Definition hm_cover_context_reads (ctx : RF.context) : list runtime_term :=
  flat_map (fun c => hm_cover_clause_reads (RF.closure_clause c)
    (RF.closure_env c)) ctx.

(** Поддержка символического образа в точности получается из конечного
    списка сырого чтения; порядок и кратность вхождений сохраняются. *)
Theorem hm_cover_reads_exact_support :
    (forall B (g : RF.goal B), forall env mu,
      SG.symbolic_goal_support mu env g =
      flat_map (fun t => term_logical_support (subst_logical mu t))
        (hm_cover_goal_reads g env)) /\
    (forall B (d : RF.clause B), forall env mu,
      SG.symbolic_clause_support mu env d =
      flat_map (fun t => term_logical_support (subst_logical mu t))
        (hm_cover_clause_reads d env)).
Proof.
  pose proof symbolic_term_support_instantiated as Term.
  unfold SG.symbolic_term_support in Term.
  unfold SG.symbolic_goal_support, SG.symbolic_clause_support.
  apply RF.formula_mutual_ind; intros;
    cbn [RuleSupport.goal_support_by RuleSupport.clause_support_by
      hm_cover_goal_reads hm_cover_clause_reads flat_map];
    repeat rewrite flat_map_app;
    repeat rewrite Term;
    repeat match goal with H : forall _ _, _ = _ |- _ => rewrite H end;
    cbn [flat_map]; repeat rewrite app_nil_r; reflexivity.
Qed.

(** Фиктивное значение связанного имени допустимо в любом мире. *)
Lemma hm_cover_reads_extend_wf :
    forall B bound level (env : environment B),
    environment_wf bound level env ->
    environment_wf bound level (extend_environment (Cst 0) env).
Proof.
  intros B bound level env WF [b|]; simpl; [now apply WF|].
  split; [unfold ids_below; simpl; intros i []|exact I].
Qed.

(** То же относится к произвольному конечному телескопу [GRule]. *)
Lemma hm_cover_reads_binders_wf :
    forall n B bound level (env : environment B),
    environment_wf bound level env ->
    environment_wf bound level (RD.env_binders n env).
Proof.
  induction n as [|n IH]; intros B bound level env WF; simpl.
  - exact WF.
  - intros [b|]; simpl.
    + now apply IH.
    + split; [unfold ids_below; simpl; intros i []|exact I].
Qed.

(** Одно реально раскрытое чтение корректно вместе со своим сырым термом
    и лексическим окружением. *)
Lemma hm_cover_single_read_wf :
    forall B (t : term B) env bound level,
    formula_term_wf bound level t -> environment_wf bound level env ->
    Forall (runtime_term_wf bound level) [apply_bound_env env t].
Proof.
  intros. constructor; [eapply instantiate_wf; eauto|constructor].
Qed.

(** При корректности сырой формулы и окружения все чтения корректны на
    исходной границе и уровне, включая все четыре ветви вложенного rule. *)
Theorem hm_cover_reads_wf :
    (forall B (g : RF.goal B), forall env bound level,
      RF.goal_wf bound level g -> environment_wf bound level env ->
      Forall (runtime_term_wf bound level) (hm_cover_goal_reads g env)) /\
    (forall B (d : RF.clause B), forall env bound level,
      RF.clause_wf bound level d -> environment_wf bound level env ->
      Forall (runtime_term_wf bound level) (hm_cover_clause_reads d env)).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [hm_cover_goal_reads hm_cover_clause_reads RF.goal_wf RF.clause_wf] in *;
    repeat rewrite Forall_app;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split;
    eauto using hm_cover_single_read_wf, hm_cover_reads_extend_wf,
      hm_cover_reads_binders_wf.
  constructor.
  - exact (instantiate_wf t env bound level (apply_bound_env env t) H H0 eq_refl).
  - constructor.
    + exact (instantiate_wf t0 env bound level (apply_bound_env env t0) H1 H0 eq_refl).
    + constructor.
Qed.

(** Символическая поддержка полного контекста в точности перечисляет
    свободные имена образов его конечного списка сырых чтений. *)
Lemma hm_cover_context_reads_exact :
    forall ctx mu,
    SG.symbolic_context_support mu ctx =
      flat_map (fun t => term_logical_support (subst_logical mu t))
        (hm_cover_context_reads ctx).
Proof.
  induction ctx as [|c ctx IH]; intros mu.
  - reflexivity.
  - unfold SG.symbolic_context_support, hm_cover_context_reads in *.
    cbn [flat_map]. rewrite flat_map_app.
    rewrite (proj2 hm_cover_reads_exact_support). now rewrite IH.
Qed.

(** Сырой [context_wf] обеспечивает корректность каждого чтения до
    выделения слота, включая фиктивные значения всех внутренних связующих. *)
Lemma hm_cover_context_reads_wf :
    forall ctx bound level,
    RF.context_wf bound level ctx ->
    Forall (runtime_term_wf bound level) (hm_cover_context_reads ctx).
Proof.
  intros ctx bound level WF. induction WF as [|c ctx Head Tail IH].
  - constructor.
  - unfold hm_cover_context_reads in *. cbn [flat_map]. apply Forall_app.
    split; [|exact IH]. destruct c as [B d env].
    unfold RF.closure_wf in Head. simpl in Head. destruct Head as [Env Clause].
    eapply (proj2 hm_cover_reads_wf); eauto.
Qed.

(** Каждое имя символической поддержки полного контекста имеет конкретный
    сырой терм-чтение с сохранением всей пары имени, а этот терм корректен
    на исходной границе и уровне. *)
Theorem hm_cover_context_support_runtime_read :
    forall ctx mu bound level x,
    RF.context_wf bound level ctx ->
    In x (SG.symbolic_context_support mu ctx) ->
    exists t, In t (hm_cover_context_reads ctx) /\
      runtime_term_wf bound level t /\
      In x (term_logical_support (subst_logical mu t)).
Proof.
  intros ctx mu bound level x WF Used.
  rewrite hm_cover_context_reads_exact in Used.
  apply in_flat_map in Used. destruct Used as [t [InReads InImage]].
  pose proof (hm_cover_context_reads_wf ctx bound level WF) as All.
  apply Forall_forall with (x := t) in All; [|exact InReads].
  exists t. auto.
Qed.

(** Кодирующую границу можно выбрать до выбора покрывающей подстановки,
    остатка и самой кодированной модели: достаточно конечных образов
    реально читаемых термов исходного контекста и переданного конечного
    семейства дополнительных защищённых термов. После этого каждое имя
    символической поддержки полного контекста имеет один и тот же alias
    при локальном декодировании и единой [delta ∘ gamma]. *)
Theorem hm_cover_context_support_free_alias :
    forall ctx rho bound level extra,
    RF.context_wf bound level ctx ->
    exists base,
      (forall t c, In t extra -> In c (term_constants t) -> c < base) /\
      (forall factor_bound model pi epsilon delta mu gamma xs x,
        bound <= factor_bound ->
        same_below bound model rho ->
        SI.symbolic_factor factor_bound model pi epsilon ->
        SI.symbolic_factor factor_bound rho pi delta ->
        SI.symbolic_factor factor_bound pi mu gamma ->
        In x (SG.symbolic_context_support mu ctx) ->
        hm_cover_decode base xs (subst_logical epsilon (gamma x)) =
          subst_logical delta (gamma x)).
Proof.
  intros ctx rho bound level extra WF.
  destruct (term_constants_finite_bound
    (extra ++ map (subst_logical rho) (hm_cover_context_reads ctx)))
    as [base Fresh].
  exists base. split.
  - intros t c InExtra InTerm. apply (Fresh t c); [|exact InTerm].
    apply in_or_app. now left.
  - intros factor_bound model pi epsilon delta mu gamma xs x Bound Same
      FactorModel FactorRho FactorGamma Used.
    destruct (hm_cover_context_support_runtime_read ctx mu bound level x WF Used)
      as (t & Read & RawWF & Occurs).
    eapply hm_cover_old_term_free_alias
      with (t := t) (bound := bound) (factor_bound := factor_bound)
        (model := model) (rho := rho) (pi := pi) (mu := mu);
      [exact Bound|exact (proj1 RawWF)|exact Same|exact FactorModel|
        exact FactorRho|exact FactorGamma| |exact Occurs].
    intros c InTerm. left. apply (Fresh (subst_logical rho t) c); [|exact InTerm].
    apply in_or_app. right. apply in_map. exact Read.
Qed.

(** Для фактического подготовленного HM [let] все необобщённые имена типа
    выходного слота имеют единую интерпретацию [beta = delta ∘ gamma].
    Граница кодирования выбирается по конечным старым чтениям и [extra],
    а не по бесконечному множеству образов исходной модели. *)
Theorem hm_cover_let_nonquantified_free_alias :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu ground saved eigen slot ctx rho extra,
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
    RF.context_wf (fst slot) level ctx ->
    exists base,
      (forall t c, In t extra -> In c (term_constants t) -> c < base) /\
      (forall factor_bound model pi epsilon delta gamma xs x,
        fst slot <= factor_bound ->
        same_below (fst slot) model rho ->
        SI.symbolic_factor factor_bound model pi epsilon ->
        SI.symbolic_factor factor_bound rho pi delta ->
        SI.symbolic_factor factor_bound pi mu gamma ->
        In x (term_logical_support (mu slot)) ->
        ~ In x (hm_cover_quantified mu
          (fun y => StoreImpl.lookup y matching) env (@hm_cover_let_query B)
          a' d' vs ctx) ->
        hm_cover_decode base xs (subst_logical epsilon (gamma x)) =
          subst_logical delta (gamma x)).
Proof.
  intros B env old level alpha vs a' d' matching mu ground saved eigen slot ctx
    rho extra Prepare Fresh Factor Bound Names Expr Ground Key Output WF.
  destruct (hm_cover_context_support_free_alias ctx rho (fst slot) level extra WF)
    as [base [FreshConstants Alias]].
  exists base. split; [exact FreshConstants|].
  intros factor_bound model pi epsilon delta gamma xs x FactorBound Same
    FactorModel FactorRho FactorGamma Used NotQuantified.
  apply (Alias factor_bound model pi epsilon delta mu gamma xs x FactorBound
    Same FactorModel FactorRho FactorGamma).
  eapply hm_cover_let_nonquantified_slot_context; eauto.
Qed.
