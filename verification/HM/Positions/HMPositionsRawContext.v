From Stdlib Require Import List Lia.
Require Import Terms Store Pure.PureFormulas
  HM.Program.HMProgram HM.Positions.HMPositionsIndexed HM.Positions.HMPositionsFamily
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module RSI := RuleSearchInvariants.
Module FI := RuleMatchingSyntaxFullInvariant.
Module RP := RulePreparation.
Module SC := RuleSearchCompleteness.

(** * Корректность сырого контекста достижимых позиций

    Сырая корректность относится к контексту, окружению и активной формуле
    до применения целевой оценки. Для обратной фазы она также охватывает
    сохранённый аргумент вызова. После проверки подготовки и производной
    индукция по шагам переносит это свойство от корректного корневого
    запроса; ни успешный ответ, ни ground-форма запроса не предполагаются. *)

(** Каноническая подстановка переводит корректное логическое имя в
    корректный терм на той же границе и уровне. Ограничивается именно
    канонический вход, а не произвольная целевая оценка. *)
Lemma hm_raw_canonical_image_wf :
    forall bound level mu x,
    symbolic_canonical_shape bound mu ->
    PureFormulas.formula_term_wf bound level (@LVar Empty_set x) ->
    PureFormulas.runtime_wf bound level (mu x).
Proof.
  intros bound level mu x [Scope [Ids _]] [Bound Level].
  split.
  - now apply Ids.
  - eapply scoped_term_mono; [exact Level|apply Scope].
Qed.


(** Образы matcher ограничены корректностью нормализованного запроса.
    Сам успех подготовки здесь предполагается только как равенство её
    результата; существование результата или исполнения не утверждается. *)
Lemma hm_raw_symbolic_prepare_match_wf :
    forall B old level alpha (env : environment B)
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) vs a' d' matching,
    symbolic_canonical_shape old alpha ->
    PureFormulas.environment_wf old level env ->
    RF.goal_wf old level q ->
    SC.symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    forall x t, StoreImpl.lookup x matching = Some t ->
      PureFormulas.runtime_wf old level t.
Proof.
  intros B old level alpha env q n a d vs a' d' matching Canon Env Query Prep.
  assert (QW : RF.goal_wf old level
    (RD.sigma_subst_goal alpha (RP.close_goal env q))).
  { apply (proj1 RD.sigma_subst_wf).
    - intros x W. eapply hm_raw_canonical_image_wf; eauto.
    - unfold RP.close_goal.
      eapply (proj1 FI.subst_binders_formulas_wf B q); eauto.
      intros b. apply (proj2 (FI.runtime_formula_wf _ _ (env b))).
      apply Env. }
  unfold SC.symbolic_prepare in Prep.
  destruct (RuleMatchingSyntax.match_goal_full closed_environment
    RP.empty_binder_eq (SC.symbolic_fresh old level n)
    (RD.sigma_subst_goal alpha
      (RP.close_goal env
        (RuleInstantiation.open_telescope_goal (Cst 0)
          (map (fun x => LVar x) (SC.symbolic_fresh old level n)) n a)))
    (RD.sigma_subst_goal alpha (RP.close_goal env q)) StoreImpl.empty)
    as [result|] eqn:Match; try discriminate.
  inversion Prep; subst.
  assert (Good : FI.store_good
    (fun x => fst x < old /\ snd x <= level)
    (fun x => fst x < old /\ snd x <= level) matching).
  { eapply FI.match_closed_goal_good; [exact Match| |].
    - apply (proj2 (proj1 FI.formula_good_wf _ _ _ _)). exact QW.
    - intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup.
      discriminate. }
  intros x t Lookup.
  apply (proj1 (FI.runtime_formula_wf _ _ t)).
  apply (proj1 (FI.term_good_wf _ t _ _)).
  eapply Good; exact Lookup.
Qed.


(** Введение свежего логического имени сохраняет корректность окружения. *)
Lemma hm_raw_extend_logical_wf :
    forall B (env : environment B) old level,
    PureFormulas.environment_wf old level env ->
    PureFormulas.environment_wf (S old) level
      (extend_environment (LVar (old, level)) env).
Proof.
  intros B env old level Env [b|]; simpl.
  - eapply PureFormulas.runtime_wf_mono with (n := old) (k := level);
      [lia|lia|apply Env].
  - unfold PureFormulas.runtime_wf, ids_below. simpl.
    split; [intros i [<-|[]]; lia|lia].
Qed.

(** Введение свежего eigen-имени повышает границу и уровень. *)
Lemma hm_raw_extend_eigen_wf :
    forall B (env : environment B) old level,
    PureFormulas.environment_wf old level env ->
    PureFormulas.environment_wf (S old) (S level)
      (extend_environment (EVar (old, S level)) env).
Proof.
  intros B env old level Env [b|]; simpl.
  - eapply PureFormulas.runtime_wf_mono with (n := old) (k := level);
      [lia|lia|apply Env].
  - unfold PureFormulas.runtime_wf, ids_below. simpl.
    split; [intros i [<-|[]]; lia|lia].
Qed.

(** Сырая позиция проверяет весь контекст, окружение и активную формулу.
    Целевая оценка и уже инстанцированный аргумент обратной фазы не
    изменяют синтаксис сохранённого контекста. *)
Definition hm_raw_position_wf (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx env old level _ _ g =>
      RF.context_wf old level ctx /\
      PureFormulas.environment_wf old level env /\ RF.goal_wf old level g
  | Guided_indexed_back _ ctx env old level _ _ d _ target =>
      RF.context_wf old level ctx /\
      PureFormulas.environment_wf old level env /\ RF.clause_wf old level d /\
      PureFormulas.runtime_wf old level target
  end.

(** Условие для единственного добавления производной формулы сформулировано
    явно для конкретного перехода, без требования существования исполнения. *)
Definition hm_raw_step_derived_wf
    (parent child : guided_indexed_position) : Prop :=
  forall B ctx (env : environment B) old level alpha rho delta gamma
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k vs a' d' matching m mu,
    parent = Guided_indexed_goal B ctx env old level alpha rho
      (RF.GRule q n a d k) ->
    child = Guided_indexed_goal B
      ({| RF.closure_binders := B;
          RF.closure_clause := SG.symbolic_derived mu
            (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
          RF.closure_env := env |} :: ctx) env m level mu
      (fun x => instance delta (gamma x)) k ->
    RF.clause_wf m level
      (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx).

(** Для производной достаточно корректности открытого заключения и
    образов фактического matcher. Закрытие производится по точному списку
    обобщения и не зависит от значения произвольной целевой оценки. *)
Lemma hm_raw_symbolic_derived_wf :
    forall B bound level (mu : variable -> runtime_term)
      matching (env : environment B) q a d vs ctx,
    symbolic_canonical_shape bound mu ->
    (forall x t, matching x = Some t ->
      PureFormulas.runtime_wf bound level t) ->
    RF.clause_wf bound level d ->
    RF.clause_wf bound level
      (SG.symbolic_derived mu matching env q a d vs ctx).
Proof.
  intros B bound level mu matching env q a d vs ctx Canon Match Clause.
  unfold SG.symbolic_derived.
  apply RD.close_many_wf.
  apply (proj2 RD.sigma_subst_wf).
  - intros x W. eapply hm_raw_canonical_image_wf; eauto.
  - apply (proj2 RD.sigma_subst_wf); [|exact Clause].
    intros x [Bound Level].
    destruct (matching x) as [t|] eqn:Found.
    + now apply (Match x t).
    + split; [|exact Level]. unfold ids_below. simpl.
      intros i [Equal|[]]. now subst i.
Qed.

(** Точное открытие телескопа подготовки сохраняет корректность обеих
    формул на границе [old + n], без предположения о выводимости запроса. *)
Lemma hm_raw_symbolic_prepare_open_wf :
    forall B old level alpha (env : environment B)
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) vs a' d' matching,
    RF.goal_wf old level a -> RF.clause_wf old level d ->
    SC.symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    RF.goal_wf (old + n) level a' /\
    RF.clause_wf (old + n) level d'.
Proof.
  intros B old level alpha env q n a d vs a' d' matching AW DW Prep.
  unfold SC.symbolic_prepare in Prep.
  destruct (RuleMatchingSyntax.match_goal_full closed_environment
    RP.empty_binder_eq (SC.symbolic_fresh old level n)
    (RD.sigma_subst_goal alpha
      (RP.close_goal env
        (RuleInstantiation.open_telescope_goal (Cst 0)
          (map (fun x => LVar x) (SC.symbolic_fresh old level n)) n a)))
    (RD.sigma_subst_goal alpha (RP.close_goal env q)) StoreImpl.empty)
    as [result|] eqn:Match; try discriminate.
  inversion Prep; subst.
  assert (Len : n <= length
    (map (fun x => @LVar Empty_set x) (SC.symbolic_fresh old level n))).
  { unfold SC.symbolic_fresh. rewrite !length_map, length_seq. lia. }
  assert (Fresh : Forall (PureFormulas.runtime_wf (old + n) level)
    (map (fun x => LVar x) (SC.symbolic_fresh old level n))).
  { apply Forall_forall. intros t InT. apply in_map_iff in InT.
    destruct InT as [x [Equal InX]]. subst t.
    unfold SC.symbolic_fresh in InX. apply in_map_iff in InX.
    destruct InX as [i [Equal InI]]. subst x.
    apply in_seq in InI. unfold PureFormulas.runtime_wf, ids_below.
    simpl. split; [intros j [<-|[]]; lia|lia]. }
  split.
  - eapply RuleInstantiation.open_telescope_goal_wf; eauto
      using RuleInstantiation.runtime_wf_cst.
    eapply (proj1 RF.formulas_wf_mono) with (n := old) (k := level);
      [lia|lia|exact AW].
  - eapply RuleInstantiation.open_telescope_clause_wf; eauto
      using RuleInstantiation.runtime_wf_cst.
    eapply (proj2 RF.formulas_wf_mono) with (n := old) (k := level);
      [lia|lia|exact DW].
Qed.

(** Фактическая производная корректна при любом каноническом ответе:
    используются точные открытое заключение и образы подготовленного matcher. *)
Lemma hm_raw_prepared_derived_wf :
    forall B old level alpha (env : environment B)
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) vs a' d' matching m mu ctx,
    symbolic_canonical_shape old alpha ->
    PureFormulas.environment_wf old level env ->
    RF.goal_wf old level q -> RF.goal_wf old level a ->
    RF.clause_wf old level d ->
    SC.symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    old + n <= m -> symbolic_canonical_shape m mu ->
    RF.clause_wf m level
      (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx).
Proof.
  intros B old level alpha env q n a d vs a' d' matching m mu ctx
    Canon Env Q A D Prep Bound Mu.
  destruct (hm_raw_symbolic_prepare_open_wf B old level alpha env q n a d
    vs a' d' matching A D Prep) as [_ Open].
  apply hm_raw_symbolic_derived_wf; [exact Mu| |].
  - intros x t Found.
    eapply PureFormulas.runtime_wf_mono with (n := old) (k := level);
      [lia|lia|].
    eapply hm_raw_symbolic_prepare_match_wf; eauto.
  - eapply (proj2 RF.formulas_wf_mono) with (n := old + n) (k := level);
      [lia|lia|exact Open].
Qed.

(** Начальная программа корректна на любой границе и уровне: её свободные
    термы отсутствуют, а все окружения замыканий пусты. *)
Lemma hm_raw_program_wf : forall old level,
    RF.context_wf old level hm_context.
Proof.
  intros old level.
  unfold RF.context_wf, hm_context.
  apply Forall_forall. intros c Member.
  apply in_map_iff in Member. destruct Member as [d [Equal Member]].
  subst c. split; [intros []|]. simpl.
  unfold hm_program in Member. simpl in Member.
  repeat destruct Member as [Equal|Member]; try contradiction; subst d;
    cbn [type_int type_bool type_var type_lam type_app type_pair type_let
      lookup_zero lookup_succ RF.goal_wf RF.clause_wf
      PureFormulas.formula_term_wf lookup binding typeof binding_fact
      args3 hzero hsucc hcons hint hbool hvar hlam happ hpair hlet
      tint tbool tarrow tpair v0 v1 v2 v3 v4 v5 v6]; intuition.
Qed.

(** Единственная предпосылка о запросе корня — его исходная корректность;
    она не требует синтаксической замкнутости выражения. *)
Lemma hm_raw_root_wf : forall e t old level alpha rho,
    RF.goal_wf old level (hm_query e t) ->
    hm_raw_position_wf
      (Guided_indexed_goal Empty_set hm_context closed_environment old level
        alpha rho (hm_query e t)).
Proof.
  intros e t old level alpha rho Goal.
  split; [apply hm_raw_program_wf|].
  split; [intros []|exact Goal].
Qed.

(** Каждый индексированный переход сохраняет корректность полного сырого
    контекста, активного окружения, фокуса и обратного аргумента. *)
Theorem hm_raw_step_wf :
    forall parent child,
    hm_raw_position_wf parent -> guided_indexed_step parent child ->
    hm_raw_position_wf child.
Proof.
  intros parent child WF Step.
  pose proof (hm_family_step_bounds_mono _ _ Step) as [Bound Level].
  destruct Step; cbn [hm_raw_position_wf hm_family_position_bounds] in *;
    destruct WF as [Ctx [Env Focus]]; simpl in Focus;
    simpl in Bound, Level.
  - split; [exact Ctx|]. split; [exact Env|tauto].
  - split.
    + eapply RSI.context_wf_mono; eauto.
    + split.
      * eapply RSI.environment_wf_mono; eauto.
      * eapply (proj1 RF.formulas_wf_mono) with (n := old) (k := l);
          [exact Bound|exact Level|tauto].
  - split; [exact Ctx|]. split; [exact Env|tauto].
  - split; [exact Ctx|]. split; [exact Env|tauto].
  - split.
    + eapply RSI.context_wf_mono; eauto.
    + split.
      * now apply hm_raw_extend_logical_wf.
      * eapply (proj1 RF.formulas_wf_mono) with (n := old) (k := l);
          [exact Bound|exact Level|exact Focus].
  - split.
    + eapply RSI.context_wf_mono; eauto.
    + split.
      * now apply hm_raw_extend_eigen_wf.
      * eapply (proj1 RF.formulas_wf_mono) with (n := old) (k := l);
          [exact Bound|exact Level|exact Focus].
  - destruct Focus as [Clause Goal].
    split.
    + constructor; [change (PureFormulas.environment_wf old l env /\
        RF.clause_wf old l d); now split|exact Ctx].
    + split; assumption.
  - split; [exact Ctx|].
    assert (Closure : RF.closure_wf old l
      {| RF.closure_binders := C; RF.closure_clause := d;
         RF.closure_env := ce |}).
    { apply Forall_forall with (x :=
        {| RF.closure_binders := C; RF.closure_clause := d;
           RF.closure_env := ce |}) in Ctx; assumption. }
    destruct Closure as [CE CD]. simpl in CE, CD.
    split; [exact CE|]. split; [exact CD|].
    eapply PureFormulas.instantiate_wf; eauto.
  - destruct Focus as [[Body Head] Target].
    split.
    + eapply RSI.context_wf_mono; eauto.
    + split.
      * eapply RSI.environment_wf_mono; eauto.
      * eapply (proj1 RF.formulas_wf_mono) with (n := old) (k := l);
          eauto.
  - destruct Focus as [[Left Right] Target].
    split; [exact Ctx|]. split; [exact Env|]. split; assumption.
  - destruct Focus as [[Left Right] Target].
    split; [exact Ctx|]. split; [exact Env|]. split; assumption.
  - destruct Focus as [Clause Target].
    split.
    + eapply RSI.context_wf_mono; eauto.
    + split.
      * now apply hm_raw_extend_logical_wf.
      * split.
        -- eapply (proj2 RF.formulas_wf_mono) with (n := old) (k := l);
             eauto.
        -- eapply PureFormulas.runtime_wf_mono with (n := old) (k := l);
             eauto.
  - destruct Focus as [Query [Ante [Clause Continue]]].
    split.
    + eapply RSI.context_wf_mono; eauto.
    + split.
      * eapply RSI.environment_wf_mono; eauto.
      * eapply (proj1 RF.formulas_wf_mono) with (n := old) (k := l);
          eauto.
  - destruct Focus as [Query [Ante [Clause Continue]]].
    assert (CanonMu : symbolic_canonical_shape m mu).
    { unfold guided_indexed_refinement in H10. tauto. }
    assert (Derived : RF.clause_wf m l
      (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx)).
    { exact (hm_raw_prepared_derived_wf B old l alpha env q n a d vs a' d'
        matching m mu ctx H Env Query Ante Clause H0 H9 CanonMu). }
    split.
    + constructor.
      * simpl. split.
        -- eapply RSI.environment_wf_mono; eauto.
        -- exact Derived.
      * eapply RSI.context_wf_mono; eauto.
    + split.
      * eapply RSI.environment_wf_mono; eauto.
      * eapply (proj1 RF.formulas_wf_mono) with (n := old) (k := l);
          eauto.
Qed.

(** Из корректного исходного запроса сырая корректность наследуется всеми
    достижимыми индексированными позициями, без условия успешности поиска. *)
Theorem hm_raw_reachable_wf :
    forall e t old level alpha rho,
    RF.goal_wf old level (hm_query e t) ->
    forall p, hm_indexed_family e t old level alpha rho p ->
      hm_raw_position_wf p.
Proof.
  intros e t old level alpha rho Root p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - now apply hm_raw_root_wf.
  - eapply hm_raw_step_wf; eauto.
Qed.

(** До выделения логической переменной текущий полный контекст ограничен
    её идентификатором; переход [exists] не изменяет этот контекст. *)
Corollary hm_raw_reachable_exists_preallocation :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (g : RF.goal (option B)),
    RF.goal_wf root_old root_level (hm_query e t) ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GExists g)) ->
    RF.context_wf old level ctx.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho g Root Reach.
  exact (proj1 (hm_raw_reachable_wf e t root_old root_level root_alpha
    root_rho Root _ Reach)).
Qed.

(** Непосредственно перед типовой ячейкой достижимого [let] полный
    контекст ограничен её идентификатором [S old]; тот же контекст
    сохраняется в полученной после выделения позиции [rule]. *)
Corollary hm_raw_reachable_let_preallocation :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment (option (option (option (option B)))))
      old level alpha rho,
    RF.goal_wf root_old root_level (hm_query e t) ->
    symbolic_canonical_shape root_old root_alpha ->
    scoped_instance rho ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env old level alpha rho hm_indexed_let_body) ->
    RF.context_wf (S old) (S level) ctx /\
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _
        ctx
        (extend_environment (LVar (S old, S level))
          (extend_environment (EVar (old, S level)) env))
        (S (S old)) (S level) alpha rho
        (RF.GRule (typeof v5 v3 v0) 1
          (typeof v6 v4 v0) (binding_fact v2 v0)
          (typeof v4 (hcons v1 v3) v2))).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho Root Canon Scope Reach.
  pose proof (hm_raw_reachable_wf e t root_old root_level root_alpha root_rho
    Root _ Reach) as [Context _].
  split.
  - eapply RSI.context_wf_mono with (n := old) (level := level);
      [lia|lia|exact Context].
  - destruct (hm_family_reachable_let_fresh_rhs e t root_old root_level
      root_alpha root_rho B ctx env old level alpha rho Canon Scope Reach)
      as [Rule _]. exact Rule.
Qed.
