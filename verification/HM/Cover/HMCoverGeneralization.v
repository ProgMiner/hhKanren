From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Reduction.Symbolic.RuleReductionSymbolicSupport
  Rule.Reduction.Symbolic.RuleReductionSymbolicSupportOpening
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Search.Completeness.RuleSearchCompleteness
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.

(** * Точная поддержка фактического обобщения [Dμ] *)

(** Следующий вопрос — какие имена производная действительно закрывает
    кванторами. Ответ зависит не только от запроса, но и от полного старого
    контекста, захваченных имён и результата matcher. Поэтому используется
    точное вычисление [symbolic_derived], а не произвольная схема с тем же
    интуитивным типом. Свободные и закрытые имена затем будут обрабатываться
    соответственно общей подстановкой и индивидуальными свидетелями. *)

(** Имена, захваченные открытыми посылкой и заключением локального
    закона, за исключением явно выделенного телескопа. *)
Definition hm_cover_captured {B} (mu : variable -> runtime_term)
    (env : environment B) (a : RF.goal B) (d : RF.clause B)
    (vs : list variable) : list variable :=
  RD.list_minus
    (SG.symbolic_goal_support mu env a ++ SG.symbolic_clause_support mu env d) vs.

(** Список кванторов в точности повторяет вычисление [symbolic_derived]:
    из поддержки запроса исключаются полный контекст и захваченные имена,
    затем добавляются не сопоставленные matcher имена телескопа. *)
Definition hm_cover_quantified {B} (mu : variable -> runtime_term)
    (matching : variable -> option runtime_term) (env : environment B)
    (q a : RF.goal B) (d : RF.clause B) (vs : list variable)
    (ctx : RF.context) : list variable :=
  let captured := hm_cover_captured mu env a d vs in
  let general := RD.list_minus
    (RD.list_minus (SG.symbolic_goal_support mu env q)
      (SG.symbolic_context_support mu ctx)) captured in
  let remain := filter
    (fun x => match matching x with None => true | Some _ => false end) vs in
  nodup variable_eq_dec (general ++ remain).

(** Равенство раскрывает именно фактическую производную с полным исходным
    контекстом, matcher и двумя последовательными подстановками. *)
Lemma hm_cover_symbolic_derived_exact :
    forall B (mu : variable -> runtime_term) matching
      (env : environment B) (q a : RF.goal B) (d : RF.clause B) vs ctx,
    SG.symbolic_derived mu matching env q a d vs ctx =
      RD.close_many (hm_cover_quantified mu matching env q a d vs ctx)
        (RD.sigma_subst_clause mu
          (RD.sigma_subst_clause
            (fun x => match matching x with None => LVar x | Some t => t end)
            d)).
Proof. reflexivity. Qed.

(** Повторов в телескопе фактической производной нет. *)
Lemma hm_cover_quantified_nodup :
    forall B mu matching (env : environment B) q a d vs ctx,
    NoDup (hm_cover_quantified mu matching env q a d vs ctx).
Proof.
  intros. unfold hm_cover_quantified. apply NoDup_nodup.
Qed.

(** Если имя полного старого контекста всё же закрывается, оно может
    прийти только из явно выделенного телескопа и отсутствует в matcher.
    Никакое имя из общей части [general] контекст не захватывает. *)
Lemma hm_cover_quantified_context_overlap :
    forall B mu matching (env : environment B) q a d vs ctx x,
    In x (SG.symbolic_context_support mu ctx) ->
    In x (hm_cover_quantified mu matching env q a d vs ctx) ->
    In x vs /\ matching x = None.
Proof.
  intros B mu matching env q a d vs ctx x Context Quantified.
  unfold hm_cover_quantified in Quantified.
  apply nodup_In in Quantified. apply in_app_or in Quantified.
  destruct Quantified as [General|Remain].
  - apply RD.list_minus_spec in General as [Outer _].
    apply RD.list_minus_spec in Outer as [_ NotContext]. contradiction.
  - apply filter_In in Remain as [InVS Match].
    split; [exact InVS|]. destruct (matching x); discriminate || reflexivity.
Qed.

(** Имена фактического контекста, не принадлежащие новому телескопу,
    никогда не становятся локальными свидетелями обобщения. *)
Corollary hm_cover_context_not_quantified :
    forall B mu matching (env : environment B) q a d vs ctx x,
    In x (SG.symbolic_context_support mu ctx) -> ~ In x vs ->
    ~ In x (hm_cover_quantified mu matching env q a d vs ctx).
Proof.
  intros B mu matching env q a d vs ctx x Context Fresh Quantified.
  destruct (hm_cover_quantified_context_overlap B mu matching env q a d vs ctx x
    Context Quantified) as [InVS _]. contradiction.
Qed.

(** Аналогичное исключение действует для захваченного свободного имени
    посылки или заключения: оно остаётся общим между всеми использованиями. *)
Lemma hm_cover_captured_not_quantified :
    forall B mu matching (env : environment B) q a d vs ctx x,
    In x (hm_cover_captured mu env a d vs) ->
    ~ In x (hm_cover_quantified mu matching env q a d vs ctx).
Proof.
  intros B mu matching env q a d vs ctx x Captured Quantified.
  pose proof Captured as CapturedFacts.
  unfold hm_cover_captured in CapturedFacts.
  apply RD.list_minus_spec in CapturedFacts as [_ NotVS].
  unfold hm_cover_quantified in Quantified.
  apply nodup_In in Quantified. apply in_app_or in Quantified.
  destruct Quantified as [General|Remain].
  - apply RD.list_minus_spec in General as [_ NotCaptured]. contradiction.
  - apply filter_In in Remain as [InVS _]. contradiction.
Qed.

(** Одновременное назначение отдельных свидетелей закрываемым именам.
    Оно не изменяет [beta] вне вычисленного списка кванторов. *)
Definition hm_cover_parallel (quantified : list variable)
    (beta witness : variable -> runtime_term) (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x quantified then witness x else beta x.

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

(** Все захваченные имена закона также разделяют одну [beta], независимо
    от выбора свидетелей при каждом отдельном использовании. *)
Lemma hm_cover_parallel_captured_fixed :
    forall B mu matching (env : environment B) q a d vs ctx beta witness x,
    In x (hm_cover_captured mu env a d vs) ->
    hm_cover_parallel (hm_cover_quantified mu matching env q a d vs ctx)
      beta witness x = beta x.
Proof.
  intros B mu matching env q a d vs ctx beta witness x Captured.
  unfold hm_cover_parallel.
  destruct (in_dec variable_eq_dec x
    (hm_cover_quantified mu matching env q a d vs ctx)) as [InQ|Not]; auto.
  exfalso. eapply hm_cover_captured_not_quantified; eauto.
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
    forall v, In v (symbolic_fresh old level count) ->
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
  now apply (proj1 (RuleSearchFreshness.runtime_support_occurs _ _)).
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
        (symbolic_fresh old level count) ctx) beta witness x = beta x.
Proof.
  intros B env ctx old level count mu matching q a d beta witness x WF Frame X.
  eapply hm_cover_parallel_context_fixed; [|exact X].
  intros y Y. eapply hm_cover_fresh_frame_context_disjoint; eauto.
Qed.

(** Успешная символическая подготовка возвращает именно телескоп
    [symbolic_fresh], а не произвольный список имён. *)
Lemma hm_cover_prepare_fresh_names :
    forall B old level alpha (env : environment B) (q : RF.goal B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      vs a' d' matching,
    symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    vs = symbolic_fresh old level n.
Proof.
  intros B old level alpha env q n a d vs a' d' matching Prepare.
  unfold symbolic_prepare in Prepare.
  destruct (RuleMatchingSyntax.match_goal_full
    closed_environment RulePreparation.empty_binder_eq
    (symbolic_fresh old level n)
    (RD.sigma_subst_goal alpha
      (RulePreparation.close_goal env
        (RuleInstantiation.open_telescope_goal (Cst 0)
          (map LVar (symbolic_fresh old level n)) n a)))
    (RD.sigma_subst_goal alpha (RulePreparation.close_goal env q)) StoreImpl.empty);
    inversion Prepare; reflexivity.
Qed.

(** Телескоп одноимённого параметра [let] выделяется строго после
    непосредственно предшествующего типового слота RHS. Поэтому matcher
    не может перепутать свежую переменную своего образца с этим слотом. *)
Lemma hm_cover_single_prepare_slot_disjoint :
    forall B old level alpha (env : environment B) (q : RF.goal B)
      (a : RF.goal (RF.binders 1 B)) (d : RF.clause (RF.binders 1 B))
      vs a' d' matching slot,
    old = S (fst slot) ->
    symbolic_prepare old level alpha env q 1 a d =
      Some (vs, a', d', matching) ->
    forall v, In v vs -> v <> slot.
Proof.
  intros B old level alpha env q a d vs a' d' matching slot Bound Prepare v Member.
  pose proof (hm_cover_prepare_fresh_names B old level alpha env q 1 a d
    vs a' d' matching Prepare) as Names. subst vs.
  unfold symbolic_fresh in Member. simpl in Member.
  destruct Member as [Equal|[]]. subst v.
  intros Equal. apply (f_equal fst) in Equal. simpl in Equal. lia.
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
