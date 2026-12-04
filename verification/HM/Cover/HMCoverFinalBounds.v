From Stdlib Require Import List Arith Lia.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram HM.Cover.HMCover HM.Cover.HMCoverCaptured
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU.
Require Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.RuleTranslationContext
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.
Module RB := RuleTranslationContext.

(** * Конечная граница фактической производной *)

(** Парной индукции нужна одна граница, на которой корректны и исходный
    решённый контекст, и фактическая производная. Конечность такой границы
    ниже устанавливается из корректности сырого контекста, успешной
    подготовки, условия на matcher и указанных scoped- и канонических
    предпосылок. Это задача о корректности формул, не о существовании вывода. *)

(** Сырой исходный контекст действительно содержит исходный охраняемый
    закон [let]. Его корректность получается из сырого окружения и
    корректности старого контекста, без предположения корректности вывода. *)
Lemma hm_cover_raw_source_law_context_wf :
    forall B (env : environment (hm_cover_let_binders B)) ctx old level,
    environment_wf old level env ->
    RF.context_wf old level ctx ->
    context_wf old level
      (erase_context
        ({| marked_binders := hm_cover_let_binders B;
            marked_body := marked_law 1
              (marked_translate_goal (@hm_cover_let_premise B))
              (marked_translate_clause (@hm_cover_let_binding B));
            marked_env := env |} :: marked_translate_context ctx)).
Proof.
  intros B env ctx old level Env Context.
  cbn [erase_context]. constructor.
  - unfold closure_wf. cbn [erase_closure]. split; [exact Env|].
    cbn [erase_closure marked_law marked_guard_close marked_guard marked_translate_goal
      marked_translate_clause erase_clause erase_goal hm_cover_let_premise
      hm_cover_let_binding typeof binding_fact args3 v0 v2 v4 v6
      clause_wf goal_wf Terms.term_fold]. simpl. auto.
  - rewrite erase_marked_translate_context. now apply RB.translate_context_wf.
Qed.

(** Закрытая фактическая голова и всё её внешнее окружение корректны на
    одной вычислимой прямоугольной границе. Тип связанных имён может быть
    бесконечным: исходная корректность окружения ограничивает все его
    значения, а прямоугольник перечисляет только допустимые свободные имена.
    Второе решение применяется ровно один раз к производной [mu]. *)
Theorem hm_cover_actual_derived_rectangle_wf :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu slot ctx m beta,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    environment_wf old level env -> old <= m -> fst slot < m ->
    snd slot = level -> symbolic_canonical_shape m mu -> scoped_instance beta ->
    closure_wf (open_rectangle_bound m level beta) level
      (erase_closure
        {| marked_binders := hm_cover_let_binders B;
           marked_body := marked_solution_clause beta
             (marked_translate_clause
               (SG.symbolic_derived mu
                 (fun x => StoreImpl.lookup x matching) env
                 (@hm_cover_let_query B) a' d' vs ctx));
           marked_env := solution_environment beta env |}).
Proof.
  intros B env old level alpha vs a' d' matching mu slot ctx m beta
    Prepare Matcher Env Bound SlotBound SlotLevel Canon Beta.
  assert (RawEnv : environment_wf m level env).
  { intros x. eapply (runtime_wf_mono _ old m level level);
      [exact Bound|lia|apply Env]. }
  assert (SlotWF : runtime_term_wf m level (mu slot)).
  { destruct Canon as [Scoped [Ids _]]. split.
    - now apply Ids.
    - rewrite <- SlotLevel. apply Scoped. }
  change (environment_wf (open_rectangle_bound m level beta) level
      (solution_environment beta env) /\
    clause_wf (open_rectangle_bound m level beta) level
      (erase_clause (marked_solution_clause beta
        (marked_translate_clause
          (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching) env
            (@hm_cover_let_query B) a' d' vs ctx))))).
  split.
  - now apply open_rectangle_solution_environment_wf.
  - rewrite (proj2 erase_marked_solution), (proj2 erase_marked_translate).
    apply (proj2 open_rectangle_solution_formulas_wf); [exact Beta|].
    apply (proj2 ((proj2 RT.translate_wf) _ _ _ _)).
    rewrite (hm_cover_prepared_derived_binding_exact B env old level alpha
      vs a' d' matching mu slot ctx Prepare Matcher).
    apply RD.close_many_wf.
    unfold binding_fact. cbn [RF.clause_wf Terms.term_fold v1].
    split; [exact I|].
    apply TermBinders.lift_runtime_wf. exact SlotWF.
Qed.

(** Один запас имён одновременно ограничивает исходный решённый контекст
    и фактическую производную, а также превосходит заданные границы вывода.
    Для исходного контекста используется его сырой представитель: это
    условие не предполагает готового переноса продолжения. *)
Theorem hm_cover_common_source_derived_bound :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu slot ctx m beta rho raw initial,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    environment_wf old level env -> old <= m -> fst slot < m ->
    snd slot = level -> symbolic_canonical_shape m mu -> scoped_instance beta ->
    scoped_instance rho -> context_wf old level (erase_context raw) ->
    exists b,
      initial <= b /\ m <= b /\
      context_wf b level (erase_context (marked_solution_context rho raw)) /\
      closure_wf b level
        (erase_closure
          {| marked_binders := hm_cover_let_binders B;
             marked_body := marked_solution_clause beta
               (marked_translate_clause
                 (SG.symbolic_derived mu
                   (fun x => StoreImpl.lookup x matching) env
                   (@hm_cover_let_query B) a' d' vs ctx));
             marked_env := solution_environment beta env |}).
Proof.
  intros B env old level alpha vs a' d' matching mu slot ctx m beta rho raw
    initial Prepare Matcher Env Bound SlotBound SlotLevel Canon Beta Rho Raw.
  set (b := Nat.max initial
    (Nat.max (open_rectangle_bound old level rho)
      (open_rectangle_bound m level beta))).
  exists b. split; [unfold b; lia|]. split.
  - unfold b, open_rectangle_bound. lia.
  - split.
    + rewrite erase_solution_context.
      eapply (context_wf_mono _ (open_rectangle_bound old level rho) b level level);
        [unfold b; lia|lia|].
      now apply open_rectangle_solution_context_wf.
    + eapply (closure_wf_mono _ (open_rectangle_bound m level beta) b level level);
        [unfold b; lia|lia|].
      eapply hm_cover_actual_derived_rectangle_wf; eauto.
Qed.

(** Специализация общей границы к точному исходному закону [let] и всему
    исходному контексту. Модель [rho] применяется ко всему исходному
    контексту, а [beta] — только к уже вычисленной производной. *)
Theorem hm_cover_let_source_derived_bound :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu slot ctx m beta rho initial,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    environment_wf old level env -> RF.context_wf old level ctx ->
    old <= m -> fst slot < m -> snd slot = level ->
    symbolic_canonical_shape m mu -> scoped_instance beta -> scoped_instance rho ->
    exists b, initial <= b /\ m <= b /\
      context_wf b level
        (erase_context
          (marked_solution_context rho
            ({| marked_binders := hm_cover_let_binders B;
                marked_body := marked_law 1
                  (marked_translate_goal (@hm_cover_let_premise B))
                  (marked_translate_clause (@hm_cover_let_binding B));
                marked_env := env |} :: marked_translate_context ctx))) /\
      closure_wf b level
        (erase_closure
          {| marked_binders := hm_cover_let_binders B;
             marked_body := marked_solution_clause beta
               (marked_translate_clause
                 (SG.symbolic_derived mu
                   (fun x => StoreImpl.lookup x matching) env
                   (@hm_cover_let_query B) a' d' vs ctx));
             marked_env := solution_environment beta env |}).
Proof.
  intros B env old level alpha vs a' d' matching mu slot ctx m beta rho initial
    Prepare Matcher Env Context Bound SlotBound SlotLevel Canon Beta Rho.
  eapply hm_cover_common_source_derived_bound; eauto.
  now apply hm_cover_raw_source_law_context_wf.
Qed.
