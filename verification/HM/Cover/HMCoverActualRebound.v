From Stdlib Require Import List.
Require Import Terms Store HM.Program.HMProgram HM.Cover.HMCover
  HM.Cover.HMCoverCaptured HM.Cover.HMCoverRebound
  HM.Lexical.HMLexicalReplay Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.Preparation.RulePreparationSymbolic.

Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.

(** * Граница действительной производной *)

(** Общий перенос фактной цепочки на другую границу применим к
    производной подготовленного [let] только после проверки её формы.
    Успешная подготовка и указанное поведение matcher дают фактную схему;
    допустимость конечной головы на новой границе требуется отдельно. *)

(** Действительный matcher подготовленного [let] создаёт фактную схему,
    а не произвольную программную клаузу. *)
Lemma hm_cover_actual_derived_fact_only :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu slot ctx beta,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    hm_marked_fact_only
      (marked_solution_clause beta
        (marked_translate_clause
          (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching) env
            (@hm_cover_let_query B) a' d' vs ctx))).
Proof.
  intros B env old level alpha vs a' d' matching mu slot ctx beta Prepare Match.
  rewrite (hm_cover_prepared_derived_binding_exact B env old level alpha vs a'
    d' matching mu slot ctx Prepare Match).
  unfold binding_fact. apply hm_cover_closed_atom_marked_fact_only.
Qed.

(** Для действительной производной достаточно допустимости выбранной
    головы на исходной границе; верхнюю границу построения свидетелей можно
    затем удалить без изменения высоты и ранга. *)
Theorem hm_cover_actual_derived_rebound :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha
      vs a' d' matching mu slot old_ctx beta h r b n current mctx p target,
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    runtime_term_wf n current target ->
    ranked_uniform_back h r b current mctx _
      (solution_environment beta env)
      (marked_solution_clause beta
        (marked_translate_clause
          (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching) env
            (@hm_cover_let_query B) a' d' vs old_ctx))) p target ->
    ranked_uniform_back h r n current mctx _
      (solution_environment beta env)
      (marked_solution_clause beta
        (marked_translate_clause
          (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching) env
            (@hm_cover_let_query B) a' d' vs old_ctx))) p target.
Proof.
  intros. eapply hm_cover_fact_only_rebound; eauto using
    hm_cover_actual_derived_fact_only.
Qed.
