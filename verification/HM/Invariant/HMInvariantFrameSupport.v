From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution
  Pure.Search.PureSearchCompleteness HM.Program.HMProgram
  HM.Constraints.HMConstraintsObservation
  HM.Cover.HMCoverObservedWF
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.RuleTranslationSyntax.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.
Module RB := RuleTranslationSyntax.

(** * Сырая поддержка общих кадров

    При реконструкции запроса один и тот же список кадров должен годиться
    одновременно для нескольких наблюдений. Здесь его поддержку ограничивают
    непосредственно по исходному локальному контексту, не выбирая новый
    список кадров. Это позволит доказать свежесть выделенного слота для
    последующей сборки случая [let]. *)

(** Тождественное решение сохраняет корректность контекста без требования,
    чтобы все его бесконечные образы были ограничены одной границей. *)
Lemma hm_complete_identity_context_wf :
    forall raw bound level,
    context_wf bound level raw ->
    context_wf bound level (solution_context (fun x => LVar x) raw).
Proof.
  intros raw bound level WF.
  unfold context_wf, solution_context in *.
  apply Forall_forall. intros c Member.
  apply in_map_iff in Member.
  destruct Member as [[B body env] [<- Member]].
  apply Forall_forall with
    (x := {| closure_binders := B; closure_clause := body;
             closure_env := env |}) in WF; [|exact Member].
  unfold closure_wf, solution_closure in *. cbn in *.
  destruct WF as [Env Body]. split.
  - intros b. unfold solution_environment. rewrite subst_logical_identity. apply Env.
  - rewrite (proj2 solution_formula_identity B body). exact Body.
Qed.

(** Наблюдательный стек при тождественной оценке читает лишь имена,
    присутствующие ниже сырой границы исходного локального контекста.
    Сам список кадров остаётся тем же, что передан в предпосылке. *)
Theorem hm_complete_observed_raw_frame_bound :
    forall names frames locals bound level,
    RF.context_wf bound level locals ->
    hm_observed_stack (fun x => LVar x) names frames
      (marked_solution_context (fun x => LVar x)
        (marked_translate_context locals)) ->
    forall x, In x (hm_observed_frames_support frames) -> fst x < bound.
Proof.
  intros names frames locals bound level Raw Observed x Member.
  assert (WF : context_wf bound level
    (erase_context
      (marked_solution_context (fun x => LVar x)
        (marked_translate_context locals)))).
  { rewrite erase_solution_context, erase_marked_translate_context.
    apply hm_complete_identity_context_wf.
    now apply RB.translate_context_wf. }
  pose proof (hm_cover_observed_read_images_wf
    (fun x => LVar x) names frames _ bound level Observed WF x Member)
    as [Below _].
  apply Below. simpl. auto.
Qed.

(** Если исходный полный контекст имеет границу до слота, то слот
    отсутствует в поддержке тех же самых общих кадров. *)
Corollary hm_complete_observed_slot_fresh :
    forall names frames locals ctx slot level,
    ctx = locals ++ hm_context ->
    RF.context_wf (fst slot) level ctx ->
    hm_observed_stack (fun x => LVar x) names frames
      (marked_solution_context (fun x => LVar x)
        (marked_translate_context locals)) ->
    ~ In slot (hm_observed_frames_support frames).
Proof.
  intros names frames locals ctx slot level Context Raw Observed Used.
  assert (Locals : RF.context_wf (fst slot) level locals).
  { subst ctx. unfold RF.context_wf in *. apply Forall_app in Raw. tauto. }
  pose proof (hm_complete_observed_raw_frame_bound names frames locals
    (fst slot) level Locals Observed slot Used).
  lia.
Qed.
