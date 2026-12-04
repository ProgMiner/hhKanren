From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalLookup
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsWitness
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsObservation
  HM.Cover.HMCoverEncoding HM.Cover.HMCoverPerUse
  Unification.Unification
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import Substitution.SubstitutionCanonical.

(** * Фактическое использование сохранённого закона *)

(** Переход от данных отдельного обратного фокуса к модели начинается с
    replay его посылки: при условиях на старый стек и более поздние кадры
    из фокуса извлекаются выбранный тип и вывод правой части. Затем при
    дополнительных условиях layout и наблюдаемости строится кодированная
    модель; равенство с головой производной доказывается в другом разделе. *)

(** Реальный обратный вывод выбранного закона с фиксированным RHS раскрывает
    допустимый свидетель типа и посылку с тем же самым RHS и типом.
    Лексический replay удаляет более поздние кадры без изменения ранга и
    высоты посылки. Это не предполагает успеха поиска и не подменяет
    фактический [symbolic_derived] готовым экземпляром. *)
Theorem hm_cover_fixed_law_rhs_replay :
    forall h r n level source later names old B (env : environment B)
      c key value p target,
    hm_lexical_stack names old ->
    (forall d, In d later ->
      exists k, ~ In k names /\
        hm_environment_keyed_tree k (marked_env d) (marked_body d)) ->
    HMConstraintsExtraction.hm_lexical_law_at names key value env c ->
    ranked_uniform_back h r n level
      (later ++ old ++
        marked_solution_context source (marked_translate_context hm_context))
      B env c p target ->
    exists witness hb,
      hm_ground_expression value /\ runtime_term_wf n level witness /\ hb < h /\
      p = hm_binding /\ target = Con (EVar key) witness /\
      ranked_uniform hb r n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names names) witness)).
Proof.
  intros h r n level source later names old B env c key value p target
    Stack Later Shape Back.
  remember (later ++ old ++
    marked_solution_context source (marked_translate_context hm_context))
    as full eqn:Context in Back.
  induction Back; cbn [HMConstraintsExtraction.hm_lexical_law_at]
    in Shape; try contradiction.
  destruct Shape as [Ground All].
  match goal with
  | D : ranked_uniform_back _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (hm_constraint_law_instance_observe _ _ _ _ _ _ _ _ _ _
        D names key value witness (All witness))
        as (hb & Less & Pred & Target & RHS)
  end.
  exists witness, hb. split; [exact Ground|]. split; [assumption|].
  split; [lia|]. split; [exact Pred|]. split; [exact Target|].
  subst d. eapply hm_ranked_typing_delete_later; eauto.
Qed.

(** Фактический обратный вывод старого закона даёт кодированную модель
    исходного RHS-layout для точного выбранного типа. Допустимость
    свидетеля проверяется в текущем мире; кодированная модель остаётся
    глобально scoped в старых мирах и моделирует добавочное уравнение для
    любого сохранённого до выделения ground-выражения. Равенство с головой
    новой производной и перенос продолжения сюда не включены. *)
Theorem hm_cover_fixed_law_encoded_model :
    forall h r n level source later names old B (env : environment B)
      c key value p target frames rho alpha slot old_start old_level out
      new_slot new_start base,
    hm_lexical_stack names old ->
    (forall d, In d later ->
      exists k, ~ In k names /\
        hm_environment_keyed_tree k (marked_env d) (marked_body d)) ->
    HMConstraintsExtraction.hm_lexical_law_at names key value env c ->
    ranked_uniform_back h r n level
      (later ++ old ++
        marked_solution_context source (marked_translate_context hm_context))
      B env c p target ->
    hm_layout_wellscoped frames value ->
    hm_layout_expr frames value (LVar slot) old_start old_level out ->
    old_level <= level -> snd slot = old_level -> snd new_slot = level ->
    fst slot < old_start -> fst new_slot < new_start ->
    ~ In slot (hm_observed_frames_support frames) ->
    ~ In new_slot (hm_observed_frames_support frames) ->
    (forall x, In x (hm_observed_frames_support frames) ->
      fst x < old_start /\ fst x < new_start) ->
    scoped_instance rho ->
    symbolic_canonical_shape (fst slot) alpha -> guided_absorbs rho alpha ->
    hm_observed_stack rho names frames old ->
    (exists context_bound,
      context_wf context_bound old_level (erase_context old)) ->
    hm_layout_stack_linear frames ->
    exists witness hb model xs,
      runtime_term_wf n level witness /\ hb < h /\ p = hm_binding /\
      target = Con (EVar key) witness /\
      scoped_instance model /\ same_below (fst slot) model rho /\
      guided_absorbs model alpha /\ equations_model model (hm_layout_work out) /\
      (forall expr frozen, ids_below (fst slot) expr ->
        subst_logical rho expr = frozen -> hm_ground_expression frozen ->
        equations_model model ((expr, frozen) :: hm_layout_work out)) /\
      (forall x, ~ In x (slot :: hm_layout_slots out) -> model x = rho x) /\
      model slot = hm_cover_encode base xs witness /\
      ((forall k, In k (term_constants witness) -> k < base) ->
        hm_cover_decode base xs (model slot) = witness).
Proof.
  intros h r n level source later names old B env c key value p target frames
    rho alpha slot old_start old_level out new_slot new_start base Stack Later
    Shape Back Scope Layout Level SlotLevel NewLevel SlotID NewID SlotFresh
    NewFresh Frames Scoped Canon Abs Observed WF Linear.
  destruct (hm_cover_fixed_law_rhs_replay h r n level source later names old
    B env c key value p target Stack Later Shape Back)
    as (witness & hb & Ground & Witness & Height & Pred & Head & RHS).
  destruct Witness as [WitnessIDs WitnessLevel].
  destruct (hm_cover_per_use_encoded_model source hb r n level rho alpha names
    frames old value witness slot old_start old_level out new_slot new_start base
    Scope Ground Layout Level SlotLevel NewLevel SlotID NewID SlotFresh NewFresh
    Frames Scoped WitnessLevel Canon Abs Observed WF Stack Linear RHS)
    as (model & xs & ModelScoped & Below & ModelAbs & Equations & Outside & Out & Decode).
  exists witness, hb, model, xs. split; [now split|].
  split; [exact Height|]. split; [exact Pred|]. split; [exact Head|].
  split; [exact ModelScoped|]. split; [exact Below|]. split; [exact ModelAbs|].
  split; [exact Equations|]. split.
  - intros expr frozen IDs Value IsGround.
    eapply hm_cover_model_preserves_ground_expression; eauto.
  - split; [exact Outside|]. now split.
Qed.
