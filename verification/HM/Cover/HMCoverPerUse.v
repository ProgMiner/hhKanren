From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.Unification
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsObservation
  HM.Cover.HMCoverLayoutLift HM.Cover.HMCoverLayoutSupport
  HM.Cover.HMCoverEncoding HM.Cover.HMCoverEncodedModel
  HM.Cover.HMCoverObservedWF HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexical HM.Program.HMProgram
  HM.Constraints.HMConstraintsModelInduction
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Import Substitution.SubstitutionCanonical.

(** * Кодированная модель конкретного layout *)

(** Теперь копия layout и конечное кодирование соединяются для одного
    использования. Поздняя оценка должна моделировать переименованные
    уравнения и совпадать со старой на наблюдаемых портах. Из этих
    локальных предпосылок строится старая scoped-модель; существование
    произвольного общего решения HM здесь не утверждается. *)

(** Кодированное расширение сохраняет исходное выражение, записанное до
    выделения выходного слота. Поэтому модель системы RHS автоматически
    моделирует и дополнительное уравнение выражения с фактическим ground
    значением; глобального ограничения ID в образах [rho] не требуется. *)
Lemma hm_cover_model_preserves_ground_expression :
    forall expr value work bound rho model,
    ids_below bound expr -> same_below bound model rho ->
    subst_logical rho expr = value -> hm_ground_expression value ->
    equations_model model work ->
    equations_model model ((expr, value) :: work).
Proof.
  intros expr value work bound rho model IDs Same Value Ground Equations.
  unfold equations_model in *. constructor; [|exact Equations].
  simpl. rewrite (subst_logical_same_below bound model rho expr IDs Same), Value.
  symmetry. now apply hm_ground_expression_instance.
Qed.

(** Если поздняя модель уже извлечена из чистого вывода RHS, то все
    условия моста кодирования следуют из конкретного старого layout и
    корректности наблюдаемого контекста. Поздняя модель совпадает с
    исходной на читаемых портах; выходной слот поздней модели при этом
    может иметь новое значение.

    Эта теорема не утверждает получения самой поздней модели из replay:
    её существование и фактический поздний вывод остаются отдельным шагом. *)
Theorem hm_cover_layout_encoded_model_from_late :
    forall frames names actual value slot old_start old_level out
      new_slot new_start new_level alpha rho late base,
    hm_layout_expr frames value (LVar slot) old_start old_level out ->
    hm_observed_stack rho names frames actual ->
    (exists context_bound,
      context_wf context_bound old_level (erase_context actual)) ->
    symbolic_canonical_shape (fst slot) alpha ->
    guided_absorbs rho alpha -> scoped_instance rho ->
    snd slot = old_level -> fst slot < old_start ->
    ~ In slot (hm_observed_frames_support frames) ->
    (forall x, In x (hm_observed_frames_support frames) ->
      fst x < old_start /\ fst x < new_start) ->
    (forall x, In x (hm_observed_frames_support frames) -> late x = rho x) ->
    equations_model late
      (equations_instance
        (hm_cover_layout_renaming slot new_slot old_start (hm_layout_stop out)
          new_start old_level new_level) (hm_layout_work out)) ->
    let rename := hm_cover_layout_renaming slot new_slot old_start
      (hm_layout_stop out) new_start old_level new_level in
    let keys := slot :: hm_layout_slots out in
    let table := hm_cover_late_value_table keys rename late in
    let xs := hm_cover_young_values old_level (map snd table) in
    exists model,
      scoped_instance model /\ same_below (fst slot) model rho /\
      guided_absorbs model alpha /\ equations_model model (hm_layout_work out) /\
      (forall x, ~ In x keys -> model x = rho x) /\
      model slot = hm_cover_encode base xs (late new_slot).
Proof.
  intros frames names actual value slot old_start old_level out
    new_slot new_start new_level alpha rho late base Layout Stack WF Canon
    Abs Scoped SlotLevel SlotID Fresh Frames Same LateModel.
  destruct WF as [context_bound WF].
  cbn zeta.
  set (rename := hm_cover_layout_renaming slot new_slot old_start
    (hm_layout_stop out) new_start old_level new_level).
  set (keys := slot :: hm_layout_slots out).
  set (table := hm_cover_late_value_table keys rename late).
  set (xs := hm_cover_young_values old_level (map snd table)).
  destruct (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout) as [IDs Range].
  assert (Unique : NoDup keys).
  { unfold keys. constructor.
    - intro Used. apply Forall_forall with (x := slot) in Range;
        [simpl in Range; lia|exact Used].
    - now apply (NoDup_map_inv fst).
  }
  assert (Levels : Forall (fun x => old_level <= snd x) (hm_layout_slots out)).
  { exact (hm_cover_layout_slots_level _ _ _ _ _ _ Layout). }
  assert (KeyRange : Forall (fun x => fst slot <= fst x /\
      old_level <= snd x) keys).
  { unfold keys. constructor.
    - split; [lia|lia].
    - apply Forall_forall. intros x Used.
      apply Forall_forall with (x := x) in Range; [|exact Used].
      apply Forall_forall with (x := x) in Levels; [|exact Used]. lia. }
  assert (Ports : forall a b, In (a, b) (hm_layout_work out) ->
    forall x, In x (term_logical_support a ++ term_logical_support b) ->
    In x keys \/ rho x = hm_cover_encode base xs (subst_logical late (rename x))).
  { intros a b Work x Used.
    destruct (hm_cover_layout_work_logical_origin _ _ _ _ _ _ Layout
      a b x Work Used) as [Root|[Frame|Private]].
    - simpl in Root. destruct Root as [Equal|[]]. subst x.
      left. unfold keys. now left.
    - right. eapply hm_cover_observed_read_late_agreement;
        [exact Stack|exact WF|exact Frame| |].
      + unfold rename, hm_cover_layout_renaming.
        rewrite hm_cover_layout_rename_old_port.
        * reflexivity.
        * exact (proj1 (Frames x Frame)).
        * intro Equal. subst x. contradiction.
      + now apply Same.
    - left. unfold keys. now right. }
  assert (Eigen : forall a b, In (a, b) (hm_layout_work out) ->
    forall x, In (hm_cover_eigen x)
      (hm_cover_term_leaves a ++ hm_cover_term_leaves b) ->
      ~ In (hm_cover_eigen x) xs).
  { intros a b Work x Used. unfold xs, table.
    eapply hm_cover_observed_layout_eigen_protected; eauto. }
  destruct (hm_cover_encoded_model_from_late (fst slot) old_level alpha rho base
    keys rename late (hm_layout_work out) Canon Abs Scoped Unique KeyRange
    LateModel Ports Eigen) as (model & ModelScoped & Below & ModelAbs &
      Equations & Outside & At).
  exists model. split; [exact ModelScoped|]. split; [exact Below|].
  split; [exact ModelAbs|]. split; [exact Equations|].
  split; [exact Outside|].
  rewrite At by (unfold keys; now left).
  unfold rename, hm_cover_layout_renaming.
  rewrite hm_cover_layout_rename_output. reflexivity.
Qed.

(** Чистый вывод RHS в сохранённом хвосте порождает позднюю модель
    переименованной системы. Поздний выходной слот отдельно назначается
    фактическому типу [result]; его нельзя считать совпадающим с [rho].
    Читаемые старые порты при этом остаются в точности под [rho]. *)
Theorem hm_cover_late_model_from_rhs :
    forall source h r n level rho names frames actual value result
      old_slot old_start old_level out new_slot new_start,
    hm_layout_wellscoped frames value -> hm_ground_expression value ->
    hm_layout_expr frames value (LVar old_slot) old_start old_level out ->
    old_level <= level -> snd old_slot = old_level -> snd new_slot = level ->
    fst old_slot < old_start -> fst new_slot < new_start ->
    ~ In old_slot (hm_observed_frames_support frames) ->
    ~ In new_slot (hm_observed_frames_support frames) ->
    (forall x, In x (hm_observed_frames_support frames) ->
      fst x < old_start /\ fst x < new_start) ->
    scoped_instance rho -> scoped_term level result ->
    hm_observed_stack rho names frames actual ->
    hm_lexical_stack names actual -> hm_layout_stack_linear frames ->
    ranked_uniform h r n level
      (actual ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) result)) ->
    exists late,
      late new_slot = result /\
      (forall x, In x (hm_observed_frames_support frames) -> late x = rho x) /\
      equations_model late
        (equations_instance
          (hm_cover_layout_renaming old_slot new_slot old_start
            (hm_layout_stop out) new_start old_level level)
          (hm_layout_work out)).
Proof.
  intros source h r n level rho names frames actual value result old_slot
    old_start old_level out new_slot new_start Scope Ground Layout Level
    OldLevel NewLevel OldSlot NewSlot OldFresh NewFresh Frames Scoped Result
    Stack Lexical Linear Derivation.
  destruct (hm_cover_layout_lift frames value old_slot new_slot old_start
    old_level out new_start level Scope Ground Layout Level OldLevel NewLevel
    OldSlot NewSlot OldFresh NewFresh Frames)
    as (new_out & NewLayout & Stop & Slots & Work).
  set (base_model := hm_constraint_extend [(new_slot, result)] rho).
  assert (BaseScoped : scoped_instance base_model).
  { unfold base_model. apply hm_constraint_extend_scoped; [exact Scoped|].
    constructor; [simpl; now rewrite NewLevel|constructor]. }
  assert (BaseStack : hm_observed_stack base_model names frames actual).
  { unfold base_model. apply hm_observed_stack_extend; [exact Stack|].
    intros x Used. simpl. intros [Equal|[]]. apply NewFresh. now subst x. }
  assert (TargetBound : ids_below new_start (LVar new_slot)).
  { unfold ids_below. simpl. intros i [Equal|[]]. subst i. exact NewSlot. }
  assert (BaseOutput : base_model new_slot = result).
  { unfold base_model. simpl. destruct (variable_eq_dec new_slot new_slot);
      congruence. }
  assert (ActualDerivation : ranked_uniform h r n level
    (actual ++ marked_solution_context source (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 value (hm_names names)
      (subst_logical base_model (LVar new_slot))))).
  { simpl. now rewrite BaseOutput. }
  destruct (hm_observed_canonical_layout_model source h r n level base_model
    names frames actual value (LVar new_slot) new_start new_out
    BaseScoped BaseStack Lexical Linear Ground TargetBound
    ltac:(intros x Used; exact (proj2 (Frames x Used)))
    ActualDerivation NewLayout)
    as (assignments & Table & Values & ExtendedScoped & Below & ExtendedStack &
      Equations).
  exists (hm_constraint_extend assignments base_model). split.
  - rewrite (Below new_slot NewSlot). exact BaseOutput.
  - split.
    + intros x Used. rewrite (Below x (proj2 (Frames x Used))).
      unfold base_model. apply hm_constraint_extend_outside. simpl.
      intros [Equal|[]]. apply NewFresh. now subst x.
    + now rewrite <- Work.
Qed.

(** Полная кодированная модель старого layout из чистого вывода RHS в
    сохранённом хвосте. Поздний слот выбирается свежим относительно
    читаемых кадров, а фактический тип назначается ему только в текущем
    мире. Старое состояние сохраняется вне выходного и приватных слотов;
    [alpha] поглощается глобально на всех уровнях.

    Само получение чистого вывода RHS из конкретного использования
    сохранённого закона здесь не предполагается доказанным: этот вывод
    передаётся как явная предпосылка, а не как результат поиска. *)
Theorem hm_cover_per_use_encoded_model :
    forall source h r n level rho alpha names frames actual value result
      old_slot old_start old_level out new_slot new_start base,
    hm_layout_wellscoped frames value -> hm_ground_expression value ->
    hm_layout_expr frames value (LVar old_slot) old_start old_level out ->
    old_level <= level -> snd old_slot = old_level -> snd new_slot = level ->
    fst old_slot < old_start -> fst new_slot < new_start ->
    ~ In old_slot (hm_observed_frames_support frames) ->
    ~ In new_slot (hm_observed_frames_support frames) ->
    (forall x, In x (hm_observed_frames_support frames) ->
      fst x < old_start /\ fst x < new_start) ->
    scoped_instance rho -> scoped_term level result ->
    symbolic_canonical_shape (fst old_slot) alpha -> guided_absorbs rho alpha ->
    hm_observed_stack rho names frames actual ->
    (exists context_bound,
      context_wf context_bound old_level (erase_context actual)) ->
    hm_lexical_stack names actual -> hm_layout_stack_linear frames ->
    ranked_uniform h r n level
      (actual ++ marked_solution_context source (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) result)) ->
    exists model xs,
      scoped_instance model /\ same_below (fst old_slot) model rho /\
      guided_absorbs model alpha /\ equations_model model (hm_layout_work out) /\
      (forall x, ~ In x (old_slot :: hm_layout_slots out) -> model x = rho x) /\
      model old_slot = hm_cover_encode base xs result /\
      ((forall c, In c (term_constants result) -> c < base) ->
        hm_cover_decode base xs (model old_slot) = result).
Proof.
  intros source h r n level rho alpha names frames actual value result old_slot
    old_start old_level out new_slot new_start base Scope Ground Layout Level
    OldLevel NewLevel OldSlot NewSlot OldFresh NewFresh Frames Scoped Result
    Canon Abs Stack WF Lexical Linear Derivation.
  destruct (hm_cover_late_model_from_rhs source h r n level rho names frames
    actual value result old_slot old_start old_level out new_slot new_start
    Scope Ground Layout Level OldLevel NewLevel OldSlot NewSlot OldFresh NewFresh
    Frames Scoped Result Stack Lexical Linear Derivation)
    as (late & Output & Reads & Equations).
  destruct (hm_cover_layout_encoded_model_from_late frames names actual value
    old_slot old_start old_level out new_slot new_start level alpha rho late base
    Layout Stack WF Canon Abs Scoped OldLevel OldSlot OldFresh Frames Reads Equations)
    as (model & ModelScoped & Below & ModelAbs & ModelEquations & Outside & Slot).
  exists model.
  eexists.
  split; [exact ModelScoped|]. split; [exact Below|].
  split; [exact ModelAbs|]. split; [exact ModelEquations|].
  split; [exact Outside|]. rewrite Output in Slot.
  split; [exact Slot|]. intros Fresh. rewrite Slot.
  apply hm_cover_decode_encode. intros c Used. left. now apply Fresh.
Qed.
