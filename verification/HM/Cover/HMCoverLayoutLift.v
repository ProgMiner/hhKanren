From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution Matching.MatchingSoundness
  HM.Program.HMProgram HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsLinear
  HM.Constraints.HMConstraintsObservation HM.Constraints.HMConstraintsWitness
  Unification.Unification
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Копирование layout в более поздний мир *)

(** Для конкретного повторного использования необходимо сопоставить
    исходную систему ограничений с её копией в более позднем мире. Ниже
    отдельно переименовываются выходной слот и приватные слоты layout;
    сохранённые порты контекста не должны случайно попасть в этот диапазон.
    Условия свежести и уровней формулируются в соответствующих леммах,
    а не следуют из одного определения переименования. *)

(** Переименование переносит выходной слот отдельно, затем сдвигает ID
    приватного полуоткрытого интервала и повышает уровни приватных слотов.
    Все прочие логические имена, включая сохранённые контекстные порты,
    остаются на месте. Eigen-имена в термах подстановка не изменяет. *)
Definition hm_cover_layout_rename_var
    (old_slot new_slot : variable) (old_start old_stop new_start
      old_level new_level : nat) (x : variable) : variable :=
  if variable_eq_dec x old_slot then new_slot
  else if (old_start <=? fst x) && (fst x <? old_stop)
       then (new_start + (fst x - old_start),
         snd x + (new_level - old_level))
       else x.

(** Одновременная подстановка только переименовывает логические имена;
    образы не подставляются друг в друга повторно. *)
Definition hm_cover_layout_renaming old_slot new_slot old_start old_stop
    new_start old_level new_level : variable -> runtime_term :=
  fun x => LVar (hm_cover_layout_rename_var old_slot new_slot old_start
    old_stop new_start old_level new_level x).

(** Применение переименования к обеим сторонам конечной системы. *)
Definition hm_cover_layout_rename_work
    (rename : variable -> runtime_term) (work : list equation) : list equation :=
  map (fun ab => (instance rename (fst ab), instance rename (snd ab))) work.

(** Исходный выходной слот переходит именно в выбранный свежий слот. *)
Lemma hm_cover_layout_rename_output :
    forall old_slot new_slot old_start old_stop new_start old_level new_level,
    hm_cover_layout_rename_var old_slot new_slot old_start old_stop new_start
      old_level new_level old_slot = new_slot.
Proof.
  intros. unfold hm_cover_layout_rename_var.
  destruct (variable_eq_dec old_slot old_slot); congruence.
Qed.

(** Сохранённый порт ниже старого приватного интервала не изменяется,
    если он не является самим выходным слотом. *)
Lemma hm_cover_layout_rename_old_port :
    forall old_slot new_slot old_start old_stop new_start old_level new_level x,
    fst x < old_start -> x <> old_slot ->
    hm_cover_layout_rename_var old_slot new_slot old_start old_stop new_start
      old_level new_level x = x.
Proof.
  intros old_slot new_slot old_start old_stop new_start old_level new_level
    x Bound Different.
  unfold hm_cover_layout_rename_var.
  destruct (variable_eq_dec x old_slot); [contradiction|].
  assert ((old_start <=? fst x) = false) by (apply Nat.leb_gt; exact Bound).
  now rewrite H.
Qed.

(** Имена приватного интервала переходят в новые слоты с тем же смещением
    ID и сдвигом уровня; выходной слот не находится внутри интервала. *)
Lemma hm_cover_layout_rename_private :
    forall old_slot new_slot old_start old_stop new_start old_level new_level x,
    fst old_slot < old_start ->
    old_start <= fst x -> fst x < old_stop ->
    hm_cover_layout_rename_var old_slot new_slot old_start old_stop new_start
      old_level new_level x =
      (new_start + (fst x - old_start), snd x + (new_level - old_level)).
Proof.
  intros old_slot new_slot old_start old_stop new_start old_level new_level
    x Slot Start Stop.
  unfold hm_cover_layout_rename_var.
  destruct (variable_eq_dec x old_slot) as [Equal|Different].
  - subst x. lia.
  - assert (Le : (old_start <=? fst x) = true) by (now apply Nat.leb_le).
    assert (Lt : (fst x <? old_stop) = true) by (now apply Nat.ltb_lt).
    now rewrite Le, Lt.
Qed.

(** Любой терм старого контекстного порта остаётся буквально тем же:
    его ID ограничены старым началом, а выходной слот в нём отсутствует.
    Eigen-имена и произвольные FOHH-конструкторы также сохраняются. *)
Lemma hm_cover_layout_rename_old_term :
    forall old_slot new_slot old_start old_stop new_start old_level new_level t,
    ids_below old_start t -> ~ occurs old_slot t ->
    instance (hm_cover_layout_renaming old_slot new_slot old_start old_stop
      new_start old_level new_level) t = t.
Proof.
  intros old_slot new_slot old_start old_stop new_start old_level new_level
    t Below Absent.
  transitivity (instance (fun x => LVar x) t); [|apply instance_identity].
  apply instance_occurs_agree. intros x Occurs.
  unfold hm_cover_layout_renaming.
  rewrite hm_cover_layout_rename_old_port.
  - reflexivity.
  - apply Below. now apply occurs_id_in_term_ids.
  - intros Equal. subst x. contradiction.
Qed.

(** Каждый приватный слот старого layout переходит в заданный свежий
    полуоткрытый диапазон новых ID. Это не утверждает ещё соответствия
    самих деревьев layout или их систем уравнений. *)
Lemma hm_cover_layout_renamed_slots_range :
    forall frames value typ old_slot new_slot old_start old_level old_out
      new_start new_level,
    hm_layout_expr frames value typ old_start old_level old_out ->
    fst old_slot < old_start ->
    Forall (fun x => new_start <= fst x <
      new_start + (hm_layout_stop old_out - old_start))
      (map (hm_cover_layout_rename_var old_slot new_slot old_start
        (hm_layout_stop old_out) new_start old_level new_level)
        (hm_layout_slots old_out)).
Proof.
  intros frames value typ old_slot new_slot old_start old_level old_out
    new_start new_level Layout Slot.
  destruct (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout) as [_ Range].
  apply Forall_forall. intros y Member.
  apply in_map_iff in Member. destruct Member as [x [Equal InSlots]].
  subst y. apply Forall_forall with (x := x) in Range; [|exact InSlots].
  destruct Range as [Start Stop].
  rewrite hm_cover_layout_rename_private by assumption. simpl. lia.
Qed.

(** Число внешних кванторов линейной фактной схемы зависит только от её
    синтаксиса, а не от окружения, начального ID или уровня мира. *)
Fixpoint hm_cover_fact_arity {B} (c : marked_clause B) : nat :=
  match c with
  | MDForall body => S (hm_cover_fact_arity body)
  | _ => 0
  end.

(** Успешный layout фактного телескопа выделяет ровно по одному слоту на
    каждый его квантор, включая вакуумные кванторы. *)
Lemma hm_cover_fact_layout_arity :
    forall B (c : marked_clause B) env key start level stop slots typ,
    hm_layout_fact c env key start level = Some (stop, slots, typ) ->
    length slots = hm_cover_fact_arity c.
Proof.
  intros B c. induction c; intros env key start level stop slots typ Run;
    cbn [hm_layout_fact hm_cover_fact_arity] in Run |- *; try discriminate.
  - destruct (Nat.eq_dec n hm_binding); [|discriminate].
    destruct (instantiate env t) as [x|x|x|k|a b]; try discriminate.
    destruct a as [z|k|z|tag|u v]; try discriminate.
    destruct (variable_eq_dec k key); [|discriminate].
    inversion Run. reflexivity.
  - destruct (hm_layout_fact c (extend_environment (LVar (start, level)) env)
      key (S start) level) as [[[next tail] result]|] eqn:Inner;
      try discriminate.
    inversion Run; subst. simpl. f_equal.
    exact (IHc _ _ _ _ _ _ _ Inner).
Qed.

(** Аффинный сдвиг ID переводит любой конечный последовательный диапазон
    в диапазон той же длины с новым началом. *)
Lemma hm_cover_shift_seq :
    forall count old_start new_start,
    map (fun x => new_start + (x - old_start)) (seq old_start count) =
      seq new_start count.
Proof.
  induction count as [|count IH]; intros old_start new_start; simpl.
  - reflexivity.
  - f_equal; [lia|].
    transitivity
      (map (fun x => S new_start + (x - S old_start)) (seq (S old_start) count)).
    + apply map_ext_in. intros x Member.
      apply in_seq in Member. lia.
    + apply IH.
Qed.

(** Два успешных раскрытия одной фактной схемы имеют одинаковое число
    кванторов и соответствующие слоты при переносе ID и уровня.
    Уравнение для конечной головы доказывается отдельно. *)
Theorem hm_cover_fact_layout_slots_lift :
    forall B (c : marked_clause B) env1 env2 key old_start old_level
      old_stop old_slots old_typ new_start new_level new_stop new_slots new_typ
      old_slot new_slot,
    hm_layout_fact c env1 key old_start old_level =
      Some (old_stop, old_slots, old_typ) ->
    hm_layout_fact c env2 key new_start new_level =
      Some (new_stop, new_slots, new_typ) ->
    fst old_slot < old_start -> old_level <= new_level ->
    new_stop = new_start + (old_stop - old_start) /\
    new_slots =
      map (hm_cover_layout_rename_var old_slot new_slot old_start old_stop
        new_start old_level new_level) old_slots.
Proof.
  intros B c env1 env2 key old_start old_level old_stop old_slots old_typ
    new_start new_level new_stop new_slots new_typ old_slot new_slot
    Old New Slot Level.
  pose proof (hm_cover_fact_layout_arity B c env1 key old_start old_level
    old_stop old_slots old_typ Old) as OldLen.
  pose proof (hm_cover_fact_layout_arity B c env2 key new_start new_level
    new_stop new_slots new_typ New) as NewLen.
  pose proof (hm_layout_fact_slot_range B c env1 key old_start old_level
    old_stop old_slots old_typ Old) as (OldEnd & OldIDs & OldLevels).
  pose proof (hm_layout_fact_slot_range B c env2 key new_start new_level
    new_stop new_slots new_typ New) as (NewEnd & NewIDs & NewLevels).
  assert (Lengths : length old_slots = length new_slots) by lia.
  split; [lia|].
  rewrite (hm_world_pairs_from_ids new_slots new_level NewLevels), NewIDs.
  rewrite <- Lengths.
  rewrite (hm_world_pairs_from_ids old_slots old_level OldLevels), OldIDs.
  rewrite map_map.
  transitivity
    (map (fun id => (new_start + (id - old_start), new_level))
      (seq old_start (length old_slots))).
  - rewrite length_map, length_seq.
    rewrite <- (hm_cover_shift_seq (length old_slots) old_start new_start).
    now rewrite map_map.
  - apply map_ext_in. intros id Member.
    apply in_seq in Member.
    rewrite hm_cover_layout_rename_private; simpl; try lia.
    f_equal; lia.
Qed.

(** Тот же перенос фактных слотов без выделенного внешнего выходного
    имени; применим и когда начало приватного диапазона равно нулю. *)
Lemma hm_cover_fact_layout_slots_affine :
    forall B (c : marked_clause B) env key old_start old_level
      old_stop old_slots old_typ new_start new_level new_stop new_slots new_typ,
    hm_layout_fact c env key old_start old_level =
      Some (old_stop, old_slots, old_typ) ->
    hm_layout_fact c env key new_start new_level =
      Some (new_stop, new_slots, new_typ) ->
    old_level <= new_level ->
    new_stop = new_start + (old_stop - old_start) /\
    new_slots = map (fun x =>
      (new_start + (fst x - old_start), snd x + (new_level - old_level))) old_slots.
Proof.
  intros B c env key old_start old_level old_stop old_slots old_typ
    new_start new_level new_stop new_slots new_typ Old New Level.
  pose proof (hm_cover_fact_layout_arity B c env key old_start old_level
    old_stop old_slots old_typ Old) as OldLen.
  pose proof (hm_cover_fact_layout_arity B c env key new_start new_level
    new_stop new_slots new_typ New) as NewLen.
  pose proof (hm_layout_fact_slot_range B c env key old_start old_level
    old_stop old_slots old_typ Old) as (OldEnd & OldIDs & OldLevels).
  pose proof (hm_layout_fact_slot_range B c env key new_start new_level
    new_stop new_slots new_typ New) as (NewEnd & NewIDs & NewLevels).
  assert (Lengths : length old_slots = length new_slots) by lia.
  split; [lia|].
  rewrite (hm_world_pairs_from_ids new_slots new_level NewLevels), NewIDs.
  rewrite <- Lengths.
  rewrite (hm_world_pairs_from_ids old_slots old_level OldLevels), OldIDs.
  rewrite map_map, length_map, length_seq.
  rewrite <- (hm_cover_shift_seq (length old_slots) old_start new_start).
  rewrite map_map. apply map_ext_in. intros x Member. simpl. f_equal; lia.
Qed.

(** Тождественная подстановка сохраняет формульный терм без сравнения
    функций окружения. *)
Lemma hm_cover_solution_term_identity :
    forall B (t : term B), solution_term (fun x => LVar x) t = t.
Proof.
  intros B t. induction t; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Тождественная подстановка сохраняет фактное дерево. *)
Lemma hm_cover_fact_solution_identity :
    forall B (c : marked_clause B) env key,
    hm_lexical_fact_tree key env c ->
    marked_solution_clause (fun x => LVar x) c = c.
Proof.
  intros B c. induction c; intros env key Shape;
    cbn [hm_lexical_fact_tree marked_solution_clause] in *; try contradiction.
  - now rewrite hm_cover_solution_term_identity.
  - f_equal. exact (IHc (extend_environment (Cst 0) env) key (Shape (Cst 0))).
  - destruct Shape as [Left Right]. f_equal.
    + eapply IHc1. exact Left.
    + eapply IHc2. exact Right.
Qed.

(** Поточечное соответствие символических слотов и конкретных значений
    переносится на вектор раскрытия телескопа. *)
Lemma hm_cover_fact_slot_witnesses :
    forall (xs ys : list variable) (theta : variable -> runtime_term),
    Forall2 (fun x y => theta x = LVar y) xs ys ->
    Forall2 (fun x w => theta x = w) xs (map LVar ys).
Proof.
  intros xs ys theta Pairs. induction Pairs; simpl; constructor; auto.
Qed.

(** Точное равенство раскрытого типа двух layout одной линейной схемы.
    Требуется совпадение переименования только на конечной реально
    читаемой поддержке замыкания; неиспользуемые значения зависимого
    окружения могут быть произвольны. *)
Theorem hm_cover_linear_fact_type_rename :
    forall B (c : marked_clause B) env key old_start old_level
      old_stop old_slots old_typ new_start new_level new_stop new_slots new_typ
      theta,
    hm_layout_linear_fact key env c ->
    hm_layout_fact c env key old_start old_level =
      Some (old_stop, old_slots, old_typ) ->
    hm_layout_fact c env key new_start new_level =
      Some (new_stop, new_slots, new_typ) ->
    (forall x, In x (hm_fact_closure_support c env) -> theta x = LVar x) ->
    Forall2 (fun x y => theta x = LVar y) old_slots new_slots ->
    instance theta old_typ = new_typ.
Proof.
  intros B c env key old_start old_level old_stop old_slots old_typ
    new_start new_level new_stop new_slots new_typ theta Shape Old New
    Fixed Slots.
  pose proof (hm_layout_linear_is_fact B c env key Shape) as Fact.
  pose proof (hm_layout_fact_trace B c env key old_start old_level
    old_stop old_slots old_typ Old) as OldTrace.
  pose proof (hm_layout_fact_trace B c env key new_start new_level
    new_stop new_slots new_typ New) as NewTrace.
  assert (Clause : marked_solution_clause theta c = c).
  { transitivity (marked_solution_clause (fun x => LVar x) c).
    - eapply hm_fact_solution_clause_support; [exact Fact|].
      intros x Used. apply Fixed.
      unfold hm_fact_closure_support. apply in_or_app. now left.
    - exact (hm_cover_fact_solution_identity B c env key Fact). }
  assert (Env : forall b, In b (clause_binder_support (erase_clause c)) ->
    instance theta (env b) = env b).
  { intros b Used.
    transitivity (instance (fun x => LVar x) (env b)); [|apply instance_identity].
    apply hm_fact_instance_support. intros x Occurs.
    apply Fixed. unfold hm_fact_closure_support. apply in_or_app. right.
    apply in_flat_map. exists b. auto. }
  assert (Trace : hm_fact_witness_trace (marked_solution_clause theta c)
    env key new_typ (map LVar new_slots)).
  { now rewrite Clause. }
  destruct (hm_fact_trace_symbolic_lift B c env key Fact theta env new_typ
    (map LVar new_slots) old_slots Trace Env
    (hm_cover_fact_slot_witnesses old_slots new_slots theta Slots))
    as (symbolic & _ & SymbolicTrace & Value).
  assert (symbolic = old_typ).
  { eapply hm_linear_trace_type_unique; [exact Shape|exact SymbolicTrace|exact OldTrace]. }
  now subst symbolic.
Qed.

(** Для конкретного аффинного переименования совпадают и телескоп слотов,
    и его раскрытый тип. Ограничивается только конечная читаемая
    поддержка схемы; весь тип окружения [B] остаётся произвольным. *)
Theorem hm_cover_linear_fact_affine_lift :
    forall B (c : marked_clause B) env key old_start old_level
      old_stop old_slots old_typ new_start new_level new_stop new_slots new_typ
      old_slot new_slot,
    hm_layout_linear_fact key env c ->
    hm_layout_fact c env key old_start old_level =
      Some (old_stop, old_slots, old_typ) ->
    hm_layout_fact c env key new_start new_level =
      Some (new_stop, new_slots, new_typ) ->
    fst old_slot < old_start -> old_level <= new_level ->
    ~ In old_slot (hm_fact_closure_support c env) ->
    (forall x, In x (hm_fact_closure_support c env) -> fst x < old_start) ->
    new_stop = new_start + (old_stop - old_start) /\
    new_slots =
      map (hm_cover_layout_rename_var old_slot new_slot old_start old_stop
        new_start old_level new_level) old_slots /\
    instance (hm_cover_layout_renaming old_slot new_slot old_start old_stop
      new_start old_level new_level) old_typ = new_typ.
Proof.
  intros B c env key old_start old_level old_stop old_slots old_typ new_start
    new_level new_stop new_slots new_typ old_slot new_slot Shape Old New
    Slot Level Absent Bound.
  destruct (hm_cover_fact_layout_slots_lift B c env env key old_start old_level
    old_stop old_slots old_typ new_start new_level new_stop new_slots new_typ
    old_slot new_slot Old New Slot Level) as [Stop Slots].
  split; [exact Stop|]. split; [exact Slots|].
  eapply (hm_cover_linear_fact_type_rename B c env key old_start old_level
    old_stop old_slots old_typ new_start new_level new_stop new_slots new_typ
    (hm_cover_layout_renaming old_slot new_slot old_start old_stop
      new_start old_level new_level)); [exact Shape|exact Old|exact New| |].
  - intros x Used. unfold hm_cover_layout_renaming.
    rewrite hm_cover_layout_rename_old_port; [reflexivity|now apply Bound|].
    intros Equal. subst x. contradiction.
  - rewrite Slots. clear Old New Slots Stop.
    induction old_slots as [|x xs IH]; simpl; constructor; auto.
Qed.

(** Всякая логическая переменная прочитанного мономорфного кадра входит
    в конечную поддержку чтения полного стека. *)
Lemma hm_cover_mono_read_support :
    forall frames i typ x,
    nth_error frames i = Some (hm_cmono typ) ->
    In x (term_logical_support typ) ->
    In x (hm_observed_frames_support frames).
Proof.
  induction frames as [|frame frames IH]; intros [|i] typ x At Used;
    simpl in At; try discriminate.
  - inversion At; subst frame. simpl. apply in_or_app. now left.
  - destruct frame; simpl; try (apply in_or_app; right); eapply IH; eauto.
Qed.

(** Отношение кадров для усиленной индукции. Мономорфный порт
    переименовывается; фактная схема сохраняется буквально, если
    подстановка тождественна на её конечной читаемой поддержке;
    сохранённое ground-выражение закона не меняется. *)
Inductive hm_cover_frame_image (theta : variable -> runtime_term) :
    hm_constraint_frame -> hm_constraint_frame -> Prop :=
| hm_cover_frame_image_mono : forall typ,
    hm_cover_frame_image theta (hm_cmono typ) (hm_cmono (instance theta typ))
| hm_cover_frame_image_fact : forall key c,
    (forall x, In x (hm_fact_closure_support (marked_body c) (marked_env c)) ->
      theta x = LVar x) ->
    hm_cover_frame_image theta (hm_cfact key c) (hm_cfact key c)
| hm_cover_frame_image_law : forall value,
    hm_cover_frame_image theta (hm_claw value) (hm_claw value).

(** Тождественность на конечной поддержке всего стека даёт его
    поэлементное соответствие самому себе. При этом не сравниваются
    неиспользуемые значения окружений фактных замыканий. *)
Lemma hm_cover_frames_image_identity :
    forall frames theta,
    (forall x, In x (hm_observed_frames_support frames) -> theta x = LVar x) ->
    Forall2 (hm_cover_frame_image theta) frames frames.
Proof.
  induction frames as [|frame frames IH]; intros theta Fixed.
  - constructor.
  - destruct frame as [key c|typ|value]; simpl in Fixed.
    + constructor.
      * apply hm_cover_frame_image_fact. intros x Used.
        apply Fixed. apply in_or_app. now left.
      * apply IH. intros x Used. apply Fixed. apply in_or_app. now right.
    + assert (Same : instance theta typ = typ).
      { transitivity (instance (fun x => LVar x) typ); [|apply instance_identity].
        apply hm_fact_instance_support. intros x Used.
        apply Fixed. apply in_or_app. now left. }
      constructor.
      * pose proof (hm_cover_frame_image_mono theta typ) as Image.
        now rewrite Same in Image.
      * apply IH. intros x Used. apply Fixed. apply in_or_app. now right.
    + constructor; [apply hm_cover_frame_image_law|].
      apply IH. exact Fixed.
Qed.

(** Конкретное аффинное переименование верхнего уровня фиксирует все
    старые кадры при исходных ограничениях их читаемой поддержки. *)
Lemma hm_cover_frames_affine_identity :
    forall frames old_slot new_slot old_start old_stop new_start
      old_level new_level,
    ~ In old_slot (hm_observed_frames_support frames) ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < old_start) ->
    Forall2 (hm_cover_frame_image
      (hm_cover_layout_renaming old_slot new_slot old_start old_stop
        new_start old_level new_level)) frames frames.
Proof.
  intros frames old_slot new_slot old_start old_stop new_start old_level new_level
    Absent Bound.
  apply hm_cover_frames_image_identity. intros x Used.
  unfold hm_cover_layout_renaming.
  rewrite hm_cover_layout_rename_old_port; [reflexivity|now apply Bound|].
  intros Equal. subst x. contradiction.
Qed.

(** Выбор мономорфного кадра сохраняет позицию индекса и применяет
    переименование к его типу. *)
Lemma hm_cover_frame_image_mono_nth :
    forall theta frames frames',
    Forall2 (hm_cover_frame_image theta) frames frames' ->
    forall i typ,
    nth_error frames i = Some (hm_cmono typ) ->
    nth_error frames' i = Some (hm_cmono (instance theta typ)).
Proof.
  intros theta frames frames' Image. induction Image; intros [|i] typ At;
    simpl in *; try discriminate.
  - inversion At; subst. inversion H; subst. reflexivity.
  - eauto.
Qed.

(** Выбор фактной схемы сохраняет её замыкание и предоставляет
    тождественность на его конечной читаемой поддержке. *)
Lemma hm_cover_frame_image_fact_nth :
    forall theta frames frames',
    Forall2 (hm_cover_frame_image theta) frames frames' ->
    forall i key c,
    nth_error frames i = Some (hm_cfact key c) ->
    nth_error frames' i = Some (hm_cfact key c) /\
    (forall x, In x (hm_fact_closure_support (marked_body c) (marked_env c)) ->
      theta x = LVar x).
Proof.
  intros theta frames frames' Image. induction Image; intros [|i] key c At;
    simpl in *; try discriminate.
  - inversion At; subst. inversion H; subst. auto.
  - eauto.
Qed.

(** Точечное действие на конечном списке слотов даёт их попарное
    соответствие без отождествления подстановок как функций. *)
Lemma hm_cover_slot_image_forall2 :
    forall (slots : list variable) (theta : variable -> runtime_term)
      (image : variable -> variable),
    (forall x, In x slots -> theta x = LVar (image x)) ->
    Forall2 (fun x y => theta x = LVar y) slots (map image slots).
Proof.
  induction slots as [|x xs IH]; intros theta image Each; simpl.
  - constructor.
  - constructor; [apply Each; now left|].
    apply IH. intros y Used. apply Each. now right.
Qed.

(** Усиленное обязательство для структурной индукции. Подстановка [theta]
    общая для всего родительского layout и поэтому переименовывает также
    приватные слоты, уже записанные в мономорфные кадры дочернего layout.
    Тип цели может быть произвольным FOHH-термом, а фактные замыкания
    сравниваются только по конечной используемой поддержке.

    Индукция охватывает все конструкторы, в том числе повторное раскрытие
    старого закона и вложенные изменения уровня. *)
Theorem hm_cover_layout_affine_general :
    forall frames value typ old_start old_level old_out,
    hm_layout_expr frames value typ old_start old_level old_out ->
    forall frames' theta new_start new_level,
    Forall2 (hm_cover_frame_image theta) frames frames' ->
    old_level <= new_level ->
    (forall x, old_start <= fst x < hm_layout_stop old_out ->
      theta x = LVar (new_start + (fst x - old_start),
        snd x + (new_level - old_level))) ->
    exists new_out,
      hm_layout_expr frames' value (instance theta typ)
        new_start new_level new_out /\
      hm_layout_stop new_out =
        new_start + (hm_layout_stop old_out - old_start) /\
      hm_layout_slots new_out =
        map (fun x => (new_start + (fst x - old_start),
          snd x + (new_level - old_level))) (hm_layout_slots old_out) /\
      hm_layout_work new_out = hm_cover_layout_rename_work theta
        (hm_layout_work old_out).
Proof.
  intros frames value typ old_start old_level old_out Layout.
  induction Layout using hm_layout_expr_ind; intros frames' theta new_start new_level Image Level Shift.
  - exists {| hm_layout_stop := new_start; hm_layout_slots := [];
      hm_layout_work := [(instance theta typ, tint)] |}.
    split; [apply hm_layout_int|].
    cbn [hm_layout_stop hm_layout_slots hm_layout_work
      hm_cover_layout_rename_work instance]. repeat split; try lia; reflexivity.
  - exists {| hm_layout_stop := new_start; hm_layout_slots := [];
      hm_layout_work := [(instance theta typ, tbool)] |}.
    split; [apply hm_layout_bool|].
    cbn [hm_layout_stop hm_layout_slots hm_layout_work
      hm_cover_layout_rename_work instance]. repeat split; try lia; reflexivity.
  - exists {| hm_layout_stop := new_start; hm_layout_slots := [];
      hm_layout_work := [(instance theta typ, instance theta u)] |}.
    split.
    + eapply hm_layout_mono. eapply hm_cover_frame_image_mono_nth; eauto.
    + cbn [hm_layout_stop hm_layout_slots hm_layout_work
        hm_cover_layout_rename_work]. repeat split; try lia; reflexivity.
  - cbn [hm_layout_stop] in Shift.
    destruct (hm_cover_frame_image_fact_nth theta _ _ Image _ _ _ H)
      as [At Fixed].
    destruct (hm_layout_linear_fact_total _ (marked_body c) (marked_env c)
      key new_start new_level H0) as (next & news & newtyp & New).
    destruct (hm_cover_fact_layout_slots_affine _ (marked_body c) (marked_env c)
      key start level stop slots u new_start new_level next news newtyp
      H1 New Level) as [End Slots].
    assert (Pairs : Forall2 (fun x y => theta x = LVar y) slots news).
    { rewrite Slots. apply hm_cover_slot_image_forall2.
      intros z Used. apply Shift.
      destruct (hm_layout_fact_slots_fresh _ _ _ _ _ _ _ _ _ H1) as [_ Range].
      apply Forall_forall with (x := z) in Range; [tauto|exact Used]. }
    pose proof (hm_cover_linear_fact_type_rename _ (marked_body c) (marked_env c)
      key start level stop slots u new_start new_level next news newtyp theta
      H0 H1 New Fixed Pairs) as TypeEqual.
    exists {| hm_layout_stop := next; hm_layout_slots := news;
      hm_layout_work := [(instance theta typ, newtyp)] |}.
    split.
    + eapply hm_layout_scheme; eauto.
    + cbn [hm_layout_stop hm_layout_slots hm_layout_work
        hm_cover_layout_rename_work]. repeat split; auto.
      unfold hm_cover_layout_rename_work. simpl. now rewrite TypeEqual.
  - destruct (Forall2_app_inv_l _ _ Image)
      as [prefix' [tail' [Prefix [Tail Equal]]]].
    inversion Tail as [|left right lefts rights Head Rest]; subst.
    inversion Head; subst.
    destruct (IHLayout _ theta new_start new_level Rest Level Shift)
      as [new_out [New [Stop [Slots Work]]]].
    exists new_out. split.
    + eapply hm_layout_law; [|exact New].
      pose proof (Forall2_length Prefix). lia.
    + auto.
  - cbn [hm_layout_stop] in Shift.
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout) as [End IDs].
    assert (Arg : theta (start, level) = LVar (new_start, new_level)).
    { rewrite Shift; [|simpl; lia]. f_equal; f_equal; simpl; lia. }
    assert (Result : theta (S start, level) = LVar (S new_start, new_level)).
    { rewrite Shift; [|simpl; lia].
      change (@LVar Empty_set (new_start + (S start - start),
        level + (new_level - level)) = LVar (S new_start, new_level)).
      replace (S start - start) with 1 by lia.
      replace (level + (new_level - level)) with new_level by lia.
      now rewrite Nat.add_1_r. }
    assert (ChildImage : Forall2 (hm_cover_frame_image theta)
      (hm_cmono (LVar (start, level)) :: stack)
      (hm_cmono (LVar (new_start, new_level)) :: frames')).
    { constructor; [|exact Image].
      pose proof (hm_cover_frame_image_mono theta (LVar (start, level))) as Frame.
      cbn [instance] in Frame. now rewrite Arg in Frame. }
    assert (ChildShift : forall z,
      S (S start) <= fst z < hm_layout_stop inner ->
      theta z = LVar (S (S new_start) + (fst z - S (S start)),
        snd z + (S new_level - S level))).
    { intros z Bounds. rewrite Shift; [|lia]. f_equal. f_equal; lia. }
    destruct (IHLayout _ theta (S (S new_start)) (S new_level)
      ChildImage ltac:(lia) ChildShift) as [child [Child [Stop [Slots Work]]]].
    cbn [instance] in Child. rewrite Result in Child.
    exists {| hm_layout_stop := hm_layout_stop child;
      hm_layout_slots := (new_start, new_level) :: (S new_start, new_level) ::
        hm_layout_slots child;
      hm_layout_work :=
        (instance theta typ,
          tarrow (LVar (new_start, new_level)) (LVar (S new_start, new_level))) ::
          hm_layout_work child |}.
    split; [now apply hm_layout_lambda|].
    cbn [hm_layout_stop hm_layout_slots hm_layout_work].
    split; [lia|]. split.
    + change ((new_start, new_level) :: (S new_start, new_level) ::
        hm_layout_slots child =
        (new_start + (start - start), level + (new_level - level)) ::
        (new_start + (S start - start), level + (new_level - level)) ::
        map (fun z => (new_start + (fst z - start),
          snd z + (new_level - level))) (hm_layout_slots inner)).
      rewrite Slots.
      replace (start - start) with 0 by lia.
      replace (S start - start) with 1 by lia.
      replace (level + (new_level - level)) with new_level by lia.
      rewrite Nat.add_0_r, Nat.add_1_r. f_equal. f_equal.
      apply map_ext_in. intros z Member.
      pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout) as [_ Bounds].
      apply Forall_forall with (x := z) in Bounds; [|exact Member].
      f_equal; lia.
    + unfold hm_cover_layout_rename_work in *.
      simpl. cbn [instance tarrow]. rewrite Arg, Result, Work.
      reflexivity.
  - cbn [hm_layout_stop] in Shift.
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout1) as [EndLeft IDsLeft].
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout2) as [EndRight IDsRight].
    assert (Arg : theta (start, level) = LVar (new_start, new_level)).
    { rewrite Shift; [|simpl; lia]. f_equal; f_equal; simpl; lia. }
    assert (ShiftLeft : forall z,
      S start <= fst z < hm_layout_stop left ->
      theta z = LVar (S new_start + (fst z - S start),
        snd z + (new_level - level))).
    { intros z Bounds. rewrite Shift; [|lia]. f_equal. f_equal; lia. }
    destruct (IHLayout1 _ theta (S new_start) new_level Image Level ShiftLeft)
      as [left' [Left [StopLeft [SlotsLeft WorkLeft]]]].
    cbn [instance tarrow] in Left. rewrite Arg in Left.
    assert (ShiftRight : forall z,
      hm_layout_stop left <= fst z < hm_layout_stop right ->
      theta z = LVar (hm_layout_stop left' + (fst z - hm_layout_stop left),
        snd z + (new_level - level))).
    { intros z Bounds. rewrite Shift; [|lia].
      rewrite StopLeft. f_equal. f_equal; lia. }
    destruct (IHLayout2 _ theta (hm_layout_stop left') new_level
      Image Level ShiftRight) as [right' [Right [StopRight [SlotsRight WorkRight]]]].
    cbn [instance] in Right. rewrite Arg in Right.
    exists {| hm_layout_stop := hm_layout_stop right';
      hm_layout_slots := (new_start, new_level) ::
        hm_layout_slots left' ++ hm_layout_slots right';
      hm_layout_work := hm_layout_work left' ++ hm_layout_work right' |}.
    split; [eapply hm_layout_apply; eauto|].
    cbn [hm_layout_stop hm_layout_slots hm_layout_work].
    split; [rewrite StopRight, StopLeft; lia|]. split.
    + change ((new_start, new_level) :: hm_layout_slots left' ++
        hm_layout_slots right' =
        (new_start + (start - start), level + (new_level - level)) ::
        map (fun z => (new_start + (fst z - start), snd z + (new_level - level)))
          (hm_layout_slots left ++ hm_layout_slots right)).
      replace (start - start) with 0 by lia.
      replace (level + (new_level - level)) with new_level by lia.
      rewrite Nat.add_0_r, map_app, SlotsLeft, SlotsRight.
      f_equal. f_equal; apply map_ext_in; intros z Member; f_equal.
      * pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout1) as [_ Range].
        apply Forall_forall with (x := z) in Range; [|exact Member]. lia.
      * pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout2) as [_ Range].
        apply Forall_forall with (x := z) in Range; [|exact Member].
        rewrite StopLeft. lia.
    + unfold hm_cover_layout_rename_work in *. rewrite map_app.
      now rewrite WorkLeft, WorkRight.
  - cbn [hm_layout_stop] in Shift.
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout1) as [EndLeft IDsLeft].
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout2) as [EndRight IDsRight].
    assert (Arg : theta (start, level) = LVar (new_start, new_level)).
    { rewrite Shift; [|simpl; lia]. f_equal; f_equal; simpl; lia. }
    assert (Result : theta (S start, level) = LVar (S new_start, new_level)).
    { rewrite Shift; [|simpl; lia].
      change (@LVar Empty_set (new_start + (S start - start),
        level + (new_level - level)) = LVar (S new_start, new_level)).
      replace (S start - start) with 1 by lia.
      replace (level + (new_level - level)) with new_level by lia.
      now rewrite Nat.add_1_r. }
    assert (ShiftLeft : forall z,
      S (S start) <= fst z < hm_layout_stop left ->
      theta z = LVar (S (S new_start) + (fst z - S (S start)),
        snd z + (new_level - level))).
    { intros z Bounds. rewrite Shift; [|lia]. f_equal. f_equal; lia. }
    destruct (IHLayout1 _ theta (S (S new_start)) new_level
      Image Level ShiftLeft) as [left' [Left [StopLeft [SlotsLeft WorkLeft]]]].
    cbn [instance] in Left. rewrite Arg in Left.
    assert (ShiftRight : forall z,
      hm_layout_stop left <= fst z < hm_layout_stop right ->
      theta z = LVar (hm_layout_stop left' + (fst z - hm_layout_stop left),
        snd z + (new_level - level))).
    { intros z Bounds. rewrite Shift; [|lia].
      rewrite StopLeft. f_equal. f_equal; lia. }
    destruct (IHLayout2 _ theta (hm_layout_stop left') new_level
      Image Level ShiftRight) as [right' [Right [StopRight [SlotsRight WorkRight]]]].
    cbn [instance] in Right. rewrite Result in Right.
    exists {| hm_layout_stop := hm_layout_stop right';
      hm_layout_slots := (new_start, new_level) :: (S new_start, new_level) ::
        hm_layout_slots left' ++ hm_layout_slots right';
      hm_layout_work :=
        (instance theta typ,
          tpair (LVar (new_start, new_level)) (LVar (S new_start, new_level))) ::
        hm_layout_work left' ++ hm_layout_work right' |}.
    split; [eapply hm_layout_pair; eauto|].
    cbn [hm_layout_stop hm_layout_slots hm_layout_work].
    split; [rewrite StopRight, StopLeft; lia|]. split.
    + change ((new_start, new_level) :: (S new_start, new_level) ::
        hm_layout_slots left' ++ hm_layout_slots right' =
        (new_start + (start - start), level + (new_level - level)) ::
        (new_start + (S start - start), level + (new_level - level)) ::
        map (fun z => (new_start + (fst z - start), snd z + (new_level - level)))
          (hm_layout_slots left ++ hm_layout_slots right)).
      replace (start - start) with 0 by lia.
      replace (S start - start) with 1 by lia.
      replace (level + (new_level - level)) with new_level by lia.
      rewrite Nat.add_0_r, Nat.add_1_r, map_app, SlotsLeft, SlotsRight.
      f_equal. f_equal. f_equal; apply map_ext_in; intros z Member; f_equal.
      * pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout1) as [_ Range].
        apply Forall_forall with (x := z) in Range; [|exact Member]. lia.
      * pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout2) as [_ Range].
        apply Forall_forall with (x := z) in Range; [|exact Member].
        rewrite StopLeft. lia.
    + unfold hm_cover_layout_rename_work in *. simpl.
      cbn [instance tpair]. rewrite Arg, Result, map_app, WorkLeft, WorkRight.
      reflexivity.
  - cbn [hm_layout_stop] in Shift.
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout1) as [EndFirst IDsFirst].
    destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout2) as [EndSecond IDsSecond].
    assert (Slot : theta (start, S level) = LVar (new_start, S new_level)).
    { rewrite Shift; [|simpl; lia]. f_equal; f_equal; simpl; lia. }
    assert (ShiftFirst : forall z,
      S start <= fst z < hm_layout_stop first ->
      theta z = LVar (S new_start + (fst z - S start),
        snd z + (S new_level - S level))).
    { intros z Bounds. rewrite Shift; [|lia]. f_equal. f_equal; lia. }
    destruct (IHLayout1 _ theta (S new_start) (S new_level)
      Image ltac:(lia) ShiftFirst)
      as [first' [First [StopFirst [SlotsFirst WorkFirst]]]].
    cbn [instance] in First. rewrite Slot in First.
    assert (SecondImage : Forall2 (hm_cover_frame_image theta)
      (hm_claw value :: stack) (hm_claw value :: frames')).
    { constructor; [constructor|exact Image]. }
    assert (ShiftSecond : forall z,
      hm_layout_stop first <= fst z < hm_layout_stop second ->
      theta z = LVar (hm_layout_stop first' + (fst z - hm_layout_stop first),
        snd z + (S new_level - S level))).
    { intros z Bounds. rewrite Shift; [|lia].
      rewrite StopFirst. f_equal. f_equal; lia. }
    destruct (IHLayout2 _ theta (hm_layout_stop first') (S new_level)
      SecondImage ltac:(lia) ShiftSecond)
      as [second' [Second [StopSecond [SlotsSecond WorkSecond]]]].
    exists {| hm_layout_stop := hm_layout_stop second';
      hm_layout_slots := (new_start, S new_level) ::
        hm_layout_slots first' ++ hm_layout_slots second';
      hm_layout_work := hm_layout_work first' ++ hm_layout_work second' |}.
    split; [eapply hm_layout_let; eauto|].
    cbn [hm_layout_stop hm_layout_slots hm_layout_work].
    split; [rewrite StopSecond, StopFirst; lia|]. split.
    + change ((new_start, S new_level) :: hm_layout_slots first' ++
        hm_layout_slots second' =
        (new_start + (start - start), S level + (new_level - level)) ::
        map (fun z => (new_start + (fst z - start), snd z + (new_level - level)))
          (hm_layout_slots first ++ hm_layout_slots second)).
      replace (start - start) with 0 by lia.
      replace (S level + (new_level - level)) with (S new_level) by lia.
      rewrite Nat.add_0_r, map_app, SlotsFirst, SlotsSecond.
      f_equal. f_equal; apply map_ext_in; intros z Member; f_equal.
      * pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout1) as [_ Range].
        apply Forall_forall with (x := z) in Range; [|exact Member]. lia.
      * pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ Layout2) as [_ Range].
        apply Forall_forall with (x := z) in Range; [|exact Member].
        rewrite StopFirst. lia.
    + unfold hm_cover_layout_rename_work in *. rewrite map_app.
      now rewrite WorkFirst, WorkSecond.
Qed.

(** Структурная связность уже обеспечивает единственный поздний layout
    при произвольных новых целевом терме, ID и уровне; это не утверждение
    о совпадении уравнений или наличии их модели. *)
Theorem hm_cover_later_layout_exists_unique :
    forall frames value new_slot new_start new_level,
    hm_layout_wellscoped frames value ->
    exists! out, hm_layout_expr frames value (LVar new_slot)
      new_start new_level out.
Proof. intros. now apply hm_wellscoped_layout_unique. Qed.

(** Полное обязательство переноса одного layout в более поздний мир.
    Старая и новая выходные переменные защищены от поддержки читаемых
    кадров; новые ID расположены выше неё. Заключение фиксирует и
    поэлементное переименование уравнений, и соответствие всех слотов,
    включая слоты рекурсивного раскрытия нерекурсивных [let]-законов.
    Это условная синтаксическая теорема, а не существование модели. *)
Theorem hm_cover_layout_lift :
    forall frames value old_slot new_slot old_start old_level old_out
      new_start new_level,
    hm_layout_wellscoped frames value ->
    hm_ground_expression value ->
    hm_layout_expr frames value (LVar old_slot) old_start old_level old_out ->
    old_level <= new_level ->
    snd old_slot = old_level -> snd new_slot = new_level ->
    fst old_slot < old_start -> fst new_slot < new_start ->
    ~ In old_slot (hm_observed_frames_support frames) ->
    ~ In new_slot (hm_observed_frames_support frames) ->
    (forall x, In x (hm_observed_frames_support frames) ->
      fst x < old_start /\ fst x < new_start) ->
    exists new_out,
      hm_layout_expr frames value (LVar new_slot) new_start new_level new_out /\
      hm_layout_stop new_out =
        new_start + (hm_layout_stop old_out - old_start) /\
      hm_layout_slots new_out =
        map (hm_cover_layout_rename_var old_slot new_slot old_start
          (hm_layout_stop old_out) new_start old_level new_level)
          (hm_layout_slots old_out) /\
      hm_layout_work new_out =
        hm_cover_layout_rename_work
          (hm_cover_layout_renaming old_slot new_slot old_start
            (hm_layout_stop old_out) new_start old_level new_level)
          (hm_layout_work old_out).
Proof.
  intros frames value old_slot new_slot old_start old_level old_out
    new_start new_level Scope Ground OldLayout Level SlotLevel NewLevel
    OldSlot NewSlot OldFresh NewFresh Frames.
  set (theta := hm_cover_layout_renaming old_slot new_slot old_start
    (hm_layout_stop old_out) new_start old_level new_level).
  assert (Image : Forall2 (hm_cover_frame_image theta) frames frames).
  { unfold theta. apply hm_cover_frames_affine_identity; [exact OldFresh|].
    intros x Used. exact (proj1 (Frames x Used)). }
  assert (Shift : forall x, old_start <= fst x < hm_layout_stop old_out ->
    theta x = LVar (new_start + (fst x - old_start),
      snd x + (new_level - old_level))).
  { intros x Bounds. unfold theta, hm_cover_layout_renaming.
    now rewrite hm_cover_layout_rename_private by lia. }
  destruct (hm_cover_layout_affine_general frames value (LVar old_slot)
    old_start old_level old_out OldLayout frames theta new_start new_level
    Image Level Shift) as [out [Layout [Stop [Slots Work]]]].
  exists out. split.
  - cbn [instance] in Layout. unfold theta, hm_cover_layout_renaming in Layout.
    now rewrite hm_cover_layout_rename_output in Layout.
  - split; [exact Stop|]. split; [|exact Work].
    rewrite Slots. apply map_ext_in. intros x Used.
    pose proof (hm_layout_expr_fresh_slots _ _ _ _ _ _ OldLayout) as [_ Range].
    apply Forall_forall with (x := x) in Range; [|exact Used].
    symmetry. now apply hm_cover_layout_rename_private.
Qed.
