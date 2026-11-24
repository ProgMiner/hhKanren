From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsWitness
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsObservation
  HM.Cover.HMCoverLayoutLift
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Точное происхождение логических имён layout *)

(** Чтобы применить копирование к уравнениям, нужно знать не только границу
    ID, но и происхождение каждого читаемого имени. Здесь поддержка
    отслеживается через раскрытие окружений и наблюдаемые кадры. Кадры
    ограничений описывают сведения о контексте доказательства; это не
    дополнительные конструкции языка HM. *)

(** При раскрытии терма каждое логическое имя происходит либо из самого
    терма, либо из значения одного из действительно используемых связанных
    имён. В отличие от оценки ID здесь сохраняется полная пара имени. *)
Lemma hm_cover_instantiate_logical_origin :
    forall B (t : term B) (env : environment B) x,
    In x (term_logical_support (instantiate env t)) ->
    In x (term_logical_support t) \/
    exists b, In b (term_binder_support t) /\
      In x (term_logical_support (env b)).
Proof.
  intros B t. induction t; intros env x Used; simpl in *; try contradiction.
  - now left.
  - right. exists b. auto.
  - apply in_app_or in Used. destruct Used as [Left|Right].
    + destruct (IHt1 env x Left) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now left.
      * right. exists b. split; [apply in_or_app; now left|exact Image].
    + destruct (IHt2 env x Right) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now right.
      * right. exists b. split; [apply in_or_app; now right|exact Image].
Qed.

(** Жёсткие eigen-имена формульного терма; связанные и логические имена
    собираются отдельными списками. *)
Fixpoint hm_cover_eigen_support {B} (t : term B) : list variable :=
  match t with
  | EVar x => [x]
  | Con a b => hm_cover_eigen_support a ++ hm_cover_eigen_support b
  | _ => []
  end.

(** Eigen-поддержка фактных ветвей, включая вложенные кванторы. *)
Fixpoint hm_cover_fact_eigen_support {B} (d : marked_clause B) : list variable :=
  match d with
  | MDAtom _ t => hm_cover_eigen_support t
  | MDForall body => hm_cover_fact_eigen_support body
  | MDAnd lhs rhs =>
      hm_cover_fact_eigen_support lhs ++ hm_cover_fact_eigen_support rhs
  | MDImplies _ _ _ => []
  end.

(** Eigen-поддержка учитывает только действительно читаемые ячейки
    окружения фактного замыкания. *)
Definition hm_cover_fact_closure_eigen_support {B} (d : marked_clause B)
    (env : environment B) : list variable :=
  hm_cover_fact_eigen_support d ++
    flat_map (fun b => hm_cover_eigen_support (env b))
      (clause_binder_support (erase_clause d)).

(** В λ-кадре читается тип, в фактном кадре — фактное замыкание; ключ
    факта и сохранённый закон не добавляют eigen-имён в уравнения. *)
Fixpoint hm_cover_frames_eigen_support (frames : list hm_constraint_frame)
    : list variable :=
  match frames with
  | [] => []
  | hm_cfact _ c :: rest =>
      hm_cover_fact_closure_eigen_support (marked_body c) (marked_env c) ++
        hm_cover_frames_eigen_support rest
  | hm_cmono typ :: rest =>
      hm_cover_eigen_support typ ++ hm_cover_frames_eigen_support rest
  | hm_claw _ :: rest => hm_cover_frames_eigen_support rest
  end.

(** При раскрытии eigen-имя приходит только из самого терма или из
    значения реально использованного связанного имени. *)
Lemma hm_cover_instantiate_eigen_origin :
    forall B (t : term B) (env : environment B) x,
    In x (hm_cover_eigen_support (instantiate env t)) ->
    In x (hm_cover_eigen_support t) \/
    exists b, In b (term_binder_support t) /\
      In x (hm_cover_eigen_support (env b)).
Proof.
  intros B t. induction t; intros env x Used; simpl in *; try contradiction.
  - now left.
  - right. exists b. auto.
  - apply in_app_or in Used. destruct Used as [Left|Right].
    + destruct (IHt1 env x Left) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now left.
      * right. exists b. split; [apply in_or_app; now left|exact Image].
    + destruct (IHt2 env x Right) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now right.
      * right. exists b. split; [apply in_or_app; now right|exact Image].
Qed.

(** Открытие телескопа добавляет только логические слоты; поэтому eigen
    раскрытого типа уже находился в исходной поддержке замыкания. *)
Lemma hm_cover_fact_layout_eigen_origin :
    forall B (c : marked_clause B) env key start level stop slots typ,
    hm_layout_fact c env key start level = Some (stop, slots, typ) ->
    forall x, In x (hm_cover_eigen_support typ) ->
      In x (hm_cover_fact_closure_eigen_support c env).
Proof.
  intros B c. induction c; intros env key start level stop slots typ Run x Used;
    cbn [hm_layout_fact] in Run; try discriminate.
  - destruct (Nat.eq_dec n hm_binding); [|discriminate].
    destruct (instantiate env t) as [v|v|v|v|a b] eqn:Head;
      try discriminate.
    destruct a as [v|v|v|v|a1 a2]; try discriminate.
    destruct (variable_eq_dec v key); [|discriminate].
    inversion Run; subst stop slots typ.
    assert (InHead : In x (hm_cover_eigen_support (instantiate env t))).
    { rewrite Head. simpl. now right. }
    destruct (hm_cover_instantiate_eigen_origin _ t env x InHead)
      as [Free|[name [Binder Image]]].
    + unfold hm_cover_fact_closure_eigen_support. simpl.
      apply in_or_app. now left.
    + unfold hm_cover_fact_closure_eigen_support. simpl. apply in_or_app. right.
      apply in_flat_map. exists name. auto.
  - destruct (hm_layout_fact c (extend_environment (LVar (start, level)) env)
      key (S start) level) as [[[next rest] result]|] eqn:Inner;
      try discriminate.
    inversion Run; subst stop slots typ.
    pose proof (IHc _ _ _ _ _ _ _ Inner x Used) as Old.
    unfold hm_cover_fact_closure_eigen_support in Old.
    apply in_app_or in Old. destruct Old as [Formula|Environment].
    + unfold hm_cover_fact_closure_eigen_support. simpl.
      apply in_or_app. now left.
    + apply in_flat_map in Environment.
      destruct Environment as [[b|] [Binder Image]].
      * unfold hm_cover_fact_closure_eigen_support. simpl.
        apply in_or_app. right. apply in_flat_map. exists b. split.
        -- now apply outer_binder_support_some.
        -- exact Image.
      * contradiction.
Qed.

(** Читаемая поддержка сохранённого хвоста содержится в поддержке всего
    стека, независимо от числа и формы более поздних кадров. *)
Lemma hm_cover_layout_law_tail_support :
    forall prefix older value x,
    In x (hm_observed_frames_support older) ->
    In x (hm_observed_frames_support (prefix ++ hm_claw value :: older)).
Proof.
  induction prefix as [|frame prefix IH]; intros older value x Used; simpl.
  - exact Used.
  - destruct frame; simpl; try (apply in_or_app; right); now apply IH.
Qed.

(** Раскрытие линейного фактного телескопа добавляет только в точности
    перечисленные логические слоты. Любое другое имя раскрытого типа
    принадлежит конечной читаемой поддержке исходного замыкания. *)
Theorem hm_cover_fact_layout_logical_origin :
    forall B (c : marked_clause B) env key start level stop slots typ,
    hm_layout_fact c env key start level = Some (stop, slots, typ) ->
    forall x, In x (term_logical_support typ) ->
      In x slots \/ In x (hm_fact_closure_support c env).
Proof.
  intros B c. induction c; intros env key start level stop slots typ Run x Used;
    cbn [hm_layout_fact] in Run; try discriminate.
  - destruct (Nat.eq_dec n hm_binding); [|discriminate].
    destruct (instantiate env t) as [v|v|v|v|a b] eqn:Head;
      try discriminate.
    destruct a as [v|v|v|v|a1 a2]; try discriminate.
    destruct (variable_eq_dec v key); [|discriminate].
    inversion Run; subst stop slots typ. right.
    assert (InHead : In x (term_logical_support (instantiate env t))).
    { rewrite Head. simpl. exact Used. }
    destruct (hm_cover_instantiate_logical_origin _ t env x InHead)
      as [Free|[name [Binder Image]]].
    + unfold hm_fact_closure_support. simpl. apply in_or_app. now left.
    + unfold hm_fact_closure_support. simpl. apply in_or_app. right.
      apply in_flat_map. exists name. auto.
  - destruct (hm_layout_fact c (extend_environment (LVar (start, level)) env)
      key (S start) level) as [[[next rest] result]|] eqn:Inner;
      try discriminate.
    inversion Run; subst stop slots typ.
    destruct (IHc _ _ _ _ _ _ _ Inner x Used) as [Slot|Old].
    + left. simpl. now right.
    + unfold hm_fact_closure_support in Old. apply in_app_or in Old.
      destruct Old as [Formula|Environment].
      * right. unfold hm_fact_closure_support. simpl.
        apply in_or_app. now left.
      * apply in_flat_map in Environment.
        destruct Environment as [[b|] [Binder Image]].
        -- right. unfold hm_fact_closure_support. simpl. apply in_or_app. right.
           apply in_flat_map. exists b. split.
           ++ now apply outer_binder_support_some.
           ++ exact Image.
        -- simpl in Image. destruct Image as [Equal|[]].
           left. simpl. now left.
Qed.

(** Каждое логическое имя обеих сторон сырого уравнения происходит из
    цели, читаемых исходных кадров или точного списка слотов layout.
    Слоты рассматриваются как полные пары ID и уровня. *)
Theorem hm_cover_layout_work_logical_origin :
    forall frames value typ start level out,
    hm_layout_expr frames value typ start level out ->
    forall a b x, In (a, b) (hm_layout_work out) ->
    In x (term_logical_support a ++ term_logical_support b) ->
    In x (term_logical_support typ) \/
    In x (hm_observed_frames_support frames) \/
    In x (hm_layout_slots out).
Proof.
  intros frames value typ start level out Layout.
  induction Layout using hm_layout_expr_ind; intros a b z Work Used;
    cbn [hm_layout_work hm_layout_slots] in Work |- *.
  - simpl in Work. destruct Work as [Equal|[]]. inversion Equal; subst.
    simpl in Used. rewrite app_nil_r in Used. auto.
  - simpl in Work. destruct Work as [Equal|[]]. inversion Equal; subst.
    simpl in Used. rewrite app_nil_r in Used. auto.
  - simpl in Work. destruct Work as [Equal|[]]. inversion Equal; subst.
    apply in_app_or in Used. destruct Used as [Target|Mono].
    + now left.
    + right. left. eapply hm_cover_mono_read_support; eauto.
  - simpl in Work. destruct Work as [Equal|[]]. inversion Equal; subst.
    apply in_app_or in Used. destruct Used as [Target|Fact].
    + now left.
    + destruct (hm_cover_fact_layout_logical_origin _ _ _ _ _ _ _ _ _ H1 z Fact)
        as [Slot|Read].
      * right. now right.
      * right. left. eapply hm_observed_fact_support_in_frames; [|exact Read].
        eapply nth_error_In. exact H.
  - destruct (IHLayout a b z Work Used) as [Target|[Read|Slot]].
    + now left.
    + right. left. eapply hm_cover_layout_law_tail_support. exact Read.
    + right. now right.
  - simpl in Work. destruct Work as [Head|Child].
    + inversion Head; subst. simpl in Used.
      unfold tarrow in Used. simpl in Used.
      repeat rewrite in_app_iff in *. simpl in *. intuition.
    + specialize (IHLayout a b z Child Used).
      simpl in IHLayout. repeat rewrite in_app_iff in *.
      simpl in *. intuition.
  - apply in_app_or in Work. destruct Work as [Left|Right].
    + specialize (IHLayout1 a b z Left Used).
      unfold tarrow in IHLayout1. simpl in IHLayout1.
      repeat rewrite in_app_iff in *. simpl in *. intuition (auto with *).
    + specialize (IHLayout2 a b z Right Used).
      simpl in IHLayout2. repeat rewrite in_app_iff in *.
      simpl in *. intuition (auto with *).
  - simpl in Work. destruct Work as [Head|Children].
    + inversion Head; subst. simpl in Used.
      unfold tpair in Used. simpl in Used.
      repeat rewrite in_app_iff in *. simpl in *. intuition.
    + apply in_app_or in Children. destruct Children as [Left|Right].
      * specialize (IHLayout1 a b z Left Used).
        simpl in IHLayout1. repeat rewrite in_app_iff in *.
        simpl in *. intuition (auto with *).
      * specialize (IHLayout2 a b z Right Used).
        simpl in IHLayout2. repeat rewrite in_app_iff in *.
        simpl in *. intuition (auto with *).
  - apply in_app_or in Work. destruct Work as [First|Second].
    + specialize (IHLayout1 a b z First Used).
      simpl in IHLayout1. repeat rewrite in_app_iff in *.
      simpl in *. intuition (auto with *).
    + specialize (IHLayout2 a b z Second Used).
      simpl in IHLayout2. repeat rewrite in_app_iff in *.
      simpl in *. intuition (auto with *).
Qed.

(** Eigen-поддержка кадра входит в поддержку стека, который содержит
    этот кадр на заданной позиции. *)
Lemma hm_cover_mono_eigen_read :
    forall frames i typ x,
    nth_error frames i = Some (hm_cmono typ) ->
    In x (hm_cover_eigen_support typ) ->
    In x (hm_cover_frames_eigen_support frames).
Proof.
  induction frames as [|frame frames IH]; intros [|i] typ x At Used;
    simpl in At; try discriminate.
  - inversion At; subst frame. simpl. apply in_or_app. now left.
  - destruct frame; simpl; try (apply in_or_app; right); eapply IH; eauto.
Qed.

(** Eigen-поддержка фактного замыкания также входит в поддержку стека. *)
Lemma hm_cover_fact_eigen_read :
    forall frames i key c x,
    nth_error frames i = Some (hm_cfact key c) ->
    In x (hm_cover_fact_closure_eigen_support (marked_body c) (marked_env c)) ->
    In x (hm_cover_frames_eigen_support frames).
Proof.
  induction frames as [|frame frames IH]; intros [|i] key c x At Used;
    simpl in At; try discriminate.
  - inversion At; subst frame. simpl. apply in_or_app. now left.
  - destruct frame; simpl; try (apply in_or_app; right); eapply IH; eauto.
Qed.

(** При раскрытии сохранённого закона eigen-поддержка старого хвоста
    включена в поддержку стека в месте выбора закона. *)
Lemma hm_cover_layout_law_tail_eigen :
    forall prefix older value x,
    In x (hm_cover_frames_eigen_support older) ->
    In x (hm_cover_frames_eigen_support (prefix ++ hm_claw value :: older)).
Proof.
  induction prefix as [|frame prefix IH]; intros older value x Used; simpl.
  - exact Used.
  - destruct frame; simpl; try (apply in_or_app; right); now apply IH.
Qed.

(** Сырые eigen-имена уравнений происходят только из цели или исходных
    читаемых кадров. Внутренние слоты, включая слоты телескопа и вложенных
    [let], являются логическими именами и новых eigen не добавляют. *)
Theorem hm_cover_layout_work_eigen_origin :
    forall frames value typ start level out,
    hm_layout_expr frames value typ start level out ->
    forall a b x, In (a, b) (hm_layout_work out) ->
    In x (hm_cover_eigen_support a ++ hm_cover_eigen_support b) ->
    In x (hm_cover_eigen_support typ) \/
    In x (hm_cover_frames_eigen_support frames).
Proof.
  intros frames value typ start level out Layout.
  induction Layout using hm_layout_expr_ind; intros a b z Work Used;
    cbn [hm_layout_work] in Work.
  - simpl in Work. destruct Work as [Equal|[]]. inversion Equal; subst.
    simpl in Used. rewrite app_nil_r in Used. auto.
  - simpl in Work. destruct Work as [Equal|[]]. inversion Equal; subst.
    simpl in Used. rewrite app_nil_r in Used. auto.
  - simpl in Work. destruct Work as [Equal|[]]. inversion Equal; subst.
    apply in_app_or in Used. destruct Used as [Target|Mono].
    + now left.
    + right. eapply hm_cover_mono_eigen_read; eauto.
  - simpl in Work. destruct Work as [Equal|[]]. inversion Equal; subst.
    apply in_app_or in Used. destruct Used as [Target|Fact].
    + now left.
    + right. eapply hm_cover_fact_eigen_read; [exact H|].
      eapply hm_cover_fact_layout_eigen_origin; eauto.
  - destruct (IHLayout a b z Work Used) as [Target|Read].
    + now left.
    + right. eapply hm_cover_layout_law_tail_eigen. exact Read.
  - simpl in Work. destruct Work as [Head|Child].
    + inversion Head; subst. unfold tarrow in Used. simpl in Used.
      repeat rewrite app_nil_r in Used. auto.
    + specialize (IHLayout a b z Child Used). simpl in IHLayout. tauto.
  - apply in_app_or in Work. destruct Work as [Left|Right].
    + specialize (IHLayout1 a b z Left Used).
      unfold tarrow in IHLayout1. simpl in IHLayout1.
      repeat rewrite app_nil_r in IHLayout1. tauto.
    + specialize (IHLayout2 a b z Right Used). simpl in IHLayout2. tauto.
  - simpl in Work. destruct Work as [Head|Children].
    + inversion Head; subst. unfold tpair in Used. simpl in Used.
      repeat rewrite app_nil_r in Used. auto.
    + apply in_app_or in Children. destruct Children as [Left|Right].
      * specialize (IHLayout1 a b z Left Used). simpl in IHLayout1. tauto.
      * specialize (IHLayout2 a b z Right Used). simpl in IHLayout2. tauto.
  - apply in_app_or in Work. destruct Work as [First|Second].
    + specialize (IHLayout1 a b z First Used). simpl in IHLayout1. tauto.
    + specialize (IHLayout2 a b z Second Used). simpl in IHLayout2. tauto.
Qed.

(** Совместный инвариант полной поддержки сырых уравнений: логические
    имена могут также происходить из выделенных слотов, но eigen-имена —
    только из цели и читаемых исходных кадров. *)
Theorem hm_cover_layout_work_support_origin :
    forall frames value typ start level out,
    hm_layout_expr frames value typ start level out ->
    forall a b, In (a, b) (hm_layout_work out) ->
    (forall x, In x (term_logical_support a ++ term_logical_support b) ->
      In x (term_logical_support typ) \/
      In x (hm_observed_frames_support frames) \/
      In x (hm_layout_slots out)) /\
    (forall x, In x (hm_cover_eigen_support a ++ hm_cover_eigen_support b) ->
      In x (hm_cover_eigen_support typ) \/
      In x (hm_cover_frames_eigen_support frames)).
Proof.
  intros frames value typ start level out Layout a b Work. split; intros x Used.
  - eapply hm_cover_layout_work_logical_origin; eauto.
  - eapply hm_cover_layout_work_eigen_origin; eauto.
Qed.

(** Каждый выделенный layout слот находится не ниже начального мира.
    Уровни логических слотов могут строго возрастать во вложенных λ и let. *)
Lemma hm_cover_layout_slots_level :
    forall frames value typ start level out,
    hm_layout_expr frames value typ start level out ->
    Forall (fun x => level <= snd x) (hm_layout_slots out).
Proof.
  intros frames value typ start level out Layout. induction Layout using hm_layout_expr_ind;
    cbn [hm_layout_slots] in *.
  - constructor.
  - constructor.
  - constructor.
  - pose proof (hm_layout_fact_slot_range _ _ _ _ _ _ _ _ _ H1)
      as (_ & _ & Levels).
    eapply Forall_impl with (P := fun x => snd x = level);
      [intros x Equal; lia|exact Levels].
  - exact IHLayout.
  - constructor; [simpl; lia|]. constructor; [simpl; lia|].
    eapply Forall_impl with (P := fun x => S level <= snd x);
      [intros x Bound; lia|exact IHLayout].
  - constructor; [simpl; lia|]. apply Forall_app. auto.
  - constructor; [simpl; lia|]. constructor; [simpl; lia|].
    apply Forall_app. auto.
  - constructor; [simpl; lia|]. apply Forall_app. split;
      eapply Forall_impl with (P := fun x => S level <= snd x);
      eauto; intros x Bound; lia.
Qed.
