From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsWitness
  HM.Constraints.HMConstraintsObservation HM.Constraints.HMConstraintsLayout
  HM.Lexical.HMLexicalStack
  HM.Cover.HMCoverEncodedModel HM.Cover.HMCoverEncoding
  HM.Cover.HMCoverLayoutSupport
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleInstantiation.

(** * Корректность реально читаемых образов наблюдательного стека *)

(** Мост от поздней модели к кодированной использует лишь порты, которые
    действительно читаются кадрами ограничений. Из корректности
    наблюдаемого контекста ниже извлекаются ограничения на их образы и
    eigen-имена. Сырой представитель каждого кадра при этом не объявляется
    корректным без дополнительных предпосылок. *)

(** Корректность решённого формульного терма ограничивает каждый образ
    его исходной логической переменной, включая переменные под [Con].
    Равенство функций подстановки и уровень исходного ключа не нужны. *)
Lemma hm_cover_solution_formula_read_wf :
    forall B (t : term B) theta bound level x,
    formula_term_wf bound level (solution_term theta t) ->
    In x (term_logical_support t) ->
    runtime_term_wf bound level (theta x).
Proof.
  intros B t. induction t as [y|y|y|c|a IHa b IHb];
    intros theta bound level x WF Used; simpl in Used.
  - destruct Used as [Equal|[]]. subst x.
    cbn [solution_term] in WF.
    now apply (proj1 (PureFormulas.formula_term_wf_lift_runtime
      B bound level (theta y))).
  - contradiction.
  - contradiction.
  - contradiction.
  - apply in_app_or in Used. cbn [solution_term Terms.term_fold] in WF.
    destruct WF as [Left Right]. destruct Used as [Used|Used].
    + eapply IHa; eauto.
    + eapply IHb; eauto.
Qed.

(** Для фактного дерева корректность решённой формулы ограничивает образы
    всех логических имён исходных голов, включая головы под кванторами. *)
Lemma hm_cover_solution_fact_read_wf :
    forall B (d : marked_clause B) env key theta bound level x,
    hm_lexical_fact_tree key env d ->
    clause_wf bound level (erase_clause (marked_solution_clause theta d)) ->
    In x (hm_fact_logical_support d) -> runtime_term_wf bound level (theta x).
Proof.
  intros B d. induction d; intros env key theta bound level x Shape WF Used;
    cbn [hm_lexical_fact_tree hm_fact_logical_support
      marked_solution_clause erase_clause clause_wf] in *; try contradiction.
  - eapply hm_cover_solution_formula_read_wf; eauto.
  - eapply IHd with (env := extend_environment (Cst 0) env); eauto.
  - destruct Shape as [SL SR]. destruct WF as [WL WR].
    apply in_app_or in Used. destruct Used as [Left|Right].
    + eapply IHd1; eauto.
    + eapply IHd2; eauto.
Qed.

(** В корректном наблюдаемом контексте каждый реально читаемый порт имеет
    корректный образ. Фактные окружения сравниваются только на поддержке
    связанных имён; сырой представитель кадра не обязан быть корректным. *)
Theorem hm_cover_observed_read_images_wf :
    forall theta names frames actual bound level,
    hm_observed_stack theta names frames actual ->
    context_wf bound level (erase_context actual) ->
    forall x, In x (hm_observed_frames_support frames) ->
      runtime_term_wf bound level (theta x).
Proof.
  intros theta names frames actual bound level Stack.
  induction Stack; intros WF x Used.
  - simpl in Used. contradiction.
  - unfold context_wf, erase_context in WF. simpl in WF.
    inversion WF as [|? ? Head Tail]; subst.
    unfold closure_wf in Head. simpl in Head. destruct Head as [Env Form].
    simpl in Used. apply in_app_or in Used. destruct Used as [Here|Rest].
    + unfold hm_fact_closure_support in Here. apply in_app_or in Here.
      destruct Here as [Formula|Environment].
      * eapply hm_cover_solution_fact_read_wf; eauto.
      * apply in_flat_map in Environment.
        destruct Environment as [b [Binder Occurs]].
        assert (Binder' : In b
          (clause_binder_support (erase_clause (marked_solution_clause theta d)))).
        { now rewrite hm_marked_solution_binder_support. }
        specialize (H1 b Binder'). unfold solution_environment in H1.
        eapply hm_cover_logical_image_runtime_wf; [|exact Occurs].
        rewrite <- H1. apply Env.
    + apply IHStack; [exact Tail|exact Rest].
  - unfold context_wf, erase_context in WF. simpl in WF.
    inversion WF as [|? ? Head Tail]; subst.
    simpl in Used. apply in_app_or in Used. destruct Used as [Here|Rest].
    + unfold hm_constraint_mono_closure in H0.
      destruct H0 as [head [Body Instance]].
      destruct actual as [B d env]. simpl in *.
      unfold closure_wf in Head. simpl in Head.
      destruct Head as [Env Form]. rewrite Body in Form. simpl in Form.
      assert (Term : runtime_term_wf bound level (Con (EVar key) (subst_logical theta typ))).
      { eapply instantiate_wf; eauto. }
      unfold runtime_term_wf in Term. destruct Term as [IDs Scope].
      apply ids_below_pair in IDs. simpl in Scope.
      eapply hm_cover_logical_image_runtime_wf; [|exact Here].
      split; [tauto|tauto].
    + apply IHStack; [exact Tail|exact Rest].
  - unfold context_wf, erase_context in WF. simpl in WF.
    inversion WF as [|? ? Head Tail]; subst.
    simpl in Used. apply IHStack; [exact Tail|exact Used].
Qed.

(** Кодирование молодых листьев не меняет ни один читаемый образ
    корректного наблюдательного стека, даже для сырого ключа произвольного
    уровня. *)
Corollary hm_cover_observed_read_encoding_identity :
    forall theta names frames actual bound level base values x,
    hm_observed_stack theta names frames actual ->
    context_wf bound level (erase_context actual) ->
    In x (hm_observed_frames_support frames) ->
    hm_cover_encode base (hm_cover_young_values level values) (theta x) =
      theta x.
Proof.
  intros theta names frames actual bound level base values x Stack WF Used.
  destruct (hm_cover_observed_read_images_wf theta names frames actual bound
    level Stack WF x Used) as [_ Scoped].
  apply hm_cover_encode_scoped_identity with (level := level);
    [exact Scoped|apply hm_cover_young_values_levels].
Qed.

(** Фактически прочитанный сохранённый порт удовлетворяет условию моста
    для поздней модели, если переименование его фиксирует и поздняя
    модель совпадает с исходной на этом порту. *)
Corollary hm_cover_observed_read_late_agreement :
    forall theta names frames actual bound level base values x rename late,
    hm_observed_stack theta names frames actual ->
    context_wf bound level (erase_context actual) ->
    In x (hm_observed_frames_support frames) ->
    rename x = LVar x -> late x = theta x ->
    theta x = hm_cover_encode base (hm_cover_young_values level values)
      (subst_logical late (rename x)).
Proof.
  intros theta names frames actual bound level base values x rename late
    Stack WF Used Rename Same.
  rewrite Rename. cbn [subst_logical]. rewrite Same. symmetry.
  eapply hm_cover_observed_read_encoding_identity; eauto.
Qed.

(** Любое сырое eigen-имя формульного терма остаётся видимым в его
    решённом терме; корректность решения ограничивает уровень этого имени. *)
Lemma hm_cover_solution_formula_eigen_wf :
    forall B (t : term B) theta bound level x,
    formula_term_wf bound level (solution_term theta t) ->
    In x (term_eigen_support t) -> snd x <= level.
Proof.
  intros B t. induction t as [y|y|y|c|a IHa b IHb];
    intros theta bound level x WF Used; simpl in Used; try contradiction.
  - destruct Used as [Equal|[]]. subst x. simpl in WF. tauto.
  - apply in_app_or in Used. cbn [solution_term Terms.term_fold] in WF.
    destruct WF as [Left Right]. destruct Used as [Used|Used].
    + eapply IHa; eauto.
    + eapply IHb; eauto.
Qed.

(** Корректность решённого фактного дерева защищает сырые eigen-имена
    всех его голов, включая головы под фактными кванторами. *)
Lemma hm_cover_solution_fact_eigen_wf :
    forall B (d : marked_clause B) env key theta bound level x,
    hm_lexical_fact_tree key env d ->
    clause_wf bound level (erase_clause (marked_solution_clause theta d)) ->
    In x (hm_cover_fact_eigen_support d) -> snd x <= level.
Proof.
  intros B d. induction d; intros env key theta bound level x Shape WF Used;
    cbn [hm_lexical_fact_tree hm_cover_fact_eigen_support
      marked_solution_clause erase_clause clause_wf] in *; try contradiction.
  - eapply hm_cover_solution_formula_eigen_wf; eauto.
  - eapply IHd with (env := extend_environment (Cst 0) env); eauto.
  - destruct Shape as [SL SR]. destruct WF as [WL WR].
    apply in_app_or in Used. destruct Used as [Left|Right].
    + eapply IHd1; eauto.
    + eapply IHd2; eauto.
Qed.

(** Две формы конечной поддержки терма согласованы на eigen-листьях. *)
Lemma hm_cover_eigen_support_leaf :
    forall (t : runtime_term) x,
    In x (term_eigen_support t) ->
    In (hm_cover_eigen x) (hm_cover_term_leaves t).
Proof.
  induction t as [y|y|y|c|a IHa b IHb]; intros x Used; simpl in *;
    try contradiction.
  - destruct Used as [Equal|[]]. subst x. now left.
  - apply in_app_or in Used. apply in_or_app.
    destruct Used as [Left|Right]; [left; now apply IHa|right; now apply IHb].
Qed.

(** Все eigen-имена, фактически читаемые исходными кадрами, не моложе
    корректного наблюдаемого контекста. Не требуется raw-WF символических
    представителей и не сравниваются функции окружений. *)
Theorem hm_cover_observed_eigen_level :
    forall theta names frames actual bound level,
    hm_observed_stack theta names frames actual ->
    context_wf bound level (erase_context actual) ->
    forall x, In x (hm_cover_frames_eigen_support frames) -> snd x <= level.
Proof.
  intros theta names frames actual bound level Stack.
  induction Stack; intros WF x Used.
  - simpl in Used. contradiction.
  - unfold context_wf, erase_context in WF. simpl in WF.
    inversion WF as [|? ? Head Tail]; subst.
    unfold closure_wf in Head. simpl in Head. destruct Head as [Env Form].
    simpl in Used. apply in_app_or in Used. destruct Used as [Here|Rest].
    + unfold hm_cover_fact_closure_eigen_support in Here.
      apply in_app_or in Here. destruct Here as [Formula|Environment].
      * eapply hm_cover_solution_fact_eigen_wf; eauto.
      * apply in_flat_map in Environment.
        destruct Environment as [b [Binder Occurs]].
        assert (Binder' : In b
          (clause_binder_support (erase_clause (marked_solution_clause theta d)))).
        { now rewrite hm_marked_solution_binder_support. }
        specialize (H1 b Binder'). unfold solution_environment in H1.
        eapply hm_cover_raw_eigen_scope_from_instance.
        -- rewrite <- H1. exact (proj2 (Env b)).
        -- now apply hm_cover_eigen_support_leaf.
    + apply IHStack; [exact Tail|exact Rest].
  - unfold context_wf, erase_context in WF. simpl in WF.
    inversion WF as [|? ? Head Tail]; subst.
    simpl in Used. apply in_app_or in Used. destruct Used as [Here|Rest].
    + unfold hm_constraint_mono_closure in H0.
      destruct H0 as [head [Body Instance]].
      destruct actual as [B d env]. simpl in *.
      unfold closure_wf in Head. simpl in Head.
      destruct Head as [Env Form]. rewrite Body in Form. simpl in Form.
      assert (Term : runtime_term_wf bound level (Con (EVar key) (subst_logical theta typ))).
      { eapply instantiate_wf; eauto. }
      destruct Term as [_ Scope]. simpl in Scope.
      eapply hm_cover_raw_eigen_scope_from_instance; [exact (proj2 Scope)|].
      now apply hm_cover_eigen_support_leaf.
    + apply IHStack; [exact Tail|exact Rest].
  - unfold context_wf, erase_context in WF. simpl in WF.
    inversion WF as [|? ? Head Tail]; subst.
    simpl in Used. apply IHStack; [exact Tail|exact Used].
Qed.

(** Eigen-листья двух эквивалентных представлений поддержки терма
    совпадают также в направлении от помеченных листьев к именам. *)
Lemma hm_cover_leaf_eigen_support :
    forall (t : runtime_term) x,
    In (hm_cover_eigen x) (hm_cover_term_leaves t) ->
    In x (term_eigen_support t).
Proof.
  induction t as [y|y|y|c|a IHa b IHb]; intros x Used; simpl in *;
    try contradiction.
  - destruct Used as [Equal|[]]. discriminate.
  - destruct Used as [Equal|[]]. inversion Equal; subst. now left.
  - apply in_app_or in Used. apply in_or_app.
    destruct Used as [Left|Right]; [left; now apply IHa|right; now apply IHb].
Qed.

(** При корректном наблюдаемом стеке ни один сырой eigen-лист уравнений
    layout с логическим выходным слотом не моложе исходного мира. *)
Theorem hm_cover_observed_layout_eigen_level :
    forall theta names frames actual bound level value slot start out,
    hm_observed_stack theta names frames actual ->
    context_wf bound level (erase_context actual) ->
    hm_layout_expr frames value (LVar slot) start level out ->
    forall a b x, In (a, b) (hm_layout_work out) ->
    In (hm_cover_eigen x)
      (hm_cover_term_leaves a ++ hm_cover_term_leaves b) ->
    snd x <= level.
Proof.
  intros theta names frames actual bound level value slot start out
    Stack WF Layout a b x Work Used.
  apply in_app_or in Used. destruct Used as [Left|Right].
  - assert (Eigen : In x (term_eigen_support a ++ term_eigen_support b)).
    { apply in_or_app. left. now apply hm_cover_leaf_eigen_support. }
    destruct (hm_cover_layout_work_eigen_origin _ _ _ _ _ _ Layout
      a b x Work Eigen) as [Target|Frame].
    + contradiction.
    + eapply hm_cover_observed_eigen_level; eauto.
  - assert (Eigen : In x (term_eigen_support a ++ term_eigen_support b)).
    { apply in_or_app. right. now apply hm_cover_leaf_eigen_support. }
    destruct (hm_cover_layout_work_eigen_origin _ _ _ _ _ _ Layout
      a b x Work Eigen) as [Target|Frame].
    + contradiction.
    + eapply hm_cover_observed_eigen_level; eauto.
Qed.

(** Условие защиты eigen-листьев для моста кодирования выполняется для
    каждого уравнения настоящего layout над корректным наблюдаемым стеком. *)
Corollary hm_cover_observed_layout_eigen_protected :
    forall theta names frames actual bound level value slot start out values,
    hm_observed_stack theta names frames actual ->
    context_wf bound level (erase_context actual) ->
    hm_layout_expr frames value (LVar slot) start level out ->
    forall a b x, In (a, b) (hm_layout_work out) ->
    In (hm_cover_eigen x)
      (hm_cover_term_leaves a ++ hm_cover_term_leaves b) ->
    ~ In (hm_cover_eigen x) (hm_cover_young_values level values).
Proof.
  intros theta names frames actual bound level value slot start out values
    Stack WF Layout a b x Work Used.
  apply hm_cover_old_eigen_protected.
  eapply hm_cover_observed_layout_eigen_level; eauto.
Qed.
