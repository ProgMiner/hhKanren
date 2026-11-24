From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalReplay
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsObservation HM.Constraints.HMConstraintsBinding
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Структурная индукция по чистой типизации

    Исходная подстановка [source] и фактический контекст сохраняются.
    Модель кадров квантифицирована независимо, что позволяет открыть
    мономорфный кадр λ, не перенося произвольный вывод между контекстами. *)

(** Представление атомарной обратной фазы: для атома требуется совпадение
    предиката и раскрытой головы, а для остальных форм условие тривиально.
    Параметры высоты, ранга и контекста здесь лишь согласуют интерфейс. *)
Definition hm_induction_back_atom_view (h r n level : nat)
    (ctx : marked_context) B
    (env : environment B) (c : marked_clause B) p target : Prop :=
  (match c in marked_clause C return environment C -> Prop with
   | MDAtom q head => fun e => p = q /\ instantiate e head = target
   | _ => fun _ => True
   end) env.

(** Наблюдение извлекается из любого рангового обратного вывода. *)
Lemma hm_induction_back_atom_view_valid :
    forall h r n level ctx B env c p target,
    ranked_uniform_back h r n level ctx B env c p target ->
    hm_induction_back_atom_view h r n level ctx B env c p target.
Proof. intros h r n level ctx B env c p target D. destruct D; simpl; auto. Qed.

(** При заданном чистом ранговом выводе, ground-выражении, согласованных
    стеках и линейных фактных кадрах высотная индукция устанавливает
    структурную связность. В обратной фазе разбираются семь статических
    клауз; совместность уравнений layout здесь ещё не утверждается. *)
Theorem hm_observed_clean_layout_scope :
    forall source h r n level model names frames old e actual,
    scoped_instance model ->
    hm_observed_stack model names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression e ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 e (hm_names names) actual)) ->
    hm_layout_wellscoped frames e.
Proof.
  intros source h. induction h using lt_wf_ind.
  intros r n level model names frames old e actual Scoped Stack Lexical
    Linear Ground Derivation.
  destruct (hm_lexical_typeof_program_focus h r n level source [] names old
    Empty_set closed_environment (args3 e (hm_names names) actual)
    Lexical ltac:(intros c Member; contradiction) Derivation)
    as (hb & d & Height & Program & Back).
  simpl in Back.
  unfold hm_typing_clauses in Program. simpl in Program.
  destruct Program as [E|[E|[E|[E|[E|[E|[E|Impossible]]]]]]];
    try contradiction; subst d.
  - (* Целая константа. *)
    cbn [type_int marked_translate_clause marked_solution_clause] in Back.
    pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
      as View.
    simpl in View. destruct View as (k & w & _ & _ & Fact).
    pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
      as [_ Head].
    simpl in Head. rewrite instantiate_runtime in Head.
    inversion Head; subst. apply hm_ws_int.
  - (* Булева константа. *)
    cbn [type_bool marked_translate_clause marked_solution_clause] in Back.
    pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
      as View.
    simpl in View. destruct View as (k & w & _ & _ & Fact).
    pose proof (hm_induction_back_atom_view_valid _ _ _ _ _ _ _ _ _ _ Fact)
      as [_ Head].
    simpl in Head. rewrite instantiate_runtime in Head.
    inversion Head; subst. apply hm_ws_bool.
  - eapply hm_observed_type_var_focused_wellscoped;
      [exact Stack|exact Lexical|exact Linear|exact Ground| |exact Back].
    intros h' r' names' frames' old' value' typ' Less Stack' Lexical'
      Linear' Ground' Branch.
    eapply H; eauto; lia.
  - eapply hm_observed_type_lam_focused_wellscoped;
      [exact Scoped|exact Stack|exact Lexical|exact Linear|exact Ground|
       |exact Back].
    intros h' Less. apply H. lia.
  - (* Применение: две ветви с одним фактическим аргументным типом. *)
    destruct (hm_guarded_spine_body_observe hb r n level
      (old ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_app))
      hm_typeof (instantiate closed_environment
        (args3 e (hm_names names) actual)) Back
      (fun B env g p head => hm_application_rule_shape g p head)
      (hm_type_app_guarded_spine source
        (solution_environment source closed_environment)))
      as (k & B & env & g & head & Less & Shape & Head & Body).
    destruct Shape as (fn & arg & ns & result & Predicate & Goal & HeadShape).
    subst g head. rewrite instantiate_runtime in Head.
    destruct (hm_application_head_decode B env fn arg ns result e names
      actual Ground Head) as (GF & GX & Names).
    assert (Value : e = happ (env fn) (env arg)).
    { unfold args3, happ in Head. simpl in Head. unfold happ. now inversion Head. }
    subst e.
    eapply hm_open_application_wellscoped_step;
      [reflexivity|reflexivity|exact Names| |exact Body].
    intros h' r' value' typ' Smaller Choice Branch.
    destruct Choice as [Equal|Equal]; subst value'; eapply H; eauto; lia.
  - (* Пара: два независимых порта типов. *)
    destruct (hm_guarded_spine_body_observe hb r n level
      (old ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_pair))
      hm_typeof (instantiate closed_environment
        (args3 e (hm_names names) actual)) Back
      (fun B env g p head => hm_pair_rule_shape g p head)
      (hm_type_pair_guarded_spine source
        (solution_environment source closed_environment)))
      as (k & B & env & g & head & Less & Shape & Head & Body).
    destruct Shape as (left & right & ns & result & Predicate & Goal & HeadShape).
    subst g head. rewrite instantiate_runtime in Head.
    destruct (hm_pair_head_decode B env left right ns result e names
      actual Ground Head) as (GF & GX & Names).
    assert (Value : e = hpair (env left) (env right)).
    { unfold args3, hpair in Head. simpl in Head. unfold hpair. now inversion Head. }
    subst e.
    eapply hm_open_pair_wellscoped_step;
      [reflexivity|reflexivity|exact Names| |exact Body].
    intros h' r' value' typ' Smaller Choice Branch.
    destruct Choice as [Equal|Equal]; subst value'; eapply H; eauto; lia.
  - eapply hm_observed_type_let_focused_wellscoped;
      [exact Scoped|exact Stack|exact Lexical|exact Linear|exact Ground|
       |exact Back].
    intros h' Less. apply H. lia.
Qed.

(** Исходный точный контракт следует из наблюдательной индукции. *)
Theorem hm_clean_layout_scope_from_observation :
    hm_clean_layout_scope_contract.
Proof.
  unfold hm_clean_layout_scope_contract.
  intros h r n level rho names frames old e actual Scoped Stack Lexical
    Linear Ground Derivation.
  eapply hm_observed_clean_layout_scope; eauto.
  now apply hm_constraint_stack_observed.
Qed.
