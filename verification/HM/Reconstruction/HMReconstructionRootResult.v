From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical HM.Reconstruction.HMReconstructionConstraints
  HM.Reconstruction.HMReconstructionBounds
  HM.Reconstruction.HMReconstructionRoot
  Pure.Uniform.PureUniformStructural Unification.Unification
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.

(** * Реконструкция запроса на корне раскладки

    Сравнение замыканий выполняется непосредственно для каждой позиции,
    а пустые окружения сравниваются поточечно. Заключительный переход
    восстанавливает ранговый запрос при заданных layout, модели,
    факторизации и исходном выводе; он не устанавливает существование
    этих данных для произвольного выражения. Лемма о стоимости
    [hm_root_cost_reconstruction] даёт ранг не выше исходного ранга
    запроса. Корневой результат формулирует нужную для протокола оценку
    иначе: строго ниже ранга всего правила, [S (Nat.max rq rk)].
    Пока реконструирован только запрос правой части. Продолжение
    требует отдельного переноса на производную. *)

(** Решение не меняет помеченные тела девяти закрытых клауз программы.
    Равенство окружений функций при этом не утверждается. *)
Lemma hm_final_static_program_positions :
    forall rho,
    Forall2 marked_closure_pointwise
      (marked_solution_context rho (marked_translate_context hm_context))
      (marked_translate_context hm_context).
Proof.
  intro rho.
  cbn [marked_solution_context marked_translate_context hm_context hm_program
    marked_translate_closure marked_solution_closure].
  repeat (constructor; try (intros [])).
Qed.

(** Локальный префикс остаётся неизменным при сравнении статического
    суффикса. В частности, не требуется равенство функций окружения. *)
Lemma hm_final_static_context_positions :
    forall rho local,
    Forall2 marked_closure_pointwise
      (local ++ marked_solution_context rho
        (marked_translate_context hm_context))
      (local ++ marked_translate_context hm_context).
Proof.
  intros rho local. apply Forall2_app.
  - induction local as [|[B body env] rest IH]; constructor; auto.
    constructor. reflexivity.
  - apply hm_final_static_program_positions.
Qed.

(** Перенос вывода через решённый статический суффикс не меняет его
    высоту, ранг, границу, мир, цель или полное окружение цели. *)
Theorem hm_final_static_ranked_transport :
    forall h r bound level rho local B (env : environment B) goal,
    ranked_uniform h r bound level
      (local ++ marked_solution_context rho
        (marked_translate_context hm_context)) B env goal ->
    ranked_uniform h r bound level
      (local ++ marked_translate_context hm_context) B env goal.
Proof.
  intros h r bound level rho local B env goal Source.
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact Source| |].
  - apply hm_root_positions_context. apply hm_final_static_context_positions.
  - reflexivity.
Qed.

(** Представление сравнения замыканий явным переносом типа связанных
    имён. Одно и то же равенство переносит и тело, и полное окружение. *)
Definition hm_final_closure_transport (a b : marked_closure) : Prop :=
  exists p : marked_binders a = marked_binders b,
    eq_rect _ marked_clause (marked_body a) _ p = marked_body b /\
    forall x : marked_binders b,
      eq_rect _ environment (marked_env a) _ p x = marked_env b x.

(** Конструктор поточечного сравнения даёт явный перенос по равенству. *)
Lemma hm_final_closure_transport_of_pointwise :
    forall a b, marked_closure_pointwise a b ->
    hm_final_closure_transport a b.
Proof.
  intros a b Related. destruct Related. exists eq_refl. simpl. auto.
Qed.

(** Явный перенос обратно даёт поточечное сравнение без экстенсиональности. *)
Lemma hm_final_closure_pointwise_of_transport :
    forall a b, hm_final_closure_transport a b ->
    marked_closure_pointwise a b.
Proof.
  intros [A c e] [B d f] [p [Body Env]]. simpl in *.
  destruct p. simpl in *. subst d. constructor. exact Env.
Qed.

(** Любое замыкание, соответствующее закрытому программному замыканию,
    соответствует тому же телу с любым другим пустым окружением. Перенос
    выполняется непосредственно по типу данного программного замыкания. *)
Lemma hm_final_closed_program_closure :
    forall (body : marked_clause Empty_set) (e f : environment Empty_set) actual,
    marked_closure_pointwise
      {| marked_binders := Empty_set; marked_body := body; marked_env := e |}
      actual ->
    marked_closure_pointwise actual
      {| marked_binders := Empty_set; marked_body := body; marked_env := f |}.
Proof.
  intros body e f [B d g] Related.
  apply hm_final_closure_transport_of_pointwise in Related.
  destruct Related as [p [Body Env]]. simpl in *.
  destruct p. simpl in Body. subst d. constructor. intros [].
Qed.

(** Позиционное соответствие дважды решённой программе даёт обратное
    соответствие произвольного суффикса программе при исходном решении.
    Для каждой из девяти позиций используются её конкретное закрытое
    тело и пустой тип связующих; прообразов подстановок не требуется. *)
Theorem hm_final_source_suffix_positions :
    forall rho pi delta suffix,
    Forall2 marked_closure_pointwise
      (marked_solution_context delta
        (marked_solution_context pi (marked_translate_context hm_context)))
      suffix ->
    Forall2 marked_closure_pointwise suffix
      (marked_solution_context rho (marked_translate_context hm_context)).
Proof.
  intros rho pi delta suffix Positions.
  unfold marked_solution_context, marked_translate_context, hm_context,
    hm_program in Positions |- *.
  cbn [map marked_translate_closure marked_solution_closure] in Positions |- *.
  repeat match goal with
  | H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H
  | H : Forall2 _ [] _ |- _ => inversion H; subst; clear H
  end.
  repeat (constructor;
    [eapply hm_final_closed_program_closure; eassumption|]).
  constructor.
Qed.

(** Ранговый исходный вывод переносится с полученного при разрезе
    суффикса на программу при [rho], не меняя локальный префикс,
    полное окружение цели, высоту, ранг и границы. *)
Theorem hm_final_source_suffix_ranked_transport :
    forall h r bound level rho pi delta suffix local B
      (env : environment B) goal,
    Forall2 marked_closure_pointwise
      (marked_solution_context delta
        (marked_solution_context pi (marked_translate_context hm_context)))
      suffix ->
    ranked_uniform h r bound level (local ++ suffix) B env goal ->
    ranked_uniform h r bound level
      (local ++ marked_solution_context rho
        (marked_translate_context hm_context)) B env goal.
Proof.
  intros h r bound level rho pi delta suffix local B env goal Positions Source.
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact Source| |].
  - apply hm_root_positions_context.
    apply Forall2_app with (l1 := local) (l1' := local).
    + clear Source Positions.
      induction local as [|[T body e] rest IH]; constructor; auto.
      constructor. reflexivity.
    + eapply hm_final_source_suffix_positions. exact Positions.
  - reflexivity.
Qed.

(** Корневая реконструкция одного layout использует исходный вывод
    при [rho], факторизацию и модель уравнений вместе с сырой
    корректностью и условиями на лексические кадры. Она строит запрос
    при [pi] на границе идентификаторов [bpi]; отдельно ограничивает
    его ранг неравенством [rpi < S (Nat.max rq rk)]. *)
Theorem hm_final_layout_ranked_query_reconstruction :
    forall B (env : environment B) ctx
      (expr ns typ : term B) old n level alpha rho pi delta
      names frames local value target start out bound hq rq rk,
    RF.context_wf old level ctx ->
    environment_wf old level env ->
    RF.goal_wf old level (RF.GAtom hm_typeof (args3 expr ns typ)) ->
    symbolic_canonical_shape old alpha ->
    old + n <= start ->
    scoped_instance rho -> guided_absorbs rho alpha ->
    scoped_instance pi -> guided_absorbs pi alpha ->
    scoped_instance delta -> SI.symbolic_factor (old + n) rho pi delta ->
    hm_ground_expression value ->
    hm_layout_expr frames value target start level out ->
    equations_model pi (hm_layout_work out) ->
    marked_solution_context pi (marked_translate_context ctx) =
      local ++ marked_solution_context pi (marked_translate_context hm_context) ->
    hm_constraint_stack pi names frames local ->
    hm_lexical_stack names local ->
    hm_layout_stack_linear frames ->
    subst_logical pi (apply_bound_env env (args3 expr ns typ)) =
      args3 value (hm_names names) (subst_logical pi target) ->
    ranked_uniform hq rq bound level
      (marked_solution_context rho (marked_translate_context ctx)) B
      (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))) ->
    exists hpi rpi bpi,
      old + n <= bpi /\ start <= bpi /\ rpi < S (Nat.max rq rk) /\
      ranked_uniform hpi rpi bpi level
        (marked_solution_context pi (marked_translate_context ctx)) B
        (solution_environment pi env)
        (marked_solution_goal pi
          (marked_translate_goal (RF.GAtom hm_typeof (args3 expr ns typ)))).
Proof.
  intros B env ctx expr ns typ old n level alpha rho pi delta
    names frames local value target start out bound hq rq rk
    RawContext RawEnv RawGoal Canonical Start RhoScoped RhoAbsorbs
    PiScoped PiAbsorbs DeltaScoped Factor Ground Layout Model ContextEq
    Stack Lexical Linear Head Source.
  assert (EnvPlus : environment_wf (old + n) level env).
  { intros b. eapply (runtime_wf_mono (env b) old (old + n) level level);
      [lia|lia|apply RawEnv]. }
  assert (GoalPlus :
    RF.goal_wf (old + n) level (RF.GAtom hm_typeof (args3 expr ns typ))).
  { eapply (proj1 RF.formulas_wf_mono B
      (RF.GAtom hm_typeof (args3 expr ns typ)) old (old + n) level level);
      [lia|lia|exact RawGoal]. }
  pose proof (hm_reconstruction_factor_query_head B env expr ns typ
    (old + n) level rho pi delta value names target EnvPlus GoalPlus Factor
    Ground Head) as (SourceValue & SourceNames & SourceType).
  destruct (hm_root_raw_source_stack ctx old level (old + n) rho pi delta
    names frames local RawContext ltac:(lia) Factor ContextEq Stack)
    as (source_local & suffix & SourceContext & SourceStack & Suffix).
  rewrite SourceContext in Source.
  pose proof (hm_final_source_suffix_ranked_transport hq rq bound level
    rho pi delta suffix source_local B (solution_environment rho env)
    _ Suffix Source) as SourceProgram.
  assert (SourceAtom :
    ranked_uniform hq rq bound level
      (source_local ++ marked_solution_context rho
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 value (hm_names names) (subst_logical delta (subst_logical pi target))))).
  { eapply hm_ranked_atom_instantiate_transport; [|exact SourceProgram].
    cbn [marked_solution_goal marked_translate_goal].
    rewrite apply_bound_env_solution_term.
    cbn [args3 apply_bound_env subst_logical].
    rewrite SourceValue, SourceNames, SourceType.
    repeat rewrite apply_bound_env_runtime. reflexivity. }
  assert (NamesHead : subst_logical pi (apply_bound_env env ns) = hm_names names).
  { cbn [args3 apply_bound_env subst_logical] in Head. now inversion Head. }
  assert (TypeHead : subst_logical pi (apply_bound_env env typ) = subst_logical pi target).
  { cbn [args3 apply_bound_env subst_logical] in Head. now inversion Head. }
  assert (RawNames : runtime_term_wf old level (apply_bound_env env ns)).
  { eapply instantiate_wf; [|exact RawEnv|reflexivity].
     cbn [RF.goal_wf args3 TermBinders.formula_term_wf Terms.term_fold]
       in RawGoal. tauto. }
  assert (RawType : runtime_term_wf old level (apply_bound_env env typ)).
  { eapply instantiate_wf; [|exact RawEnv|reflexivity].
     cbn [RF.goal_wf args3 TermBinders.formula_term_wf Terms.term_fold]
       in RawGoal. tauto. }
  pose proof (open_rectangle_instance_wf (apply_bound_env env ns) old level pi
    PiScoped RawNames) as NamesWF.
  pose proof (open_rectangle_instance_wf (apply_bound_env env typ) old level pi
    PiScoped RawType) as TypeWF.
  rewrite NamesHead in NamesWF. rewrite TypeHead in TypeWF.
  set (slotBound := Nat.max start (open_solution_bound (hm_layout_slots out) pi)).
  destruct (hm_reconstruction_marked_wf_above B ctx env
    (RF.GAtom hm_typeof (args3 expr ns typ)) old level pi
    (Nat.max slotBound (open_rectangle_bound old level pi))
    PiScoped RawContext RawEnv RawGoal)
    as (wfBound & OldBound & MinimumBound & ContextWF & EnvWF & GoalWF).
  assert (NamesWitness : runtime_term_wf wfBound level (hm_names names)).
  { eapply runtime_wf_mono; [|apply Nat.le_refl|exact NamesWF]. lia. }
  assert (TypeWitness : runtime_term_wf wfBound level (subst_logical pi target)).
  { eapply runtime_wf_mono; [|apply Nat.le_refl|exact TypeWF]. lia. }
  assert (SlotsWitness : forall x, In x (hm_layout_slots out) ->
    runtime_term_wf wfBound (snd x) (pi x)).
  { intros x InSlot. split.
    - eapply ids_below_mono with
        (n := open_solution_bound (hm_layout_slots out) pi).
      2: { now apply open_solution_bound_correct. }
      unfold slotBound in *. lia.
    - apply PiScoped. }
  rewrite ContextEq in ContextWF.
  destruct (hm_root_cost_reconstruction rho pi names frames source_local local
    value target start level out (subst_logical delta (subst_logical pi target)) hq rq
    bound wfBound PiScoped Stack Lexical Linear SourceStack Ground Layout Model
    ContextWF NamesWitness TypeWitness SlotsWitness SourceAtom)
    as (hpi & rpi & Rank & Synth).
  exists hpi, rpi, wfBound. repeat split; try lia.
  rewrite ContextEq. cbn [marked_solution_goal marked_translate_goal].
  eapply hm_ranked_atom_instantiate_transport; [|exact Synth].
  rewrite apply_bound_env_solution_term, Head. apply apply_bound_env_runtime.
Qed.
