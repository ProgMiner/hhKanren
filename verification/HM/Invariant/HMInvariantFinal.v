From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  Unification.Unification HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Positions.HMPositionsFamily
  HM.Lexical.HMLexicalTelescope
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsObservation
  HM.Reconstruction.HMReconstructionLinearFrameOrigin
   HM.Positions.HMPositionsRuleLiteral HM.Positions.HMPositionsRuleReads
   HM.Positions.HMPositionsRulePhase HM.Positions.HMPositionsSaved
   HM.Positions.HMPositionsRawContext
  HM.Invariant.HMInvariantPrincipal HM.Invariant.HMInvariantCompose
  HM.Invariant.HMInvariantFrameSupport HM.Invariant.HMInvariantMatcher
   HM.Cover.HMCover HM.Cover.HMCoverFinal
   Pure.Uniform.PureUniformStructural
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.
Require Import HM.Lexical.HMLexicalSuppliedFrames.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.

(** * Сохранение сырой формы позиций HM

    Свежесть, структурная корректность и синтаксический контроль фаз
    собраны в одном инварианте. Его устанавливаем в корне
    с предоставленными кадрами и сохраняем по индексированным рёбрам.
    Сам по себе он не читает список ключей и не выбирает запрос правила.
    Первое даёт [HMInvariantTargetNames]; второе с использованием
    реконструкции и покрытия — [HMInvariantOpenEnv]. *)

(** Служебные синтаксические проверки внешнего телескопа выполняются
    одновременно: после снятия кванторов он не имеет тела. *)
Lemma hm_complete_supplied_syntax :
    forall B (d : RF.clause B) key,
    hm_supplied_binding key d ->
    hm_complete_phase_clause d /\ hm_complete_reads_clause d /\
    hm_complete_literal_clause d.
Proof.
  intros B d. induction d; intros key Scheme; simpl in *;
    try contradiction; eauto.
Qed.

(** Совместный инвариант сырой позиции. Он не постулирует существования
    какого-либо ответа; всё перечисленное сохраняется одним и тем же
    чистым индексированным переходом. *)
Record hm_complete_position_shape (p : guided_indexed_position) : Prop := {
  hm_shape_control : hm_family_position_control p;
  hm_shape_raw : hm_raw_position_wf p;
  hm_shape_canonical : hm_family_input_canonical p;
  hm_shape_eigen : hm_family_position_eigen_bounded p;
  hm_shape_fresh : hm_family_position_fresh p;
  hm_shape_phase : hm_complete_phase_position p;
  hm_shape_reads : hm_complete_reads_position p;
  hm_shape_literal : hm_complete_literal_position p;
  hm_shape_frames : hm_application_position_linear_origin p
}.

(** Внешний лексический префикс добавляет только фактные замыкания.
    Окружение самого корневого атома пусто; список имён кодируется в его
    втором терме, а не в окружении этого атома. *)
Lemma hm_complete_open_root_shape :
    forall local e ns t keys old level alpha rho,
    hm_supplied_stack keys local ->
    RF.context_wf old level (local ++ hm_context) ->
    RF.goal_wf old level (typeof e ns t) ->
    symbolic_canonical_shape old alpha ->
    hm_complete_position_shape
      (Guided_indexed_goal Empty_set (local ++ hm_context) closed_environment
        old level alpha rho (typeof e ns t)).
Proof.
  intros local e ns t keys old level alpha rho Stack Context Goal Canon.
  assert (LocalSyntax : forall c, In c local ->
    hm_complete_phase_clause (RF.closure_clause c) /\
    hm_complete_reads_clause (RF.closure_clause c) /\
    hm_complete_literal_clause (RF.closure_clause c)).
  { clear Context. induction Stack; intros selected Member; [contradiction|].
    destruct Member as [<-|Member].
    - eapply hm_complete_supplied_syntax; eauto.
    - now apply IHStack. }
  constructor; simpl.
  - split; [|exact I]. apply Forall_app.
    eauto using hm_family_supplied_stack_control, hm_family_program_control.
  - split; [exact Context|]. split; [intros []|exact Goal].
  - exact Canon.
  - split; [now apply hm_family_context_eigen_bounded_of_wf|intros []].
  - split; [|exact I]. apply Forall_app.
    eauto using hm_family_supplied_stack_fresh, hm_family_program_fresh.
  - split; [|exact I]. apply Forall_app. split; [|apply hm_complete_phase_program].
    apply Forall_forall. intros c Member. exact (proj1 (LocalSyntax c Member)).
  - split; [|exact I]. apply Forall_app. split; [|apply hm_complete_reads_program].
    apply Forall_forall. intros c Member. exact (proj1 (proj2 (LocalSyntax c Member))).
  - split; [|exact I]. apply Forall_app. split; [|apply hm_complete_literal_program].
    apply Forall_forall. intros c Member. exact (proj2 (proj2 (LocalSyntax c Member))).
  - exists keys, local. split; [reflexivity|].
    now apply hm_application_linear_origin_of_supplied.
Qed.

(** Одна индукция переносит форму на все чистые потомки, в том числе
    через ветви с произвольными допустимыми уточнениями. *)
Lemma hm_complete_position_shape_path :
    forall root, hm_complete_position_shape root ->
    forall p, guided_indexed_reachable root p -> hm_complete_position_shape p.
Proof.
  intros root Root p Reach. induction Reach; [exact Root|].
  destruct IHReach as [Control Raw Canon Eigen Fresh Phase Reads Literal Frames].
  constructor; eauto using hm_family_step_position_control, hm_raw_step_wf,
    hm_family_step_input_canonical, hm_family_step_eigen_bounded,
    hm_family_step_position_fresh, hm_complete_phase_step,
    hm_complete_reads_step, hm_complete_literal_step,
    hm_application_step_linear_origin.
Qed.

(** Наблюдение связанного имени в первой компоненте атомарного факта. *)
Definition hm_complete_clause_binding_name {B} (d : RF.clause B) : option B :=
  match d in RF.clause C return option C with
  | RF.DAtom _ t =>
      match t with
      | Con h _ =>
          match h with
          | BVar b => Some b
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

(** Ключ буквального [let] свеж относительно именно того сырого стека,
    который выбран для общих кадров принципиального запроса. *)
Lemma hm_complete_literal_fresh_key :
    forall B ctx (env : environment (hm_cover_let_binders B)) old level alpha rho
      names locals,
    hm_family_position_fresh
      (Guided_indexed_goal _ ctx env old level alpha rho
        (hm_complete_literal_rule B)) ->
    ctx = locals ++ hm_context ->
    hm_application_linear_origin names locals ->
    exists key, env (Some None) = EVar key /\ ~ In key names.
Proof.
  intros B ctx env old level alpha rho names locals Position Context Origin.
  cbn [hm_family_position_fresh hm_complete_literal_rule hm_family_goal_fresh]
    in Position.
  destruct (proj2 (proj2 (proj2 Position)))
    as (b & typ & key & Shape & Key & Fresh).
  unfold hm_cover_let_binding, binding_fact, v2 in Shape.
  cbn [hm_telescope_outer RuleFormulas.binders_outer] in Shape.
  pose proof (f_equal hm_complete_clause_binding_name Shape) as Name.
  cbn [hm_complete_clause_binding_name] in Name.
  inversion Name. subst b.
  exists key. split; [exact Key|].
  eapply hm_family_context_fresh_raw_stack; [|exact Context|exact Fresh].
  apply hm_family_origin_is_raw, hm_application_linear_origin_origin.
  exact Origin.
Qed.
