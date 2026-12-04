From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram HM.Program.HMProgramMatching
  HM.Cover.HMCover
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGUFrame.
Require Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.MatchingSyntax.RuleMatchingSyntax.
Require Import Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.

(** * Точное значение одноарного сопоставителя

    В позиции [let] подготовка правила открывает один связанный параметр.
    Нормальные формы сопоставляемых целей имеют одинаковые поля выражения
    и имён; различается поле типа. При свежести открытого параметра успешная
    подготовка поэтому записывает для него именно тип целевого запроса.

    Это утверждение о результате уже успешной подготовки, а не о том,
    что подготовка или поиск обязательно завершатся успехом. Следующая
    лемма вычисляет нужные нормальные формы для конкретной позиции,
    после чего каноничность и корректность окружения дают свежесть. *)

(** Если обе нормализованные цели имеют общие жёсткие первые два поля,
    фактический успешный [symbolic_prepare] возвращает ровно одну запись
    matcher с указанным целевым типом. Это не постулирует успешный поиск:
    используется уже данное равенство подготовки. *)
Theorem hm_complete_prepare_matcher_from_normal_forms :
    forall B (env : environment B) old level alpha
      (q : RF.goal B) (a : RF.goal (RF.binders 1 B))
      (d : RF.clause (RF.binders 1 B)) vs a' d' matching expr names typ,
    let v := (old, level) in
    RD.sigma_subst_goal alpha
      (RP.close_goal env (RI.open_telescope_goal (Cst 0) [LVar v] 1 a)) =
      typeof expr names (LVar v) ->
    RD.sigma_subst_goal alpha (RP.close_goal env q) = typeof expr names typ ->
    ~ In v (term_logical_support expr) ->
    ~ In v (term_logical_support names) ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env q 1 a d =
      Some (vs, a', d', matching) ->
    vs = [v] /\
    matching = StoreImpl.set v typ StoreImpl.empty /\
    forall x, In x vs -> StoreImpl.lookup x matching = Some typ.
Proof.
  intros B env old level alpha q a d vs a' d' matching expr names typ.
  cbn zeta. intros Pattern Target ExprFresh NamesFresh Prepare.
  unfold RulePreparationSymbolic.symbolic_prepare in Prepare.
  cbn [Terms.variable_block seq map] in Prepare.
  rewrite Nat.add_0_r in Prepare.
  rewrite Pattern, Target in Prepare.
  pose proof (hm_matching_typeof_goal_fresh_parameter expr names typ
    (old, level) ExprFresh NamesFresh) as Match.
  change (RuleMatchingSyntax.match_goal_full closed_environment RP.empty_binder_eq
    [(old, level)] (typeof expr names (LVar (old, level)))
    (typeof expr names typ) StoreImpl.empty =
    Some (StoreImpl.set (old, level) typ StoreImpl.empty)) in Match.
  rewrite Match in Prepare.
  inversion Prepare; subst.
  split; [reflexivity|]. split; [reflexivity|].
  intros x [Equal|Absent]; [subst x|contradiction].
  apply StoreImpl.lookup_set_eq.
Qed.

(** Открытая статическая посылка и исходный запрос после закрытия
    окружения имеют общие нормализованные первые два поля. *)
Lemma hm_complete_literal_match_normal_forms :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha slot,
    alpha (old, level) = LVar (old, level) ->
    apply_bound_env env v0 = LVar slot -> alpha slot = LVar slot ->
    RD.sigma_subst_goal alpha
      (RP.close_goal env
        (RI.open_telescope_goal (Cst 0) [LVar (old, level)] 1
          (@hm_cover_let_premise B))) =
      typeof (subst_logical alpha (apply_bound_env env v5))
        (subst_logical alpha (apply_bound_env env v3)) (LVar (old, level)) /\
    RD.sigma_subst_goal alpha (RP.close_goal env (@hm_cover_let_query B)) =
      typeof (subst_logical alpha (apply_bound_env env v5))
        (subst_logical alpha (apply_bound_env env v3)) (LVar slot).
Proof.
  intros B env old level alpha slot Fresh Slot Fixed.
  assert (Open :
    RI.open_telescope_goal (Cst 0) [LVar (old, level)] 1
      (@hm_cover_let_premise B) = typeof v5 v3 (LVar (old, level))).
  { reflexivity. }
  rewrite Open. unfold hm_cover_let_query.
  rewrite !hm_matching_close_typeof.
  unfold RD.sigma_subst_goal, typeof, args3.
  cbn [solution_term].
  repeat rewrite RuleReductionSyntacticMatchTransport.solution_term_lift_runtime.
  repeat rewrite Terms.solution_term_runtime.
  change (env None = LVar slot) in Slot.
  cbn [apply_bound_env v0 subst_logical]. rewrite Slot. cbn [subst_logical].
  rewrite Fresh, Fixed.
  split; reflexivity.
Qed.

(** Для действительного [type_let] канонический вход и корректное окружение
    обеспечивают свежесть параметра matcher в обоих общих полях.
    Слот запроса отражается точной записью полученного matcher. *)
Theorem hm_complete_literal_prepare_exact_matcher :
    forall B (env : environment (hm_cover_let_binders B)) old level alpha slot
      vs a' d' matching,
    environment_wf old level env ->
    symbolic_canonical_shape old alpha ->
    apply_bound_env env v0 = LVar slot -> alpha slot = LVar slot ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    vs = [(old, level)] /\
    matching = StoreImpl.set (old, level) (LVar slot) StoreImpl.empty /\
    forall x, In x vs -> StoreImpl.lookup x matching = Some (LVar slot).
Proof.
  intros B env old level alpha slot vs a' d' matching Env Canon Slot Fixed
    Prepare.
  destruct Canon as [Scoped [Below [Fresh Idem]]].
  assert (FreshSlot : alpha (old, level) = LVar (old, level)).
  { apply Fresh. simpl. lia. }
  destruct (hm_complete_literal_match_normal_forms B env old level alpha slot
    FreshSlot Slot Fixed) as [Pattern Target].
  assert (ExprBound : ids_below old (subst_logical alpha (apply_bound_env env v5))).
  { eapply symbolic_instance_ids_below_transfer with (old := old); eauto.
    cbn [apply_bound_env v5]. exact (proj1 (Env _)). }
  assert (NamesBound : ids_below old (subst_logical alpha (apply_bound_env env v3))).
  { eapply symbolic_instance_ids_below_transfer with (old := old); eauto.
    cbn [apply_bound_env v3]. exact (proj1 (Env _)). }
  eapply hm_complete_prepare_matcher_from_normal_forms
    with (expr := subst_logical alpha (apply_bound_env env v5))
         (names := subst_logical alpha (apply_bound_env env v3)); eauto.
  - eapply hm_matching_ids_fresh; [exact ExprBound|simpl; lia].
  - eapply hm_matching_ids_fresh; [exact NamesBound|simpl; lia].
Qed.
