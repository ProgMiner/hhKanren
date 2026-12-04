From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification Pure.PureFormulas
  Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.Search.RuleSearch HM.Program.HMProgram
  tests.HMProgramIdentity tests.HMProgramLetExecution.
Require TermBinders.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RP := RulePreparation.
Module RI := RuleInstantiation.
Module MS := RuleMatchingSyntax.
Module RD := RulePreparationDerive.

(** * Корневой запрос для двух применений полиморфного тождества

    Начальное состояние и все переходы относятся к программе HM целиком.
    Здесь не предполагается перенос хранилища из другого тела [let]. *)

(** Тело использует индекс ноль дважды, с разными константами. *)
Definition hm_poly_body : runtime_term :=
  hpair (happ (hvar hzero) hint) (happ (hvar hzero) hbool).

(** Полное выражение с локальным определением тождества. *)
Definition hm_poly_expr : runtime_term := hlet hm_identity hm_poly_body.

(** Исходный запрос использует выделенную переменную результата [(0,0)]. *)
Definition hm_poly_query : RF.goal Empty_set :=
  hm_query hm_poly_expr (LVar (0, 0)).

(** Аргумент корневого атома для выбора программной клаузы. *)
Definition hm_poly_target : runtime_term :=
  args3 hm_poly_expr hnil (LVar (0, 0)).

(** Корневой атом обращается к полному контексту программы. *)
Lemma hm_poly_atom_step :
  RS.step
    (RS.RLeaf hm_context closed_environment 0 hm_poly_query hm_identity_initial)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_context hm_context 0 hm_typeof hm_poly_target
        hm_identity_initial)).
Proof. apply RS.Step_atom. reflexivity. Qed.

(** Открытие четырёх кванторов [type_let] не зависит от тела выражения. *)
Lemma hm_poly_open_let :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_poly_target hm_identity_initial)
    (RS.RBackchain hm_context hm_let_clause_env 0
      (RF.DImplies hm_let_clause_body hm_typeof hm_let_clause_head)
      hm_typeof hm_poly_target hm_let_clause_fresh).
Proof.
  unfold type_let, hm_let_clause_env, hm_let_clause_fresh,
    hm_let_clause_body, hm_let_clause_head, hm_identity_initial.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Точное хранилище головы [let] с новым телом пары применений. *)
Definition hm_poly_head_state : state :=
  put (4, 0) (LVar (0, 0))
    (put (3, 0) hnil
      (put (2, 0) hm_poly_body
        (put (1, 0) hm_identity hm_let_clause_fresh))).

(** Фактическая унификация головы с новым корневым выражением. *)
Lemma hm_poly_head_unify :
  unify [(apply_bound_env hm_let_clause_env hm_let_clause_head, hm_poly_target)]
    hm_let_clause_fresh (Some hm_poly_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work.
    unfold hm_let_clause_fresh. simpl. intros x t H.
    rewrite StoreImpl.lookup_empty in H. discriminate.
  - unfold hm_let_clause_env, hm_let_clause_head, hm_poly_target,
      hm_poly_expr, hm_poly_body, hm_identity, args3, hlet, hpair, happ,
      hlam, hvar, hzero, hint, hbool, hnil, v0, v1, v2, v3.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free, StoreImpl.lookup_empty. }
    { constructor. }
    eapply Unify_left_success with (u := hm_identity)
      (s' := hm_let_clause_fresh).
    { discriminate. }
    { unfold hm_identity, hlam, hvar, hzero.
      eapply Lower_walk; [constructor|]. eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success; eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { apply Walk_free. unfold hm_let_clause_fresh. cbn [put store].
      rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { constructor. }
    eapply Unify_left_success with (u := hm_poly_body).
    { discriminate. }
    { unfold hm_poly_body, hpair, happ, hvar, hzero, hint, hbool.
      repeat first [eapply Lower_walk; [constructor|]
                   |eapply Lower_pair_success
                   |constructor]. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free. unfold hm_let_clause_fresh. cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { constructor. }
    eapply Unify_left_success with (u := hnil).
    { discriminate. }
    { unfold hnil. eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { apply Walk_free. unfold hm_let_clause_fresh. cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { apply Walk_free. unfold hm_let_clause_fresh. cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    eapply Unify_left_success with (u := LVar (0, 0)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free. unfold hm_let_clause_fresh. cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_poly_head_state. constructor.
Qed.

(** После введения имени [let] хранилище содержит именно новое тело. *)
Definition hm_poly_rule_state : state :=
  {| store := store hm_poly_head_state; next_id := 7 |}.

(** Выбранная корневая ветвь достигает подготовки [rule] в реальном состоянии
    нового запроса, а не в состоянии примера с телом [id]. *)
Lemma hm_poly_backchain_to_prepare :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_poly_target hm_identity_initial)
    (RS.RPrepare hm_context hm_let_rule_env 1 hm_let_rule_query 1
      hm_let_rule_premise hm_let_rule_conclusion hm_let_rule_continue
      hm_poly_rule_state).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_poly_open_let.
  - eapply RS.Reaches_step.
    + eapply RS.Step_back_implies_success; [reflexivity|].
      exact hm_poly_head_unify.
    + unfold hm_let_clause_body, hm_let_rule_env, hm_poly_rule_state,
        hm_let_rule_query, hm_let_rule_premise, hm_let_rule_conclusion,
        hm_let_rule_continue.
      eapply RS.Reaches_step; [apply RS.Step_forall|].
      eapply RS.Reaches_step; [apply RS.Step_exists|].
      eapply RS.Reaches_step; [apply RS.Step_rule_enter|].
      apply RS.Reaches_refl.
Qed.

(** Корневой запрос нового выражения удовлетворяет структурным условиям. *)
Lemma hm_poly_leaf_wf :
  RS.leaf_wf hm_context closed_environment 0 hm_poly_query
    hm_identity_initial.
Proof.
  pose proof hm_identity_leaf_wf as [S [C [E _]]].
  unfold RS.leaf_wf. split; [exact S|]. split; [exact C|].
  split; [exact E|].
  unfold hm_poly_query, hm_query, typeof, hm_poly_expr, hm_poly_body,
    hm_identity, args3, hlet, hpair, happ, hlam, hvar, hzero, hint, hbool,
    hnil, hm_identity_initial.
  simpl. repeat split; lia.
Qed.

(** Выбранная ветвь [type_let] структурно корректна в полном контексте. *)
Lemma hm_poly_backchain_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_poly_target hm_identity_initial).
Proof.
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_context) (c := hm_let_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_leaf_wf.
      * reflexivity.
    + exact hm_let_closure_member.
  - simpl. lia.
Qed.

(** Хранилище достигнутой подготовки нормализуемо. *)
Lemma hm_poly_rule_normalizes :
  store_normalizes (store hm_poly_rule_state).
Proof.
  pose proof (hm_structural_reaches _ _ 1 hm_poly_backchain_to_prepare
    hm_poly_backchain_structural) as W.
  destruct W as [[[_ [N _]] _] _]. exact N.
Qed.

(** Значение [let] нормализуется к тождественной функции в новом хранилище. *)
Lemma hm_poly_norm_value :
  normal_form (store hm_poly_rule_state) hm_poly_rule_normalizes
    (LVar (1, 0)) = hm_identity.
Proof.
  apply normal_iff_normal_form. eapply normal_bound.
  - unfold hm_poly_rule_state, hm_poly_head_state. cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_set_eq.
  - unfold hm_identity, hlam, hvar, hzero.
    apply unbound_normal_self. intros x H.
    repeat match goal with
      | H : occurs _ (Con _ _) |- _ => inversion H; subst; clear H
    end; match goal with H : occurs _ (Cst _) |- _ => inversion H end.
Qed.

(** Окружение значения остаётся пустым в новом хранилище. *)
Lemma hm_poly_norm_env :
  normal_form (store hm_poly_rule_state) hm_poly_rule_normalizes
    (LVar (3, 0)) = hnil.
Proof.
  apply normal_iff_normal_form. apply Normal_constant. eapply Walk_bound.
  - unfold hm_poly_rule_state, hm_poly_head_state. cbn [put store].
    rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_set_eq.
  - unfold hnil. constructor.
Qed.

(** В том же хранилище тело нормализуется к паре разных применений; оно
    не совпадает со старым телом одного обращения к переменной. *)
Lemma hm_poly_norm_body :
  normal_form (store hm_poly_rule_state) hm_poly_rule_normalizes
    (LVar (2, 0)) = hm_poly_body.
Proof.
  apply normal_iff_normal_form. eapply normal_bound.
  - unfold hm_poly_rule_state, hm_poly_head_state. cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_set_eq.
  - unfold hm_poly_body, hpair, happ, hvar, hzero, hint, hbool.
    apply unbound_normal_self. intros x H.
    repeat match goal with
      | H : occurs _ (Con _ _) |- _ => inversion H; subst; clear H
    end; match goal with H : occurs _ (Cst _) |- _ => inversion H end.
Qed.

(** Имена результата подзапроса и параметра matcher пока свободны. *)
Lemma hm_poly_norm_fresh : forall x,
  x = (6, 1) \/ x = (7, 1) ->
  normal_form (store hm_poly_rule_state) hm_poly_rule_normalizes
    (LVar x) = LVar x.
Proof.
  intros x [A|A]; subst x; apply normal_iff_normal_form; apply Normal_variable;
    apply Walk_free; unfold hm_poly_rule_state, hm_poly_head_state,
      hm_let_clause_fresh; cbn [put store];
    repeat rewrite StoreImpl.lookup_set_neq by discriminate;
    apply StoreImpl.lookup_empty.
Qed.

(** Состояние после выделения параметра подготовки. *)
Definition hm_poly_prepared_state : state :=
  {| store := store hm_poly_rule_state; next_id := 8 |}.

(** Matcher новой корневой ветви вычисляет то же сопоставление параметра,
    но относительно другого фактического хранилища. *)
Lemma hm_poly_prepare :
  RP.prepare 1 hm_poly_rule_state hm_poly_rule_normalizes hm_let_rule_env
    hm_let_rule_query 1 hm_let_rule_premise hm_let_rule_conclusion =
  Some ([(7, 1)], hm_let_actual_open_premise,
    hm_let_actual_open_conclusion, hm_let_actual_match,
    hm_poly_prepared_state).
Proof.
  unfold RP.prepare.
  cbn [RP.allocate_fresh hm_poly_rule_state map fst snd next_id store].
  unfold hm_let_rule_query, hm_let_rule_premise, hm_let_rule_conclusion,
    hm_let_actual_open_premise, hm_let_actual_open_conclusion,
    hm_let_actual_match, hm_poly_prepared_state.
  unfold typeof, binding_fact, args3, hm_typeof, hm_binding,
    v0, v1, v2, v3, v4, v5, v6.
  cbn [RI.open_telescope_goal RI.open_telescope_clause RI.open_layers
    RI.open_goal RI.open_clause RI.rename_open_goal RI.rename_open_clause
    TermBinders.rename_open_term TermBinders.subst_binders_term
    Terms.term_fold RI.binders_pmap RI.lift_pmap hd lift_runtime].
  unfold RP.match_closed_goals.
  cbn [RP.norm_goal RP.close_goal RP.subst_binders_goal
    TermBinders.subst_binders_term Terms.term_fold
    RuleInstantiation.sigma_subst_goal
    hm_let_rule_env hm_let_clause_env extend_environment].
  cbn [Terms.solution_term]. unfold normal_substitution.
  pose proof hm_poly_norm_value as V.
  pose proof hm_poly_norm_env as E.
  pose proof (hm_poly_norm_fresh (7, 1) (or_intror eq_refl)) as F7.
  pose proof (hm_poly_norm_fresh (6, 1) (or_introl eq_refl)) as F6.
  change (normal_form (store hm_poly_head_state)
    hm_poly_rule_normalizes (LVar (1, 0)) = hm_identity) in V.
  change (normal_form (store hm_poly_head_state)
    hm_poly_rule_normalizes (LVar (3, 0)) = hnil) in E.
  change (normal_form (store hm_poly_head_state)
    hm_poly_rule_normalizes (LVar (7, 1)) = LVar (7, 1)) in F7.
  change (normal_form (store hm_poly_head_state)
    hm_poly_rule_normalizes (LVar (6, 1)) = LVar (6, 1)) in F6.
  rewrite !V, !E, !F7, !F6. cbn [lift_runtime].
  unfold MS.match_goal_full, hm_identity, hlam, hvar, hzero, hnil.
  cbn [lift_runtime MS.build_gpair MS.match_gpair MS.reveal_term
    MS.match_term_full MS.term_to_runtime].
  destruct (PeanoNat.Nat.eq_dec 0 0) as [_|N]; [|contradiction].
  cbn [MS.match_gpair MS.reveal_term MS.match_term_full MS.term_to_runtime].
  repeat match goal with
    |- context [PeanoNat.Nat.eq_dec ?x ?x] =>
      destruct (PeanoNat.Nat.eq_dec x x) as [_|N]; [|contradiction]
  end.
  cbn [in_dec variable_eq_dec].
  rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** Действительное дерево правила для нового выражения. *)
Definition hm_poly_product : RS.search_tree :=
  RS.RRuleProduct
    (RS.RLeaf hm_context hm_let_rule_env 1 hm_let_rule_query
      hm_poly_prepared_state)
    hm_let_actual_rule_cont.

(** Ветка корневого [let] достигает подготовленного произведения правила. *)
Lemma hm_poly_backchain_to_product :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_poly_target hm_identity_initial)
    hm_poly_product.
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_poly_backchain_to_prepare.
  - eapply RS.Reaches_step.
    + unfold hm_poly_product, hm_let_actual_rule_cont.
      eapply RS.Step_prepare_success with (S := hm_poly_rule_normalizes).
      exact hm_poly_prepare.
    + apply RS.Reaches_refl.
Qed.

(** До исполнения подзапроса старое и новое хранилища совпадают при поиске
    любого имени, кроме имени тела [(2,0)]. Это утверждение только о поиске,
    а не симуляция унификации или исполнения. *)
Lemma hm_poly_prepared_lookup_agrees : forall x,
  x <> (2, 0) ->
  StoreImpl.lookup x (store hm_poly_prepared_state) =
  StoreImpl.lookup x (store hm_let_actual_prepared_state).
Proof.
  intros x H.
  unfold hm_poly_prepared_state, hm_poly_rule_state, hm_poly_head_state,
    hm_let_actual_prepared_state, hm_let_rule_state,
    hm_let_clause_head_state.
  cbn [put store].
  change (StoreImpl.lookup x
    (StoreImpl.set (4, 0) (LVar (0, 0))
      (StoreImpl.set (3, 0) hnil
        (StoreImpl.set (2, 0) hm_poly_body
          (StoreImpl.set (1, 0) hm_identity (store hm_let_clause_fresh))))) =
    StoreImpl.lookup x
    (StoreImpl.set (4, 0) (LVar (0, 0))
      (StoreImpl.set (3, 0) hnil
        (StoreImpl.set (2, 0) (hvar hzero)
          (StoreImpl.set (1, 0) hm_identity (store hm_let_clause_fresh)))))).
  destruct (variable_eq_dec x (4, 0)) as [->|A].
  - rewrite !StoreImpl.lookup_set_eq. reflexivity.
  - rewrite !(StoreImpl.lookup_set_neq x (4, 0)) by exact A.
    destruct (variable_eq_dec x (3, 0)) as [->|B].
    + rewrite !StoreImpl.lookup_set_eq. reflexivity.
    + rewrite !(StoreImpl.lookup_set_neq x (3, 0)) by exact B.
      rewrite !(StoreImpl.lookup_set_neq x (2, 0)) by exact H.
      reflexivity.
Qed.

(** Обновление одного и того же ключа в двух хранилищах сохраняет их
    совпадение вне выделенного ключа фрейма. *)
Lemma hm_poly_frame_update : forall s t frame x value,
  (forall y, y <> frame ->
    StoreImpl.lookup y s = StoreImpl.lookup y t) ->
  forall y, y <> frame ->
    StoreImpl.lookup y (StoreImpl.set x value s) =
    StoreImpl.lookup y (StoreImpl.set x value t).
Proof.
  intros s t frame x value Agree y Different.
  destruct (variable_eq_dec y x) as [->|Ne].
  - rewrite !StoreImpl.lookup_set_eq. reflexivity.
  - rewrite !StoreImpl.lookup_set_neq by exact Ne. apply Agree, Different.
Qed.

(** Разыменование переносится между хранилищами, совпадающими вне фрейма,
    если исходный терм и все доступные значения не содержат имя фрейма.
    Условие на значения исключает скрытый переход к отличающейся записи. *)
Lemma hm_poly_walk_frame : forall s t frame a b,
  walk s a b ->
  (forall x, x <> frame ->
    StoreImpl.lookup x s = StoreImpl.lookup x t) ->
  (forall x value, x <> frame -> StoreImpl.lookup x s = Some value ->
    ~ occurs frame value) ->
  ~ occurs frame a ->
  walk t a b.
Proof.
  intros s t frame a b W.
  induction W; intros Agree Safe Avoid.
  - apply Walk_free. rewrite <- Agree.
    + exact H.
    + intro E; subst. apply Avoid. constructor.
  - assert (Different : x <> frame).
    { intro E; subst. apply Avoid. constructor. }
    eapply Walk_bound.
    + rewrite <- Agree by exact Different. exact H.
    + apply IHW; [exact Agree|exact Safe|].
      eapply Safe; eauto.
  - constructor.
  - constructor.
  - constructor.
Qed.

(** Новое состояние после открытия кванторов лямбда-клаузы. *)
Definition hm_poly_rhs_lam_fresh : state :=
  {| store := store hm_poly_prepared_state; next_id := 11 |}.

(** Конкретное хранилище после унификации головы лямбды в новом фрейме. *)
Definition hm_poly_rhs_head_state : state :=
  put (10, 1) (LVar (6, 1))
    (put (9, 1) hnil
      (put (8, 1) (hvar hzero) hm_poly_rhs_lam_fresh)).

(** Поиск в конкретном фрейме корневого полиморфного примера. *)
Ltac hm_poly_lookup :=
  unfold hm_poly_rhs_lam_fresh, hm_poly_prepared_state, hm_poly_rule_state,
    hm_poly_head_state, hm_let_clause_fresh;
  cbn [put store];
  repeat rewrite StoreImpl.lookup_set_neq by discriminate;
  first [apply StoreImpl.lookup_set_eq | apply StoreImpl.lookup_empty].

(** Унификация лямбда-головы действительно работает в новом хранилище,
    включая нормализуемость, сохранение тела пары и свежие имена. *)
Lemma hm_poly_rhs_head_unify :
  unify [(apply_bound_env hm_let_rhs_lam_env hm_lam_head, hm_let_rhs_target)]
    hm_poly_rhs_lam_fresh (Some hm_poly_rhs_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_rule_normalizes.
  - unfold hm_let_rhs_lam_env, hm_lam_head, hm_let_rhs_target, args3, hlam,
      v0, v1, v2.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_lookup. }
      { unfold hm_identity, hlam. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free. hm_poly_lookup. }
    { unfold hvar. constructor. }
    eapply Unify_left_success with (u := hvar hzero)
      (s' := hm_poly_rhs_lam_fresh).
    { discriminate. }
    { unfold hvar, hzero. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success; eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free. hm_poly_lookup. }
    { eapply Walk_bound.
      { hm_poly_lookup. }
      { unfold hnil. constructor. } }
    eapply Unify_left_success with (u := hnil).
    { discriminate. }
    { unfold hnil. eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { apply Walk_free. hm_poly_lookup. }
    { apply Walk_free. hm_poly_lookup. }
    eapply Unify_left_success with (u := LVar (6, 1)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free. hm_poly_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_poly_rhs_head_state. constructor.
Qed.

(** Реальная выбранная лямбда-ветвь доходит до тела после унификации. *)
Lemma hm_poly_rhs_backchain_to_lam_body :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 1 type_lam hm_typeof
      hm_let_rhs_target hm_poly_prepared_state)
    (RS.RLeaf hm_context hm_let_rhs_lam_env 1 hm_lam_body
      hm_poly_rhs_head_state).
Proof.
  unfold type_lam, hm_let_rhs_lam_env, hm_poly_rhs_lam_fresh,
    hm_lam_body, hm_lam_head, hm_poly_prepared_state, hm_poly_rule_state
    at 1.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step.
  - eapply RS.Step_back_implies_success; [reflexivity|].
    exact hm_poly_rhs_head_unify.
  - apply RS.Reaches_refl.
Qed.

(** Фактическое произведение и его лист подзапроса структурно корректны. *)
Lemma hm_poly_product_structural :
  RuleSearchInvariants.tree_structural 1 hm_poly_product.
Proof.
  eapply hm_structural_reaches.
  - exact hm_poly_backchain_to_product.
  - exact hm_poly_backchain_structural.
Qed.

(** Выбор программной лямбда-клаузы допустим для фактического подзапроса. *)
Lemma hm_poly_rhs_backchain_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_context closed_environment 1 type_lam hm_typeof
      hm_let_rhs_target hm_poly_prepared_state).
Proof.
  destruct hm_poly_product_structural as [n [_ [[W _] _]]].
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_context) (c := hm_lam_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact W.
      * exact hm_let_actual_query_instantiated.
    + exact hm_lam_member.
  - simpl. lia.
Qed.

(** Нормализуемость хранилища после фактического шага лямбда-клаузы. *)
Lemma hm_poly_rhs_head_normalizes :
  store_normalizes (store hm_poly_rhs_head_state).
Proof.
  pose proof (hm_structural_reaches _ _ 1
    hm_poly_rhs_backchain_to_lam_body hm_poly_rhs_backchain_structural) as W.
  destruct W as [[[_ [N _]] _] _]. exact N.
Qed.

(** Выделение типов аргумента и результата лямбды в новом фрейме. *)
Definition hm_poly_rhs_eq_state : state :=
  {| store := store hm_poly_rhs_head_state; next_id := 13 |}.

(** Результат унификации результата подзапроса со стрелочным типом. *)
Definition hm_poly_rhs_arrow_state : state :=
  put (6, 1) (tarrow (LVar (11, 1)) (LVar (12, 1))) hm_poly_rhs_eq_state.

(** Стрелочное равенство успешно унифицируется в настоящем состоянии пары. *)
Lemma hm_poly_rhs_arrow_unify :
  unify [(LVar (10, 1), tarrow (LVar (11, 1)) (LVar (12, 1)))]
    hm_poly_rhs_eq_state (Some hm_poly_rhs_arrow_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_rhs_head_normalizes.
  - eapply Unify_walk.
    + eapply Walk_bound.
      * unfold hm_poly_rhs_eq_state, hm_poly_rhs_head_state. cbn [put store].
        apply StoreImpl.lookup_set_eq.
      * apply Walk_free.
        unfold hm_poly_rhs_eq_state, hm_poly_rhs_head_state.
        hm_poly_lookup.
    + unfold tarrow. constructor.
    + eapply Unify_left_success
        with (u := tarrow (LVar (11, 1)) (LVar (12, 1)))
             (s' := hm_poly_rhs_eq_state).
      * discriminate.
      * unfold tarrow. eapply Lower_walk; [constructor|].
        eapply Lower_pair_success.
        { eapply Lower_walk; constructor. }
        eapply Lower_walk; [constructor|].
        eapply Lower_pair_success; eapply Lower_walk;
          [apply Walk_free|apply Lower_variable; [discriminate|simpl; lia]|
           apply Walk_free|apply Lower_variable; [discriminate|simpl; lia]];
          unfold hm_poly_rhs_eq_state, hm_poly_rhs_head_state;
          hm_poly_lookup.
      * unfold hm_poly_rhs_arrow_state. constructor.
Qed.

(** Состояние после введения eigen-переменной параметра identity. *)
Definition hm_poly_rhs_eigen_state : state :=
  {| store := store hm_poly_rhs_arrow_state; next_id := 14 |}.

(** Выбранная фактическая лямбда-ветвь достигает локальной переменной
    identity с eigen-именем [(13,2)] и ещё не отождествлёнными типами. *)
Lemma hm_poly_rhs_to_variable :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 1 type_lam hm_typeof
      hm_let_rhs_target hm_poly_prepared_state)
    (RS.RLeaf (hm_let_rhs_binding_closure :: hm_context)
      hm_let_rhs_eigen_env 2 hm_let_rhs_variable_goal hm_poly_rhs_eigen_state).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_poly_rhs_backchain_to_lam_body.
  - unfold hm_lam_body, hm_let_rhs_eigen_env, hm_let_rhs_eq_env,
      hm_poly_rhs_eigen_state, hm_poly_rhs_eq_state,
      hm_let_rhs_binding_closure, hm_let_rhs_variable_goal.
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_and|].
    eapply RS.Reaches_step.
    + apply RS.Step_product_answer_stop.
      eapply RS.Step_eq_success; [reflexivity|reflexivity|].
      exact hm_poly_rhs_arrow_unify.
    + cbn [RS.resume].
      eapply RS.Reaches_step; [apply RS.Step_forall|].
      eapply RS.Reaches_step; [apply RS.Step_implies|].
      apply RS.Reaches_refl.
Qed.

(** Три квантора выбранной клаузы переменной сохраняют новый фрейм. *)
Definition hm_poly_rhs_var_fresh : state :=
  {| store := store hm_poly_rhs_eigen_state; next_id := 17 |}.

(** Состояние после унификации головы переменной тела identity. *)
Definition hm_poly_rhs_var_head_state : state :=
  put (16, 2) (LVar (12, 1))
    (put (15, 2) (hcons (EVar (13, 2)) hnil)
      (put (14, 2) hzero hm_poly_rhs_var_fresh)).

(** Поиск по конкретной цепочке обновлений, порождённой подзапросом. *)
Ltac hm_poly_rhs_lookup :=
  unfold hm_poly_rhs_var_fresh, hm_poly_rhs_eigen_state,
    hm_poly_rhs_arrow_state, hm_poly_rhs_eq_state, hm_poly_rhs_head_state;
  hm_poly_lookup.

(** Достигнутый лист тела лямбды структурно корректен. *)
Lemma hm_poly_rhs_variable_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_eigen_env 2
      hm_let_rhs_variable_goal hm_poly_rhs_eigen_state).
Proof.
  eapply hm_structural_reaches.
  - exact hm_poly_rhs_to_variable.
  - exact hm_poly_rhs_backchain_structural.
Qed.

(** Хранилище перед головой переменной нормализуемо на фактическом пути. *)
Lemma hm_poly_rhs_var_fresh_normalizes :
  store_normalizes (store hm_poly_rhs_var_fresh).
Proof.
  destruct hm_poly_rhs_variable_structural as [[[_ [N _]] _] _].
  exact N.
Qed.

(** Голова [type_var] унифицируется в новом непустом хранилище. *)
Lemma hm_poly_rhs_var_head_unify :
  unify [(apply_bound_env hm_let_rhs_var_env hm_identity_var_head,
          hm_let_rhs_var_target)]
    hm_poly_rhs_var_fresh (Some hm_poly_rhs_var_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_rhs_var_fresh_normalizes.
  - unfold hm_let_rhs_var_env, hm_identity_var_head, hm_let_rhs_var_target,
      args3, hvar, v0, v1, v2.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_rhs_lookup. }
      { unfold hvar. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free. hm_poly_rhs_lookup. }
    { unfold hzero. constructor. }
    eapply Unify_left_success with (u := hzero) (s' := hm_poly_rhs_var_fresh).
    { discriminate. }
    { unfold hzero. eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free. hm_poly_rhs_lookup. }
    { unfold hcons. constructor. }
    eapply Unify_left_success with (u := hcons (EVar (13, 2)) hnil).
    { discriminate. }
    { unfold hcons. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; [constructor|]. apply Lower_eigen. simpl; lia. }
      eapply Lower_walk.
      { eapply Walk_bound.
        { hm_poly_rhs_lookup. }
        { unfold hnil. constructor. } }
      { unfold hnil. constructor. } }
    eapply Unify_walk.
    { apply Walk_free. hm_poly_rhs_lookup. }
    { apply Walk_free. hm_poly_rhs_lookup. }
    eapply Unify_left_success with (u := LVar (12, 1)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free. hm_poly_rhs_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_poly_rhs_var_head_state. constructor.
Qed.

(** Состояние фактического поиска имени после введения [(17,2)]. *)
Definition hm_poly_rhs_lookup_state : state :=
  {| store := store hm_poly_rhs_var_head_state; next_id := 18 |}.

(** Выбранная ветвь переменной достигает произведения поиска и связывания. *)
Lemma hm_poly_rhs_var_to_lookup :
  RS.tree_reaches
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 type_var
      hm_typeof hm_let_rhs_var_target hm_poly_rhs_eigen_state)
    (RS.RProduct
      (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
        hm_identity_lookup_goal hm_poly_rhs_lookup_state)
      hm_let_rhs_lookup_cont).
Proof.
  unfold type_var, hm_let_rhs_var_env, hm_poly_rhs_var_fresh,
    hm_identity_var_body, hm_identity_var_head, hm_poly_rhs_eigen_state
    at 1.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step.
  - eapply RS.Step_back_implies_success; [reflexivity|].
    exact hm_poly_rhs_var_head_unify.
  - unfold hm_identity_var_body, hm_let_rhs_lookup_env,
      hm_poly_rhs_lookup_state, hm_identity_lookup_goal,
      hm_let_rhs_lookup_cont, hm_identity_binding_goal.
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_and|].
    apply RS.Reaches_refl.
Qed.

(** Выбор клаузы переменной корректен в локальном контексте лямбды. *)
Lemma hm_poly_rhs_var_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 type_var
      hm_typeof hm_let_rhs_var_target hm_poly_rhs_eigen_state).
Proof.
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_let_rhs_local_context) (c := hm_var_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact (proj1 hm_poly_rhs_variable_structural).
      * reflexivity.
    + exact hm_let_rhs_var_member.
  - simpl. lia.
Qed.

(** Корректность достигнутого произведения даёт нормализуемость поиска. *)
Lemma hm_poly_rhs_lookup_product_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RProduct
      (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
        hm_identity_lookup_goal hm_poly_rhs_lookup_state)
      hm_let_rhs_lookup_cont).
Proof.
  eapply hm_structural_reaches.
  - exact hm_poly_rhs_var_to_lookup.
  - exact hm_poly_rhs_var_structural.
Qed.

(** Хранилище для фактического нулевого поиска нормализуемо. *)
Lemma hm_poly_rhs_lookup_normalizes :
  store_normalizes (store hm_poly_rhs_lookup_state).
Proof.
  destruct hm_poly_rhs_lookup_product_structural as [n [_ [Left _]]].
  destruct Left as [L _]. destruct L as [[_ [N _]] _]. exact N.
Qed.

(** Состояние после двух кванторов [lookup_zero]. *)
Definition hm_poly_rhs_zero_fresh : state :=
  {| store := store hm_poly_rhs_lookup_state; next_id := 20 |}.

(** Найденное имя равно внутреннему eigen-параметру лямбды. *)
Definition hm_poly_rhs_zero_answer : state :=
  put (17, 2) (EVar (13, 2))
    (put (19, 2) hnil
      (put (18, 2) (EVar (13, 2)) hm_poly_rhs_zero_fresh)).

(** Вычисление поиска в состоянии нулевой клаузы. *)
Ltac hm_poly_rhs_zero_lookup :=
  unfold hm_poly_rhs_zero_fresh, hm_poly_rhs_lookup_state,
    hm_poly_rhs_var_head_state;
  hm_poly_rhs_lookup.

(** Полная унификация головы нулевого поиска в новом фрейме. *)
Lemma hm_poly_rhs_zero_unify :
  unify [(apply_bound_env hm_let_rhs_zero_env hm_identity_zero_head,
          hm_let_rhs_lookup_target)]
    hm_poly_rhs_zero_fresh (Some hm_poly_rhs_zero_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_rhs_lookup_normalizes.
  - unfold hm_let_rhs_zero_env, hm_identity_zero_head,
      hm_let_rhs_lookup_target, args3, hzero, hcons, v0, v1.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_rhs_zero_lookup. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_rhs_zero_lookup. }
      { unfold hcons. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free. hm_poly_rhs_zero_lookup. }
    { constructor. }
    eapply Unify_left_success with (u := EVar (13, 2))
      (s' := hm_poly_rhs_zero_fresh).
    { discriminate. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
    eapply Unify_walk.
    { apply Walk_free. hm_poly_rhs_zero_lookup. }
    { unfold hnil; constructor. }
    eapply Unify_left_success with (u := hnil).
    { discriminate. }
    { unfold hnil. eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { eapply Walk_bound.
      { cbn [put store]. rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    { apply Walk_free. hm_poly_rhs_zero_lookup. }
    eapply Unify_right_success with (u := EVar (13, 2)).
    { exact I. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen. simpl; lia. }
    unfold hm_poly_rhs_zero_answer. constructor.
Qed.

(** Конечный сертификат выбранной клаузы нулевого поиска. *)
Lemma hm_poly_rhs_zero_certificate :
  RuleReductionCertificateFinite.finite_certificate
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 lookup_zero
      hm_lookup hm_let_rhs_lookup_target hm_poly_rhs_lookup_state)
    hm_poly_rhs_zero_answer.
Proof.
  unfold lookup_zero.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  eapply RuleReductionCertificateFinite.Cert_back_answer.
  eapply RS.Step_back_atom_success; [reflexivity|].
  exact hm_poly_rhs_zero_unify.
Qed.

(** Реальный лист поиска выдаёт вычисленное имя в полном локальном контексте. *)
Lemma hm_poly_rhs_lookup_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
      hm_identity_lookup_goal hm_poly_rhs_lookup_state)
    hm_poly_rhs_zero_answer.
Proof.
  apply RuleReductionCertificateFinite.finite_certificate_emits.
  unfold hm_identity_lookup_goal, lookup.
  eapply RuleReductionCertificateConstructors.certificate_atom_member
    with (c := hm_lookup_zero_closure).
  - destruct hm_poly_rhs_lookup_product_structural as [n [_ [[L _] _]]].
    exact L.
  - exact hm_let_rhs_zero_member.
  - change (RuleReductionCertificateFinite.finite_certificate
      (RS.RBackchain hm_let_rhs_local_context closed_environment 2 lookup_zero
        hm_lookup hm_let_rhs_lookup_target hm_poly_rhs_lookup_state)
      hm_poly_rhs_zero_answer).
    exact hm_poly_rhs_zero_certificate.
Qed.

(** Нормализуемость полученного ответа поиска следует из его реальной выдачи. *)
Lemma hm_poly_rhs_zero_normalizes :
  store_normalizes (store hm_poly_rhs_zero_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_rhs_lookup_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    destruct hm_poly_rhs_lookup_product_structural as [n [_ [[L _] _]]].
    simpl. split; [exact L|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** Итог локального связывания отождествляет типы аргумента и результата. *)
Definition hm_poly_rhs_answer : state :=
  put (11, 1) (LVar (12, 1)) hm_poly_rhs_zero_answer.

(** Унификация локального [binding] использует фактический ответ поиска. *)
Lemma hm_poly_rhs_binding_unify :
  unify [(hm_let_rhs_binding_head, hm_let_rhs_binding_target)]
    hm_poly_rhs_zero_answer (Some hm_poly_rhs_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_rhs_zero_normalizes.
  - unfold hm_let_rhs_binding_head, hm_let_rhs_binding_target.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { unfold hm_poly_rhs_zero_answer. cbn [put store].
        apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free. unfold hm_poly_rhs_zero_answer.
      hm_poly_rhs_zero_lookup. }
    { eapply Walk_bound.
      { unfold hm_poly_rhs_zero_answer. hm_poly_rhs_zero_lookup. }
      { apply Walk_free. unfold hm_poly_rhs_zero_answer.
        hm_poly_rhs_zero_lookup. } }
    eapply Unify_left_success with (u := LVar (12, 1))
      (s' := hm_poly_rhs_zero_answer).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free. unfold hm_poly_rhs_zero_answer.
        hm_poly_rhs_zero_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_poly_rhs_answer. constructor.
Qed.

(** Локальный факт лямбды выдаёт итоговое состояние подзапроса. *)
Lemma hm_poly_rhs_binding_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
      hm_identity_binding_goal hm_poly_rhs_zero_answer)
    hm_poly_rhs_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. reflexivity.
  - unfold hm_let_rhs_local_context.
    eapply RuleReductionSyntacticTrace.Emits_step.
    + apply RS.Step_select_cons.
    + eapply RuleReductionSyntacticTrace.Emits_answer.
      apply RS.Step_sum_stop.
      eapply RS.Step_back_atom_success; [reflexivity|].
      exact hm_poly_rhs_binding_unify.
Qed.

(** Справедливое произведение объединяет поиск и локальный [binding]. *)
Lemma hm_poly_rhs_lookup_product_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RProduct
      (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
        hm_identity_lookup_goal hm_poly_rhs_lookup_state)
      hm_let_rhs_lookup_cont)
    hm_poly_rhs_answer.
Proof.
  eapply RuleReductionCertificateFinite.finite_product_emits
    with (mid := hm_poly_rhs_zero_answer).
  - exact hm_poly_rhs_lookup_emits.
  - eapply RuleSearchScheduling.product_fair_ready_of_structural.
    exact hm_poly_rhs_lookup_product_structural.
  - exact hm_poly_rhs_binding_emits.
Qed.

(** Выбранная ветвь переменной выдаёт итоговый ответ. *)
Lemma hm_poly_rhs_var_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 type_var
      hm_typeof hm_let_rhs_var_target hm_poly_rhs_eigen_state)
    hm_poly_rhs_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_poly_rhs_var_to_lookup.
  - exact hm_poly_rhs_lookup_product_emits.
Qed.

(** Достигнутый лист тела identity выдаёт ответ через выбор [type_var]. *)
Lemma hm_poly_rhs_variable_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_eigen_env 2
      hm_let_rhs_variable_goal hm_poly_rhs_eigen_state)
    hm_poly_rhs_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RS.Step_atom. reflexivity.
  - eapply hm_select_member_emits with (c := hm_var_closure).
    + exact hm_let_rhs_var_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact (proj1 hm_poly_rhs_variable_structural).
      * reflexivity.
    + exact hm_poly_rhs_var_emits.
Qed.

(** Фактический подзапрос identity внутри нового [RRuleProduct] выдаёт
    конкретное состояние за конечное число шагов. *)
Theorem hm_poly_rhs_query_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_context hm_let_rule_env 1 hm_let_rule_query
      hm_poly_prepared_state)
    hm_poly_rhs_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RS.Step_atom. exact hm_let_actual_query_instantiated.
  - eapply hm_select_member_emits with (c := hm_lam_closure).
    + exact hm_lam_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * destruct hm_poly_product_structural as [n [_ [[W _] _]]]. exact W.
      * exact hm_let_actual_query_instantiated.
    + eapply hm_reaches_emits.
      * exact hm_poly_rhs_to_variable.
      * exact hm_poly_rhs_variable_emits.
Qed.

(** Ответ подзапроса сохраняет нормализуемость хранилища. *)
Lemma hm_poly_rhs_answer_normalizes :
  store_normalizes (store hm_poly_rhs_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_rhs_query_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    destruct hm_poly_product_structural as [n [_ [[L _] _]]].
    simpl. split; [exact L|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** Нормальная форма типа значения равна [α → α], где [α = (12,1)]. *)
Lemma hm_poly_rhs_answer_normal :
  normal (store hm_poly_rhs_answer) (LVar (6, 1))
    (tarrow (LVar (12, 1)) (LVar (12, 1))).
Proof.
  unfold tarrow.
  eapply Normal_pair.
  - eapply Walk_bound.
    + unfold hm_poly_rhs_answer, hm_poly_rhs_zero_answer.
      hm_poly_rhs_zero_lookup.
    + unfold tarrow. constructor.
  - apply Normal_constant; constructor.
  - eapply Normal_pair; [constructor| |].
    + apply Normal_variable. eapply Walk_bound.
      * unfold hm_poly_rhs_answer. cbn [put store].
        apply StoreImpl.lookup_set_eq.
      * apply Walk_free. unfold hm_poly_rhs_answer, hm_poly_rhs_zero_answer.
        hm_poly_rhs_zero_lookup.
    + apply Normal_variable, Walk_free.
      unfold hm_poly_rhs_answer, hm_poly_rhs_zero_answer.
      hm_poly_rhs_zero_lookup.
Qed.

(** Нормальная форма значения в полученном хранилище — identity. *)
Lemma hm_poly_rhs_norm_value :
  normal_form (store hm_poly_rhs_answer) hm_poly_rhs_answer_normalizes
    (LVar (1, 0)) = hm_identity.
Proof.
  apply normal_iff_normal_form. eapply normal_bound.
  - unfold hm_poly_rhs_answer, hm_poly_rhs_zero_answer.
    hm_poly_rhs_zero_lookup.
  - unfold hm_identity, hlam, hvar, hzero.
    apply unbound_normal_self. intros x H.
    repeat match goal with
      | H : occurs _ (Con _ _) |- _ => inversion H; subst; clear H
    end; match goal with H : occurs _ (Cst _) |- _ => inversion H end.
Qed.

(** Нормальная форма окружения значения — пустой список. *)
Lemma hm_poly_rhs_norm_env :
  normal_form (store hm_poly_rhs_answer) hm_poly_rhs_answer_normalizes
    (LVar (3, 0)) = hnil.
Proof.
  apply normal_iff_normal_form. apply Normal_constant. eapply Walk_bound.
  - unfold hm_poly_rhs_answer, hm_poly_rhs_zero_answer.
    hm_poly_rhs_zero_lookup.
  - unfold hnil. constructor.
Qed.

(** Параметр matcher и остаточная переменная типа свободны. *)
Lemma hm_poly_rhs_norm_free : forall x,
  x = (7, 1) \/ x = (12, 1) ->
  normal_form (store hm_poly_rhs_answer) hm_poly_rhs_answer_normalizes
    (LVar x) = LVar x.
Proof.
  intros x [A|A]; subst x; apply normal_iff_normal_form; apply Normal_variable;
    apply Walk_free; unfold hm_poly_rhs_answer, hm_poly_rhs_zero_answer;
    hm_poly_rhs_zero_lookup.
Qed.

(** Функциональная нормальная форма совпадает с доказанной стрелкой. *)
Lemma hm_poly_rhs_norm_type :
  normal_form (store hm_poly_rhs_answer) hm_poly_rhs_answer_normalizes
    (LVar (6, 1)) = tarrow (LVar (12, 1)) (LVar (12, 1)).
Proof. apply normal_iff_normal_form. exact hm_poly_rhs_answer_normal. Qed.

(** Eigen-имя [let] не изменяется нормализацией. *)
Lemma hm_poly_rhs_norm_eigen :
  normal_form (store hm_poly_rhs_answer) hm_poly_rhs_answer_normalizes
    (EVar (5, 1)) = EVar (5, 1).
Proof. apply normal_iff_normal_form. apply Normal_eigen, Walk_eigen. Qed.

(** Производная именно этого ответа в полном контексте равна схеме
    [∀α. binding(name, α → α)]. *)
Lemma hm_poly_rhs_derive_actual :
  RD.derive_ctx hm_poly_rhs_answer hm_poly_rhs_answer_normalizes
    hm_let_rule_env hm_let_rule_query hm_let_actual_open_premise
    hm_let_actual_open_conclusion [(7, 1)] hm_let_actual_match hm_context =
  hm_let_rhs_derived_scheme.
Proof.
  rewrite hm_derive_ctx_static_context.
  unfold RD.derive_ctx, RD.derive, store_lookup_instance,
    RD.context_free_support.
  cbn [flat_map].
  unfold hm_let_rule_query, hm_let_actual_open_premise,
    hm_let_actual_open_conclusion, hm_let_rhs_derived_scheme,
    hm_let_actual_match, typeof, binding_fact, args3, tarrow, hm_typeof,
    hm_binding, v0, v1, v2, v3, v5.
  cbn [RD.goal_free_norm RD.clause_free_norm RuleSupport.goal_support_by
    RuleSupport.clause_support_by RuleSupport.term_support_by Terms.term_fold
    hm_let_rule_env hm_let_clause_env extend_environment].
  rewrite !hm_poly_rhs_norm_value, !hm_poly_rhs_norm_env,
    !hm_poly_rhs_norm_type, !hm_poly_rhs_norm_eigen.
  rewrite !(hm_poly_rhs_norm_free (7, 1) (or_introl eq_refl)).
  cbn [hm_identity hlam hvar hzero hnil tarrow term_fold
     app Utils.list_minus filter nodup].
  rewrite StoreImpl.lookup_set_eq.
  cbn [filter app nodup RD.sigma_subst_clause RP.norm_clause
    solution_term lift_runtime].
  rewrite StoreImpl.lookup_set_eq.
   cbn [lift_runtime RuleInstantiation.sigma_subst_clause Terms.solution_term].
  unfold normal_substitution. rewrite hm_poly_rhs_norm_type.
  cbn [in_dec variable_eq_dec PeanoNat.Nat.eq_dec lift_runtime tarrow
    RD.close_many RD.close_body RD.closeCen Terms.term_fold
    RD.closeGen option_map RD.fresh_nameD RD.markerN RD.swapRep RD.ms_lift
    RD.peelToOption].
  reflexivity.
Qed.

(** После локального вывода совпадение всех поисков вне ключа тела
    сохраняется через одинаковые обновления обеих конкретных трасс. *)
Lemma hm_poly_rhs_answer_lookup_agrees : forall x,
  x <> (2, 0) ->
  StoreImpl.lookup x (store hm_poly_rhs_answer) =
  StoreImpl.lookup x (store hm_let_rhs_binding_answer).
Proof.
  unfold hm_poly_rhs_answer, hm_let_rhs_binding_answer,
    hm_poly_rhs_zero_answer, hm_let_rhs_zero_answer,
    hm_poly_rhs_zero_fresh, hm_let_rhs_zero_fresh,
    hm_poly_rhs_lookup_state, hm_let_rhs_lookup_state,
    hm_poly_rhs_var_head_state, hm_let_rhs_var_head_state,
    hm_poly_rhs_var_fresh, hm_let_rhs_var_fresh,
    hm_poly_rhs_eigen_state, hm_let_rhs_eigen_state,
    hm_poly_rhs_arrow_state, hm_let_rhs_arrow_state,
    hm_poly_rhs_eq_state, hm_let_rhs_eq_state,
    hm_poly_rhs_head_state, hm_let_rhs_head_state,
    hm_poly_rhs_lam_fresh, hm_let_rhs_lam_fresh.
  cbn [put store].
  repeat apply hm_poly_frame_update.
  intros x H.
  change (StoreImpl.lookup x
    (StoreImpl.set (2, 0) hm_poly_body
      (StoreImpl.set (1, 0) hm_identity (store hm_let_clause_fresh))) =
    StoreImpl.lookup x
    (StoreImpl.set (2, 0) (hvar hzero)
      (StoreImpl.set (1, 0) hm_identity (store hm_let_clause_fresh)))).
  rewrite !(StoreImpl.lookup_set_neq x (2, 0)) by exact H. reflexivity.
Qed.

(** Возобновление правила добавляет найденную схему в локальный контекст
    нового тела и сохраняет конкретный ответ подзапроса. *)
Lemma hm_poly_rhs_resume_actual :
  RS.resume_rule hm_let_actual_rule_cont hm_poly_rhs_answer
    hm_poly_rhs_answer_normalizes =
  RS.RLeaf (hm_let_rhs_derived_closure :: hm_context)
    hm_let_rule_env 1 hm_let_rule_continue hm_poly_rhs_answer.
Proof.
  unfold RS.resume_rule, hm_let_actual_rule_cont.
  cbn [RS.rr_context RS.rr_binders RS.rr_env RS.rr_level RS.rr_query
    RS.rr_open_premise RS.rr_open_conclusion RS.rr_fresh RS.rr_match_store
    RS.rr_continuation].
  rewrite hm_poly_rhs_derive_actual.
  reflexivity.
Qed.

(** Полный локальный контекст продолжения с вычисленной схемой identity. *)
Definition hm_poly_body_context : RF.context :=
  hm_let_rhs_derived_closure :: hm_context.

(** Runtime-цель типизации тела пары после раскрытия лексических имён. *)
Definition hm_poly_body_target : runtime_term :=
  args3 (LVar (2, 0)) (hcons (EVar (5, 1)) (LVar (3, 0))) (LVar (4, 0)).

(** Атом возобновлённого продолжения передаётся выбору программной клаузы. *)
Lemma hm_poly_body_atom_step :
  RS.step
    (RS.RLeaf hm_poly_body_context hm_let_rule_env 1 hm_let_rule_continue
      hm_poly_rhs_answer)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_poly_body_context hm_poly_body_context 1 hm_typeof
        hm_poly_body_target hm_poly_rhs_answer)).
Proof. apply RS.Step_atom. reflexivity. Qed.

(** Окружение четырёх кванторов выбранной клаузы пары. *)
Definition hm_poly_pair_env :
    environment (option (option (option (option Empty_set)))) :=
  extend_environment (LVar (23, 1))
    (extend_environment (LVar (22, 1))
      (extend_environment (LVar (21, 1))
        (extend_environment (LVar (20, 1)) closed_environment))).

(** Голова клаузы пары после открытия её кванторов. *)
Definition hm_poly_pair_head :
    term (option (option (option (option Empty_set)))) :=
  args3 (hpair v3 v2) v1 v0.

(** Тело клаузы пары проверяет результат, затем обе компоненты. *)
Definition hm_poly_pair_body :
    RF.goal (option (option (option (option Empty_set)))) :=
  RF.GExists (RF.GExists
    (RF.GAnd (RF.GEq v2 (tpair v1 v0))
      (RF.GAnd (typeof v5 v3 v1) (typeof v4 v3 v0)))).

(** После четырёх кванторов счётчик равен [24]. *)
Definition hm_poly_pair_fresh : state :=
  {| store := store hm_poly_rhs_answer; next_id := 24 |}.

(** Выбранная обратная цепочка действительно открывает четыре квантора. *)
Lemma hm_poly_pair_open :
  RS.tree_reaches
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_pair
      hm_typeof hm_poly_body_target hm_poly_rhs_answer)
    (RS.RBackchain hm_poly_body_context hm_poly_pair_env 1
      (RF.DImplies hm_poly_pair_body hm_typeof hm_poly_pair_head)
      hm_typeof hm_poly_body_target hm_poly_pair_fresh).
Proof.
  unfold type_pair, hm_poly_pair_env, hm_poly_pair_fresh,
    hm_poly_pair_body, hm_poly_pair_head, hm_poly_rhs_answer,
    hm_poly_rhs_zero_answer, hm_poly_rhs_zero_fresh.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Хранилище после унификации головы пары с фактическим телом [let]. *)
Definition hm_poly_pair_head_state : state :=
  put (23, 1) (LVar (0, 0))
    (put (22, 1) (hcons (EVar (5, 1)) hnil)
      (put (21, 1) (happ (hvar hzero) hbool)
        (put (20, 1) (happ (hvar hzero) hint) hm_poly_pair_fresh))).

(** Вычисление поиска в исходном состоянии продолжения и его обновлениях. *)
Ltac hm_poly_pair_lookup :=
  unfold hm_poly_pair_fresh, hm_poly_rhs_answer, hm_poly_rhs_zero_answer;
  hm_poly_rhs_zero_lookup.

(** Унификация головы пары учитывает исходное хранилище и оба её компонента. *)
Lemma hm_poly_pair_head_unify :
  unify [(apply_bound_env hm_poly_pair_env hm_poly_pair_head, hm_poly_body_target)]
    hm_poly_pair_fresh (Some hm_poly_pair_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_rhs_answer_normalizes.
  - unfold hm_poly_pair_env, hm_poly_pair_head, hm_poly_body_target,
      args3, hpair, v0, v1, v2, v3.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_pair_lookup. }
      { unfold hm_poly_body, hpair. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_pair_lookup. }
    { unfold happ; constructor. }
    eapply Unify_left_success with (u := happ (hvar hzero) hint)
      (s' := hm_poly_pair_fresh).
    { discriminate. }
    { unfold happ, hvar, hzero, hint.
      repeat first [eapply Lower_walk; [constructor|]
                   | eapply Lower_pair_success | constructor]. }
    eapply Unify_walk.
    { apply Walk_free; hm_poly_pair_lookup. }
    { unfold happ; constructor. }
    eapply Unify_left_success with (u := happ (hvar hzero) hbool).
    { discriminate. }
    { unfold happ, hvar, hzero, hbool.
      repeat first [eapply Lower_walk; [constructor|]
                   | eapply Lower_pair_success | constructor]. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_pair_lookup. }
    { unfold hcons; constructor. }
    eapply Unify_left_success with (u := hcons (EVar (5, 1)) hnil).
    { discriminate. }
    { unfold hcons. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; [constructor|]. apply Lower_eigen. simpl; lia. }
      eapply Lower_walk.
      { eapply Walk_bound.
        { hm_poly_pair_lookup. }
        { unfold hnil. constructor. } }
      { unfold hnil. constructor. } }
    eapply Unify_walk.
    { apply Walk_free; hm_poly_pair_lookup. }
    { eapply Walk_bound.
      { hm_poly_pair_lookup. }
      { apply Walk_free; hm_poly_pair_lookup. } }
    eapply Unify_left_success with (u := LVar (0, 0)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free; hm_poly_pair_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_poly_pair_head_state. constructor.
Qed.

(** Выбранная ветвь пары достигает своего тела в вычисленном хранилище. *)
Lemma hm_poly_pair_to_body :
  RS.tree_reaches
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_pair
      hm_typeof hm_poly_body_target hm_poly_rhs_answer)
    (RS.RLeaf hm_poly_body_context hm_poly_pair_env 1 hm_poly_pair_body
      hm_poly_pair_head_state).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_poly_pair_open.
  - eapply RS.Reaches_step.
    + eapply RS.Step_back_implies_success; [reflexivity|].
      exact hm_poly_pair_head_unify.
    + apply RS.Reaches_refl.
Qed.

(** Возобновлённый лист корректен благодаря фактической выдаче подзапроса. *)
Lemma hm_poly_body_leaf_wf :
  RS.leaf_wf hm_poly_body_context hm_let_rule_env 1 hm_let_rule_continue
    hm_poly_rhs_answer.
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_rhs_query_emits) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.rule_product_fair_ready_of_structural
    1 _ _ hm_poly_product_structural u Reach
    hm_poly_rhs_answer next Step hm_poly_rhs_answer_normalizes) as Ready.
  pose proof (proj1 Ready _ (RS.Reaches_refl _)) as W.
  rewrite hm_poly_rhs_resume_actual in W. exact W.
Qed.

(** Замыкание клаузы пары принадлежит статической программе. *)
Definition hm_poly_pair_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := type_pair;
     RF.closure_env := closed_environment |}.

(** Локальный контекст продолжения содержит программную клаузу пары. *)
Lemma hm_poly_pair_member : In hm_poly_pair_closure hm_poly_body_context.
Proof.
  unfold hm_poly_body_context, hm_context, hm_program, hm_poly_pair_closure.
  simpl. auto 12.
Qed.

(** Выбранная ветвь пары структурно корректна на фактическом пути. *)
Lemma hm_poly_pair_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_pair
      hm_typeof hm_poly_body_target hm_poly_rhs_answer).
Proof.
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_poly_body_context) (c := hm_poly_pair_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_body_leaf_wf.
      * reflexivity.
    + exact hm_poly_pair_member.
  - simpl. lia.
Qed.

(** Хранилище после головы пары нормализуемо. *)
Lemma hm_poly_pair_head_normalizes :
  store_normalizes (store hm_poly_pair_head_state).
Proof.
  pose proof (hm_structural_reaches _ _ 1 hm_poly_pair_to_body
    hm_poly_pair_structural) as W.
  destruct W as [[[_ [N _]] _] _]. exact N.
Qed.

(** Состояние после выделения типов двух компонент [(24,1)] и [(25,1)]. *)
Definition hm_poly_pair_eq_fresh : state :=
  {| store := store hm_poly_pair_head_state; next_id := 26 |}.

(** Два независимых пониженных имени создаются последовательно. *)
Definition hm_poly_pair_lower_left : state :=
  put (24, 1) (LVar (26, 0))
    {| store := store hm_poly_pair_eq_fresh; next_id := 27 |}.

(** Второе понижение сохраняет связь, созданную первым. *)
Definition hm_poly_pair_lower_both : state :=
  put (25, 1) (LVar (27, 0))
    {| store := store hm_poly_pair_lower_left; next_id := 28 |}.

(** Результат равенства пары связывает исходный тип с двумя псевдонимами. *)
Definition hm_poly_pair_eq_answer : state :=
  put (0, 0) (tpair (LVar (26, 0)) (LVar (27, 0)))
    hm_poly_pair_lower_both.

(** Вычисление поиска после головы пары и выделения типов. *)
Ltac hm_poly_pair_eq_lookup :=
  unfold hm_poly_pair_eq_fresh, hm_poly_pair_head_state;
  hm_poly_pair_lookup.

(** Понижение обеих компонент пары создаёт разные свежие имена и сохраняет
    первое обновление при создании второго. *)
Lemma hm_poly_pair_lower :
  lower (0, 0) (tpair (LVar (24, 1)) (LVar (25, 1)))
    hm_poly_pair_eq_fresh
    (Some (tpair (LVar (26, 0)) (LVar (27, 0)),
      hm_poly_pair_lower_both)).
Proof.
  unfold tpair. eapply Lower_walk; [constructor|].
  eapply Lower_pair_success.
  { eapply Lower_walk; constructor. }
  eapply Lower_walk; [constructor|].
  eapply Lower_pair_success with (a' := LVar (26, 0))
    (s' := hm_poly_pair_lower_left).
  { eapply Lower_walk.
    { apply Walk_free; hm_poly_pair_eq_lookup. }
    pose proof (Lower_younger (0, 0) (24, 1) hm_poly_pair_eq_fresh
      ltac:(discriminate) ltac:(simpl; lia)) as H.
    cbn [fresh hm_poly_pair_eq_fresh] in H. exact H. }
  eapply Lower_walk.
  { apply Walk_free. unfold hm_poly_pair_lower_left. hm_poly_pair_eq_lookup. }
  pose proof (Lower_younger (0, 0) (25, 1) hm_poly_pair_lower_left
    ltac:(discriminate) ltac:(simpl; lia)) as H.
  cbn [fresh hm_poly_pair_lower_left hm_poly_pair_eq_fresh put] in H. exact H.
Qed.

(** Фактическая унификация результата с типом пары использует оба
    понижения; это ещё не доказывает типы самих компонент. *)
Lemma hm_poly_pair_eq_unify :
  unify [(LVar (23, 1), tpair (LVar (24, 1)) (LVar (25, 1)))]
    hm_poly_pair_eq_fresh (Some hm_poly_pair_eq_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_pair_head_normalizes.
  - eapply Unify_walk.
    + eapply Walk_bound.
      * unfold hm_poly_pair_eq_fresh, hm_poly_pair_head_state. cbn [put store].
        apply StoreImpl.lookup_set_eq.
      * apply Walk_free. hm_poly_pair_eq_lookup.
    + unfold tpair. constructor.
    + eapply Unify_left_success
        with (u := tpair (LVar (26, 0)) (LVar (27, 0)))
             (s' := hm_poly_pair_lower_both).
      * discriminate.
      * exact hm_poly_pair_lower.
      * unfold hm_poly_pair_eq_answer. constructor.
Qed.

(** Окружение обоих типов пары и четырёх параметров программной клаузы. *)
Definition hm_poly_pair_component_env :=
  extend_environment (LVar (25, 1))
    (extend_environment (LVar (24, 1)) hm_poly_pair_env).

(** Цель первой компоненты пары, полученная из тела программной клаузы. *)
Definition hm_poly_pair_first_goal :
    RF.goal (option (option (option (option (option (option Empty_set)))))) :=
  typeof v5 v3 v1.

(** Цель второй компоненты использует то же окружение после ответа первой. *)
Definition hm_poly_pair_second_goal :
    RF.goal (option (option (option (option (option (option Empty_set)))))) :=
  typeof v4 v3 v0.

(** Продолжение произведения сохраняет общий контекст и лексическую среду. *)
Definition hm_poly_pair_second_cont : RS.continuation :=
  {| RS.rcont_context := hm_poly_body_context;
     RS.rcont_binders :=
       option (option (option (option (option (option Empty_set)))));
     RS.rcont_env := hm_poly_pair_component_env;
     RS.rcont_level := 1;
     RS.rcont_goal := hm_poly_pair_second_goal |}.

(** Фактическая клауза пары достигает произведения, в котором первая
    компонента выполняется перед второй на её итоговом хранилище. *)
Lemma hm_poly_pair_to_components :
  RS.tree_reaches
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_pair
      hm_typeof hm_poly_body_target hm_poly_rhs_answer)
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_pair_component_env 1
        hm_poly_pair_first_goal hm_poly_pair_eq_answer)
      hm_poly_pair_second_cont).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_poly_pair_to_body.
  - unfold hm_poly_pair_body, hm_poly_pair_component_env,
      hm_poly_pair_first_goal, hm_poly_pair_second_goal,
      hm_poly_pair_second_cont, hm_poly_pair_eq_fresh.
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_and|].
    eapply RS.Reaches_step.
    + apply RS.Step_product_answer_stop.
      eapply RS.Step_eq_success; [reflexivity|reflexivity|].
      exact hm_poly_pair_eq_unify.
    + cbn [RS.resume].
      eapply RS.Reaches_step; [apply RS.Step_and|].
      apply RS.Reaches_refl.
Qed.

(** Первый и второй типы компонентов сохраняют разные связи в общем
    хранилище перед запуском первой компоненты. *)
Lemma hm_poly_pair_component_links :
  StoreImpl.lookup (24, 1) (store hm_poly_pair_eq_answer) =
    Some (LVar (26, 0)) /\
  StoreImpl.lookup (25, 1) (store hm_poly_pair_eq_answer) =
    Some (LVar (27, 0)) /\
  StoreImpl.lookup (0, 0) (store hm_poly_pair_eq_answer) =
    Some (tpair (LVar (26, 0)) (LVar (27, 0))) /\
  StoreImpl.lookup (26, 0) (store hm_poly_pair_eq_answer) = None /\
  StoreImpl.lookup (27, 0) (store hm_poly_pair_eq_answer) = None.
Proof.
  repeat split;
    unfold hm_poly_pair_eq_answer, hm_poly_pair_lower_both,
      hm_poly_pair_lower_left;
    hm_poly_pair_eq_lookup.
Qed.

(** Лексическая инстанциация первой компоненты сохраняет свежий тип пары. *)
Lemma hm_poly_pair_first_instantiated :
  apply_bound_env hm_poly_pair_component_env (args3 v5 v3 v1) =
  args3 (LVar (20, 1)) (LVar (22, 1)) (LVar (24, 1)).
Proof. reflexivity. Qed.

(** Продолжение второй компоненты получает не исходное хранилище, а
    произвольный ответ первой компоненты, переданный планировщиком. *)
Lemma hm_poly_pair_second_resume : forall s,
  RS.resume hm_poly_pair_second_cont s =
  RS.RLeaf hm_poly_body_context hm_poly_pair_component_env 1
    hm_poly_pair_second_goal s.
Proof. reflexivity. Qed.

(** Runtime-атом первой компоненты направляется к выбору клаузы применения. *)
Definition hm_poly_first_target : runtime_term :=
  args3 (LVar (20, 1)) (LVar (22, 1)) (LVar (24, 1)).

(** Начальный атом первой компоненты раскрывает конкретную лексическую среду. *)
Lemma hm_poly_first_atom_step :
  RS.step
    (RS.RLeaf hm_poly_body_context hm_poly_pair_component_env 1
      hm_poly_pair_first_goal hm_poly_pair_eq_answer)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_poly_body_context hm_poly_body_context 1 hm_typeof
        hm_poly_first_target hm_poly_pair_eq_answer)).
Proof. apply RS.Step_atom. exact hm_poly_pair_first_instantiated. Qed.

(** Четыре имени клаузы первого применения выделяются после псевдонимов пары. *)
Definition hm_poly_app_env :
    environment (option (option (option (option Empty_set)))) :=
  extend_environment (LVar (31, 1))
    (extend_environment (LVar (30, 1))
      (extend_environment (LVar (29, 1))
        (extend_environment (LVar (28, 1)) closed_environment))).

(** Голова клаузы применения в её собственной программной среде. *)
Definition hm_poly_app_head :
    term (option (option (option (option Empty_set)))) :=
  args3 (happ v3 v2) v1 v0.

(** Тело клаузы применения последовательно типизирует функцию и аргумент. *)
Definition hm_poly_app_body :
    RF.goal (option (option (option (option Empty_set)))) :=
  RF.GExists (RF.GAnd (typeof v4 v2 (tarrow v0 v1))
    (typeof v3 v2 v0)).

(** Состояние после открытия кванторов первого применения. *)
Definition hm_poly_app_fresh : state :=
  {| store := store hm_poly_pair_eq_answer; next_id := 32 |}.

(** Выбранная клауза первого применения открывает имена [28]–[31]. *)
Lemma hm_poly_first_app_open :
  RS.tree_reaches
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_app hm_typeof
      hm_poly_first_target hm_poly_pair_eq_answer)
    (RS.RBackchain hm_poly_body_context hm_poly_app_env 1
      (RF.DImplies hm_poly_app_body hm_typeof hm_poly_app_head)
      hm_typeof hm_poly_first_target hm_poly_app_fresh).
Proof.
  unfold type_app, hm_poly_app_env, hm_poly_app_fresh,
    hm_poly_app_body, hm_poly_app_head, hm_poly_pair_eq_answer,
    hm_poly_pair_lower_both.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Состояние головы первого применения сохраняет обе связи типов пары. *)
Definition hm_poly_first_app_head_state : state :=
  put (31, 1) (LVar (26, 0))
    (put (30, 1) (hcons (EVar (5, 1)) hnil)
      (put (29, 1) hint
        (put (28, 1) (hvar hzero) hm_poly_app_fresh))).

(** Нормализуемость хранилища первой компоненты выводится из достигнутого
    произведения, а не предполагается для выбранного ответа. *)
Lemma hm_poly_pair_eq_normalizes :
  store_normalizes (store hm_poly_pair_eq_answer).
Proof.
  pose proof (hm_structural_reaches _ _ 1 hm_poly_pair_to_components
    hm_poly_pair_structural) as W.
  destruct W as [n [_ [[L _] _]]].
  destruct L as [[_ [N _]] _]. exact N.
Qed.

(** Поиск в фактическом хранилище первого применения. *)
Ltac hm_poly_first_app_lookup :=
  unfold hm_poly_app_fresh, hm_poly_pair_eq_answer, hm_poly_pair_lower_both,
    hm_poly_pair_lower_left;
  hm_poly_pair_eq_lookup.

(** Унификация выбранной головы первого применения в общем хранилище пары. *)
Lemma hm_poly_first_app_head_unify :
  unify [(apply_bound_env hm_poly_app_env hm_poly_app_head, hm_poly_first_target)]
    hm_poly_app_fresh (Some hm_poly_first_app_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_pair_eq_normalizes.
  - unfold hm_poly_app_env, hm_poly_app_head, hm_poly_first_target,
      args3, happ, v0, v1, v2, v3.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_first_app_lookup. }
      { unfold happ; constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_first_app_lookup. }
    { unfold hvar; constructor. }
    eapply Unify_left_success with (u := hvar hzero) (s' := hm_poly_app_fresh).
    { discriminate. }
    { unfold hvar, hzero. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success; eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { apply Walk_free; hm_poly_first_app_lookup. }
    { unfold hint; constructor. }
    eapply Unify_left_success with (u := hint).
    { discriminate. }
    { unfold hint. eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_first_app_lookup. }
    { eapply Walk_bound.
      { hm_poly_first_app_lookup. }
      { unfold hcons; constructor. } }
    eapply Unify_left_success with (u := hcons (EVar (5, 1)) hnil).
    { discriminate. }
    { unfold hcons. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
      eapply Lower_walk.
      { unfold hnil; constructor. }
      { unfold hnil; constructor. } }
    eapply Unify_walk.
    { apply Walk_free; hm_poly_first_app_lookup. }
    { eapply Walk_bound.
      { hm_poly_first_app_lookup. }
      { apply Walk_free; hm_poly_first_app_lookup. } }
    eapply Unify_left_success with (u := LVar (26, 0)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free; hm_poly_first_app_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_poly_first_app_head_state. constructor.
Qed.

(** Аргументный тип [(32,1)] выделяется перед проверкой функции. *)
Definition hm_poly_first_app_inner_env :=
  extend_environment (LVar (32, 1)) hm_poly_app_env.

(** Состояние после выделения аргументного типа первого применения. *)
Definition hm_poly_first_app_inner_state : state :=
  {| store := store hm_poly_first_app_head_state; next_id := 33 |}.

(** Цель типизации функции первого применения. *)
Definition hm_poly_first_function_goal :
    RF.goal (option (option (option (option (option Empty_set))))) :=
  typeof v4 v2 (tarrow v0 v1).

(** Цель типизации целочисленного аргумента первого применения. *)
Definition hm_poly_first_argument_goal :
    RF.goal (option (option (option (option (option Empty_set))))) :=
  typeof v3 v2 v0.

(** Второй множитель применения получает именно состояние ответа функции. *)
Definition hm_poly_first_argument_cont : RS.continuation :=
  {| RS.rcont_context := hm_poly_body_context;
     RS.rcont_binders := option (option (option (option (option Empty_set))));
     RS.rcont_env := hm_poly_first_app_inner_env;
     RS.rcont_level := 1;
     RS.rcont_goal := hm_poly_first_argument_goal |}.

(** Выбранная ветвь первого применения достигает произведения типизации
    функции и аргумента в общем хранилище обеих компонент пары. *)
Lemma hm_poly_first_app_to_function :
  RS.tree_reaches
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_app hm_typeof
      hm_poly_first_target hm_poly_pair_eq_answer)
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_first_app_inner_env 1
        hm_poly_first_function_goal hm_poly_first_app_inner_state)
      hm_poly_first_argument_cont).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_poly_first_app_open.
  - eapply RS.Reaches_step.
    + eapply RS.Step_back_implies_success; [reflexivity|].
      exact hm_poly_first_app_head_unify.
    + unfold hm_poly_app_body, hm_poly_first_app_inner_env,
        hm_poly_first_app_inner_state, hm_poly_first_function_goal,
        hm_poly_first_argument_goal, hm_poly_first_argument_cont.
      eapply RS.Reaches_step; [apply RS.Step_exists|].
      eapply RS.Reaches_step; [apply RS.Step_and|].
      apply RS.Reaches_refl.
Qed.

(** Лексический атом функции первого применения запрашивает стрелку от
    аргументного типа к первому типу компоненты пары. *)
Lemma hm_poly_first_function_instantiated :
  apply_bound_env hm_poly_first_app_inner_env
    (args3 v4 v2 (tarrow v0 v1)) =
  args3 (LVar (28, 1)) (LVar (30, 1))
    (tarrow (LVar (32, 1)) (LVar (31, 1))).
Proof. reflexivity. Qed.

(** Структурная корректность произведения компонент следует из фактической
    ветви пары. *)
Lemma hm_poly_components_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_pair_component_env 1
        hm_poly_pair_first_goal hm_poly_pair_eq_answer)
      hm_poly_pair_second_cont).
Proof.
  eapply hm_structural_reaches.
  - exact hm_poly_pair_to_components.
  - exact hm_poly_pair_structural.
Qed.

(** Клауза применения присутствует в контексте с локальной схемой. *)
Definition hm_poly_app_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := type_app;
     RF.closure_env := closed_environment |}.

(** Программная клауза применения доступна в локальном контексте. *)
Lemma hm_poly_app_member : In hm_poly_app_closure hm_poly_body_context.
Proof.
  unfold hm_poly_body_context, hm_context, hm_program, hm_poly_app_closure.
  simpl. auto 12.
Qed.

(** Выбранная ветвь первого применения структурно корректна. *)
Lemma hm_poly_first_app_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_app hm_typeof
      hm_poly_first_target hm_poly_pair_eq_answer).
Proof.
  destruct hm_poly_components_structural as [n [_ [[L _] _]]].
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_poly_body_context) (c := hm_poly_app_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact L.
      * exact hm_poly_pair_first_instantiated.
    + exact hm_poly_app_member.
  - simpl. lia.
Qed.

(** Произведение проверки функции и аргумента достигнуто структурно
    корректной ветвью первого применения. *)
Lemma hm_poly_first_app_product_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_first_app_inner_env 1
        hm_poly_first_function_goal hm_poly_first_app_inner_state)
      hm_poly_first_argument_cont).
Proof.
  eapply hm_structural_reaches.
  - exact hm_poly_first_app_to_function.
  - exact hm_poly_first_app_structural.
Qed.

(** Начальный атом проверки функции содержит стрелочный тип применения. *)
Definition hm_poly_first_function_target : runtime_term :=
  args3 (LVar (28, 1)) (LVar (30, 1))
    (tarrow (LVar (32, 1)) (LVar (31, 1))).

(** Раскрытие трёх кванторов [type_var] для функции первого применения. *)
Definition hm_poly_first_var_env :
    environment (option (option (option Empty_set))) :=
  extend_environment (LVar (35, 1))
    (extend_environment (LVar (34, 1))
      (extend_environment (LVar (33, 1)) closed_environment)).

(** После раскрытия кванторов хранилище функции остаётся неизменным. *)
Definition hm_poly_first_var_fresh : state :=
  {| store := store hm_poly_first_app_inner_state; next_id := 36 |}.

(** Голова переменной связывает тип со стрелкой, в которой результат уже
    разыменован до псевдонима первой компоненты пары. *)
Definition hm_poly_first_var_head_state : state :=
  put (35, 1) (tarrow (LVar (32, 1)) (LVar (26, 0)))
    (put (34, 1) (hcons (EVar (5, 1)) hnil)
      (put (33, 1) hzero hm_poly_first_var_fresh)).

(** Поиск в фактическом состоянии первого применения и расширениях. *)
Ltac hm_poly_first_var_lookup :=
  unfold hm_poly_first_var_fresh, hm_poly_first_app_inner_state,
    hm_poly_first_app_head_state;
  hm_poly_first_app_lookup.

(** Нормализуемость состояния проверки функции следует из достигнутого
    произведения применения. *)
Lemma hm_poly_first_function_normalizes :
  store_normalizes (store hm_poly_first_var_fresh).
Proof.
  destruct hm_poly_first_app_product_structural as [n [_ [[L _] _]]].
  destruct L as [[_ [N _]] _]. exact N.
Qed.

(** Унификация головы [type_var] с фактической целью функции первого
    применения. *)
Lemma hm_poly_first_var_head_unify :
  unify [(apply_bound_env hm_poly_first_var_env hm_identity_var_head,
          hm_poly_first_function_target)]
    hm_poly_first_var_fresh (Some hm_poly_first_var_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_first_function_normalizes.
  - unfold hm_poly_first_var_env, hm_identity_var_head,
      hm_poly_first_function_target, args3, hvar, v0, v1, v2.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_first_var_lookup. }
      { unfold hvar; constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free; hm_poly_first_var_lookup. }
    { unfold hzero; constructor. }
    eapply Unify_left_success with (u := hzero)
      (s' := hm_poly_first_var_fresh).
    { discriminate. }
    { unfold hzero; eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_first_var_lookup. }
    { eapply Walk_bound.
      { hm_poly_first_var_lookup. }
      { unfold hcons; constructor. } }
    eapply Unify_left_success with (u := hcons (EVar (5, 1)) hnil).
    { discriminate. }
    { unfold hcons. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
      eapply Lower_walk; unfold hnil; constructor. }
    eapply Unify_walk.
    { apply Walk_free; hm_poly_first_var_lookup. }
    { unfold tarrow; constructor. }
    eapply Unify_left_success
      with (u := tarrow (LVar (32, 1)) (LVar (26, 0))).
    { discriminate. }
    { unfold tarrow. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk.
        { apply Walk_free; hm_poly_first_var_lookup. }
        apply Lower_variable; [discriminate|simpl; lia]. }
      eapply Lower_walk.
      { eapply Walk_bound.
        { hm_poly_first_var_lookup. }
        { apply Walk_free; hm_poly_first_var_lookup. } }
      apply Lower_variable; [discriminate|simpl; lia]. }
    unfold hm_poly_first_var_head_state. constructor.
Qed.

(** Локальный контекст продолжения содержит программную клаузу переменной. *)
Lemma hm_poly_var_member : In hm_var_closure hm_poly_body_context.
Proof.
  unfold hm_poly_body_context, hm_context, hm_program, hm_var_closure.
  simpl. auto 12.
Qed.

(** Выбранная цепочка переменной функции корректна для фактического листа. *)
Lemma hm_poly_first_var_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_var hm_typeof
      hm_poly_first_function_target hm_poly_first_app_inner_state).
Proof.
  destruct hm_poly_first_app_product_structural as [n [_ [[L _] _]]].
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_poly_body_context) (c := hm_var_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact L.
      * exact hm_poly_first_function_instantiated.
    + exact hm_poly_var_member.
  - simpl. lia.
Qed.

(** Окружение поиска имени содержит свежее имя [(36,1)]. *)
Definition hm_poly_first_lookup_env :=
  extend_environment (LVar (36, 1)) hm_poly_first_var_env.

(** Хранилище при начале поиска имени первой функции. *)
Definition hm_poly_first_lookup_state : state :=
  {| store := store hm_poly_first_var_head_state; next_id := 37 |}.

(** После поиска имени проверяется его полиморфное связывание. *)
Definition hm_poly_first_lookup_cont : RS.continuation :=
  {| RS.rcont_context := hm_poly_body_context;
     RS.rcont_binders := option (option (option (option Empty_set)));
     RS.rcont_env := hm_poly_first_lookup_env;
     RS.rcont_level := 1;
     RS.rcont_goal := hm_identity_binding_goal |}.

(** Выбранная ветвь переменной достигает произведения поиска и связывания. *)
Lemma hm_poly_first_var_to_lookup :
  RS.tree_reaches
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_var hm_typeof
      hm_poly_first_function_target hm_poly_first_app_inner_state)
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_first_lookup_env 1
        hm_identity_lookup_goal hm_poly_first_lookup_state)
      hm_poly_first_lookup_cont).
Proof.
  unfold type_var, hm_poly_first_var_env, hm_poly_first_var_fresh,
    hm_identity_var_body, hm_identity_var_head, hm_poly_first_app_inner_state
    at 1.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step.
  - eapply RS.Step_back_implies_success; [reflexivity|].
    exact hm_poly_first_var_head_unify.
  - unfold hm_identity_var_body, hm_poly_first_lookup_env,
      hm_poly_first_lookup_state, hm_identity_lookup_goal,
      hm_poly_first_lookup_cont, hm_identity_binding_goal.
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_and|].
    apply RS.Reaches_refl.
Qed.

(** Достигнутое произведение поиска и связывания структурно корректно. *)
Lemma hm_poly_first_lookup_product_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_first_lookup_env 1
        hm_identity_lookup_goal hm_poly_first_lookup_state)
      hm_poly_first_lookup_cont).
Proof.
  eapply hm_structural_reaches.
  - exact hm_poly_first_var_to_lookup.
  - exact hm_poly_first_var_structural.
Qed.

(** Хранилище начала поиска имени нормализуемо на достигнутом пути. *)
Lemma hm_poly_first_lookup_normalizes :
  store_normalizes (store hm_poly_first_lookup_state).
Proof.
  destruct hm_poly_first_lookup_product_structural as [n [_ [[L _] _]]].
  destruct L as [[_ [N _]] _]. exact N.
Qed.

(** Атом поиска нулевого индекса в фактическом окружении первого применения. *)
Definition hm_poly_first_lookup_target : runtime_term :=
  args3 (LVar (33, 1)) (LVar (34, 1)) (LVar (36, 1)).

(** Два программных имени выбранной нулевой клаузы поиска. *)
Definition hm_poly_first_zero_env :
    environment (option (option Empty_set)) :=
  extend_environment (LVar (38, 1))
    (extend_environment (LVar (37, 1)) closed_environment).

(** Состояние после открытия кванторов нулевого поиска. *)
Definition hm_poly_first_zero_fresh : state :=
  {| store := store hm_poly_first_lookup_state; next_id := 39 |}.

(** Вычисленный результат поиска внешнего eigen-имени [let]. *)
Definition hm_poly_first_zero_answer : state :=
  put (36, 1) (EVar (5, 1))
    (put (38, 1) hnil
      (put (37, 1) (EVar (5, 1)) hm_poly_first_zero_fresh)).

(** Вычисление конкретного поиска поверх обновлений переменной. *)
Ltac hm_poly_first_zero_lookup :=
  unfold hm_poly_first_zero_fresh, hm_poly_first_lookup_state,
    hm_poly_first_var_head_state;
  hm_poly_first_var_lookup.

(** Нулевой поиск унифицирует имя первого применения с eigen-именем [let]. *)
Lemma hm_poly_first_zero_unify :
  unify [(apply_bound_env hm_poly_first_zero_env hm_identity_zero_head,
          hm_poly_first_lookup_target)]
    hm_poly_first_zero_fresh (Some hm_poly_first_zero_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_first_lookup_normalizes.
  - unfold hm_poly_first_zero_env, hm_identity_zero_head,
      hm_poly_first_lookup_target, args3, hzero, hcons, v0, v1.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_first_zero_lookup. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_first_zero_lookup. }
      { unfold hcons. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free. hm_poly_first_zero_lookup. }
    { constructor. }
    eapply Unify_left_success with (u := EVar (5, 1))
      (s' := hm_poly_first_zero_fresh).
    { discriminate. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
    eapply Unify_walk.
    { apply Walk_free. hm_poly_first_zero_lookup. }
    { unfold hnil; constructor. }
    eapply Unify_left_success with (u := hnil).
    { discriminate. }
    { unfold hnil. eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { eapply Walk_bound.
      { cbn [put store]. rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    { apply Walk_free. hm_poly_first_zero_lookup. }
    eapply Unify_right_success with (u := EVar (5, 1)).
    { exact I. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
    unfold hm_poly_first_zero_answer. constructor.
Qed.

(** Выбранная нулевая клауза имеет конечный сертификат в реальном состоянии. *)
Lemma hm_poly_first_zero_certificate :
  RuleReductionCertificateFinite.finite_certificate
    (RS.RBackchain hm_poly_body_context closed_environment 1 lookup_zero
      hm_lookup hm_poly_first_lookup_target hm_poly_first_lookup_state)
    hm_poly_first_zero_answer.
Proof.
  unfold lookup_zero.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  eapply RuleReductionCertificateFinite.Cert_back_answer.
  eapply RS.Step_back_atom_success; [reflexivity|].
  exact hm_poly_first_zero_unify.
Qed.

(** Полный контекст продолжения содержит нулевую клаузу поиска. *)
Lemma hm_poly_lookup_zero_member :
  In hm_lookup_zero_closure hm_poly_body_context.
Proof.
  unfold hm_poly_body_context, hm_context, hm_program, hm_lookup_zero_closure.
  simpl. auto 12.
Qed.

(** Фактический лист поиска первой функции выдаёт eigen-имя [let]. *)
Lemma hm_poly_first_lookup_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_first_lookup_env 1
      hm_identity_lookup_goal hm_poly_first_lookup_state)
    hm_poly_first_zero_answer.
Proof.
  apply RuleReductionCertificateFinite.finite_certificate_emits.
  unfold hm_identity_lookup_goal, lookup.
  eapply RuleReductionCertificateConstructors.certificate_atom_member
    with (c := hm_lookup_zero_closure).
  - destruct hm_poly_first_lookup_product_structural as [n [_ [[L _] _]]].
    exact L.
  - exact hm_poly_lookup_zero_member.
  - change (RuleReductionCertificateFinite.finite_certificate
      (RS.RBackchain hm_poly_body_context closed_environment 1 lookup_zero
        hm_lookup hm_poly_first_lookup_target hm_poly_first_lookup_state)
      hm_poly_first_zero_answer).
    exact hm_poly_first_zero_certificate.
Qed.

(** Хранилище фактического ответа поиска нормализуемо. *)
Lemma hm_poly_first_zero_normalizes :
  store_normalizes (store hm_poly_first_zero_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_first_lookup_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    destruct hm_poly_first_lookup_product_structural as [n [_ [[L _] _]]].
    simpl. split; [exact L|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** Первое раскрытие производной схемы выделяет [(39,1)]. *)
Definition hm_poly_first_scheme_fresh : state :=
  {| store := store hm_poly_first_zero_answer; next_id := 40 |}.

(** Результат применения схемы связывает её экземпляр с аргументом и
    аргумент с первым псевдонимом результата пары. *)
Definition hm_poly_first_scheme_answer : state :=
  put (32, 1) (LVar (26, 0))
    (put (39, 1) (LVar (32, 1)) hm_poly_first_scheme_fresh).

(** Поиск поверх фактического ответа нулевой клаузы. *)
Ltac hm_poly_first_scheme_lookup :=
  unfold hm_poly_first_scheme_fresh, hm_poly_first_zero_answer;
  hm_poly_first_zero_lookup.

(** Реальная унификация производной полиморфной схемы со стрелочным типом
    первой функции. *)
Lemma hm_poly_first_scheme_unify :
  unify [(Con (EVar (5, 1)) (tarrow (LVar (39, 1)) (LVar (39, 1))),
          Con (LVar (36, 1)) (LVar (35, 1)))]
    hm_poly_first_scheme_fresh (Some hm_poly_first_scheme_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_first_zero_normalizes.
  - eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { unfold hm_poly_first_scheme_fresh, hm_poly_first_zero_answer.
        cbn [put store]. apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk.
    { unfold tarrow; constructor. }
    { eapply Walk_bound.
      { hm_poly_first_scheme_lookup. }
      { unfold tarrow; constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_first_scheme_lookup. }
    { apply Walk_free; hm_poly_first_scheme_lookup. }
    eapply Unify_left_success with (u := LVar (32, 1))
      (s' := hm_poly_first_scheme_fresh).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free; hm_poly_first_scheme_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    eapply Unify_walk.
    { eapply Walk_bound.
      { cbn [put store]; apply StoreImpl.lookup_set_eq. }
      { apply Walk_free; hm_poly_first_scheme_lookup. } }
    { apply Walk_free; hm_poly_first_scheme_lookup. }
    eapply Unify_left_success with (u := LVar (26, 0)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free; hm_poly_first_scheme_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_poly_first_scheme_answer. constructor.
Qed.

(** Фактическая производная схема раскрывает квантор и выдаёт проверенный
    экземпляр для функции первого применения. *)
Lemma hm_poly_first_scheme_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_poly_body_context hm_let_rule_env 1
      hm_let_rhs_derived_scheme hm_binding
      (Con (LVar (36, 1)) (LVar (35, 1))) hm_poly_first_zero_answer)
    hm_poly_first_scheme_answer.
Proof.
  unfold hm_let_rhs_derived_scheme.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RS.Step_back_forall.
  - eapply RuleReductionSyntacticTrace.Emits_answer.
    eapply RS.Step_back_atom_success; [reflexivity|].
    exact hm_poly_first_scheme_unify.
Qed.

(** Продолжение связывания корректно после реального ответа поиска. *)
Lemma hm_poly_first_binding_leaf_wf :
  RS.leaf_wf hm_poly_body_context hm_poly_first_lookup_env 1
    hm_identity_binding_goal hm_poly_first_zero_answer.
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_first_lookup_emits) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.product_fair_ready_of_structural
    1 _ _ hm_poly_first_lookup_product_structural u Reach
    hm_poly_first_zero_answer next Step) as Ready.
  pose proof (proj1 Ready _ (RS.Reaches_refl _)) as W.
  exact W.
Qed.

(** Первый элемент контекста является вычисленной схемой и выдаёт её
    конкретный экземпляр после поиска имени. *)
Lemma hm_poly_first_binding_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_first_lookup_env 1
      hm_identity_binding_goal hm_poly_first_zero_answer)
    hm_poly_first_scheme_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. reflexivity.
  - eapply hm_select_member_emits with (c := hm_let_rhs_derived_closure).
    + unfold hm_poly_body_context. simpl. auto.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_first_binding_leaf_wf.
      * reflexivity.
    + exact hm_poly_first_scheme_backchain_emits.
Qed.

(** Произведение поиска имени и инстанцирования схемы выдаёт ответ. *)
Lemma hm_poly_first_lookup_product_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_first_lookup_env 1
        hm_identity_lookup_goal hm_poly_first_lookup_state)
      hm_poly_first_lookup_cont)
    hm_poly_first_scheme_answer.
Proof.
  eapply RuleReductionCertificateFinite.finite_product_emits
    with (mid := hm_poly_first_zero_answer).
  - exact hm_poly_first_lookup_emits.
  - eapply RuleSearchScheduling.product_fair_ready_of_structural.
    exact hm_poly_first_lookup_product_structural.
  - exact hm_poly_first_binding_emits.
Qed.

(** Выбранная цепочка [type_var] для функции выдаёт экземпляр схемы. *)
Lemma hm_poly_first_var_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_var hm_typeof
      hm_poly_first_function_target hm_poly_first_app_inner_state)
    hm_poly_first_scheme_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_poly_first_var_to_lookup.
  - exact hm_poly_first_lookup_product_emits.
Qed.

(** Фактический лист функции первого применения выдаёт конечный ответ. *)
Theorem hm_poly_first_function_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_first_app_inner_env 1
      hm_poly_first_function_goal hm_poly_first_app_inner_state)
    hm_poly_first_scheme_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. exact hm_poly_first_function_instantiated.
  - eapply hm_select_member_emits with (c := hm_var_closure).
    + exact hm_poly_var_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * destruct hm_poly_first_app_product_structural as [n [_ [[L _] _]]].
        exact L.
      * exact hm_poly_first_function_instantiated.
    + exact hm_poly_first_var_emits.
Qed.

(** Состояние после раскрытия квантора программной клаузы [type_int]. *)
Definition hm_poly_first_int_fresh : state :=
  {| store := store hm_poly_first_scheme_answer; next_id := 41 |}.

(** Ответ первой компоненты фиксирует первый тип пары как целочисленный. *)
Definition hm_poly_first_int_answer : state :=
  put (26, 0) tint
    (put (40, 1) (hcons (EVar (5, 1)) hnil) hm_poly_first_int_fresh).

(** Сохранение нормализуемости фактического ответа функции. *)
Lemma hm_poly_first_scheme_normalizes :
  store_normalizes (store hm_poly_first_scheme_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_first_function_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    destruct hm_poly_first_app_product_structural as [n [_ [[L _] _]]].
    simpl. split; [exact L|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** Вычисление поиска после применения первого экземпляра схемы. *)
Ltac hm_poly_first_int_lookup :=
  unfold hm_poly_first_int_fresh, hm_poly_first_scheme_answer;
  hm_poly_first_scheme_lookup.

(** Унификация программной головы [type_int] с фактической целью аргумента. *)
Lemma hm_poly_first_int_unify :
  unify [(args3 hint (LVar (40, 1)) tint,
          args3 (LVar (29, 1)) (LVar (30, 1)) (LVar (32, 1)))]
    hm_poly_first_int_fresh (Some hm_poly_first_int_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_first_scheme_normalizes.
  - unfold args3.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { unfold hint; constructor. }
    { eapply Walk_bound.
      { hm_poly_first_int_lookup. }
      { unfold hint; constructor. } }
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_first_int_lookup. }
    { eapply Walk_bound.
      { hm_poly_first_int_lookup. }
      { unfold hcons; constructor. } }
    eapply Unify_left_success with (u := hcons (EVar (5, 1)) hnil)
      (s' := hm_poly_first_int_fresh).
    { discriminate. }
    { unfold hcons. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
      eapply Lower_walk; unfold hnil; constructor. }
    eapply Unify_walk.
    { unfold tint; constructor. }
    { eapply Walk_bound.
      { hm_poly_first_int_lookup. }
      { apply Walk_free; hm_poly_first_int_lookup. } }
    eapply Unify_right_success with (u := tint).
    { exact I. }
    { unfold tint; eapply Lower_walk; constructor. }
    unfold hm_poly_first_int_answer. constructor.
Qed.

(** Замыкание программной клаузы целочисленной константы. *)
Definition hm_poly_int_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := type_int;
     RF.closure_env := closed_environment |}.

(** Клауза [type_int] принадлежит фактическому контексту применения. *)
Lemma hm_poly_int_member : In hm_poly_int_closure hm_poly_body_context.
Proof.
  unfold hm_poly_body_context, hm_context, hm_program, hm_poly_int_closure.
  simpl. auto 12.
Qed.

(** Выбранная цепочка константы выдаёт конкретное состояние первой ветви. *)
Lemma hm_poly_first_int_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_int hm_typeof
      (args3 (LVar (29, 1)) (LVar (30, 1)) (LVar (32, 1)))
      hm_poly_first_scheme_answer)
    hm_poly_first_int_answer.
Proof.
  unfold type_int.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RS.Step_back_forall.
  - eapply RuleReductionSyntacticTrace.Emits_answer.
    eapply RS.Step_back_atom_success; [reflexivity|].
    exact hm_poly_first_int_unify.
Qed.

(** После фактического ответа функции лист аргумента структурно корректен. *)
Lemma hm_poly_first_argument_wf :
  RS.leaf_wf hm_poly_body_context hm_poly_first_app_inner_env 1
    hm_poly_first_argument_goal hm_poly_first_scheme_answer.
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_first_function_emits) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.product_fair_ready_of_structural
    1 _ _ hm_poly_first_app_product_structural u Reach
    hm_poly_first_scheme_answer next Step) as Ready.
  pose proof (proj1 Ready _ (RS.Reaches_refl _)) as W.
  exact W.
Qed.

(** Фактический аргумент [int] выдаёт тип первой компоненты пары. *)
Lemma hm_poly_first_argument_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_first_app_inner_env 1
      hm_poly_first_argument_goal hm_poly_first_scheme_answer)
    hm_poly_first_int_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. reflexivity.
  - eapply hm_select_member_emits with (c := hm_poly_int_closure).
    + exact hm_poly_int_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_first_argument_wf.
      * reflexivity.
    + exact hm_poly_first_int_backchain_emits.
Qed.

(** Справедливое произведение функции и аргумента выдаёт состояние [id int]. *)
Lemma hm_poly_first_app_product_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_first_app_inner_env 1
        hm_poly_first_function_goal hm_poly_first_app_inner_state)
      hm_poly_first_argument_cont)
    hm_poly_first_int_answer.
Proof.
  eapply RuleReductionCertificateFinite.finite_product_emits
    with (mid := hm_poly_first_scheme_answer).
  - exact hm_poly_first_function_emits.
  - eapply RuleSearchScheduling.product_fair_ready_of_structural.
    exact hm_poly_first_app_product_structural.
  - exact hm_poly_first_argument_emits.
Qed.

(** Выбранная цепочка первого применения выдаёт целочисленный ответ. *)
Lemma hm_poly_first_app_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_app hm_typeof
      hm_poly_first_target hm_poly_pair_eq_answer)
    hm_poly_first_int_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_poly_first_app_to_function.
  - exact hm_poly_first_app_product_emits.
Qed.

(** Первая компонента настоящей пары [id int] выдаёт конечный ответ. *)
Theorem hm_poly_first_component_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_pair_component_env 1
      hm_poly_pair_first_goal hm_poly_pair_eq_answer)
    hm_poly_first_int_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - exact hm_poly_first_atom_step.
  - eapply hm_select_member_emits with (c := hm_poly_app_closure).
    + exact hm_poly_app_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * destruct hm_poly_components_structural as [n [_ [[L _] _]]]. exact L.
      * exact hm_poly_pair_first_instantiated.
    + exact hm_poly_first_app_backchain_emits.
Qed.

(** В ответе первой компоненты [int] сохранён, а переменная второй компоненты
    ещё свободна: вторая ветвь начинает с этого же хранилища. *)
Lemma hm_poly_first_answer_pair_links :
  StoreImpl.lookup (26, 0) (store hm_poly_first_int_answer) = Some tint /\
  StoreImpl.lookup (27, 0) (store hm_poly_first_int_answer) = None.
Proof.
  split.
  - unfold hm_poly_first_int_answer. cbn [put store].
    apply StoreImpl.lookup_set_eq.
  - unfold hm_poly_first_int_answer. hm_poly_first_int_lookup.
Qed.

(** Вторая компонента получает именно проверенный ответ первой компоненты. *)
Lemma hm_poly_second_leaf_wf :
  RS.leaf_wf hm_poly_body_context hm_poly_pair_component_env 1
    hm_poly_pair_second_goal hm_poly_first_int_answer.
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_first_component_emits) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.product_fair_ready_of_structural
    1 _ _ hm_poly_components_structural u Reach
    hm_poly_first_int_answer next Step) as Ready.
  pose proof (proj1 Ready _ (RS.Reaches_refl _)) as W.
  exact W.
Qed.

(** Runtime-атом второй компоненты использует вторую переменную типа пары. *)
Definition hm_poly_second_target : runtime_term :=
  args3 (LVar (21, 1)) (LVar (22, 1)) (LVar (25, 1)).

(** Реальный лист второй компоненты направляется к программному выбору
    без отката состояния, полученного первой компонентой. *)
Lemma hm_poly_second_atom_step :
  RS.step
    (RS.RLeaf hm_poly_body_context hm_poly_pair_component_env 1
      hm_poly_pair_second_goal hm_poly_first_int_answer)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_poly_body_context hm_poly_body_context 1 hm_typeof
        hm_poly_second_target hm_poly_first_int_answer)).
Proof. apply RS.Step_atom. reflexivity. Qed.

(** После первой компоненты новое применение выделяет имена [41]–[44]. *)
Definition hm_poly_second_app_env :
    environment (option (option (option (option Empty_set)))) :=
  extend_environment (LVar (44, 1))
    (extend_environment (LVar (43, 1))
      (extend_environment (LVar (42, 1))
        (extend_environment (LVar (41, 1)) closed_environment))).

(** Открытие второй клаузы сохраняет ответ [id int] и увеличивает счётчик. *)
Definition hm_poly_second_app_fresh : state :=
  {| store := store hm_poly_first_int_answer; next_id := 45 |}.

(** Выбранная цепочка второго применения действительно выделяет новые имена
    в состоянии, уже содержащем ограничение первого применения. *)
Lemma hm_poly_second_app_open :
  RS.tree_reaches
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_app hm_typeof
      hm_poly_second_target hm_poly_first_int_answer)
    (RS.RBackchain hm_poly_body_context hm_poly_second_app_env 1
      (RF.DImplies hm_poly_app_body hm_typeof hm_poly_app_head)
      hm_typeof hm_poly_second_target hm_poly_second_app_fresh).
Proof.
  unfold type_app, hm_poly_second_app_env, hm_poly_second_app_fresh,
    hm_poly_app_body, hm_poly_app_head, hm_poly_first_int_answer,
    hm_poly_first_int_fresh.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Нормализуемость фактического ответа первой компоненты. *)
Lemma hm_poly_first_int_normalizes :
  store_normalizes (store hm_poly_first_int_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_first_component_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    destruct hm_poly_components_structural as [n [_ [[L _] _]]].
    simpl. split; [exact L|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** Результат унификации головы второго применения сохраняет общий фрейм. *)
Definition hm_poly_second_app_head_state : state :=
  put (44, 1) (LVar (27, 0))
    (put (43, 1) (hcons (EVar (5, 1)) hnil)
      (put (42, 1) hbool
        (put (41, 1) (hvar hzero) hm_poly_second_app_fresh))).

(** Поиск во втором применении проходит через хранилище первого ответа. *)
Ltac hm_poly_second_app_lookup :=
  unfold hm_poly_second_app_fresh, hm_poly_first_int_answer;
  hm_poly_first_int_lookup.

(** Унификация головы второго применения учитывает вычисленный [int] и
    свободный тип второй компоненты [(27,0)]. *)
Lemma hm_poly_second_app_head_unify :
  unify [(apply_bound_env hm_poly_second_app_env hm_poly_app_head,
          hm_poly_second_target)]
    hm_poly_second_app_fresh (Some hm_poly_second_app_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_first_int_normalizes.
  - unfold hm_poly_second_app_env, hm_poly_app_head, hm_poly_second_target,
      args3, happ, v0, v1, v2, v3.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_second_app_lookup. }
      { unfold happ; constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_second_app_lookup. }
    { unfold hvar; constructor. }
    eapply Unify_left_success with (u := hvar hzero)
      (s' := hm_poly_second_app_fresh).
    { discriminate. }
    { unfold hvar, hzero. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success; eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { apply Walk_free; hm_poly_second_app_lookup. }
    { unfold hbool; constructor. }
    eapply Unify_left_success with (u := hbool).
    { discriminate. }
    { unfold hbool. eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_second_app_lookup. }
    { eapply Walk_bound.
      { hm_poly_second_app_lookup. }
      { unfold hcons; constructor. } }
    eapply Unify_left_success with (u := hcons (EVar (5, 1)) hnil).
    { discriminate. }
    { unfold hcons. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
      eapply Lower_walk; unfold hnil; constructor. }
    eapply Unify_walk.
    { apply Walk_free; hm_poly_second_app_lookup. }
    { eapply Walk_bound.
      { hm_poly_second_app_lookup. }
      { apply Walk_free; hm_poly_second_app_lookup. } }
    eapply Unify_left_success with (u := LVar (27, 0)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free; hm_poly_second_app_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_poly_second_app_head_state. constructor.
Qed.

(** Аргументный тип второго применения выделяется после имён его клаузы. *)
Definition hm_poly_second_app_inner_env :=
  extend_environment (LVar (45, 1)) hm_poly_second_app_env.

(** Состояние после выделения аргументного типа второго применения. *)
Definition hm_poly_second_app_inner_state : state :=
  {| store := store hm_poly_second_app_head_state; next_id := 46 |}.

(** Второй аргумент проверяется только после ответа его функции. *)
Definition hm_poly_second_argument_cont : RS.continuation :=
  {| RS.rcont_context := hm_poly_body_context;
     RS.rcont_binders := option (option (option (option (option Empty_set))));
     RS.rcont_env := hm_poly_second_app_inner_env;
     RS.rcont_level := 1;
     RS.rcont_goal := hm_poly_first_argument_goal |}.

(** Выбранная ветвь [id bool] достигает произведения функции и аргумента
    с сохранённым ответом первой компоненты. *)
Lemma hm_poly_second_app_to_function :
  RS.tree_reaches
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_app hm_typeof
      hm_poly_second_target hm_poly_first_int_answer)
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_second_app_inner_env 1
        hm_poly_first_function_goal hm_poly_second_app_inner_state)
      hm_poly_second_argument_cont).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_poly_second_app_open.
  - eapply RS.Reaches_step.
    + eapply RS.Step_back_implies_success; [reflexivity|].
      exact hm_poly_second_app_head_unify.
    + unfold hm_poly_app_body, hm_poly_second_app_inner_env,
        hm_poly_second_app_inner_state, hm_poly_first_function_goal,
        hm_poly_first_argument_goal, hm_poly_second_argument_cont.
      eapply RS.Reaches_step; [apply RS.Step_exists|].
      eapply RS.Reaches_step; [apply RS.Step_and|].
      apply RS.Reaches_refl.
Qed.

(** Выбранная ветвь второго применения корректна относительно настоящего
    ответа первой компоненты. *)
Lemma hm_poly_second_app_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_app hm_typeof
      hm_poly_second_target hm_poly_first_int_answer).
Proof.
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_poly_body_context) (c := hm_poly_app_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_second_leaf_wf.
      * reflexivity.
    + exact hm_poly_app_member.
  - simpl. lia.
Qed.

(** Произведение второго применения сохраняет структурную корректность. *)
Lemma hm_poly_second_app_product_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_second_app_inner_env 1
        hm_poly_first_function_goal hm_poly_second_app_inner_state)
      hm_poly_second_argument_cont).
Proof.
  eapply hm_structural_reaches.
  - exact hm_poly_second_app_to_function.
  - exact hm_poly_second_app_structural.
Qed.

(** Runtime-тип функции второго применения содержит независимый тип
    аргумента и вторую компоненту пары. *)
Definition hm_poly_second_function_target : runtime_term :=
  args3 (LVar (41, 1)) (LVar (43, 1))
    (tarrow (LVar (45, 1)) (LVar (44, 1))).

(** Кванторы [type_var] второго применения выделяют имена [46]–[48]. *)
Definition hm_poly_second_var_env :
    environment (option (option (option Empty_set))) :=
  extend_environment (LVar (48, 1))
    (extend_environment (LVar (47, 1))
      (extend_environment (LVar (46, 1)) closed_environment)).

(** Состояние перед унификацией переменной второго применения. *)
Definition hm_poly_second_var_fresh : state :=
  {| store := store hm_poly_second_app_inner_state; next_id := 49 |}.

(** Результат головы переменной раскрывает вторую переменную результата. *)
Definition hm_poly_second_var_head_state : state :=
  put (48, 1) (tarrow (LVar (45, 1)) (LVar (27, 0)))
    (put (47, 1) (hcons (EVar (5, 1)) hnil)
      (put (46, 1) hzero hm_poly_second_var_fresh)).

(** Поиск по всем фактическим обновлениям до второй переменной. *)
Ltac hm_poly_second_var_lookup :=
  unfold hm_poly_second_var_fresh, hm_poly_second_app_inner_state,
    hm_poly_second_app_head_state;
  hm_poly_second_app_lookup.

(** Нормализуемость хранилища перед унификацией второй переменной. *)
Lemma hm_poly_second_function_normalizes :
  store_normalizes (store hm_poly_second_var_fresh).
Proof.
  destruct hm_poly_second_app_product_structural as [n [_ [[L _] _]]].
  destruct L as [[_ [N _]] _]. exact N.
Qed.

(** Унификация [type_var] второй функции выполняется после ответа первой
    компоненты и сохраняет её целочисленное ограничение. *)
Lemma hm_poly_second_var_head_unify :
  unify [(apply_bound_env hm_poly_second_var_env hm_identity_var_head,
          hm_poly_second_function_target)]
    hm_poly_second_var_fresh (Some hm_poly_second_var_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_second_function_normalizes.
  - unfold hm_poly_second_var_env, hm_identity_var_head,
      hm_poly_second_function_target, args3, hvar, v0, v1, v2.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_second_var_lookup. }
      { unfold hvar; constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free; hm_poly_second_var_lookup. }
    { unfold hzero; constructor. }
    eapply Unify_left_success with (u := hzero)
      (s' := hm_poly_second_var_fresh).
    { discriminate. }
    { unfold hzero; eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_second_var_lookup. }
    { eapply Walk_bound.
      { hm_poly_second_var_lookup. }
      { unfold hcons; constructor. } }
    eapply Unify_left_success with (u := hcons (EVar (5, 1)) hnil).
    { discriminate. }
    { unfold hcons. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
      eapply Lower_walk; unfold hnil; constructor. }
    eapply Unify_walk.
    { apply Walk_free; hm_poly_second_var_lookup. }
    { unfold tarrow; constructor. }
    eapply Unify_left_success
      with (u := tarrow (LVar (45, 1)) (LVar (27, 0))).
    { discriminate. }
    { unfold tarrow. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk.
        { apply Walk_free; hm_poly_second_var_lookup. }
        apply Lower_variable; [discriminate|simpl; lia]. }
      eapply Lower_walk.
      { eapply Walk_bound.
        { hm_poly_second_var_lookup. }
        { apply Walk_free; hm_poly_second_var_lookup. } }
      apply Lower_variable; [discriminate|simpl; lia]. }
    unfold hm_poly_second_var_head_state. constructor.
Qed.

(** Выбор [type_var] для второй функции корректен в её реальном листе. *)
Lemma hm_poly_second_var_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_var hm_typeof
      hm_poly_second_function_target hm_poly_second_app_inner_state).
Proof.
  destruct hm_poly_second_app_product_structural as [n [_ [[L _] _]]].
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_poly_body_context) (c := hm_var_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact L.
      * reflexivity.
    + exact hm_poly_var_member.
  - simpl. lia.
Qed.

(** Поиск имени второго применения использует свежее имя [(49,1)]. *)
Definition hm_poly_second_lookup_env :=
  extend_environment (LVar (49, 1)) hm_poly_second_var_env.

(** Состояние начала поиска второго применения. *)
Definition hm_poly_second_lookup_state : state :=
  {| store := store hm_poly_second_var_head_state; next_id := 50 |}.

(** После второго поиска проверяется то же лексическое замыкание схемы. *)
Definition hm_poly_second_lookup_cont : RS.continuation :=
  {| RS.rcont_context := hm_poly_body_context;
     RS.rcont_binders := option (option (option (option Empty_set)));
     RS.rcont_env := hm_poly_second_lookup_env;
     RS.rcont_level := 1;
     RS.rcont_goal := hm_identity_binding_goal |}.

(** Выбранная переменная второго применения достигает произведения поиска
    и применения схемы. *)
Lemma hm_poly_second_var_to_lookup :
  RS.tree_reaches
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_var hm_typeof
      hm_poly_second_function_target hm_poly_second_app_inner_state)
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_second_lookup_env 1
        hm_identity_lookup_goal hm_poly_second_lookup_state)
      hm_poly_second_lookup_cont).
Proof.
  unfold type_var, hm_poly_second_var_env, hm_poly_second_var_fresh,
    hm_identity_var_body, hm_identity_var_head, hm_poly_second_app_inner_state
    at 1.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step.
  - eapply RS.Step_back_implies_success; [reflexivity|].
    exact hm_poly_second_var_head_unify.
  - unfold hm_identity_var_body, hm_poly_second_lookup_env,
      hm_poly_second_lookup_state, hm_identity_lookup_goal,
      hm_poly_second_lookup_cont, hm_identity_binding_goal.
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_and|].
    apply RS.Reaches_refl.
Qed.

(** Достигнутое произведение второго поиска структурно корректно. *)
Lemma hm_poly_second_lookup_product_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RProduct
      (RS.RLeaf hm_poly_body_context hm_poly_second_lookup_env 1
        hm_identity_lookup_goal hm_poly_second_lookup_state)
      hm_poly_second_lookup_cont).
Proof.
  eapply hm_structural_reaches.
  - exact hm_poly_second_var_to_lookup.
  - exact hm_poly_second_var_structural.
Qed.

(** Хранилище начала второго поиска нормализуемо. *)
Lemma hm_poly_second_lookup_normalizes :
  store_normalizes (store hm_poly_second_lookup_state).
Proof.
  destruct hm_poly_second_lookup_product_structural as [n [_ [[L _] _]]].
  destruct L as [[_ [N _]] _]. exact N.
Qed.

(** Аргументы фактического второго поиска нулевого индекса. *)
Definition hm_poly_second_lookup_target : runtime_term :=
  args3 (LVar (46, 1)) (LVar (47, 1)) (LVar (49, 1)).

(** Два свежих имени клаузы поиска второго применения. *)
Definition hm_poly_second_zero_env :
    environment (option (option Empty_set)) :=
  extend_environment (LVar (51, 1))
    (extend_environment (LVar (50, 1)) closed_environment).

(** Состояние после двух кванторов второго поиска. *)
Definition hm_poly_second_zero_fresh : state :=
  {| store := store hm_poly_second_lookup_state; next_id := 52 |}.

(** Результат второго поиска находит то же eigen-имя [let]. *)
Definition hm_poly_second_zero_answer : state :=
  put (49, 1) (EVar (5, 1))
    (put (51, 1) hnil
      (put (50, 1) (EVar (5, 1)) hm_poly_second_zero_fresh)).

(** Вычисление поиска поверх фактического состояния второй переменной. *)
Ltac hm_poly_second_zero_lookup :=
  unfold hm_poly_second_zero_fresh, hm_poly_second_lookup_state,
    hm_poly_second_var_head_state;
  hm_poly_second_var_lookup.

(** Полная унификация нулевого поиска во второй ветви. *)
Lemma hm_poly_second_zero_unify :
  unify [(apply_bound_env hm_poly_second_zero_env hm_identity_zero_head,
          hm_poly_second_lookup_target)]
    hm_poly_second_zero_fresh (Some hm_poly_second_zero_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_second_lookup_normalizes.
  - unfold hm_poly_second_zero_env, hm_identity_zero_head,
      hm_poly_second_lookup_target, args3, hzero, hcons, v0, v1.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_second_zero_lookup. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_poly_second_zero_lookup. }
      { unfold hcons. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free. hm_poly_second_zero_lookup. }
    { constructor. }
    eapply Unify_left_success with (u := EVar (5, 1))
      (s' := hm_poly_second_zero_fresh).
    { discriminate. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
    eapply Unify_walk.
    { apply Walk_free. hm_poly_second_zero_lookup. }
    { unfold hnil; constructor. }
    eapply Unify_left_success with (u := hnil).
    { discriminate. }
    { unfold hnil. eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { eapply Walk_bound.
      { cbn [put store]. rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    { apply Walk_free. hm_poly_second_zero_lookup. }
    eapply Unify_right_success with (u := EVar (5, 1)).
    { exact I. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
    unfold hm_poly_second_zero_answer. constructor.
Qed.

(** Конечный сертификат выбранной нулевой клаузы второго поиска. *)
Lemma hm_poly_second_zero_certificate :
  RuleReductionCertificateFinite.finite_certificate
    (RS.RBackchain hm_poly_body_context closed_environment 1 lookup_zero
      hm_lookup hm_poly_second_lookup_target hm_poly_second_lookup_state)
    hm_poly_second_zero_answer.
Proof.
  unfold lookup_zero.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  eapply RuleReductionCertificateFinite.Cert_back_answer.
  eapply RS.Step_back_atom_success; [reflexivity|].
  exact hm_poly_second_zero_unify.
Qed.

(** Фактический второй поиск выдаёт eigen-имя в общем хранилище. *)
Lemma hm_poly_second_lookup_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_second_lookup_env 1
      hm_identity_lookup_goal hm_poly_second_lookup_state)
    hm_poly_second_zero_answer.
Proof.
  apply RuleReductionCertificateFinite.finite_certificate_emits.
  unfold hm_identity_lookup_goal, lookup.
  eapply RuleReductionCertificateConstructors.certificate_atom_member
    with (c := hm_lookup_zero_closure).
  - destruct hm_poly_second_lookup_product_structural as [n [_ [[L _] _]]].
    exact L.
  - exact hm_poly_lookup_zero_member.
  - change (RuleReductionCertificateFinite.finite_certificate
      (RS.RBackchain hm_poly_body_context closed_environment 1 lookup_zero
        hm_lookup hm_poly_second_lookup_target hm_poly_second_lookup_state)
      hm_poly_second_zero_answer).
    exact hm_poly_second_zero_certificate.
Qed.

(** Нормализуемость ответа второго поиска следует из его фактической выдачи. *)
Lemma hm_poly_second_zero_normalizes :
  store_normalizes (store hm_poly_second_zero_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_second_lookup_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    destruct hm_poly_second_lookup_product_structural as [n [_ [[L _] _]]].
    simpl. split; [exact L|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** Второе раскрытие схемы выделяет новое имя [(52,1)], отличное от [(39,1)]. *)
Definition hm_poly_second_scheme_fresh : state :=
  {| store := store hm_poly_second_zero_answer; next_id := 53 |}.

(** Результат второго инстанцирования связывает новый тип с [(27,0)]. *)
Definition hm_poly_second_scheme_answer : state :=
  put (45, 1) (LVar (27, 0))
    (put (52, 1) (LVar (45, 1)) hm_poly_second_scheme_fresh).

(** Вычисление поиска после ответа второго нулевого поиска. *)
Ltac hm_poly_second_scheme_lookup :=
  unfold hm_poly_second_scheme_fresh, hm_poly_second_zero_answer;
  hm_poly_second_zero_lookup.

(** Реальная унификация свежего экземпляра той же схемы со второй функцией. *)
Lemma hm_poly_second_scheme_unify :
  unify [(Con (EVar (5, 1)) (tarrow (LVar (52, 1)) (LVar (52, 1))),
          Con (LVar (49, 1)) (LVar (48, 1)))]
    hm_poly_second_scheme_fresh (Some hm_poly_second_scheme_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_second_zero_normalizes.
  - eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { unfold hm_poly_second_scheme_fresh, hm_poly_second_zero_answer.
        cbn [put store]. apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk.
    { unfold tarrow; constructor. }
    { eapply Walk_bound.
      { hm_poly_second_scheme_lookup. }
      { unfold tarrow; constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_second_scheme_lookup. }
    { apply Walk_free; hm_poly_second_scheme_lookup. }
    eapply Unify_left_success with (u := LVar (45, 1))
      (s' := hm_poly_second_scheme_fresh).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free; hm_poly_second_scheme_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    eapply Unify_walk.
    { eapply Walk_bound.
      { cbn [put store]; apply StoreImpl.lookup_set_eq. }
      { apply Walk_free; hm_poly_second_scheme_lookup. } }
    { apply Walk_free; hm_poly_second_scheme_lookup. }
    eapply Unify_left_success with (u := LVar (27, 0)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free; hm_poly_second_scheme_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_poly_second_scheme_answer. constructor.
Qed.

(** Та же локальная схема раскрывает второй квантор и выдаёт новый экземпляр. *)
Lemma hm_poly_second_scheme_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_poly_body_context hm_let_rule_env 1
      hm_let_rhs_derived_scheme hm_binding
      (Con (LVar (49, 1)) (LVar (48, 1))) hm_poly_second_zero_answer)
    hm_poly_second_scheme_answer.
Proof.
  unfold hm_let_rhs_derived_scheme.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RS.Step_back_forall.
  - eapply RuleReductionSyntacticTrace.Emits_answer.
    eapply RS.Step_back_atom_success; [reflexivity|].
    exact hm_poly_second_scheme_unify.
Qed.

(** Лист связывания корректен после фактического ответа второго поиска. *)
Lemma hm_poly_second_binding_leaf_wf :
  RS.leaf_wf hm_poly_body_context hm_poly_second_lookup_env 1
    hm_identity_binding_goal hm_poly_second_zero_answer.
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_second_lookup_emits) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.product_fair_ready_of_structural
    1 _ _ hm_poly_second_lookup_product_structural u Reach
    hm_poly_second_zero_answer next Step) as Ready.
  pose proof (proj1 Ready _ (RS.Reaches_refl _)) as W. exact W.
Qed.

(** Локальная схема выдаёт второй экземпляр из фактического листа. *)
Lemma hm_poly_second_binding_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_second_lookup_env 1
      hm_identity_binding_goal hm_poly_second_zero_answer)
    hm_poly_second_scheme_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. reflexivity.
  - eapply hm_select_member_emits with (c := hm_let_rhs_derived_closure).
    + unfold hm_poly_body_context. simpl. auto.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_second_binding_leaf_wf.
      * reflexivity.
    + exact hm_poly_second_scheme_backchain_emits.
Qed.

(** Реальная ветвь переменной второй функции выдаёт новый экземпляр схемы. *)
Lemma hm_poly_second_var_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_var hm_typeof
      hm_poly_second_function_target hm_poly_second_app_inner_state)
    hm_poly_second_scheme_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_poly_second_var_to_lookup.
  - eapply RuleReductionCertificateFinite.finite_product_emits
      with (mid := hm_poly_second_zero_answer).
    + exact hm_poly_second_lookup_emits.
    + eapply RuleSearchScheduling.product_fair_ready_of_structural.
      exact hm_poly_second_lookup_product_structural.
    + exact hm_poly_second_binding_emits.
Qed.

(** Фактический лист функции второго применения выдаёт конечный ответ. *)
Theorem hm_poly_second_function_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_second_app_inner_env 1
      hm_poly_first_function_goal hm_poly_second_app_inner_state)
    hm_poly_second_scheme_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. reflexivity.
  - eapply hm_select_member_emits with (c := hm_var_closure).
    + exact hm_poly_var_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * destruct hm_poly_second_app_product_structural as [n [_ [[L _] _]]].
        exact L.
      * reflexivity.
    + exact hm_poly_second_var_emits.
Qed.

(** Состояние после раскрытия программной клаузы булевой константы. *)
Definition hm_poly_second_bool_fresh : state :=
  {| store := store hm_poly_second_scheme_answer; next_id := 54 |}.

(** Итоговое состояние связывает второй тип пары с [bool]. *)
Definition hm_poly_second_bool_answer : state :=
  put (27, 0) tbool
    (put (53, 1) (hcons (EVar (5, 1)) hnil) hm_poly_second_bool_fresh).

(** Нормализуемость фактического ответа второй функции. *)
Lemma hm_poly_second_scheme_normalizes :
  store_normalizes (store hm_poly_second_scheme_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_second_function_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    destruct hm_poly_second_app_product_structural as [n [_ [[L _] _]]].
    simpl. split; [exact L|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** Вычисление поиска в состоянии булевого аргумента. *)
Ltac hm_poly_second_bool_lookup :=
  unfold hm_poly_second_bool_fresh, hm_poly_second_scheme_answer;
  hm_poly_second_scheme_lookup.

(** Фактическая унификация программной клаузы булевой константы. *)
Lemma hm_poly_second_bool_unify :
  unify [(args3 hbool (LVar (53, 1)) tbool,
          args3 (LVar (42, 1)) (LVar (43, 1)) (LVar (45, 1)))]
    hm_poly_second_bool_fresh (Some hm_poly_second_bool_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_poly_second_scheme_normalizes.
  - unfold args3.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { unfold hbool; constructor. }
    { eapply Walk_bound.
      { hm_poly_second_bool_lookup. }
      { unfold hbool; constructor. } }
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_poly_second_bool_lookup. }
    { eapply Walk_bound.
      { hm_poly_second_bool_lookup. }
      { unfold hcons; constructor. } }
    eapply Unify_left_success with (u := hcons (EVar (5, 1)) hnil)
      (s' := hm_poly_second_bool_fresh).
    { discriminate. }
    { unfold hcons. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; constructor. }
      eapply Lower_walk; [constructor|].
      eapply Lower_pair_success.
      { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
      eapply Lower_walk; unfold hnil; constructor. }
    eapply Unify_walk.
    { unfold tbool; constructor. }
    { eapply Walk_bound.
      { hm_poly_second_bool_lookup. }
      { apply Walk_free; hm_poly_second_bool_lookup. } }
    eapply Unify_right_success with (u := tbool).
    { exact I. }
    { unfold tbool; eapply Lower_walk; constructor. }
    unfold hm_poly_second_bool_answer. constructor.
Qed.

(** Замыкание программной клаузы булевой константы. *)
Definition hm_poly_bool_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := type_bool;
     RF.closure_env := closed_environment |}.

(** Клауза булевой константы принадлежит контексту продолжения. *)
Lemma hm_poly_bool_member : In hm_poly_bool_closure hm_poly_body_context.
Proof.
  unfold hm_poly_body_context, hm_context, hm_program, hm_poly_bool_closure.
  simpl. auto 12.
Qed.

(** Выбранная цепочка булевой константы выдаёт состояние второй ветви. *)
Lemma hm_poly_second_bool_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_bool hm_typeof
      (args3 (LVar (42, 1)) (LVar (43, 1)) (LVar (45, 1)))
      hm_poly_second_scheme_answer)
    hm_poly_second_bool_answer.
Proof.
  unfold type_bool.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RS.Step_back_forall.
  - eapply RuleReductionSyntacticTrace.Emits_answer.
    eapply RS.Step_back_atom_success; [reflexivity|].
    exact hm_poly_second_bool_unify.
Qed.

(** Булев аргумент корректен после фактического ответа второй функции. *)
Lemma hm_poly_second_argument_wf :
  RS.leaf_wf hm_poly_body_context hm_poly_second_app_inner_env 1
    hm_poly_first_argument_goal hm_poly_second_scheme_answer.
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_poly_second_function_emits) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.product_fair_ready_of_structural
    1 _ _ hm_poly_second_app_product_structural u Reach
    hm_poly_second_scheme_answer next Step) as Ready.
  pose proof (proj1 Ready _ (RS.Reaches_refl _)) as W. exact W.
Qed.

(** Фактический булев аргумент выдаёт состояние с типом второй компоненты. *)
Lemma hm_poly_second_argument_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_second_app_inner_env 1
      hm_poly_first_argument_goal hm_poly_second_scheme_answer)
    hm_poly_second_bool_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. reflexivity.
  - eapply hm_select_member_emits with (c := hm_poly_bool_closure).
    + exact hm_poly_bool_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_second_argument_wf.
      * reflexivity.
    + exact hm_poly_second_bool_backchain_emits.
Qed.

(** Выбранная цепочка второго применения выдаёт булев ответ. *)
Lemma hm_poly_second_app_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_app hm_typeof
      hm_poly_second_target hm_poly_first_int_answer)
    hm_poly_second_bool_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_poly_second_app_to_function.
  - eapply RuleReductionCertificateFinite.finite_product_emits
      with (mid := hm_poly_second_scheme_answer).
    + exact hm_poly_second_function_emits.
    + eapply RuleSearchScheduling.product_fair_ready_of_structural.
      exact hm_poly_second_app_product_structural.
    + exact hm_poly_second_argument_emits.
Qed.

(** Вторая компонента [id bool] выдаёт ответ после исполнения первой. *)
Theorem hm_poly_second_component_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_poly_body_context hm_poly_pair_component_env 1
      hm_poly_pair_second_goal hm_poly_first_int_answer)
    hm_poly_second_bool_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - exact hm_poly_second_atom_step.
  - eapply hm_select_member_emits with (c := hm_poly_app_closure).
    + exact hm_poly_app_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_second_leaf_wf.
      * reflexivity.
    + exact hm_poly_second_app_backchain_emits.
Qed.

(** Выбранная клауза пары соединяет оба ответа через общее хранилище. *)
Lemma hm_poly_pair_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_poly_body_context closed_environment 1 type_pair hm_typeof
      hm_poly_body_target hm_poly_rhs_answer)
    hm_poly_second_bool_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_poly_pair_to_components.
  - eapply RuleReductionCertificateFinite.finite_product_emits
      with (mid := hm_poly_first_int_answer).
    + exact hm_poly_first_component_emits.
    + eapply RuleSearchScheduling.product_fair_ready_of_structural.
      exact hm_poly_components_structural.
    + exact hm_poly_second_component_emits.
Qed.

(** Фактическое продолжение правила выдаёт ответ обеих компонент пары. *)
Theorem hm_poly_body_resume_emits :
  RuleReductionSyntacticTrace.emits
    (RS.resume_rule hm_let_actual_rule_cont hm_poly_rhs_answer
      hm_poly_rhs_answer_normalizes)
    hm_poly_second_bool_answer.
Proof.
  rewrite hm_poly_rhs_resume_actual.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - exact hm_poly_body_atom_step.
  - eapply hm_select_member_emits with (c := hm_poly_pair_closure).
    + exact hm_poly_pair_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_body_leaf_wf.
      * reflexivity.
    + exact hm_poly_pair_backchain_emits.
Qed.

(** Произведение правила соединяет настоящий ответ identity с ответом тела. *)
Theorem hm_poly_product_emits :
  RuleReductionSyntacticTrace.emits hm_poly_product hm_poly_second_bool_answer.
Proof.
  unfold hm_poly_product.
  eapply RuleReductionCertificateFinite.finite_rule_product_emits
    with (mid := hm_poly_rhs_answer)
         (bound := 1) (S := hm_poly_rhs_answer_normalizes).
  - exact hm_poly_rhs_query_emits.
  - exact hm_poly_product_structural.
  - exact hm_poly_body_resume_emits.
Qed.

(** Выбранная корневая клауза [let] выдаёт общее итоговое хранилище. *)
Lemma hm_poly_let_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_poly_target hm_identity_initial)
    hm_poly_second_bool_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_poly_backchain_to_product.
  - exact hm_poly_product_emits.
Qed.

(** Исходный запрос полиморфной пары выдаёт фактический конечный ответ. *)
Theorem hm_poly_query_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_context closed_environment 0 hm_poly_query hm_identity_initial)
    hm_poly_second_bool_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - exact hm_poly_atom_step.
  - eapply hm_select_member_emits with (c := hm_let_closure).
    + exact hm_let_closure_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_poly_leaf_wf.
      * reflexivity.
    + exact hm_poly_let_backchain_emits.
Qed.

(** Итоговое хранилище сохраняет первый тип и связывает второй с [bool]. *)
Lemma hm_poly_answer_components :
  StoreImpl.lookup (26, 0) (store hm_poly_second_bool_answer) = Some tint /\
  StoreImpl.lookup (27, 0) (store hm_poly_second_bool_answer) = Some tbool.
Proof.
  split.
  - unfold hm_poly_second_bool_answer. hm_poly_second_bool_lookup.
  - unfold hm_poly_second_bool_answer. cbn [put store].
    apply StoreImpl.lookup_set_eq.
Qed.

(** В итоговом хранилище сохранены оба разных экземпляра схемы: первый
    [(39,1)] связан с аргументом первой ветви, второй [(52,1)] — второй. *)
Lemma hm_poly_answer_distinct_instances :
  StoreImpl.lookup (39, 1) (store hm_poly_second_bool_answer) =
    Some (LVar (32, 1)) /\
  StoreImpl.lookup (52, 1) (store hm_poly_second_bool_answer) =
    Some (LVar (45, 1)) /\
  (39, 1) <> (52, 1).
Proof.
  repeat split; try discriminate;
    unfold hm_poly_second_bool_answer; hm_poly_second_bool_lookup.
Qed.

(** Исходный тип результата нормализуется к паре [int × bool]. *)
Lemma hm_poly_answer_normal :
  normal (store hm_poly_second_bool_answer) (LVar (0, 0)) (tpair tint tbool).
Proof.
  unfold tpair.
  eapply Normal_pair.
  - eapply Walk_bound.
    + unfold hm_poly_second_bool_answer. hm_poly_second_bool_lookup.
    + unfold tpair. constructor.
  - apply Normal_constant; constructor.
  - eapply Normal_pair; [constructor| |].
    + apply Normal_constant. eapply Walk_bound.
      * exact (proj1 hm_poly_answer_components).
      * unfold tint. constructor.
    + apply Normal_constant. eapply Walk_bound.
      * exact (proj2 hm_poly_answer_components).
      * unfold tbool. constructor.
Qed.

(** Существует поток исходного запроса с конкретным ответом типа
    [int × bool]; завершение оставшегося поиска не требуется. *)
Theorem hm_poly_query_stream_answer :
  exists tr,
    RS.executes
      (RS.RRunning
        (RS.RLeaf hm_context closed_environment 0 hm_poly_query
          hm_identity_initial)) tr /\
    in_stream (RS.RAnswer hm_poly_second_bool_answer) tr /\
    normal (store hm_poly_second_bool_answer) (LVar (0, 0)) (tpair tint tbool).
Proof.
  destruct (RuleSearchScheduling.structural_execution_exists
    (RS.RLeaf hm_context closed_environment 0 hm_poly_query
      hm_identity_initial) 1) as [tr Exec].
  - simpl. split; [exact hm_poly_leaf_wf|simpl; lia].
  - exists tr. split; [exact Exec|]. split.
    + eapply RuleReductionSyntacticStreamBridge.emits_in_stream.
      * exact hm_poly_query_emits.
      * exact Exec.
    + exact hm_poly_answer_normal.
Qed.




Print Assumptions hm_poly_atom_step.
Print Assumptions hm_poly_open_let.
Print Assumptions hm_poly_head_unify.
Print Assumptions hm_poly_backchain_to_prepare.
Print Assumptions hm_poly_norm_body.
Print Assumptions hm_poly_backchain_to_product.
Print Assumptions hm_poly_prepared_lookup_agrees.
Print Assumptions hm_poly_frame_update.
Print Assumptions hm_poly_walk_frame.
Print Assumptions hm_poly_rhs_head_unify.
Print Assumptions hm_poly_rhs_backchain_to_lam_body.
Print Assumptions hm_poly_rhs_arrow_unify.
Print Assumptions hm_poly_rhs_to_variable.
Print Assumptions hm_poly_rhs_var_head_unify.
Print Assumptions hm_poly_rhs_var_to_lookup.
Print Assumptions hm_poly_rhs_zero_unify.
Print Assumptions hm_poly_rhs_lookup_emits.
Print Assumptions hm_poly_rhs_binding_unify.
Print Assumptions hm_poly_rhs_query_emits.
Print Assumptions hm_poly_rhs_answer_normal.
Print Assumptions hm_poly_rhs_derive_actual.
Print Assumptions hm_poly_rhs_answer_lookup_agrees.
Print Assumptions hm_poly_rhs_resume_actual.
Print Assumptions hm_poly_body_atom_step.
Print Assumptions hm_poly_pair_open.
Print Assumptions hm_poly_pair_head_unify.
Print Assumptions hm_poly_pair_to_body.
Print Assumptions hm_poly_pair_lower.
Print Assumptions hm_poly_pair_eq_unify.
Print Assumptions hm_poly_pair_to_components.
Print Assumptions hm_poly_pair_component_links.
Print Assumptions hm_poly_pair_second_resume.
Print Assumptions hm_poly_first_app_open.
Print Assumptions hm_poly_first_app_head_unify.
Print Assumptions hm_poly_first_app_to_function.
Print Assumptions hm_poly_first_var_head_unify.
Print Assumptions hm_poly_first_var_to_lookup.
Print Assumptions hm_poly_first_zero_unify.
Print Assumptions hm_poly_first_lookup_emits.
Print Assumptions hm_poly_first_scheme_unify.
Print Assumptions hm_poly_first_scheme_backchain_emits.
Print Assumptions hm_poly_first_function_emits.
Print Assumptions hm_poly_first_int_unify.
Print Assumptions hm_poly_first_component_emits.
Print Assumptions hm_poly_first_answer_pair_links.
Print Assumptions hm_poly_second_leaf_wf.
Print Assumptions hm_poly_second_app_open.
Print Assumptions hm_poly_second_app_head_unify.
Print Assumptions hm_poly_second_app_to_function.
Print Assumptions hm_poly_second_var_head_unify.
Print Assumptions hm_poly_second_var_to_lookup.
Print Assumptions hm_poly_second_zero_unify.
Print Assumptions hm_poly_second_lookup_emits.
Print Assumptions hm_poly_second_scheme_backchain_emits.
Print Assumptions hm_poly_second_function_emits.
Print Assumptions hm_poly_second_bool_unify.
Print Assumptions hm_poly_second_component_emits.
Print Assumptions hm_poly_body_resume_emits.
Print Assumptions hm_poly_query_emits.
Print Assumptions hm_poly_answer_components.
Print Assumptions hm_poly_answer_distinct_instances.
Print Assumptions hm_poly_answer_normal.
Print Assumptions hm_poly_query_stream_answer.
