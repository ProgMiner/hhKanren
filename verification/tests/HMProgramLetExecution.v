From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification Pure.PureFormulas
  Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.Search.RuleSearch HM.Program.HMProgram
  tests.HMProgramIdentity.
Require TermBinders.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RP := RulePreparation.
Module RI := RuleInstantiation.
Module MS := RuleMatchingSyntax.
Module RD := RulePreparationDerive.

(** * Начальная ветвь исполнения [let id = λx.x in id]

    Проверяются точные состояния конкретного поиска, а не эквивалентность
    системы типов. Выбор клаузы в локальной обратной цепочке сам по себе
    не является свидетельством ответа исходного запроса. *)

(** Закрытое выражение с нерекурсивным связыванием тождества. *)
Definition hm_let_identity : runtime_term :=
  hlet hm_identity (hvar hzero).

(** Начальный запрос использует заранее выделенную переменную типа [(0,0)]. *)
Definition hm_let_identity_query : RF.goal Empty_set :=
  hm_query hm_let_identity (LVar (0, 0)).

(** Runtime-аргументы атома начального запроса. *)
Definition hm_let_identity_target : runtime_term :=
  args3 hm_let_identity hnil (LVar (0, 0)).

(** Первый шаг действительно передаёт запрос полному программному контексту. *)
Lemma hm_let_identity_atom_step :
  RS.step
    (RS.RLeaf hm_context closed_environment 0 hm_let_identity_query
      hm_identity_initial)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_context hm_context 0 hm_typeof hm_let_identity_target
        hm_identity_initial)).
Proof. apply RS.Step_atom. reflexivity. Qed.

(** Окружение после четырёх универсальных кванторов клаузы [type_let]:
    новые имена вводятся в порядке значения, тела, окружения и типа. *)
Definition hm_let_clause_env :
    environment (option (option (option (option Empty_set)))) :=
  extend_environment (LVar (4, 0))
    (extend_environment (LVar (3, 0))
      (extend_environment (LVar (2, 0))
        (extend_environment (LVar (1, 0)) closed_environment))).

(** Четыре новых программных имени увеличивают счётчик с одного до пяти. *)
Definition hm_let_clause_fresh : state :=
  {| store := StoreImpl.empty; next_id := 5 |}.

(** Голова раскрытой клаузы [let]. *)
Definition hm_let_clause_head :
    term (option (option (option (option Empty_set)))) :=
  args3 (hlet v3 v2) v1 v0.

(** Тело раскрытой клаузы с локальным eigen-именем и [GRule]. *)
Definition hm_let_clause_body :
    RF.goal (option (option (option (option Empty_set)))) :=
  RF.GForall (RF.GExists
    (RF.GRule (typeof v5 v3 v0) 1
      (typeof v6 v4 v0) (binding_fact v2 v0)
      (typeof v4 (hcons v1 v3) v2))).

(** В выбранной обратной цепочке четыре фактических шага открывают
    кванторы клаузы с указанным окружением. *)
Lemma hm_let_open_clause :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_let_identity_target hm_identity_initial)
    (RS.RBackchain hm_context hm_let_clause_env 0
      (RF.DImplies hm_let_clause_body hm_typeof hm_let_clause_head)
      hm_typeof hm_let_identity_target hm_let_clause_fresh).
Proof.
  unfold type_let, hm_let_clause_env, hm_let_clause_fresh,
    hm_let_clause_body, hm_let_clause_head, hm_identity_initial.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Результат унификации головы с исходным запросом: значение, тело и
    окружение связываются с конкретным выражением, а тип — с [(0,0)]. *)
Definition hm_let_clause_head_state : state :=
  put (4, 0) (LVar (0, 0))
    (put (3, 0) hnil
      (put (2, 0) (hvar hzero) (put (1, 0) hm_identity hm_let_clause_fresh))).

(** Полная унификация раскрытой головы с исходным [let]-запросом. *)
Lemma hm_let_clause_head_unify :
  unify [(apply_bound_env hm_let_clause_env hm_let_clause_head,
          hm_let_identity_target)]
    hm_let_clause_fresh (Some hm_let_clause_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work.
    unfold hm_let_clause_fresh. simpl. intros x t H.
    rewrite StoreImpl.lookup_empty in H. discriminate.
  - unfold hm_let_clause_env, hm_let_clause_head, hm_let_identity_target,
      hm_let_identity, hm_identity, args3, hlet, hlam, hvar, hzero, hnil,
      v0, v1, v2, v3.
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
    eapply Unify_left_success with (u := hvar hzero).
    { discriminate. }
    { unfold hvar, hzero. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success; eapply Lower_walk; constructor. }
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
    unfold hm_let_clause_head_state. constructor.
Qed.

(** Окружение после введения eigen-имени [(5,1)] и переменной типа [(6,1)]. *)
Definition hm_let_rule_env :=
  extend_environment (LVar (6, 1))
    (extend_environment (EVar (5, 1)) hm_let_clause_env).

(** Состояние после введения eigen-имени и переменной типа правой части. *)
Definition hm_let_rule_state : state :=
  {| store := store hm_let_clause_head_state; next_id := 7 |}.

(** Запрос [rule] в фактическом окружении раскрытой клаузы. *)
Definition hm_let_rule_query :
    RF.goal (option (option (option (option (option (option Empty_set)))))) :=
  typeof v5 v3 v0.

(** Посылка forward-формулы связывает отдельный параметр типа. *)
Definition hm_let_rule_premise :
    RF.goal (option (option (option (option (option
      (option (option Empty_set))))))) :=
  typeof v6 v4 v0.

(** Заключение forward-формулы связывает eigen-имя с параметром типа. *)
Definition hm_let_rule_conclusion :
    RF.clause (option (option (option (option (option
      (option (option Empty_set))))))) :=
  binding_fact v2 v0.

(** Продолжение типизирует тело во временно расширенном окружении. *)
Definition hm_let_rule_continue :
    RF.goal (option (option (option (option (option (option Empty_set)))))) :=
  typeof v4 (hcons v1 v3) v2.

(** Выбранная цепочка клаузы [let] достигает настоящего узла подготовки
    [GRule] после унификации головы, введения eigen-имени и существования.
    Выбор клаузы планировщиком и успех подготовки пока не утверждаются. *)
Lemma hm_let_backchain_to_prepare :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_let_identity_target hm_identity_initial)
    (RS.RPrepare hm_context hm_let_rule_env 1 hm_let_rule_query 1
      hm_let_rule_premise hm_let_rule_conclusion hm_let_rule_continue
      hm_let_rule_state).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_let_open_clause.
  - eapply RS.Reaches_step.
    + eapply RS.Step_back_implies_success; [reflexivity|].
      exact hm_let_clause_head_unify.
    + unfold hm_let_clause_body, hm_let_rule_env, hm_let_rule_state,
        hm_let_rule_query, hm_let_rule_premise, hm_let_rule_conclusion,
        hm_let_rule_continue.
      eapply RS.Reaches_step; [apply RS.Step_forall|].
      eapply RS.Reaches_step; [apply RS.Step_exists|].
      eapply RS.Reaches_step; [apply RS.Step_rule_enter|].
      apply RS.Reaches_refl.
Qed.

(** Замыкание клаузы [type_let] в исходном программном контексте. *)
Definition hm_let_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := type_let;
     RF.closure_env := closed_environment |}.

(** Клауза [let] действительно является частью программы HM. *)
Lemma hm_let_closure_member : In hm_let_closure hm_context.
Proof. unfold hm_context, hm_program, hm_let_closure; simpl; auto 12. Qed.

(** Начальный запрос [let] корректен с той же границей имён, что и
    проверенный запрос identity: переменная ответа уже выделена. *)
Lemma hm_let_identity_leaf_wf :
  RS.leaf_wf hm_context closed_environment 0 hm_let_identity_query
    hm_identity_initial.
Proof.
  pose proof hm_identity_leaf_wf as [S [C [E _]]].
  unfold RS.leaf_wf. split; [exact S|]. split; [exact C|].
  split; [exact E|].
  unfold hm_let_identity_query, hm_query, typeof, hm_let_identity,
    hm_identity, args3, hlet, hlam, hvar, hzero, hnil, hm_identity_initial.
  simpl. repeat split; lia.
Qed.

(** Данные выбранной обратной цепочки корректны: клауза принадлежит
    настоящему контексту, а её цель инстанцирована из начального запроса. *)
Lemma hm_let_backchain_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_let_identity_target hm_identity_initial).
Proof.
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_context) (c := hm_let_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_let_identity_leaf_wf.
      * reflexivity.
    + exact hm_let_closure_member.
  - simpl. lia.
Qed.

(** Настоящий узел подготовки на выбранном пути корректен и, в частности,
    его хранилище нормализуемо. Это не утверждает успеха [prepare]. *)
Lemma hm_let_prepare_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RPrepare hm_context hm_let_rule_env 1 hm_let_rule_query 1
      hm_let_rule_premise hm_let_rule_conclusion hm_let_rule_continue
      hm_let_rule_state).
Proof.
  eapply hm_structural_reaches.
  - exact hm_let_backchain_to_prepare.
  - exact hm_let_backchain_structural.
Qed.

(** Подстановка в состоянии фактической подготовки нормализуема. *)
Lemma hm_let_rule_state_normalizes :
  store_normalizes (store hm_let_rule_state).
Proof.
  destruct hm_let_prepare_structural as [[[_ [N _]] _] _].
  exact N.
Qed.

(** В фактическом хранилище клаузы значение [let] нормализуется к identity. *)
Lemma hm_let_rule_norm_value :
  normal_form (store hm_let_rule_state) hm_let_rule_state_normalizes
    (LVar (1, 0)) = hm_identity.
Proof.
  apply normal_iff_normal_form.
  eapply normal_bound.
  - unfold hm_let_rule_state, hm_let_clause_head_state.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_set_eq.
  - unfold hm_identity, hlam, hvar, hzero.
    apply unbound_normal_self. intros x H.
    repeat match goal with
      | H : occurs _ (Con _ _) |- _ => inversion H; subst; clear H
    end; match goal with H : occurs _ (Cst _) |- _ => inversion H end.
Qed.

(** Программное имя окружения нормализуется к пустому списку. *)
Lemma hm_let_rule_norm_env :
  normal_form (store hm_let_rule_state) hm_let_rule_state_normalizes
    (LVar (3, 0)) = hnil.
Proof.
  apply normal_iff_normal_form.
  apply Normal_constant. eapply Walk_bound.
  - unfold hm_let_rule_state, hm_let_clause_head_state. cbn [put store].
    rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_set_eq.
  - unfold hnil. constructor.
Qed.

(** Свежие имена текущего типа и параметра matching не имеют записи. *)
Lemma hm_let_rule_norm_fresh : forall x,
  x = (6, 1) \/ x = (7, 1) ->
  normal_form (store hm_let_rule_state) hm_let_rule_state_normalizes
    (LVar x) = LVar x.
Proof.
  intros x [A|A]; subst x; apply normal_iff_normal_form; apply Normal_variable;
    apply Walk_free; unfold hm_let_rule_state, hm_let_clause_head_state,
      hm_let_clause_fresh; cbn [put store];
    repeat rewrite StoreImpl.lookup_set_neq by discriminate;
    apply StoreImpl.lookup_empty.
Qed.

(** Раскрытая посылка [rule] использует свежее сопоставляемое имя [(7,1)]. *)
Definition hm_let_actual_open_premise :
    RF.goal (option (option (option (option (option (option Empty_set)))))) :=
  typeof v5 v3 (LVar (7, 1)).

(** Раскрытое заключение сохраняет лексическое eigen-имя. *)
Definition hm_let_actual_open_conclusion :
    RF.clause (option (option (option (option (option (option Empty_set)))))) :=
  binding_fact v1 (LVar (7, 1)).

(** Результат выделения единственного параметра: хранилище сохраняется,
    счётчик увеличивается с семи до восьми. *)
Definition hm_let_actual_prepared_state : state :=
  {| store := store hm_let_rule_state; next_id := 8 |}.

(** Односторонний matcher сопоставляет параметр [(7,1)] типу [(6,1)]. *)
Definition hm_let_actual_match : StoreImpl.t :=
  StoreImpl.set (7, 1) (LVar (6, 1)) StoreImpl.empty.

(** Действительная подготовка конкретной раскрытой клаузы [let] успешно
    выделяет один параметр и возвращает указанное сопоставление. *)
Lemma hm_let_actual_prepare :
  RP.prepare 1 hm_let_rule_state hm_let_rule_state_normalizes hm_let_rule_env
    hm_let_rule_query 1 hm_let_rule_premise hm_let_rule_conclusion =
  Some ([(7, 1)], hm_let_actual_open_premise,
    hm_let_actual_open_conclusion, hm_let_actual_match,
    hm_let_actual_prepared_state).
Proof.
  unfold RP.prepare.
  cbn [RP.allocate_fresh hm_let_rule_state map fst snd next_id store].
  unfold hm_let_rule_query, hm_let_rule_premise, hm_let_rule_conclusion,
    hm_let_actual_open_premise, hm_let_actual_open_conclusion,
    hm_let_actual_match, hm_let_actual_prepared_state.
  unfold typeof, binding_fact, args3, hm_typeof, hm_binding,
    v0, v1, v2, v3, v4, v5, v6.
   cbn [RI.open_telescope_goal RI.open_telescope_clause RI.open_layers RI.open_goal
      RI.open_clause RI.rename_open_goal RI.rename_open_clause Terms.term_fold
     TermBinders.rename_open_term TermBinders.subst_binders_term
     RI.binders_pmap RI.lift_pmap hd lift_runtime].
  unfold RP.match_closed_goals.
     cbn [RP.norm_goal RP.close_goal RP.subst_binders_goal
      TermBinders.subst_binders_term Terms.term_fold
     RuleInstantiation.sigma_subst_goal
    hm_let_rule_env hm_let_clause_env extend_environment].
   cbn [Terms.solution_term]. unfold normal_substitution.
  pose proof hm_let_rule_norm_value as V.
  pose proof hm_let_rule_norm_env as E.
  pose proof (hm_let_rule_norm_fresh (7, 1) (or_intror eq_refl)) as F7.
  pose proof (hm_let_rule_norm_fresh (6, 1) (or_introl eq_refl)) as F6.
  change (normal_form (store hm_let_clause_head_state)
    hm_let_rule_state_normalizes (LVar (1, 0)) = hm_identity) in V.
  change (normal_form (store hm_let_clause_head_state)
    hm_let_rule_state_normalizes (LVar (3, 0)) = hnil) in E.
  change (normal_form (store hm_let_clause_head_state)
    hm_let_rule_state_normalizes (LVar (7, 1)) = LVar (7, 1)) in F7.
  change (normal_form (store hm_let_clause_head_state)
    hm_let_rule_state_normalizes (LVar (6, 1)) = LVar (6, 1)) in F6.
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
  rewrite StoreImpl.lookup_empty.
  reflexivity.
Qed.

(** Фактическая подготовка порождает произведение запроса и продолжения
    с полным программным контекстом и найденным matcher-хранилищем. *)
Lemma hm_let_actual_prepare_step :
  RS.step
    (RS.RPrepare hm_context hm_let_rule_env 1 hm_let_rule_query 1
      hm_let_rule_premise hm_let_rule_conclusion hm_let_rule_continue
      hm_let_rule_state)
    RS.RTick
    (RS.RRunning
      (RS.RRuleProduct
        (RS.RLeaf hm_context hm_let_rule_env 1 hm_let_rule_query
          hm_let_actual_prepared_state)
        {| RS.rr_context := hm_context;
           RS.rr_binders :=
             option (option (option (option (option (option Empty_set)))));
           RS.rr_env := hm_let_rule_env;
           RS.rr_level := 1;
           RS.rr_query := hm_let_rule_query;
           RS.rr_open_premise := hm_let_actual_open_premise;
           RS.rr_open_conclusion := hm_let_actual_open_conclusion;
           RS.rr_fresh := [(7, 1)];
           RS.rr_match_store := hm_let_actual_match;
           RS.rr_continuation := hm_let_rule_continue |})).
Proof.
  eapply RS.Step_prepare_success with (S := hm_let_rule_state_normalizes).
  exact hm_let_actual_prepare.
Qed.

(** Сохранённое продолжение фактического правила хранит исходный контекст,
    окружение и результат одностороннего сопоставления. *)
Definition hm_let_actual_rule_cont : RS.rule_continuation :=
  {| RS.rr_context := hm_context;
     RS.rr_binders :=
       option (option (option (option (option (option Empty_set)))));
     RS.rr_env := hm_let_rule_env;
     RS.rr_level := 1;
     RS.rr_query := hm_let_rule_query;
     RS.rr_open_premise := hm_let_actual_open_premise;
     RS.rr_open_conclusion := hm_let_actual_open_conclusion;
     RS.rr_fresh := [(7, 1)];
     RS.rr_match_store := hm_let_actual_match;
     RS.rr_continuation := hm_let_rule_continue |}.

(** Дерево после успешной подготовки содержит настоящий подзапрос и
    сохранённое продолжение, а не заранее вычисленный ответ. *)
Definition hm_let_actual_product : RS.search_tree :=
  RS.RRuleProduct
    (RS.RLeaf hm_context hm_let_rule_env 1 hm_let_rule_query
      hm_let_actual_prepared_state)
    hm_let_actual_rule_cont.

(** Выбранная обратная цепочка клаузы [let] достигает настоящего
    [RRuleProduct] с доказанным результатом подготовки. Это ещё не
    свидетельство ответа подзапроса и не трасса из корневой суммы. *)
Lemma hm_let_backchain_to_product :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_let_identity_target hm_identity_initial)
    hm_let_actual_product.
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_let_backchain_to_prepare.
  - eapply RS.Reaches_step.
    + exact hm_let_actual_prepare_step.
    + apply RS.Reaches_refl.
Qed.

(** В запросе внутри произведения лексические имена раскрываются в точный
    runtime-атом: значение и окружение пока остаются логическими именами
    до применения текущего хранилища. *)
Lemma hm_let_actual_query_instantiated :
  apply_bound_env hm_let_rule_env (args3 v5 v3 v0) =
    args3 (LVar (1, 0)) (LVar (3, 0)) (LVar (6, 1)).
Proof. reflexivity. Qed.

(** Атом правой части после раскрытия лексического окружения правила. *)
Definition hm_let_rhs_target : runtime_term :=
  args3 (LVar (1, 0)) (LVar (3, 0)) (LVar (6, 1)).

(** Начальный шаг подзапроса внутри [RRuleProduct] обращается к полному
    контексту и сохраняет фактическое непустое хранилище. *)
Lemma hm_let_rhs_atom_step :
  RS.step
    (RS.RLeaf hm_context hm_let_rule_env 1 hm_let_rule_query
      hm_let_actual_prepared_state)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_context hm_context 1 hm_typeof hm_let_rhs_target
        hm_let_actual_prepared_state)).
Proof.
  eapply RS.Step_atom. exact hm_let_actual_query_instantiated.
Qed.

(** Три собственных имени выбранной клаузы лямбды имеют уровень [1] и
    идентификаторы [8], [9], [10], не пересекающиеся с прежним хранилищем. *)
Definition hm_let_rhs_lam_env :
    environment (option (option (option Empty_set))) :=
  extend_environment (LVar (10, 1))
    (extend_environment (LVar (9, 1))
      (extend_environment (LVar (8, 1)) closed_environment)).

(** Состояние после раскрытия трёх программных кванторов клаузы лямбды. *)
Definition hm_let_rhs_lam_fresh : state :=
  {| store := store hm_let_actual_prepared_state; next_id := 11 |}.

(** Конкретная выбранная цепочка открывает кванторы лямбды, сохраняя
    старые связи и выделяя имена на текущем уровне. *)
Lemma hm_let_rhs_open_lam :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 1 type_lam hm_typeof
      hm_let_rhs_target hm_let_actual_prepared_state)
    (RS.RBackchain hm_context hm_let_rhs_lam_env 1
      (RF.DImplies hm_lam_body hm_typeof hm_lam_head) hm_typeof
      hm_let_rhs_target hm_let_rhs_lam_fresh).
Proof.
  unfold type_lam, hm_let_rhs_lam_env, hm_let_rhs_lam_fresh,
    hm_lam_body, hm_lam_head, hm_let_actual_prepared_state,
    hm_let_rule_state.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Хранилище после унификации головы лямбды со значением правой части.
    Старые записи [let] сохранены, результат клаузы связан с [(6,1)]. *)
Definition hm_let_rhs_head_state : state :=
  put (10, 1) (LVar (6, 1))
    (put (9, 1) hnil
      (put (8, 1) (hvar hzero) hm_let_rhs_lam_fresh)).

(** Унификация головы лямбды с фактической целью правой части. *)
Lemma hm_let_rhs_head_unify :
  unify [(apply_bound_env hm_let_rhs_lam_env hm_lam_head, hm_let_rhs_target)]
    hm_let_rhs_lam_fresh (Some hm_let_rhs_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_let_rule_state_normalizes.
  - unfold hm_let_rhs_lam_env, hm_lam_head, hm_let_rhs_target, args3, hlam,
      v0, v1, v2.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { unfold hm_let_rhs_lam_fresh, hm_let_actual_prepared_state,
          hm_let_rule_state, hm_let_clause_head_state.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { unfold hm_identity, hlam. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free.
      unfold hm_let_rhs_lam_fresh, hm_let_actual_prepared_state,
        hm_let_rule_state, hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { unfold hvar. constructor. }
    eapply Unify_left_success with (u := hvar hzero)
      (s' := hm_let_rhs_lam_fresh).
    { discriminate. }
    { unfold hvar, hzero. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success; eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free.
      unfold hm_let_rhs_lam_fresh, hm_let_actual_prepared_state,
        hm_let_rule_state, hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { eapply Walk_bound.
      { unfold hm_let_rhs_lam_fresh, hm_let_actual_prepared_state,
          hm_let_rule_state, hm_let_clause_head_state.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { unfold hnil. constructor. } }
    eapply Unify_left_success with (u := hnil).
    { discriminate. }
    { unfold hnil. eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { apply Walk_free.
      unfold hm_let_rhs_lam_fresh, hm_let_actual_prepared_state,
        hm_let_rule_state, hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { apply Walk_free.
      unfold hm_let_rhs_lam_fresh, hm_let_actual_prepared_state,
        hm_let_rule_state, hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    eapply Unify_left_success with (u := LVar (6, 1)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free.
        unfold hm_let_rhs_lam_fresh, hm_let_actual_prepared_state,
          hm_let_rule_state, hm_let_clause_head_state, hm_let_clause_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_let_rhs_head_state. constructor.
Qed.

(** Выбранная ветвь подзапроса доходит до тела клаузы лямбды с точным
    хранилищем. Это не выдача ответа подзапроса. *)
Lemma hm_let_rhs_backchain_to_lam_body :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 1 type_lam hm_typeof
      hm_let_rhs_target hm_let_actual_prepared_state)
    (RS.RLeaf hm_context hm_let_rhs_lam_env 1 hm_lam_body
      hm_let_rhs_head_state).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_let_rhs_open_lam.
  - eapply RS.Reaches_step.
    + eapply RS.Step_back_implies_success; [reflexivity|].
      exact hm_let_rhs_head_unify.
    + apply RS.Reaches_refl.
Qed.

(** Достигнутое произведение правила структурно корректно как результат
    фактических шагов выбранной клаузы. *)
Lemma hm_let_actual_product_structural :
  RuleSearchInvariants.tree_structural 1 hm_let_actual_product.
Proof.
  eapply hm_structural_reaches.
  - exact hm_let_backchain_to_product.
  - exact hm_let_backchain_structural.
Qed.

(** Подзапрос identity является корректным левым листом этого произведения. *)
Lemma hm_let_rhs_leaf_wf :
  RS.leaf_wf hm_context hm_let_rule_env 1 hm_let_rule_query
    hm_let_actual_prepared_state.
Proof.
  destruct hm_let_actual_product_structural as [n [_ [[W _] _]]].
  exact W.
Qed.

(** Выбранная лямбда-клауза подзапроса корректна по членству в программе. *)
Lemma hm_let_rhs_backchain_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_context closed_environment 1 type_lam hm_typeof
      hm_let_rhs_target hm_let_actual_prepared_state).
Proof.
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_context) (c := hm_lam_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_let_rhs_leaf_wf.
      * exact hm_let_actual_query_instantiated.
    + exact hm_lam_member.
  - simpl. lia.
Qed.

(** Хранилище после унификации головы лямбды нормализуемо: это следует из
    структурной корректности и конкретного конечного пути поиска. *)
Lemma hm_let_rhs_head_normalizes :
  store_normalizes (store hm_let_rhs_head_state).
Proof.
  pose proof (hm_structural_reaches _ _ 1
    hm_let_rhs_backchain_to_lam_body hm_let_rhs_backchain_structural) as W.
  destruct W as [[[_ [N _]] _] _].
  exact N.
Qed.

(** Два существующих квантора лямбды выделяют аргумент [(11,1)] и
    результат [(12,1)] поверх среды её программных параметров. *)
Definition hm_let_rhs_eq_env :=
  extend_environment (LVar (12, 1))
    (extend_environment (LVar (11, 1)) hm_let_rhs_lam_env).

(** Состояние после выделения двух переменных типа. *)
Definition hm_let_rhs_eq_state : state :=
  {| store := store hm_let_rhs_head_state; next_id := 13 |}.

(** Конкретный выход унификации стрелочного равенства: тип правой части
    [(6,1)] связывается со стрелкой двух свежих переменных. *)
Definition hm_let_rhs_arrow_state : state :=
  put (6, 1) (tarrow (LVar (11, 1)) (LVar (12, 1))) hm_let_rhs_eq_state.

(** Фактическая унификация равенства лямбды в непустом хранилище [let]. *)
Lemma hm_let_rhs_arrow_unify :
  unify [(LVar (10, 1), tarrow (LVar (11, 1)) (LVar (12, 1)))]
    hm_let_rhs_eq_state (Some hm_let_rhs_arrow_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_let_rhs_head_normalizes.
  - eapply Unify_walk.
    + eapply Walk_bound.
      * unfold hm_let_rhs_eq_state, hm_let_rhs_head_state. cbn [put store].
        apply StoreImpl.lookup_set_eq.
      * apply Walk_free.
        unfold hm_let_rhs_eq_state, hm_let_rhs_head_state, hm_let_rhs_lam_fresh,
          hm_let_actual_prepared_state, hm_let_rule_state,
          hm_let_clause_head_state, hm_let_clause_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty.
    + unfold tarrow. constructor.
    + eapply Unify_left_success
        with (u := tarrow (LVar (11, 1)) (LVar (12, 1)))
             (s' := hm_let_rhs_eq_state).
      * discriminate.
      * unfold tarrow. eapply Lower_walk; [constructor|].
        eapply Lower_pair_success.
        { eapply Lower_walk; constructor. }
        eapply Lower_walk; [constructor|].
        eapply Lower_pair_success; eapply Lower_walk;
          [apply Walk_free|apply Lower_variable; [discriminate|simpl; lia]|
           apply Walk_free|apply Lower_variable; [discriminate|simpl; lia]];
          unfold hm_let_rhs_eq_state, hm_let_rhs_head_state,
            hm_let_rhs_lam_fresh, hm_let_actual_prepared_state,
            hm_let_rule_state, hm_let_clause_head_state, hm_let_clause_fresh;
          cbn [put store];
          repeat rewrite StoreImpl.lookup_set_neq by discriminate;
          apply StoreImpl.lookup_empty.
      * unfold hm_let_rhs_arrow_state. constructor.
Qed.

(** Следующий eigen-параметр [(13,2)] связывается с мономорфным типом
    аргумента во внутреннем контексте типизации тела лямбды. *)
Definition hm_let_rhs_eigen_env :=
  extend_environment (EVar (13, 2)) hm_let_rhs_eq_env.

(** Состояние после введения внутреннего eigen-параметра лямбды. *)
Definition hm_let_rhs_eigen_state : state :=
  {| store := store hm_let_rhs_arrow_state; next_id := 14 |}.

(** Локальное предположение лямбды удерживает аргумент типа [(11,1)]
    общим для всех его использований. *)
Definition hm_let_rhs_binding_closure : RF.closure :=
  {| RF.closure_binders :=
       option (option (option (option (option (option Empty_set)))));
     RF.closure_clause := binding_fact v0 v2;
     RF.closure_env := hm_let_rhs_eigen_env |}.

(** Локальная цель тела identity в окружении с мономорфным связыванием. *)
Definition hm_let_rhs_variable_goal :
    RF.goal (option (option (option (option (option (option Empty_set)))))) :=
  typeof v5 (hcons v0 v4) v1.

(** После конкретной унификации и введения eigen-параметра выбранная
    ветвь действительно достигает типизации переменной тела identity.
    Равенство типов аргумента и результата здесь ещё не установлено. *)
Lemma hm_let_rhs_to_variable :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 1 type_lam hm_typeof
      hm_let_rhs_target hm_let_actual_prepared_state)
    (RS.RLeaf (hm_let_rhs_binding_closure :: hm_context)
      hm_let_rhs_eigen_env 2 hm_let_rhs_variable_goal hm_let_rhs_eigen_state).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_let_rhs_backchain_to_lam_body.
  - unfold hm_lam_body, hm_let_rhs_eigen_env, hm_let_rhs_eq_env,
      hm_let_rhs_eigen_state, hm_let_rhs_eq_state,
      hm_let_rhs_binding_closure, hm_let_rhs_variable_goal.
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_and|].
    eapply RS.Reaches_step.
    + apply RS.Step_product_answer_stop.
      eapply RS.Step_eq_success; [reflexivity|reflexivity|].
      exact hm_let_rhs_arrow_unify.
    + cbn [RS.resume].
      eapply RS.Reaches_step; [apply RS.Step_forall|].
      eapply RS.Reaches_step; [apply RS.Step_implies|].
      apply RS.Reaches_refl.
Qed.

(** Контекст типизации тела правой части содержит локальное связывание
    параметра и полную статическую программу. *)
Definition hm_let_rhs_local_context : RF.context :=
  hm_let_rhs_binding_closure :: hm_context.

(** Runtime-атом переменной после раскрытия лексического окружения. *)
Definition hm_let_rhs_var_target : runtime_term :=
  args3 (LVar (8, 1)) (hcons (EVar (13, 2)) (LVar (9, 1)))
    (LVar (12, 1)).

(** Избранный атом действительно переходит к выбору программной клаузы. *)
Lemma hm_let_rhs_variable_atom_step :
  RS.step
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_eigen_env 2
      hm_let_rhs_variable_goal hm_let_rhs_eigen_state)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_let_rhs_local_context hm_let_rhs_local_context 2
        hm_typeof hm_let_rhs_var_target hm_let_rhs_eigen_state)).
Proof. apply RS.Step_atom. reflexivity. Qed.

(** Имена трёх программных кванторов [type_var] на текущем уровне два. *)
Definition hm_let_rhs_var_env :
    environment (option (option (option Empty_set))) :=
  extend_environment (LVar (16, 2))
    (extend_environment (LVar (15, 2))
      (extend_environment (LVar (14, 2)) closed_environment)).

(** После открытия кванторов хранилище сохраняется, счётчик равен [17]. *)
Definition hm_let_rhs_var_fresh : state :=
  {| store := store hm_let_rhs_eigen_state; next_id := 17 |}.

(** Конкретное состояние после унификации головы [type_var]. *)
Definition hm_let_rhs_var_head_state : state :=
  put (16, 2) (LVar (12, 1))
    (put (15, 2) (hcons (EVar (13, 2)) hnil)
      (put (14, 2) hzero hm_let_rhs_var_fresh)).

(** Структурная корректность достигнутого листа следует из конкретного
    префикса выбранной лямбда-цепочки. *)
Lemma hm_let_rhs_variable_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_eigen_env 2
      hm_let_rhs_variable_goal hm_let_rhs_eigen_state).
Proof.
  eapply hm_structural_reaches.
  - exact hm_let_rhs_to_variable.
  - exact hm_let_rhs_backchain_structural.
Qed.

(** Непустое хранилище перед унификацией головы переменной нормализуемо. *)
Lemma hm_let_rhs_var_fresh_normalizes :
  store_normalizes (store hm_let_rhs_var_fresh).
Proof.
  destruct hm_let_rhs_variable_structural as [[[_ [N _]] _] _].
  exact N.
Qed.

(** Кванторы выбранной клаузы переменной выделяют указанные три имени. *)
Lemma hm_let_rhs_open_var :
  RS.tree_reaches
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 type_var
      hm_typeof hm_let_rhs_var_target hm_let_rhs_eigen_state)
    (RS.RBackchain hm_let_rhs_local_context hm_let_rhs_var_env 2
      (RF.DImplies hm_identity_var_body hm_typeof hm_identity_var_head)
      hm_typeof hm_let_rhs_var_target hm_let_rhs_var_fresh).
Proof.
  unfold type_var, hm_let_rhs_var_env, hm_let_rhs_var_fresh,
    hm_identity_var_body, hm_identity_var_head, hm_let_rhs_eigen_state.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Фактическая унификация головы [type_var] на уровне два. *)
Lemma hm_let_rhs_var_head_unify :
  unify [(apply_bound_env hm_let_rhs_var_env hm_identity_var_head,
          hm_let_rhs_var_target)]
    hm_let_rhs_var_fresh (Some hm_let_rhs_var_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_let_rhs_var_fresh_normalizes.
  - unfold hm_let_rhs_var_env, hm_identity_var_head, hm_let_rhs_var_target,
      args3, hvar, v0, v1, v2.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { unfold hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
          hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { unfold hvar. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free.
      unfold hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
        hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state,
        hm_let_rhs_lam_fresh, hm_let_actual_prepared_state, hm_let_rule_state,
        hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { unfold hzero. constructor. }
    eapply Unify_left_success with (u := hzero) (s' := hm_let_rhs_var_fresh).
    { discriminate. }
    { unfold hzero. eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free.
      unfold hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
        hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state,
        hm_let_rhs_lam_fresh, hm_let_actual_prepared_state, hm_let_rule_state,
        hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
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
        { unfold hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
            hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state.
          cbn [put store].
          repeat rewrite StoreImpl.lookup_set_neq by discriminate.
          apply StoreImpl.lookup_set_eq. }
        { unfold hnil. constructor. } }
      { unfold hnil. constructor. } }
    eapply Unify_walk.
    { apply Walk_free.
      unfold hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
        hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state,
        hm_let_rhs_lam_fresh, hm_let_actual_prepared_state, hm_let_rule_state,
        hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { apply Walk_free.
      unfold hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
        hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state,
        hm_let_rhs_lam_fresh, hm_let_actual_prepared_state, hm_let_rule_state,
        hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    eapply Unify_left_success with (u := LVar (12, 1)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free.
        unfold hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
          hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state,
          hm_let_rhs_lam_fresh, hm_let_actual_prepared_state, hm_let_rule_state,
          hm_let_clause_head_state, hm_let_clause_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_let_rhs_var_head_state. constructor.
Qed.

(** Выбранный фактический обратный вывод [type_var] после унификации
    переходит к своему телу в конкретном состоянии. *)
Lemma hm_let_rhs_var_head_step :
  RS.step
    (RS.RBackchain hm_let_rhs_local_context hm_let_rhs_var_env 2
      (RF.DImplies hm_identity_var_body hm_typeof hm_identity_var_head)
      hm_typeof hm_let_rhs_var_target hm_let_rhs_var_fresh)
    RS.RTick
    (RS.RRunning
      (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_var_env 2
        hm_identity_var_body hm_let_rhs_var_head_state)).
Proof.
  eapply RS.Step_back_implies_success; [reflexivity|].
  exact hm_let_rhs_var_head_unify.
Qed.

(** Существующий результат поиска имени [(17,2)] и программная среда
    выбранной клаузы переменной. *)
Definition hm_let_rhs_lookup_env :=
  extend_environment (LVar (17, 2)) hm_let_rhs_var_env.

(** Состояние после введения существующего имени. *)
Definition hm_let_rhs_lookup_state : state :=
  {| store := store hm_let_rhs_var_head_state; next_id := 18 |}.

(** Продолжение после поиска имени запрашивает его локальное связывание. *)
Definition hm_let_rhs_lookup_cont : RS.continuation :=
  {| RS.rcont_context := hm_let_rhs_local_context;
     RS.rcont_binders := option (option (option (option Empty_set)));
     RS.rcont_env := hm_let_rhs_lookup_env;
     RS.rcont_level := 2;
     RS.rcont_goal := hm_identity_binding_goal |}.

(** Выбранная цепочка [type_var] достигает произведения поиска и binding. *)
Lemma hm_let_rhs_var_to_lookup :
  RS.tree_reaches
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 type_var
      hm_typeof hm_let_rhs_var_target hm_let_rhs_eigen_state)
    (RS.RProduct
      (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
        hm_identity_lookup_goal hm_let_rhs_lookup_state)
      hm_let_rhs_lookup_cont).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_let_rhs_open_var.
  - eapply RS.Reaches_step; [exact hm_let_rhs_var_head_step|].
    unfold hm_identity_var_body, hm_let_rhs_lookup_env, hm_let_rhs_lookup_state,
      hm_identity_lookup_goal, hm_let_rhs_lookup_cont, hm_identity_binding_goal.
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_and|].
    apply RS.Reaches_refl.
Qed.

(** Клауза переменной принадлежит контексту, расширенному гипотезой лямбды. *)
Lemma hm_let_rhs_var_member :
  In hm_var_closure hm_let_rhs_local_context.
Proof.
  unfold hm_let_rhs_local_context, hm_context, hm_program, hm_var_closure.
  simpl. auto 10.
Qed.

(** Структурная корректность выбранной обратной цепочки переменной. *)
Lemma hm_let_rhs_var_backchain_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 type_var
      hm_typeof hm_let_rhs_var_target hm_let_rhs_eigen_state).
Proof.
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_let_rhs_local_context) (c := hm_var_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact (proj1 hm_let_rhs_variable_structural).
      * reflexivity.
    + exact hm_let_rhs_var_member.
  - simpl. lia.
Qed.

(** Хранилище при начале поиска имени нормализуемо на фактическом пути. *)
Lemma hm_let_rhs_lookup_normalizes :
  store_normalizes (store hm_let_rhs_lookup_state).
Proof.
  pose proof (hm_structural_reaches _ _ 1 hm_let_rhs_var_to_lookup
    hm_let_rhs_var_backchain_structural) as W.
  destruct W as [n [_ [Left _]]].
  destruct Left as [L _].
  destruct L as [[_ [N _]] _].
  exact N.
Qed.

(** Runtime-атом поиска использует индекс, окружение и свежее имя. *)
Definition hm_let_rhs_lookup_target : runtime_term :=
  args3 (LVar (14, 2)) (LVar (15, 2)) (LVar (17, 2)).

(** Окружение после двух кванторов клаузы [lookup_zero]. *)
Definition hm_let_rhs_zero_env :
    environment (option (option Empty_set)) :=
  extend_environment (LVar (19, 2))
    (extend_environment (LVar (18, 2)) closed_environment).

(** После открытия кванторов клаузы поиска счётчик становится [20]. *)
Definition hm_let_rhs_zero_fresh : state :=
  {| store := store hm_let_rhs_lookup_state; next_id := 20 |}.

(** Результат поиска связывает имя с eigen-параметром и хвост с [hnil]. *)
Definition hm_let_rhs_zero_answer : state :=
  put (17, 2) (EVar (13, 2))
    (put (19, 2) hnil
      (put (18, 2) (EVar (13, 2)) hm_let_rhs_zero_fresh)).

(** Полная унификация выбранной головы [lookup_zero] с фактическим атомом. *)
Lemma hm_let_rhs_zero_unify :
  unify [(apply_bound_env hm_let_rhs_zero_env hm_identity_zero_head,
          hm_let_rhs_lookup_target)]
    hm_let_rhs_zero_fresh (Some hm_let_rhs_zero_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_let_rhs_lookup_normalizes.
  - unfold hm_let_rhs_zero_env, hm_identity_zero_head,
      hm_let_rhs_lookup_target, args3, hzero, hcons, v0, v1.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { unfold hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
          hm_let_rhs_var_head_state.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { unfold hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
          hm_let_rhs_var_head_state.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { unfold hcons. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free.
      unfold hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
        hm_let_rhs_var_head_state, hm_let_rhs_var_fresh,
        hm_let_rhs_eigen_state, hm_let_rhs_arrow_state, hm_let_rhs_eq_state,
        hm_let_rhs_head_state, hm_let_rhs_lam_fresh,
        hm_let_actual_prepared_state, hm_let_rule_state,
        hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { constructor. }
    eapply Unify_left_success with (u := EVar (13, 2))
      (s' := hm_let_rhs_zero_fresh).
    { discriminate. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
    eapply Unify_walk.
    { apply Walk_free.
      unfold hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
        hm_let_rhs_var_head_state, hm_let_rhs_var_fresh,
        hm_let_rhs_eigen_state, hm_let_rhs_arrow_state, hm_let_rhs_eq_state,
        hm_let_rhs_head_state, hm_let_rhs_lam_fresh,
        hm_let_actual_prepared_state, hm_let_rule_state,
        hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { unfold hnil; constructor. }
    eapply Unify_left_success with (u := hnil).
    { discriminate. }
    { unfold hnil. eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { eapply Walk_bound.
      { cbn [put store]. rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    { apply Walk_free.
      unfold hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
        hm_let_rhs_var_head_state, hm_let_rhs_var_fresh,
        hm_let_rhs_eigen_state, hm_let_rhs_arrow_state, hm_let_rhs_eq_state,
        hm_let_rhs_head_state, hm_let_rhs_lam_fresh,
        hm_let_actual_prepared_state, hm_let_rule_state,
        hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    eapply Unify_right_success with (u := EVar (13, 2)).
    { exact I. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen. simpl; lia. }
    unfold hm_let_rhs_zero_answer. constructor.
Qed.

(** Выбранная обратная цепочка [lookup_zero] действительно выдаёт
    рассчитанное состояние на уровне два. *)
Lemma hm_let_rhs_zero_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 lookup_zero
      hm_lookup hm_let_rhs_lookup_target hm_let_rhs_lookup_state)
    hm_let_rhs_zero_answer.
Proof.
  unfold lookup_zero, hm_let_rhs_zero_env, hm_let_rhs_zero_fresh,
    hm_identity_zero_head, hm_let_rhs_lookup_state.
  eapply RuleReductionSyntacticTrace.Emits_step;
    [apply RS.Step_back_forall|].
  eapply RuleReductionSyntacticTrace.Emits_step;
    [apply RS.Step_back_forall|].
  eapply RuleReductionSyntacticTrace.Emits_answer.
  eapply RS.Step_back_atom_success; [reflexivity|].
  exact hm_let_rhs_zero_unify.
Qed.

(** Конечный сертификат выбранного [lookup_zero] состоит из двух раскрытий
    квантора и доказанного атомарного ответа. *)
Lemma hm_let_rhs_zero_backchain_certificate :
  RuleReductionCertificateFinite.finite_certificate
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 lookup_zero
      hm_lookup hm_let_rhs_lookup_target hm_let_rhs_lookup_state)
    hm_let_rhs_zero_answer.
Proof.
  unfold lookup_zero.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  eapply RuleReductionCertificateFinite.Cert_back_answer.
  eapply RS.Step_back_atom_success; [reflexivity|].
  exact hm_let_rhs_zero_unify.
Qed.

(** Нулевая клауза поиска присутствует в фактическом локальном контексте. *)
Lemma hm_let_rhs_zero_member :
  In hm_lookup_zero_closure hm_let_rhs_local_context.
Proof.
  unfold hm_let_rhs_local_context, hm_context, hm_program,
    hm_lookup_zero_closure. simpl. auto 10.
Qed.

(** Достигнутый лист поиска структурно корректен как левая часть
    конкретного произведения поиска и связывания. *)
Lemma hm_let_rhs_lookup_leaf_wf :
  RS.leaf_wf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
    hm_identity_lookup_goal hm_let_rhs_lookup_state.
Proof.
  pose proof (hm_structural_reaches _ _ 1 hm_let_rhs_var_to_lookup
    hm_let_rhs_var_backchain_structural) as W.
  destruct W as [n [_ [[L _] _]]].
  exact L.
Qed.

(** Справедливый перебор локального контекста поднимает сертификат выбранной
    клаузы к фактическому листу поиска имени правой части. *)
Lemma hm_let_rhs_lookup_leaf_certificate :
  RuleReductionCertificateFinite.finite_certificate
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
      hm_identity_lookup_goal hm_let_rhs_lookup_state)
    hm_let_rhs_zero_answer.
Proof.
  unfold hm_identity_lookup_goal, lookup.
  eapply RuleReductionCertificateConstructors.certificate_atom_member
    with (c := hm_lookup_zero_closure).
  - exact hm_let_rhs_lookup_leaf_wf.
  - apply hm_let_rhs_zero_member.
  - change (RuleReductionCertificateFinite.finite_certificate
      (RS.RBackchain hm_let_rhs_local_context closed_environment 2 lookup_zero
        hm_lookup hm_let_rhs_lookup_target hm_let_rhs_lookup_state)
      hm_let_rhs_zero_answer).
    exact hm_let_rhs_zero_backchain_certificate.
Qed.

(** Выдача найденного имени конечна и относится к исходному листу поиска,
    а не только к выбранной обратной цепочке. *)
Lemma hm_let_rhs_lookup_leaf_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
      hm_identity_lookup_goal hm_let_rhs_lookup_state)
    hm_let_rhs_zero_answer.
Proof.
  apply RuleReductionCertificateFinite.finite_certificate_emits.
  exact hm_let_rhs_lookup_leaf_certificate.
Qed.

(** Конкретный ответ поиска сохраняет нормализуемость хранилища. *)
Lemma hm_let_rhs_zero_answer_normalizes :
  store_normalizes (store hm_let_rhs_zero_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_let_rhs_lookup_leaf_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    simpl. split; [exact hm_let_rhs_lookup_leaf_wf|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** Ответ локального [binding] отождествляет тип аргумента [(11,1)] с
    типом результата [(12,1)], не создавая младшего eigen-псевдонима. *)
Definition hm_let_rhs_binding_answer : state :=
  put (11, 1) (LVar (12, 1)) hm_let_rhs_zero_answer.

(** Runtime-голова локального мономорфного предположения лямбды. *)
Definition hm_let_rhs_binding_head : runtime_term :=
  Con (EVar (13, 2)) (LVar (11, 1)).

(** Runtime-аргумент цели [binding] после поиска имени. *)
Definition hm_let_rhs_binding_target : runtime_term :=
  Con (LVar (17, 2)) (LVar (16, 2)).

(** Полная унификация локального связывания с найденной целью. *)
Lemma hm_let_rhs_binding_unify :
  unify [(hm_let_rhs_binding_head, hm_let_rhs_binding_target)]
    hm_let_rhs_zero_answer (Some hm_let_rhs_binding_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_let_rhs_zero_answer_normalizes.
  - unfold hm_let_rhs_binding_head, hm_let_rhs_binding_target.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { unfold hm_let_rhs_zero_answer. cbn [put store].
        apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free.
      unfold hm_let_rhs_zero_answer, hm_let_rhs_zero_fresh,
        hm_let_rhs_lookup_state, hm_let_rhs_var_head_state,
        hm_let_rhs_var_fresh, hm_let_rhs_eigen_state, hm_let_rhs_arrow_state,
        hm_let_rhs_eq_state, hm_let_rhs_head_state, hm_let_rhs_lam_fresh,
        hm_let_actual_prepared_state, hm_let_rule_state,
        hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { eapply Walk_bound.
      { unfold hm_let_rhs_zero_answer, hm_let_rhs_zero_fresh,
          hm_let_rhs_lookup_state, hm_let_rhs_var_head_state.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { apply Walk_free.
        unfold hm_let_rhs_zero_answer, hm_let_rhs_zero_fresh,
          hm_let_rhs_lookup_state, hm_let_rhs_var_head_state,
          hm_let_rhs_var_fresh, hm_let_rhs_eigen_state, hm_let_rhs_arrow_state,
          hm_let_rhs_eq_state, hm_let_rhs_head_state, hm_let_rhs_lam_fresh,
          hm_let_actual_prepared_state, hm_let_rule_state,
          hm_let_clause_head_state, hm_let_clause_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty. } }
    eapply Unify_left_success with (u := LVar (12, 1))
      (s' := hm_let_rhs_zero_answer).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free.
        unfold hm_let_rhs_zero_answer, hm_let_rhs_zero_fresh,
          hm_let_rhs_lookup_state, hm_let_rhs_var_head_state,
          hm_let_rhs_var_fresh, hm_let_rhs_eigen_state, hm_let_rhs_arrow_state,
          hm_let_rhs_eq_state, hm_let_rhs_head_state, hm_let_rhs_lam_fresh,
          hm_let_actual_prepared_state, hm_let_rule_state,
          hm_let_clause_head_state, hm_let_clause_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_let_rhs_binding_answer. constructor.
Qed.

(** Локальный факт [binding] выдаёт рассчитанное состояние при обратном
    выводе в фактическом окружении тела лямбды. *)
Lemma hm_let_rhs_binding_backchain_answer :
  RS.step
    (RS.RBackchain hm_let_rhs_local_context hm_let_rhs_eigen_env 2
      (binding_fact v0 v2) hm_binding hm_let_rhs_binding_target
      hm_let_rhs_zero_answer)
    (RS.RAnswer hm_let_rhs_binding_answer) RS.RStop.
Proof.
  eapply RS.Step_back_atom_success; [reflexivity|].
  exact hm_let_rhs_binding_unify.
Qed.

(** Лист продолжения [binding] выдаёт состояние: локальная гипотеза
    является первым элементом его контекста. *)
Lemma hm_let_rhs_binding_leaf_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
      hm_identity_binding_goal hm_let_rhs_zero_answer)
    hm_let_rhs_binding_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. reflexivity.
  - unfold hm_let_rhs_local_context.
    eapply RuleReductionSyntacticTrace.Emits_step.
    + apply RS.Step_select_cons.
    + eapply RuleReductionSyntacticTrace.Emits_answer.
      apply RS.Step_sum_stop.
      exact hm_let_rhs_binding_backchain_answer.
Qed.

(** Фактическое произведение [lookup, binding] сохраняет структурную
    корректность на префиксе выбранной обратной цепочки. *)
Lemma hm_let_rhs_lookup_product_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RProduct
      (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
        hm_identity_lookup_goal hm_let_rhs_lookup_state)
      hm_let_rhs_lookup_cont).
Proof.
  eapply hm_structural_reaches.
  - exact hm_let_rhs_var_to_lookup.
  - exact hm_let_rhs_var_backchain_structural.
Qed.

(** Справедливое произведение соединяет конечный поиск имени и конечный
    ответ локального связывания в одно фактическое исполнение. *)
Lemma hm_let_rhs_lookup_product_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RProduct
      (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
        hm_identity_lookup_goal hm_let_rhs_lookup_state)
      hm_let_rhs_lookup_cont)
    hm_let_rhs_binding_answer.
Proof.
  eapply RuleReductionCertificateFinite.finite_product_emits
    with (mid := hm_let_rhs_zero_answer).
  - apply RuleReductionCertificateFinite.finite_certificate_emits.
    exact hm_let_rhs_lookup_leaf_certificate.
  - eapply RuleSearchScheduling.product_fair_ready_of_structural.
    exact hm_let_rhs_lookup_product_structural.
  - change (RuleReductionSyntacticTrace.emits
      (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_lookup_env 2
        hm_identity_binding_goal hm_let_rhs_zero_answer)
      hm_let_rhs_binding_answer).
    exact hm_let_rhs_binding_leaf_emits.
Qed.

(** Выбранная цепочка клаузы переменной выдаёт рассчитанное состояние. *)
Lemma hm_let_rhs_var_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_let_rhs_local_context closed_environment 2 type_var
      hm_typeof hm_let_rhs_var_target hm_let_rhs_eigen_state)
    hm_let_rhs_binding_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_let_rhs_var_to_lookup.
  - exact hm_let_rhs_lookup_product_emits.
Qed.

(** Справедливый выбор клаузы переменной выдаёт то же состояние из
    фактического листа типизации тела лямбды. *)
Lemma hm_let_rhs_variable_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_let_rhs_local_context hm_let_rhs_eigen_env 2
      hm_let_rhs_variable_goal hm_let_rhs_eigen_state)
    hm_let_rhs_binding_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - exact hm_let_rhs_variable_atom_step.
  - eapply hm_select_member_emits with (c := hm_var_closure).
    + exact hm_let_rhs_var_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact (proj1 hm_let_rhs_variable_structural).
      * reflexivity.
    + exact hm_let_rhs_var_backchain_emits.
Qed.

(** Выбранная обратная цепочка лямбды выдаёт итоговый ответ правой части. *)
Lemma hm_let_rhs_lam_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_context closed_environment 1 type_lam hm_typeof
      hm_let_rhs_target hm_let_actual_prepared_state)
    hm_let_rhs_binding_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_let_rhs_to_variable.
  - exact hm_let_rhs_variable_emits.
Qed.

(** Настоящий запрос правой части внутри подготовленного [RRuleProduct]
    выдаёт конкретное состояние за конечное число шагов. *)
Theorem hm_let_rhs_query_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_context hm_let_rule_env 1 hm_let_rule_query
      hm_let_actual_prepared_state)
    hm_let_rhs_binding_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - exact hm_let_rhs_atom_step.
  - eapply hm_select_member_emits with (c := hm_lam_closure).
    + exact hm_lam_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_let_rhs_leaf_wf.
      * exact hm_let_actual_query_instantiated.
    + exact hm_let_rhs_lam_backchain_emits.
Qed.

(** Фактический ответ правой части сохраняет нормализуемость хранилища. *)
Lemma hm_let_rhs_answer_normalizes :
  store_normalizes (store hm_let_rhs_binding_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_let_rhs_query_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    simpl. split; [exact hm_let_rhs_leaf_wf|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** В фактически выданном состоянии тип правой части нормализуется к
    [α → α], где [α] — свободная переменная [(12,1)]. *)
Lemma hm_let_rhs_answer_normal :
  normal (store hm_let_rhs_binding_answer) (LVar (6, 1))
    (tarrow (LVar (12, 1)) (LVar (12, 1))).
Proof.
  unfold tarrow.
  eapply Normal_pair.
  - eapply Walk_bound.
    + unfold hm_let_rhs_binding_answer, hm_let_rhs_zero_answer,
        hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
        hm_let_rhs_var_head_state, hm_let_rhs_var_fresh,
        hm_let_rhs_eigen_state, hm_let_rhs_arrow_state.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_set_eq.
    + unfold tarrow. constructor.
  - apply Normal_constant; constructor.
  - eapply Normal_pair; [constructor| |].
    + apply Normal_variable. eapply Walk_bound.
      * unfold hm_let_rhs_binding_answer. cbn [put store].
        apply StoreImpl.lookup_set_eq.
      * apply Walk_free.
        unfold hm_let_rhs_binding_answer, hm_let_rhs_zero_answer,
          hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
          hm_let_rhs_var_head_state, hm_let_rhs_var_fresh,
          hm_let_rhs_eigen_state, hm_let_rhs_arrow_state, hm_let_rhs_eq_state,
          hm_let_rhs_head_state, hm_let_rhs_lam_fresh,
          hm_let_actual_prepared_state, hm_let_rule_state,
          hm_let_clause_head_state, hm_let_clause_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty.
    + apply Normal_variable, Walk_free.
      unfold hm_let_rhs_binding_answer, hm_let_rhs_zero_answer,
        hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
        hm_let_rhs_var_head_state, hm_let_rhs_var_fresh,
        hm_let_rhs_eigen_state, hm_let_rhs_arrow_state, hm_let_rhs_eq_state,
        hm_let_rhs_head_state, hm_let_rhs_lam_fresh,
        hm_let_actual_prepared_state, hm_let_rule_state,
        hm_let_clause_head_state, hm_let_clause_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty.
Qed.

(** Нормальная форма значения в фактическом ответе по-прежнему identity. *)
Lemma hm_let_rhs_answer_norm_value :
  normal_form (store hm_let_rhs_binding_answer) hm_let_rhs_answer_normalizes
    (LVar (1, 0)) = hm_identity.
Proof.
  apply normal_iff_normal_form. eapply normal_bound.
  - unfold hm_let_rhs_binding_answer, hm_let_rhs_zero_answer,
      hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
      hm_let_rhs_var_head_state, hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
      hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state,
      hm_let_rhs_lam_fresh, hm_let_actual_prepared_state, hm_let_rule_state,
      hm_let_clause_head_state.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_set_eq.
  - unfold hm_identity, hlam, hvar, hzero.
    apply unbound_normal_self. intros x H.
    repeat match goal with
      | H : occurs _ (Con _ _) |- _ => inversion H; subst; clear H
    end; match goal with H : occurs _ (Cst _) |- _ => inversion H end.
Qed.

(** Нормальная форма окружения значения остаётся пустым списком. *)
Lemma hm_let_rhs_answer_norm_env :
  normal_form (store hm_let_rhs_binding_answer) hm_let_rhs_answer_normalizes
    (LVar (3, 0)) = hnil.
Proof.
  apply normal_iff_normal_form. apply Normal_constant. eapply Walk_bound.
  - unfold hm_let_rhs_binding_answer, hm_let_rhs_zero_answer,
      hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
      hm_let_rhs_var_head_state, hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
      hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state,
      hm_let_rhs_lam_fresh, hm_let_actual_prepared_state, hm_let_rule_state,
      hm_let_clause_head_state.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_set_eq.
  - unfold hnil. constructor.
Qed.

(** Параметр matching [(7,1)] и остаточная переменная типа [(12,1)]
    не связаны фактическим хранилищем ответа. *)
Lemma hm_let_rhs_answer_norm_free : forall x,
  x = (7, 1) \/ x = (12, 1) ->
  normal_form (store hm_let_rhs_binding_answer) hm_let_rhs_answer_normalizes
    (LVar x) = LVar x.
Proof.
  intros x [A|A]; subst x; apply normal_iff_normal_form; apply Normal_variable;
    apply Walk_free;
    unfold hm_let_rhs_binding_answer, hm_let_rhs_zero_answer,
      hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
      hm_let_rhs_var_head_state, hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
      hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state,
      hm_let_rhs_lam_fresh, hm_let_actual_prepared_state, hm_let_rule_state,
      hm_let_clause_head_state, hm_let_clause_fresh;
    cbn [put store];
    repeat rewrite StoreImpl.lookup_set_neq by discriminate;
    apply StoreImpl.lookup_empty.
Qed.

(** Результат identity нормализуется к одной и той же переменной в обеих
    позициях стрелки. *)
Lemma hm_let_rhs_answer_norm_type :
  normal_form (store hm_let_rhs_binding_answer) hm_let_rhs_answer_normalizes
    (LVar (6, 1)) = tarrow (LVar (12, 1)) (LVar (12, 1)).
Proof. apply normal_iff_normal_form. exact hm_let_rhs_answer_normal. Qed.

(** Eigen-имя внешнего [let] не изменяется нормализацией. *)
Lemma hm_let_rhs_answer_norm_eigen :
  normal_form (store hm_let_rhs_binding_answer) hm_let_rhs_answer_normalizes
    (EVar (5, 1)) = EVar (5, 1).
Proof.
  apply normal_iff_normal_form. apply Normal_eigen, Walk_eigen.
Qed.

(** Ожидаемая схема в лексической среде исходной клаузы [let]. *)
Definition hm_let_rhs_derived_scheme :
    RF.clause (option (option (option (option (option (option Empty_set)))))) :=
  RF.DForall (binding_fact v2 (tarrow v0 v0)).

(** Нормализация константы не зависит от хранилища и его доказательства
    нормализуемости: константа является собственной нормальной формой. *)
Lemma hm_normal_form_constant : forall s (S : store_normalizes s) c,
  normal_form s S (Cst c) = Cst c.
Proof.
  intros s S c. apply normal_iff_normal_form.
  apply Normal_constant, Walk_constant.
Qed.

(** Полная статическая программа HM не содержит свободных логических
    переменных после нормализации при любом нормализуемом хранилище.
    Связанные программные имена при обходе заменяются константами. *)
Lemma hm_context_free_support_empty : forall s (S : store_normalizes s),
  RD.context_free_support s S hm_context = [].
Proof.
  intros s S.
  unfold RD.context_free_support, RD.closure_free_support, hm_context,
    hm_program.
  cbn [map flat_map].
  unfold lookup_zero, lookup_succ, type_int, type_bool, type_var, type_lam,
    type_app, type_pair, type_let, typeof, lookup, binding, binding_fact, args3,
    hzero, hsucc, hnil, hcons, hint, hbool, hvar, hlam, happ, hpair, hlet,
    tint, tbool, tarrow, tpair, hm_typeof, hm_binding, hm_lookup,
    v0, v1, v2, v3, v4, v5, v6.
  cbn [RD.clause_free_norm RuleSupport.clause_support_by
    RuleSupport.goal_support_by RuleSupport.term_support_by Terms.term_fold
    RF.closure_env RF.closure_clause RD.env_binders].
  rewrite !hm_normal_form_constant. reflexivity.
Qed.

(** Для статической программы HM [derive_ctx] вычисляет ту же производную,
    что и с пустой поддержкой программы. Сама локальная forward-формула
    при этом остаётся в аргументах и её захваты по-прежнему исключаются. *)
Lemma hm_derive_ctx_static_context : forall B s
    (S : store_normalizes (store s)) (env : environment B)
    (q a : RF.goal B) (d : RF.clause B) vs sigma,
  RD.derive_ctx s S env q a d vs sigma hm_context =
  RD.derive_ctx s S env q a d vs sigma [].
Proof.
  intros. unfold RD.derive_ctx.
  rewrite hm_context_free_support_empty.
  reflexivity.
Qed.

(** Производная фактического ответа правой части в полном [hm_context]. *)
Lemma hm_let_rhs_derive_actual :
  RD.derive_ctx hm_let_rhs_binding_answer hm_let_rhs_answer_normalizes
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
  rewrite !hm_let_rhs_answer_norm_value, !hm_let_rhs_answer_norm_env,
    !hm_let_rhs_answer_norm_type, !hm_let_rhs_answer_norm_eigen.
  rewrite !(hm_let_rhs_answer_norm_free (7, 1) (or_introl eq_refl)).
  cbn [hm_identity hlam hvar hzero hnil tarrow term_fold
     app Utils.list_minus filter nodup].
  rewrite StoreImpl.lookup_set_eq.
  cbn [filter app nodup RD.sigma_subst_clause RP.norm_clause
    solution_term lift_runtime].
  rewrite StoreImpl.lookup_set_eq.
   cbn [lift_runtime RuleInstantiation.sigma_subst_clause Terms.solution_term].
  unfold normal_substitution. rewrite hm_let_rhs_answer_norm_type.
  cbn [in_dec variable_eq_dec PeanoNat.Nat.eq_dec lift_runtime tarrow
    RD.close_many RD.close_body RD.closeCen Terms.term_fold
    RD.closeGen option_map RD.fresh_nameD RD.markerN RD.swapRep RD.ms_lift
    RD.peelToOption].
  reflexivity.
Qed.

(** В фактическом ответе свободные логические переменные раскрытой
    forward-формулы после удаления её собственного параметра отсутствуют.
    Следовательно, проектное исключение захватов не исключает [(12,1)]. *)
Lemma hm_let_rhs_forward_captured_empty :
  RD.list_minus
    (RD.goal_free_norm (store hm_let_rhs_binding_answer)
       hm_let_rhs_answer_normalizes hm_let_rule_env hm_let_actual_open_premise ++
     RD.clause_free_norm (store hm_let_rhs_binding_answer)
       hm_let_rhs_answer_normalizes hm_let_rule_env hm_let_actual_open_conclusion)
    [(7, 1)] = [].
Proof.
  unfold hm_let_actual_open_premise, hm_let_actual_open_conclusion,
    typeof, binding_fact, args3, hm_typeof, hm_binding, v0, v1, v3, v5.
  cbn [RD.goal_free_norm RD.clause_free_norm RuleSupport.goal_support_by
    RuleSupport.clause_support_by RuleSupport.term_support_by Terms.term_fold
    hm_let_rule_env hm_let_clause_env extend_environment].
  rewrite !hm_let_rhs_answer_norm_value, !hm_let_rhs_answer_norm_env,
    !hm_let_rhs_answer_norm_eigen.
  rewrite !(hm_let_rhs_answer_norm_free (7, 1) (or_introl eq_refl)).
  cbn [hm_identity hlam hvar hzero hnil term_fold app
     Utils.list_minus filter in_dec variable_eq_dec PeanoNat.Nat.eq_dec].
  reflexivity.
Qed.

(** Лексическое замыкание фактически вычисленной полиморфной схемы. *)
Definition hm_let_rhs_derived_closure : RF.closure :=
  {| RF.closure_binders :=
       option (option (option (option (option (option Empty_set)))));
     RF.closure_clause := hm_let_rhs_derived_scheme;
     RF.closure_env := hm_let_rule_env |}.

(** Для настоящего ответа подзапроса [resume_rule] добавляет вычисленную
    схему только в локальный контекст продолжения; исходный [hm_context]
    и накопленное хранилище ответа сохраняются. *)
Lemma hm_let_rhs_resume_actual :
  RS.resume_rule hm_let_actual_rule_cont hm_let_rhs_binding_answer
    hm_let_rhs_answer_normalizes =
  RS.RLeaf (hm_let_rhs_derived_closure :: hm_context)
    hm_let_rule_env 1 hm_let_rule_continue hm_let_rhs_binding_answer.
Proof.
  unfold RS.resume_rule, hm_let_actual_rule_cont.
  cbn [RS.rr_context RS.rr_binders RS.rr_env RS.rr_level RS.rr_query
    RS.rr_open_premise RS.rr_open_conclusion RS.rr_fresh RS.rr_match_store
    RS.rr_continuation].
  rewrite hm_let_rhs_derive_actual.
  reflexivity.
Qed.

(** Локальный контекст продолжения содержит вычисленную схему и статическую
    программу; он не содержит внутренней гипотезы лямбды правой части. *)
Definition hm_let_body_context : RF.context :=
  hm_let_rhs_derived_closure :: hm_context.

(** Runtime-атом типизации тела [id] после раскрытия лексических имён. *)
Definition hm_let_body_target : runtime_term :=
  args3 (LVar (2, 0)) (hcons (EVar (5, 1)) (LVar (3, 0))) (LVar (4, 0)).

(** Сам лист продолжения передаёт этот атом механизму выбора клауз. *)
Lemma hm_let_body_atom_step :
  RS.step
    (RS.RLeaf hm_let_body_context hm_let_rule_env 1 hm_let_rule_continue
      hm_let_rhs_binding_answer)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_let_body_context hm_let_body_context 1 hm_typeof
        hm_let_body_target hm_let_rhs_binding_answer)).
Proof. apply RS.Step_atom. reflexivity. Qed.

(** Имена [20], [21], [22] выделяются программными кванторами [type_var]
    в настоящем состоянии продолжения на уровне один. *)
Definition hm_let_body_var_env :
    environment (option (option (option Empty_set))) :=
  extend_environment (LVar (22, 1))
    (extend_environment (LVar (21, 1))
      (extend_environment (LVar (20, 1)) closed_environment)).

(** Состояние после открытия кванторов сохраняет ответ правой части. *)
Definition hm_let_body_var_fresh : state :=
  {| store := store hm_let_rhs_binding_answer; next_id := 23 |}.

(** Выбранная клауза переменной открывается реальными переходами. *)
Lemma hm_let_body_open_var :
  RS.tree_reaches
    (RS.RBackchain hm_let_body_context closed_environment 1 type_var hm_typeof
      hm_let_body_target hm_let_rhs_binding_answer)
    (RS.RBackchain hm_let_body_context hm_let_body_var_env 1
      (RF.DImplies hm_identity_var_body hm_typeof hm_identity_var_head)
      hm_typeof hm_let_body_target hm_let_body_var_fresh).
Proof.
  unfold type_var, hm_let_body_var_env, hm_let_body_var_fresh,
    hm_identity_var_body, hm_identity_var_head, hm_let_rhs_binding_answer,
    hm_let_rhs_zero_answer, hm_let_rhs_zero_fresh.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Хранилище после унификации головы клаузы переменной в теле [let]. *)
Definition hm_let_body_var_head_state : state :=
  put (22, 1) (LVar (0, 0))
    (put (21, 1) (hcons (EVar (5, 1)) hnil)
      (put (20, 1) hzero hm_let_body_var_fresh)).

(** Вычисление конкретного поиска записи в неизменном фрейме [let]
    и добавленных поверх него конечных обновлениях. *)
Ltac hm_let_concrete_lookup :=
  unfold hm_let_body_var_fresh, hm_let_rhs_binding_answer,
    hm_let_rhs_zero_answer, hm_let_rhs_zero_fresh, hm_let_rhs_lookup_state,
    hm_let_rhs_var_head_state, hm_let_rhs_var_fresh, hm_let_rhs_eigen_state,
    hm_let_rhs_arrow_state, hm_let_rhs_eq_state, hm_let_rhs_head_state,
    hm_let_rhs_lam_fresh, hm_let_actual_prepared_state, hm_let_rule_state,
    hm_let_clause_head_state, hm_let_clause_fresh;
  cbn [put store];
  repeat rewrite StoreImpl.lookup_set_neq by discriminate;
  first [apply StoreImpl.lookup_set_eq | apply StoreImpl.lookup_empty].

(** Унификация головы [type_var] с фактической целью тела [let]. *)
Lemma hm_let_body_var_head_unify :
  unify [(apply_bound_env hm_let_body_var_env hm_identity_var_head,
          hm_let_body_target)]
    hm_let_body_var_fresh (Some hm_let_body_var_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_let_rhs_answer_normalizes.
  - unfold hm_let_body_var_env, hm_identity_var_head, hm_let_body_target,
      args3, hvar, v0, v1, v2.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_let_concrete_lookup. }
      { unfold hvar. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free; hm_let_concrete_lookup. }
    { unfold hzero; constructor. }
    eapply Unify_left_success with (u := hzero) (s' := hm_let_body_var_fresh).
    { discriminate. }
    { unfold hzero. eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_let_concrete_lookup. }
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
        { hm_let_concrete_lookup. }
        { unfold hnil. constructor. } }
      { unfold hnil. constructor. } }
    eapply Unify_walk.
    { apply Walk_free; hm_let_concrete_lookup. }
    { eapply Walk_bound.
      { hm_let_concrete_lookup. }
      { apply Walk_free; hm_let_concrete_lookup. } }
    eapply Unify_left_success with (u := LVar (0, 0)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free; hm_let_concrete_lookup. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    unfold hm_let_body_var_head_state. constructor.
Qed.

(** Настоящий шаг клаузы переменной продолжения использует доказанную
    унификацию, включая разыменование выходного типа [(0,0)]. *)
Lemma hm_let_body_var_head_step :
  RS.step
    (RS.RBackchain hm_let_body_context hm_let_body_var_env 1
      (RF.DImplies hm_identity_var_body hm_typeof hm_identity_var_head)
      hm_typeof hm_let_body_target hm_let_body_var_fresh)
    RS.RTick
    (RS.RRunning
      (RS.RLeaf hm_let_body_context hm_let_body_var_env 1
        hm_identity_var_body hm_let_body_var_head_state)).
Proof.
  eapply RS.Step_back_implies_success; [reflexivity|].
  exact hm_let_body_var_head_unify.
Qed.

(** При инстанцировании схемы переменная [(26,1)] понижается новым
    псевдонимом [(27,0)], если оба имени свободны и счётчик равен [27].
    Повторное вхождение использует тот же псевдоним, а не создаёт второй. *)
Lemma hm_let_lower_polymorphic_arrow : forall s,
  next_id s = 27 ->
  StoreImpl.lookup (26, 1) (store s) = None ->
  StoreImpl.lookup (27, 0) (store s) = None ->
  lower (0, 0) (tarrow (LVar (26, 1)) (LVar (26, 1))) s
    (Some (tarrow (LVar (27, 0)) (LVar (27, 0)),
      put (26, 1) (LVar (27, 0))
        {| store := store s; next_id := 28 |})).
Proof.
  intros s Next Free26 Free27. unfold tarrow.
  eapply Lower_walk; [constructor|].
  eapply Lower_pair_success.
  { eapply Lower_walk; constructor. }
  eapply Lower_walk; [constructor|].
  eapply Lower_pair_success with (a' := LVar (27, 0))
    (s' := put (26, 1) (LVar (27, 0))
      {| store := store s; next_id := 28 |}).
  { eapply Lower_walk.
    { apply Walk_free; exact Free26. }
    pose proof (Lower_younger (0, 0) (26, 1) s
      ltac:(discriminate) ltac:(simpl; lia)) as H.
    cbn [fresh] in H. rewrite Next in H. exact H. }
  eapply Lower_walk.
  { eapply Walk_bound.
    { cbn [put store]. apply StoreImpl.lookup_set_eq. }
    { apply Walk_free. cbn [put store].
      rewrite StoreImpl.lookup_set_neq by discriminate. exact Free27. } }
  apply Lower_variable; [discriminate|simpl; lia].
Qed.

(** Продолжение после фактического ответа подзапроса корректно: это
    следствие структурной корректности правила и конкретной конечной выдачи. *)
Lemma hm_let_body_leaf_wf :
  RS.leaf_wf hm_let_body_context hm_let_rule_env 1 hm_let_rule_continue
    hm_let_rhs_binding_answer.
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_let_rhs_query_emits) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.rule_product_fair_ready_of_structural
    1 _ _ hm_let_actual_product_structural u Reach
    hm_let_rhs_binding_answer next Step hm_let_rhs_answer_normalizes) as Ready.
  pose proof (proj1 Ready _ (RS.Reaches_refl _)) as W.
  rewrite hm_let_rhs_resume_actual in W. exact W.
Qed.

(** Программная клауза переменной доступна в контексте продолжения [let]. *)
Lemma hm_let_body_var_member : In hm_var_closure hm_let_body_context.
Proof.
  unfold hm_let_body_context, hm_context, hm_program, hm_var_closure.
  simpl. auto 10.
Qed.

(** Выбранная обратная цепочка переменной корректна для настоящего
    состояния продолжения. *)
Lemma hm_let_body_var_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_let_body_context closed_environment 1 type_var hm_typeof
      hm_let_body_target hm_let_rhs_binding_answer).
Proof.
  simpl. split.
  - eapply hm_select_member_backchain_wf
      with (remaining := hm_let_body_context) (c := hm_var_closure).
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_let_body_leaf_wf.
      * reflexivity.
    + exact hm_let_body_var_member.
  - simpl. lia.
Qed.

(** Существующее имя [(23,1)] сохраняется в лексическом окружении поиска. *)
Definition hm_let_body_lookup_env :=
  extend_environment (LVar (23, 1)) hm_let_body_var_env.

(** Состояние после выделения имени для поиска индекса. *)
Definition hm_let_body_lookup_state : state :=
  {| store := store hm_let_body_var_head_state; next_id := 24 |}.

(** Продолжение связывания использует тот же контекст и то же имя. *)
Definition hm_let_body_lookup_cont : RS.continuation :=
  {| RS.rcont_context := hm_let_body_context;
     RS.rcont_binders := option (option (option (option Empty_set)));
     RS.rcont_env := hm_let_body_lookup_env;
     RS.rcont_level := 1;
     RS.rcont_goal := hm_identity_binding_goal |}.

(** Выбранная цепочка переменной достигает реального произведения поиска
    имени и обращения к полиморфной схеме. *)
Lemma hm_let_body_var_to_lookup :
  RS.tree_reaches
    (RS.RBackchain hm_let_body_context closed_environment 1 type_var hm_typeof
      hm_let_body_target hm_let_rhs_binding_answer)
    (RS.RProduct
      (RS.RLeaf hm_let_body_context hm_let_body_lookup_env 1
        hm_identity_lookup_goal hm_let_body_lookup_state)
      hm_let_body_lookup_cont).
Proof.
  eapply RuleSearch.tree_reaches_trans.
  - exact hm_let_body_open_var.
  - eapply RS.Reaches_step; [exact hm_let_body_var_head_step|].
    unfold hm_identity_var_body, hm_let_body_lookup_env,
      hm_let_body_lookup_state, hm_identity_lookup_goal,
      hm_let_body_lookup_cont, hm_identity_binding_goal.
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_and|].
    apply RS.Reaches_refl.
Qed.

(** Нормализуемость фактического хранилища при начале поиска. *)
Lemma hm_let_body_lookup_normalizes :
  store_normalizes (store hm_let_body_lookup_state).
Proof.
  pose proof (hm_structural_reaches _ _ 1 hm_let_body_var_to_lookup
    hm_let_body_var_structural) as W.
  destruct W as [n [_ [Left _]]].
  destruct Left as [L _].
  destruct L as [[_ [N _]] _]. exact N.
Qed.

(** Runtime-атом поиска в теле [let]. *)
Definition hm_let_body_lookup_target : runtime_term :=
  args3 (LVar (20, 1)) (LVar (21, 1)) (LVar (23, 1)).

(** Два свежих программных имени головы [lookup_zero]. *)
Definition hm_let_body_zero_env :
    environment (option (option Empty_set)) :=
  extend_environment (LVar (25, 1))
    (extend_environment (LVar (24, 1)) closed_environment).

(** Состояние после кванторов нулевого поиска. *)
Definition hm_let_body_zero_fresh : state :=
  {| store := store hm_let_body_lookup_state; next_id := 26 |}.

(** Ответ поиска связывает целевое имя с внешним eigen-параметром [let]. *)
Definition hm_let_body_zero_answer : state :=
  put (23, 1) (EVar (5, 1))
    (put (25, 1) hnil
      (put (24, 1) (EVar (5, 1)) hm_let_body_zero_fresh)).

(** Вычисление поиска в конкретном хранилище продолжения и его фрейме. *)
Ltac hm_let_body_lookup_solve :=
  unfold hm_let_body_zero_fresh, hm_let_body_lookup_state,
    hm_let_body_var_head_state;
  hm_let_concrete_lookup.

(** Полная унификация головы нулевого поиска в продолжении [let]. *)
Lemma hm_let_body_zero_unify :
  unify [(apply_bound_env hm_let_body_zero_env hm_identity_zero_head,
          hm_let_body_lookup_target)]
    hm_let_body_zero_fresh (Some hm_let_body_zero_answer).
Proof.
  split.
  - apply store_normalizes_normal_work. exact hm_let_body_lookup_normalizes.
  - unfold hm_let_body_zero_env, hm_identity_zero_head,
      hm_let_body_lookup_target, args3, hzero, hcons, v0, v1.
    cbn [apply_bound_env extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_let_body_lookup_solve. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { hm_let_body_lookup_solve. }
      { unfold hcons. constructor. } }
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free; hm_let_body_lookup_solve. }
    { constructor. }
    eapply Unify_left_success with (u := EVar (5, 1))
      (s' := hm_let_body_zero_fresh).
    { discriminate. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
    eapply Unify_walk.
    { apply Walk_free; hm_let_body_lookup_solve. }
    { unfold hnil; constructor. }
    eapply Unify_left_success with (u := hnil).
    { discriminate. }
    { unfold hnil. eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { eapply Walk_bound.
      { cbn [put store]. rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    { apply Walk_free; hm_let_body_lookup_solve. }
    eapply Unify_right_success with (u := EVar (5, 1)).
    { exact I. }
    { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
    unfold hm_let_body_zero_answer. constructor.
Qed.

(** Конечный сертификат конкретной ветви нулевого поиска. *)
Lemma hm_let_body_zero_backchain_certificate :
  RuleReductionCertificateFinite.finite_certificate
    (RS.RBackchain hm_let_body_context closed_environment 1 lookup_zero
      hm_lookup hm_let_body_lookup_target hm_let_body_lookup_state)
    hm_let_body_zero_answer.
Proof.
  unfold lookup_zero.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  apply RuleReductionCertificateConstructors.certificate_back_forall.
  eapply RuleReductionCertificateFinite.Cert_back_answer.
  eapply RS.Step_back_atom_success; [reflexivity|].
  exact hm_let_body_zero_unify.
Qed.

(** Нулевая клауза поиска присутствует в полном контексте продолжения. *)
Lemma hm_let_body_zero_member :
  In hm_lookup_zero_closure hm_let_body_context.
Proof.
  unfold hm_let_body_context, hm_context, hm_program,
    hm_lookup_zero_closure. simpl. auto 10.
Qed.

(** Левый лист достигнутого произведения структурно корректен. *)
Lemma hm_let_body_lookup_leaf_wf :
  RS.leaf_wf hm_let_body_context hm_let_body_lookup_env 1
    hm_identity_lookup_goal hm_let_body_lookup_state.
Proof.
  pose proof (hm_structural_reaches _ _ 1 hm_let_body_var_to_lookup
    hm_let_body_var_structural) as W.
  destruct W as [n [_ [[L _] _]]]. exact L.
Qed.

(** Справедливый выбор даёт конечный сертификат поиска из реального листа. *)
Lemma hm_let_body_lookup_leaf_certificate :
  RuleReductionCertificateFinite.finite_certificate
    (RS.RLeaf hm_let_body_context hm_let_body_lookup_env 1
      hm_identity_lookup_goal hm_let_body_lookup_state)
    hm_let_body_zero_answer.
Proof.
  unfold hm_identity_lookup_goal, lookup.
  eapply RuleReductionCertificateConstructors.certificate_atom_member
    with (c := hm_lookup_zero_closure).
  - exact hm_let_body_lookup_leaf_wf.
  - exact hm_let_body_zero_member.
  - change (RuleReductionCertificateFinite.finite_certificate
      (RS.RBackchain hm_let_body_context closed_environment 1 lookup_zero
        hm_lookup hm_let_body_lookup_target hm_let_body_lookup_state)
      hm_let_body_zero_answer).
    exact hm_let_body_zero_backchain_certificate.
Qed.

(** Фактический лист поиска выдаёт имя внешнего параметра за конечное время. *)
Lemma hm_let_body_lookup_leaf_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_let_body_context hm_let_body_lookup_env 1
      hm_identity_lookup_goal hm_let_body_lookup_state)
    hm_let_body_zero_answer.
Proof.
  apply RuleReductionCertificateFinite.finite_certificate_emits.
  exact hm_let_body_lookup_leaf_certificate.
Qed.

(** Ответ реального поиска сохраняет нормализуемость хранилища. *)
Lemma hm_let_body_zero_answer_normalizes :
  store_normalizes (store hm_let_body_zero_answer).
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_let_body_lookup_leaf_emits) as [u [next [R Step]]].
  assert (W : RuleSearchInvariants.tree_structural 1 u).
  { eapply hm_structural_reaches; [exact R|].
    simpl. split; [exact hm_let_body_lookup_leaf_wf|simpl; lia]. }
  pose proof (proj2 (RuleSearchInvariants.structural_step _ _ _ 1 W Step))
    as Safe.
  destruct Safe as [[_ [N _]] _]. exact N.
Qed.

(** Состояние после раскрытия квантора производной схемы. *)
Definition hm_let_body_scheme_fresh : state :=
  {| store := store hm_let_body_zero_answer; next_id := 27 |}.

(** Результат понижения экземпляра схемы к уровню исходного типа. *)
Definition hm_let_body_lowered_state : state :=
  put (26, 1) (LVar (27, 0))
    {| store := store hm_let_body_scheme_fresh; next_id := 28 |}.

(** Окончательное состояние связывает исходный тип с экземпляром схемы. *)
Definition hm_let_body_answer : state :=
  put (0, 0) (tarrow (LVar (27, 0)) (LVar (27, 0)))
    hm_let_body_lowered_state.

(** Понижение применимо именно к достигнутому хранилищу, без гипотез о
    свежести имён: обе проверки вычисляются по конкретным обновлениям. *)
Lemma hm_let_body_actual_lower :
  lower (0, 0) (tarrow (LVar (26, 1)) (LVar (26, 1)))
    hm_let_body_scheme_fresh
    (Some (tarrow (LVar (27, 0)) (LVar (27, 0)),
      hm_let_body_lowered_state)).
Proof.
  unfold hm_let_body_lowered_state.
  apply hm_let_lower_polymorphic_arrow.
  - reflexivity.
  - unfold hm_let_body_scheme_fresh, hm_let_body_zero_answer.
    hm_let_body_lookup_solve.
  - unfold hm_let_body_scheme_fresh, hm_let_body_zero_answer.
    hm_let_body_lookup_solve.
Qed.

(** Унификация экземпляра схемы с найденным именем и выходным типом. *)
Lemma hm_let_body_scheme_unify :
  unify [(Con (EVar (5, 1))
              (tarrow (LVar (26, 1)) (LVar (26, 1))),
          Con (LVar (23, 1)) (LVar (22, 1)))]
    hm_let_body_scheme_fresh (Some hm_let_body_answer).
Proof.
  split.
  - apply store_normalizes_normal_work.
    exact hm_let_body_zero_answer_normalizes.
  - eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { constructor. }
    { eapply Walk_bound.
      { unfold hm_let_body_scheme_fresh, hm_let_body_zero_answer.
        cbn [put store]. apply StoreImpl.lookup_set_eq. }
      { constructor. } }
    apply Unify_equal.
    eapply Unify_walk.
    { unfold tarrow. constructor. }
    { eapply Walk_bound.
      { unfold hm_let_body_scheme_fresh, hm_let_body_zero_answer.
        hm_let_body_lookup_solve. }
      { apply Walk_free.
        unfold hm_let_body_scheme_fresh, hm_let_body_zero_answer.
        hm_let_body_lookup_solve. } }
    eapply Unify_right_success
      with (u := tarrow (LVar (27, 0)) (LVar (27, 0)))
           (s' := hm_let_body_lowered_state).
    { exact I. }
    { exact hm_let_body_actual_lower. }
    unfold hm_let_body_answer. constructor.
Qed.

(** Выбранная полиморфная гипотеза раскрывает квантор и выдаёт
    вычисленное состояние. *)
Lemma hm_let_body_scheme_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_let_body_context hm_let_rule_env 1
      hm_let_rhs_derived_scheme hm_binding
      (Con (LVar (23, 1)) (LVar (22, 1))) hm_let_body_zero_answer)
    hm_let_body_answer.
Proof.
  unfold hm_let_rhs_derived_scheme.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RS.Step_back_forall.
  - eapply RuleReductionSyntacticTrace.Emits_answer.
    eapply RS.Step_back_atom_success; [reflexivity|].
    exact hm_let_body_scheme_unify.
Qed.

(** Структурная корректность произведения поиска и связывания. *)
Lemma hm_let_body_product_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RProduct
      (RS.RLeaf hm_let_body_context hm_let_body_lookup_env 1
        hm_identity_lookup_goal hm_let_body_lookup_state)
      hm_let_body_lookup_cont).
Proof.
  eapply hm_structural_reaches.
  - exact hm_let_body_var_to_lookup.
  - exact hm_let_body_var_structural.
Qed.

(** После найденного имени продолжение связывания структурно корректно. *)
Lemma hm_let_body_binding_leaf_wf :
  RS.leaf_wf hm_let_body_context hm_let_body_lookup_env 1
    hm_identity_binding_goal hm_let_body_zero_answer.
Proof.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _
    hm_let_body_lookup_leaf_emits) as [u [next [Reach Step]]].
  pose proof (RuleSearchScheduling.product_fair_ready_of_structural
    1 _ _ hm_let_body_product_structural u Reach
    hm_let_body_zero_answer next Step) as Ready.
  pose proof (proj1 Ready _ (RS.Reaches_refl _)) as W.
  exact W.
Qed.

(** Первый элемент локального контекста продолжения даёт ответ связывания. *)
Lemma hm_let_body_binding_leaf_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_let_body_context hm_let_body_lookup_env 1
      hm_identity_binding_goal hm_let_body_zero_answer)
    hm_let_body_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. reflexivity.
  - eapply hm_select_member_emits with (c := hm_let_rhs_derived_closure).
    + unfold hm_let_body_context. simpl. auto.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_let_body_binding_leaf_wf.
      * reflexivity.
    + exact hm_let_body_scheme_backchain_emits.
Qed.

(** Произведение поиска имени и обращения к схеме выдаёт общий ответ. *)
Lemma hm_let_body_product_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RProduct
      (RS.RLeaf hm_let_body_context hm_let_body_lookup_env 1
        hm_identity_lookup_goal hm_let_body_lookup_state)
      hm_let_body_lookup_cont)
    hm_let_body_answer.
Proof.
  eapply RuleReductionCertificateFinite.finite_product_emits
    with (mid := hm_let_body_zero_answer).
  - exact hm_let_body_lookup_leaf_emits.
  - eapply RuleSearchScheduling.product_fair_ready_of_structural.
    exact hm_let_body_product_structural.
  - exact hm_let_body_binding_leaf_emits.
Qed.

(** Выбранная клауза переменной выдаёт ответ тела [let]. *)
Lemma hm_let_body_var_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_let_body_context closed_environment 1 type_var hm_typeof
      hm_let_body_target hm_let_rhs_binding_answer)
    hm_let_body_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_let_body_var_to_lookup.
  - exact hm_let_body_product_emits.
Qed.

(** Настоящее продолжение [resume_rule] выдаёт конечный ответ. *)
Theorem hm_let_body_resume_emits :
  RuleReductionSyntacticTrace.emits
    (RS.resume_rule hm_let_actual_rule_cont hm_let_rhs_binding_answer
      hm_let_rhs_answer_normalizes)
    hm_let_body_answer.
Proof.
  rewrite hm_let_rhs_resume_actual.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - exact hm_let_body_atom_step.
  - eapply hm_select_member_emits with (c := hm_var_closure).
    + exact hm_let_body_var_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_let_body_leaf_wf.
      * reflexivity.
    + exact hm_let_body_var_backchain_emits.
Qed.

(** Справедливое произведение правила соединяет фактический ответ правой
    части с выдачей его вычисленного продолжения. *)
Theorem hm_let_actual_product_emits :
  RuleReductionSyntacticTrace.emits hm_let_actual_product hm_let_body_answer.
Proof.
  unfold hm_let_actual_product.
  eapply RuleReductionCertificateFinite.finite_rule_product_emits
    with (mid := hm_let_rhs_binding_answer)
         (bound := 1) (S := hm_let_rhs_answer_normalizes).
  - exact hm_let_rhs_query_emits.
  - exact hm_let_actual_product_structural.
  - exact hm_let_body_resume_emits.
Qed.

(** Выбранная корневая клауза [type_let] выдаёт конкретное состояние. *)
Lemma hm_let_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_context closed_environment 0 type_let hm_typeof
      hm_let_identity_target hm_identity_initial)
    hm_let_body_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_let_backchain_to_product.
  - exact hm_let_actual_product_emits.
Qed.

(** Исходный запрос [let id = λx.x in id] действительно выдаёт ответ. *)
Theorem hm_let_identity_query_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_context closed_environment 0 hm_let_identity_query
      hm_identity_initial)
    hm_let_body_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - exact hm_let_identity_atom_step.
  - eapply hm_select_member_emits with (c := hm_let_closure).
    + exact hm_let_closure_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_let_identity_leaf_wf.
      * reflexivity.
    + exact hm_let_backchain_emits.
Qed.

(** Выходной тип корневого ответа нормализуется к [α → α] для свободного
    псевдонима [(27,0)], созданного при понижении экземпляра схемы. *)
Lemma hm_let_body_answer_normal :
  normal (store hm_let_body_answer) (LVar (0, 0))
    (tarrow (LVar (27, 0)) (LVar (27, 0))).
Proof.
  unfold tarrow.
  eapply Normal_pair.
  - eapply Walk_bound.
    + unfold hm_let_body_answer. cbn [put store].
      apply StoreImpl.lookup_set_eq.
    + constructor.
  - apply Normal_constant; constructor.
  - eapply Normal_pair; [constructor| |];
      apply Normal_variable, Walk_free;
      unfold hm_let_body_answer, hm_let_body_lowered_state,
        hm_let_body_scheme_fresh, hm_let_body_zero_answer;
      hm_let_body_lookup_solve.
Qed.

(** Существует фактический поток корневого запроса, содержащий ответ
    с типом [α → α]; завершение остальных ветвей не требуется. *)
Theorem hm_let_identity_query_stream_answer :
  exists tr,
    RS.executes
      (RS.RRunning
        (RS.RLeaf hm_context closed_environment 0 hm_let_identity_query
          hm_identity_initial)) tr /\
    in_stream (RS.RAnswer hm_let_body_answer) tr /\
    normal (store hm_let_body_answer) (LVar (0, 0))
      (tarrow (LVar (27, 0)) (LVar (27, 0))).
Proof.
  destruct (RuleSearchScheduling.structural_execution_exists
    (RS.RLeaf hm_context closed_environment 0 hm_let_identity_query
      hm_identity_initial) 1) as [tr Exec].
  - simpl. split; [exact hm_let_identity_leaf_wf|simpl; lia].
  - exists tr. split; [exact Exec|]. split.
    + eapply RuleReductionSyntacticStreamBridge.emits_in_stream.
      * exact hm_let_identity_query_emits.
      * exact Exec.
    + exact hm_let_body_answer_normal.
Qed.

Print Assumptions hm_let_identity_atom_step.
Print Assumptions hm_let_open_clause.
Print Assumptions hm_let_clause_head_unify.
Print Assumptions hm_let_backchain_to_prepare.
Print Assumptions hm_let_closure_member.
Print Assumptions hm_let_identity_leaf_wf.
Print Assumptions hm_let_backchain_structural.
Print Assumptions hm_let_prepare_structural.
Print Assumptions hm_let_rule_state_normalizes.
Print Assumptions hm_let_rule_norm_value.
Print Assumptions hm_let_rule_norm_env.
Print Assumptions hm_let_rule_norm_fresh.
Print Assumptions hm_let_actual_prepare.
Print Assumptions hm_let_actual_prepare_step.
Print Assumptions hm_let_backchain_to_product.
Print Assumptions hm_let_actual_query_instantiated.
Print Assumptions hm_let_rhs_atom_step.
Print Assumptions hm_let_rhs_open_lam.
Print Assumptions hm_let_rhs_head_unify.
Print Assumptions hm_let_rhs_backchain_to_lam_body.
Print Assumptions hm_let_actual_product_structural.
Print Assumptions hm_let_rhs_leaf_wf.
Print Assumptions hm_let_rhs_backchain_structural.
Print Assumptions hm_let_rhs_head_normalizes.
Print Assumptions hm_let_rhs_arrow_unify.
Print Assumptions hm_let_rhs_to_variable.
Print Assumptions hm_normal_form_constant.
Print Assumptions hm_context_free_support_empty.
Print Assumptions hm_derive_ctx_static_context.
Print Assumptions hm_let_rhs_variable_atom_step.
Print Assumptions hm_let_rhs_variable_structural.
Print Assumptions hm_let_rhs_var_fresh_normalizes.
Print Assumptions hm_let_rhs_open_var.
Print Assumptions hm_let_rhs_var_head_unify.
Print Assumptions hm_let_rhs_var_head_step.
Print Assumptions hm_let_rhs_var_to_lookup.
Print Assumptions hm_let_rhs_var_member.
Print Assumptions hm_let_rhs_var_backchain_structural.
Print Assumptions hm_let_rhs_lookup_normalizes.
Print Assumptions hm_let_rhs_zero_unify.
Print Assumptions hm_let_rhs_zero_backchain_emits.
Print Assumptions hm_let_rhs_zero_backchain_certificate.
Print Assumptions hm_let_rhs_zero_member.
Print Assumptions hm_let_rhs_lookup_leaf_wf.
Print Assumptions hm_let_rhs_lookup_leaf_certificate.
Print Assumptions hm_let_rhs_lookup_leaf_emits.
Print Assumptions hm_let_rhs_zero_answer_normalizes.
Print Assumptions hm_let_rhs_binding_unify.
Print Assumptions hm_let_rhs_binding_backchain_answer.
Print Assumptions hm_let_rhs_binding_leaf_emits.
Print Assumptions hm_let_rhs_lookup_product_structural.
Print Assumptions hm_let_rhs_lookup_product_emits.
Print Assumptions hm_let_rhs_var_backchain_emits.
Print Assumptions hm_let_rhs_variable_emits.
Print Assumptions hm_let_rhs_lam_backchain_emits.
Print Assumptions hm_let_rhs_query_emits.
Print Assumptions hm_let_rhs_answer_normalizes.
Print Assumptions hm_let_rhs_answer_normal.
Print Assumptions hm_let_rhs_answer_norm_value.
Print Assumptions hm_let_rhs_answer_norm_env.
Print Assumptions hm_let_rhs_answer_norm_free.
Print Assumptions hm_let_rhs_answer_norm_type.
Print Assumptions hm_let_rhs_answer_norm_eigen.
Print Assumptions hm_let_rhs_derive_actual.
Print Assumptions hm_let_rhs_forward_captured_empty.
Print Assumptions hm_let_rhs_resume_actual.
Print Assumptions hm_let_body_atom_step.
Print Assumptions hm_let_body_open_var.
Print Assumptions hm_let_body_var_head_unify.
Print Assumptions hm_let_body_var_head_step.
Print Assumptions hm_let_lower_polymorphic_arrow.
Print Assumptions hm_let_body_leaf_wf.
Print Assumptions hm_let_body_var_member.
Print Assumptions hm_let_body_var_structural.
Print Assumptions hm_let_body_var_to_lookup.
Print Assumptions hm_let_body_lookup_normalizes.
Print Assumptions hm_let_body_zero_unify.
Print Assumptions hm_let_body_lookup_leaf_emits.
Print Assumptions hm_let_body_zero_answer_normalizes.
Print Assumptions hm_let_body_actual_lower.
Print Assumptions hm_let_body_scheme_unify.
Print Assumptions hm_let_body_scheme_backchain_emits.
Print Assumptions hm_let_body_binding_leaf_emits.
Print Assumptions hm_let_body_resume_emits.
Print Assumptions hm_let_actual_product_emits.
Print Assumptions hm_let_identity_query_emits.
Print Assumptions hm_let_body_answer_normal.
Print Assumptions hm_let_identity_query_stream_answer.
