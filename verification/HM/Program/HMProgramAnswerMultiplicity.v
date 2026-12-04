From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Substitution.SubstitutionNormal
  HM.Program.HMProgram HM.Program.HMProgramAnswerHeads
  HM.Declarative.HMDeclarativeEncoding
  HM.Lexical.HMLexical HM.Lexical.HMLexicalSuppliedFrames
  HM.Lexical.HMLexicalDerived
  Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.RuleSearchAnswerMultiplicity
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge.
Require Rule.RuleFormulas Rule.Search.RuleSearch.

Module RF := RuleFormulas.
Module RS := RuleSearch.

(** * Бюджет ответов программы HM в режиме вывода

    Индукция по наблюдаемому выражению ограничивает число выдач, а не
    число внутренних шагов и не время до завершения.
    Для RHS [let] подготовка сохраняет хранилище и его наблюдения;
    после фактического ответа RHS наблюдения переносятся по расширению
    хранилища, а тело получает производный кадр со свежим ключом.
    Бюджет не утверждает существования ответа. В главе о W полнота даёт
    существование для фиксированного запроса при успехе W и жёстком
    кодировании свободных имён Γ допустимыми на уровне порта
    eigen-листьями; бюджет даёт единственность состояния. *)

(** Одно вхождение [binding] допускает не более одного ответа, когда ключ
    уже установлен, даже если сырой терм ключа — логический порт. *)
Lemma hm_cap_binding : forall keys local B (env : environment B)
    level name typ key s,
  hm_linear_stack keys local ->
  RS.leaf_wf (local ++ hm_context) env level (binding name typ) s ->
  state_observes s (apply_bound_env env name) (EVar key) ->
  tree_cap (RS.RLeaf (local ++ hm_context) env level (binding name typ) s) 1.
Proof.
  intros keys local B env level name typ key s Stack W Obs.
  pose proof (hm_select_locals_binding keys local (local ++ hm_context) level
    _ (apply_bound_env env typ) s key Stack Obs) as Loc.
  pose proof (hm_select_program_binding (local ++ hm_context) level
    (Con (apply_bound_env env name) (apply_bound_env env typ)) s) as Prog.
  pose proof (select_specs_app _ _ _ _ _ _ _ _ _ _ Loc Prog) as Both.
  pose proof (proj1 (spec_atom _ _ _ _ _ _ _ _ _ W Both)) as Cap.
  eapply cap_weaken; [exact Cap|].
  destruct (in_dec variable_eq_dec key keys); lia.
Qed.

(** Пара [lookup] — [binding] переносит в правую цель именно найденный
    жёсткий ключ, не постулируя существование лексической позиции. *)
Lemma hm_cap_var_goals : forall i keys local B (env : environment B) level
    idx names key ty s,
  hm_linear_stack keys local ->
  state_observes s (apply_bound_env env idx) (hm_index i) ->
  state_observes s (apply_bound_env env names) (hm_names keys) ->
  RS.leaf_wf (local ++ hm_context) env level
    (RF.GAnd (lookup idx names key) (binding key ty)) s ->
  tree_cap (RS.RLeaf (local ++ hm_context) env level
    (RF.GAnd (lookup idx names key) (binding key ty)) s) 1.
Proof.
  intros i keys local B env level idx names key ty s Stack Index Names W.
  assert (L : RS.leaf_wf (local ++ hm_context) env level
    (lookup idx names key) s).
  { destruct W as [A [C [D [L R]]]]. exact (conj A (conj C (conj D L))). }
  destruct (hm_spec_lookup i keys keys local B env level idx names key s
    Stack L Index Names) as [Cap Post].
  eapply cap_and; [exact W|intros; exact Cap|].
  intros out E W'. destruct (Post out E) as (k & _ & Obs).
  eapply hm_cap_binding; eassumption.
Qed.

(** Добавление буквального eigen-ключа к наблюдаемому списку имён сохраняет
    форму входного списка. *)
Lemma hm_observes_push_names : forall s key raw keys,
  state_observes s raw (hm_names keys) ->
  state_observes s (hcons (EVar key) raw) (hm_names (key :: keys)).
Proof.
  intros s key raw keys H rho M. cbn [hcons subst_logical hm_names].
  now rewrite (H rho M).
Qed.

(** Все ключи сохранённого списка имеют идентификаторы ниже счётчика,
    даже когда сам операционный аргумент среды — логический порт. *)
Lemma hm_observed_names_fresh : forall s raw keys level,
  RS.state_wf s -> ids_below (next_id s) raw ->
  state_observes s raw (hm_names keys) -> ~ In (next_id s, level) keys.
Proof.
  intros s raw keys level [Fresh [N Scoped]] Raw Obs InK.
  pose proof (normal_ids_below _ _ _ _
    (normal_form_correct (store s) N raw) Fresh Raw) as Bnd.
  assert (Eq : subst_logical (normal_substitution (store s) N) raw =
    normal_form (store s) N raw).
  { eapply instance_normal_substitution.
    - intro x. apply normal_substitution_correct.
    - apply normal_form_correct. }
  rewrite <- Eq in Bnd.
  rewrite (Obs _ (normal_substitution_is_model _ N)) in Bnd.
  unfold ids_below in Bnd. rewrite hm_names_ids in Bnd.
  specialize (Bnd (next_id s)). apply Nat.lt_irrefl in Bnd; [exact Bnd|].
  change (In (fst (next_id s, level)) (map fst keys)).
  now apply in_map.
Qed.

(** Неподходящая голова исключается либо по номеру предиката, либо по
    входному тегу выражения в модели успешного хранилища. *)
Local Ltac hm_type_head_mismatch Expr Names :=
  hm_open_static_clause;
  first [solve [intros ? Bad; discriminate Bad] |
    let U := fresh "Unifies" in
    let W := fresh "MidWf" in
    let Obs := fresh "ObservedHead" in
    let E := fresh "Clash" in
    first [solve [intros ? _ U W;
      pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
        U Expr Names) as [Obs _];
      destruct (state_observes_consistent _ _ _ W Obs) as [? E];
      discriminate E]|
      solve [intros ? _ U W _;
      pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
        U Expr Names) as [Obs _];
      destruct (state_observes_consistent _ _ _ (proj1 W) Obs) as [? E];
      discriminate E]]].

(** Однозначность [typeof] не зависит от вида типового порта:
    рекурсивные цели могут быть проверочными (например, стрелка слева от
    применения). Ограничены только два входа, выражение и список ключей. *)
Theorem hm_typeof_answer_cap : forall expression,
  hm_ground_expression expression ->
  forall keys local B (env : environment B) level e names typ s,
  hm_linear_stack keys local ->
  RS.leaf_wf (local ++ hm_context) env level (typeof e names typ) s ->
  state_observes s (apply_bound_env env e) expression ->
  state_observes s (apply_bound_env env names) (hm_names keys) ->
  tree_cap (RS.RLeaf (local ++ hm_context) env level
    (typeof e names typ) s) 1.
Proof.
  intros e0 Ground.
  induction Ground as [| |i|body G IHB|f x GF IHF GX IHX|
    x y GX IHX GY IHY|value body GV IHV GB IHB];
    intros keys local B env level e names typ s Stack W Expr Names.
  all: enough (H : answer_spec (RS.RLeaf (local ++ hm_context) env level
      (typeof e names typ) s) 1 (fun _ => True)) by exact (proj1 H).
  all: eapply spec_atom; [exact W|].
  all: cbn [apply_bound_env args3].
  all: change 1 with (0 + 1); apply select_specs_app;
    [eapply hm_select_locals_other; [exact Stack|discriminate]|].
  - apply (hm_static_select _ _ _ _ _ _ 0 0 1 0 0 0 0 0 0).
    all: try hm_type_head_mismatch Expr Names.
     hm_open_static_clause. intros out _ U Out. auto.
  - apply (hm_static_select _ _ _ _ _ _ 0 0 0 1 0 0 0 0 0).
    all: try hm_type_head_mismatch Expr Names.
     hm_open_static_clause. intros out _ U Out. auto.
  - apply (hm_static_select _ _ _ _ _ _ 0 0 0 0 1 0 0 0 0).
    all: try hm_type_head_mismatch Expr Names.
     hm_open_static_clause. intros mid _ U W' _.
    pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
      U Expr Names) as [E N].
    split; [|auto].
    eapply cap_exists; [exact W'|]. intro A.
    eapply hm_cap_var_goals with (i := i) (keys := keys);
      [exact Stack| |exact N|exact A].
    intros rho M. specialize (E rho M).
    cbn [apply_bound_env hvar subst_logical] in E. unfold hvar in E.
    now injection E.
  - apply (hm_static_select _ _ _ _ _ _ 0 0 0 0 0 1 0 0 0).
    all: try hm_type_head_mismatch Expr Names.
     hm_open_static_clause. intros mid _ U W' _.
    pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
      U Expr Names) as [E N].
    split; [|auto].
    eapply cap_exists; [exact W'|]. intro A.
    eapply cap_exists; [exact A|]. intro A'.
    eapply cap_and;
      [exact A'|exact (fun L => cap_equation _ _ _ _ _ _ _ L)|].
    intros got Answer A''.
    pose proof (leaf_emits_observes _ _ _ _ _ _ _ _ _ Answer E) as E'.
    pose proof (leaf_emits_observes _ _ _ _ _ _ _ _ _ Answer N) as N'.
    match type of N' with
    | state_observes _ ?raw _ =>
        assert (Fresh : ~ In (next_id got, S level) keys);
        [eapply (hm_observed_names_fresh got raw keys (S level));
            [exact (proj1 A'')| |exact N']|]
    end.
    { apply (proj1 ((proj1 (proj2 (proj2 A''))) (Some (Some (Some None))))). }
    eapply cap_forall; [exact A''|]. intro F.
    eapply cap_implies; [exact F|]. intro K.
    match type of K with
    | RS.leaf_wf (?c :: _) _ _ _ _ =>
      eapply (IHB ((next_id got, S level) :: keys) (c :: local));
        [|exact K| |]
    end.
    + eapply hm_linear_stack_push; [exact Stack|exact Fresh|].
      eapply hm_linear_binder with (b := None).
      * apply hm_binding_fact_binder_keyed.
      * exact I.
      * reflexivity.
    + intros rho Mo. specialize (E' rho Mo).
      cbn [apply_bound_env hlam subst_logical] in E'. unfold hlam in E'.
      now injection E'.
    + apply hm_observes_push_names. exact N'.
  - apply (hm_static_select _ _ _ _ _ _ 0 0 0 0 0 0 1 0 0).
    all: try hm_type_head_mismatch Expr Names.
     hm_open_static_clause. intros mid _ U W' _.
    pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
      U Expr Names) as [E N].
    split; [|auto].
    eapply cap_exists; [exact W'|]. intro A.
    eapply cap_and; [exact A| |].
    + intro L. eapply IHF; [exact Stack|exact L| |exact N].
      intros rho Mo. specialize (E rho Mo).
      cbn [apply_bound_env happ subst_logical] in E. unfold happ in E.
      now injection E.
    + intros got Answer R. eapply IHX; [exact Stack|exact R| |].
      * pose proof (leaf_emits_observes _ _ _ _ _ _ _ _ _ Answer E) as E'.
        intros rho Mo. specialize (E' rho Mo).
        cbn [apply_bound_env happ subst_logical] in E'. unfold happ in E'.
        now injection E'.
      * exact (leaf_emits_observes _ _ _ _ _ _ _ _ _ Answer N).
  - apply (hm_static_select _ _ _ _ _ _ 0 0 0 0 0 0 0 1 0).
    all: try hm_type_head_mismatch Expr Names.
     hm_open_static_clause. intros mid _ U W' _.
    pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
      U Expr Names) as [E N].
    split; [|auto].
    eapply cap_exists; [exact W'|]. intro A.
    eapply cap_exists; [exact A|]. intro A'.
    eapply cap_and;
      [exact A'|exact (fun L => cap_equation _ _ _ _ _ _ _ L)|].
    intros got Answer A''.
    pose proof (leaf_emits_observes _ _ _ _ _ _ _ _ _ Answer E) as E'.
    pose proof (leaf_emits_observes _ _ _ _ _ _ _ _ _ Answer N) as N'.
    eapply cap_and; [exact A''| |].
    + intro L. eapply IHX; [exact Stack|exact L| |exact N'].
      intros rho Mo. specialize (E' rho Mo).
      cbn [apply_bound_env hpair subst_logical] in E'. unfold hpair in E'.
      now injection E'.
    + intros got' Answer' R. eapply IHY; [exact Stack|exact R| |].
      * pose proof (leaf_emits_observes _ _ _ _ _ _ _ _ _ Answer' E') as E''.
        intros rho Mo. specialize (E'' rho Mo).
        cbn [apply_bound_env hpair subst_logical] in E''. unfold hpair in E''.
        now injection E''.
      * exact (leaf_emits_observes _ _ _ _ _ _ _ _ _ Answer' N').
  - apply (hm_static_select _ _ _ _ _ _ 0 0 0 0 0 0 0 0 1).
    all: try hm_type_head_mismatch Expr Names.
     hm_open_static_clause. intros mid _ U W' _.
    pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
      U Expr Names) as [E N].
    split; [|auto].
    match type of N with
    | state_observes _ ?raw _ =>
        assert (Fresh : ~ In (next_id mid, S level) keys);
        [eapply (hm_observed_names_fresh mid raw keys (S level));
            [exact (proj1 W')| |exact N]|]
    end.
    { apply (proj1 ((proj1 (proj2 (proj2 W'))) (Some None))). }
    eapply cap_forall; [exact W'|]. intro A.
    eapply cap_exists; [exact A|]. intro A'.
    eapply cap_rule; [exact A'| |].
    + intros prepared Same Q. eapply IHV; [exact Stack|exact Q| |].
      * intros rho Mo. rewrite Same in Mo. specialize (E rho Mo).
        cbn [apply_bound_env hlet subst_logical] in E. unfold hlet in E.
        now injection E.
      * intros rho Mo. apply N. now rewrite Same in Mo.
    + intros S0 vs a' d' sigma prepared Prep got M Answer.
      cbn zeta. intro K.
      assert (Same : store prepared = store mid).
      { exact (prepare_store_same _ _ _ _ _ _ _ _ _ _ _ _ _ Prep). }
      assert (Ext : lookup_extends (store prepared) (store got)).
      { destruct (emits_reaches _ _ Answer) as (u & c & Reach & Step).
        eapply leaf_answer_lookup_extends; eassumption. }
      rewrite Same in Ext.
      pose proof (state_observes_extend _ _ _ _ Ext E) as E'.
      pose proof (state_observes_extend _ _ _ _ Ext N) as N'.
      match type of K with
      | RS.leaf_wf (?c :: _) _ _ _ _ =>
        eapply (IHB ((next_id mid, S level) :: keys) (c :: local));
          [|exact K| |]
      end.
       * destruct (hm_actual_open_binding _ _ _ _ _ _ 1 _
           (Some None) v0 _ _ _ _ _ Prep) as [u Open].
         eapply hm_linear_stack_push; [exact Stack|exact Fresh|].
         eapply hm_linear_derived with (b := Some None).
         -- rewrite Open. apply hm_binding_fact_binder_keyed.
         -- rewrite Open. exact I.
        -- reflexivity.
      * intros rho Mo. specialize (E' rho Mo).
        cbn [apply_bound_env hlet subst_logical] in E'. unfold hlet in E'.
        now injection E'.
      * apply hm_observes_push_names. exact N'.
Qed.

(** Для HM-кода, заданного до запуска, и предоставленных фактных кадров
    с различными eigen-ключами любое два фактических ответа равны как
    целые состояния, в том числе на разных трассах. Вместе с формой
    кадров достаточно структурной корректности старта; допускается и
    заданный типовой терм. Не требуется ни типизации выражения, ни
    отбора отсортированных ответов, ни завершения поиска. *)
Theorem hm_canonical_typeof_unique_answer :
  forall local keys level E t s out other,
  hm_supplied_frames keys local ->
  RS.leaf_wf (local ++ hm_context) closed_environment level
    (typeof (encode_expr E) (hm_names keys) t) s ->
  let root := RS.RLeaf (local ++ hm_context) closed_environment level
    (typeof (encode_expr E) (hm_names keys) t) s in
  search_answer root out -> search_answer root other -> out = other.
Proof.
  intros local keys level E t s out other Stack W root A B.
  assert (Cap : tree_cap root 1).
  { unfold root. eapply hm_typeof_answer_cap with (keys := keys).
    - exact (encode_expr_ground E).
    - exact (hm_linear_stack_supplied keys local Stack).
    - exact W.
    - rewrite apply_bound_env_runtime. intros rho Mo.
      apply hm_ground_expression_instance, encode_expr_ground.
    - rewrite apply_bound_env_runtime. intros rho Mo. apply hm_names_instance. }
  eapply emits_single_state; [exact Cap| |];
    now apply (proj1 (leaf_search_answer_iff_emits _ _ _ _ _ _ _ W)).
Qed.
