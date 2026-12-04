From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalReplay
  HM.Constraints.HMConstraintsInduction
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Фокусирование программных клауз: переменная

    Структурная связность ещё не назначает значения слотам раскладки.
    Для построения модели уравнений разберём заданные обратные цепочки:
    извлечём свидетелей, подвыводы и оценки их высот и рангов. Начнём
    с переменной, где [lookup] и [binding] связывает один свидетель. *)

(** У клаузы переменной оба дочерних атома имеют один свидетель:
    найденное имя передаётся в [binding]. У них общая высота [k < h],
    а их ранги составляют исходный ранг по [conjunction_rank false].
    Синтаксис индекса, списка имён и типа не ограничивается. *)
Lemma hm_ranked_variable_focus_observe :
    forall h r n level ctx source index names typ,
    ranked_uniform_back h r n level ctx Empty_set
      (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_var))
      hm_typeof
      (apply_bound_env closed_environment (args3 (hvar index) names typ)) ->
    exists k rl rb w,
      k < h /\ r = conjunction_rank false rl rb /\
      runtime_term_wf n level w /\
      ranked_uniform k rl n level ctx Empty_set closed_environment
        (MGAtom hm_lookup (args3 index names w)) /\
      ranked_uniform k rb n level ctx Empty_set closed_environment
        (MGAtom hm_binding (Con w typ)).
Proof.
  intros h r n level ctx source index names typ Back.
  destruct (hm_guarded_spine_body_observe h r n level ctx
    Empty_set (solution_environment source closed_environment)
    (marked_solution_clause source (marked_translate_clause type_var))
    hm_typeof (apply_bound_env closed_environment (args3 (hvar index) names typ))
    Back (fun B env g p head => hm_variable_rule_shape g p head)
    (hm_type_var_guarded_spine source
      (solution_environment source closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body).
  destruct Shape as (idx & ns & ty & Predicate & Goal & HeadShape).
  subst g head. rewrite apply_bound_env_runtime in Head.
  assert (Index : env idx = index).
  { unfold args3, hvar in Head. simpl in Head. now inversion Head. }
  assert (Names : env ns = names).
  { unfold args3 in Head. simpl in Head. now inversion Head. }
  assert (Result : env ty = typ).
  { unfold args3 in Head. simpl in Head. now inversion Head. }
  unfold hm_open_variable_body in Body.
  pose proof (hm_ranked_exists_view_valid k r n level ctx B env _ Body)
    as Exists.
  simpl in Exists. destruct Exists as (he & w & HE & Witness & Both).
  pose proof (hm_ranked_and_view_valid he r n level ctx
    (option B) (extend_environment w env) _ Both) as And.
  simpl in And. destruct And as (hk & rl & rb & HA & Rank & Lookup & Binding).
  exists hk, rl, rb, w. split; [lia|].
  split; [exact Rank|]. split; [exact Witness|]. split.
  - eapply hm_ranked_atom_instantiate_transport; [|exact Lookup].
    rewrite apply_bound_env_runtime. simpl. now rewrite Index, Names.
  - eapply hm_ranked_atom_instantiate_transport; [|exact Binding].
    rewrite apply_bound_env_runtime. simpl. now rewrite Result.
Qed.

(** Несовместимая голова исключается раскрытием именно выбранной
    обратной цепочки, а не предположением о ground выражении. *)
Ltac hm_focus_refute_head shape spine Back source :=
  let B := fresh "B" in
  let env := fresh "env" in
  let g := fresh "g" in
  let head := fresh "head" in
  let k := fresh "k" in
  let Less := fresh "Less" in
  let Shape := fresh "Shape" in
  let Head := fresh "Head" in
  let Body := fresh "Body" in
  destruct (hm_guarded_spine_body_observe _ _ _ _ _ _ _ _ _ _ Back
    (fun B env g p head => shape B g p head)
    (spine source (solution_environment source closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body);
  unfold shape in Shape;
  repeat match type of Shape with
  | exists _, _ => destruct Shape as [? Shape]
  | _ /\ _ => destruct Shape as [? Shape]
  end;
  subst head;
  rewrite apply_bound_env_runtime in Head;
  cbn [apply_bound_env args3 hvar hlam happ hpair hlet hint hbool] in Head;
  discriminate Head.

(** Фокус настоящего вывода переменной в лексическом стеке однозначно
    выбирает её статическую клаузу при заданной лексической корректности.
    Ветви поиска и связывания имеют общий свидетель и общую высоту
    строго меньше высоты входного вывода; ранг входа в точности
    выражается через их ранги. Равенство высот входа и ветвей не нужно. *)
Theorem hm_ranked_variable_typing_observe :
    forall h r n level source names old index typ,
    hm_lexical_stack names old ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 (hvar index) (hm_names names) typ)) ->
    exists k rl rb w,
      k < h /\ r = conjunction_rank false rl rb /\
      runtime_term_wf n level w /\
      ranked_uniform k rl n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_lookup (args3 index (hm_names names) w)) /\
      ranked_uniform k rb n level
        (old ++ marked_solution_context source
          (marked_translate_context hm_context))
        Empty_set closed_environment (MGAtom hm_binding (Con w typ)).
Proof.
  intros h r n level source names old index typ Lexical Derivation.
  destruct (hm_lexical_typeof_program_focus h r n level source [] names old
    Empty_set closed_environment (args3 (hvar index) (hm_names names) typ)
    Lexical ltac:(intros c Member; contradiction) Derivation)
    as (hb & d & Height & Program & Back).
  simpl in Back. unfold hm_typing_clauses in Program. simpl in Program.
  destruct Program as
    [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
    try contradiction; subst d.
  - cbn [type_int marked_translate_clause marked_solution_clause] in Back.
    pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
      as View.
    simpl in View. destruct View as (k & w & _ & _ & Fact).
    pose proof (hm_induction_back_atom_view_valid
      _ _ _ _ _ _ _ _ _ _ Fact) as [_ Head].
    simpl in Head. discriminate.
  - cbn [type_bool marked_translate_clause marked_solution_clause] in Back.
    pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
      as View.
    simpl in View. destruct View as (k & w & _ & _ & Fact).
    pose proof (hm_induction_back_atom_view_valid
      _ _ _ _ _ _ _ _ _ _ Fact) as [_ Head].
    simpl in Head. discriminate.
  - destruct (hm_ranked_variable_focus_observe hb r n level
      (old ++ marked_solution_context source (marked_translate_context hm_context))
      source index (hm_names names) typ Back)
      as (k & rl & rb & w & Less & Rank & Witness & Lookup & Binding).
    exists k, rl, rb, w. split; [lia|].
    split; [exact Rank|]. split; [exact Witness|]. auto.
  - hm_focus_refute_head (@hm_lambda_rule_shape)
      hm_type_lam_guarded_spine Back source.
  - hm_focus_refute_head (@hm_application_rule_shape)
      hm_type_app_guarded_spine Back source.
  - hm_focus_refute_head (@hm_pair_rule_shape)
      hm_type_pair_guarded_spine Back source.
  - hm_focus_refute_head (@hm_let_rule_shape)
      hm_type_let_guarded_spine Back source.
Qed.

(** Целая и булева константы имеют единственный тип в любом фактическом
    ранговом выводе. Выбор клауз и несовместимых голов выполняется один раз
    для обоих потребителей; никаких условий на тип не предполагается. *)
Theorem hm_ranked_constant_typing_observe :
    forall (is_bool : bool) h r n level source names old typ,
    hm_lexical_stack names old ->
    ranked_uniform h r n level
      (old ++ marked_solution_context source
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (if is_bool then hbool else hint) (hm_names names) typ)) ->
    typ = if is_bool then tbool else tint.
Proof.
  intros is_bool h r n level source names old typ Lexical Derivation.
  destruct is_bool; simpl in *;
    destruct (hm_lexical_typeof_program_focus h r n level source [] names old
      Empty_set closed_environment _ Lexical
      ltac:(intros c Member; contradiction) Derivation)
      as (hb & d & Height & Program & Back);
    simpl in Back; unfold hm_typing_clauses in Program; simpl in Program;
    destruct Program as
      [Int|[Bool|[Var|[Lam|[App|[Pair|[Let|Impossible]]]]]]];
    try contradiction; subst d.
  all: try solve [
    cbn [type_int type_bool marked_translate_clause marked_solution_clause]
      in Back;
    pose proof (hm_ranked_back_forall_view_valid _ _ _ _ _ _ _ _ _ _ Back)
      as View;
    simpl in View; destruct View as (k & w & _ & _ & Fact);
    pose proof (hm_induction_back_atom_view_valid
      _ _ _ _ _ _ _ _ _ _ Fact) as [_ Head];
    simpl in Head;
    first [discriminate Head |
      rewrite apply_bound_env_runtime in Head;
      inversion Head; rewrite apply_bound_env_runtime in H1;
      symmetry; exact H1]].
  all: first [
    hm_focus_refute_head (@hm_variable_rule_shape)
      hm_type_var_guarded_spine Back source |
    hm_focus_refute_head (@hm_lambda_rule_shape)
      hm_type_lam_guarded_spine Back source |
    hm_focus_refute_head (@hm_application_rule_shape)
      hm_type_app_guarded_spine Back source |
    hm_focus_refute_head (@hm_pair_rule_shape)
      hm_type_pair_guarded_spine Back source |
    hm_focus_refute_head (@hm_let_rule_shape)
      hm_type_let_guarded_spine Back source].
Qed.
