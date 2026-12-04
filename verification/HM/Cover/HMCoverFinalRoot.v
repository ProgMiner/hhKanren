From Stdlib Require Import List.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  Pure.Uniform.PureUniformStructural
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalGroundReflection
  HM.Cover.HMCover HM.Cover.HMCoverCaptured
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.Preparation.RulePreparationSymbolicInterface.

Module SI := RulePreparationSymbolicInterface.

(** * Точное исходное окружение корневого [let] *)

(** Для применения парной индукции к корню необходимо связать сырое
    окружение [let] с закрытым атомом продолжения и формой старого закона.
    Эти факты выводятся из указанных равенств, поглощения и данного
    рангового вывода; ground-форма продолжения не постулируется отдельно
    в соответствующей лемме. *)

(** Поглощение [alpha] моделью [rho] сохраняет раскрытый список имён.
    Доказательство не предполагает ограниченности образов самой [rho]. *)
Lemma hm_cover_root_rho_names :
    forall B (env : environment (hm_cover_let_binders B)) old level
      alpha rho names,
    environment_wf old level env -> guided_absorbs rho alpha ->
    subst_logical alpha (apply_bound_env env v3) = hm_names names ->
    subst_logical rho (apply_bound_env env v3) = hm_names names.
Proof.
  intros B env old level alpha rho names Env Abs Names.
  eapply hm_cover_factor_saved_names with (old := old) (alpha := alpha).
  - cbn [apply_bound_env v3]. exact (proj1 (Env _)).
  - intros x _. exact (Abs x).
  - exact Names.
Qed.

(** Ground-синтаксис тела корневого [let] выводится из самого чистого
    продолжения: старый стек и исходный закон имеют только жёсткие головы
    связываний, а статическая программа остаётся неизменной. *)
Lemma hm_cover_root_continuation_ground :
    forall rho names actual law key value h r n level F typ,
    hm_lexical_stack names actual ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (marked_env law) (marked_body law) ->
    ranked_uniform h r n level
      (law :: actual ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names (key :: names)) typ)) ->
    hm_ground_expression F.
Proof.
  intros rho names actual law key value h r n level F typ Stack Law D.
  assert (Keyed : forall c, In c (law :: actual) ->
    exists k, hm_environment_keyed_tree k (marked_env c) (marked_body c)).
  { intros c [Equal|Used].
    - subst c. exists key. apply hm_lexical_law_keyed with (older := names).
      eapply HMConstraintsExtraction.hm_lexical_law_at_lexical. exact Law.
    - destruct (hm_lexical_stack_keyed names actual Stack c Used) as [k [_ K]].
      now exists k. }
  pose proof (hm_ranked_typeof_ground_reflection h r n level rho
    (law :: actual) Empty_set closed_environment F (hm_names (key :: names))
    typ Keyed D) as Ground.
  now rewrite apply_bound_env_runtime in Ground.
Qed.

(** Продолжение корневого [let] раскрывается в закрытый атом с точно
    расширенным списком имён. Окружение не сравнивается как функция:
    сравниваются только раскрытые аргументы фактического атома. *)
Lemma hm_cover_root_closed_continuation :
    forall B (env : environment (hm_cover_let_binders B)) rho names key
      h r n level source,
    subst_logical rho (apply_bound_env env v3) = hm_names names ->
    env (Some None) = EVar key ->
    ranked_uniform h r n level source _ (solution_environment rho env)
      (marked_solution_goal rho
        (marked_translate_goal (@hm_cover_let_continuation B))) ->
    ranked_uniform h r n level source Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (subst_logical rho (apply_bound_env env v4)) (hm_names (key :: names))
          (subst_logical rho (apply_bound_env env v2)))).
Proof.
  intros B env rho names key h r n level source Names Key D.
  cbn [hm_cover_let_continuation marked_translate_goal marked_solution_goal
    typeof] in D.
  eapply hm_ranked_atom_instantiate_transport; [|exact D].
  unfold args3. cbn [solution_term apply_bound_env].
  rewrite !apply_bound_env_solution_term.
  rewrite !apply_bound_env_runtime.
  cbn [apply_bound_env v1 v2 v3 v4 hcons subst_logical hm_names] in *.
  rewrite Key. cbn [subst_logical].
  rewrite Names. reflexivity.
Qed.

(** Действительный охраняемый закон источника хранит заданный ground RHS и
    ровно сохранённые старые имена. Ключ читается через решённое окружение,
    а тело закона не предполагается выведенным. *)
Lemma hm_cover_root_source_law_at :
    forall B (env : environment (hm_cover_let_binders B)) old level
      alpha rho names key value,
    environment_wf old level env -> guided_absorbs rho alpha ->
    subst_logical alpha (apply_bound_env env v3) = hm_names names ->
    subst_logical rho (apply_bound_env env v5) = value ->
    hm_ground_expression value -> env (Some None) = EVar key ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (solution_environment rho env)
      (marked_solution_clause rho
        (marked_law 1 (marked_translate_goal (@hm_cover_let_premise B))
          (marked_translate_clause (@hm_cover_let_binding B)))).
Proof.
  intros B env old level alpha rho names key value Env Abs Names Value Ground Key.
  pose proof (hm_cover_root_rho_names B env old level alpha rho names
    Env Abs Names) as RhoNames.
  cbn [HMConstraintsExtraction.hm_lexical_law_at marked_solution_clause
    marked_law marked_guard_close marked_guard marked_translate_goal
    marked_translate_clause hm_cover_let_premise hm_cover_let_binding
    typeof binding_fact args3 solution_term v0 v2 v4 v6].
  split; [exact Ground|]. intros w.
  cbn [hm_lexical_law_instance marked_solution_goal hm_lexical_law_query
    apply_bound_env args3 solution_term v0 v2 v4 v6 extend_environment
    solution_environment].
  cbn [apply_bound_env v3 v5] in RhoNames, Value.
  unfold solution_environment.
  rewrite Value, RhoNames, Key. repeat split; reflexivity.
Qed.
