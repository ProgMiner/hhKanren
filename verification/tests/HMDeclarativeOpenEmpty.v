From Stdlib Require Import List Arith.
From Stdlib Require Arith.Cantor.
Import ListNotations.
Require Import Pure.PureSemanticsSolution.
Require Rule.RuleTranslationContext.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSolution Pure.PureSemantics
  Pure.PureGroundCoding Pure.Uniform.PureUniformTransport
  Rule.RuleTranslation Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Search.RuleSearchRepresentedSemantic
  Rule.Search.Completeness.RuleSearchCompletenessRankedTransport
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Declarative.HMDeclarativeSyntax
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalGroundReflection
  HM.Declarative.HMDeclarativeTyping HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Soundness.HMDeclarativeSoundness
  HM.Declarative.HMDeclarativeContext tests.HMDeclarativeLiteralCompleteness
  Rule.Reduction.Ranked.RuleReductionRankedKripke HM.Lexical.HMLexicalStack
  HM.Declarative.HMDeclarativeTypeCodec
  HM.Program.HMProgramCompleteness.
Require Import
  tests.HMDeclarativeEmptyContext.
Require Import HM.Lexical.HMLexicalSuppliedFrames.
Require tests.HMDeclarativeSoundnessInduction.

(** Корректность представленного ответа с явно заданной нормализуемостью. *)
Lemma rule_represented_normal_answer_open_valid :
  forall B (ctx : RuleFormulas.context) (env : environment B)
    level g s out tr rho (Normal : store_normalizes (store out)),
  RuleSearch.leaf_wf ctx env level g s ->
  RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf ctx env level g s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  represents_below (next_id s) rho out ->
  open_solution_valid (RuleTranslationContext.translate_context ctx)
    env (RuleTranslation.translate_goal g) rho.
Proof.
  intros B ctx env level g s out tr rho _ WF Exec Answer Rep.
  exact (rule_represented_answer_open_valid B ctx env level g s out tr
    rho WF Exec Answer Rep).
Qed.

(** * Открытые шаблоны при пустом Γ

    Выражение и тип здесь являются исходными runtime-шаблонами. Их
    одновременно конкретизирует одна подстановка. В этой специализации
    нет предоставленных кадров; основной результат для произвольного Γ
    приведён в [HMDeclarativeEquivalence]. *)

(** Из общезначимости извлекается ранговый вывод именно экземпляра обоих
    аргументов. Подстановка не меняет статическую программу. *)
Lemma hm_open_valid_ranked_instance :
  forall e t level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho ->
  exists bound height rank, next_id s <= bound /\
    ranked_uniform height rank bound level
      (marked_translate_context hm_context) Empty_set closed_environment
      (MGAtom hm_typeof (args3 (Terms.subst_logical rho e) (hm_names [])
        (Terms.subst_logical rho t))).
Proof.
  intros e t level s rho Root Scoped Valid.
  destruct (ranked_wide_semantic_source _ hm_context closed_environment
    level (hm_query e t) s rho Root Scoped Valid)
    as [bound [height [rank [Bound D]]]].
  exists bound, height, rank. split; [exact Bound|].
  cbn [hm_query typeof marked_translate_goal marked_solution_goal args3
    solution_term hm_names hnil] in D.
  rewrite !solution_term_runtime in D.
  eapply (proj1 ranked_uniform_pointwise_mutual)
    with (e := solution_environment rho closed_environment); [exact D| |].
  - apply hm_kripke_static_context_pointwise.
  - intros [].
Qed.

(** Семантическая корректность произвольного запроса отражается в
    декларативную типизацию всякого его экземпляра, представимого кодами.
    Общие логические переменные выражения и типа подставляются одновременно. *)
Theorem hm_open_valid_declarative :
  forall e t E T names level s rho,
  (forall x y, names x = names y -> x = y) ->
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  Terms.subst_logical rho e = encode_expr E ->
  Terms.subst_logical rho t = encode_type names T ->
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho ->
  hm_has_type [] E T.
Proof.
  intros e t E T names level s rho Inject Root Scoped Expr TypeEq Valid.
  destruct (hm_open_valid_ranked_instance e t level s rho Root Scoped Valid)
    as [bound [height [rank [_ D]]]].
  rewrite Expr, TypeEq in D.
  apply (hm_declarative_uniform_complete [] E T names [] []
    bound level height rank Inject (hm_decl_context_representation_nil names)).
  exact D.
Qed.

(** Декларативный вывод допускает независимую интерпретацию имён его
    типа. Это направление верно даже для несортированных образов [theta];
    обратное направление для них здесь не утверждается. *)
Lemma hm_declarative_open_interpreted_valid :
  forall e t E T names level s rho theta,
  (forall x y, names x = names y -> x = y) ->
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho -> scoped_instance theta ->
  Terms.subst_logical rho e = encode_expr E ->
  Terms.subst_logical rho t = Terms.subst_logical theta (encode_type names T) ->
  hm_has_type [] E T ->
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho.
Proof.
  intros e t E T names level s rho theta Inject Root Scoped Theta Expr TypeEq
    Typ.
  set (bound := open_rectangle_bound (next_id s) level rho).
  pose proof (RuleSearchBridge.rule_leaf_wf_translate _ _ _ _ _ _ Root)
    as [_ [CtxWF [_ GoalWF]]].
  assert (SolvedGoal : goal_wf bound level
    (solution_goal rho (RuleTranslation.translate_goal (hm_query e t)))).
  { unfold bound. apply (proj1 open_rectangle_solution_formulas_wf);
      assumption. }
  assert (TypeWF : runtime_term_wf bound level
    (Terms.subst_logical theta (encode_type names T))).
  { cbn [hm_query typeof RuleTranslation.translate_goal solution_goal args3
      solution_term goal_wf TermBinders.formula_term_wf Terms.term_fold hnil]
      in SolvedGoal.
    rewrite !solution_term_runtime, TypeEq in SolvedGoal.
    apply open_runtime_formula_wf_reverse. tauto. }
  assert (ThetaCtxWF : context_wf bound level
    (erase_context
      (marked_solution_context theta
        (marked_translate_context ([] ++ hm_context))))).
  { cbn [app].
    eapply lifting_context_rel_wf.
    - apply erase_marked_context_pointwise, hm_decl_context_pointwise_sym,
        hm_kripke_static_context_pointwise.
    - rewrite erase_marked_translate_context.
      eapply PureFormulas.context_wf_mono; [|apply Nat.le_refl|exact CtxWF].
      unfold bound, open_rectangle_bound. apply Nat.le_max_l. }
  destruct (HMDeclarativeSoundnessInduction.hm_declarative_uniform_sound
    [] E T names [] [] theta bound level Typ Inject
    (hm_decl_context_representation_nil names) Theta)
    as [height [rank D]].
  - exact ThetaCtxWF.
  - unfold hm_names, hnil, runtime_term_wf, ids_below; simpl; firstorder.
  - now apply (proj1 (hm_decl_type_proof_term names theta T bound level)).
  - apply ranked_open_valid with (n := bound) (level := level)
      (h := height) (rank := rank).
    cbn [hm_query typeof marked_translate_goal marked_solution_goal args3
      solution_term hm_names hnil].
    rewrite !solution_term_runtime, Expr, TypeEq.
    assert (Static : ranked_uniform height rank bound level
      (marked_translate_context hm_context) Empty_set closed_environment
      (MGAtom hm_typeof (args3 (encode_expr E) (hm_names [])
        (Terms.subst_logical theta (encode_type names T))))).
    { eapply (proj1 ranked_uniform_pointwise_mutual)
        with (e := closed_environment); [exact D| |intros []].
      apply hm_kripke_static_context_pointwise. }
    eapply (proj1 ranked_uniform_pointwise_mutual)
      with (e := closed_environment); [exact Static| |intros []].
    apply hm_decl_context_pointwise_sym, hm_kripke_static_context_pointwise.
Qed.

(** Декларативная типизация экземпляра влечёт общезначимость исходной
    секвенции при той же подстановке. Тождественная интерпретация готового
    типа не накладывает условий неподвижности на саму [rho]. *)
Theorem hm_declarative_open_valid :
  forall e t E T names level s rho,
  (forall x y, names x = names y -> x = y) ->
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  Terms.subst_logical rho e = encode_expr E ->
  Terms.subst_logical rho t = encode_type names T ->
  hm_has_type [] E T ->
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho.
Proof.
  intros e t E T names level s rho Inject Root Scoped Expr TypeEq Typ.
  eapply (hm_declarative_open_interpreted_valid e t E T names level s rho
    (fun x => LVar x)); eauto using scoped_identity.
  now rewrite subst_logical_identity.
Qed.

(** Форма экземпляра выражения не предпосылка общезначимости: она
    восстанавливается из рангового вывода даже при несортированном типе. *)
Lemma hm_open_valid_expression :
  forall e t level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho ->
  exists E, Terms.subst_logical rho e = encode_expr E.
Proof.
  intros e t level s rho Root Scoped Valid.
  destruct (ranked_wide_semantic_source _ hm_context closed_environment
    level (hm_query e t) s rho Root Scoped Valid)
    as [bound [height [rank [_ D]]]].
  cbn [hm_query typeof marked_translate_goal marked_solution_goal args3
    solution_term hm_names hnil] in D.
  rewrite !solution_term_runtime in D.
  pose proof (hm_ranked_typeof_ground_reflection height rank bound level
    rho [] Empty_set (solution_environment rho closed_environment)
    (Terms.subst_logical rho e) (hm_names []) (Terms.subst_logical rho t)
    (fun _ H => match H with end) D) as Ground.
  rewrite Terms.apply_bound_env_runtime in Ground.
  destruct (encode_expr_ground_complete _ Ground) as [E Expr].
  exists E. symmetry. exact Expr.
Qed.

(** Дыра, оставшаяся после применения [rho], исключает общезначимость,
    независимо от типа. Здесь дыра — любое логическое вхождение в
    экземпляре выражения, в том числе в позиции тега или индекса. *)
Corollary hm_open_expression_with_hole_not_valid :
  forall e t level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  term_logical_support (Terms.subst_logical rho e) <> [] ->
  ~ open_solution_valid (RuleTranslationContext.translate_context hm_context)
      closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho.
Proof.
  intros e t level s rho Root Scoped Hole Valid.
  destruct (hm_open_valid_expression e t level s rho Root Scoped Valid)
    as [E Expr].
  apply Hole. rewrite Expr. clear Expr.
  assert (Index : forall i, term_logical_support (hm_index i) = []).
  { induction i; simpl; [reflexivity|exact IHi]. }
  unfold encode_expr, term_logical_support in *.
  induction E; simpl; now rewrite ?Index, ?IHE, ?IHE1, ?IHE2.
Qed.

(** Покомпонентная эквивалентность для двух сортированных экземпляров.
    Шаблоны [e] и [t] произвольны, а [rho] не обязана фиксировать имена
    типа [T]. *)
Theorem hm_declarative_open_kripke_equivalence :
  forall e t E T names level s rho,
  (forall x y, names x = names y -> x = y) ->
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  Terms.subst_logical rho e = encode_expr E ->
  Terms.subst_logical rho t = encode_type names T ->
  (hm_has_type [] E T <->
   open_solution_valid (RuleTranslationContext.translate_context hm_context)
     closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho).
Proof.
  intros. split; eauto using hm_declarative_open_valid,
    hm_open_valid_declarative.
Qed.

(** Если экземпляр типа представлен кодом монотипа, то исходный запрос
    общезначим ровно для тех [rho], которые дополняют выражение до
    декларативно типизируемого экземпляра. Если в образе выражения
    осталась дырка или неподходящий тег, обе стороны ложны. *)
Theorem hm_open_expression_kripke_equivalence :
  forall e t T names level s rho,
  (forall x y, names x = names y -> x = y) ->
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  Terms.subst_logical rho t = encode_type names T ->
  ((exists E, Terms.subst_logical rho e = encode_expr E /\ hm_has_type [] E T) <->
   open_solution_valid (RuleTranslationContext.translate_context hm_context)
     closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho).
Proof.
  intros e t T names level s rho Inject Root Scoped TypeEq.
  split.
  - intros [E [Expr Typ]]. eauto using hm_declarative_open_valid.
  - intros Valid.
    destruct (hm_open_valid_expression e t level s rho Root Scoped Valid)
      as [E Expr].
    exists E; split; eauto using hm_open_valid_declarative.
Qed.

(** Общезначимость произвольного открытого корня равносильна наличию
    представляющего данный экземпляр ответа в каждой трассе исполнения. *)
Theorem hm_open_answer_equivalence :
  forall e t level s (N : store_normalizes (store s)) rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho -> store_model rho (store s) ->
  (open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho <->
   forall tr,
     RuleSearch.executes
       (RuleSearch.RRunning
         (RuleSearch.RLeaf hm_context closed_environment level
           (hm_query e t) s)) tr ->
     exists out, in_stream (RuleSearch.RAnswer out) tr /\
       represents_below (next_id s) rho out).
Proof.
  intros e t level s N rho Root Scoped Model.
  exact (hm_kripke_valid_iff_represented_answer
    [] e hnil t [] level s N rho
    (hm_supplied_frames_of_stack _ _ hm_supplied_empty) eq_refl
    Root Model Scoped).
Qed.

(** Для двух данных сортированных экземпляров декларативная типизация,
    общезначимость и представление того же [rho] во всяком исполнении
    эквивалентны. Исполняется исходный, а не закодированный запрос. *)
Theorem hm_declarative_open_kripke_answer_equivalence :
  forall e t E T names level s (N : store_normalizes (store s)) rho,
  (forall x y, names x = names y -> x = y) ->
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho -> store_model rho (store s) ->
  Terms.subst_logical rho e = encode_expr E ->
  Terms.subst_logical rho t = encode_type names T ->
  (hm_has_type [] E T <->
   open_solution_valid (RuleTranslationContext.translate_context hm_context)
     closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho) /\
  (open_solution_valid (RuleTranslationContext.translate_context hm_context)
     closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho <->
   forall tr,
     RuleSearch.executes
       (RuleSearch.RRunning
         (RuleSearch.RLeaf hm_context closed_environment level
           (hm_query e t) s)) tr ->
     exists out, in_stream (RuleSearch.RAnswer out) tr /\
       represents_below (next_id s) rho out).
Proof.
  intros. split; [eapply hm_declarative_open_kripke_equivalence |
                 eapply hm_open_answer_equivalence]; eassumption.
Qed.

(** В сортированном экземпляре, где нет eigen-листьев, декодируются все
    логические листья, даже когда их имена отсутствуют в шаблонах запроса. *)
Lemma hm_open_decode_instance_type : forall typ,
  hm_type_code (fun _ => False) typ ->
  exists T, typ = encode_type Cantor.of_nat T.
Proof.
  intros typ Sort.
  destruct (hm_decl_decode_sorted_type Cantor.of_nat typ Sort)
    as [T Code].
  - intros v _. exists (Cantor.to_nat v). apply Cantor.cancel_of_to.
  - exists T. symmetry. exact Code.
Qed.

(** Декларативное решение произвольного FOHH-шаблона. Одна и та же
    подстановка одновременно дополняет выражение и тип, в том числе их
    общие переменные. Неполный или несортированный результат не является
    таким решением. *)
Definition hm_open_declarative_instance (e t : runtime_term)
    (rho : variable -> runtime_term) : Prop :=
  exists E T, Terms.subst_logical rho e = encode_expr E /\
    Terms.subst_logical rho t = encode_type Cantor.of_nat T /\ hm_has_type [] E T.

(** Точная классификация декларативных решений среди всех FOHH-экземпляров:
    форма выражения выводится, а сорт результата выделяется явно.
    Несортированные типы не объявляются невозможными ответами FOHH. *)
Theorem hm_open_declarative_instance_iff_kripke :
  forall e t level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  (hm_open_declarative_instance e t rho <->
   hm_type_code (fun _ => False) (Terms.subst_logical rho t) /\
   open_solution_valid (RuleTranslationContext.translate_context hm_context)
     closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho).
Proof.
  intros e t level s rho Root Scoped. split.
  - intros [E [T [Expr [TypeEq Typ]]]]. split.
    + rewrite TypeEq. apply encode_type_sorted.
    + eapply hm_declarative_open_valid;
        eauto using Cantor.of_nat_inj.
  - intros [Sort Valid].
    destruct (hm_open_decode_instance_type _ Sort) as [T TypeEq].
    apply (proj2 (hm_open_expression_kripke_equivalence e t T Cantor.of_nat
      level s rho Cantor.of_nat_inj Root Scoped TypeEq)) in Valid.
    destruct Valid as [E [Expr Typ]]. now exists E, T.
Qed.

(** Декларативное решение среди моделей хранилища — это в точности
    сортированный экземпляр, представленный в каждом исполнении
    исходного запроса. Типизируемое выражение уже не предпосылка. *)
Theorem hm_open_declarative_instance_iff_answer :
  forall e t level s (N : store_normalizes (store s)) rho,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho -> store_model rho (store s) ->
  (hm_open_declarative_instance e t rho <->
   hm_type_code (fun _ => False) (Terms.subst_logical rho t) /\
   forall tr,
     RuleSearch.executes
       (RuleSearch.RRunning
         (RuleSearch.RLeaf hm_context closed_environment level
           (hm_query e t) s)) tr ->
     exists out, in_stream (RuleSearch.RAnswer out) tr /\
       represents_below (next_id s) rho out).
Proof.
  intros e t level s N rho Root Scoped Model.
  rewrite (hm_open_declarative_instance_iff_kripke e t level s rho
    Root Scoped).
  now rewrite (hm_open_answer_equivalence e t level s N rho
    Root Scoped Model).
Qed.

(** Корректность отдельного представляющего ответа не требует
    предпосылок полноты. Проверяется типизация экземпляра, заданного
    его представляемой [rho], а не типизация шаблонов запроса. *)
Theorem hm_open_represented_answer_declarative :
  forall e t level s rho out tr,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho ->
  RuleSearch.executes
    (RuleSearch.RRunning
      (RuleSearch.RLeaf hm_context closed_environment level
        (hm_query e t) s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  represents_below (next_id s) rho out ->
  hm_type_code (fun _ => False) (Terms.subst_logical rho t) ->
  hm_open_declarative_instance e t rho.
Proof.
  intros e t level s rho out tr Root Scoped Run Occurs Represents Sort.
  apply (proj2 (hm_open_declarative_instance_iff_kripke e t level s rho
    Root Scoped)). split; [exact Sort|].
  eapply rule_represented_answer_open_valid; eassumption.
Qed.

(** В частности, подстановка нормальной формы фактического ответа
    является его собственным представляемым решением. Если его тип
    сортирован, декларативно типизируется именно этот экземпляр. *)
Corollary hm_open_normal_answer_declarative :
  forall e t level s out tr (N : store_normalizes (store out)),
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  RuleSearch.executes
    (RuleSearch.RRunning
      (RuleSearch.RLeaf hm_context closed_environment level
        (hm_query e t) s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  hm_type_code (fun _ => False)
    (Terms.subst_logical (normal_substitution (store out) N) t) ->
  hm_open_declarative_instance e t (normal_substitution (store out) N).
Proof.
  intros e t level s out tr N Root Run Occurs Sort.
  destruct (represented_answer_state_wf _ _ _ _ _ _ _ _ Root Run Occurs)
    as [_ [_ StoreScoped]].
  pose proof (normal_substitution_scoped _ N StoreScoped) as Scoped.
  eapply hm_open_represented_answer_declarative; try eassumption.
  apply model_represents_itself; [exact Scoped|].
  apply normal_substitution_is_model.
Qed.

(** Для уже данной трассы достаточно её собственного ответа.
    Корректность одного ответа не требует представления во всех трассах;
    полнота применима к каждой выбранной трассе. *)
Theorem hm_open_declarative_instance_iff_trace :
  forall e t level s (N : store_normalizes (store s)) rho tr,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho -> store_model rho (store s) ->
  RuleSearch.executes
    (RuleSearch.RRunning
      (RuleSearch.RLeaf hm_context closed_environment level
        (hm_query e t) s)) tr ->
  (hm_open_declarative_instance e t rho <->
   hm_type_code (fun _ => False) (Terms.subst_logical rho t) /\
   exists out, in_stream (RuleSearch.RAnswer out) tr /\
     represents_below (next_id s) rho out).
Proof.
  intros e t level s N rho tr Root Scoped Model Run. split.
  - intros Typed. destruct (proj1 (hm_open_declarative_instance_iff_answer
      e t level s N rho Root Scoped Model) Typed) as [Sort Answer].
    split; [exact Sort|now apply Answer].
  - intros [Sort [out [Occurs Represents]]].
    eapply hm_open_represented_answer_declarative; eassumption.
Qed.

(** Существование дополнения исходных шаблонов выражения и типа до
    декларативно типизируемой пары. Одна модель [rho] выбирается до всех
    трасс; в каждой трассе допускается собственный представляющий ответ.
    Из существования решения не следует типизируемость всех дополнений. *)
Corollary hm_open_completion_exists_iff_answer :
  forall e t level s (N : store_normalizes (store s)),
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  ((exists rho, scoped_instance rho /\ store_model rho (store s) /\
      hm_open_declarative_instance e t rho) <->
   (exists rho, scoped_instance rho /\ store_model rho (store s) /\
      hm_type_code (fun _ => False) (Terms.subst_logical rho t) /\
      forall tr,
        RuleSearch.executes
          (RuleSearch.RRunning
            (RuleSearch.RLeaf hm_context closed_environment level
              (hm_query e t) s)) tr ->
        exists out, in_stream (RuleSearch.RAnswer out) tr /\
          represents_below (next_id s) rho out)).
Proof.
  intros e t level s N Root. split;
    intros [rho [Scoped [Model Completion]]];
    exists rho; split; [exact Scoped| |exact Scoped|]; split;
    try exact Model;
    now apply (hm_open_declarative_instance_iff_answer e t level s N rho
      Root Scoped Model).
Qed.

(** Остаточное дополнение действует и на выражение, и на тип одной
    подстановкой, даже если после [rho] они разделяют переменные.
    Если [rho] уже удовлетворяет хранилищу, композиция также ему
    удовлетворяет: обе стороны каждой связи подставляются одинаково.
    Эквивалентность дана поточечно по [sigma], поэтому над ней можно
    отдельно квантифицировать все дополнения либо искать одно из них. *)
Corollary hm_open_residual_completion_iff_trace :
  forall e t level s (N : store_normalizes (store s)) rho sigma tr,
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t) s ->
  scoped_instance rho -> store_model rho (store s) ->
  scoped_instance sigma ->
  RuleSearch.executes
    (RuleSearch.RRunning
      (RuleSearch.RLeaf hm_context closed_environment level
        (hm_query e t) s)) tr ->
  (hm_open_declarative_instance (Terms.subst_logical rho e)
      (Terms.subst_logical rho t) sigma <->
   hm_type_code (fun _ => False)
     (Terms.subst_logical sigma (Terms.subst_logical rho t)) /\
   exists out, in_stream (RuleSearch.RAnswer out) tr /\
     represents_below (next_id s) (fun x => Terms.subst_logical sigma (rho x)) out).
Proof.
  intros e t level s N rho sigma tr Root Rho Model Sigma Run.
  assert (Model' : store_model (fun x => Terms.subst_logical sigma (rho x))
    (store s)).
  { intros x value H. rewrite <- subst_logical_compose.
    now rewrite (Model x value H). }
  unfold hm_open_declarative_instance. rewrite !subst_logical_compose.
  exact (hm_open_declarative_instance_iff_trace e t level s N _
    tr Root (scoped_instance_compose sigma rho Sigma Rho) Model' Run).
Qed.
