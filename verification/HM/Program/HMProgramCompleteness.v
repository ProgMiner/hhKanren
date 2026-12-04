From Stdlib Require Import List Sorting.Permutation.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSolution Pure.PureSemantics
  Pure.PureGroundCoding
  Rule.RuleTranslation Rule.Search.RuleSearch Rule.RuleTranslationContext
  Rule.Search.RuleSearchRepresentedSemantic
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
   HM.Program.HMProgram HM.Lexical.HMLexical
   HM.Invariant.HMInvariantFinal HM.Invariant.HMInvariantTargetNames
   HM.Invariant.HMInvariantOpenEnv HM.Program.HMProgramMatchingControl.
Require Import
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Import HM.Lexical.HMLexicalSuppliedFrames.
Require Import Substitution.SubstitutionCanonical.

Module RS := RuleSearch.

(** * От общезначимости запроса HM к ответу поиска и обратно

    Собранный в [HMInvariantOpenEnv] направляющий протокол позволяет
    применить общую теорему Rule к программе [hm_context]. Протокол
    выводится из формы корневого листа и целевого чтения списка имён;
    канонический вход берётся из нормализации начального хранилища.
    В обратную сторону достаточно корректности одного представляющего
    ответа. Корректный корень допускает структурное исполнение, поэтому
    требование ответа в каждом исполнении не истинно вакуумно.

    Это семантико-операционный результат об атоме [typeof]. Чтобы получить
    теорему о декларативной типизации, далее свяжем общезначимость
    с типизацией при представленном Γ и сортированном результате. *)

(** Теорема. Пусть сырой лист [typeof e ns t] структурно корректен
    (состояние, контекст, окружение замыкания и цель). Начальное хранилище
    нормализуемо, а фиксированная [rho] удовлетворяет ему и раскрывает
    [ns] в список различных eigen-ключей [keys] предоставленных
    одноатомных схем [local]. Для каждого логического имени все листья
    его образа при [rho] не превосходят уровень этого имени.

    Применим [rho] к переведённой секвенции. Истинность её цели при
    истинном контексте во всех моделях Крипке, мирах и допустимых
    семантических оценках равносильна следующему: в каждой трассе
    исполнения исходного листа встречается ответ [out], представляющий
    уже фиксированную [rho]. Для каждой пары [rho], [out] одна допустимая
    остаточная модель выходного хранилища переводит нормальные формы
    всех старых логических имён в их образы при [rho]. Эти формы берутся
    в выходном хранилище. Граница [next_id s] ограничивает идентификаторы
    самих имён, а не идентификаторы внутри их образов.

    Ответ может зависеть от [rho] и от трассы. Поиск получает сырой терм
    [ns] и исходный порядок [local]; перестановка кадров нужна только
    для доказательства. Поиск не порождает предоставленные схемы,
    не получает нового уравнения для [ns] и не обязан завершаться. *)
Theorem hm_kripke_valid_iff_represented_answer :
    forall local e ns t keys level s (N : store_normalizes (store s)) rho,
    hm_supplied_frames keys local ->
    subst_logical rho ns = hm_names keys ->
    RS.leaf_wf (local ++ hm_context) closed_environment level
      (typeof e ns t) s ->
    store_model rho (store s) -> scoped_instance rho ->
    (open_solution_valid
       (RuleTranslationContext.translate_context (local ++ hm_context))
       closed_environment (RuleTranslation.translate_goal (typeof e ns t)) rho
     <->
     forall tr,
       RS.executes
         (RS.RRunning (RS.RLeaf (local ++ hm_context) closed_environment level
           (typeof e ns t) s)) tr ->
       exists out, in_stream (RS.RAnswer out) tr /\
         represents_below (next_id s) rho out).
Proof.
  intros local e ns t keys level s N rho (ordered & Perm & Stack) Names
    WF Model Scoped.
  set (alpha := normal_substitution (store s) N).
  set (view := Guided_indexed_goal Empty_set (ordered ++ hm_context)
    closed_environment (next_id s) level alpha rho (typeof e ns t)).
  assert (ContextPerm :
    Permutation (local ++ hm_context) (ordered ++ hm_context)).
  { now apply Permutation_app_tail. }
  eapply (rule_guided_open_valid_iff_represented_answer
    (guided_indexed_permuted (hm_open_env_family view)) Empty_set
    (local ++ hm_context) closed_environment level (typeof e ns t) s N rho).
  - apply guided_indexed_protocol_permuted, hm_open_env_family_protocol.
    + unfold view. cbn. tauto.
    + unfold view. eapply hm_complete_open_root_shape; [exact Stack| | |].
      * eapply Permutation_Forall; [exact ContextPerm|exact (proj1 (proj2 WF))].
      * exact (proj2 (proj2 (proj2 WF))).
      * unfold alpha. apply symbolic_canonical_shape_from_store.
        -- exact (proj1 (proj1 WF)).
        -- exact (proj2 (proj2 (proj1 WF))).
  - exists (ordered ++ hm_context). split; [exact ContextPerm|].
    change (hm_open_env_family view view). split; [constructor|].
    unfold view. eapply hm_target_open_root; [exact Stack| |exact Names].
    exact (proj1 (open_runtime_formula_wf_reverse ns (next_id s) level
      (proj1 (proj2 (proj2 (proj2 (proj2 WF))))))).
  - exact WF.
  - apply hm_matching_root_well_formed; [|exact WF].
    unfold hm_matching_safe_context.
    eapply Permutation_Forall; [exact (Permutation_sym ContextPerm)|].
    now apply (hm_matching_supplied_safe keys ordered).
  - exact Model.
  - exact Scoped.
Qed.
