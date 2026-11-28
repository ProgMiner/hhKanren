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

(** * Открытая семантическая полнота HM-программы

    Этот результат связывает формальную HM-программу [hm_context],
    предоставленные схемы и запрос [typeof] с общим поиском Rule.
    Это смысловая модель для HM-программы Python, а не верификация её
    исполнения, диагностики или порядка выдачи ответов.

    Слева рассматривается открытая общезначимость переведённого запроса
    относительно переведённого контекста: после применения фиксированной
    синтаксической подстановки утверждение выполняется во всех моделях
    Крипке, мирах и допустимых семантических оценках в смысле
    [open_solution_valid].
    Справа рассматриваются исполнения формального поиска Rule.

    Порядок кванторов существенен: сначала фиксируется [rho], затем для
    каждого исполнения [tr] существует ответ [out] в его потоке.
    Ответ вправе зависеть и от [rho], и от исполнения; не утверждается,
    что один ответ представляет все решения сразу. [represents_below]
    сравнивает представление на исходных именах с идентификатором ниже
    [next_id s], на всех их уровнях. Это не требование ограничить той же
    границей все имена внутри образов подстановок.

    Направление от общезначимости к ответу применяет общую guided-полноту
    Rule. Его протокол здесь не предполагается: он выводится для
    HM-семейства с целевым чтением, а каноничность начальной подстановки
    получается из корректности состояния. В обратном направлении общая
    теорема сначала строит структурное исполнение корректного листа,
    затем применяет корректность к представляющему ответу этого исполнения.
    Поэтому всеобщность по исполнениям не используется пустым образом.

    Здесь доказана семантико-операционная часть: декларативное суждение
    в утверждение не входит. Модуль [HMDeclarativeEquivalence]
    соединяет эту часть с декларативной типизацией, когда экземпляры
    предоставленных кадров представляют Γ, а результат кодирует монотип.
    Внешний телескоп [forall] разбирается отдельно. Ни завершение потока,
    ни единственность главного типа из этой теоремы не следуют. *)

(** Для произвольных runtime-термов выражения [e], среды [ns] и типа [t],
    предоставленных одноатомных схем [local] с различными ключами [keys],
    структурно корректного корневого листа и scoped-модели [rho]
    входного хранилища, если именно [rho] раскрывает [ns] в [keys],
    открытая общезначимость переведённого запроса равносильна тому, что
    каждое исполнение из этого листа содержит ответ, представляющий [rho]
    ниже исходной границы [next_id s]. Условие [scoped_instance rho]
    ограничивает допустимые ссылки в образах подстановки; [store_model rho]
    требует удовлетворения исходного хранилища. [N] свидетельствует о
    нормализуемости хранилища и используется для построения нормальной
    подстановки в доказательстве. Терм [ns] передаётся исполнению
    буквально: он может быть свободной переменной начального хранилища.
    Список [keys] не обязан следовать порядку клауз [local]. Перестановка
    служит лишь свидетельством для символического протокола, а поиск
    получает исходный контекст. Ни начальное уравнение для среды,
    ни генерация схем не добавляются. Завершение не предполагается. *)
Theorem hm_kripke_valid_iff_represented_answer :
    forall local e ns t keys level s (N : store_normalizes (store s)) rho,
    hm_supplied_frames keys local ->
    instance rho ns = hm_names keys ->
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
