Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSolution Pure.PureSemantics
  Pure.Herbrand.PureHerbrandOpenCompleteness
  Rule.RuleTranslation Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Search.RuleSearchRepresentedSemantic
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  HM.Program.HMProgram HM.Positions.HMPositionsIndexed
  HM.Invariant.HMInvariantFinal HM.Program.HMProgramMatchingControl.

Module RS := RuleSearch.

(** * Открытая семантическая полнота HM-программы

    Этот результат связывает формальную HM-программу [hm_context] и запрос
    [hm_query] с общим поиском Rule. Его можно читать как семантическое
    объяснение соответствующей HM-программы Python, но здесь не построен
    формальный мост к реализации Python и не доказана её корректность.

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
    Rule. Её инвариант здесь не предполагается: он выводится для
    минимального HM-семейства, а каноничность начальной подстановки
    получается из корректности состояния. В обратном направлении общая
    теорема сначала строит структурное исполнение корректного листа,
    затем применяет корректность к представляющему ответу этого исполнения.
    Поэтому всеобщность по исполнениям не используется пустым образом.

    Это не теорема о завершении всего потока, существовании единственного
    главного типа или эквивалентности декларативной системе типов HM. *)

(** Для произвольных runtime-термов выражения [e] и типа [t], уровня
    [level], состояния [s], свидетельства нормализуемости его хранилища [N]
    и фиксированной синтаксической подстановки [rho], при структурной
    корректности корневого листа HM, удовлетворении хранилища подстановкой
    и её scoped-свойстве
    открытая общезначимость переведённого запроса равносильна тому, что
    каждое исполнение из этого листа содержит ответ, представляющий [rho]
    ниже исходной границы [next_id s]. Условие [scoped_instance rho]
    ограничивает допустимые ссылки в образах подстановки; [store_model rho]
    требует удовлетворения исходного хранилища. [N] свидетельствует о
    нормализуемости хранилища и используется для построения нормальной
    подстановки в доказательстве, а не добавляет требование guided к
    утверждению. Завершение поиска не предполагается. *)
Theorem hm_kripke_valid_iff_represented_answer :
    forall e t level s (N : store_normalizes (store s)) rho,
    RS.leaf_wf hm_context closed_environment level (hm_query e t) s ->
    store_model rho (store s) -> scoped_instance rho ->
    (open_solution_valid (RuleSearchBridge.translate_context hm_context)
       closed_environment (RuleTranslation.translate_goal (hm_query e t)) rho
     <->
     forall tr,
       RS.executes
         (RS.RRunning (RS.RLeaf hm_context closed_environment level
           (hm_query e t) s)) tr ->
       exists out, in_stream (RS.RAnswer out) tr /\
         represents_below (next_id s) rho out).
Proof.
  intros e t level s N rho WF Model Scoped.
  eapply (rule_guided_open_valid_iff_represented_answer
    (hm_indexed_family e t (next_id s) level
      (normal_substitution (store s) N) rho) _ _ _ _ _ _ N rho).
  - apply hm_indexed_family_closed.
  - apply hm_complete_minimal_family_guided_indexed_invariant.
    + exact (proj2 (proj2 (proj2 WF))).
    + apply symbolic_canonical_shape_from_store.
      * exact (proj1 (proj1 WF)).
      * exact (proj2 (proj2 (proj1 WF))).
  - apply hm_indexed_family_root.
  - exact WF.
  - now apply hm_matching_root_well_formed.
  - exact Model.
  - exact Scoped.
Qed.
