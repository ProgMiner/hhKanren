Require Import Rule.RuleTranslationContext.
Require Import Terms Kripke Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureSemanticsSolution Pure.Uniform.PureUniformKripke
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.Derived.RuleDerivedUniform.
Require Rule.Search.Invariants.RuleSearchInvariantsStore.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RS := RuleSearch.
Module UR := RuleReductionSyntacticUniformReduction.

(** * Семантическая корректность фактического ответа Rule-поиска

    Исходная секвенция состоит из цели, её окружения связанных имён и
    контекста замыканий программных формул. Перевод [RuleTranslation]
    сопоставляет ей чистую секвенцию: конструкция [rule] становится
    конъюнкцией запроса и импликации с локально добавленным законом.
    Истинность перевода эквивалентна истинности исходной Rule-формулы.

    Здесь рассматривается произвольная модель Крипке, а не только модель
    Эрбрана. [valuation_in] требует, чтобы значения всех логических,
    eigen- и связанных переменных принадлежали области выбранного мира.
    Логическая подстановка сопоставляет переменным runtime-термы; оценка
    Крипке сопоставляет переменным элементы носителя модели. Применение
    подстановки к оценке сначала вычисляет эти термы в исходной оценке.

    Связь с равномерным выводом строится по конечному префиксу, в котором
    наблюдается ответ. В случае [rule] локальная теорема
    [concrete_forward_uniform_complete] заменяет производную исходным
    законом в выводе продолжения. Индукция по конечному ответу даёт
    равномерный вывод экземпляра чистой секвенции, полученного нормальной
    подстановкой выходного хранилища. Семантическая корректность этого
    вывода даёт общезначимость экземпляра непосредственно. *)

(** ** Теорема о корректности фактического ответа

    Фактический ответ корректного листа семантически корректен в любой
    модели Крипке: если оценка допустима в мире, реализует выходное
    хранилище и делает исходный контекст истинным, то выходное состояние
    корректно, входное хранилище реализовано и исходная цель истинна.

    Поскольку оценка реализует выходное хранилище, нормальная подстановка
    сохраняет значения всех логических имён. Поэтому общезначимый экземпляр
    даёт истинность переведённой цели в исходном окружении. Для реализации
    входного хранилища используется другое свойство того же префикса:
    каждая входная связь сохраняется до выдающего шага. *)
Theorem rule_execution_semantic_sound : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s out
    (trace : @stream RS.label) (M : kripke_model) w
    (rho : valuation M Empty_set),
  RS.leaf_wf ctx env level g s ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) trace ->
  in_stream (RS.RAnswer out) trace ->
  valuation_in M w rho -> realizes M rho (store out) ->
  rule_forces_context M w rho ctx ->
  RS.state_wf out /\ realizes M rho (store s) /\
  RT.rule_forces_goal M w (environment_valuation M rho env) g.
Proof.
  intros B ctx env level g s out trace M w rho W Ex In V Real Context.
  pose proof (proj1 (leaf_stream_answer_wf B ctx env level g s out trace
    W Ex In)) as OutW.
  destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    (RS.RLeaf ctx env level g s) out trace Ex) In) as [u [next [Reach Step]]].
  split; [exact OutW|].
  split.
  - pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends
      B ctx env level g s u out next Reach Step) as Ext.
    intros x t L. apply Real, Ext, L.
  - apply (proj1 (proj1 (RT.translate_semantics M) B g w _)).
    destruct OutW as [_ [Norm _]].
    destruct (UR.rule_answer_reaches_uniform
      RuleDerivedUniform.concrete_forward_uniform_complete
      B ctx env level g s u out next W Reach Step Norm) as [bound [_ Uniform]].
    eapply (open_solution_valid_fixed B
      (RuleTranslationContext.translate_context ctx) env (RT.translate_goal g)
      (normal_substitution (store out) Norm)).
    + exact (proj1 uniform_kripke_mutual bound level _ B _ _ Uniform).
    + exact V.
    + now apply normalized_valuation_agrees.
    + now apply (proj2 (translate_context_semantics M w rho ctx)).
Qed.
