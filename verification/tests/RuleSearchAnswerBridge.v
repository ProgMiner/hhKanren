Require Import Pure.PureSemanticsSolution.
Require Rule.RuleTranslationContext.
Require Import tests.RuleOrdinarySearchBridge.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness Pure.Search.PureSearchFairness
  Pure.Search.PureSearchCompleteness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerCoverage Rule.Search.RuleSearchBridge.

Module RT := RuleTranslation.
Module RS := RuleSearch.
Module PS := PureSearch.
Module PI := PureSearchInvariants.
Module RB := RuleOrdinarySearchBridge.
Module RF := RuleFormulas.

(** * Мост от денотации обычного ответа к открытой общезначимости

    Файл закрывает ту часть композиции «Rule-поиск → чистый вывод», которая
    до сих пор оставалась явной гипотезой [open_solution_valid] в
    [RuleReductionSyntacticAnswerCoverage.open_answer_coverage] и в
    [RuleOrdinarySearchBridge.rule_ordinary_answer_coverage]. А именно: денотация
    фактического ответа обычного (свободного от [GRule]) листа уже содержит
    ровно ту семантическую информацию, которую требует открытая
    общезначимость преобразованной секвенции.

    Первый слой — чисто семантическая лемма о подстановке решения. Она
    связывает истинность формулы после [solution_goal] с истинностью исходной
    формулы в переоценке [substituted_valuation]: логическая переменная [x]
    получает значение своего образа [sigma x]. Результат не требует ни
    нормализуемости, ни ограниченности области видимости: это общая
    семантика подстановки свободных логических переменных.

    Второй слой — перенос этой леммы на контекст замыканий и вывод
    [open_solution_valid] из [leaf_denotation]. Здесь существенно только одно
    синтаксическое условие на решение: [store_model sigma (store out)]. Оно
    выражает, что образы [sigma] согласованы со связями выходного хранилища,
    и в конкретном случае канонической нормальной подстановки выполняется по
    [normal_substitution_is_model]. Никакой другой семантической гипотезы не
    нужно: области видимости, допустимость [sigma] и нормализуемость в этот
    шаг не входят, потому что [leaf_denotation] кванторно по всем моделям,
    мирам и допустимым оценкам.

    Третий слой — сборка с уже доказанным покрытием. Из денотации ответа
    выводятся [open_solution_valid], [scoped_instance] канонической
    подстановки и моделирование входного хранилища; последнее получается из
    [lookup_extends (store s) (store out)] — естественного инварианта
    исполнения, состоящего только из добавления связей. Так как [lookup_extends]
    в текущей базе не доказан ни для Rule-LTS, ни для чистого LTS, он
    предъявлен явной гипотезой и не замаскирован: это единственное
    синтаксическое условие, оставшееся за пределами семантического моста. *)

(** ** Мост к открытой общезначимости

    Денотация листа кванторна по всем моделям, мирам и допустимым оценкам.
    Поэтому она уже влечёт общезначимость секвенции в любом решении,
    моделирующем выходное хранилище. Именно это и есть недостающее звено:
    [open_solution_valid] перестаёт быть отдельным постулатом и становится
    следствием фактического ответа. *)

(** Денотация ответа реализует и входное хранилище, но только семантически:
    в переоценке решения. Это точное семантическое содержание [store_model]
    на входе. Синтаксическое равенство [sigma x = instance sigma t] из него
    не выводится: для этого нужна разделяющая модель, которой в базе нет.
    Поэтому в теореме покрытия ниже синтаксическое условие берётся из
    [lookup_extends], а не постулируется заново. *)
Lemma leaf_denotation_realizes_input : forall B
    (d : PureFormulas.context) (e : environment B)
    (g : PureFormulas.goal B) s out sigma (M : kripke_model) w
    (rho : valuation M Empty_set),
  PureSearchSoundness.leaf_denotation M d e g s out ->
  store_model sigma (store out) ->
  valuation_in M w rho ->
  realizes M rho (store out) ->
  realizes M (substituted_valuation M rho sigma) (store s).
Proof.
  intros B d e g s out sigma M w rho Den Model V R.
  assert (R' : realizes M (substituted_valuation M rho sigma) (store out)).
  { now apply store_model_realizes. }
  exact (proj1 (Den w (substituted_valuation M rho sigma)
    (substituted_valuation_admissible M Empty_set w rho sigma V) R')).
Qed.

(** Денотация ответа обычного листа даёт [open_solution_valid] для любого
    решения, моделирующего выходное хранилище. Ни нормализуемость, ни
    [scoped_store], ни [scoped_instance] здесь не нужны: доказательство
    предъявляет переоценку [substituted_valuation rho sigma] и пользуется
    только кванторной денотацией. *)
Lemma leaf_denotation_open_solution_valid : forall B
    (d : PureFormulas.context) (e : environment B)
    (g : PureFormulas.goal B) s out sigma,
  (forall M : kripke_model,
     PureSearchSoundness.leaf_denotation M d e g s out) ->
  store_model sigma (store out) ->
  open_solution_valid d e g sigma.
Proof.
  intros B d e g s out sigma Den Model.
  unfold open_solution_valid, sequent_valid.
  intros M w rho V C.
  assert (V' : valuation_in M w (substituted_valuation M rho sigma)).
  { exact (substituted_valuation_admissible M Empty_set w rho sigma V). }
  assert (R' : realizes M (substituted_valuation M rho sigma) (store out)).
  { now apply store_model_realizes. }
  destruct (Den M w (substituted_valuation M rho sigma) V' R')
    as [RealS Goal].
  assert (C' : forces_context M w (substituted_valuation M rho sigma) d).
  { exact (proj1 (solution_context_forcing M w rho d sigma) C). }
  specialize (Goal C').
  apply (proj2 (proj1 (solution_forcing M) B g w
    (environment_valuation M rho (solution_environment sigma e)) sigma)).
  apply (proj2 (forcing_goal_agrees M B g w _ _
    (environment_solution_agrees M B rho e sigma))).
  exact Goal.
Qed.

(** ** Покрытие фактического ответа без постулируемой общезначимости

    Гипотезы имеют следующее содержание:

    - [RS.leaf_wf] — локальная корректность исходного Rule-листа;
    - [grule_free_context] и [grule_free_goal] — лист принадлежит обычному
      фрагменту, то есть траектория не входит в [GRule];
    - [RS.tree_reaches] и [RS.step ... (RAnswer out)] — [out] есть
      фактический ответ Rule-поиска на этом листе;
    - [lookup_extends (store s) (store out)] — исполнение только добавляет
      связи (единственное синтаксическое условие, не выводимое из денотации;
      в текущей базе такого инварианта для Rule-LTS нет);
    - [PS.executes] — исполнение чистого образа того же листа.

    Заключение: в этом чистом исполнении есть один ответ [pure_out], который
    представляет КАЖДУЮ scoped-модель хранилища Rule-ответа на исходной
    границе [next_id s]. В частности, все модели ответа покрыты одним
    чистым ответом, а не по отдельности.

    Все остальные предпосылки [open_answer_coverage] — [scoped_store],
    [store_normalizes], [scoped_instance] и [store_model] канонической
    подстановки на входном хранилище — выведены внутри доказательства из
    фактического ответа и [lookup_extends]. *)
Theorem rule_ordinary_answer_open_coverage : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s u out next tr,
  RS.leaf_wf ctx env level g s ->
  RB.grule_free_context ctx ->
  RB.grule_free_goal g ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  lookup_extends (store s) (store out) ->
  PS.executes (PS.Running (PS.Leaf (RuleTranslationContext.translate_context ctx) env level
    (RT.translate_goal g) s)) tr ->
  exists pure_out, in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho -> store_model rho (store out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s u out next tr W FC FG R S Ext Ex.
  pose proof (RB.translate_tree_leaf B ctx env level g s FC FG) as Ht.
  destruct (RB.translate_answer_step (RS.RLeaf ctx env level g s) u
    (PS.Leaf (RuleTranslationContext.translate_context ctx) env level (RT.translate_goal g) s)
    out next Ht R S) as [q [next' [Rq [Sq _]]]].
  assert (W' : PI.leaf_wf (RuleTranslationContext.translate_context ctx) env level
      (RT.translate_goal g) s).
  { exact (RuleSearchBridge.rule_leaf_wf_translate B ctx env level g s W). }
  assert (Str : PI.tree_structural (next_id s)
      (PS.Leaf (RuleTranslationContext.translate_context ctx) env level
        (RT.translate_goal g) s)).
  { exact (PI.leaf_structural_initial (RuleTranslationContext.translate_context ctx) env level
      (RT.translate_goal g) s W'). }
  destruct (PI.structural_answer_contract _ _ Str q out next' Rq Sq)
    as [SWf _].
  destruct SWf as [_ [Norm Scoped]].
  assert (Valid : open_solution_valid (RuleTranslationContext.translate_context ctx) env
      (RT.translate_goal g) (normal_substitution (store out) Norm)).
  { apply (leaf_denotation_open_solution_valid B (RuleTranslationContext.translate_context ctx)
      env (RT.translate_goal g) s out (normal_substitution (store out) Norm)).
    - intro M.
      exact (RB.rule_ordinary_answer_denotation M B ctx env level g s u out
        next W FC FG R S).
    - apply normal_substitution_is_model. }
  assert (ModelIn : store_model (normal_substitution (store out) Norm)
      (store s)).
  { eapply store_model_restrict; [exact Ext|].
    apply normal_substitution_is_model. }
  assert (ScopedSigma : scoped_instance
      (normal_substitution (store out) Norm)).
  { apply normal_substitution_scoped; exact Scoped. }
  exact (RuleReductionSyntacticAnswerCoverage.open_answer_coverage B
    (RuleTranslationContext.translate_context ctx) env level (RT.translate_goal g) s out Norm tr
    W' Scoped ScopedSigma ModelIn Valid Ex).
Qed.

(** Если чистое исполнение не предъявлено, оно строится по структурной
    корректности переведённого листа: покрытие существует для фактического
    ответа Rule-поиска. *)
Corollary rule_ordinary_answer_open_coverage_exists : forall B
    (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s u out next,
  RS.leaf_wf ctx env level g s ->
  RB.grule_free_context ctx ->
  RB.grule_free_goal g ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  lookup_extends (store s) (store out) ->
  exists tr, exists pure_out, in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho -> store_model rho (store out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s u out next W FC FG R S Ext.
  destruct (PureSearchFairness.structural_execution_exists
    (PS.Leaf (RuleTranslationContext.translate_context ctx) env level (RT.translate_goal g) s)
    (next_id s)
    (PI.leaf_structural_initial (RuleTranslationContext.translate_context ctx) env level
      (RT.translate_goal g) s
      (RuleSearchBridge.rule_leaf_wf_translate B ctx env level g s W))) as [tr Ex].
  exists tr. eapply rule_ordinary_answer_open_coverage; eauto.
Qed.

(** ** Отчёт об аксиомах

    Ни одно из утверждений не использует аксиом, функциональной
    экстенсиональности, равенства доказательств или [Eqdep]. *)
Print Assumptions solution_forcing.
Print Assumptions solution_context_forcing.
Print Assumptions substituted_valuation_admissible.
Print Assumptions leaf_denotation_realizes_input.
Print Assumptions leaf_denotation_open_solution_valid.
Print Assumptions normal_substitution_scoped.
Print Assumptions rule_ordinary_answer_open_coverage.
Print Assumptions rule_ordinary_answer_open_coverage_exists.
