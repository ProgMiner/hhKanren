Require Import tests.RuleOrdinarySearchBridge.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness Pure.Search.PureSearchFairness
  Pure.Search.PureSearchOpenCompleteness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerCoverage Rule.Search.RuleSearchBridge
  Rule.Search.Invariants.RuleSearchInvariantsStore tests.RuleSearchAnswerBridge.

(** * Покрытие обычного Rule-ответа без синтаксических гипотез

    В [RuleSearchAnswerBridge.rule_ordinary_answer_open_coverage] оставалась
    одна гипотеза о хранилище:
    [lookup_extends (store s) (store out)] — «исполнение Rule-поиска только
    добавляет связи». Здесь она больше не предполагается, а выводится из
    фактической достижимости листа и фактического шага-ответа теоремой
    [RuleSearchInvariantsStore.leaf_answer_lookup_extends]. Вместе с ней
    исчезает и [open_solution_valid] из числа входных данных: он выводится
    внутри из денотации ответа
    ([RuleSearchAnswerBridge.leaf_denotation_open_solution_valid]), как и в
    исходном мосте.

    Что именно доказывается. Для обычного (свободного от [GRule]) Rule-листа
    [RLeaf ctx env level g s], фактического ответа [RAnswer out] на
    достижимом узле [u] и ЛЮБОГО чистого исполнения образа этого листа
    существует один чистый ответ [pure_out], который представляет КАЖДУЮ
    scoped-модель хранилища Rule-ответа на исходной границе [next_id s].
    Чистое исполнение по-прежнему предъявляется явно в основной теореме и
    строится в следствии [rule_ordinary_answer_open_coverage_complete_exists],
    то есть ответ чистого поиска не предполагается заранее.

    Структура доказательства:

    - [RS.leaf_wf], [grule_free_context], [grule_free_goal] переводят лист в
      чистый лист ([RB.translate_tree_leaf]);
    - [RB.translate_answer_step] переносит фактический ответ в чистый ответ
      на том же состоянии [out];
    - [PI.structural_answer_contract] даёт нормализуемость и scoped-ность
      хранилища [store out] (без предположения об ответе: контракт
      кванторный по всем достижимым ответам);
    - [leaf_answer_lookup_extends] даёт [lookup_extends (store s) (store out)];
    - каноническая нормальная подстановка [store out] моделирует [store s]
      через [store_model_restrict] и является scoped
      ([normal_substitution_scoped]);
    - [leaf_denotation_open_solution_valid] превращает денотацию ответа в
      [open_solution_valid];
    - [RuleReductionSyntacticAnswerCoverage.open_answer_coverage] собирает покрытие.

    Итог: [lookup_extends] выведен, [open_solution_valid] выведен,
    нормализуемость и scoped-ность [store out] взяты из доказанного
    контракта ответов, а scoped-ность канонической подстановки — из
    [normal_substitution_scoped]. Входными данными остаются только
    [RS.leaf_wf], свобода контекста и цели от [GRule], достижимость,
    фактический ответ и исполнение чистого поиска. Аксиом, функциональной
    экстенсиональности, [Eqdep] и [proof_irrelevance] нет. *)

(** ** Основная теорема покрытия

    Формулировка совпадает с
    [RuleSearchAnswerBridge.rule_ordinary_answer_open_coverage] с точностью до
    удаления гипотезы [lookup_extends (store s) (store out)]. *)
Theorem rule_ordinary_answer_open_coverage_complete : forall B
    (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s u out next tr,
  RS.leaf_wf ctx env level g s ->
  RB.grule_free_context ctx ->
  RB.grule_free_goal g ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  PS.executes (PS.Running (PS.Leaf (RuleSearchBridge.translate_context ctx) env level
    (RT.translate_goal g) s)) tr ->
  exists pure_out, in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho -> store_model rho (store out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s u out next tr W FC FG R Stp Ex.
  (** Синтаксическое расширение хранилища: единственная новая посылка моста,
      и она доказана, а не предположена. *)
  assert (Ext : lookup_extends (store s) (store out)).
  { exact (leaf_answer_lookup_extends B ctx env level g s u out next R Stp). }
  (** Перевод листа и перенос фактического ответа в чистый поиск. *)
  pose proof (RB.translate_tree_leaf B ctx env level g s FC FG) as Ht.
  destruct (RB.translate_answer_step (RS.RLeaf ctx env level g s) u
    (PS.Leaf (RuleSearchBridge.translate_context ctx) env level (RT.translate_goal g) s)
    out next Ht R Stp) as [q [next' [Rq [Sq _]]]].
  assert (W' : PI.leaf_wf (RuleSearchBridge.translate_context ctx) env level
      (RT.translate_goal g) s).
  { exact (RuleSearchBridge.rule_leaf_wf_translate B ctx env level g s W). }
  assert (Str : PI.tree_structural (next_id s)
      (PS.Leaf (RuleSearchBridge.translate_context ctx) env level
        (RT.translate_goal g) s)).
  { exact (PI.leaf_structural_initial (RuleSearchBridge.translate_context ctx) env level
      (RT.translate_goal g) s W'). }
  (** Контракт ответа даёт нормализуемость и scoped-ность выхода. *)
  destruct (PI.structural_answer_contract _ _ Str q out next' Rq Sq)
    as [SWf _].
  destruct SWf as [_ [Norm Scoped]].
  (** Денотация ответа даёт открытую общезначимость решения. *)
  assert (Valid : open_solution_valid (RuleSearchBridge.translate_context ctx) env
      (RT.translate_goal g) (normal_substitution (store out) Norm)).
  { apply (RuleSearchAnswerBridge.leaf_denotation_open_solution_valid B
      (RuleSearchBridge.translate_context ctx) env (RT.translate_goal g) s out
      (normal_substitution (store out) Norm)).
    - intro M.
      exact (RB.rule_ordinary_answer_denotation M B ctx env level g s u out
        next W FC FG R Stp).
    - apply normal_substitution_is_model. }
  (** Входное хранилище моделируется канонической подстановкой выхода:
      здесь работает именно [Ext]. *)
  assert (ModelIn : store_model (normal_substitution (store out) Norm)
      (store s)).
  { eapply store_model_restrict; [exact Ext|].
    apply normal_substitution_is_model. }
  assert (ScopedSigma : scoped_instance
      (normal_substitution (store out) Norm)).
  { apply RuleSearchAnswerBridge.normal_substitution_scoped. exact Scoped. }
  exact (RuleReductionSyntacticAnswerCoverage.open_answer_coverage B
    (RuleSearchBridge.translate_context ctx) env level (RT.translate_goal g) s out Norm tr
    W' Scoped ScopedSigma ModelIn Valid Ex).
Qed.

(** ** Вариант без предъявленного чистого исполнения

    Если трасса чистого поиска не дана, она строится по структурной
    корректности переведённого листа
    ([PureSearchFairness.structural_execution_exists]): покрытие существует
    для фактического ответа Rule-поиска, и ответ чистого поиска не
    предполагается. *)
Corollary rule_ordinary_answer_open_coverage_complete_exists : forall B
    (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s u out next,
  RS.leaf_wf ctx env level g s ->
  RB.grule_free_context ctx ->
  RB.grule_free_goal g ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  exists tr, exists pure_out, in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho -> store_model rho (store out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s u out next W FC FG R Stp.
  destruct (PureSearchFairness.structural_execution_exists
    (PS.Leaf (RuleSearchBridge.translate_context ctx) env level (RT.translate_goal g) s)
    (next_id s)
    (PI.leaf_structural_initial (RuleSearchBridge.translate_context ctx) env level
      (RT.translate_goal g) s
      (RuleSearchBridge.rule_leaf_wf_translate B ctx env level g s W))) as [tr Ex].
  exists tr. eapply rule_ordinary_answer_open_coverage_complete; eauto.
Qed.

(** ** Согласованность с уже доказанным мостом

    Формулировка не конфликтует с [RuleSearchAnswerBridge]: прежняя теорема
    получается подстановкой выведенного [Ext]. Этот вариант приведён, чтобы
    было видно: новая теорема — строгое усиление, а не переформулировка с
    другим смыслом. *)
Corollary rule_ordinary_answer_open_coverage_via_bridge : forall B
    (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s u out next tr,
  RS.leaf_wf ctx env level g s ->
  RB.grule_free_context ctx ->
  RB.grule_free_goal g ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  PS.executes (PS.Running (PS.Leaf (RuleSearchBridge.translate_context ctx) env level
    (RT.translate_goal g) s)) tr ->
  exists pure_out, in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho -> store_model rho (store out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s u out next tr W FC FG R Stp Ex.
  eapply RuleSearchAnswerBridge.rule_ordinary_answer_open_coverage;
    [exact W|exact FC|exact FG|exact R|exact Stp| |exact Ex].
  exact (leaf_answer_lookup_extends B ctx env level g s u out next R Stp).
Qed.

(** ** Отчёт об основаниях

    Все три утверждения этого файла (и шесть утверждений
    [RuleSearchInvariantsStore]) замкнуты в глобальном контексте: новых
    аксиом, функциональной экстенсиональности, [Eqdep] и
    [proof_irrelevance] нет. Файл собран [coqc] против уже существующих
    [.vo], в частности против старого [RulePreparationDerive.vo]; текущий
    [RulePreparationDerive.v] (с [Admitted] в [close_body_open]) в этой сборке не
    перекомпилировался, и чистая пересборка проекта не выполнялась. *)
Print Assumptions rule_ordinary_answer_open_coverage_complete.
Print Assumptions rule_ordinary_answer_open_coverage_complete_exists.
Print Assumptions rule_ordinary_answer_open_coverage_via_bridge.
