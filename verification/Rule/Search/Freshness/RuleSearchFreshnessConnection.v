From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke
  Substitution.Substitution Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Matching.Matching Matching.MatchingSoundness Unification.Unification
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Rule.Preparation.RulePreparationMatchingSemantics
  Rule.Search.Invariants.RuleSearchInvariantsStore.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.
Module RSF := RuleSearchFreshness.
Module RMS := RulePreparationMatchingSemantics.
Module MT := Matching.Matching.

(** * Связь сильного инварианта свежести с фактическим ответом запроса

    Файл замыкает цепочку от успешной подготовки [GRule] до семантики
    конечного ответа query-поиска:

    1. Стартовый лист запроса после [prepare] удовлетворяет СИЛЬНОМУ
       инварианту [tree_fresh_strong]. На
       листьях [tree_fresh_strong] совпадает с [tree_fresh] определённо,
       поэтому достаточно готовой леммы
       [RuleSearchFreshness.prepare_query_leaf_fresh]: её гипотезы — это
       ровно корректность входа ([goal_wf] запроса, [environment_wf],
       [context_wf] на границе [next_id s]) и [fresh_state]. Вложенные
       [GRule] внутри запроса сохраняются: [goal_wf] для [GRule] требует
       корректности всех четырёх компонент, а [goal_fresh_wf] переносит её
       на свежесть по всем компонентам.
    2. Всякий конечный ответ, достижимый из этого листа, сохраняет
       отсутствие выделенных имён [vs] в хранилище
       ([query_answer_store_absent]) — по [tree_fresh_strong_reaches] и
       [answer_store_absent_strong], БЕЗ постулирования
        [step_fresh_obligation]: вместо ложного слабого обязательства
        доказано сохранение усиленного инварианта [step_fresh_strong].
    3. На фактическом ответе получается точная семантическая связь
       сопоставления ([query_answer_matching_link]): при реализации
       хранилища ответа оценкой [ρ] истинность открытой посылки [a'] под
       [σX]-оценкой эквивалентна истинности запроса [q] под исходной
       оценкой. Мост — [RulePreparationMatchingSemantics.matching_premise_link_from_answer]:
       [lookup_extends (store s') (store out)] даётся
       [RuleSearchInvariantsStore.leaf_answer_lookup_extends], а все
       предпосылки свежести — леммами [RuleSearchFreshness.prepare_*].

    Семантическая связь в пункте 3 по-прежнему предполагает предъявленные
    деревья и уравнение сопоставления: сам факт наличия ответа не заменяет
    эти гипотезы в формулировке. Общая корректность поиска здесь не
    объявляется. Если какая-либо предпосылка окажется ложной,
    связь просто не применится — заключение нигде не постулируется. *)

(** ** Свежесть хранилища любого конечного ответа запроса

    Ответ [out], достижимый из стартового листа запроса, не содержит [vs]
    ни как ключи, ни внутри образов. Доказательство — перенос сильного
    инварианта по достижимости и разбор шага ответа; гипотеза об
    обязательстве шага не требуется. *)

Theorem query_answer_store_absent : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (ctx : RF.context) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) vs (a' : RF.goal B) (d' : RF.clause B)
    sigma (s' : state) (u : RS.search_tree) (out : state)
    (next : RS.configuration),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  fresh_state s ->
  RF.goal_wf (next_id s) level q ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RF.context_wf (next_id s) level ctx ->
  RS.tree_reaches (RS.RLeaf ctx env level q s') u ->
  RS.step u (RS.RAnswer out) next ->
  store_absent vs (store out).
Proof.
  intros B level s S env ctx q n a d k vs a' d' sigma s' u out next
    P FS Wq We Wc R Stp.
  exact (answer_store_absent_strong vs B ctx env level q s' u out next
    (RSF.prepare_query_leaf_fresh B level s S env ctx q n a d k vs a' d' sigma
      s' P FS Wq We Wc)
    R Stp).
Qed.

(** ** Семантическая связь сопоставления на фактическом ответе

    Пусть подготовка успешна, вход корректен, деревья запроса и посылки
    инстанцированы, а синтаксическое уравнение сопоставления выполнено на
    нормализованных деревьях. Тогда для КАЖДОГО конечного ответа [out],
    достижимого из листа запроса, и каждой реализации [ρ] его хранилища:
    посылка [a'] истинна в мире [w] при [σX]-оценке окружения тогда и
    только тогда, когда запрос [q] истинен в том же мире при исходной оценке.

    Предпосылки проверены явно: [fresh_state] и wf входа (они же дают
    свежесть [vs] и [dom σX ⊆ vs] через леммы [prepare_*]);
    нормализуемость [store s] — параметр [S]; будущее состояние [out] и
    оценка [ρ] входят универсально, [lookup_extends (store s') (store out)]
    берётся из фактической достижимости и фактического ответа, а не из
    гипотезы. *)

Section SemanticLink.
  Context (M : kripke_model).

  Theorem query_answer_matching_link : forall B level
      (env : environment B) (ctx : RF.context) (s : state)
      (S : store_normalizes (store s)) (q : RF.goal B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      (k : RF.goal B) (vs : list variable) (a' : RF.goal B)
      (d' : RF.clause B) (sigma : StoreImpl.t) (s' : state)
      (tq ta : RP.goal_tree Empty_set),
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
    fresh_state s ->
    RF.goal_wf (next_id s) level q ->
    @PureFormulas.environment_wf B (next_id s) level env ->
    RP.inst_tree env q = Some tq ->
    RP.inst_tree env a' = Some ta ->
    RP.tree_instance (MT.match_image vs sigma)
      (RP.tree_map_term (RP.norm_term (store s) S) ta) =
      RP.tree_map_term (RP.norm_term (store s) S) tq ->
    forall (u : RS.search_tree) (out : state) (next : RS.configuration)
      (w : world M) (rho : valuation M Empty_set),
      RS.tree_reaches (RS.RLeaf ctx env level q s') u ->
      RS.step u (RS.RAnswer out) next ->
      SubstitutionSemantics.realizes M rho (store out) ->
      (forces_goal M w
         (environment_valuation M
           (substituted_valuation M rho (RMS.derive_sigma sigma)) env)
         (RT.translate_goal a') <->
       forces_goal M w (environment_valuation M rho env)
         (RT.translate_goal q)).
  Proof.
    intros B level env ctx s S q n a d k vs a' d' sigma s' tq ta
      P FS Wq We Iq Ia Hmatch u out next w rho R Stp Real.
    (* [store s' = store s] и перенос реализации с ответа на подготовку. *)
    destruct (RP.prepare_spec B level s S env q n a d vs a' d' sigma s' P)
      as [Len [ND [Next [Same _]]]].
    pose proof (RuleSearchInvariantsStore.leaf_answer_lookup_extends B ctx env
      level q s' u out next R Stp) as EXT.
    rewrite Same in EXT.
    (* Предпосылки свежести — леммы о [prepare]. *)
    pose proof (RSF.prepare_sigma_domain B level s S env q n a d vs a' d'
      sigma s' P) as Dom.
    pose proof (RSF.prepare_store_absent B level s S env q n a d vs a' d'
      sigma s' P FS) as Abs.
    rewrite Same in Abs.
    pose proof (RSF.prepare_vs_above B level s S env q n a d vs a' d' sigma
      s' P) as Above.
    pose proof (proj1 (RSF.goal_fresh_wf vs) B q (next_id s) level Above Wq)
      as GQ.
    pose proof (RSF.env_fresh_of_wf vs B (next_id s) level env Above We)
      as EF.
    pose proof (proj1 (RSF.inst_tree_absent vs) B q GQ env tq EF Iq) as TA.
    pose proof (proj1 (RSF.tree_absent_iff_support vs tq) TA) as TQ.
    exact (RMS.matching_premise_link_from_answer M B env s (store out) S
      q a' vs sigma tq ta w rho EXT Iq Ia Dom TQ Abs Real Hmatch).
  Qed.

  (** ** Семантическая свобода выделенных имён в ответе

    Дополнение к связи: поскольку [vs] отсутствуют в хранилище ответа
    ([query_answer_store_absent]), их значения не ограничены моделью —
    реализацию можно переопределить на логических переменных из [vs], не
    меняя остальных логических переменных и eigen-переменных и не разрушив
    реализацию хранилища ответа. Это семантическая роль обязательства
    свежести. *)

  Theorem query_answer_reassign_absent : forall B level
      (env : environment B) (ctx : RF.context) (s : state)
      (S : store_normalizes (store s)) (q : RF.goal B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      (k : RF.goal B) (vs : list variable) (a' : RF.goal B)
      (d' : RF.clause B) (sigma : StoreImpl.t) (s' : state)
      (u : RS.search_tree) (out : state) (next : RS.configuration)
      (rho rho' : valuation M Empty_set),
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
    fresh_state s ->
    RF.goal_wf (next_id s) level q ->
    @PureFormulas.environment_wf B (next_id s) level env ->
    RF.context_wf (next_id s) level ctx ->
    RS.tree_reaches (RS.RLeaf ctx env level q s') u ->
    RS.step u (RS.RAnswer out) next ->
    (forall x, ~ In x vs ->
       logical_value M rho' x = logical_value M rho x) ->
    (forall x, eigen_value M rho' x = eigen_value M rho x) ->
    SubstitutionSemantics.realizes M rho (store out) ->
    SubstitutionSemantics.realizes M rho' (store out).
  Proof.
    intros B level env ctx s S q n a d k vs a' d' sigma s' u out next
      rho rho' P FS Wq We Wc R Stp L E Real.
    exact (RSF.realizes_reassign_absent M (store out) vs rho rho'
      (query_answer_store_absent B level s S env ctx q n a d k vs a' d'
        sigma s' u out next P FS Wq We Wc R Stp)
      L E Real).
  Qed.
End SemanticLink.

(** ** Сводный результат

    В одном утверждении: для каждого конечного ответа запроса его
    хранилище свежо относительно [vs], а семантическая связь сопоставления
    выполнена на этом ответе. *)

Theorem query_answer_full_link : forall (M : kripke_model) B level
    (env : environment B) (ctx : RF.context) (s : state)
    (S : store_normalizes (store s)) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) (vs : list variable) (a' : RF.goal B)
    (d' : RF.clause B) (sigma : StoreImpl.t) (s' : state)
    (tq ta : RP.goal_tree Empty_set),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  fresh_state s ->
  RF.goal_wf (next_id s) level q ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RF.context_wf (next_id s) level ctx ->
  RP.inst_tree env q = Some tq ->
  RP.inst_tree env a' = Some ta ->
  RP.tree_instance (MT.match_image vs sigma)
    (RP.tree_map_term (RP.norm_term (store s) S) ta) =
    RP.tree_map_term (RP.norm_term (store s) S) tq ->
  forall (u : RS.search_tree) (out : state) (next : RS.configuration),
    RS.tree_reaches (RS.RLeaf ctx env level q s') u ->
    RS.step u (RS.RAnswer out) next ->
    store_absent vs (store out) /\
    (forall (w : world M) (rho : valuation M Empty_set),
       SubstitutionSemantics.realizes M rho (store out) ->
       (forces_goal M w
          (environment_valuation M
            (substituted_valuation M rho (RMS.derive_sigma sigma)) env)
          (RT.translate_goal a') <->
        forces_goal M w (environment_valuation M rho env)
          (RT.translate_goal q))).
Proof.
  intros M B level env ctx s S q n a d k vs a' d' sigma s' tq ta
    P FS Wq We Wc Iq Ia Hmatch u out next R Stp.
  split.
  - exact (query_answer_store_absent B level s S env ctx q n a d k vs a' d'
      sigma s' u out next P FS Wq We Wc R Stp).
  - intros w rho Real.
    exact (query_answer_matching_link M B level env ctx s S q n a d k vs a'
      d' sigma s' tq ta P FS Wq We Iq Ia Hmatch u out next w rho R Stp Real).
Qed.

(** ** Отчёт об основаниях

    Все леммы — «Closed under the global context»: аксиом, FE, Eqdep и
    равенства доказательств нет; допущенный [RulePreparationDerive.close_body_open] не
    используется. Общая soundness поиска здесь не объявляется — для неё
    нужны ∀-случай и индуктивная денотация; настоящий файл даёт лишь
    точную связь сопоставления на каждом конкретном конечном ответе. *)
