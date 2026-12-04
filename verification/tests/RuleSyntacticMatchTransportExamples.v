From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport.
Require Rule.Reduction.Syntactic.RuleReductionSyntacticBridge.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module M := Matching.Matching.
Module MS := Matching.MatchingSoundness.
Module RS := RuleSearch.

(** * Перенос равенства частичного сопоставления на ответ поиска *)

(** Нормализация чистых формул совпадает с нормализацией их вложений
    в Rule и обратным переводом, в том числе под кванторами и импликациями. *)
Example pure_normalization_agrees_with_embedded_rule :
  (forall B (g : PureFormulas.goal B) s S,
    RT.translate_goal (RP.norm_goal s S (RF.embed_goal g)) =
    solution_goal (normal_substitution s S) g) /\
  (forall B (d : PureFormulas.clause B) s S,
    RT.translate_clause (RP.norm_clause s S (RF.embed_clause d)) =
    solution_clause (normal_substitution s S) d).
Proof.
  split; intros.
  - now rewrite RuleReductionSyntacticBridge.bridge_translate_norm_goal,
      (proj1 RT.translate_embed).
  - now rewrite RuleReductionSyntacticBridge.bridge_translate_norm_clause,
      (proj2 RT.translate_embed).
Qed.

(** ** 4. Перенос равенства сопоставления на последующее хранилище

    Последовательно получаются следующие формы равенства. В этом разделе
    фактический ответ не требуется: где необходимо, расширение хранилища
    задаётся явно.

    1. [prepare_pure_match_final_congruence] — чистая конгруэнтность: то же
       равенство [RuleReductionSyntacticMatching], к обеим сторонам которого
       применена произвольная подстановка [rho];
    2. [prepare_pure_match_final_model] — удобная форма: [rho] моделирует
       расширяющее хранилище, поэтому старая нормализация в запросе исчезает
        (прозрачность нормальной подстановки в модели);
    3. [prepare_pure_match_final_compose] — форма композиции: подстановка
       [fun v => subst_logical rho (match_image vs sigma v)] применяется к
       нормализованной чистой посылке, и равенство читается как «подстановка
       [rho] после сопоставления». *)

(** (1) При успешной подготовке и успешном инстанцировании переводов запроса
    и подготовленной посылки исходное равенство сохраняется после применения
    произвольной [rho] к обеим сторонам. Модель хранилища не требуется. *)
Theorem prepare_pure_match_final_congruence : forall B (level : nat)
    (s : state) (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state)
    (Gq Ga : PureFormulas.goal Empty_set)
    (rho : variable -> runtime_term),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  inst_pure env (RT.translate_goal q) = Some Gq ->
  inst_pure env (RT.translate_goal a') = Some Ga ->
  solution_goal rho (solution_goal (M.match_image vs sigma)
     (solution_goal (normal_substitution (store s) S) Ga)) =
   solution_goal rho (solution_goal (normal_substitution (store s) S) Gq).
Proof.
  intros B level s S env q n a d vs a' d' sigma s' Gq Ga rho H HQ Ha.
  apply (f_equal (solution_goal rho)).
  exact (prepare_pure_match_image_flat B level s S env q n a d vs a' d' sigma s'
    Gq Ga H HQ Ha).
Qed.

(** (2) Если последующее хранилище расширяет исходное и [rho] моделирует
    последующее хранилище, старая нормализация запроса исчезает. В левой
    части нормализация посылки под сопоставлением сохраняется. *)
Theorem prepare_pure_match_final_model : forall B (level : nat)
    (s : state) (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state) (out : state)
    (Gq Ga : PureFormulas.goal Empty_set)
    (rho : variable -> runtime_term),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  inst_pure env (RT.translate_goal q) = Some Gq ->
  inst_pure env (RT.translate_goal a') = Some Ga ->
  lookup_extends (store s) (store out) ->
  store_model rho (store out) ->
  solution_goal rho (solution_goal (M.match_image vs sigma)
     (solution_goal (normal_substitution (store s) S) Ga)) =
  solution_goal rho Gq.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' out Gq Ga rho
    H HQ Ha Ext M.
  rewrite (prepare_pure_match_final_congruence B level s S env q n a d vs a'
    d' sigma s' Gq Ga rho H HQ Ha).
  (* модель финального хранилища моделирует и исходное *)
  apply solution_goal_norm_model.
  exact (store_model_restrict rho (store s) (store out) Ext M).
Qed.

(** (3) Форма композиции: подстановка [fun v => subst_logical rho (match_image vs
    sigma v)] применяется к нормализованной чистой посылке. Порядок
    «сначала сопоставление, затем [rho]» сохранён буквально; обратный
    порядок не утверждается. Тип также содержит условия расширения и модели,
    хотя это равенство получается уже конгруэнтностью. *)
Theorem prepare_pure_match_final_compose : forall B (level : nat)
    (s : state) (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state) (out : state)
    (Gq Ga : PureFormulas.goal Empty_set)
    (rho : variable -> runtime_term),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  inst_pure env (RT.translate_goal q) = Some Gq ->
  inst_pure env (RT.translate_goal a') = Some Ga ->
  lookup_extends (store s) (store out) ->
  store_model rho (store out) ->
  solution_goal (fun v => subst_logical rho (M.match_image vs sigma v))
     (solution_goal (normal_substitution (store s) S) Ga) =
   solution_goal rho (solution_goal (normal_substitution (store s) S) Gq).
Proof.
  intros B level s S env q n a d vs a' d' sigma s' out Gq Ga rho
    H HQ Ha Ext M.
  rewrite <- (solution_goal_compose Empty_set rho (M.match_image vs sigma)
     (solution_goal (normal_substitution (store s) S) Ga)).
  exact (prepare_pure_match_final_congruence B level s S env q n a d vs a' d'
    sigma s' Gq Ga rho H HQ Ha).
Qed.

(** (3') При тех же условиях расширения и модели композиция действует на
    нормализованную чистую посылку, а справа [rho] применяется к чистому
    запросу без старой нормализации. *)
Corollary prepare_pure_match_final_compose_model : forall B (level : nat)
    (s : state) (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state) (out : state)
    (Gq Ga : PureFormulas.goal Empty_set)
    (rho : variable -> runtime_term),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  inst_pure env (RT.translate_goal q) = Some Gq ->
  inst_pure env (RT.translate_goal a') = Some Ga ->
  lookup_extends (store s) (store out) ->
  store_model rho (store out) ->
  solution_goal (fun v => subst_logical rho (M.match_image vs sigma v))
     (solution_goal (normal_substitution (store s) S) Ga) =
  solution_goal rho Gq.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' out Gq Ga rho
    H HQ Ha Ext M.
  rewrite (prepare_pure_match_final_compose B level s S env q n a d vs a' d'
    sigma s' out Gq Ga rho H HQ Ha Ext M).
  apply solution_goal_norm_model.
  exact (store_model_restrict rho (store s) (store out) Ext M).
Qed.


(** ** 5. Привязка к фактическому конечному ответу поиска запроса

    Расширение [lookup_extends (store s) (store out)] не предполагается:
    оно выводится из фактического ответа ([RuleSearchInvariantsStore]).
    Стартовый лист — это лист запроса в состоянии [s']; подготовка не меняет
    хранилище ([prepare_store_same]), поэтому расширение переносится на
    [store s]. Модель хранилища ответа по-прежнему задаётся явно. *)

(** Если из листа запроса в подготовленном состоянии достижимо дерево,
    делающее шаг с ответом [out], то любая модель хранилища ответа даёт
    равенство после применения модели к обеим сторонам: к нормализованной
    посылке после сопоставления и к чистому запросу.
    Предполагаются также успешная подготовка и оба чистых инстанцирования. *)
Theorem prepare_pure_match_answered : forall B (ctx : RF.context)
    (level : nat) (s : state) (S : store_normalizes (store s))
    (env : environment B) (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state)
    (Gq Ga : PureFormulas.goal Empty_set)
    (u : RS.search_tree) (out : state) (next : RS.configuration)
    (rho : variable -> runtime_term),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  inst_pure env (RT.translate_goal q) = Some Gq ->
  inst_pure env (RT.translate_goal a') = Some Ga ->
  RS.tree_reaches (RS.RLeaf ctx env level q s') u ->
  RS.step u (RS.RAnswer out) next ->
  store_model rho (store out) ->
  solution_goal rho (solution_goal (M.match_image vs sigma)
     (solution_goal (normal_substitution (store s) S) Ga)) =
  solution_goal rho Gq.
Proof.
  intros B ctx level s S env q n a d vs a' d' sigma s' Gq Ga u out next rho
    H HQ Ha Reach Stp M.
  (* хранилище ответа расширяет хранилище запроса, а подготовка не меняет
     хранилище: [store s' = store s] *)
  assert (Ext' : lookup_extends (store s') (store out)).
  { exact (leaf_answer_lookup_extends B ctx env level q s' u out next Reach Stp). }
  rewrite (prepare_store_same (B := B) level s S env q n a d vs a' d' sigma s'
    H) in Ext'.
  exact (prepare_pure_match_final_model B level s S env q n a d vs a' d' sigma
    s' out Gq Ga rho H HQ Ha Ext' M).
Qed.

(** ** 6. Конкретная финальная нормальная подстановка

    Если финальное хранилище нормализуемо, ответ доставляет конкретную
    подстановку [normal_substitution (store out) S'], которая моделирует
    финальное хранилище ([normal_substitution_is_model]) и потому годится
    как [rho] в теореме выше. Нормализуемость хранилища ответа здесь
    предполагается, а не выводится из самого факта ответа. *)

(** При условиях успешной подготовки, инстанцирования и фактического ответа
    нормальная подстановка хранилища ответа даёт указанное равенство; старая
    нормализация устранена только на стороне запроса. *)
Corollary prepare_pure_match_answered_normal : forall B (ctx : RF.context)
    (level : nat) (s : state) (S : store_normalizes (store s))
    (env : environment B) (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state)
    (Gq Ga : PureFormulas.goal Empty_set)
    (u : RS.search_tree) (out : state) (next : RS.configuration)
    (Sout : store_normalizes (store out)),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  inst_pure env (RT.translate_goal q) = Some Gq ->
  inst_pure env (RT.translate_goal a') = Some Ga ->
  RS.tree_reaches (RS.RLeaf ctx env level q s') u ->
  RS.step u (RS.RAnswer out) next ->
  solution_goal (normal_substitution (store out) Sout)
     (solution_goal (M.match_image vs sigma)
       (solution_goal (normal_substitution (store s) S) Ga)) =
  solution_goal (normal_substitution (store out) Sout) Gq.
Proof.
  intros B ctx level s S env q n a d vs a' d' sigma s' Gq Ga u out next Sout
    H HQ Ha Reach Stp.
  eapply prepare_pure_match_answered
    with (rho := normal_substitution (store out) Sout); eauto.
  apply normal_substitution_is_model.
Qed.


(** Форма композиции для нормальной подстановки [theta] хранилища ответа:
    сначала сопоставление, затем [theta]. Композиция действует на
    нормализованную посылку; справа также сохранена старая нормализация
    запроса. *)
Corollary prepare_pure_match_answered_normal_compose :
  forall B (ctx : RF.context) (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state)
    (Gq Ga : PureFormulas.goal Empty_set)
    (u : RS.search_tree) (out : state) (next : RS.configuration)
    (Sout : store_normalizes (store out)),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  inst_pure env (RT.translate_goal q) = Some Gq ->
  inst_pure env (RT.translate_goal a') = Some Ga ->
  RS.tree_reaches (RS.RLeaf ctx env level q s') u ->
  RS.step u (RS.RAnswer out) next ->
  solution_goal
    (fun v => subst_logical (normal_substitution (store out) Sout)
      (M.match_image vs sigma v))
     (solution_goal (normal_substitution (store s) S) Ga) =
  solution_goal (normal_substitution (store out) Sout)
     (solution_goal (normal_substitution (store s) S) Gq).
Proof.
  intros B ctx level s S env q n a d vs a' d' sigma s' Gq Ga u out next Sout
    H HQ Ha Reach Stp.
  eapply prepare_pure_match_final_compose
    with (rho := normal_substitution (store out) Sout) (s := s)
         (out := out); eauto.
  - (* расширение хранилища из фактического ответа *)
    assert (Ext' : lookup_extends (store s') (store out)).
    { exact (leaf_answer_lookup_extends B ctx env level q s' u out next Reach Stp). }
    rewrite (prepare_store_same (B := B) level s S env q n a d vs a' d' sigma s'
    H) in Ext'.
    exact Ext'.
  - apply normal_substitution_is_model.
Qed.

(** ** 7. Свежесть: финальная подстановка тождественна на [vs]

    Если вдобавок [store_absent vs (store out)] (это при дополнительных
    условиях даёт
    [Rule.Search.Freshness.RuleSearchFreshnessConnection.query_answer_store_absent]), то
    финальная нормальная подстановка оставляет свежие имена переменными.
    Это относится к самим логическим переменным из [vs]. Образы
    [match_image vs sigma] могут содержать другие переменные, поэтому
    финальная подстановка может их изменить; неподвижность образов здесь
    не утверждается. *)

(** При явно заданном отсутствии списка имён [vs] в нормализуемом
    хранилище ответа его нормальная подстановка оставляет каждое имя списка
    логической переменной. Условия подготовки и ответа включены для связи
    с поиском, но это свойство следует из одного отсутствия. *)
Corollary prepare_answer_normal_substitution_fresh : forall B (ctx : RF.context)
    (level : nat) (s : state) (S : store_normalizes (store s))
    (env : environment B) (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state)
    (u : RS.search_tree) (out : state) (next : RS.configuration)
    (Sout : store_normalizes (store out)),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  RS.tree_reaches (RS.RLeaf ctx env level q s') u ->
  RS.step u (RS.RAnswer out) next ->
  store_absent vs (store out) ->
  forall x, In x vs -> normal_substitution (store out) Sout x = LVar x.
Proof.
  intros B ctx level s S env q n a d vs a' d' sigma s' u out next Sout
    H Reach Stp Abs x X.
  exact (normal_substitution_fresh (store out) Sout vs Abs x X).
Qed.

(** Если подстановки совпадают вне списка [vs], они одинаково действуют на
    runtime-терм без вхождений имён из этого списка. Указанные в формулировке
    отсутствие имён в хранилище и условие модели для этого равенства не
    используются; они согласуют его с контекстом предыдущего результата. *)
Corollary instance_final_fresh_insensitive :
  forall (out : state) (rho rho' : variable -> runtime_term)
    (vs : list variable) (t : runtime_term),
  store_absent vs (store out) -> store_model rho (store out) ->
  (forall x, ~ In x vs -> rho' x = rho x) ->
  (forall v, In v vs -> ~ occurs v t) ->
  subst_logical rho' t = subst_logical rho t.
Proof.
  intros out rho rho' vs t Abs M Agree Free.
  exact (instance_fresh_insensitive rho rho' vs t Agree Free).
Qed.

(** Перенос даёт синтаксические равенства и модели связей хранилища.
    Чтобы перейти к цельному фактическому ответу, далее выделяем конечную
    трассу и разбираем, как её части используют подготовку. *)
