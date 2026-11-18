From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.Search.RuleSearchStoreInvariant
  Rule.Search.RuleSearchFreshness
  Rule.Reduction.RuleReductionSyntacticMatching.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module M := Matching.Matching.
Module MS := Matching.MatchingSoundness.
Module RS := RuleSearch.

(** * Перенос равенства сопоставления на финальную подстановку

    Предыдущий файл маршрута — [Rule.Reduction.RuleReductionSyntacticMatching] — доказал
    синтаксическое равенство чистых формул после успешной подготовки:

      [solution_goal (match_image vs sigma) (goal_map_norm (store s) S Ga)
         = goal_map_norm (store s) S Gq].

    Равенство согласуется с подстановкой, моделирующей последующее
    хранилище [store out]. Достаточно, чтобы оно расширяло исходное
    хранилище в смысле [lookup_extends]; для фактического ответа поиска это
    расширение выводится ниже. При нормализуемости [store out] такой моделью
    служит его нормальная подстановка.

    Ключевое наблюдение [solution_goal_norm_model]: применение модели
    хранилища к нормализованной цели даёт тот же результат, что применение
    её к исходной цели. По [store_model_restrict] модель расширяющего
    хранилища моделирует и исходное. Так на стороне запроса устраняется
    старая нормализация; на стороне посылки она остаётся под действием
    сопоставления. Перестановка нормализации с произвольной подстановкой
    здесь не используется и в общем случае неверна:
    [tests.RuleSyntacticMatchingExamples.norm_instance_do_not_commute].

    Порядок подстановок. Равенство из [RuleReductionSyntacticMatching] содержит
    [match_image], применённый к нормализованной в исходном хранилище
    посылке. Перенос сохраняет этот порядок: сначала [match_image vs sigma],
    затем финальная подстановка. Этому соответствует композиция
    [fun v => instance rho (match_image vs sigma v)],
    что и выражает лемма о композиции [solution_goal_compose]. Обратная
    композиция и перестановка подстановок не утверждаются и, как показано
    в [RuleReductionSyntacticMatching], неверны в общем случае.

    Используемые факты о хранилищах:

    - расширение [lookup_extends (store s) (store out)] берётся из
      фактического ответа ([RuleSearchStoreInvariant.leaf_answer_lookup_extends]);
    - отсутствие имён списка [vs] в [store out] вносится явной гипотезой
      [store_absent vs (store out)]; соответствующий результат для ответа
      при дополнительных условиях находится в
      [Rule.Search.RuleSearchFreshnessConnection.query_answer_store_absent].
      Из отсутствия следует, что при нормализуемости хранилища его
      нормальная подстановка тождественна на [vs]
      ([normal_substitution_fresh]) и что модель можно переопределять на [vs]
      ([store_model_reassign_absent]);
    - нормальная подстановка моделирует финальное хранилище
      ([normal_substitution_is_model]) и сохраняет образы нормальных форм
      ([norm_term_instance_closed] из [RulePreparation]).

    Все равенства здесь синтаксические. Модель хранилища — подстановка,
    удовлетворяющая его связям, а не модель истинности формул; ни модели
    Крипке, ни корректность секвенции [derive] здесь не рассматриваются.
    Фактические свидетели рассматриваются в [RuleDerivedWitnesses].

    Ни аксиом, ни [FE], ни [Eqdep], ни [proof_irrelevance] не используется. *)

(** ** 1. Термы: вложение, композиция и прозрачность нормализации

    Вспомогательные факты о термах позволяют перенести рассуждение на
    чистые цели и программные формулы: [solution_term] действует на
    термовые компоненты формулы при подстановке, а [RP.norm_term] —
    соответствующая операция нормализации. *)

(** Для вложенного runtime-терма действие [solution_term] совпадает с
    вложением результата [instance]: логические переменные заменяются,
    а eigen-переменные и конструкторы терма сохраняются. *)
Lemma solution_term_lift_runtime : forall B (rho : variable -> runtime_term)
    (u : runtime_term),
  solution_term rho (lift_runtime (B := B) u) =
  lift_runtime (instance rho u).
Proof.
  intros B rho u; induction u as [x|x|z|c|a IHa b IHb]; simpl.
  - reflexivity.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Композиция листовых подстановок: применение [rho] после [sigma] равно
    применению композиции [fun v => instance rho (sigma v)]. Порядок
    существенен и сохранён буквально. *)
Lemma solution_term_compose : forall B (rho sigma : variable -> runtime_term)
    (t : term B),
  solution_term rho (solution_term sigma t) =
  solution_term (fun v => instance rho (sigma v)) t.
Proof.
  intros B rho sigma t; induction t as [x|x|z|c|a IHa b IHb]; simpl.
  - (* переменная: обе стороны — вложение образа композиции *)
    rewrite solution_term_lift_runtime. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Если [s] нормализуемо и [rho] моделирует [s], применение [rho] к
    нормализованному терму совпадает с применением к исходному терму.
    В случае логической переменной используются корректность нормальной
    формы и [normal_instance]; связанные и eigen-переменные не заменяются. *)
Lemma solution_term_norm_model : forall B (s : StoreImpl.t)
    (S : store_normalizes s) (rho : variable -> runtime_term) (t : term B),
  store_model rho s ->
  solution_term rho (RP.norm_term (B := B) s S t) = solution_term rho t.
Proof.
  intros B s S rho t; induction t as [x|x|z|c|a IHa b IHb]; simpl; intros M.
  - (* переменная: нормальная форма сохраняет образ в модели *)
    rewrite (solution_term_lift_runtime B rho (RP.norm_var s S x)).
    rewrite <- (normal_instance s (LVar x) (RP.norm_var s S x) rho
      (normal_form_correct s S (LVar x)) M).
    reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** ** 2. Чистые формулы: прозрачность и композиция

    Прозрачность нормализации и закон композиции поднимаются совместной
    индукцией на взаимный синтаксис целей и программных формул. Это
    позволяет выразить применение сопоставления к старой нормальной форме
    с последующим применением модели хранилища. *)

(** Для цели и программной формулы нормализация относительно [s] не меняет
    результат применения [rho], если [s] нормализуемо и [rho] — его модель.
    Равенства относятся к синтаксису формул, а не к их истинности. *)
Theorem solution_goal_norm_model_both :
  (forall B (g : PureFormulas.goal B) (s : StoreImpl.t)
      (S : store_normalizes s) (rho : variable -> runtime_term),
     store_model rho s ->
     solution_goal rho (goal_map_norm s S g) = solution_goal rho g) /\
  (forall B (c : PureFormulas.clause B) (s : StoreImpl.t)
      (S : store_normalizes s) (rho : variable -> runtime_term),
     store_model rho s ->
     solution_clause rho (clause_map_norm s S c) = solution_clause rho c).
Proof.
  apply (PureFormulas.formula_mutual_ind
    (fun B (g : PureFormulas.goal B) =>
       forall (s : StoreImpl.t) (S : store_normalizes s)
         (rho : variable -> runtime_term),
         store_model rho s ->
         solution_goal rho (goal_map_norm s S g) = solution_goal rho g)
    (fun B (c : PureFormulas.clause B) =>
       forall (s : StoreImpl.t) (S : store_normalizes s)
         (rho : variable -> runtime_term),
         store_model rho s ->
         solution_clause rho (clause_map_norm s S c) = solution_clause rho c)).
  - intros B0 p t s S rho M. simpl.
    rewrite (solution_term_norm_model B0 s S rho t M). reflexivity.
  - intros B0 a b s S rho M. simpl.
    rewrite (solution_term_norm_model B0 s S rho a M),
      (solution_term_norm_model B0 s S rho b M). reflexivity.
  - intros B0 s S rho M. reflexivity.
  - intros B0 s S rho M. reflexivity.
  - intros B0 a Ha b Hb s S rho M. simpl. rewrite (Ha s S rho M), (Hb s S rho M).
    reflexivity.
  - intros B0 a Ha b Hb s S rho M. simpl. rewrite (Ha s S rho M), (Hb s S rho M).
    reflexivity.
  - intros B0 a Ha s S rho M. simpl.
    rewrite (Ha s S rho M). reflexivity.
  - intros B0 a Ha s S rho M. simpl.
    rewrite (Ha s S rho M). reflexivity.
  - intros B0 c Hc a Ha s S rho M. simpl.
    rewrite (Hc s S rho M), (Ha s S rho M). reflexivity.
  - intros B0 n t s S rho M. simpl.
    rewrite (solution_term_norm_model B0 s S rho t M). reflexivity.
  - intros B0 g Hg n t s S rho M. simpl.
    rewrite (Hg s S rho M), (solution_term_norm_model B0 s S rho t M).
    reflexivity.
  - intros B0 c Hc s S rho M. simpl. rewrite (Hc s S rho M). reflexivity.
  - intros B0 c Hc d Hd s S rho M. simpl. rewrite (Hc s S rho M),
      (Hd s S rho M). reflexivity.
Qed.

(** Для цели нормализацию можно убрать после применения модели того же
    хранилища; для произвольной подстановки это не утверждается. *)
Corollary solution_goal_norm_model : forall B (s : StoreImpl.t)
    (S : store_normalizes s) (rho : variable -> runtime_term)
    (g : PureFormulas.goal B),
  store_model rho s ->
  solution_goal rho (goal_map_norm s S g) = solution_goal rho g.
Proof.
  intros B s S rho g M. exact (proj1 solution_goal_norm_model_both B g s S rho M).
Qed.

(** На чистых целях и программных формулах последовательное применение
    [sigma], затем [rho], совпадает с указанной поточечной композицией.
    Связанные и eigen-переменные при этом не подставляются. *)
Theorem solution_goal_compose_both :
  (forall B (g : PureFormulas.goal B) (rho sigma : variable -> runtime_term),
     solution_goal rho (solution_goal sigma g) =
     solution_goal (fun v => instance rho (sigma v)) g) /\
  (forall B (c : PureFormulas.clause B) (rho sigma : variable -> runtime_term),
     solution_clause rho (solution_clause sigma c) =
     solution_clause (fun v => instance rho (sigma v)) c).
Proof.
  apply (PureFormulas.formula_mutual_ind
    (fun B (g : PureFormulas.goal B) =>
       forall (rho sigma : variable -> runtime_term),
         solution_goal rho (solution_goal sigma g) =
         solution_goal (fun v => instance rho (sigma v)) g)
    (fun B (c : PureFormulas.clause B) =>
       forall (rho sigma : variable -> runtime_term),
         solution_clause rho (solution_clause sigma c) =
         solution_clause (fun v => instance rho (sigma v)) c)).
  - intros B0 p t rho sigma. simpl. rewrite (solution_term_compose B0 rho sigma t).
    reflexivity.
  - intros B0 a b rho sigma. simpl.
    rewrite (solution_term_compose B0 rho sigma a),
      (solution_term_compose B0 rho sigma b). reflexivity.
  - intros B0 rho sigma. reflexivity.
  - intros B0 rho sigma. reflexivity.
  - intros B0 a Ha b Hb rho sigma. simpl. rewrite (Ha rho sigma), (Hb rho sigma).
    reflexivity.
  - intros B0 a Ha b Hb rho sigma. simpl. rewrite (Ha rho sigma), (Hb rho sigma).
    reflexivity.
  - intros B0 a Ha rho sigma. simpl. rewrite (Ha rho sigma). reflexivity.
  - intros B0 a Ha rho sigma. simpl. rewrite (Ha rho sigma). reflexivity.
  - intros B0 c Hc a Ha rho sigma. simpl. rewrite (Hc rho sigma), (Ha rho sigma).
    reflexivity.
  - intros B0 n t rho sigma. simpl. rewrite (solution_term_compose B0 rho sigma t).
    reflexivity.
  - intros B0 g Hg n t rho sigma. simpl.
    rewrite (Hg rho sigma), (solution_term_compose B0 rho sigma t). reflexivity.
  - intros B0 c Hc rho sigma. simpl. rewrite (Hc rho sigma). reflexivity.
  - intros B0 c Hc d Hd rho sigma. simpl. rewrite (Hc rho sigma), (Hd rho sigma).
    reflexivity.
Qed.

(** Следствие для целей: композиция подстановок применяется в порядке
    «сначала [sigma], затем [rho]». *)
Corollary solution_goal_compose : forall B
    (rho sigma : variable -> runtime_term) (g : PureFormulas.goal B),
  solution_goal rho (solution_goal sigma g) =
  solution_goal (fun v => instance rho (sigma v)) g.
Proof.
  intros B rho sigma g. exact (proj1 solution_goal_compose_both B g rho sigma).
Qed.

(** ** 3. Свежие имена: отсутствие в финальном хранилище

    [store_absent vs st] означает, что ни одно имя из [vs] не встречается в
    видимых связях [st] — ни ключом, ни внутри образа
    ([RuleSearchFreshness.store_absent]). Если хранилище нормализуемо, его
    нормальная подстановка тождественна на [vs]; модель хранилища можно
    свободно переопределять на [vs]. *)

(** Две подстановки, совпадающие вне списка имён [vs], одинаково действуют
    на runtime-терм, в котором ни одно имя из [vs] не встречается.
    Предположений о хранилище или о том, что подстановки — модели, нет. *)
Lemma instance_fresh_insensitive : forall (rho rho' : variable -> runtime_term)
    (vs : list variable) (t : runtime_term),
  (forall x, ~ In x vs -> rho' x = rho x) ->
  (forall v, In v vs -> ~ occurs v t) ->
  instance rho' t = instance rho t.
Proof.
  intros rho rho' vs t Agree Free.
  apply MS.instance_occurs_agree. intros v O.
  destruct (in_dec variable_eq_dec v vs) as [X|X].
  - exfalso. exact (Free v X O).
  - exact (Agree v X).
Qed.

(** Нормальная подстановка нормализуемого хранилища тождественна на именах
    списка [vs], отсутствующего в хранилище: в частности, для этих имён
    нет связей по ключу. *)
Lemma normal_substitution_fresh : forall (st : StoreImpl.t)
    (S : store_normalizes st) (vs : list variable),
  store_absent vs st ->
  forall x, In x vs -> normal_substitution st S x = LVar x.
Proof.
  intros st S vs Abs x X.
  apply (normal_substitution_free st (normal_substitution st S)
    (normal_substitution_correct st S) x (proj1 Abs x X)).
Qed.

(** Если имена из [vs] отсутствуют в ключах и образах связей хранилища,
    то подстановка, совпадающая с его моделью вне [vs], также является
    моделью. Значения на именах списка могут выбираться произвольно. *)
Lemma store_model_reassign_absent : forall (st : StoreImpl.t)
    (vs : list variable) (rho rho' : variable -> runtime_term),
  store_absent vs st -> store_model rho st ->
  (forall x, ~ In x vs -> rho' x = rho x) ->
  store_model rho' st.
Proof.
  intros st vs rho rho' [Keys Imgs] M Agree x t L.
  assert (X : ~ In x vs) by (intros X; rewrite (Keys x X) in L; discriminate L).
  rewrite (Agree x X).
  rewrite (instance_fresh_insensitive rho rho' vs t Agree (Imgs x t L)).
  exact (M x t L).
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
       (прозрачность [goal_map_norm] в модели);
    3. [prepare_pure_match_final_compose] — форма композиции: подстановка
       [fun v => instance rho (match_image vs sigma v)] применяется к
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
    (goal_map_norm (store s) S Ga)) =
  solution_goal rho (goal_map_norm (store s) S Gq).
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
    (goal_map_norm (store s) S Ga)) =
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

(** (3) Форма композиции: подстановка [fun v => instance rho (match_image vs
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
  solution_goal (fun v => instance rho (M.match_image vs sigma v))
    (goal_map_norm (store s) S Ga) =
  solution_goal rho (goal_map_norm (store s) S Gq).
Proof.
  intros B level s S env q n a d vs a' d' sigma s' out Gq Ga rho
    H HQ Ha Ext M.
  rewrite <- (solution_goal_compose Empty_set rho (M.match_image vs sigma)
    (goal_map_norm (store s) S Ga)).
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
  solution_goal (fun v => instance rho (M.match_image vs sigma v))
    (goal_map_norm (store s) S Ga) =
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
    оно выводится из фактического ответа ([RuleSearchStoreInvariant]).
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
    (goal_map_norm (store s) S Ga)) =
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
    (solution_goal (M.match_image vs sigma) (goal_map_norm (store s) S Ga)) =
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
    (fun v => instance (normal_substitution (store out) Sout)
      (M.match_image vs sigma v))
    (goal_map_norm (store s) S Ga) =
  solution_goal (normal_substitution (store out) Sout)
    (goal_map_norm (store s) S Gq).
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
    [Rule.Search.RuleSearchFreshnessConnection.query_answer_store_absent]), то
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
  instance rho' t = instance rho t.
Proof.
  intros out rho rho' vs t Abs M Agree Free.
  exact (instance_fresh_insensitive rho rho' vs t Agree Free).
Qed.

(** ** Отчёт об основаниях

    Все утверждения описывают синтаксические равенства или модели связей
    хранилища; истинность формул и корректность секвенций не устанавливаются.
    Аксиомы [FE], [Eqdep] и равенство доказательств не используются.
    Общая корректность Rule-поиска и свойства производной программной
    формулы не утверждаются. *)
