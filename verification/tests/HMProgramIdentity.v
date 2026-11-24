From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.Search.RuleSearch
  Rule.Search.Scheduling.RuleSearchSchedulingFairness
  Rule.Reduction.Certificate.RuleReductionCertificateFinite
  Rule.Reduction.Certificate.RuleReductionCertificateConstructors
  HM.Program.HMProgram.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module Cert := RuleReductionCertificateFinite.
Module Build := RuleReductionCertificateConstructors.

(** * Начальная часть поиска типа тождественной функции

    Эти утверждения фиксируют конкретные шаги машины и интерфейс оставшегося
    конечного сертификата. Они не утверждают, что сертификат тела уже найден,
    и не используют никаких предположений об инвариантах HM. *)

(** Выражение тождественной функции с индексом де Брейна. *)
Definition hm_identity : runtime_term := hlam (hvar hzero).

(** Начальное состояние оставляет идентификатор ноль для переменной ответа. *)
Definition hm_identity_initial : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Цель запрашивает произвольный тип тождественной функции. *)
Definition hm_identity_query : RF.goal Empty_set :=
  hm_query hm_identity (LVar (0, 0)).

(** Замыкание лямбда-клаузы из статической программы. *)
Definition hm_lam_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := type_lam;
     RF.closure_env := closed_environment |}.

(** Фактический атом запроса после раскрытия пустого окружения имён. *)
Definition hm_identity_target : runtime_term :=
  args3 hm_identity hnil (LVar (0, 0)).

(** Тело лямбда-клаузы после открытия трёх программных кванторов. *)
Definition hm_lam_body :
    RF.goal (option (option (option Empty_set))) :=
  RF.GExists (RF.GExists
    (RF.GAnd (RF.GEq v2 (tarrow v1 v0))
      (RF.GForall (RF.GImplies (binding_fact v0 v2)
        (typeof v5 (hcons v0 v4) v1))))).

(** Голова той же лямбда-клаузы с тремя ещё связанными именами. *)
Definition hm_lam_head :
    term (option (option (option Empty_set))) :=
  args3 (hlam v2) v1 v0.

(** Окружение связывает в обратном порядке тип, окружение и тело выражения. *)
Definition hm_lam_env :
    environment (option (option (option Empty_set))) :=
  extend_environment (LVar (3, 0))
    (extend_environment (LVar (2, 0))
      (extend_environment (LVar (1, 0)) closed_environment)).

(** Три программных квантора выделили ровно три новых имени. *)
Definition hm_lam_fresh : state :=
  {| store := StoreImpl.empty; next_id := 4 |}.

(** Лямбда-клауза действительно содержится в исходном контексте. *)
Lemma hm_lam_member : In hm_lam_closure hm_context.
Proof. unfold hm_context, hm_program, hm_lam_closure; simpl; auto 10. Qed.

(** Первый переход исходного запроса выбирает предикат и реальный контекст. *)
Lemma hm_identity_atom_step :
  RS.step
    (RS.RLeaf hm_context closed_environment 0 hm_identity_query
      hm_identity_initial)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_context hm_context 0 hm_typeof hm_identity_target
        hm_identity_initial)).
Proof. apply RS.Step_atom. reflexivity. Qed.

(** Для выбранной лямбда-клаузы машина раскрывает все три квантора и
    достигает её тела и головы с точным окружением и счётчиком имён.
    Это локальный путь обратной цепочки, а не полный ответ исходного запроса. *)
Lemma hm_identity_open_lam :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 0 type_lam hm_typeof
      hm_identity_target hm_identity_initial)
    (RS.RBackchain hm_context hm_lam_env 0
      (RF.DImplies hm_lam_body hm_typeof hm_lam_head) hm_typeof
      hm_identity_target hm_lam_fresh).
Proof.
  unfold type_lam, hm_lam_env, hm_lam_body, hm_lam_head,
    hm_identity_initial, hm_lam_fresh.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Состояние после унификации головы: тело и окружение клаузы раскрыты,
    а её тип связан с переменной типа исходного запроса. *)
Definition hm_identity_head_state : state :=
  put (3, 0) (LVar (0, 0))
    (put (2, 0) hnil (put (1, 0) (hvar hzero) hm_lam_fresh)).

(** Унификация действительно использует три выделенных имени клаузы,
    не связывая переменную типа запроса. *)
Lemma hm_identity_head_unify :
  unify [(instantiate hm_lam_env hm_lam_head, hm_identity_target)]
    hm_lam_fresh (Some hm_identity_head_state).
Proof.
  split.
  - apply store_normalizes_normal_work.
    unfold hm_lam_fresh. cbn. intros x t H.
    rewrite StoreImpl.lookup_empty in H. discriminate.
  - unfold hm_lam_env, hm_lam_head, hm_identity_target, hm_identity,
      hm_lam_fresh, args3, hlam, hvar, hzero, hnil, v0, v1, v2.
    cbn [instantiate extend_environment].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk.
    { apply Walk_free, StoreImpl.lookup_empty. }
    { constructor. }
    eapply Unify_left_success with (u := hvar hzero)
      (s' := {| store := StoreImpl.empty; next_id := 4 |}).
    { discriminate. }
    { unfold hvar, hzero. eapply Lower_walk; [constructor|].
      eapply Lower_pair_success; eapply Lower_walk; constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free. cbn [put store].
      rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { constructor. }
    eapply Unify_left_success with (u := hnil).
    { discriminate. }
    { unfold hnil. eapply Lower_walk; constructor. }
    eapply Unify_walk.
    { apply Walk_free. cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { apply Walk_free. cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    eapply Unify_left_success with (u := LVar (0, 0)).
    { discriminate. }
    { eapply Lower_walk.
      { apply Walk_free. cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty. }
      { apply Lower_variable; [discriminate|simpl; lia]. } }
    change (unify_work [] hm_identity_head_state
      (Some hm_identity_head_state)).
    constructor.
Qed.

(** После раскрытия клаузы реальный шаг применяет унификацию и переходит
    к телу с установленными связями; это по-прежнему не полный ответ. *)
Lemma hm_identity_head_step :
  RS.step
    (RS.RBackchain hm_context hm_lam_env 0
      (RF.DImplies hm_lam_body hm_typeof hm_lam_head) hm_typeof
      hm_identity_target hm_lam_fresh)
    RS.RTick
    (RS.RRunning
      (RS.RLeaf hm_context hm_lam_env 0 hm_lam_body hm_identity_head_state)).
Proof.
  eapply RS.Step_back_implies_success; [reflexivity|].
  apply hm_identity_head_unify.
Qed.

(** Выбранная обратная цепочка за четыре шага достигает тела клаузы
    лямбды с вычисленным хранилищем. *)
Lemma hm_identity_backchain_to_body :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 0 type_lam hm_typeof
      hm_identity_target hm_identity_initial)
    (RS.RLeaf hm_context hm_lam_env 0 hm_lam_body hm_identity_head_state).
Proof.
  unfold type_lam, hm_lam_env, hm_lam_body, hm_lam_head,
    hm_identity_initial, hm_lam_fresh in *.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply hm_identity_head_step|].
  apply RS.Reaches_refl.
Qed.

(** Переменная ответа не связана при унификации головы: она не является
    одной из трёх служебных переменных клаузы. *)
Lemma hm_identity_head_answer_unbound :
  StoreImpl.lookup (0, 0) (store hm_identity_head_state) = None.
Proof.
  unfold hm_identity_head_state, hm_lam_fresh, put. simpl.
  repeat rewrite StoreImpl.lookup_set_neq by discriminate.
  apply StoreImpl.lookup_empty.
Qed.

(** Исходный запрос и все девять программных замыканий корректны при
    границе один: идентификатор ответа выделен до начала поиска. *)
Lemma hm_identity_leaf_wf :
  RS.leaf_wf hm_context closed_environment 0 hm_identity_query
    hm_identity_initial.
Proof.
  unfold RS.leaf_wf, RS.state_wf, fresh_state, store_below,
    store_normalizes, scoped_store, hm_identity_initial.
  simpl. split.
  - split.
    + intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
    + split; intros x t H; rewrite StoreImpl.lookup_empty in H; discriminate.
  - split.
    + unfold hm_context, hm_program, RF.context_wf, RF.closure_wf.
      simpl. repeat (constructor; [split; [intros []|simpl; tauto]|]).
      constructor.
    + split.
      * intros [].
      * unfold hm_identity_query, hm_query, typeof, hm_identity, args3,
          hlam, hvar, hzero, hnil.
        simpl. repeat split; lia.
Qed.

(** Композиционный интерфейс для оставшегося сертификата тела: как только
    он построен для конкретного состояния, планировщик получает сертификат
    исходного запроса. Гипотеза о сертификате тела не утверждает его наличие. *)
Lemma hm_identity_certificate_from_body : forall out,
  Cert.finite_certificate
    (RS.RLeaf hm_context hm_lam_env 0 hm_lam_body hm_identity_head_state)
    out ->
  Cert.finite_certificate
    (RS.RLeaf hm_context closed_environment 0 hm_identity_query
      hm_identity_initial) out.
Proof.
  intros out Body.
  unfold hm_identity_query, hm_query, typeof.
  eapply Build.certificate_atom_member with (c := hm_lam_closure).
  - exact hm_identity_leaf_wf.
  - apply hm_lam_member.
  - unfold hm_lam_closure. simpl. unfold type_lam.
    apply Build.certificate_back_forall.
    apply Build.certificate_back_forall.
    apply Build.certificate_back_forall.
    eapply Build.certificate_back_rule with (mid := hm_identity_head_state).
    + change (unify [(instantiate hm_lam_env hm_lam_head, hm_identity_target)]
        hm_lam_fresh (Some hm_identity_head_state)).
      exact hm_identity_head_unify.
    + exact Body.
Qed.

(** Окружение после двух существующих кванторов содержит результат [5]
    и аргумент [4] перед тремя именами лямбда-клаузы. *)
Definition hm_identity_eq_env :=
  extend_environment (LVar (5, 0))
    (extend_environment (LVar (4, 0)) hm_lam_env).

(** После выделения аргумента и результата хранилище не изменяется. *)
Definition hm_identity_eq_state : state :=
  {| store := store hm_identity_head_state; next_id := 6 |}.

(** Равенство в теле лямбды до раскрытия его связанных имён. *)
Definition hm_identity_eq_goal :
    RF.goal (option (option (option (option (option Empty_set))))) :=
  RF.GEq v2 (tarrow v1 v0).

(** Продолжение после равенства вводит eigen-имя и локальное связывание. *)
Definition hm_identity_after_eq :
    RF.goal (option (option (option (option (option Empty_set))))) :=
  RF.GForall (RF.GImplies (binding_fact v0 v2)
    (typeof v5 (hcons v0 v4) v1)).

(** Фактическая конъюнкция после раскрытия обоих существований. *)
Definition hm_identity_and_goal :
    RF.goal (option (option (option (option (option Empty_set))))) :=
  RF.GAnd hm_identity_eq_goal hm_identity_after_eq.

(** Два шага существования и шаг конъюнкции раскрывают конкретную левую
    ветвь равенства. Конечное произведение ещё не означает ответ. *)
Lemma hm_identity_body_to_equality :
  RS.tree_reaches
    (RS.RLeaf hm_context hm_lam_env 0 hm_lam_body hm_identity_head_state)
    (RS.RProduct
      (RS.RLeaf hm_context hm_identity_eq_env 0 hm_identity_eq_goal
        hm_identity_eq_state)
      {| RS.rcont_context := hm_context;
         RS.rcont_binders :=
           option (option (option (option (option Empty_set))));
         RS.rcont_env := hm_identity_eq_env;
         RS.rcont_level := 0;
         RS.rcont_goal := hm_identity_after_eq |}).
Proof.
  unfold hm_lam_body, hm_identity_eq_env, hm_identity_eq_state,
    hm_identity_eq_goal, hm_identity_after_eq.
  eapply RS.Reaches_step; [apply RS.Step_exists|].
  eapply RS.Reaches_step; [apply RS.Step_exists|].
  eapply RS.Reaches_step; [apply RS.Step_and|].
  apply RS.Reaches_refl.
Qed.

(** Ответ равенства связывает исходную переменную типа со стрелкой из двух
    свежих переменных, не смешивая их до проверки тела. *)
Definition hm_identity_arrow_state : state :=
  put (0, 0) (tarrow (LVar (4, 0)) (LVar (5, 0))) hm_identity_eq_state.

(** Конкретный результат унификации равенства тела лямбды. *)
Lemma hm_identity_arrow_unify :
  unify [(LVar (3, 0), tarrow (LVar (4, 0)) (LVar (5, 0)))]
    hm_identity_eq_state (Some hm_identity_arrow_state).
Proof.
  split.
  - constructor; [split|constructor].
    + exists (LVar (0, 0)). apply Normal_variable. eapply Walk_bound.
      * unfold hm_identity_eq_state, hm_identity_head_state.
        cbn [put store]. apply StoreImpl.lookup_set_eq.
      * apply Walk_free.
        unfold hm_identity_eq_state, hm_identity_head_state, hm_lam_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty.
    + exists (tarrow (LVar (4, 0)) (LVar (5, 0))).
      unfold tarrow. cbn [snd].
      eapply Normal_pair; [constructor| |].
      * apply Normal_constant; constructor.
      * eapply Normal_pair; [constructor| |];
          apply Normal_variable, Walk_free;
          unfold hm_identity_eq_state, hm_identity_head_state, hm_lam_fresh;
          cbn [put store];
          repeat rewrite StoreImpl.lookup_set_neq by discriminate;
          apply StoreImpl.lookup_empty.
  - eapply Unify_walk.
    + eapply Walk_bound.
      * unfold hm_identity_eq_state, hm_identity_head_state.
        cbn [put store]. apply StoreImpl.lookup_set_eq.
      * apply Walk_free.
        unfold hm_identity_eq_state, hm_identity_head_state, hm_lam_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty.
    + unfold tarrow. constructor.
    + eapply Unify_left_success
        with (u := tarrow (LVar (4, 0)) (LVar (5, 0)))
             (s' := hm_identity_eq_state).
      * discriminate.
      * unfold tarrow. eapply Lower_walk; [constructor|].
        eapply Lower_pair_success.
        { eapply Lower_walk; constructor. }
        eapply Lower_walk; [constructor|].
        eapply Lower_pair_success; eapply Lower_walk;
          [apply Walk_free|apply Lower_variable; [discriminate|simpl; lia]|
           apply Walk_free|apply Lower_variable; [discriminate|simpl; lia]];
          unfold hm_identity_eq_state, hm_identity_head_state, hm_lam_fresh;
          cbn [put store];
          repeat rewrite StoreImpl.lookup_set_neq by discriminate;
          apply StoreImpl.lookup_empty.
      * unfold hm_identity_arrow_state. constructor.
Qed.

(** Равенство выдаёт именно полученное состояние подстановки. *)
Lemma hm_identity_equality_step :
  RS.step
    (RS.RLeaf hm_context hm_identity_eq_env 0 hm_identity_eq_goal
      hm_identity_eq_state)
    (RS.RAnswer hm_identity_arrow_state) RS.RStop.
Proof.
  eapply RS.Step_eq_success; [reflexivity|reflexivity|].
  exact hm_identity_arrow_unify.
Qed.

(** Продолжение конъюнкции сохраняет исходный контекст и окружение. *)
Definition hm_identity_eq_cont : RS.continuation :=
  {| RS.rcont_context := hm_context;
     RS.rcont_binders :=
       option (option (option (option (option Empty_set))));
     RS.rcont_env := hm_identity_eq_env;
     RS.rcont_level := 0;
     RS.rcont_goal := hm_identity_after_eq |}.

(** Всеобщая цель вводит eigen-имя номер шесть на уровне один. *)
Definition hm_identity_eigen_env :=
  extend_environment (EVar (6, 1)) hm_identity_eq_env.

(** Всеобщая цель сохраняет подстановку и увеличивает счётчик до семи. *)
Definition hm_identity_eigen_state : state :=
  {| store := store hm_identity_arrow_state; next_id := 7 |}.

(** Локальная мономорфная гипотеза захватывает окружение eigen-имени. *)
Definition hm_identity_binding_closure : RF.closure :=
  {| RF.closure_binders :=
       option (option (option (option (option (option Empty_set)))));
     RF.closure_clause := binding_fact v0 v2;
     RF.closure_env := hm_identity_eigen_env |}.

(** При типизации тела лямбды доступна локальная гипотеза о параметре. *)
Definition hm_identity_local_context : RF.context :=
  hm_identity_binding_closure :: hm_context.

(** Цель типизации тела после раскрытия всех окружающих связующих. *)
Definition hm_identity_body_goal :
    RF.goal (option (option (option (option (option (option Empty_set)))))) :=
  typeof v5 (hcons v0 v4) v1.

(** Выданный равенством ответ действительно продолжает произведение,
    вводит eigen-имя и добавляет ровно локальное связывание. *)
Lemma hm_identity_equality_to_body_variable :
  RS.tree_reaches
    (RS.RProduct
      (RS.RLeaf hm_context hm_identity_eq_env 0 hm_identity_eq_goal
        hm_identity_eq_state) hm_identity_eq_cont)
    (RS.RLeaf hm_identity_local_context hm_identity_eigen_env 1
      hm_identity_body_goal hm_identity_eigen_state).
Proof.
  eapply RS.Reaches_step.
  - apply RS.Step_product_answer_stop. exact hm_identity_equality_step.
  - unfold RS.resume, hm_identity_eq_cont, hm_identity_after_eq.
    eapply RS.Reaches_step; [apply RS.Step_forall|].
    eapply RS.Reaches_step; [apply RS.Step_implies|].
    apply RS.Reaches_refl.
Qed.

(** От раскрытого тела лямбды машина за конечное число шагов достигает
    запроса типизации её переменной в контексте локального связывания. *)
Lemma hm_identity_body_reaches_variable :
  RS.tree_reaches
    (RS.RLeaf hm_context hm_lam_env 0 hm_lam_body hm_identity_head_state)
    (RS.RLeaf hm_identity_local_context hm_identity_eigen_env 1
      hm_identity_body_goal hm_identity_eigen_state).
Proof.
  eapply RuleSearchSchedulingFairness.tree_reaches_trans.
  - exact hm_identity_body_to_equality.
  - exact hm_identity_equality_to_body_variable.
Qed.

(** Runtime-аргументы достигнутой цели переменной; первая компонента ещё
    разыменовывается через связь тела лямбды, вторая содержит eigen-имя. *)
Definition hm_identity_var_target : runtime_term :=
  args3 (LVar (1, 0)) (hcons (EVar (6, 1)) (LVar (2, 0)))
    (LVar (5, 0)).

(** Переход атома раскрывает именно сохранённое лексическое окружение. *)
Lemma hm_identity_variable_atom_step :
  RS.step
    (RS.RLeaf hm_identity_local_context hm_identity_eigen_env 1
      hm_identity_body_goal hm_identity_eigen_state)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_identity_local_context hm_identity_local_context 1
        hm_typeof hm_identity_var_target hm_identity_eigen_state)).
Proof. apply RS.Step_atom. reflexivity. Qed.

(** Ветка обратного вывода лямбды доходит до настоящего выбора клаузы
    для [typeof] переменной, включая равенство и локальную гипотезу. *)
Lemma hm_identity_lam_reaches_variable_select :
  RS.tree_reaches
    (RS.RBackchain hm_context closed_environment 0 type_lam hm_typeof
      hm_identity_target hm_identity_initial)
    (RS.RSelect hm_identity_local_context hm_identity_local_context 1
      hm_typeof hm_identity_var_target hm_identity_eigen_state).
Proof.
  eapply RuleSearchSchedulingFairness.tree_reaches_trans.
  - exact hm_identity_backchain_to_body.
  - eapply RuleSearchSchedulingFairness.tree_reaches_trans.
    + exact hm_identity_body_reaches_variable.
    + eapply RS.Reaches_step; [exact hm_identity_variable_atom_step|].
      apply RS.Reaches_refl.
Qed.

(** Программное замыкание правила типизации переменной. *)
Definition hm_var_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := type_var;
     RF.closure_env := closed_environment |}.

(** Правило переменной присутствует также в расширенном локальном контексте. *)
Lemma hm_identity_var_member :
  In hm_var_closure hm_identity_local_context.
Proof.
  unfold hm_identity_local_context, hm_context, hm_program, hm_var_closure.
  simpl. auto 10.
Qed.

(** Три раскрытых имени клаузы переменной, в обратном порядке: тип,
    окружение и индекс. Уровень каждого свежего логического имени равен [1]. *)
Definition hm_identity_var_env :
    environment (option (option (option Empty_set))) :=
  extend_environment (LVar (9, 1))
    (extend_environment (LVar (8, 1))
      (extend_environment (LVar (7, 1)) closed_environment)).

(** Состояние после трёх программных кванторов клаузы переменной. *)
Definition hm_identity_var_fresh : state :=
  {| store := store hm_identity_eigen_state; next_id := 10 |}.

(** Тело выбранной клаузы переменной до открытия существующего имени. *)
Definition hm_identity_var_body :
    RF.goal (option (option (option Empty_set))) :=
  RF.GExists (RF.GAnd (lookup v3 v2 v0) (binding v0 v1)).

(** Голова выбранной клаузы переменной. *)
Definition hm_identity_var_head :
    term (option (option (option Empty_set))) :=
  args3 (hvar v2) v1 v0.

(** В локальной обратной цепочке раскрытие всех трёх кванторов выделяет
    в точности имена [7], [8], [9]; это не утверждение о готовом ответе. *)
Lemma hm_identity_open_var :
  RS.tree_reaches
    (RS.RBackchain hm_identity_local_context closed_environment 1 type_var
      hm_typeof hm_identity_var_target hm_identity_eigen_state)
    (RS.RBackchain hm_identity_local_context hm_identity_var_env 1
      (RF.DImplies hm_identity_var_body hm_typeof hm_identity_var_head)
      hm_typeof hm_identity_var_target hm_identity_var_fresh).
Proof.
  unfold type_var, hm_identity_var_env, hm_identity_var_fresh,
    hm_identity_var_body, hm_identity_var_head, hm_identity_eigen_state.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** Конкретная локальная связь окружения после предыдущей унификации. *)
Lemma hm_identity_var_environment_walk :
  walk (store hm_identity_var_fresh) (LVar (2, 0)) hnil.
Proof.
  eapply Walk_bound.
  - unfold hm_identity_var_fresh, hm_identity_eigen_state,
      hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_set_eq.
  - unfold hnil. constructor.
Qed.

(** Понижение окружения клаузы переменной сохраняет eigen-имя уровня [1]
    и раскрывает старый логический указатель окружения в пустой список.
    На этом конкретном шаге нового псевдонима не создаётся. *)
Lemma hm_identity_var_lower_environment :
  lower (8, 1) (hcons (EVar (6, 1)) (LVar (2, 0)))
    hm_identity_var_fresh
    (Some (hcons (EVar (6, 1)) hnil, hm_identity_var_fresh)).
Proof.
  unfold hcons.
  eapply Lower_walk; [constructor|].
  eapply Lower_pair_success.
  - eapply Lower_walk; constructor.
  - eapply Lower_walk; [constructor|].
    eapply Lower_pair_success.
    + eapply Lower_walk; [constructor|].
      apply Lower_eigen. simpl; lia.
    + eapply Lower_walk.
      * exact hm_identity_var_environment_walk.
      * unfold hnil. constructor.
Qed.

(** Промежуточное состояние после связывания индекса переменной с нулём. *)
Definition hm_identity_var_index_state : state :=
  put (7, 1) hzero hm_identity_var_fresh.

(** Промежуточное состояние после связывания окружения клаузы. *)
Definition hm_identity_var_environment_state : state :=
  put (8, 1) (hcons (EVar (6, 1)) hnil) hm_identity_var_index_state.

(** Состояние после связывания типа клаузы с типом результата лямбды. *)
Definition hm_identity_var_head_state : state :=
  put (9, 1) (LVar (5, 0)) hm_identity_var_environment_state.

(** Конечный вывод обработки уравнений унификации головы [type_var].
    Отдельное условие нормализации входа в это утверждение не включено:
    [unify_work] — внутренняя часть отношения [unify]. *)
Lemma hm_identity_var_head_unify_work :
  unify_work [(instantiate hm_identity_var_env hm_identity_var_head,
               hm_identity_var_target)]
    hm_identity_var_fresh (Some hm_identity_var_head_state).
Proof.
  unfold hm_identity_var_env, hm_identity_var_head, hm_identity_var_target,
    args3, hvar, v0, v1, v2.
  cbn [instantiate extend_environment].
  eapply Unify_walk; [constructor|constructor|].
  apply Unify_pair; [discriminate|].
  eapply Unify_walk.
  { constructor. }
  { eapply Walk_bound.
    { unfold hm_identity_var_fresh, hm_identity_eigen_state,
        hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_set_eq. }
    { unfold hvar. constructor. } }
  apply Unify_pair; [discriminate|].
  eapply Unify_walk; [constructor|constructor|].
  apply Unify_equal.
  eapply Unify_walk.
  { apply Walk_free.
    unfold hm_identity_var_fresh, hm_identity_eigen_state,
      hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state,
      hm_lam_fresh.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_empty. }
  { unfold hzero. constructor. }
  eapply Unify_left_success with (u := hzero) (s' := hm_identity_var_fresh).
  { discriminate. }
  { unfold hzero. eapply Lower_walk; constructor. }
  change (unify_work
    [(Con (LVar (8, 1)) (LVar (9, 1)),
      Con (hcons (EVar (6, 1)) (LVar (2, 0))) (LVar (5, 0)))]
    hm_identity_var_index_state (Some hm_identity_var_head_state)).
  eapply Unify_walk; [constructor|constructor|].
  apply Unify_pair; [discriminate|].
  eapply Unify_walk.
  { apply Walk_free.
    unfold hm_identity_var_index_state, hm_identity_var_fresh,
      hm_identity_eigen_state, hm_identity_arrow_state, hm_identity_eq_state,
      hm_identity_head_state, hm_lam_fresh.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_empty. }
  { unfold hcons. constructor. }
  eapply Unify_left_success with (u := hcons (EVar (6, 1)) hnil)
    (s' := hm_identity_var_index_state).
  { discriminate. }
  { unfold hcons. eapply Lower_walk; [constructor|].
    eapply Lower_pair_success.
    { eapply Lower_walk; constructor. }
    eapply Lower_walk; [constructor|].
    eapply Lower_pair_success.
    { eapply Lower_walk; [constructor|]. apply Lower_eigen. simpl; lia. }
    eapply Lower_walk.
    { eapply Walk_bound.
      { unfold hm_identity_var_index_state, hm_identity_var_fresh,
          hm_identity_eigen_state, hm_identity_arrow_state,
          hm_identity_eq_state, hm_identity_head_state.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq. }
      { unfold hnil. constructor. } }
    { unfold hnil. constructor. } }
  change (unify_work [(LVar (9, 1), LVar (5, 0))]
    hm_identity_var_environment_state (Some hm_identity_var_head_state)).
  eapply Unify_walk.
  { apply Walk_free.
    unfold hm_identity_var_environment_state, hm_identity_var_index_state,
      hm_identity_var_fresh, hm_identity_eigen_state, hm_identity_arrow_state,
      hm_identity_eq_state, hm_identity_head_state, hm_lam_fresh.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_empty. }
  { apply Walk_free.
    unfold hm_identity_var_environment_state, hm_identity_var_index_state,
      hm_identity_var_fresh, hm_identity_eigen_state, hm_identity_arrow_state,
      hm_identity_eq_state, hm_identity_head_state, hm_lam_fresh.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_empty. }
  eapply Unify_left_success with (u := LVar (5, 0))
    (s' := hm_identity_var_environment_state).
  { discriminate. }
  { eapply Lower_walk.
    { apply Walk_free.
      unfold hm_identity_var_environment_state, hm_identity_var_index_state,
        hm_identity_var_fresh, hm_identity_eigen_state,
        hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state,
        hm_lam_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty. }
    { apply Lower_variable; [discriminate|simpl; lia]. } }
  unfold hm_identity_var_head_state. constructor.
Qed.

(** Обе стороны уравнения головы имеют конечные нормальные формы в
    фактическом хранилище до применения клаузы. *)
Lemma hm_identity_var_head_normal_work :
  normal_work (store hm_identity_var_fresh)
    [(instantiate hm_identity_var_env hm_identity_var_head,
      hm_identity_var_target)].
Proof.
  constructor; [split|constructor].
  - exists (instantiate hm_identity_var_env hm_identity_var_head).
    apply unbound_normal_self.
    unfold hm_identity_var_env, hm_identity_var_head, args3, hvar, v0, v1, v2.
    cbn [instantiate extend_environment].
    intros x H.
    repeat match goal with
      | H : occurs _ (Con _ _) |- _ => inversion H; subst; clear H
    end;
      try solve [match goal with H : occurs _ (Cst _) |- _ => inversion H end];
      match goal with H : occurs _ (LVar _) |- _ => inversion H; subst end;
      unfold hm_identity_var_fresh, hm_identity_eigen_state,
        hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state,
        hm_lam_fresh;
      cbn [put store];
      repeat rewrite StoreImpl.lookup_set_neq by discriminate;
      apply StoreImpl.lookup_empty.
  - exists (args3 (hvar hzero) (hcons (EVar (6, 1)) hnil) (LVar (5, 0))).
    cbn [snd]. unfold hm_identity_var_target, args3.
    eapply Normal_pair; [constructor| |].
    + apply normal_bound with (u := hvar hzero).
      * unfold hm_identity_var_fresh, hm_identity_eigen_state,
          hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq.
      * unfold hvar, hzero. apply unbound_normal_self. intros x H.
        inversion H; subst;
          match goal with H : occurs _ (Cst _) |- _ => inversion H end.
    + eapply Normal_pair; [constructor| |].
      * unfold hcons. eapply Normal_pair; [constructor| |].
        { apply Normal_constant; constructor. }
        eapply Normal_pair; [constructor| |].
        { apply Normal_eigen; constructor. }
        apply Normal_constant. exact hm_identity_var_environment_walk.
      * apply Normal_variable, Walk_free.
        unfold hm_identity_var_fresh, hm_identity_eigen_state,
          hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state,
          hm_lam_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty.
Qed.

(** Полное отношение унификации соединяет проверенную нормализацию входа
    с конечным выводом обработки уравнений. *)
Lemma hm_identity_var_head_unify :
  unify [(instantiate hm_identity_var_env hm_identity_var_head,
          hm_identity_var_target)]
    hm_identity_var_fresh (Some hm_identity_var_head_state).
Proof.
  split; [apply hm_identity_var_head_normal_work|
          apply hm_identity_var_head_unify_work].
Qed.

(** Настоящий шаг обратного вывода после унификации передаёт управление
    телу клаузы переменной с вычисленным хранилищем. *)
Lemma hm_identity_var_head_step :
  RS.step
    (RS.RBackchain hm_identity_local_context hm_identity_var_env 1
      (RF.DImplies hm_identity_var_body hm_typeof hm_identity_var_head)
      hm_typeof hm_identity_var_target hm_identity_var_fresh)
    RS.RTick
    (RS.RRunning
      (RS.RLeaf hm_identity_local_context hm_identity_var_env 1
        hm_identity_var_body hm_identity_var_head_state)).
Proof.
  eapply RS.Step_back_implies_success; [reflexivity|].
  exact hm_identity_var_head_unify.
Qed.

(** Существующее имя искомой переменной получает логическое имя [10]
    на уровне [1], а окружение клаузы остаётся лексическим. *)
Definition hm_identity_lookup_env :=
  extend_environment (LVar (10, 1)) hm_identity_var_env.

(** Счётчик после выделения имени для поиска переменной. *)
Definition hm_identity_lookup_state : state :=
  {| store := store hm_identity_var_head_state; next_id := 11 |}.

(** Цель поиска индекса в раскрытом окружении клаузы переменной. *)
Definition hm_identity_lookup_goal :
    RF.goal (option (option (option (option Empty_set)))) :=
  lookup v3 v2 v0.

(** После поиска имени необходимо получить его локальный тип. *)
Definition hm_identity_binding_goal :
    RF.goal (option (option (option (option Empty_set)))) :=
  binding v0 v1.

(** Продолжение конъюнкции сохраняет локальный контекст и свежие имена. *)
Definition hm_identity_lookup_cont : RS.continuation :=
  {| RS.rcont_context := hm_identity_local_context;
     RS.rcont_binders := option (option (option (option Empty_set)));
     RS.rcont_env := hm_identity_lookup_env;
     RS.rcont_level := 1;
     RS.rcont_goal := hm_identity_binding_goal |}.

(** Из выбранной обратной цепочки [type_var] за конечное число настоящих
    шагов достигается произведение поиска и последующего связывания.
    Выбор этой ветви планировщиком и её ответ здесь ещё не доказаны. *)
Lemma hm_identity_var_backchain_to_lookup :
  RS.tree_reaches
    (RS.RBackchain hm_identity_local_context closed_environment 1 type_var
      hm_typeof hm_identity_var_target hm_identity_eigen_state)
    (RS.RProduct
      (RS.RLeaf hm_identity_local_context hm_identity_lookup_env 1
        hm_identity_lookup_goal hm_identity_lookup_state)
      hm_identity_lookup_cont).
Proof.
  eapply RuleSearchSchedulingFairness.tree_reaches_trans.
  - exact hm_identity_open_var.
  - eapply RS.Reaches_step; [exact hm_identity_var_head_step|].
    unfold hm_identity_var_body, hm_identity_lookup_env,
      hm_identity_lookup_state, hm_identity_lookup_goal,
      hm_identity_lookup_cont, hm_identity_binding_goal.
    eapply RS.Reaches_step; [apply RS.Step_exists|].
    eapply RS.Reaches_step; [apply RS.Step_and|].
    apply RS.Reaches_refl.
Qed.

(** Замыкание первого правила поиска индекса де Брейна. *)
Definition hm_lookup_zero_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := lookup_zero;
     RF.closure_env := closed_environment |}.

(** Нулевое правило поиска доступно в локально расширенном контексте. *)
Lemma hm_identity_lookup_zero_member :
  In hm_lookup_zero_closure hm_identity_local_context.
Proof.
  unfold hm_identity_local_context, hm_context, hm_program,
    hm_lookup_zero_closure. simpl. auto 10.
Qed.

(** Точный атом поиска после раскрытия существующего имени и окружения. *)
Definition hm_identity_lookup_target : runtime_term :=
  args3 (LVar (7, 1)) (LVar (8, 1)) (LVar (10, 1)).

(** Атом поиска передаёт реальному выбору клауз сохранённое окружение. *)
Lemma hm_identity_lookup_atom_step :
  RS.step
    (RS.RLeaf hm_identity_local_context hm_identity_lookup_env 1
      hm_identity_lookup_goal hm_identity_lookup_state)
    RS.RTick
    (RS.RRunning
      (RS.RSelect hm_identity_local_context hm_identity_local_context 1
        hm_lookup hm_identity_lookup_target hm_identity_lookup_state)).
Proof. apply RS.Step_atom. reflexivity. Qed.

(** Внутри произведения следующий настоящий шаг достигает выбора клаузы
    поиска, сохраняя продолжение [binding]. *)
Lemma hm_identity_lookup_product_step :
  RS.step
    (RS.RProduct
      (RS.RLeaf hm_identity_local_context hm_identity_lookup_env 1
        hm_identity_lookup_goal hm_identity_lookup_state)
      hm_identity_lookup_cont)
    RS.RTick
    (RS.RRunning
      (RS.RProduct
        (RS.RSelect hm_identity_local_context hm_identity_local_context 1
          hm_lookup hm_identity_lookup_target hm_identity_lookup_state)
        hm_identity_lookup_cont)).
Proof.
  eapply RS.Step_product_nonanswer_more with (l := RS.RTick).
  - exact I.
  - exact hm_identity_lookup_atom_step.
Qed.

(** Два программных квантора выбирают имя [11] и хвост окружения [12]. *)
Definition hm_identity_zero_env :
    environment (option (option Empty_set)) :=
  extend_environment (LVar (12, 1))
    (extend_environment (LVar (11, 1)) closed_environment).

(** Состояние после открытия обоих программных кванторов поиска. *)
Definition hm_identity_zero_fresh : state :=
  {| store := store hm_identity_lookup_state; next_id := 13 |}.

(** Атомарная голова первого правила поиска. *)
Definition hm_identity_zero_head : term (option (option Empty_set)) :=
  args3 hzero (hcons v1 v0) v1.

(** Два фактических шага выбранной обратной цепочки раскрывают правило поиска.
    Это не утверждение, что планировщик уже выбрал указанную ветвь. *)
Lemma hm_identity_open_lookup_zero :
  RS.tree_reaches
    (RS.RBackchain hm_identity_local_context closed_environment 1 lookup_zero
      hm_lookup hm_identity_lookup_target hm_identity_lookup_state)
    (RS.RBackchain hm_identity_local_context hm_identity_zero_env 1
      (RF.DAtom hm_lookup hm_identity_zero_head) hm_lookup
      hm_identity_lookup_target hm_identity_zero_fresh).
Proof.
  unfold lookup_zero, hm_identity_zero_env, hm_identity_zero_fresh,
    hm_identity_zero_head, hm_identity_lookup_state.
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  eapply RS.Reaches_step; [apply RS.Step_back_forall|].
  apply RS.Reaches_refl.
Qed.

(** После связывания имени и хвоста клаузы имя цели получает тот же eigen. *)
Definition hm_identity_zero_answer : state :=
  put (10, 1) (EVar (6, 1))
    (put (12, 1) hnil (put (11, 1) (EVar (6, 1)) hm_identity_zero_fresh)).

(** Конкретный вывод обработки уравнения головы нулевого поиска. *)
Lemma hm_identity_zero_unify_work :
  unify_work [(instantiate hm_identity_zero_env hm_identity_zero_head,
               hm_identity_lookup_target)]
    hm_identity_zero_fresh (Some hm_identity_zero_answer).
Proof.
  unfold hm_identity_zero_env, hm_identity_zero_head, hm_identity_lookup_target,
    args3, hzero, hcons, v0, v1.
  cbn [instantiate extend_environment].
  eapply Unify_walk; [constructor|constructor|].
  apply Unify_pair; [discriminate|].
  eapply Unify_walk.
  { constructor. }
  { eapply Walk_bound.
    { unfold hm_identity_zero_fresh, hm_identity_lookup_state,
        hm_identity_var_head_state, hm_identity_var_environment_state,
        hm_identity_var_index_state.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_set_eq. }
    { constructor. } }
  apply Unify_equal.
  eapply Unify_walk; [constructor|constructor|].
  apply Unify_pair; [discriminate|].
  eapply Unify_walk.
  { constructor. }
  { eapply Walk_bound.
    { unfold hm_identity_zero_fresh, hm_identity_lookup_state,
        hm_identity_var_head_state, hm_identity_var_environment_state.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_set_eq. }
    { unfold hcons. constructor. } }
  apply Unify_pair; [discriminate|].
  eapply Unify_walk; [constructor|constructor|].
  apply Unify_equal.
  eapply Unify_walk; [constructor|constructor|].
  apply Unify_pair; [discriminate|].
  eapply Unify_walk.
  { apply Walk_free.
    unfold hm_identity_zero_fresh, hm_identity_lookup_state,
      hm_identity_var_head_state, hm_identity_var_environment_state,
      hm_identity_var_index_state, hm_identity_var_fresh,
      hm_identity_eigen_state, hm_identity_arrow_state, hm_identity_eq_state,
      hm_identity_head_state, hm_lam_fresh.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_empty. }
  { constructor. }
  eapply Unify_left_success with (u := EVar (6, 1))
    (s' := hm_identity_zero_fresh).
  { discriminate. }
  { eapply Lower_walk; [constructor|]. apply Lower_eigen; simpl; lia. }
  eapply Unify_walk.
  { apply Walk_free.
    unfold hm_identity_zero_fresh, hm_identity_lookup_state,
      hm_identity_var_head_state, hm_identity_var_environment_state,
      hm_identity_var_index_state, hm_identity_var_fresh,
      hm_identity_eigen_state, hm_identity_arrow_state, hm_identity_eq_state,
      hm_identity_head_state, hm_lam_fresh.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_empty. }
  { unfold hnil; constructor. }
  eapply Unify_left_success with (u := hnil).
  { discriminate. }
  { unfold hnil. eapply Lower_walk; constructor. }
  eapply Unify_walk.
  { eapply Walk_bound.
    { cbn [put store]. rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_set_eq. }
    { constructor. } }
  { apply Walk_free.
    unfold hm_identity_zero_fresh, hm_identity_lookup_state,
      hm_identity_var_head_state, hm_identity_var_environment_state,
      hm_identity_var_index_state, hm_identity_var_fresh,
      hm_identity_eigen_state, hm_identity_arrow_state, hm_identity_eq_state,
      hm_identity_head_state, hm_lam_fresh.
    cbn [put store].
    repeat rewrite StoreImpl.lookup_set_neq by discriminate.
    apply StoreImpl.lookup_empty. }
  eapply Unify_right_success with (u := EVar (6, 1)).
  { exact I. }
  { eapply Lower_walk; [constructor|]. apply Lower_eigen. simpl; lia. }
  unfold hm_identity_zero_answer. constructor.
Qed.

(** Входы нулевого поиска имеют нормальные формы в фактическом хранилище. *)
Lemma hm_identity_zero_normal_work :
  normal_work (store hm_identity_zero_fresh)
    [(instantiate hm_identity_zero_env hm_identity_zero_head,
      hm_identity_lookup_target)].
Proof.
  constructor; [split|constructor].
  - exists (instantiate hm_identity_zero_env hm_identity_zero_head).
    apply unbound_normal_self.
    unfold hm_identity_zero_env, hm_identity_zero_head, args3, hcons, hzero,
      v0, v1.
    cbn [instantiate extend_environment].
    intros x H.
    repeat match goal with
      | H : occurs _ (Con _ _) |- _ => inversion H; subst; clear H
    end;
      try solve [match goal with H : occurs _ (Cst _) |- _ => inversion H end];
      match goal with H : occurs _ (LVar _) |- _ => inversion H; subst end;
      unfold hm_identity_zero_fresh, hm_identity_lookup_state,
        hm_identity_var_head_state, hm_identity_var_environment_state,
        hm_identity_var_index_state, hm_identity_var_fresh,
        hm_identity_eigen_state, hm_identity_arrow_state, hm_identity_eq_state,
        hm_identity_head_state, hm_lam_fresh;
      cbn [put store];
      repeat rewrite StoreImpl.lookup_set_neq by discriminate;
      apply StoreImpl.lookup_empty.
  - exists (args3 hzero (hcons (EVar (6, 1)) hnil) (LVar (10, 1))).
    cbn [snd]. unfold hm_identity_lookup_target, args3.
    eapply Normal_pair; [constructor| |].
    + apply Normal_constant. eapply Walk_bound.
      * unfold hm_identity_zero_fresh, hm_identity_lookup_state,
          hm_identity_var_head_state, hm_identity_var_environment_state,
          hm_identity_var_index_state.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_set_eq.
      * unfold hzero. constructor.
    + eapply Normal_pair; [constructor| |].
      * eapply normal_bound.
        { unfold hm_identity_zero_fresh, hm_identity_lookup_state,
            hm_identity_var_head_state, hm_identity_var_environment_state.
          cbn [put store]. rewrite StoreImpl.lookup_set_neq by discriminate.
          apply StoreImpl.lookup_set_eq. }
        { unfold hcons, hnil. eapply Normal_pair; [constructor| |].
          { apply Normal_constant; constructor. }
          eapply Normal_pair; [constructor| |].
          { apply Normal_eigen; constructor. }
          { apply Normal_constant; constructor. } }
      * apply Normal_variable, Walk_free.
        unfold hm_identity_zero_fresh, hm_identity_lookup_state,
          hm_identity_var_head_state, hm_identity_var_environment_state,
          hm_identity_var_index_state, hm_identity_var_fresh,
          hm_identity_eigen_state, hm_identity_arrow_state, hm_identity_eq_state,
          hm_identity_head_state, hm_lam_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty.
Qed.

(** Полная унификация нулевого поиска использует доказанные нормальные
    формы входов и фактический вывод обработки уравнений. *)
Lemma hm_identity_zero_unify :
  unify [(instantiate hm_identity_zero_env hm_identity_zero_head,
          hm_identity_lookup_target)]
    hm_identity_zero_fresh (Some hm_identity_zero_answer).
Proof. split; [apply hm_identity_zero_normal_work|
              apply hm_identity_zero_unify_work]. Qed.

(** Атомарная голова [lookup_zero] выдаёт конкретное состояние поиска. *)
Lemma hm_identity_zero_backchain_answer :
  RS.step
    (RS.RBackchain hm_identity_local_context hm_identity_zero_env 1
      (RF.DAtom hm_lookup hm_identity_zero_head) hm_lookup
      hm_identity_lookup_target hm_identity_zero_fresh)
    (RS.RAnswer hm_identity_zero_answer) RS.RStop.
Proof.
  eapply RS.Step_back_atom_success; [reflexivity|].
  exact hm_identity_zero_unify.
Qed.

(** Выбранная обратная цепочка [lookup_zero] имеет конечную выдачу ответа.
    Сам выбор этой цепочки внутри суммы рассматривается отдельно. *)
Lemma hm_identity_zero_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_identity_local_context closed_environment 1 lookup_zero
      hm_lookup hm_identity_lookup_target hm_identity_lookup_state)
    hm_identity_zero_answer.
Proof.
  eapply RuleReductionSyntacticTrace.reaches_emits.
  - apply hm_identity_open_lookup_zero.
  - apply hm_identity_zero_backchain_answer.
Qed.

(** Конечный сертификат той же выбранной обратной цепочки собирается из
    двух шагов программных кванторов и доказанного атомарного ответа. *)
Lemma hm_identity_zero_backchain_certificate :
  Cert.finite_certificate
    (RS.RBackchain hm_identity_local_context closed_environment 1 lookup_zero
      hm_lookup hm_identity_lookup_target hm_identity_lookup_state)
    hm_identity_zero_answer.
Proof.
  unfold lookup_zero.
  apply Build.certificate_back_forall.
  apply Build.certificate_back_forall.
  eapply Cert.Cert_back_answer.
  exact hm_identity_zero_backchain_answer.
Qed.

(** Хранилище после объединения типа параметра с типом результата.
    Оно пока является результатом выбранного локального связывания,
    а не доказанным ответом исходного запроса. *)
Definition hm_identity_binding_answer : state :=
  put (4, 0) (LVar (5, 0)) hm_identity_zero_answer.

(** Конкретный аргумент локального факта о типе параметра. *)
Definition hm_identity_binding_head : runtime_term :=
  Con (EVar (6, 1)) (LVar (4, 0)).

(** Конкретный аргумент продолжения после успешного поиска имени. *)
Definition hm_identity_binding_target : runtime_term :=
  Con (LVar (10, 1)) (LVar (9, 1)).

(** Сохранённая локальная гипотеза раскрывается в указанный runtime-терм. *)
Lemma hm_identity_binding_head_instantiated :
  instantiate hm_identity_eigen_env
    (Con v0 v2) = hm_identity_binding_head.
Proof. reflexivity. Qed.

(** Продолжение после [lookup] раскрывается в указанный runtime-терм. *)
Lemma hm_identity_binding_target_instantiated :
  instantiate hm_identity_lookup_env
    (Con v0 v1) = hm_identity_binding_target.
Proof. reflexivity. Qed.

(** Проверка нормальных форм и конкретного вывода унификации связывания. *)
Lemma hm_identity_binding_unify :
  unify [(hm_identity_binding_head, hm_identity_binding_target)]
    hm_identity_zero_answer (Some hm_identity_binding_answer).
Proof.
  split.
  - constructor; [split|constructor].
    + exists hm_identity_binding_head. apply unbound_normal_self.
      unfold hm_identity_binding_head. intros x H.
      inversion H; subst;
        match goal with
        | H : occurs _ (EVar _) |- _ => inversion H
        | H : occurs _ (LVar _) |- _ => inversion H; subst
        end.
      unfold hm_identity_zero_answer, hm_identity_zero_fresh,
        hm_identity_lookup_state, hm_identity_var_head_state,
        hm_identity_var_environment_state, hm_identity_var_index_state,
        hm_identity_var_fresh, hm_identity_eigen_state,
        hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state,
        hm_lam_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty.
    + exists (Con (EVar (6, 1)) (LVar (5, 0))).
      cbn [snd]. unfold hm_identity_binding_target.
      eapply Normal_pair; [constructor| |].
      * apply Normal_eigen. eapply Walk_bound.
        { unfold hm_identity_zero_answer. cbn [put store].
          apply StoreImpl.lookup_set_eq. }
        { constructor. }
      * apply Normal_variable. eapply Walk_bound.
        { unfold hm_identity_zero_answer, hm_identity_zero_fresh,
            hm_identity_lookup_state, hm_identity_var_head_state.
          cbn [put store].
          repeat rewrite StoreImpl.lookup_set_neq by discriminate.
          apply StoreImpl.lookup_set_eq. }
        { apply Walk_free.
          unfold hm_identity_zero_answer, hm_identity_zero_fresh,
            hm_identity_lookup_state, hm_identity_var_head_state,
            hm_identity_var_environment_state, hm_identity_var_index_state,
            hm_identity_var_fresh, hm_identity_eigen_state,
            hm_identity_arrow_state, hm_identity_eq_state,
            hm_identity_head_state, hm_lam_fresh.
          cbn [put store].
          repeat rewrite StoreImpl.lookup_set_neq by discriminate.
          apply StoreImpl.lookup_empty. }
  - unfold hm_identity_binding_head, hm_identity_binding_target.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    + constructor.
    + eapply Walk_bound.
      * unfold hm_identity_zero_answer. cbn [put store].
        apply StoreImpl.lookup_set_eq.
      * constructor.
    + apply Unify_equal.
      eapply Unify_walk.
      * apply Walk_free.
        unfold hm_identity_zero_answer, hm_identity_zero_fresh,
          hm_identity_lookup_state, hm_identity_var_head_state,
          hm_identity_var_environment_state, hm_identity_var_index_state,
          hm_identity_var_fresh, hm_identity_eigen_state,
          hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state,
          hm_lam_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty.
      * eapply Walk_bound.
        { unfold hm_identity_zero_answer, hm_identity_zero_fresh,
            hm_identity_lookup_state, hm_identity_var_head_state.
          cbn [put store].
          repeat rewrite StoreImpl.lookup_set_neq by discriminate.
          apply StoreImpl.lookup_set_eq. }
        { apply Walk_free.
          unfold hm_identity_zero_answer, hm_identity_zero_fresh,
            hm_identity_lookup_state, hm_identity_var_head_state,
            hm_identity_var_environment_state, hm_identity_var_index_state,
            hm_identity_var_fresh, hm_identity_eigen_state,
            hm_identity_arrow_state, hm_identity_eq_state, hm_identity_head_state,
            hm_lam_fresh.
          cbn [put store].
          repeat rewrite StoreImpl.lookup_set_neq by discriminate.
          apply StoreImpl.lookup_empty. }
      * eapply Unify_left_success with (u := LVar (5, 0))
          (s' := hm_identity_zero_answer).
        { discriminate. }
        { eapply Lower_walk.
          { apply Walk_free.
            unfold hm_identity_zero_answer, hm_identity_zero_fresh,
              hm_identity_lookup_state, hm_identity_var_head_state,
              hm_identity_var_environment_state, hm_identity_var_index_state,
              hm_identity_var_fresh, hm_identity_eigen_state,
              hm_identity_arrow_state, hm_identity_eq_state,
              hm_identity_head_state, hm_lam_fresh.
            cbn [put store].
            repeat rewrite StoreImpl.lookup_set_neq by discriminate.
            apply StoreImpl.lookup_empty. }
          { apply Lower_variable; [discriminate|simpl; lia]. } }
        unfold hm_identity_binding_answer. constructor.
Qed.

(** Атомарная локальная гипотеза действительно выдаёт это состояние
    при обратном выводе цели [binding]. *)
Lemma hm_identity_binding_backchain_answer :
  RS.step
    (RS.RBackchain hm_identity_local_context hm_identity_eigen_env 1
      (binding_fact v0 v2) hm_binding hm_identity_binding_target
      hm_identity_zero_answer)
    (RS.RAnswer hm_identity_binding_answer) RS.RStop.
Proof.
  eapply RS.Step_back_atom_success.
  - apply hm_identity_binding_head_instantiated.
  - apply hm_identity_binding_unify.
Qed.

(** В вычисленном состоянии исходный тип нормализуется к стрелке с одной
    свободной переменной в обеих позициях. Это свойство состояния, ещё не
    доказательство его выдачи исходным запросом. *)
Lemma hm_identity_binding_answer_normal :
  normal (store hm_identity_binding_answer) (LVar (0, 0))
    (tarrow (LVar (5, 0)) (LVar (5, 0))).
Proof.
  unfold tarrow.
  eapply Normal_pair.
  - eapply Walk_bound.
    + unfold hm_identity_binding_answer, hm_identity_zero_answer,
        hm_identity_zero_fresh, hm_identity_lookup_state,
        hm_identity_var_head_state, hm_identity_var_environment_state,
        hm_identity_var_index_state, hm_identity_var_fresh,
        hm_identity_eigen_state, hm_identity_arrow_state.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_set_eq.
    + unfold tarrow. constructor.
  - apply Normal_constant; constructor.
  - eapply Normal_pair; [constructor| |].
    + apply Normal_variable. eapply Walk_bound.
      * unfold hm_identity_binding_answer. cbn [put store].
        apply StoreImpl.lookup_set_eq.
      * apply Walk_free.
        unfold hm_identity_binding_answer, hm_identity_zero_answer,
          hm_identity_zero_fresh, hm_identity_lookup_state,
          hm_identity_var_head_state, hm_identity_var_environment_state,
          hm_identity_var_index_state, hm_identity_var_fresh,
          hm_identity_eigen_state, hm_identity_arrow_state, hm_identity_eq_state,
          hm_identity_head_state, hm_lam_fresh.
        cbn [put store].
        repeat rewrite StoreImpl.lookup_set_neq by discriminate.
        apply StoreImpl.lookup_empty.
    + apply Normal_variable, Walk_free.
      unfold hm_identity_binding_answer, hm_identity_zero_answer,
        hm_identity_zero_fresh, hm_identity_lookup_state,
        hm_identity_var_head_state, hm_identity_var_environment_state,
        hm_identity_var_index_state, hm_identity_var_fresh,
        hm_identity_eigen_state, hm_identity_arrow_state, hm_identity_eq_state,
        hm_identity_head_state, hm_lam_fresh.
      cbn [put store].
      repeat rewrite StoreImpl.lookup_set_neq by discriminate.
      apply StoreImpl.lookup_empty.
Qed.

(** Цель [binding] действительно выдаёт найденное состояние: локальная
    гипотеза находится в голове контекста и выбирается первым шагом суммы. *)
Lemma hm_identity_binding_leaf_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_identity_local_context hm_identity_lookup_env 1
      hm_identity_binding_goal hm_identity_zero_answer)
    hm_identity_binding_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - eapply RS.Step_atom. reflexivity.
  - unfold hm_identity_local_context.
    eapply RuleReductionSyntacticTrace.Emits_step.
    + apply RS.Step_select_cons.
    + eapply RuleReductionSyntacticTrace.Emits_answer.
      apply RS.Step_sum_stop.
      exact hm_identity_binding_backchain_answer.
Qed.

(** Любой конечный путь настоящих шагов сохраняет структурную корректность
    при той же нижней границе идентификаторов. *)
Lemma hm_structural_reaches : forall t u bound,
  RS.tree_reaches t u ->
  RuleSearchInvariants.tree_structural bound t ->
  RuleSearchInvariants.tree_structural bound u.
Proof.
  intros t u bound R. induction R; intros W; [exact W|].
  apply IHR.
  exact (proj1 (RuleSearchInvariants.structural_step t l
    (RS.RRunning u) bound W H)).
Qed.

(** Выбранная лямбда-клауза образует корректный узел обратного вывода
    в исходном состоянии; её корректность берётся из членства в программе. *)
Lemma hm_identity_lam_backchain_wf :
  RS.backchain_wf hm_context closed_environment 0 type_lam
    hm_identity_target hm_identity_initial.
Proof.
  pose proof hm_identity_leaf_wf as W.
  unfold RS.leaf_wf in W.
  destruct W as [S [C [E G]]].
  unfold RS.backchain_wf.
  split; [exact S|]. split; [exact C|].
  split; [exact E|]. split.
  - unfold RF.context_wf in C.
    apply Forall_forall with (x := hm_lam_closure) in C;
      [|apply hm_lam_member].
    exact (proj2 C).
  - unfold hm_identity_query, hm_query, typeof in G.
    eapply PureFormulas.instantiate_wf; [exact G|exact E|reflexivity].
Qed.

(** Локальная ветвь от лямбда-клаузы к выбору типизации переменной
    сохраняет структурную корректность без предположений об ответе. *)
Lemma hm_identity_var_select_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RSelect hm_identity_local_context hm_identity_local_context 1
      hm_typeof hm_identity_var_target hm_identity_eigen_state).
Proof.
  eapply hm_structural_reaches.
  - exact hm_identity_lam_reaches_variable_select.
  - simpl. split; [apply hm_identity_lam_backchain_wf|reflexivity].
Qed.

(** Любое замыкание из остатка корректного выбора порождает корректную
    обратную цепочку; остальные альтернативы при этом не предполагаются
    успешными. *)
Lemma hm_select_member_backchain_wf : forall ctx remaining level target s c,
  RS.select_wf ctx remaining level target s -> In c remaining ->
  RS.backchain_wf ctx (RF.closure_env c) level (RF.closure_clause c) target s.
Proof.
  intros ctx remaining level target s c [S [C [R T]]] M.
  unfold RF.context_wf in R.
  apply Forall_forall with (x := c) in R; [|exact M].
  unfold RS.backchain_wf, RF.closure_wf in *. tauto.
Qed.

(** Выбранная клауза переменной корректна в фактически достигнутом выборе. *)
Lemma hm_identity_var_backchain_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RBackchain hm_identity_local_context closed_environment 1 type_var
      hm_typeof hm_identity_var_target hm_identity_eigen_state).
Proof.
  simpl. split.
  - eapply hm_select_member_backchain_wf with
      (remaining := hm_identity_local_context) (c := hm_var_closure).
    + exact (proj1 hm_identity_var_select_structural).
    + apply hm_identity_var_member.
  - simpl. lia.
Qed.

(** Произведение [lookup, binding] структурно корректно: это следствие
    конкретных шагов выбранной обратной цепочки, не предпосылка об ответе. *)
Lemma hm_identity_lookup_product_structural :
  RuleSearchInvariants.tree_structural 1
    (RS.RProduct
      (RS.RLeaf hm_identity_local_context hm_identity_lookup_env 1
        hm_identity_lookup_goal hm_identity_lookup_state)
      hm_identity_lookup_cont).
Proof.
  eapply hm_structural_reaches.
  - exact hm_identity_var_backchain_to_lookup.
  - exact hm_identity_var_backchain_structural.
Qed.

(** Сам лист поиска корректен как левая часть достигнутого произведения. *)
Lemma hm_identity_lookup_leaf_wf :
  RS.leaf_wf hm_identity_local_context hm_identity_lookup_env 1
    hm_identity_lookup_goal hm_identity_lookup_state.
Proof.
  destruct hm_identity_lookup_product_structural as [n [_ [[W _] _]]].
  exact W.
Qed.

(** Справедливый выбор нулевой клаузы поднимает конечный сертификат
    обратной цепочки к исходному листу поиска переменной. *)
Lemma hm_identity_lookup_leaf_certificate :
  Cert.finite_certificate
    (RS.RLeaf hm_identity_local_context hm_identity_lookup_env 1
      hm_identity_lookup_goal hm_identity_lookup_state)
    hm_identity_zero_answer.
Proof.
  unfold hm_identity_lookup_goal, lookup.
  eapply Build.certificate_atom_member with (c := hm_lookup_zero_closure).
  - exact hm_identity_lookup_leaf_wf.
  - apply hm_identity_lookup_zero_member.
  - change (Cert.finite_certificate
      (RS.RBackchain hm_identity_local_context closed_environment 1 lookup_zero
        hm_lookup hm_identity_lookup_target hm_identity_lookup_state)
      hm_identity_zero_answer).
    exact hm_identity_zero_backchain_certificate.
Qed.

(** Конечный ответ поиска передаётся продолжению [binding]; справедливая
    обработка остальных ветвей следует из структурной корректности
    конкретного произведения. *)
Lemma hm_identity_lookup_product_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RProduct
      (RS.RLeaf hm_identity_local_context hm_identity_lookup_env 1
        hm_identity_lookup_goal hm_identity_lookup_state)
      hm_identity_lookup_cont)
    hm_identity_binding_answer.
Proof.
  eapply RuleReductionCertificateFinite.finite_product_emits
    with (mid := hm_identity_zero_answer).
  - apply Cert.finite_certificate_emits.
    exact hm_identity_lookup_leaf_certificate.
  - eapply RuleSearchScheduling.product_fair_ready_of_structural.
    exact hm_identity_lookup_product_structural.
  - change (RuleReductionSyntacticTrace.emits
      (RS.RLeaf hm_identity_local_context hm_identity_lookup_env 1
        hm_identity_binding_goal hm_identity_zero_answer)
      hm_identity_binding_answer).
    exact hm_identity_binding_leaf_emits.
Qed.

(** Конечный путь шагов можно предварить любым конечным ответом его конца. *)
Lemma hm_reaches_emits : forall t u out,
  RS.tree_reaches t u -> RuleReductionSyntacticTrace.emits u out ->
  RuleReductionSyntacticTrace.emits t out.
Proof.
  intros t u out R. induction R; intros E; [exact E|].
  eapply RuleReductionSyntacticTrace.Emits_step; [exact H|].
  now apply IHR.
Qed.

(** Выбранная обратная цепочка [type_var] выдаёт итоговое состояние,
    поскольку её конечный путь достигает проверенного произведения. *)
Lemma hm_identity_var_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_identity_local_context closed_environment 1 type_var
      hm_typeof hm_identity_var_target hm_identity_eigen_state)
    hm_identity_binding_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_identity_var_backchain_to_lookup.
  - exact hm_identity_lookup_product_emits.
Qed.

(** Выдача выбранной обратной цепочки переносится в справедливый перебор
    конечного корректного контекста; соседние ветви лишь обязаны быть готовы. *)
Lemma hm_select_member_emits :
  forall remaining ctx level p target s c out,
  In c remaining -> RS.select_wf ctx remaining level target s ->
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain ctx (RF.closure_env c) level (RF.closure_clause c)
      p target s) out ->
  RuleReductionSyntacticTrace.emits
    (RS.RSelect ctx remaining level p target s) out.
Proof.
  induction remaining as [|[B d env] rest IH];
    intros ctx level p target s c out M W E.
  - contradiction.
  - destruct (RuleSearchInvariants.select_cons_wf
      ctx B d env rest level target s W) as [WB WT].
    eapply RuleReductionSyntacticTrace.Emits_step;
      [apply RS.Step_select_cons|].
    destruct M as [Eq|M].
    + subst c. simpl in E.
      eapply RuleReductionSyntacticAnswerDecomposition.emits_sum_front_ready.
      * eapply RuleSearchInvariants.structural_future_ready
          with (bound := next_id s).
        simpl. split; [exact WT|lia].
      * exact E.
    + eapply RuleReductionSyntacticAnswerDecomposition.emits_sum_back_ready.
      * eapply RuleSearchInvariants.structural_future_ready
          with (bound := next_id s).
        simpl. split; [exact WB|lia].
      * eapply IH; eauto.
Qed.

(** Справедливый перебор локального контекста выдаёт результат выбранной
    клаузы [type_var]. *)
Lemma hm_identity_var_select_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RSelect hm_identity_local_context hm_identity_local_context 1
      hm_typeof hm_identity_var_target hm_identity_eigen_state)
    hm_identity_binding_answer.
Proof.
  eapply hm_select_member_emits with (c := hm_var_closure).
  - apply hm_identity_var_member.
  - exact (proj1 hm_identity_var_select_structural).
  - exact hm_identity_var_backchain_emits.
Qed.

(** Конечный ответ выбранной лямбда-клаузы следует из фактического пути
    к выбору переменной и справедливой выдачи этого выбора. *)
Lemma hm_identity_lam_backchain_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RBackchain hm_context closed_environment 0 type_lam hm_typeof
      hm_identity_target hm_identity_initial)
    hm_identity_binding_answer.
Proof.
  eapply hm_reaches_emits.
  - exact hm_identity_lam_reaches_variable_select.
  - exact hm_identity_var_select_emits.
Qed.

(** Начальный запрос действительно выдаёт конкретный ответ в конечном
    префиксе настоящей машины [RuleSearch]. *)
Theorem hm_identity_query_emits :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf hm_context closed_environment 0 hm_identity_query
      hm_identity_initial)
    hm_identity_binding_answer.
Proof.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - exact hm_identity_atom_step.
  - eapply hm_select_member_emits with (c := hm_lam_closure).
    + apply hm_lam_member.
    + eapply RuleSearchInvariants.atom_select_wf.
      * exact hm_identity_leaf_wf.
      * reflexivity.
    + exact hm_identity_lam_backchain_emits.
Qed.

(** Существует фактический поток начального запроса, содержащий найденный
    ответ; его тип имеет нормальную форму [α → α], где [α] — свободная
    логическая переменная [(5,0)]. Наличие ответа в потоке означает конечный
    префикс, но не требует завершения оставшегося поиска. *)
Theorem hm_identity_query_stream_answer :
  exists tr,
    RS.executes
      (RS.RRunning
        (RS.RLeaf hm_context closed_environment 0 hm_identity_query
          hm_identity_initial)) tr /\
    in_stream (RS.RAnswer hm_identity_binding_answer) tr /\
    normal (store hm_identity_binding_answer) (LVar (0, 0))
      (tarrow (LVar (5, 0)) (LVar (5, 0))).
Proof.
  destruct (RuleSearchScheduling.structural_execution_exists
    (RS.RLeaf hm_context closed_environment 0 hm_identity_query
      hm_identity_initial) 1) as [tr Exec].
  - simpl. split; [exact hm_identity_leaf_wf|simpl; lia].
  - exists tr. split; [exact Exec|]. split.
    + eapply RuleReductionSyntacticStreamBridge.emits_in_stream.
      * exact hm_identity_query_emits.
      * exact Exec.
    + exact hm_identity_binding_answer_normal.
Qed.

Print Assumptions hm_lam_member.
Print Assumptions hm_identity_atom_step.
Print Assumptions hm_identity_open_lam.
Print Assumptions hm_identity_head_unify.
Print Assumptions hm_identity_head_step.
Print Assumptions hm_identity_backchain_to_body.
Print Assumptions hm_identity_head_answer_unbound.
Print Assumptions hm_identity_leaf_wf.
Print Assumptions hm_identity_certificate_from_body.
Print Assumptions hm_identity_body_to_equality.
Print Assumptions hm_identity_arrow_unify.
Print Assumptions hm_identity_equality_step.
Print Assumptions hm_identity_equality_to_body_variable.
Print Assumptions hm_identity_body_reaches_variable.
Print Assumptions hm_identity_variable_atom_step.
Print Assumptions hm_identity_lam_reaches_variable_select.
Print Assumptions hm_identity_var_member.
Print Assumptions hm_identity_open_var.
Print Assumptions hm_identity_var_environment_walk.
Print Assumptions hm_identity_var_lower_environment.
Print Assumptions hm_identity_var_head_unify_work.
Print Assumptions hm_identity_var_head_normal_work.
Print Assumptions hm_identity_var_head_unify.
Print Assumptions hm_identity_var_head_step.
Print Assumptions hm_identity_var_backchain_to_lookup.
Print Assumptions hm_identity_lookup_zero_member.
Print Assumptions hm_identity_lookup_atom_step.
Print Assumptions hm_identity_lookup_product_step.
Print Assumptions hm_identity_open_lookup_zero.
Print Assumptions hm_identity_zero_unify_work.
Print Assumptions hm_identity_zero_normal_work.
Print Assumptions hm_identity_zero_unify.
Print Assumptions hm_identity_zero_backchain_answer.
Print Assumptions hm_identity_zero_backchain_emits.
Print Assumptions hm_identity_zero_backchain_certificate.
Print Assumptions hm_identity_binding_head_instantiated.
Print Assumptions hm_identity_binding_target_instantiated.
Print Assumptions hm_identity_binding_unify.
Print Assumptions hm_identity_binding_backchain_answer.
Print Assumptions hm_identity_binding_answer_normal.
Print Assumptions hm_identity_binding_leaf_emits.
Print Assumptions hm_structural_reaches.
Print Assumptions hm_identity_lam_backchain_wf.
Print Assumptions hm_identity_var_select_structural.
Print Assumptions hm_select_member_backchain_wf.
Print Assumptions hm_identity_var_backchain_structural.
Print Assumptions hm_identity_lookup_product_structural.
Print Assumptions hm_identity_lookup_leaf_wf.
Print Assumptions hm_identity_lookup_leaf_certificate.
Print Assumptions hm_identity_lookup_product_emits.
Print Assumptions hm_reaches_emits.
Print Assumptions hm_identity_var_backchain_emits.
Print Assumptions hm_select_member_emits.
Print Assumptions hm_identity_var_select_emits.
Print Assumptions hm_identity_lam_backchain_emits.
Print Assumptions hm_identity_query_emits.
Print Assumptions hm_identity_query_stream_answer.
