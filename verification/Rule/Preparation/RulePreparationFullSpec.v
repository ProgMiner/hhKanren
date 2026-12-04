From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas
  Rule.RuleFormulas Rule.RuleInstantiation Rule.RuleGuard
  Rule.Preparation.RulePreparation Rule.Search.RuleSearch
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.MatchingSyntax.RuleMatchingSyntaxFormulas
  Rule.MatchingSyntax.RuleMatchingSyntaxFullSpec
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RS := RuleSearch.
Module F := RuleMatchingSyntaxFormulas.
Module Spec := RuleMatchingSyntaxFullSpec.
Module M := Matching.
Module PF := PureFormulas.
Module TS := RuleMatchingSyntaxSoundness.
Module FI := RuleMatchingSyntaxFullInvariant.

(** * Свежесть и полная спецификация фактической подготовки

    Для подготовки задача сопоставления строится из самого состояния
    поиска. Существование одностороннего решения достаточно для успеха
    [prepare]. Чтобы применить теорему о минимальности, дополнительно
    нужна корректность узла: она обеспечивает, что выделенные имена
    отсутствуют в нормализованном запросе и входном хранилище. *)

(** ** Границы имён нормализованного запроса *)

(** Все образы корректного окружения проходят формульную проверку. *)
Lemma runtime_env_formula_wf : forall B bound level (env : environment B),
  PF.environment_wf bound level env ->
  forall b, PF.formula_term_wf bound level (env b).
Proof.
  intros B bound level env Env b.
  pose proof (PureFormulas.lift_runtime_wf bound level Empty_set (env b) (Env b)) as H.
  rewrite lift_runtime_runtime in H. exact H.
Qed.

(** Логическое вхождение в корректный терм имеет идентификатор ниже границы. *)
Lemma term_occurs_wf_bound : forall B (t : term B) bound level x,
  PF.formula_term_wf bound level t -> TS.occurs_syntax x t -> fst x < bound.
Proof.
  intros B t; induction t; intros bound level x W O;
    cbn [TermBinders.formula_term_wf Terms.term_fold TS.occurs_syntax] in *;
    try contradiction.
  - subst. tauto.
  - destruct W, O; eauto.
Qed.

(** Все логические вхождения корректных целей и программ лежат ниже границы. *)
Lemma formula_occurs_wf_bound :
  (forall B (g : RF.goal B) bound level x,
    RF.goal_wf bound level g -> F.occurs_goal x g -> fst x < bound) /\
  (forall B (d : RF.clause B) bound level x,
    RF.clause_wf bound level d -> F.occurs_clause x d -> fst x < bound).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [RF.goal_wf RF.clause_wf F.occurs_goal F.occurs_clause] in *;
    intuition eauto using term_occurs_wf_bound.
Qed.

(** Нормализованный и закрытый запрос корректного узла подготовки имеет
    идентификаторы ниже исходного счётчика. Нормализация использует
    нормализуемость и ограниченность текущего хранилища. *)
Lemma prepare_wf_normalized_query :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) s
    (N : store_normalizes (store s)),
  RS.prepare_wf ctx env level q n a d k s ->
  RF.goal_wf (next_id s) level
    (RP.norm_goal (store s) N (RP.close_goal env q)).
Proof.
  intros B ctx env level q n a d k s N W.
  unfold RS.prepare_wf, RS.leaf_wf, RS.state_wf in W.
  cbn [RF.goal_wf] in W.
  destruct W as [[Fresh [_ Scoped]] [_ [Env [Query _]]]].
  apply (proj1 RP.norm_wf Empty_set (RP.close_goal env q)
    (store s) N (next_id s) level).
  - exact Fresh.
  - exact Scoped.
  - unfold RP.close_goal.
    eapply (proj1 FI.subst_binders_formulas_wf B q Empty_set env); eauto.
    apply runtime_env_formula_wf. exact Env.
Qed.

(** ** Свежесть выделенных имён для запроса и хранилища *)

(** Все выделенные подготовкой имена свежи одновременно для текущего
    хранилища и для нормализованного раскрытого запроса. *)
Theorem prepare_allocated_fresh :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) s
    (N : store_normalizes (store s)),
  RS.prepare_wf ctx env level q n a d k s ->
  forall x, In x (fst (RP.allocate_fresh level n s)) ->
    StoreImpl.lookup x (store s) = None /\
    ~ F.occurs_goal x
      (F.reveal_goal (RuleMatchingSyntax.env_opening closed_environment)
        (RP.norm_goal (store s) N (RP.close_goal env q))).
Proof.
  intros B ctx env level q n a d k s N W x InX.
  assert (Fresh : fresh_state s).
  { unfold RS.prepare_wf, RS.leaf_wf, RS.state_wf in W. tauto. }
  split.
  - eapply RP.allocate_fresh_store_fresh; eauto.
  - rewrite (proj1 RP.reveal_formulas_none Empty_set _ _
      (fun b => match b with end)).
    intro Occ.
    pose proof (prepare_wf_normalized_query B ctx env level q n a d k
      s N W) as Wq.
    pose proof (proj1 formula_occurs_wf_bound Empty_set
      (RP.norm_goal (store s) N (RP.close_goal env q))
      (next_id s) level x Wq Occ) as Small.
    pose proof (RP.allocate_fresh_bounds level n s) as Bounds.
    rewrite Forall_forall in Bounds.
    specialize (Bounds x InX). lia.
Qed.

(** Свежесть для хранилища сильнее отсутствия ключа: выделенное имя не
    встречается и в значении любой видимой записи исходного состояния. *)
Theorem prepare_allocated_fresh_store_values :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) s,
  RS.prepare_wf ctx env level q n a d k s ->
  forall x, In x (fst (RP.allocate_fresh level n s)) ->
    forall y t, StoreImpl.lookup y (store s) = Some t -> ~ occurs x t.
Proof.
  intros B ctx env level q n a d k s W x InX y t Lookup Occ.
  assert (Fresh : fresh_state s).
  { unfold RS.prepare_wf, RS.leaf_wf, RS.state_wf in W. tauto. }
  unfold fresh_state, store_below in Fresh.
  destruct (Fresh y t Lookup) as [_ ValueBound].
  unfold ids_below in ValueBound.
  specialize (ValueBound (fst x) (occurs_id_in_term_ids t x Occ)).
  pose proof (RP.allocate_fresh_bounds level n s) as Bounds.
  rewrite Forall_forall in Bounds. specialize (Bounds x InX). lia.
Qed.

(** ** Декларативная задача фактической подготовки *)

(** Образец, который фактическая подготовка сопоставляет с запросом:
    сначала телескоп открывается выделенными именами, затем закрываются
    внешние имена и применяется нормализация текущего хранилища. *)
Definition prepare_pattern {B} level (s : state)
    (N : store_normalizes (store s)) (env : environment B) n
    (a : RF.goal (RF.binders n B)) : RF.goal Empty_set :=
  let vs := fst (RP.allocate_fresh level n s) in
  RP.norm_goal (store s) N
    (RP.close_goal env
      (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs) n a)).

(** Нормализованный и закрытый запрос фактической подготовки. *)
Definition prepare_target {B} (s : state) (N : store_normalizes (store s))
    (env : environment B) (q : RF.goal B) : RF.goal Empty_set :=
  RP.norm_goal (store s) N (RP.close_goal env q).

(** Одностороннее решение фактической задачи подготовки: runtime-образы,
    тождественность вне выделенных имён и буквальное равенство формул. *)
Definition prepare_solution {B} level (s : state)
    (N : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (rho : variable -> runtime_term) : Prop :=
  (forall x, ~ In x (fst (RP.allocate_fresh level n s)) ->
    rho x = LVar x) /\
  F.sigma_subst_goal rho (prepare_pattern level s N env n a) =
    prepare_target s N env q.

(** Раскрытие пустого внешнего окружения не меняет закрытую формулу. *)
Lemma reveal_closed_goal : forall g : RF.goal Empty_set,
  F.reveal_goal (RuleMatchingSyntax.env_opening closed_environment) g = g.
Proof.
  intros g. apply (proj1 RP.reveal_formulas_none Empty_set g).
  intros b; destruct b.
Qed.

(** ** Успех подготовки и минимальность носителя *)

(** Полнота фактической [prepare]: если существует допустимая runtime
    подстановка, то подготовка успешно возвращает открытые компоненты,
    хранилище сопоставления и состояние после выделения. Никакие формы
    подформул не исключаются. *)
Theorem prepare_full_complete :
  forall B level (s : state) (N : store_normalizes (store s))
    (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)) rho,
  prepare_solution level s N env q n a rho ->
  exists vs a' d' sigma s',
    RP.prepare level s N env q n a d = Some (vs, a', d', sigma, s') /\
    vs = fst (RP.allocate_fresh level n s) /\
    s' = snd (RP.allocate_fresh level n s).
Proof.
  intros B level s N env q n a d rho [Rigid Eq].
  destruct (RP.allocate_fresh level n s) as [vs s'] eqn:Alloc.
  unfold prepare_pattern, prepare_target in Eq.
  cbn in Rigid, Eq.
  assert (Sol : Spec.goal_solution closed_environment vs StoreImpl.empty
    (RP.norm_goal (store s) N
      (RP.close_goal env
        (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs) n a)))
    (RP.norm_goal (store s) N (RP.close_goal env q)) rho).
  { split.
    - split; [exact Rigid|].
      intros x t InX Lookup. rewrite StoreImpl.lookup_empty in Lookup.
      discriminate.
    - rewrite !reveal_closed_goal. rewrite Alloc in Eq. exact Eq. }
  destruct (proj1 Spec.matching_full_complete Empty_set closed_environment
    RP.empty_binder_eq vs _ _ StoreImpl.empty rho Sol) as [sigma Run].
  exists vs,
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs) n a),
    (RI.open_telescope_clause (Cst 0) (map (fun v => LVar v) vs) n d),
    sigma, s'.
  split.
  - unfold RP.prepare. rewrite Alloc. cbn.
    unfold RP.match_closed_goals. now rewrite Run.
  - auto.
Qed.

(** При корректности узла удачная подготовка даёт однонаправленное
    решение минимального по включению носителя. Образ [match_image vs sigma]
    меняет ровно имена из видимого домена хранилища сопоставления; каждое
    из них обязано менять и любое другое решение, в том числе
    неидемпотентное. В исходном хранилище поиска у выделенных имён нет
    записей. Минимальность касается подготовки, а не ответа запроса. *)
Theorem prepare_full_minimal :
  forall B (ctx : RF.context) level (s : state)
    (N : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    vs a' d' sigma s',
  RS.prepare_wf ctx env level q n a d k s ->
  RP.prepare level s N env q n a d = Some (vs, a', d', sigma, s') ->
  (forall x, In x vs -> StoreImpl.lookup x (store s) = None) /\
  prepare_solution level s N env q n a (M.match_image vs sigma) /\
  (forall x, (exists t, StoreImpl.lookup x sigma = Some t) <->
    M.match_image vs sigma x <> LVar x) /\
  (forall rho, prepare_solution level s N env q n a rho ->
    forall x, M.match_image vs sigma x <> LVar x -> rho x <> LVar x).
Proof.
  intros B ctx level s N env q n a d k vs a' d' sigma s' W Prepare.
  unfold RP.prepare in Prepare.
  destruct (RP.allocate_fresh level n s) as [vs0 s0] eqn:Alloc.
  destruct (RP.match_closed_goals (store s) N env vs0
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs0) n a) q)
    as [sig0|] eqn:Run; [|discriminate].
  injection Prepare as V A D Sig State.
  subst vs0 sig0 s0 a' d'.
  pose proof (prepare_allocated_fresh B ctx env level q n a d k s N W)
    as Fresh.
  rewrite Alloc in Fresh. cbn in Fresh.
  unfold RP.match_closed_goals in Run.
  assert (TargetFresh : forall x, In x vs ->
    ~ F.occurs_goal x
      (F.reveal_goal (RuleMatchingSyntax.env_opening closed_environment)
        (RP.norm_goal (store s) N (RP.close_goal env q)))).
  { intros x InX. exact (proj2 (Fresh x InX)). }
  pose proof (Spec.fresh_goal_match_minimal Empty_set closed_environment
    RP.empty_binder_eq vs
    (RP.norm_goal (store s) N
      (RP.close_goal env
        (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs) n a)))
    (RP.norm_goal (store s) N (RP.close_goal env q)) sigma Run TargetFresh)
    as [Solution Minimal].
  pose proof (Spec.fresh_goal_match_support Empty_set closed_environment
    RP.empty_binder_eq vs
    (RP.norm_goal (store s) N
      (RP.close_goal env
        (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs) n a)))
    (RP.norm_goal (store s) N (RP.close_goal env q)) sigma Run TargetFresh)
    as Support.
  split.
  - intros x InX. exact (proj1 (Fresh x InX)).
  - split.
    + unfold prepare_solution, prepare_pattern, prepare_target.
      rewrite Alloc. cbn.
      destruct Solution as [[Rigid _] Eq].
      rewrite !reveal_closed_goal in Eq. auto.
    + split.
      * exact Support.
      * intros rho [Rigid Eq] x Changed.
        apply (Minimal rho).
        -- split.
           ++ split.
              ** rewrite Alloc in Rigid. exact Rigid.
              ** intros z t InZ Lookup.
                 rewrite StoreImpl.lookup_empty in Lookup. discriminate.
           ++ rewrite !reveal_closed_goal.
              unfold prepare_pattern, prepare_target in Eq.
              rewrite Alloc in Eq. exact Eq.
        -- exact Changed.
Qed.
