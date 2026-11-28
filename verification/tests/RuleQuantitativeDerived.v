From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Demand.RuleReductionDemandQuantitativeCut.

Require Import tests.PureSearchUnboundedLifting.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module RD := RulePreparationDerive.
Module RP := RulePreparation.
Module RS := RuleSearch.
Module Trace := RuleReductionSyntacticTrace.
Module SG := RulePreparationSymbolicGeneralization.

(** * Граница количественного атомарного интерфейса

    [quantitative_atomic_realizer] квантифицирует по всем лексическим
    префиксам, не требуя их корректности. В то же время правило [U_forall]
    проверяет корректность всего текущего контекста. Ниже рассматривается
    фактический успешный запрос и его точная производная: без проверки
    префикса количественный интерфейс не выполняется ни при какой стоимости.

    Это ограничение интерфейса, а не контрпример корректности или полноте
    Rule-поиска: для корректных контекстов доказательство ниже не действует. *)

(** Запрос содержит настоящий всеобщий квантор, тело которого истинно. *)
Definition quant_query : RF.goal Empty_set := RF.GForall RF.GTrue.

(** Заключение и продолжение закрыты, так что выбранная окончательная
    подстановка не содержит скрытых условий на её образы. *)
Definition quant_conclusion : RF.clause Empty_set := RF.DAtom 0 (Cst 0).
Definition quant_continuation : RF.goal Empty_set := RF.GTrue.

(** Исходный вызов сопоставляет запрос с ним самим. *)
Definition quant_rule : RF.goal Empty_set :=
  RF.GRule quant_query 0 quant_query quant_conclusion quant_continuation.

(** Начальное и полученное после всеобщего шага состояния. *)
Definition quant_initial : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.
Definition quant_answer : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Оба пустых хранилища конструктивно нормализуются. *)
Lemma quant_empty_normal : store_normalizes StoreImpl.empty.
Proof.
  intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** Успешный полный matcher с пустым телескопом. *)
Lemma quant_symbolic_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment quant_query 0
    quant_query quant_conclusion =
  Some ([], quant_query, quant_conclusion, StoreImpl.empty).
Proof. reflexivity. Qed.

(** Фактический [prepare] выдаёт то же состояние и результат matcher. *)
Lemma quant_actual_prepare :
  RP.prepare 0 quant_initial quant_empty_normal closed_environment
    quant_query 0 quant_query quant_conclusion =
  Some ([], quant_query, quant_conclusion, StoreImpl.empty, quant_initial).
Proof. reflexivity. Qed.

(** Настоящий Rule-поиск запроса выдаёт состояние с новым eigen-именем.
    Это конечная трасса, а не только выбранная символическая подстановка. *)
Lemma quant_actual_query_answer :
  Trace.emits (RS.RLeaf [] closed_environment 0 quant_query quant_initial)
    quant_answer.
Proof.
  unfold quant_query, quant_answer, quant_initial.
  eapply Trace.Emits_step; [apply RS.Step_forall|].
  eapply Trace.Emits_answer. apply RS.Step_true.
Qed.

(** Точная производная после этого ответа — закрытый факт [0(0)]. *)
Lemma quant_actual_derived :
  RD.derive_ctx quant_answer quant_empty_normal closed_environment
    quant_query quant_query quant_conclusion [] StoreImpl.empty [] =
  quant_conclusion.
Proof. reflexivity. Qed.

(** Локальный контракт выполнен при любых контексте, границе, уровне и
    совместимых подстановках: продолжение истинно. *)
Lemma quant_local_invariant :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule quant_query 0 quant_query quant_conclusion
    quant_continuation ctx env old level.
Proof.
  intros ctx env old level.
  unfold local_symbolic_rule, quant_continuation.
  intros initial vs a' d' matching Initial Prepare bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  cbn zeta. simpl. constructor.
Qed.

(** Чистый запрос выводится на границе фактического ответа в пустом
    контексте, с допустимым новым eigen-именем. *)
Lemma quant_query_uniform :
  bounded_uniform 1 1 0 [] Empty_set closed_environment
    (RT.translate_goal quant_query).
Proof.
  unfold quant_query. simpl. apply BU_forall.
  - constructor.
  - intros [].
  - exact I.
  - constructor.
Qed.

(** Чистый образ фактической производной и лексический исходный закон. *)
Definition quant_derived : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := RT.translate_clause
       (RD.derive_ctx quant_answer quant_empty_normal closed_environment
         quant_query quant_query quant_conclusion [] StoreImpl.empty []);
     PF.closure_env := closed_environment |}.

Definition quant_law : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := RT.law 0 (RT.translate_goal quant_query)
       (RT.translate_clause quant_conclusion);
     PF.closure_env := closed_environment |}.

(** Префикс содержит логическое имя ровно на текущей границе и потому
    некорректен; другой номер предиката исключает его использование
    вместо искомого закона. *)
Definition quant_bad_prefix (bound : nat) : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DAtom 1 (LVar (bound, 0));
     PF.closure_env := closed_environment |}.

(** Некорректность сохраняется при любом увеличении границы, если префикс
    выбирается заново для этой границы. *)
Lemma quant_bad_context_not_wf : forall bound level suffix,
  ~ PF.context_wf bound level (quant_bad_prefix bound :: suffix).
Proof.
  intros bound level suffix W.
  inversion W as [|c rest CW _]; subst.
  unfold quant_bad_prefix, PF.closure_wf in CW. simpl in CW.
  destruct CW as [_ [Below _]]. lia.
Qed.

(** В некорректном префиксе нельзя доказать запрос: он не обходит проверку
    корректности посредством других программных альтернатив. *)
Lemma quant_query_bad_context :
  forall n l suffix B (env : environment B) (body : PF.goal (option B)),
  ~ uniform n l (quant_bad_prefix n :: suffix) B env (PF.GForall body).
Proof.
  intros n l suffix B env body U.
  pose proof (quant_forall_requires_context_wf _ _ _ _ _ _ U) as W.
  simpl in W. exact (quant_bad_context_not_wf n l suffix W).
Qed.

(** При этом фактический производный факт имеет ограниченную обратную
    цепочку даже в том же некорректном контексте. *)
Lemma quant_derived_back_in_bad_context : forall n l,
  bounded_uniform_back 0 n l ([quant_bad_prefix n] ++ [quant_law])
    (PF.closure_binders quant_derived) (PF.closure_env quant_derived)
    (PF.closure_clause quant_derived) 0 (Cst 0).
Proof.
  intros n l. unfold quant_derived. rewrite quant_actual_derived.
  unfold quant_conclusion. simpl. apply BUB_fact. reflexivity.
Qed.

(** Однако сам атом не выводится: префикс имеет другой предикат, а закон
    требует вывода всеобщего запроса в некорректном полном контексте. *)
Lemma quant_atom_bad_context : forall n l,
  ~ uniform n l [quant_bad_prefix n; quant_law] Empty_set closed_environment
      (PF.GAtom 0 (Cst 0)).
Proof.
  intros n l U.
  apply herbrand_uniform_atomic_back in U.
  destruct U as [c [Member Back]].
  simpl in Member. destruct Member as [Eq|[Eq|[]]]; subst c.
  - pose proof (PureSearchLifting.uniform_back_fact_observation
      _ _ _ _ _ _ _ _ Back) as Obs.
    unfold quant_bad_prefix in Obs. simpl in Obs.
    destruct Obs as [Pred _]. discriminate Pred.
  - pose proof (PureSearchUnboundedLifting.uniform_back_rule_observation
      _ _ _ _ _ _ _ _ Back) as Obs.
    unfold quant_law, quant_query, quant_conclusion in Obs. simpl in Obs.
    destruct Obs as [_ [_ Query]].
    exact (quant_query_bad_context n l [quant_law] _ _ _ Query).
Qed.

(** Даже с действительным ответом, точной производной, успешным полным
    matcher и локальным контрактом интерфейс атомарного переноса из
    [RuleQuantitativeCut] ложен при любой стоимости. Контрпример выбирает
    границу, уже покрывающую счётчик фактического ответа. *)
Theorem quant_actual_realizer_requires_wf :
  forall cost,
  ~ quantitative_atomic_realizer quant_derived [quant_law] 1 0 cost.
Proof.
  intros cost Real.
  apply (quant_atom_bad_context 1 0).
  apply (proj1 bounded_uniform_forget) with (h := cost).
  specialize (Real 0 1 0 (le_n 1) (le_n 0)
    [quant_bad_prefix 1] Empty_set closed_environment 0 (Cst 0)).
  simpl in Real.
  apply Real. exact (quant_derived_back_in_bad_context 1 0).
Qed.

(** Для фактической производной этого примера восстановленный интерфейс
    действительно выполняется с явной стоимостью [3] на всех больших
    границах и уровнях: достаточно снова доказать [forall True] в
    корректном полном контексте и применить закон.

    Доказательство не переносит подстановку с произвольными образами:
    исходное заключение и запрос не имеют свободных логических имён.
    Поэтому оно не доказывает интерфейс для произвольного [derive_ctx]. *)
Theorem quant_actual_wf_atomic_service :
  forall base, quantitative_atomic_realizer_wf quant_derived
    (quant_law :: base) 1 0 3.
Proof.
  intros base h n l N L prefix B env p t W Back.
  pose proof (PureSearchLifting.uniform_back_fact_observation _ _ _ _ _
    _ _ _ ((proj2 bounded_uniform_forget) _ _ _ _ _ _ _ _ _ Back)) as Obs.
  unfold quant_derived in Obs. rewrite quant_actual_derived in Obs.
  unfold quant_conclusion in Obs. simpl in Obs.
  destruct Obs as [Pred Head]. subst p.
  eapply (proj1 bounded_uniform_height_mono) with (h := 3); [|lia].
  eapply BU_atom with (c := quant_law).
  - apply in_or_app. right. now left.
  - unfold quant_law, quant_query, quant_conclusion. simpl.
    apply BUB_rule; [exact Head|].
    apply BU_forall.
    + exact W.
    + intros [].
    + exact I.
    + constructor.
Qed.

(** Общий корректный количественный cut применяется к настоящей
    производной примера с произвольной базой и любой большей границей.
    Для произвольной цели он даёт [4*h], включая обратные вызовы в её
    программных телах. Исходный чистый контекст уже содержит локальный
    закон; это не предположение о состоянии операционного поиска. *)
Corollary quant_actual_wf_cut :
  forall h n l base B (env : environment B) (g : PF.goal B),
  1 <= n ->
  bounded_uniform h n l (quant_derived :: quant_law :: base) B env g ->
  PF.context_wf n l (quant_derived :: quant_law :: base) ->
  PF.environment_wf n l env -> PF.goal_wf n l g ->
  bounded_uniform (h * 4) n l (quant_law :: base) B env g.
Proof.
  intros h n l base B env g N U CW EW GW.
  exact ((proj1 (quantitative_cut_wf_mutual quant_derived (quant_law :: base)
    1 0 3 (quant_actual_wf_atomic_service base)))
    h n l (quant_derived :: quant_law :: base) B env g U N (Nat.le_0_l l)
    CW EW GW [] eq_refl).
Qed.
