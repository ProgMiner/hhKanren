From Stdlib Require Import List Arith Lia.
Require Import Pure.PureSemanticsSolution.
Require Rule.RuleTranslationContext.
Require Import Terms Store Streams Kripke Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics Pure.PureSolution Pure.PureStoreSemantics
  Pure.PureSemanticsBounded
  Rule.RuleTranslation Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Search.RuleSearchRepresentedSemantic
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching
  HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Theorem.HMTheoremProgramCompleteness
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeTypeCodec HM.Declarative.HMDeclarativeKripke.
Require Import HM.Lexical.HMLexicalSuppliedFrames.

Import ListNotations.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RT := RuleTranslation.
Module RB := RuleSearchBridge.

(** * Внешний всеобщий телескоп над запросом HM

    Внешний [forall] связывает имена только в шаблоне типа, не в
    выражении или окружении HM. Телескоп открывается в том же
    порядке и с теми же именами, что и последовательность шагов
    [RS.Step_forall]. Предоставленные клаузы остаются в контексте.
    Одна scoped-подстановка фиксируется до всех семантических оценок
    и исполнений. Общезначимость исходной секвенции со всеобщей
    целью эквивалентна общезначимости открытого тела с жёсткими
    параметрами; декларативный вывод относится к этому экземпляру.
    Для открытого тела используются семантическая эквивалентность с Γ
    и семантико-операционная полнота. Итоговая декларативно-операционная
    теорема для атомарного запроса не является предпосылкой расширения.
    Итог имеет две формы: для данной трассы
    ([hm_open_forall_declarative_instance_iff_trace]) и для всех
    исполнений ([hm_open_forall_declarative_instance_iff_answer]). *)

(** Тип имён тела: добавляем слои [option] снаружи внутрь. *)
Fixpoint hm_open_forall_binders k (B : Type) : Type :=
  match k with
  | 0 => B
  | S k => hm_open_forall_binders k (option B)
  end.

(** Закрытие тела последовательностью явных всеобщих целей Rule. *)
Fixpoint hm_open_forall_close k {B} :
    RF.goal (hm_open_forall_binders k B) -> RF.goal B :=
  match k return RF.goal (hm_open_forall_binders k B) -> RF.goal B with
  | 0 => fun g => g
  | S k => fun g => RF.GForall (hm_open_forall_close k g)
  end.

(** Шаблоны выражения и окружения HM вносятся без связанных имён. *)
Definition hm_open_forall_body {B} (e env : runtime_term) (t : term B)
    : RF.goal B :=
  typeof (lift_runtime e) (lift_runtime env) t.

(** Запрос с внешним телескопом над атомом [typeof]. *)
Definition hm_open_forall_query k e env (t : term (hm_open_forall_binders k
    Empty_set)) : RF.goal Empty_set :=
  hm_open_forall_close k (hm_open_forall_body e env t).

(** Один шаг выделения eigen-имени не трогает хранилище. *)
Definition hm_open_forall_next s : state :=
  {| store := store s; next_id := S (next_id s) |}.

(** Состояние после выделения всех параметров. *)
Fixpoint hm_open_forall_state k s : state :=
  match k with
  | 0 => s
  | S k => hm_open_forall_state k (hm_open_forall_next s)
  end.

(** Последовательное открытие внешних кванторов в порядке поиска. *)
Fixpoint hm_open_forall_env k {B} (env : environment B) level s :
    environment (hm_open_forall_binders k B) :=
  match k return environment (hm_open_forall_binders k B) with
  | 0 => env
  | S k => hm_open_forall_env k
      (extend_environment (Terms.EVar (next_id s, S level)) env)
      (S level) (hm_open_forall_next s)
  end.

(** Ровно один идентификатор расходуется на каждый параметр. *)
Lemma hm_open_forall_state_counter : forall k s,
  next_id (hm_open_forall_state k s) = next_id s + k.
Proof.
  induction k; intros s; simpl; [lia|].
  rewrite IHk. cbn [hm_open_forall_next next_id]. lia.
Qed.

(** Хранилище до и после телескопа буквально одно и то же. *)
Lemma hm_open_forall_state_store : forall k s,
  store (hm_open_forall_state k s) = store s.
Proof.
  induction k; intros s; [reflexivity|].
  cbn [hm_open_forall_state]. rewrite IHk. reflexivity.
Qed.

(** Тот же шаблон типа после раскрытия связанных имён свежими eigen. *)
Definition hm_open_forall_type k level s
    (t : term (hm_open_forall_binders k Empty_set)) : runtime_term :=
  Terms.instantiate (hm_open_forall_env k closed_environment level s) t.

(** Из корректности исходного листа получается корректность листа под
    всеми кванторами. В ходе поиска возрастают и счётчик, и уровень. *)
Local Lemma hm_open_forall_leaf_wf : forall k B ctx (env : environment B)
    level (g : RF.goal (hm_open_forall_binders k B)) s,
  RS.leaf_wf ctx env level (hm_open_forall_close k g) s ->
  RS.leaf_wf ctx (hm_open_forall_env k env level s) (level + k)
    g (hm_open_forall_state k s).
Proof.
  induction k as [|k IH]; intros B ctx env level g s W.
  - now rewrite Nat.add_0_r.
  - cbn [hm_open_forall_env hm_open_forall_state].
    replace (level + S k) with (S level + k) by lia.
    apply IH. now apply RuleSearchInvariants.forall_leaf_wf.
Qed.

(** Семантическое раскрытие одного квантора: специализация происходит
    в текущем мире, а обобщение использует чистое правило секвенций.
    Для свежести достаточно повышения уровня: [i] не обязан быть равен
    [bound]. *)
Local Lemma hm_open_forall_sequent_step : forall B d (env : environment B)
    (g : goal (option B)) bound level i,
  context_wf bound level d -> environment_wf bound level env ->
  goal_wf bound level g ->
  (sequent_valid d env (GForall g) <->
   sequent_valid d (extend_environment (Terms.EVar (i, S level)) env) g).
Proof.
  intros B d env g bound level i CW EW GW.
  set (z := (i, S level)).
  split.
  - intros All M w v V C.
    apply (proj2 (environment_cons_goal M B w v env (Terms.EVar z) g)).
    eapply forces_forall_goal_elim; [exact (All M w v V C)|].
    apply eval_runtime_in_domain. exact V.
  - exact (sequent_valid_forall_at B d env g bound level i CW EW GW).
Qed.

(** Применение решения под квантором не подставляет значение за его
    связанное имя. Открытие и подстановка поэтому коммутируют поточечно. *)
Local Lemma hm_open_forall_solution_step : forall B ctx
    (env : environment B) level (g : RF.goal (option B)) s rho,
  RS.leaf_wf ctx env level (RF.GForall g) s -> scoped_instance rho ->
  (open_solution_valid (RuleTranslationContext.translate_context ctx) env
    (RT.translate_goal (RF.GForall g)) rho <->
   open_solution_valid (RuleTranslationContext.translate_context ctx)
    (extend_environment (Terms.EVar (next_id s, S level)) env)
    (RT.translate_goal g) rho).
Proof.
  intros B ctx env level g s rho W Scoped.
  destruct (RB.rule_leaf_wf_translate _ _ _ _ _ _ W)
    as [_ [CW [EW GW]]].
  unfold open_solution_valid.
  cbn [RT.translate_goal solution_goal] in *.
  rewrite (hm_open_forall_sequent_step _ _ _ _
    (open_rectangle_bound (next_id s) level rho) level (next_id s)).
  - split; intros Valid M w v V C;
      specialize (Valid M w v V C);
      eapply (proj1 (forcing_pointwise M)); try exact Valid;
      try solve [intros x; reflexivity]; intros [b|]; reflexivity.
  - now apply open_rectangle_solution_context_wf.
  - now apply open_rectangle_solution_environment_wf.
  - now apply (proj1 open_rectangle_solution_formulas_wf).
Qed.

(** Общезначимость телескопа равносильна общезначимости открытого тела.
    Используется та же [rho] и то же операционное расписание eigen-имён,
    даже когда образы [rho] требуют отдельной увеличенной границы вывода. *)
Local Theorem hm_open_forall_telescope_valid : forall k B ctx
    (env : environment B) level (g : RF.goal (hm_open_forall_binders k B))
    s rho,
  RS.leaf_wf ctx env level (hm_open_forall_close k g) s ->
  scoped_instance rho ->
  (open_solution_valid (RuleTranslationContext.translate_context ctx) env
    (RT.translate_goal (hm_open_forall_close k g)) rho <->
   open_solution_valid (RuleTranslationContext.translate_context ctx)
    (hm_open_forall_env k env level s) (RT.translate_goal g) rho).
Proof.
  induction k as [|k IH]; intros B ctx env level g s rho W Scoped.
  - reflexivity.
  - cbn [hm_open_forall_close hm_open_forall_env] in *.
    rewrite (hm_open_forall_solution_step _ _ _ _ _ _ _ W Scoped).
    apply IH; [now apply RuleSearchInvariants.forall_leaf_wf|exact Scoped].
Qed.

(** При раскрытии атома меняется только шаблон типа; выражение и
    окружение HM остаются буквально теми же термами. *)
Local Lemma hm_open_forall_body_instantiate :
  forall B (lex : environment B) e env (t : term B),
  Terms.instantiate lex (args3 (lift_runtime e) (lift_runtime env) t) =
    args3 e env (Terms.instantiate lex t).
Proof.
  intros. cbn [args3 Terms.instantiate].
  now rewrite !instantiate_lift_runtime.
Qed.

(** Оценка аргумента атома совпадает с оценкой его runtime-экземпляра. *)
Local Lemma hm_open_forall_eval_atom : forall B (env : environment B)
    (a : term B) rho (M : kripke_model) (v : valuation M Empty_set),
  eval M (environment_valuation M v (solution_environment rho env))
    (solution_term rho a) =
  eval_runtime M v (Terms.instance rho (Terms.instantiate env a)).
Proof.
  intros B env a rho M v.
  rewrite (instantiate_semantics M B (solution_term rho a)
    (solution_environment rho env) _
    (environment_valuation_agrees M B v (solution_environment rho env))).
  rewrite instantiate_solution_term. now apply eval_runtime_logical_agrees.
Qed.

(** Семантика тела с лексическим окружением совпадает с семантикой
    раскрытого атома [typeof] в том же контексте. *)
Local Lemma hm_open_forall_body_valid :
  forall B ctx (lex : environment B) e env (t : term B) rho,
  (open_solution_valid (RuleTranslationContext.translate_context ctx) lex
      (RT.translate_goal (hm_open_forall_body e env t)) rho <->
   open_solution_valid (RuleTranslationContext.translate_context ctx) closed_environment
       (RT.translate_goal (typeof e env (Terms.instantiate lex t))) rho).
Proof.
  intros B ctx lex e env t rho.
  unfold open_solution_valid, sequent_valid.
  cbn [hm_open_forall_body typeof RT.translate_goal solution_goal
    forces_goal].
  split; intros H M w v V C; specialize (H M w v V C);
    rewrite hm_open_forall_eval_atom in H |- *;
    rewrite hm_open_forall_body_instantiate in H || rewrite
      hm_open_forall_body_instantiate;
    rewrite Terms.instantiate_runtime in H ||
      rewrite Terms.instantiate_runtime;
    exact H.
Qed.

(** Корректность раскрытого атома. Тот же контекст, включая все
    предоставленные замыкания, корректен на увеличенных границах. *)
Theorem hm_open_forall_atomic_root : forall k local e env t level s,
  RS.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  RS.leaf_wf (local ++ hm_context) closed_environment (level + k)
    (typeof e env (hm_open_forall_type k level s t)) (hm_open_forall_state k s).
Proof.
  intros k local e env t level s W.
  pose proof (hm_open_forall_leaf_wf k _ _ _ _ _ _ W)
    as [State [Ctx [Env Goal]]].
  split; [exact State|]. split; [exact Ctx|]. split; [intros []|].
  unfold typeof. cbn [RF.goal_wf].
  rewrite <- lift_runtime_runtime. apply open_lift_runtime_wf.
  eapply instantiate_wf; [exact Goal|exact Env|].
  apply hm_open_forall_body_instantiate.
Qed.

(** Мост на уровне Крипке: открытие [GForall] раскрывает только тип.
    Обе секвенции используют один и тот же контекст и одну [rho]. *)
Theorem hm_open_forall_kripke_open : forall k local e env t level s rho,
  RS.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  scoped_instance rho ->
  (open_solution_valid (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment (RT.translate_goal (hm_open_forall_query k e env t))
    rho <->
   open_solution_valid (RuleTranslationContext.translate_context (local ++ hm_context))
     closed_environment
     (RT.translate_goal (typeof e env (hm_open_forall_type k level s t))) rho).
Proof.
  intros k local e env t level s rho W Scoped.
  unfold hm_open_forall_query.
  rewrite (hm_open_forall_telescope_valid k _ _ _ _ _ _ rho W Scoped).
  apply hm_open_forall_body_valid.
Qed.

(** Декларативный экземпляр выбирает одно выражение и тип с жёсткими
    параметрами в предоставленном [gamma]. Ни выбор выражения, ни [rho]
    не находятся под квантором по значениям этих параметров. *)
Definition hm_open_forall_declarative_instance k e t gamma level s rho : Prop :=
  exists E T, Terms.instance rho e = encode_expr E /\
    Terms.instance rho (hm_open_forall_type k level s t) =
      hm_open_eigen_encode_type T /\ hm_has_type gamma E T.

(** Типизация общего экземпляра равносильна сортированной общезначимости
    исходного запроса со всеми кванторами. Представление внешних схем
    использует ту же интерпретацию типовых листьев, что и результат. *)
Theorem hm_open_forall_declarative_instance_iff_kripke :
  forall k local e env t gamma keys level s rho,
  hm_open_context_representation rho env local gamma keys ->
  RS.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  scoped_instance rho ->
  (hm_open_forall_declarative_instance k e t gamma level s rho <->
   hm_type_code (fun _ => True)
     (Terms.instance rho (hm_open_forall_type k level s t)) /\
   open_solution_valid (RuleTranslationContext.translate_context (local ++ hm_context))
     closed_environment (RT.translate_goal (hm_open_forall_query k e env t))
     rho).
Proof.
  intros k local e env t gamma keys level s rho Rep W Scoped.
  rewrite (hm_open_forall_kripke_open k local e env t level s rho W Scoped).
  unfold hm_open_forall_declarative_instance.
  symmetry. now apply (hm_open_context_kripke_iff_declarative_instance
    local env e (hm_open_forall_type k level s t) rho gamma keys).
Qed.

(** Во всякой данной трассе следующий шаг обязан совпасть с указанным
    шагом. Сопоставляются только метка и конфигурация, не функции. *)
Local Lemma hm_open_forall_trace_step : forall tree l next tr,
  RS.step tree l next -> RS.executes (RS.RRunning tree) tr ->
  exists rest, tr = Cons l rest /\ RS.executes next rest.
Proof.
  intros tree l next tr Step Run. inversion Run; subst.
  match goal with
  | Other : RS.step tree _ _ |- _ =>
      destruct (RuleSearchSchedulingStepDeterminism.step_unique
        _ _ _ _ _ Step Other) as [Label Config]; subst
  end.
  eauto.
Qed.

(** Каждый [GForall] снимает один [RTick] с начала данной трассы.
    Достижимость тела здесь не требует полноты для квантифицированных целей. *)
Local Lemma hm_open_forall_trace_body : forall k B ctx (env : environment B)
    level (g : RF.goal (hm_open_forall_binders k B)) s tr,
  RS.executes (RS.RRunning (RS.RLeaf ctx env level (hm_open_forall_close k g)
    s)) tr ->
  exists rest, RS.executes (RS.RRunning
    (RS.RLeaf ctx (hm_open_forall_env k env level s) (level + k) g
      (hm_open_forall_state k s))) rest /\
    forall l, in_stream l rest -> in_stream l tr.
Proof.
  induction k as [|k IH]; intros B ctx env level g s tr Run.
  - rewrite Nat.add_0_r. exists tr. auto.
  - cbn [hm_open_forall_close hm_open_forall_env hm_open_forall_state] in *.
    replace (level + S k) with (S level + k) by lia.
    destruct (hm_open_forall_trace_step _ _ _ tr (RS.Step_forall _ _ _ _ _ _)
      Run) as [tail [-> Tail]].
    destruct (IH _ _ _ _ _ _ _ Tail) as [rest [Body Incl]].
    exists rest. split; [exact Body|].
    intros l In. constructor 2. now apply Incl.
Qed.

(** Атом под телескопом и раскрытый [typeof] имеют один и тот же
    [RSelect] после первого шага, поскольку их аргументы раскрываются
    в один и тот же терм, а контекст не меняется. Поэтому для полноты
    достаточно атомного HM-инварианта. *)
Local Lemma hm_open_forall_trace_atomic :
  forall B ctx (lex : environment B) level e env (t : term B) s tr,
  RS.executes (RS.RRunning (RS.RLeaf ctx lex level
    (hm_open_forall_body e env t) s)) tr ->
  RS.executes (RS.RRunning (RS.RLeaf ctx closed_environment level
    (typeof e env (Terms.instantiate lex t)) s)) tr.
Proof.
  intros B ctx lex level e env t s tr Run.
  unfold hm_open_forall_body, typeof in *.
  destruct (hm_open_forall_trace_step _ _ _ tr
    (RS.Step_atom _ _ _ _ _ _ _ _
      (hm_open_forall_body_instantiate B lex e env t)) Run)
    as [rest [-> Rest]].
  econstructor; [apply RS.Step_atom|exact Rest].
  apply Terms.instantiate_runtime.
Qed.

(** Полнота для данной трассы запроса с внешним телескопом и
    предоставленными кадрами в фактическом порядке клауз.
    После детерминированного префикса применима
    атомная полнота: подстановка [rho] по-прежнему раскрывает [env] в
    [hm_names keys]. Представление на увеличенной границе влечёт
    представление на исходной. Обратное направление использует общую
    корректность отдельного ответа для исходной цели. *)
Theorem hm_open_forall_kripke_valid_iff_represented_trace :
  forall k local e env t keys level s (N : store_normalizes (store s)) rho tr,
  hm_supplied_frames keys local ->
  Terms.instance rho env = hm_names keys ->
  RS.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  RS.executes (RS.RRunning (RS.RLeaf (local ++ hm_context)
    closed_environment level (hm_open_forall_query k e env t) s)) tr ->
  (open_solution_valid (RuleTranslationContext.translate_context (local ++ hm_context))
     closed_environment (RT.translate_goal (hm_open_forall_query k e env t))
     rho <->
   exists out, in_stream (RS.RAnswer out) tr /\
     represents_below (next_id s) rho out).
Proof.
  intros k local e env t keys level s N rho tr Stack Names W Model Scoped Run.
  split.
  - intro Valid.
    apply (proj1 (hm_open_forall_kripke_open _ _ _ _ _ _ _ _ W Scoped))
      in Valid.
    pose proof (hm_open_forall_atomic_root _ _ _ _ _ _ _ W) as Root.
    destruct (hm_open_forall_trace_body k _ _ _ _ _ _ _ Run)
      as [rest [Rest Incl]].
    set (s' := hm_open_forall_state k s) in *.
    assert (Store : store s' = store s) by apply hm_open_forall_state_store.
    assert (N' : store_normalizes (store s')) by now rewrite Store.
    assert (Model' : store_model rho (store s')) by now rewrite Store.
    pose proof (proj1 (hm_kripke_valid_iff_represented_answer local e env
      (hm_open_forall_type k level s t) keys (level + k) s' N' rho Stack
      Names Root Model' Scoped) Valid) as All.
    apply hm_open_forall_trace_atomic in Rest.
    destruct (All rest Rest) as [out [In Rep]].
    exists out. split; [now apply Incl|].
    eapply represents_below_same_trans; [| |exact Rep].
    + unfold s'. rewrite hm_open_forall_state_counter. lia.
    + intros x _. reflexivity.
  - intros [out [In Rep]].
    eapply rule_represented_answer_open_valid; eassumption.
Qed.

(** Одна и та же [rho] применяется к типу, выражению и предоставленному
    контексту до выбора трассы. Всеобщность по трассам не вакуумна:
    корректный исходный лист уже допускает структурное исполнение. *)
Theorem hm_open_forall_kripke_valid_iff_represented_answer :
  forall k local e env t keys level s (N : store_normalizes (store s)) rho,
  hm_supplied_frames keys local ->
  Terms.instance rho env = hm_names keys ->
  RS.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  (open_solution_valid (RuleTranslationContext.translate_context (local ++ hm_context))
     closed_environment (RT.translate_goal (hm_open_forall_query k e env t))
     rho <->
   forall tr, RS.executes (RS.RRunning (RS.RLeaf (local ++ hm_context)
     closed_environment level (hm_open_forall_query k e env t) s)) tr ->
     exists out, in_stream (RS.RAnswer out) tr /\
       represents_below (next_id s) rho out).
Proof.
  intros k local e env t keys level s N rho Stack Names W Model Scoped.
  pose proof (fun tr Run => hm_open_forall_kripke_valid_iff_represented_trace
    k local e env t keys level s N rho tr Stack Names W Model Scoped Run)
    as Each.
  split.
  - intros Valid tr Run. now apply (proj1 (Each tr Run)).
  - intros All.
    pose proof (leaf_future_ready _ _ _ _ _ _ W) as Ready.
    pose proof (RS.ready_trace_executes (RS.RRunning (RS.RLeaf
      (local ++ hm_context) closed_environment level
      (hm_open_forall_query k e env t) s)) Ready) as Run.
    apply (proj2 (Each _ Run)). now apply All.
Qed.

(** Сортированность результата и представимость предоставленных схем
    связывают представляющий ответ с декларативной типизацией в [gamma]. *)
Theorem hm_open_forall_declarative_instance_iff_trace :
  forall k local e env t gamma keys level s (N : store_normalizes (store s))
    rho tr,
  hm_supplied_frames keys local ->
  hm_open_context_representation rho env local gamma keys ->
  RS.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  RS.executes (RS.RRunning (RS.RLeaf (local ++ hm_context)
    closed_environment level (hm_open_forall_query k e env t) s)) tr ->
  (hm_open_forall_declarative_instance k e t gamma level s rho <->
   hm_type_code (fun _ => True)
     (Terms.instance rho (hm_open_forall_type k level s t)) /\
   exists out, in_stream (RS.RAnswer out) tr /\
     represents_below (next_id s) rho out).
Proof.
  intros k local e env t gamma keys level s N rho tr Stack Rep W Model
    Scoped Run.
  rewrite (hm_open_forall_declarative_instance_iff_kripke _ _ _ _ _ _ _ _ _ _
    Rep W Scoped).
  exact (and_iff_compat_l _
    (hm_open_forall_kripke_valid_iff_represented_trace k local e env t keys
      level s N rho tr Stack (proj1 Rep) W Model Scoped Run)).
Qed.

(** Форма «во всякой трассе» не истинна вакуумно: для корректного
    корня существует исполнение. Одна модель [rho] выбрана до трассы. *)
Corollary hm_open_forall_declarative_instance_iff_answer :
  forall k local e env t gamma keys level s (N : store_normalizes (store s)) rho,
  hm_supplied_frames keys local ->
  hm_open_context_representation rho env local gamma keys ->
  RS.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  (hm_open_forall_declarative_instance k e t gamma level s rho <->
   hm_type_code (fun _ => True)
     (Terms.instance rho (hm_open_forall_type k level s t)) /\
   forall tr,
      RS.executes (RS.RRunning (RS.RLeaf (local ++ hm_context)
        closed_environment level (hm_open_forall_query k e env t) s)) tr ->
     exists out, in_stream (RS.RAnswer out) tr /\
       represents_below (next_id s) rho out).
Proof.
  intros k local e env t gamma keys level s N rho Stack Rep W Model
    Scoped.
  rewrite (hm_open_forall_declarative_instance_iff_kripke _ _ _ _ _ _ _ _ _ _
    Rep W Scoped).
  exact (and_iff_compat_l _
    (hm_open_forall_kripke_valid_iff_represented_answer k local e env t keys
      level s N rho Stack (proj1 Rep) W Model Scoped)).
Qed.
