From Stdlib Require Import List Arith Lia Sorting.Permutation.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureSolution
   Pure.Uniform.PureUniform Pure.Uniform.PureUniformTransport
  Rule.Search.Completeness.RuleSearchCompleteness
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Preparation.RulePreparation Rule.Search.RuleSearch.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.
Module Fresh := RuleSearchFreshness.
Module FreshConnection := RuleSearchFreshnessConnection.
Module RP := RulePreparation.
Module RS := RuleSearch.

(** * Направляющий символический контракт

    Он не содержит исполнения поиска и не предполагает существование ответа.
    Направляющая подстановка выбирается до квантификации по возможному
    каноническому результату запроса.

    Для сравнения, широкий ранговый контракт из
    [RuleSearchCompletenessWideLifting] требует продолжения для каждого
    подходящего независимого вывода запроса и остатка. Здесь сначала
    выбираются направляющее решение и его факторизация, а затем
    рассматриваются совместимые с этим выбором канонические результаты.
    Различаются также условия на вход и свежесть. Само это сравнение
    определений не устанавливает импликацию между инвариантами.

    В индексированных позициях вход и целевое решение разделены. Для
    полноты достаточно протокола, который сохраняет принадлежность
    семейству на обычных рёбрах и предъявляет нужное ребро запроса в
    локальном контракте. Полная замкнутость с локальным инвариантом даёт
    такой протокол, но для его построения не нужно принимать все
    произвольные направляющие выборы. *)

(** Поточечное поглощение без равенства функций. *)
Definition guided_absorbs (rho alpha : variable -> runtime_term) : Prop :=
  forall x, instance rho (alpha x) = rho x.

(** Свежие логические имена фиксированы и не встречаются в образах старых
    имён. Отсутствие относится к полной паре идентификатора и уровня;
    никаких ограничений на одноимённые eigen-имена здесь нет. *)
Definition guided_fresh_frame old count level
    (mu : variable -> runtime_term) : Prop :=
  (forall x, In x (symbolic_fresh old level count) -> mu x = LVar x) /\
  (forall x v, fst x < old ->
    In v (symbolic_fresh old level count) -> ~ occurs v (mu x)).

(** Отсутствие выделенных переменных в хранилище даёт точный frame для его
    нормальной подстановки; старые ключи рассматриваются на всех уровнях. *)
Lemma guided_fresh_frame_from_store : forall old count level st
    (N : store_normalizes st),
  Fresh.store_absent (symbolic_fresh old level count) st ->
  guided_fresh_frame old count level (normal_substitution st N).
Proof.
  intros old count level st N Absent. split.
  - intros x X. eapply normal_substitution_free.
    + intro y. apply normal_substitution_correct.
    + exact (proj1 Absent x X).
  - intros x v X V.
    eapply (Fresh.normal_absent st (LVar x)
      (normal_substitution st N x) (symbolic_fresh old level count)).
    + apply normal_substitution_correct.
    + intros y Y O. inversion O; subst y.
      unfold symbolic_fresh in Y. apply in_map_iff in Y.
      destruct Y as [i [E I]]. inversion E; subst x. simpl in X. lia.
    + exact Absent.
    + exact V.
Qed.

(** Фактический конечный ответ подготовленного запроса удовлетворяет
    точному frame. Здесь отсутствует утверждение об идентификаторах
    одноимённых eigen-переменных. *)
Theorem guided_actual_query_fresh_frame :
  forall B level (s : state) (N : store_normalizes (store s))
    (env : environment B) ctx (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) vs a' d' matching prepared u out next
    (Nout : store_normalizes (store out)),
  RP.prepare level s N env q n a d =
    Some (vs, a', d', matching, prepared) ->
  fresh_state s -> RF.goal_wf (next_id s) level q ->
  environment_wf (next_id s) level env ->
  RF.context_wf (next_id s) level ctx ->
  RS.tree_reaches (RS.RLeaf ctx env level q prepared) u ->
  RS.step u (RS.RAnswer out) next ->
  guided_fresh_frame (next_id s) n level (normal_substitution (store out) Nout).
Proof.
  intros B level s N env ctx q n a d k vs a' d' matching prepared u out next
    Nout Prepare State Goal Env Ctx Reach Step.
  apply guided_fresh_frame_from_store.
  rewrite (symbolic_fresh_allocate s level n).
  assert (Equal : vs = fst (RP.allocate_fresh level n s)).
  { unfold RP.prepare in Prepare.
    destruct (RP.allocate_fresh level n s) as [xs st] eqn:E.
    cbn in Prepare.
    repeat match type of Prepare with
    | context [match ?x with Some _ => _ | None => _ end] => destruct x
    end; try discriminate.
    inversion Prepare; reflexivity. }
  rewrite <- Equal.
  eapply FreshConnection.query_answer_store_absent; eauto.
Qed.

(** Локальный контракт на конкретный лексический узел и полный контекст.
    Подготовка задаётся чистым вычислением и не является ответом запроса.
    Факторизации действуют на всех уровнях; граница вывода направляющего
    запроса не меньше границы подготовки.

    Для каждого канонического входа [alpha], успешной символической
    подготовки и двух исходных ранговых выводов выбираются [pi], [delta]
    и вывод запроса при [pi]. Затем для любых [mu] и [gamma], удовлетворяющих
    перечисленным условиям каноничности, факторизации, поглощения, свежести
    и выводимости запроса, требуется вывод продолжения с конкретной
    производной и остатком [beta]. Ранги выбранного запроса и продолжения
    строго меньше ранга исходного применения правила; их границы могут
    отличаться от исходной. Условия контракта не утверждают, что подходящие
    [mu] и [gamma] существуют. *)
Definition guided_local_rule {B} (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) (ctx : RF.context) (env : environment B)
    old level (rho : variable -> runtime_term) : Prop :=
  RF.context_wf old level ctx -> environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  forall alpha vs a' d' matching,
  symbolic_canonical_shape old alpha ->
  symbolic_prepare old level alpha env q n a d =
    Some (vs, a', d', matching) ->
  forall bound hq hk rq rk,
  old <= bound -> scoped_instance rho -> guided_absorbs rho alpha ->
  ranked_uniform hq rq bound level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal q)) ->
  let law := {| marked_binders := B;
    marked_body := marked_law n (marked_translate_goal a)
      (marked_translate_clause d); marked_env := env |} in
  ranked_uniform hk rk bound level
    (marked_solution_context rho (law :: marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal k)) ->
  exists pi delta bpi hpi rpi,
    scoped_instance pi /\ scoped_instance delta /\
    old + n <= bpi /\ rpi < S (Nat.max rq rk) /\
    guided_absorbs pi alpha /\
    SI.symbolic_factor (old + n) rho pi delta /\
    ranked_uniform hpi rpi bpi level
      (marked_solution_context pi (marked_translate_context ctx)) B
      (solution_environment pi env)
      (marked_solution_goal pi (marked_translate_goal q)) /\
    forall m mu p gamma bmu hmu rmu,
    old + n <= m -> symbolic_canonical_shape m mu ->
    SI.symbolic_factor old mu alpha mu ->
    old + n <= p -> scoped_instance gamma -> SI.symbolic_factor p pi mu gamma ->
    guided_absorbs gamma mu -> guided_fresh_frame old n level mu ->
    ranked_uniform hmu rmu bmu level
      (marked_solution_context mu (marked_translate_context ctx)) B
      (solution_environment mu env)
      (marked_solution_goal mu (marked_translate_goal q)) ->
    let beta := fun x => instance delta (gamma x) in
    let derived := {| marked_binders := B;
      marked_body := marked_translate_clause
        (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching)
          env q a' d' vs ctx); marked_env := env |} in
    exists bound' hd rd,
      bound <= bound' /\ m <= bound' /\ rd < S (Nat.max rq rk) /\
      ranked_uniform hd rd bound' level
        (marked_solution_context beta
          (derived :: marked_solution_context mu (marked_translate_context ctx))) B
        (solution_environment beta (solution_environment mu env))
        (marked_solution_goal beta
          (marked_solution_goal mu (marked_translate_goal k))).

(** Лексическая позиция хранит всю программу и её окружения вместе с
    текущей границей имён, уровнем и оценкой. Обратная позиция хранит
    сфокусированную программную формулу и целевой атом, включая его
    runtime-терм до применения текущей оценки. *)
Inductive guided_position : Type :=
| Guided_goal : forall B, RF.context -> environment B -> nat -> nat ->
    (variable -> runtime_term) -> RF.goal B -> guided_position
| Guided_back : forall B, RF.context -> environment B -> nat -> nat ->
    (variable -> runtime_term) -> RF.clause B -> nat -> runtime_term ->
    guided_position.

(** Чистые переходы между лексическими позициями. Переходы перебазирования
    требуют совпадения оценок на всех старых идентификаторах и уровнях.
    Переходы правила к запросу и к продолжению используют символическую
    подготовку, а переход к продолжению также конкретную производную;
    они не предполагают ни исполнения, ни существования ответа. *)
Inductive guided_lexical_step : guided_position -> guided_position -> Prop :=
| Guided_goal_rebase : forall B ctx (env : environment B) old new level rho rho' g,
    old <= new -> scoped_instance rho' -> same_below old rho rho' ->
    guided_lexical_step (Guided_goal B ctx env old level rho g)
      (Guided_goal B ctx env new level rho' g)
| Guided_back_rebase : forall B ctx (env : environment B) old new level rho rho'
    d p target,
    old <= new -> scoped_instance rho' -> same_below old rho rho' ->
    guided_lexical_step (Guided_back B ctx env old level rho d p target)
      (Guided_back B ctx env new level rho' d p target)
| Guided_and_l : forall B ctx (env : environment B) old level rho a b,
    guided_lexical_step (Guided_goal B ctx env old level rho (RF.GAnd a b))
      (Guided_goal B ctx env old level rho a)
| Guided_and_r : forall B ctx (env : environment B) old level rho a b,
    guided_lexical_step (Guided_goal B ctx env old level rho (RF.GAnd a b))
      (Guided_goal B ctx env old level rho b)
| Guided_or_l : forall B ctx (env : environment B) old level rho a b,
    guided_lexical_step (Guided_goal B ctx env old level rho (RF.GOr a b))
      (Guided_goal B ctx env old level rho a)
| Guided_or_r : forall B ctx (env : environment B) old level rho a b,
    guided_lexical_step (Guided_goal B ctx env old level rho (RF.GOr a b))
      (Guided_goal B ctx env old level rho b)
| Guided_exists : forall B ctx (env : environment B) old level rho rho'
    (g : RF.goal (option B)),
    scoped_instance rho' -> same_below old rho rho' ->
    guided_lexical_step (Guided_goal B ctx env old level rho (RF.GExists g))
      (Guided_goal _ ctx (extend_environment (LVar (old, level)) env)
        (S old) level rho' g)
| Guided_forall : forall B ctx (env : environment B) old level rho
    (g : RF.goal (option B)),
    guided_lexical_step (Guided_goal B ctx env old level rho (RF.GForall g))
      (Guided_goal _ ctx (extend_environment (EVar (old, S level)) env)
        (S old) (S level) rho g)
| Guided_implies : forall B ctx (env : environment B) old level rho d g,
    guided_lexical_step (Guided_goal B ctx env old level rho (RF.GImplies d g))
      (Guided_goal B
        ({| RF.closure_binders := B; RF.closure_clause := d;
            RF.closure_env := env |} :: ctx) env old level rho g)
| Guided_select : forall B C ctx (env : environment B)
    (ce : environment C) old level rho p t d,
    In {| RF.closure_binders := C; RF.closure_clause := d;
          RF.closure_env := ce |} ctx ->
    guided_lexical_step (Guided_goal B ctx env old level rho (RF.GAtom p t))
      (Guided_back C ctx ce old level rho d p (instantiate env t))
| Guided_back_body : forall B ctx (env : environment B) old level rho g p t target,
    instance rho (instantiate env t) = instance rho target ->
    guided_lexical_step
      (Guided_back B ctx env old level rho (RF.DImplies g p t) p target)
      (Guided_goal B ctx env old level rho g)
| Guided_back_and_l : forall B ctx (env : environment B) old level rho a b p target,
    guided_lexical_step (Guided_back B ctx env old level rho (RF.DAnd a b) p target)
      (Guided_back B ctx env old level rho a p target)
| Guided_back_and_r : forall B ctx (env : environment B) old level rho a b p target,
    guided_lexical_step (Guided_back B ctx env old level rho (RF.DAnd a b) p target)
      (Guided_back B ctx env old level rho b p target)
| Guided_back_forall : forall B ctx (env : environment B) old level rho rho'
    (d : RF.clause (option B)) p target,
    scoped_instance rho' -> same_below old rho rho' ->
    guided_lexical_step (Guided_back B ctx env old level rho (RF.DForall d) p target)
      (Guided_back _ ctx (extend_environment (LVar (old, level)) env)
        (S old) level rho' d p target)
| Guided_rule_query : forall B ctx (env : environment B) old level rho pi
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k alpha vs a' d' matching,
    symbolic_canonical_shape old alpha ->
    symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    scoped_instance pi -> guided_absorbs pi alpha ->
    guided_lexical_step
      (Guided_goal B ctx env old level rho (RF.GRule q n a d k))
      (Guided_goal B ctx env (old + n) level pi q)
| Guided_rule_continue : forall B ctx (env : environment B) old level rho beta
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k alpha vs a' d' matching m mu,
    symbolic_canonical_shape old alpha ->
    symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    old + n <= m -> symbolic_canonical_shape m mu ->
    SI.symbolic_factor old mu alpha mu ->
    guided_fresh_frame old n level mu ->
    scoped_instance beta -> same_below old rho beta ->
    guided_lexical_step
      (Guided_goal B ctx env old level rho (RF.GRule q n a d k))
      (Guided_goal B
        ({| RF.closure_binders := B;
            RF.closure_clause := SG.symbolic_derived mu
              (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
            RF.closure_env := env |} :: ctx) env m level beta k).

(** Семейство не задаётся поиском: это произвольный предикат над
    типизированными позициями. Его замкнутость задаётся отдельно. *)
Definition guided_family := guided_position -> Prop.

(** Корневая принадлежность формулируется отдельно от замкнутости. *)
Definition guided_family_root (A : guided_family) B ctx
    (env : environment B) old level rho (g : RF.goal B) : Prop :=
  A (Guided_goal B ctx env old level rho g).

(** Замкнутость не требует существования результата ни одной операции. *)
Definition guided_family_closed (A : guided_family) : Prop :=
  forall parent child, A parent -> guided_lexical_step parent child -> A child.

(** Локальный контракт требуется только в позициях данного семейства, а не
    для всех независимо достижимых формул и произвольных комбинаций контекста. *)
Definition guided_family_invariant (A : guided_family) : Prop :=
  forall B ctx (env : environment B) old level rho q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)) k,
  A (Guided_goal B ctx env old level rho (RF.GRule q n a d k)) ->
  guided_local_rule q n a d k ctx env old level rho.

(** Наименьшее замкнутое семейство синтаксических потомков заданного корня. *)
Inductive guided_lexical_reachable (root : guided_position) :
    guided_position -> Prop :=
| Guided_reachable_root : guided_lexical_reachable root root
| Guided_reachable_step : forall parent child,
    guided_lexical_reachable root parent -> guided_lexical_step parent child ->
    guided_lexical_reachable root child.

(** Корневая позиция принадлежит наименьшему семейству. *)
Lemma guided_lexical_reachable_root : forall root,
  guided_lexical_reachable root root.
Proof. intros; constructor. Qed.

(** Наименьшее семейство замкнуто без предположений о поиске. *)
Lemma guided_lexical_reachable_closed : forall root,
  guided_family_closed (guided_lexical_reachable root).
Proof. unfold guided_family_closed; intros; eapply Guided_reachable_step; eauto. Qed.

(** Всякое замкнутое семейство с данным корнем содержит все его чисто
    символические лексические позиции. *)
Lemma guided_lexical_reachable_minimal : forall A root,
  A root -> guided_family_closed A ->
  forall p, guided_lexical_reachable root p -> A p.
Proof.
  intros A root Root Closed p Reach. induction Reach; eauto.
Qed.

(** * Лексические позиции с фиксированным каноническим входом

    В отличие от неиндексированного [guided_family], один и тот же узел при
    разных входных подстановках является разными позициями. Это существенно
    для свежей переменной: её значение в целевой оценке не превращается
    автоматически в связывание входного хранилища. Переходы двух семейств
    также различаются; из одного лишь сравнения определений не следует
    заявлять общую импликацию между их инвариантами. *)

(** Типизированная позиция хранит отдельно канонический вход и цель.
    Обратный фокус хранит уже инстанцированный в окружении вызывающего
    атома runtime-терм; повторное инстанцирование не выполняется. *)
Inductive guided_indexed_position : Type :=
| Guided_indexed_goal : forall B, RF.context -> environment B -> nat -> nat ->
    (variable -> runtime_term) -> (variable -> runtime_term) ->
    RF.goal B -> guided_indexed_position
| Guided_indexed_back : forall B, RF.context -> environment B -> nat -> nat ->
    (variable -> runtime_term) -> (variable -> runtime_term) ->
    RF.clause B -> nat -> runtime_term -> guided_indexed_position.

(** Локальный контракт при фиксированном входе [alpha] и фиксированной
    целевой оценке [rho]. Квантор по [alpha] здесь отсутствует, но по
    результатам подготовки и исходным выводам он сохраняется. Один выбор
    [pi] и [delta] даёт и принадлежность позиции запроса [selected],
    и вывод меньшего ранга. Этот же выбор должен обслужить все [mu] и
    [gamma], удовлетворяющие условиям продолжения; их существование здесь
    не предполагается. При переходе к запросу входом остаётся [alpha],
    тогда как новой целью становится [pi]. *)
Definition guided_indexed_local_rule_for (selected : guided_indexed_position -> Prop)
    {B} (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) (ctx : RF.context) (env : environment B)
    old level (alpha rho : variable -> runtime_term) : Prop :=
  RF.context_wf old level ctx -> environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  symbolic_canonical_shape old alpha ->
  forall vs a' d' matching,
  symbolic_prepare old level alpha env q n a d =
    Some (vs, a', d', matching) ->
  forall bound hq hk rq rk,
  old <= bound -> scoped_instance rho -> guided_absorbs rho alpha ->
  ranked_uniform hq rq bound level
    (marked_solution_context rho (marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal q)) ->
  let law := {| marked_binders := B;
    marked_body := marked_law n (marked_translate_goal a)
      (marked_translate_clause d); marked_env := env |} in
  ranked_uniform hk rk bound level
    (marked_solution_context rho (law :: marked_translate_context ctx)) B
    (solution_environment rho env)
    (marked_solution_goal rho (marked_translate_goal k)) ->
  exists pi delta bpi hpi rpi,
    scoped_instance pi /\ scoped_instance delta /\
    old + n <= bpi /\ rpi < S (Nat.max rq rk) /\
    guided_absorbs pi alpha /\
    SI.symbolic_factor (old + n) rho pi delta /\
    ranked_uniform hpi rpi bpi level
      (marked_solution_context pi (marked_translate_context ctx)) B
      (solution_environment pi env)
      (marked_solution_goal pi (marked_translate_goal q)) /\
    selected (Guided_indexed_goal B ctx env (old + n) level alpha pi q) /\
    forall m mu p gamma bmu hmu rmu,
    old + n <= m -> symbolic_canonical_shape m mu ->
    SI.symbolic_factor old mu alpha mu ->
    old + n <= p -> scoped_instance gamma ->
    SI.symbolic_factor p pi mu gamma ->
    guided_absorbs gamma mu -> guided_fresh_frame old n level mu ->
    ranked_uniform hmu rmu bmu level
      (marked_solution_context mu (marked_translate_context ctx)) B
      (solution_environment mu env)
      (marked_solution_goal mu (marked_translate_goal q)) ->
    let beta := fun x => instance delta (gamma x) in
    let derived := {| marked_binders := B;
      marked_body := marked_translate_clause
        (SG.symbolic_derived mu (fun x => StoreImpl.lookup x matching)
          env q a' d' vs ctx); marked_env := env |} in
    exists bound' hd rd,
      bound <= bound' /\ m <= bound' /\ rd < S (Nat.max rq rk) /\
      ranked_uniform hd rd bound' level
        (marked_solution_context beta
          (derived :: marked_solution_context mu (marked_translate_context ctx))) B
        (solution_environment beta (solution_environment mu env))
        (marked_solution_goal beta
          (marked_solution_goal mu (marked_translate_goal k))).

(** Эта версия локального контракта не проверяет принадлежность позиции
    выбранного запроса. Если семейство полностью замкнуто, принадлежность
    можно затем вывести из соответствующего индексированного ребра. *)
Definition guided_indexed_local_rule {B} :=
  @guided_indexed_local_rule_for (fun _ => True) B.

(** Чистое символическое уточнение без упоминания хранилищ или исполнения:
    выходная каноническая подстановка продолжает вход, а одна scoped-оценка
    факторизует целевую на всех старых уровнях и поглощает выход. *)
Definition guided_indexed_refinement old new alpha rho mu sigma : Prop :=
  old <= new /\ symbolic_canonical_shape new mu /\
  SI.symbolic_factor old mu alpha mu /\ scoped_instance sigma /\
  SI.symbolic_factor old rho mu sigma /\ guided_absorbs sigma mu.

(** Переходы семейства используют только синтаксис и чистые выводы.
    Обновление входа разрешено только после левой части конъюнкции,
    унификации головы или символического продолжения правила. *)
Inductive guided_indexed_step :
    guided_indexed_position -> guided_indexed_position -> Prop :=
| GI_and_l : forall B ctx (env : environment B) old l alpha rho a b,
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GAnd a b))
      (Guided_indexed_goal B ctx env old l alpha rho a)
| GI_and_r : forall B ctx (env : environment B) old m l alpha rho mu sigma a b
    bound,
    guided_indexed_refinement old m alpha rho mu sigma ->
    uniform bound l
      (solution_context mu (RuleSearchBridge.translate_context ctx)) B
      (solution_environment mu env)
      (solution_goal mu (RuleTranslation.translate_goal a)) ->
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GAnd a b))
      (Guided_indexed_goal B ctx env m l mu sigma b)
| GI_or_l : forall B ctx (env : environment B) old l alpha rho a b,
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GOr a b))
      (Guided_indexed_goal B ctx env old l alpha rho a)
| GI_or_r : forall B ctx (env : environment B) old l alpha rho a b,
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GOr a b))
      (Guided_indexed_goal B ctx env old l alpha rho b)
| GI_exists : forall B ctx (env : environment B) old l alpha rho rho'
    (g : RF.goal (option B)),
    scoped_instance rho' -> same_below old rho rho' ->
    (forall x, x <> (old, l) -> rho' x = rho x) ->
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GExists g))
      (Guided_indexed_goal _ ctx (extend_environment (LVar (old, l)) env)
        (S old) l alpha rho' g)
| GI_forall : forall B ctx (env : environment B) old l alpha rho
    (g : RF.goal (option B)),
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GForall g))
      (Guided_indexed_goal _ ctx (extend_environment (EVar (old, S l)) env)
        (S old) (S l) alpha rho g)
| GI_implies : forall B ctx (env : environment B) old l alpha rho d g,
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GImplies d g))
      (Guided_indexed_goal B
        ({| RF.closure_binders := B; RF.closure_clause := d;
            RF.closure_env := env |} :: ctx) env old l alpha rho g)
| GI_select : forall B C ctx (env : environment B) (ce : environment C)
    old l alpha rho p t d,
    In {| RF.closure_binders := C; RF.closure_clause := d;
          RF.closure_env := ce |} ctx ->
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GAtom p t))
      (Guided_indexed_back C ctx ce old l alpha rho d p (instantiate env t))
| GI_back_body : forall B ctx (env : environment B) old m l alpha rho mu sigma
    g p head target,
    instance rho (instantiate env head) = instance rho target ->
    symbolic_pair_mgu old m alpha (instantiate env head) target mu ->
    scoped_instance sigma -> SI.symbolic_factor old rho mu sigma ->
    guided_absorbs sigma mu ->
    guided_indexed_step
      (Guided_indexed_back B ctx env old l alpha rho
        (RF.DImplies g p head) p target)
      (Guided_indexed_goal B ctx env m l mu sigma g)
| GI_back_and_l : forall B ctx (env : environment B) old l alpha rho a b p t,
    guided_indexed_step
      (Guided_indexed_back B ctx env old l alpha rho (RF.DAnd a b) p t)
      (Guided_indexed_back B ctx env old l alpha rho a p t)
| GI_back_and_r : forall B ctx (env : environment B) old l alpha rho a b p t,
    guided_indexed_step
      (Guided_indexed_back B ctx env old l alpha rho (RF.DAnd a b) p t)
      (Guided_indexed_back B ctx env old l alpha rho b p t)
| GI_back_forall : forall B ctx (env : environment B) old l alpha rho rho'
    (d : RF.clause (option B)) p t,
    scoped_instance rho' -> same_below old rho rho' ->
    (forall x, x <> (old, l) -> rho' x = rho x) ->
    guided_indexed_step
      (Guided_indexed_back B ctx env old l alpha rho (RF.DForall d) p t)
      (Guided_indexed_back _ ctx (extend_environment (LVar (old, l)) env)
        (S old) l alpha rho' d p t)
| GI_rule_query : forall B ctx (env : environment B) old l alpha rho pi delta
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k vs a' d' matching bound,
    symbolic_canonical_shape old alpha ->
    symbolic_prepare old l alpha env q n a d =
      Some (vs, a', d', matching) ->
    scoped_instance pi -> scoped_instance delta -> guided_absorbs pi alpha ->
    SI.symbolic_factor (old + n) rho pi delta ->
    uniform bound l
      (solution_context pi (RuleSearchBridge.translate_context ctx)) B
      (solution_environment pi env)
      (solution_goal pi (RuleTranslation.translate_goal q)) ->
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GRule q n a d k))
      (Guided_indexed_goal B ctx env (old + n) l alpha pi q)
| GI_rule_continue : forall B ctx (env : environment B) old l alpha rho pi
    delta gamma
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k vs a' d' matching m mu bound bpi,
    symbolic_canonical_shape old alpha ->
    symbolic_prepare old l alpha env q n a d =
      Some (vs, a', d', matching) ->
    scoped_instance pi -> scoped_instance delta -> scoped_instance gamma ->
    guided_absorbs pi alpha ->
    SI.symbolic_factor (old + n) rho pi delta ->
    SI.symbolic_factor (old + n) pi mu gamma ->
    guided_absorbs gamma mu ->
    uniform bpi l
      (solution_context pi (RuleSearchBridge.translate_context ctx)) B
      (solution_environment pi env)
      (solution_goal pi (RuleTranslation.translate_goal q)) ->
    old + n <= m ->
    guided_indexed_refinement old m alpha rho mu
      (fun x => instance delta (gamma x)) ->
    guided_fresh_frame old n l mu ->
    uniform bound l
      (solution_context mu (RuleSearchBridge.translate_context ctx)) B
      (solution_environment mu env)
      (solution_goal mu (RuleTranslation.translate_goal q)) ->
    guided_indexed_step
      (Guided_indexed_goal B ctx env old l alpha rho (RF.GRule q n a d k))
      (Guided_indexed_goal B
        ({| RF.closure_binders := B;
            RF.closure_clause := SG.symbolic_derived mu
              (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
            RF.closure_env := env |} :: ctx) env m l mu
        (fun x => instance delta (gamma x)) k).

(** Произвольный предикат над позициями, индексированными входом и целью;
    корневая принадлежность, замкнутость и инвариант задаются отдельно. *)
Definition guided_indexed_family := guided_indexed_position -> Prop.

(** Корень задаётся отдельно от остальных переходов. *)
Definition guided_indexed_root (A : guided_indexed_family) B ctx
    (env : environment B) old level alpha rho (g : RF.goal B) : Prop :=
  A (Guided_indexed_goal B ctx env old level alpha rho g).

(** Замкнутость не постулирует существование какого-либо результата поиска. *)
Definition guided_indexed_closed (A : guided_indexed_family) : Prop :=
  forall parent child, A parent -> guided_indexed_step parent child -> A child.

(** Контракт проверяется при каноническом входе именно данной позиции. *)
Definition guided_indexed_invariant (A : guided_indexed_family) : Prop :=
  forall B ctx (env : environment B) old level alpha rho q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)) k,
  A (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
  guided_indexed_local_rule q n a d k ctx env old level alpha rho.

(** Среди индексированных рёбер из [GRule] приход в тот же контекст
    отличает запрос от продолжения: продолжение добавляет производную. *)
Definition guided_indexed_query_edge
    (parent child : guided_indexed_position) : Prop :=
  match parent, child with
  | Guided_indexed_goal _ ctx _ _ _ _ _ (RF.GRule _ _ _ _ _),
    Guided_indexed_goal _ ctx' _ _ _ _ _ _ => ctx = ctx'
  | _, _ => False
  end.

(** Лексический стек действительно вырастает при добавлении производной. *)
Lemma guided_indexed_context_push_neq :
    forall (c : RF.closure) ctx, ctx <> c :: ctx.
Proof.
  intros c ctx E. apply (f_equal (@length RF.closure)) in E. simpl in E. lia.
Qed.

(** Семейство замкнуто по всем рёбрам, кроме произвольного выбора [pi]
    для запроса [rule]. Локальный контракт предъявляет принадлежащую
    семейству позицию для своей конкретной направляющей оценки. *)
Record guided_indexed_protocol (A : guided_indexed_family) : Prop := {
  guided_indexed_follow : forall parent child, A parent ->
    guided_indexed_step parent child ->
    ~ guided_indexed_query_edge parent child -> A child;
  guided_indexed_choose :
    forall B ctx (env : environment B) old level alpha rho q n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)) k,
    A (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    guided_indexed_local_rule_for A q n a d k ctx env old level alpha rho
}.

(** Прежние условия полного замыкания остаются достаточными: выбранный
    чистый вывод запроса образует одно из разрешённых рёбер. *)
Lemma guided_indexed_protocol_from_closed :
    forall A, guided_indexed_closed A -> guided_indexed_invariant A ->
    guided_indexed_protocol A.
Proof.
  intros A Closed Invariant. constructor.
  - intros parent child Parent Step _. exact (Closed _ _ Parent Step).
  - intros B ctx env old level alpha rho q n a d k Parent.
    unfold guided_indexed_local_rule_for.
    intros Ctx Env Goal Canon vs a' d' matching Prepare bound hq hk rq rk
      Bound Scoped Abs Query Cont.
    destruct (Invariant B ctx env old level alpha rho q n a d k Parent
      Ctx Env Goal Canon vs a' d' matching Prepare bound hq hk rq rk
      Bound Scoped Abs Query Cont) as
      (pi & delta & bpi & hpi & rpi & Pi & Delta & Bpi & Rpi & PiAbs &
       Factor & PiQuery & _ & Continue).
    exists pi, delta, bpi, hpi, rpi. split; [exact Pi|].
    split; [exact Delta|]. split; [exact Bpi|]. split; [exact Rpi|].
    split; [exact PiAbs|]. split; [exact Factor|]. split; [exact PiQuery|].
    split; [|exact Continue].
    eapply Closed; [exact Parent|]. eapply GI_rule_query; eauto.
    pose proof ((proj1 ranked_uniform_erase) _ _ _ _ _ _ _ _ PiQuery) as U.
    rewrite erase_solution_context, erase_marked_translate_context,
      (proj1 erase_marked_solution), (proj1 erase_marked_translate) in U.
    exact ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U).
Qed.

(** * Перестановка контекста в символическом протоколе

    Перенос относится к чистым выводам и индексированным переходам.
    Он не сравнивает трассы или порядок перечисления ответов. *)

(** Выбранное замыкание остаётся доступным после перестановки в обычном
    равномерном выводе; окружение и формула не меняются. *)
Local Lemma guided_uniform_context_permutation :
  forall n l ctx ctx' B (env : environment B) g,
  Permutation ctx ctx' ->
  uniform n l ctx B env g -> uniform n l ctx' B env g.
Proof.
  intros n l ctx ctx' B env g Perm U.
  eapply (proj1 lifting_uniform_pointwise_mutual); [exact U| |reflexivity].
  split; intros [C d ce] Member; eexists; split;
    [eapply Permutation_in; [exact Perm|exact Member]|constructor; reflexivity|
     eapply Permutation_in; [apply Permutation_sym; exact Perm|exact Member]|
     constructor; reflexivity].
Qed.

(** Тот же перенос в помеченном выводе сохраняет и высоту, и ранг. *)
Local Lemma guided_ranked_context_permutation :
  forall h r n l ctx ctx' B (env : environment B) g,
  Permutation ctx ctx' ->
  ranked_uniform h r n l ctx B env g -> ranked_uniform h r n l ctx' B env g.
Proof.
  intros h r n l ctx ctx' B env g Perm U.
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact U| |reflexivity].
  split; intros [C d ce] Member; eexists; split;
    [eapply Permutation_in; [exact Perm|exact Member]|constructor; reflexivity|
     eapply Permutation_in; [apply Permutation_sym; exact Perm|exact Member]|
     constructor; reflexivity].
Qed.

(** Контекст индексированной позиции, без остальных полей. *)
Local Definition guided_indexed_context (p : guided_indexed_position) :=
  match p with
  | Guided_indexed_goal _ ctx _ _ _ _ _ _
  | Guided_indexed_back _ ctx _ _ _ _ _ _ _ _ => ctx
  end.

(** Замена контекста сохраняет все остальные поля, включая обе оценки. *)
Local Definition guided_indexed_with_context
    (p : guided_indexed_position) (ctx' : RF.context) :=
  match p with
  | Guided_indexed_goal B _ env old l alpha rho g =>
      Guided_indexed_goal B ctx' env old l alpha rho g
  | Guided_indexed_back B _ env old l alpha rho d pred t =>
      Guided_indexed_back B ctx' env old l alpha rho d pred t
  end.

(** В переставленном контексте воспроизводится каждое ненаправляющее
    ребро. При добавлении кадра в обеих позициях добавляется буквально
    одно и то же замыкание, в том числе для производной [rule]. *)
Local Lemma guided_indexed_follow_permutation :
  forall parent child, guided_indexed_step parent child ->
  ~ guided_indexed_query_edge parent child ->
  forall ctx', Permutation (guided_indexed_context parent) ctx' ->
  exists child_ctx',
    Permutation (guided_indexed_context child) child_ctx' /\
    guided_indexed_step (guided_indexed_with_context parent ctx')
      (guided_indexed_with_context child child_ctx') /\
    ~ guided_indexed_query_edge (guided_indexed_with_context parent ctx')
      (guided_indexed_with_context child child_ctx').
Proof.
  intros parent child Step. destruct Step; intros NotQuery ctx' Perm;
    cbn [guided_indexed_context guided_indexed_with_context
      guided_indexed_query_edge] in *;
    try solve [contradiction];
    try solve [exists ctx'; split; [exact Perm|]; split;
      [now constructor|tauto]].
  - exists ctx'. split; [exact Perm|]. split; [|tauto].
    eapply GI_and_r; [eassumption|].
    eapply guided_uniform_context_permutation; [|eassumption].
    now apply Permutation_map, Permutation_map.
  - eexists. split; [apply perm_skip; exact Perm|].
    split; [apply GI_implies|tauto].
  - exists ctx'. split; [exact Perm|]. split; [|tauto].
    apply GI_select. eapply Permutation_in; eassumption.
  - eexists. split; [apply perm_skip; exact Perm|].
    rewrite (SG.symbolic_derived_context_permutation _ _ _ _ _ _ _ _ _ _ Perm).
    split; [|apply guided_indexed_context_push_neq].
    assert (Transport : forall theta b,
      uniform b l (solution_context theta (RuleSearchBridge.translate_context ctx))
        B (solution_environment theta env)
        (solution_goal theta (RuleTranslation.translate_goal q)) ->
      uniform b l (solution_context theta (RuleSearchBridge.translate_context ctx'))
        B (solution_environment theta env)
        (solution_goal theta (RuleTranslation.translate_goal q))).
    { intros theta b U. eapply guided_uniform_context_permutation; [|exact U].
      now apply Permutation_map, Permutation_map. }
    exact (GI_rule_continue B ctx' env old l alpha rho pi delta gamma
      q n a d k vs a' d' matching m mu bound bpi H H0 H1 H2 H3 H4 H5 H6 H7
      (Transport pi bpi H8) H9 H10 H11 (Transport mu bound H12)).
Qed.

(** Символическое семейство, проверяемое в перестановке контекста позиции.
    Это перестановка только в свидетельстве принадлежности семейству;
    исходная позиция подаётся в интерфейс полноты без изменений. *)
Definition guided_indexed_permuted (A : guided_indexed_family)
    (p : guided_indexed_position) : Prop :=
  exists ctx', Permutation (guided_indexed_context p) ctx' /\
    A (guided_indexed_with_context p ctx').

(** Полный направляемый протокол переносится на фактический порядок клауз.
    В частности, на выбранном ребре [rule] та же оценка остаётся
    направляющей, а контракт продолжения сохраняет реальную производную. *)
Theorem guided_indexed_protocol_permuted :
  forall A, guided_indexed_protocol A ->
  guided_indexed_protocol (guided_indexed_permuted A).
Proof.
  intros A [Follow Choose]. constructor.
  - intros parent child [ctx' [Perm Parent]] Step NotQuery.
    destruct (guided_indexed_follow_permutation _ _ Step NotQuery ctx' Perm)
      as (child_ctx' & ChildPerm & Step' & NotQuery').
    exists child_ctx'. split; [exact ChildPerm|].
    eapply Follow; eassumption.
  - intros B ctx env old l alpha rho q n a d k [ctx' [Perm Parent]].
    cbn [guided_indexed_context guided_indexed_with_context] in Perm, Parent.
    unfold guided_indexed_local_rule_for in *.
    intros Ctx Env Goal Canon vs a' d' matching Prep bound hq hk rq rk
      Bound Scope Abs Query Cont.
    assert (Ctx' : RF.context_wf old l ctx').
    { eapply Permutation_Forall; eassumption. }
    assert (RankedPerm : forall theta,
      Permutation (marked_solution_context theta (marked_translate_context ctx))
        (marked_solution_context theta (marked_translate_context ctx'))).
    { intro theta. now apply Permutation_map, Permutation_map. }
    assert (Query' : ranked_uniform hq rq bound l
      (marked_solution_context rho (marked_translate_context ctx')) B
      (solution_environment rho env)
      (marked_solution_goal rho (marked_translate_goal q))).
    { eapply guided_ranked_context_permutation; [apply RankedPerm|exact Query]. }
    assert (Cont' : let law := {| marked_binders := B;
        marked_body := marked_law n (marked_translate_goal a)
          (marked_translate_clause d); marked_env := env |} in
      ranked_uniform hk rk bound l
        (marked_solution_context rho (law :: marked_translate_context ctx')) B
        (solution_environment rho env)
        (marked_solution_goal rho (marked_translate_goal k))).
    { cbn zeta. eapply guided_ranked_context_permutation; [|exact Cont].
      apply Permutation_map, perm_skip. now apply Permutation_map. }
    destruct (Choose B ctx' env old l alpha rho q n a d k Parent Ctx'
      Env Goal Canon vs a' d' matching Prep bound hq hk rq rk Bound Scope
      Abs Query' Cont') as
      (pi & delta & bp & hp & rp & Pi & Delta & BP & RP & PiAbs &
        Factor & PiQuery & Selected & Continue).
    exists pi, delta, bp, hp, rp.
    split; [exact Pi|]. split; [exact Delta|]. split; [exact BP|].
    split; [exact RP|]. split; [exact PiAbs|]. split; [exact Factor|].
    split.
    { eapply guided_ranked_context_permutation; [|exact PiQuery].
      apply Permutation_sym, RankedPerm. }
    split; [now exists ctx'|].
    intros m mu p gamma bmu hmu rmu M MuCanon MuFactor P Gamma GammaFactor
      GammaAbs Fresh MuQuery.
    assert (MuQuery' : ranked_uniform hmu rmu bmu l
      (marked_solution_context mu (marked_translate_context ctx')) B
      (solution_environment mu env)
      (marked_solution_goal mu (marked_translate_goal q))).
    { eapply guided_ranked_context_permutation; [apply RankedPerm|exact MuQuery]. }
    destruct (Continue m mu p gamma bmu hmu rmu M MuCanon MuFactor P
      Gamma GammaFactor GammaAbs Fresh MuQuery') as (bc & hc & rc & Bc & Mc &
        Rank & Ranked).
    exists bc, hc, rc. split; [exact Bc|]. split; [exact Mc|].
    split; [exact Rank|].
    rewrite (SG.symbolic_derived_context_permutation _ _ _ _ _ _ _ _ _ _ Perm).
    eapply guided_ranked_context_permutation; [|exact Ranked].
    apply Permutation_map, perm_skip, Permutation_sym, RankedPerm.
Qed.
