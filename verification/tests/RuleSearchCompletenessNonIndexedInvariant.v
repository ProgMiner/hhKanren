From Stdlib Require Import List Arith Lia Sorting.Permutation.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureSolution
   Pure.Uniform.PureUniform Pure.Uniform.PureUniformTransport
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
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

Require Import Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Import Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

(** * Направляющий контракт без индекса входа

    Лексическая позиция хранит целевую оценку, но не канонический вход.
    Локальный контракт квантифицирует по входу отдельно; сравнение
    не устанавливает импликацию между двумя инвариантами. *)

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
    let beta := fun x => subst_logical delta (gamma x) in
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
      (Guided_back C ctx ce old level rho d p (apply_bound_env env t))
| Guided_back_body : forall B ctx (env : environment B) old level rho g p t target,
    subst_logical rho (apply_bound_env env t) = subst_logical rho target ->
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
