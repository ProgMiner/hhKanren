From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch.
Require Rule.MatchingSyntax.RuleMatchingSyntaxFormulas.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module MF := RuleMatchingSyntaxFormulas.
Module M := Matching.

Require Import Rule.Search.Invariants.RuleSearchInvariantsSupport Rule.Search.Invariants.RuleSearchInvariants.
(** ** Контрпример к прежней формулировке обязательства

    Прежняя формулировка [legacy_rule_continuation_wf] не ограничивала
    ни [rr_match_store], ни [rr_fresh]. Ниже вычислением показано, что
    обязательство с такой предпосылкой ложно: при границе [1], пустом
    хранилище состояния и связи [(0,0) ↦ LVar (100,0)] в хранилище
    образов производная программная формула содержит имя [100] и не является
    корректной на границе [1].

    Этот раздел документирует дефект старой архитектуры; он ничего не
    предполагает о звуковости или полноте поиска. *)

(** Дословная копия прежнего определения корректности продолжения. *)
Definition legacy_rule_continuation_wf (bound : nat)
    (k : rule_continuation) : Prop :=
  RF.context_wf bound (rr_level k) (rr_context k) /\
  @PureFormulas.environment_wf _ bound (rr_level k) (rr_env k) /\
  RF.goal_wf bound (rr_level k) (rr_query k) /\
  RF.goal_wf bound (rr_level k) (rr_open_premise k) /\
  RF.clause_wf bound (rr_level k) (rr_open_conclusion k) /\
  RF.goal_wf bound (rr_level k) (rr_continuation k).

(** Дословная копия прежнего обязательства. *)
Definition legacy_derive_clause_wf_obligation : Prop :=
  forall (k : rule_continuation) (s : state)
    (S : store_normalizes (store s)),
    state_wf s -> legacy_rule_continuation_wf (next_id s) k ->
    RF.clause_wf (next_id s) (rr_level k)
      (RD.derive_ctx s S (rr_env k) (rr_query k)
        (rr_open_premise k) (rr_open_conclusion k)
        (rr_fresh k) (rr_match_store k) (rr_context k)).

(** Состояние контрпримера: счётчик [1] и пустое хранилище. *)
Definition legacy_state : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Состояние контрпримера корректно: хранилище пусто. *)
Lemma legacy_state_wf : state_wf legacy_state.
Proof.
  unfold state_wf, fresh_state, store_below, store_normalizes, scoped_store,
    legacy_state. simpl.
  split.
  - intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate.
  - split;
    intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate.
Qed.

(** Продолжение контрпримера: пустой контекст, [GTrue] в качестве
    запроса, посылки и продолжения, заключение [DAtom 0 (LVar (0,0))],
    пустой список свежих имён и хранилище образов
    [(0,0) ↦ LVar (100,0)]. *)
Definition legacy_continuation : rule_continuation :=
  {| rr_context := [];
     rr_binders := Empty_set;
     rr_env := closed_environment;
     rr_level := 0;
     rr_query := RF.GTrue;
     rr_open_premise := RF.GTrue;
     rr_open_conclusion := RF.DAtom 0 (LVar (0, 0));
     rr_fresh := [];
     rr_match_store := StoreImpl.set (0, 0) (LVar (100, 0)) StoreImpl.empty;
     rr_continuation := RF.GTrue |}.

(** Продолжение контрпримера удовлетворяет прежнему инварианту: все
    проверяемые компоненты корректны на границе [1] и уровне [0]. *)
Lemma legacy_continuation_wf :
  legacy_rule_continuation_wf 1 legacy_continuation.
Proof.
  unfold legacy_rule_continuation_wf, legacy_continuation. simpl.
  split.
  - constructor.
  - split.
    + intros x. destruct x.
    + split; [exact I|]. split; [exact I|]. split.
      * simpl. split; lia.
      * exact I.
Qed.

(** Пустое хранилище нормализуемо: у него нет ни одной видимой связи. *)
Lemma legacy_empty_store_normalizes : store_normalizes StoreImpl.empty.
Proof.
  intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate.
Qed.

(** Нормальная форма свободной логической переменной в пустом хранилище —
    сама переменная. *)
Lemma legacy_normal_form_free : forall (S : store_normalizes StoreImpl.empty)
    x,
  normal_form StoreImpl.empty S (LVar x) = LVar x.
Proof.
  intros S x.
  apply (proj1 (normal_iff_normal_form StoreImpl.empty S (LVar x) (LVar x))).
  apply Normal_variable. apply Walk_free.
  rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** Вычисление производной программной формулы контрпримера: [derive_ctx] даёт
    [DAtom 0 (LVar (100,0))]. Выводятся все шаги [derive]: пустой
    список встречающихся в запросе логических имён, пустое
    обобщение, пустой остаток, подстановка [sigma] на заключении и
    нормализация в пустом хранилище. *)
Lemma legacy_derive_value :
  forall S : store_normalizes (store legacy_state),
  RD.derive_ctx legacy_state S closed_environment RF.GTrue RF.GTrue
    (RF.DAtom 0 (LVar (0, 0))) []
    (StoreImpl.set (0, 0) (LVar (100, 0)) StoreImpl.empty) [] =
  RF.DAtom 0 (LVar (100, 0)).
Proof.
  intros S. unfold RD.derive_ctx, RD.derive, store_lookup_instance.
  unfold RD.context_free_support, Utils.list_minus, RD.close_many,
    RP.norm_clause.
   cbn [RD.goal_free_norm RD.clause_free_norm RuleSupport.term_support_by
     RuleSupport.goal_support_by RuleSupport.clause_support_by
     MF.sigma_subst_clause MF.sigma_subst_goal
     RuleInstantiation.sigma_subst_clause RuleInstantiation.sigma_subst_goal
     Terms.solution_term
    Terms.solution_term Terms.lift_runtime Terms.term_fold].
  rewrite StoreImpl.lookup_set_eq.
   cbn [Terms.solution_term Terms.lift_runtime].
  rewrite !legacy_normal_form_free.
  cbn [Terms.lift_runtime].
  vm_compute.
  f_equal.
  rewrite legacy_normal_form_free.
  cbn [Terms.lift_runtime].
  reflexivity.
Qed.

(** Прежнее обязательство ложно. *)
Theorem legacy_derive_clause_wf_obligation_false :
  ~ legacy_derive_clause_wf_obligation.
Proof.
  intro H.
  pose proof (H legacy_continuation legacy_state legacy_empty_store_normalizes
    legacy_state_wf legacy_continuation_wf) as Wf.
  rewrite legacy_derive_value in Wf.
  simpl in Wf.
  lia.
Qed.


(** Согласованность усиления: конкретная конфигурация, опровергающая
    прежний контракт ([legacy_continuation]), не удовлетворяет новому
    инварианту — её хранилище образов содержит [LVar (100,0)] при границе
    [1]. Тем самым усиление не просто возвращает старый контракт, а
    действительно исключает дефектные состояния. *)
Lemma legacy_continuation_not_rule_continuation_wf :
  ~ rule_continuation_wf 1 legacy_continuation.
Proof.
  intro H.
  destruct H as [_ [_ [_ [_ [_ [_ [_ MW]]]]]]].
  unfold match_store_wf in MW.
  pose proof (MW (0, 0) (LVar (100, 0))
    (StoreImpl.lookup_set_eq (0, 0) (LVar (100, 0)) StoreImpl.empty))
    as Wf.
  unfold runtime_term_wf, ids_below in Wf.
  destruct Wf as [B _].
  assert (100 < 1) as Bad by (apply B; simpl; auto).
  lia.
Qed.
