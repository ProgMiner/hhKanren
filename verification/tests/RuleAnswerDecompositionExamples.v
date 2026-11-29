From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionWalk
  Rule.RuleFormulas Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace.

Module RF := RuleFormulas.
Module RS := RuleSearch.

Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition.
Require Import tests.SubstitutionWalkSelfLoop.
(** ** 6. Контрпримеры: без инварианта готовности сборка неверна

    Достаточность [future_ready] доказана выше. Покажем, что её нельзя
    заменить более слабыми условиями.

    Строится застрявший узел [RPrepare] с ненормализуемым (циклическим)
    хранилищем [x ↦ x]: правила подготовки требуют сертификат
    [store_normalizes (store s)], поэтому у такого узла нет НИ ОДНОГО шага.
    Узел не готов ([tree_ready] требует [state_wf], а тот —
    [store_normalizes]), поэтому [future_ready] для него ложна.

    Первый контрпример: передняя ветвь застряла, задняя отвечает.
    Утверждение [emits r out -> emits (RSum l r) out] (без готовности) ложно:
    сумма вообще не может шагнуть, потому что правила суммы требуют шага
    ПЕРЕДНЕЙ ветви.

    Второй контрпример: передняя ветвь отвечает, но лишь после одного
    внутреннего шага, а задняя (передняя после перестановки) застряла.
    Готовности корня передней мало (её корень готов и шагает), а вот
    [future_ready] ложна — и сумма после первого шага зависает. *)

Section Counterexample.

(** Циклическое хранилище [x ↦ x] для [x = (0,0)]. *)
Definition self_store : StoreImpl.t :=
  StoreImpl.set (0, 0) (LVar (0, 0)) StoreImpl.empty.

(** Состояние с циклическим хранилищем. *)
Definition blocked_state : state :=
  {| store := self_store; next_id := 1 |}.

(** Циклическая связь видна поиску. *)
Lemma self_lookup : StoreImpl.lookup (0, 0) self_store = Some (LVar (0, 0)).
Proof. apply StoreImpl.lookup_set_eq. Qed.

(** Петля на себе не имеет конечной нормальной формы: любая нормализация
    начинается с [walk], а [walk_self_loop_no_result] запрещает её. *)
Lemma self_no_normal : ~ normalizes self_store (LVar (0, 0)).
Proof.
  intros [u N]. remember (LVar (0, 0)) as t eqn:E. revert E.
  induction N as [t y W|t y W|t c W|t a b a' b' W Na IHa Nb IHb];
    intros E; inversion E; subst;
    match goal with W0 : walk _ (LVar _) _ |- _ =>
      exact (walk_self_loop_no_result self_store (0, 0) self_lookup _ W0)
    end.
Qed.

(** Поэтому хранилище не нормализуется. *)
Lemma self_not_normalizes : ~ store_normalizes self_store.
Proof.
  intros H. apply self_no_normal.
  exact (H (0, 0) (LVar (0, 0)) self_lookup).
Qed.

(** Застрявший узел подготовки правила с циклическим хранилищем. *)
Definition blocked_tree : RS.search_tree :=
  RS.RPrepare (B := Empty_set) [] closed_environment 0 RF.GTrue 0
    RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue blocked_state.

(** У застрявшего узла нет ни одного шага. *)
Lemma blocked_no_step : forall lab next, ~ RS.step blocked_tree lab next.
Proof.
  intros lab next H. unfold blocked_tree in H. inversion H;
    match goal with S : store_normalizes (store blocked_state) |- _ =>
      exact (self_not_normalizes S) end.
Qed.

(** Узел не готов: готовность требует корректности состояния. *)
Lemma blocked_not_ready : ~ RS.tree_ready blocked_tree.
Proof.
  intros H.
  unfold blocked_tree, RS.tree_ready, RS.prepare_wf, RS.leaf_wf,
    RS.state_wf in H. cbn in H.
  destruct H as [[_ [SN _]] _].
  exact (self_not_normalizes SN).
Qed.

(** Значит, будущая готовность ложна: сам корень уже не готов. *)
Lemma blocked_not_future_ready : ~ RS.future_ready blocked_tree.
Proof.
  intros H. exact (blocked_not_ready (H blocked_tree (RS.Reaches_refl _))).
Qed.

(** От застрявшего узла ответа нет. *)
Lemma blocked_emits_absurd : forall out, ~ emits blocked_tree out.
Proof.
  intros out E.
  destruct (emits_steps_once _ _ E) as [lab [next Stp]].
  exact (blocked_no_step lab next Stp).
Qed.

(** Сумма с застрявшей ПЕРЕДНЕЙ ветвью сама застревает: правила суммы
    требуют шага именно передней ветви. *)
Lemma blocked_front_sum_stuck : forall X lab next,
  ~ RS.step (RS.RSum blocked_tree X) lab next.
Proof.
  intros X lab next H.
  destruct (step_sum_inv blocked_tree X lab next H) as
    [[l' [Sl _]]|[Sl _]].
  - exact (blocked_no_step lab (RS.RRunning l') Sl).
  - exact (blocked_no_step lab RS.RStop Sl).
Qed.

(** Состояние и лист истины для положительной части примеров. *)
Definition witness_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Лист истины в корректном состоянии. *)
Definition witness_true_leaf : RS.search_tree :=
  RS.RLeaf (B := Empty_set) [] closed_environment 0 RF.GTrue witness_state.

(** Лист истины выдаёт ответ. *)
Lemma witness_true_emits : emits witness_true_leaf witness_state.
Proof.
  eapply Emits_answer. apply RS.Step_true.
Qed.

(** Лист истины корректен. *)
Lemma witness_true_ready : RS.tree_ready witness_true_leaf.
Proof.
  unfold witness_true_leaf, RS.tree_ready, RS.leaf_wf, RS.state_wf,
    fresh_state, store_below, store_normalizes, scoped_store,
    witness_state. simpl.
  split.
  - split.
    + intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate.
    + split; intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate.
  - split.
    + constructor.
    + split.
      * intros x. destruct x.
      * simpl. split; exact I.
Qed.

(** Лист истины не делает продолжающих шагов: его единственный шаг
    последний. *)
Lemma witness_true_no_more : forall lab w,
  ~ RS.step witness_true_leaf lab (RS.RRunning w).
Proof.
  intros lab w H. unfold witness_true_leaf in H. inversion H.
Qed.

(** Поэтому любой достижимый из такого узла узел совпадает с исходным:
    продолжающих шагов нет вовсе. *)
Lemma reaches_self_of_no_more : forall t u,
  (forall lab w, ~ RS.step t lab (RS.RRunning w)) ->
  RS.tree_reaches t u -> u = t.
Proof.
  intros t u Hns R. induction R as [v|t0 lab w v Stp R IH].
  - reflexivity.
  - exfalso. exact (Hns lab w Stp).
Qed.

(** Лист истины достигаем только сам. *)
Lemma witness_true_reaches_self : forall u,
  RS.tree_reaches witness_true_leaf u -> u = witness_true_leaf.
Proof.
  intros u R.
  exact (reaches_self_of_no_more witness_true_leaf u witness_true_no_more R).
Qed.

(** Поэтому он обладает будущей готовностью: единственный достижимый узел
    — он сам. *)
Lemma witness_true_future_ready : RS.future_ready witness_true_leaf.
Proof.
  intros u R. rewrite (witness_true_reaches_self u R).
  exact witness_true_ready.
Qed.

(** ПЕРВЫЙ КОНТРПРИМЕР. Задняя ветвь отвечает, но сумма с застрявшей
    передней ветвью не может шагнуть и, значит, не выдаёт ответа. Это
    опровергает наивное утверждение [emits r out -> emits (RSum l r) out]
    (гипотеза [future_ready l] в [emits_sum_back_ready] существенна). *)
Theorem naive_sum_right_lift_fails :
  emits witness_true_leaf witness_state /\
  ~ emits (RS.RSum blocked_tree witness_true_leaf) witness_state.
Proof.
  split.
  - apply witness_true_emits.
  - intros E. destruct (emits_steps_once _ _ E) as [lab [next Stp]].
    exact (blocked_front_sum_stuck witness_true_leaf lab next Stp).
Qed.

(** Сводка первого контрпримера: ответ ЗАДНЕЙ ветви не поднимается в сумму,
    если передняя застряла. Значит, никакое условие, зависящее только от
    задней ветви, для такой сборки не достаточно. *)
Corollary sum_right_lift_undecided :
  exists l r out, emits r out /\ ~ emits (RS.RSum l r) out.
Proof.
  exists blocked_tree, witness_true_leaf, witness_state.
  exact naive_sum_right_lift_fails.
Qed.

(** Лист истины, отвечающий лишь после внутреннего шага (конъюнкция). *)
Definition witness_pair_leaf : RS.search_tree :=
  RS.RLeaf (B := Empty_set) [] closed_environment 0
    (RF.GAnd RF.GTrue RF.GTrue) witness_state.

(** Он всё же выдаёт ответ: шаг конъюнкции, затем ответ левой части и
    возобновление продолжения на её состоянии. *)
Lemma witness_pair_emits : emits witness_pair_leaf witness_state.
Proof.
  eapply Emits_step.
  - apply RS.Step_and.
  - eapply Emits_step.
    + eapply RS.Step_product_answer_stop. apply RS.Step_true.
    + eapply Emits_answer. apply RS.Step_true.
Qed.

(** Готовность КОРНЯ передней ветви: она корректна и умеет шагать.
    Этого, однако, недостаточно для композиции: решает готовность СОСЕДНЕЙ
    ветви, на каждом её такте. *)
Lemma witness_pair_ready : RS.tree_ready witness_pair_leaf.
Proof.
  unfold witness_pair_leaf, RS.tree_ready, RS.leaf_wf, RS.state_wf,
    fresh_state, store_below, store_normalizes, scoped_store,
    witness_state. simpl.
  split.
  - split.
    + intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate.
    + split; intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate.
  - split.
    + constructor.
    + split.
      * intros x. destruct x.
      * simpl. split; exact I.
Qed.

(** Его единственный шаг помечен [RTick]: собственный ответ суммы с такой
    передней ветвью невозможен. *)
Lemma witness_pair_step_tick : forall lab next,
  RS.step witness_pair_leaf lab next -> lab = RS.RTick.
Proof.
  intros lab next H. unfold witness_pair_leaf in H. inversion H; reflexivity.
Qed.

(** Сумма с такой передней ветвью не может выдать собственный ответ. *)
Lemma witness_pair_sum_not_answer : forall out next,
  ~ RS.step (RS.RSum witness_pair_leaf blocked_tree) (RS.RAnswer out) next.
Proof.
  intros out next H.
  destruct (step_sum_inv witness_pair_leaf blocked_tree (RS.RAnswer out) next H)
    as [[l' [Sl _]]|[Sl _]].
  - pose proof (witness_pair_step_tick _ _ Sl) as E. discriminate E.
  - pose proof (witness_pair_step_tick _ _ Sl) as E. discriminate E.
Qed.

(** После единственного шага передней ветви сумма оказывается с застрявшей
    передней ветвью и потому не может продолжать. *)
Lemma witness_pair_sum_after_step_stuck : forall lab X,
  RS.step (RS.RSum witness_pair_leaf blocked_tree) lab (RS.RRunning X) ->
  ~ steps_once X.
Proof.
  intros lab X Stp.
  destruct (step_sum_inv witness_pair_leaf blocked_tree lab (RS.RRunning X) Stp)
    as [[l' [Sl Eq]]|[Sl Eq]].
  - injection Eq as Hu; subst X.
    intros [lab' [next' Stp']].
    exact (blocked_front_sum_stuck l' lab' next' Stp').
  - injection Eq as Hu; subst X.
    intros [lab' [next' Stp']].
    exact (blocked_no_step lab' next' Stp').
Qed.

(** ВТОРОЙ КОНТРПРИМЕР. Передняя ветвь сама выдаёт ответ, но требует одного
    внутреннего шага; задняя застряла. Передняя ветвь при этом корректна в
    корне ([witness_pair_ready]), однако сумма после её единственного шага
    оказывается с застрявшей передней ветвью и зависает. Отсюда видно, что
    условие сборки относится к СОСЕДНЕЙ ветви (её [future_ready] здесь
    ложно, см. [blocked_not_future_ready]), а не к той ветви, которая
    отвечает: сама по себе она ответить умеет. Наивное утверждение
    [emits l out -> emits (RSum l r) out] опровергнуто. *)
Theorem naive_sum_left_lift_fails :
  emits witness_pair_leaf witness_state /\
  ~ emits (RS.RSum witness_pair_leaf blocked_tree) witness_state.
Proof.
  split.
  - apply witness_pair_emits.
  - intros E. apply chain_complete in E.
    destruct (chain_sum_inv witness_pair_leaf blocked_tree witness_state E)
      as [[next Stp]|[[lab [l' [Sl C]]]|[lab [Sl C]]]].
    + exact (witness_pair_sum_not_answer witness_state next Stp).
    + (* ответ пришёл бы из пары (застрявшая, остаток); но эта пара застряла *)
      apply chain_sound in C.
      destruct (emits_steps_once _ _ C) as [lab' [next' Stp']].
      exact (blocked_front_sum_stuck l' lab' next' Stp').
    + (* ответ пришёл бы из застрявшей ветви *)
      apply chain_sound in C.
      destruct (emits_steps_once _ _ C) as [lab' [next' Stp']].
      exact (blocked_no_step lab' next' Stp').
Qed.

(** Сводка второго контрпримера: ответ ПЕРЕДНЕЙ ветви не поднимается в
    сумму, если задняя застряла. Значит, условие сборки обязано ограничивать
    заднюю (соседнюю) ветвь. *)
Corollary sum_left_lift_undecided :
  exists l r out, emits l out /\ ~ emits (RS.RSum l r) out.
Proof.
  exists witness_pair_leaf, blocked_tree, witness_state.
  exact naive_sum_left_lift_fails.
Qed.

End Counterexample.
