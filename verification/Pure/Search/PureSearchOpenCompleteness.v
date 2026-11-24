From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Kripke Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearchInvariants Pure.Search.PureSearchProgress
  Pure.Search.PureSearchSoundness Pure.Uniform.PureUniform Pure.Search.PureSearchFairness
  Pure.Search.PureSearchCompleteness Pure.Search.PureSearchFactorization.
Require Export Pure.Herbrand.PureHerbrandOpenCompleteness.

(** * Открытая семантическая полнота поиска

    Для открытой секвенции семантический мост сначала выбирает конечную
    границу, достаточную для преобразованных данных. Lifting применяется к
    поиску с поднятым счётчиком, после чего факторизация переносит ответ в
    любое заданное исходное исполнение. Образы решения не обязаны иметь
    ограниченные идентификаторы; представление гарантируется лишь ниже
    исходного счётчика. *)

(** Состояние с увеличенным счётчиком и буквально тем же хранилищем. *)
Definition open_raise_state (s : state) (n : nat) : state :=
  {| store := store s; next_id := n |}.

(** Увеличение счётчика сохраняет исходные данные листа и его корректность,
    включая лексические окружения и хранилище. О совпадении поиска или
    трасс здесь не утверждается. *)
Lemma open_raise_leaf_wf : forall B d (e : environment B) level (g : goal B)
    s n, next_id s <= n -> leaf_wf d e level g s ->
    leaf_wf d e level g (open_raise_state s n).
Proof.
  intros B d e level g s n Le [[Fresh [Norm Scoped]] [D [E G]]].
  unfold leaf_wf, state_wf, open_raise_state; simpl.
  split.
  - split; [|now split]. unfold fresh_state, store_below in *; simpl in *.
    intros x t H. destruct (Fresh x t H) as [X T]. split; [lia|].
    eapply ids_below_mono; eauto.
  - split.
    + eapply context_wf_mono; eauto; lia.
    + split.
      * intros x. eapply runtime_wf_mono; eauto; try lia.
      * eapply (proj1 formulas_wf_mono); eauto; lia.
Qed.

(** Общий семантический мост для исходной открытой секвенции. Граница
    вычисляется из конечного прямоугольника допустимых переменных; связывание
    имён, общее решение и контекст не изменяются. *)
Theorem open_semantic_uniform_bridge : forall B d (e : environment B)
    level (g : goal B) s rho,
    leaf_wf d e level g s -> scoped_instance rho ->
    open_solution_valid d e g rho ->
    uniform (open_rectangle_bound (next_id s) level rho) level
      (solution_context rho d) B (solution_environment rho e)
      (solution_goal rho g).
Proof.
  intros B d e level g s rho [_ [D [E G]]] SC V.
  apply open_sequent_logical_completeness; try assumption.
  - now apply open_rectangle_solution_context_wf.
  - now apply open_rectangle_solution_environment_wf.
  - now apply (proj1 open_rectangle_solution_formulas_wf).
Qed.

(** Представление на большей наблюдаемой границе сохраняется на меньшей;
    само решение и остаток не меняются. *)
Lemma open_represents_below_mono : forall n m rho out,
    n <= m -> represents_below m rho out -> represents_below n rho out.
Proof.
  intros n m rho out Bound R.
  eapply represents_below_same_trans; [exact Bound| |exact R].
  intros x X; reflexivity.
Qed.

(** Прямое применение lifting к любому исполнению с увеличенным счётчиком:
    выход представляет исходное неограниченное решение на старой границе. *)
Theorem open_raised_semantic_search_complete : forall B d
    (e : environment B) level (g : goal B) s rho tr,
    leaf_wf d e level g s -> store_model rho (store s) ->
    scoped_instance rho -> open_solution_valid d e g rho ->
    executes (Running (Leaf d e level g
      (open_raise_state s (open_rectangle_bound (next_id s) level rho)))) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d e level g s rho tr W M SC V Ex.
  set (n := open_rectangle_bound (next_id s) level rho).
  assert (N : next_id s <= n).
  { unfold n, open_rectangle_bound. apply Nat.le_max_l. }
  assert (W' : leaf_wf d e level g (open_raise_state s n)).
  { apply open_raise_leaf_wf; assumption. }
  assert (U : uniform n level (solution_context rho d) B
      (solution_environment rho e) (solution_goal rho g)).
  { unfold n. now apply open_semantic_uniform_bridge with (s := s). }
  destruct (uniform_search_lifting B d e level g (open_raise_state s n)
    rho tr W' M SC U Ex) as [out [I R]].
  exists out; split; [exact I|].
  eapply open_represents_below_mono; [exact N|exact R].
Qed.

(** Открытая семантическая полнота не ограничивает идентификаторы в образах
    решения. Поднятый поиск представляет решение на полной поднятой границе;
    симуляция переносит ответ в произвольное исходное исполнение, сохраняя
    факторизацию всех старых идентификаторов на всех уровнях и хранилище. *)
Theorem open_semantic_search_completeness : forall B d
    (e : environment B) level (g : goal B) s rho tr,
    leaf_wf d e level g s -> store_model rho (store s) ->
    scoped_instance rho -> open_solution_valid d e g rho ->
    executes (Running (Leaf d e level g s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d e level g s rho tr W M SC V Ex.
  set (n := open_rectangle_bound (next_id s) level rho).
  assert (N : next_id s <= n).
  { unfold n, open_rectangle_bound. apply Nat.le_max_l. }
  assert (W' : leaf_wf d e level g (open_raise_state s n)).
  { now apply open_raise_leaf_wf. }
  assert (U : uniform n level (solution_context rho d) B
      (solution_environment rho e) (solution_goal rho g)).
  { unfold n. now apply open_semantic_uniform_bridge with (s := s). }
  destruct (structural_execution_exists _ _
    (@leaf_structural_initial B d e level g (open_raise_state s n) W'))
    as [raised_tr RaisedEx].
  destruct (uniform_search_lifting B d e level g (open_raise_state s n)
    rho raised_tr W' M SC U RaisedEx) as [raised [In Rep]].
  eapply search_raised_factorization; eassumption.
Qed.
