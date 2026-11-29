From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Kripke Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearchInvariants Pure.Search.PureSearchProgress
  Pure.Search.PureSearchSoundness Pure.Uniform.PureUniform Pure.Search.PureSearchFairness
  Pure.Search.PureSearchFactorization.
Require Export Pure.Search.PureSearchLifting
  Pure.Herbrand.PureHerbrandCompleteness.

(** * Открытая семантическая полнота поиска

    Поднятие вывода требует, чтобы преобразованная секвенция имела
    равномерный вывод на входной границе поиска. Имена в образах
    фиксированного решения [rho] могут выходить за исходную границу.
    Поэтому вычислим достаточную границу [n], не меняя ни решения,
    ни входного хранилища. Логическая полнота Эрбрана даёт вывод на
    [n]; [uniform_search_lifting] строит ответ исполнения с поднятым
    входным счётчиком, а [search_raised_factorization] переносит
    представление того же решения в заданное исходное исполнение. *)

(** Замена входного счётчика на [n] оставляет хранилище неизменным.
    Условие, что новый счётчик не меньше прежнего, вводится в лемме. *)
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

(** От общезначимости экземпляра к равномерному выводу. Для корректного
    листа и допустимого решения проверим корректность преобразованных
    контекста, окружения и цели на границе, вычисленной по конечному
    прямоугольнику исходных имён. Затем применим
    [pure_logical_completeness] к этому экземпляру. *)
Theorem open_semantic_uniform_bridge : forall B d (e : environment B)
    level (g : goal B) s rho,
    leaf_wf d e level g s -> scoped_instance rho ->
    open_solution_valid d e g rho ->
    uniform (open_rectangle_bound (next_id s) level rho) level
      (solution_context rho d) B (solution_environment rho e)
      (solution_goal rho g).
Proof.
  intros B d e level g s rho [_ [D [E G]]] SC V.
  apply pure_logical_completeness; try assumption.
  - now apply open_rectangle_solution_context_wf.
  - now apply open_rectangle_solution_environment_wf.
  - now apply (proj1 open_rectangle_solution_formulas_wf).
Qed.

(** Теорема о полноте открытого поиска. Пусть начальный лист корректен,
    решение [rho] допустимо по уровням, моделирует входное хранилище
    и задаёт общезначимый экземпляр секвенции. Тогда в любом заданном
    исполнении этого листа наблюдается ответ [out], представляющий [rho].
    По [represents_below] одна остаточная подстановка моделирует выход,
    допустима по уровням и восстанавливает [rho x] из каждой нормальной
    формы [LVar x] для всех [x] с [fst x < next_id s], независимо от
    уровня [x]. Ограничены ключи, а не имена в образах. Речь о конечной
    позиции ответа, а не о завершении всего исполнения. *)
Theorem pure_search_completeness : forall B d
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
