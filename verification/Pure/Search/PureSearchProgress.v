From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Pure.PureFormulas Streams Unification.Unification
  Unification.UnificationTermination Pure.Search.PureSearchInvariants.

(** * Прогресс и существование исполнения

    В [PureSearch] и [PureSearchInvariants] описаны переходы и инварианты. Покажем,
    что достаточно корректное дерево действительно может сделать следующий
    шаг, и коиндуктивно построим поток меток. Такой поток может не содержать
    ответов и не обязан завершаться; смысл выданных ответов рассматривается
    отдельно в [PureSearchSoundness]. Завершимость отдельного вызова унификации
    используется для шага равенства и обратного вывода, но не означает
    завершимости всего дерева поиска. *)

(** ** Локальный прогресс и готовность дерева *)

(** Для корректного листа конструктивно существует следующий шаг, но не
    обязательно ответ. Разбор цели использует завершимость унификации для
    равенства; её конечная неудача тоже задаёт шаг. *)
Definition leaf_progress {B} d (env : environment B) level (g : goal B) s
    (W : leaf_wf d env level g s) :
    {l : label & {next : configuration & step (Leaf d env level g s) l next}}.
Proof.
  destruct W as [[FS [SN SS]] [D [E G]]].
  destruct g; simpl in G.
  - exists Tick, (Running (Select d d level n (apply_bound_env env t) s)).
    now constructor.
  - destruct G as [A G2].
    set (a := apply_bound_env env t).
    set (b := apply_bound_env env t0).
    assert (Bound : equations_below (next_id s) [(a, b)]).
    { constructor; [simpl; split|constructor].
      - exact (proj1 (instantiate_wf t env (next_id s) level a A E eq_refl)).
      - exact (proj1 (instantiate_wf t0 env (next_id s) level b G2 E eq_refl)). }
    destruct (unify_terminates [(a, b)] s FS SN Bound) as [[out|] U].
    + exists (Answer out), Stop. eapply Step_eq_success; eauto.
    + exists Tick, Stop. eapply Step_eq_failure; eauto.
  - exists (Answer s), Stop. constructor.
  - exists Tick, Stop. constructor.
  - eexists _, _. apply Step_and.
  - eexists _, _. apply Step_or.
  - eexists _, _. apply Step_exists.
  - eexists _, _. apply Step_forall.
  - eexists _, _. apply Step_implies.
Defined.

(** Для корректного узла обратного вывода можно построить следующий шаг.
    Разбор правила сравнивает предикаты и при совпадении использует
    завершимость унификации корректно ограниченных термов. *)
Definition backchain_progress {B} d (env : environment B) level
    (clause : clause B) p target s
    (W : backchain_wf d env level clause target s) :
    {l : label & {next : configuration &
      step (Backchain d env level clause p target s) l next}}.
Proof.
  destruct W as [[FS [SN SS]] [D [E [C T]]]].
  destruct clause; simpl in C.
  - destruct (Nat.eq_dec n p) as [Eq|Ne].
    2: { exists Tick, Stop. now apply Step_back_atom_other. }
    subst n. set (h := apply_bound_env env t).
    assert (Bound : equations_below (next_id s) [(h, target)]).
    { constructor; [simpl; split|constructor].
      - exact (proj1 (instantiate_wf t env (next_id s) level h C E eq_refl)).
      - exact (proj1 T). }
    destruct (unify_terminates [(h, target)] s FS SN Bound) as [[out|] U].
    + exists (Answer out), Stop. eapply Step_back_atom_success; eauto.
    + exists Tick, Stop. eapply Step_back_atom_failure; eauto.
  - destruct C as [G C]. destruct (Nat.eq_dec n p) as [Eq|Ne].
    2: { exists Tick, Stop. now apply Step_back_implies_other. }
    subst n. set (h := apply_bound_env env t).
    assert (Bound : equations_below (next_id s) [(h, target)]).
    { constructor; [simpl; split|constructor].
      - exact (proj1 (instantiate_wf t env (next_id s) level h C E eq_refl)).
      - exact (proj1 T). }
    destruct (unify_terminates [(h, target)] s FS SN Bound) as [[out|] U].
    + eexists _, _. eapply Step_back_implies_success; eauto.
    + exists Tick, Stop. eapply Step_back_implies_failure; eauto.
  - eexists _, _. apply Step_back_forall.
  - eexists _, _. apply Step_back_and.
Defined.

(** Два локальных случая готовы; поднимем их на дерево. Структурная индукция
    применяет прогресс листа и обратного вывода, а в составных узлах планирует
    шаг левой ветви. Ни один из этих шагов не обязан выдавать ответ. *)
Definition tree_progress : forall tree, tree_ready tree ->
    {l : label & {next : configuration & step tree l next}}.
Proof.
  induction tree as [B d env level g s|d remaining level p target s|
      B d env level clause p target s|left IHleft right IHright|left IH k];
    simpl; intro W.
  - now apply leaf_progress.
  - destruct remaining as [|[B clause env] rest].
    + exists Tick, Stop. constructor.
    + eexists _, _. apply Step_select_cons.
  - now apply backchain_progress.
  - destruct W as [L R]. destruct (IHleft L) as [l [next Step]].
    destruct next as [|left'].
    + exists l, (Running right). now apply Step_sum_stop.
    + exists l, (Running (Sum right left')). now apply Step_sum_more.
  - destruct (IH W) as [l [next Step]]. destruct l as [|s];
      destruct next as [|left'].
    + exists Tick, Stop. now apply Step_product_tick_stop.
    + exists Tick, (Running (Product left' k)).
      now apply Step_product_tick_more.
    + exists Tick, (Running (resume k s)).
      now apply Step_product_answer_stop.
    + exists Tick, (Running (Sum (resume k s) (Product left' k))).
      now apply Step_product_answer_more.
Defined.

(** ** Построение исполнения из будущей готовности *)

(** Будущая готовность даёт непосредственный шаг, поскольку дерево достижимо
    из себя за пустой префикс; далее применяется прогресс готового дерева. *)
Lemma future_ready_progress : forall t,
    future_ready t ->
    {l : label & {next : configuration & step t l next}}.
Proof. intros t H. apply tree_progress, H, Reaches_refl. Defined.

(** Поток строится коиндуктивно из будущей готовности: каждый найденный шаг
    добавляет метку, а готовность живого преемника наследуется. Для остановки
    поток пуст; готовая трасса заранее не предполагается. *)
CoFixpoint ready_trace (c : configuration)
    (H : match c with Stop => True | Running t => future_ready t end)
    : stream :=
  match c as c0 return
    (match c0 with Stop => True | Running t => future_ready t end) -> stream
  with
  | Stop => fun _ => Nil
  | Running t => fun W =>
      match future_ready_progress t W with
      | existT _ l (existT _ Stop stp) => Cons l (ready_trace Stop I)
      | existT _ l (existT _ (Running u) stp) =>
          Cons l (ready_trace (Running u) (future_ready_after t l u W stp))
      end
  end H.

(** Построенный поток действительно является исполнением конфигурации.
    Коиндукция раскрывает один шаг построения и применяет гипотезу к хвосту. *)
Lemma ready_trace_executes : forall c H, executes c (ready_trace c H).
Proof.
  cofix CIH. intros [|t] H.
  - rewrite (helper_eq (ready_trace Stop H)). simpl. constructor.
  - rewrite (helper_eq (ready_trace (Running t) H)). simpl.
    destruct (future_ready_progress t H) as [l [[|u] S]]; simpl.
    + eapply Executes_step; [exact S|apply CIH].
    + eapply Executes_step; [exact S|apply CIH].
Qed.

(** Трасса корректного начального листа получается из его будущей готовности,
    без заданного исполнения и без предположений о будущих ответах. *)
Definition leaf_trace {B} d (env : environment B) level (g : goal B) s
    (W : leaf_wf d env level g s) : stream :=
  ready_trace (Running (Leaf d env level g s))
    (leaf_future_ready d env level g s W).

(** Построенная из корректного листа трасса удовлетворяет отношению исполнения;
    это непосредственное следствие корректности общего построения трассы. *)
Theorem leaf_trace_executes : forall B d (env : environment B) level (g : goal B) s W,
    executes (Running (Leaf d env level g s)) (leaf_trace d env level g s W).
Proof. intros; apply ready_trace_executes. Qed.
