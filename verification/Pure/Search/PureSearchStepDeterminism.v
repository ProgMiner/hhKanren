From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Streams Pure.PureFormulas Pure.Search.PureSearchInvariants Pure.Search.PureSearchProgress
  Unification.Unification Terms.

(** * Функциональный граф и детерминированность шага

    Прогресс даёт шаг для готового дерева. Здесь независимо от готовности
    доказывается единственность любых двух имеющихся шагов: эквивалентный
    структурный граф использует детерминированность реляционной унификации.
    Это ещё не утверждение о существовании шага или ответа. *)

(** ** Граф шага по форме узла и исходу унификации *)

(** Результат унификации задаёт ответ либо остановку без ответа. *)
Definition unify_answer (r : option state) : label * configuration :=
  match r with Some s => (Answer s, Stop) | None => (Tick, Stop) end.

(** Успешная унификация аргумента головы правила с целевым термом запускает
    тело правила; при [None] ветвь останавливается без ответа. *)
Definition unify_body {B} d (env : environment B) level (body : goal B)
    (r : option state) : label * configuration :=
  match r with
  | Some s => (Tick, Running (Leaf d env level body s))
  | None => (Tick, Stop)
  end.

(** Планировщик суммы переносит метку и переставляет живые ветви. *)
Definition sum_result right (r : label * configuration) :=
  match r with
  | (l, Stop) => (l, Running right)
  | (l, Running tree) => (l, Running (Sum right tree))
  end.

(** Планировщик произведения запускает продолжение для каждого ответа. *)
Definition product_result k (r : label * configuration) :=
  match r with
  | (Tick, Stop) => (Tick, Stop)
  | (Answer s, Stop) => (Tick, Running (resume k s))
  | (Tick, Running tree) => (Tick, Running (Product tree k))
  | (Answer s, Running tree) =>
      (Tick, Running (Sum (resume k s) (Product tree k)))
  end.

(** Структурный граф шага раскрывает зависимые данные только вместе с
    исходным узлом. Унификация остаётся тем же реляционным отношением. *)
Fixpoint step_graph (t : search_tree) (out : label * configuration) : Prop :=
  match t with
  | Leaf d env level g s =>
      match g in goal B return environment B -> Prop with
      | GTrue => fun env => out = (Answer s, Stop)
      | GFalse => fun env => out = (Tick, Stop)
      | GEq a b => fun env => exists r, unify [(apply_bound_env env a, apply_bound_env env b)] s r /\
          out = unify_answer r
      | GOr a b => fun env => out = (Tick, Running
          (Sum (Leaf d env level a s) (Leaf d env level b s)))
      | GAnd a b => fun env => out = (Tick, Running
          (Product (Leaf d env level a s)
            {| cont_context := d; cont_binders := _; cont_env := env;
               cont_level := level; cont_goal := b |}))
      | GExists g => fun env => out = (Tick, Running
          (Leaf d (extend_environment (fst (fresh level s)) env) level g
            (snd (fresh level s))))
      | GForall g => fun env => out = (Tick, Running
          (Leaf d (extend_environment (EVar (next_id s, S level)) env)
            (S level) g {| store := store s; next_id := S (next_id s) |}))
      | GImplies clause g => fun env => out = (Tick, Running
          (Leaf ({| closure_binders := _; closure_clause := clause;
                    closure_env := env |} :: d) env level g s))
      | GAtom p t => fun env => out = (Tick, Running
          (Select d d level p (apply_bound_env env t) s))
      end env
  | Select d rem level p t s =>
      match rem with
      | [] => out = (Tick, Stop)
      | c :: rest => out = (Tick, Running
          (Sum (Backchain d (closure_env c) level (closure_clause c) p t s)
               (Select d rest level p t s)))
      end
  | Backchain d env level clause p t s =>
      match clause in clause B return environment B -> Prop with
      | DAnd a b => fun env => out = (Tick, Running
          (Sum (Backchain d env level a p t s) (Backchain d env level b p t s)))
      | DForall clause => fun env => out = (Tick, Running
          (Backchain d (extend_environment (fst (fresh level s)) env) level
             clause p t (snd (fresh level s))))
      | DAtom q head => fun env =>
          if Nat.eq_dec q p then
            exists r, unify [(apply_bound_env env head, t)] s r /\
              out = unify_answer r
          else out = (Tick, Stop)
      | DImplies body q head => fun env =>
          if Nat.eq_dec q p then
            exists r, unify [(apply_bound_env env head, t)] s r /\
              out = unify_body d env level body r
          else out = (Tick, Stop)
      end env
  | Sum lhs rhs => exists r, step_graph lhs r /\ out = sum_result rhs r
  | Product lhs k => exists r, step_graph lhs r /\ out = product_result k r
  end.

(** ** Эквивалентность графа и однозначность перехода *)

(** Каждый переход удовлетворяет структурному графу. *)
Lemma step_graph_of_step : forall t l c, step t l c -> step_graph t (l, c).
Proof.
  intros t l c S. induction S; simpl in *; subst;
    try solve [reflexivity | eexists; split; eauto; reflexivity].
  all: destruct (Nat.eq_dec _ _); try contradiction;
    try solve [reflexivity | eexists; split; eauto; reflexivity].
Qed.

(** Всякий элемент структурного графа выводится исходными правилами шага;
    граф не добавляет и не исключает переходов. *)
Lemma step_of_step_graph : forall t l c, step_graph t (l, c) -> step t l c.
Proof.
  induction t; intros l next H; simpl in H.
  - destruct g; simpl in H; try (inversion H; subst; constructor).
    + reflexivity.
    + destruct H as [[s'|] [U E]]; simpl in E; inversion E; subst;
        eauto using Step_eq_success, Step_eq_failure.
  - destruct c0 as [|[B clause env] rest]; simpl in H;
      inversion H; subst; constructor.
  - destruct c0; simpl in H.
    all: try solve [inversion H; subst; constructor].
    all: destruct (Nat.eq_dec n1 n0) as [E|E]; subst.
    all: try solve [inversion H; subst; constructor; assumption].
    all: destruct H as [[s'|] [U H]]; simpl in H; inversion H; subst;
      eauto using Step_back_atom_success, Step_back_atom_failure,
        Step_back_implies_success, Step_back_implies_failure.
  - destruct H as [[ll cc] [H E]]. specialize (IHt1 ll cc H).
    destruct cc; simpl in E; inversion E; subst;
      eauto using Step_sum_stop, Step_sum_more.
  - destruct H as [[ll cc] [H E]]. specialize (IHt ll cc H).
    destruct ll, cc; simpl in E; inversion E; subst;
      eauto using Step_product_tick_stop, Step_product_answer_stop,
        Step_product_tick_more, Step_product_answer_more.
Qed.

(** Структурный граф функционален: унификация однозначна, а планировщики
    применяют функции к единственному результату левой ветви. *)
Lemma step_graph_unique : forall t x y,
    step_graph t x -> step_graph t y -> x = y.
Proof.
  induction t; intros x y HX HY; simpl in HX, HY.
  - destruct g; simpl in HX, HY; try congruence.
    destruct HX as [r [HX ->]]; destruct HY as [r' [HY ->]].
    f_equal; eapply unify_deterministic; eauto.
  - destruct c0; simpl in *; congruence.
  - destruct c0; simpl in HX, HY;
      repeat match goal with
      | H : context [Nat.eq_dec ?a ?b] |- _ => destruct (Nat.eq_dec a b)
      end; try congruence.
    all: destruct HX as [r0 [HX ->]]; destruct HY as [r1 [HY ->]];
      f_equal; eapply unify_deterministic; eauto.
  - destruct HX as [r [HX ->]]; destruct HY as [r' [HY ->]].
    f_equal. eapply IHt1; eauto.
  - destruct HX as [r [HX ->]]; destruct HY as [r' [HY ->]].
    f_equal. eapply IHt; eauto.
Qed.

(** Шаг поиска однозначен в исходном интенсивном равенстве конфигураций:
    оба перехода входят в функциональный структурный граф. *)
Lemma step_unique : forall t l1 l2 c1 c2,
    step t l1 c1 -> step t l2 c2 -> l1 = l2 /\ c1 = c2.
Proof.
  intros t l1 l2 c1 c2 A B.
  pose proof (step_graph_unique t (l1, c1) (l2, c2)
    (step_graph_of_step _ _ _ A) (step_graph_of_step _ _ _ B)) as E.
  now injection E.
Qed.
