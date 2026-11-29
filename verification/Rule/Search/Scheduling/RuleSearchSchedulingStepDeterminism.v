From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Streams Terms Store Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.Preparation.RulePreparation Rule.Search.RuleSearch
  Rule.Search.Scheduling.RuleSearchSchedulingFairness.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RSF := RuleSearchSchedulingFairness.

(** * Функциональный граф шага поиска с конструкцией [GRule]

    Граф раскрывает структуру узла и использует детерминированность
    унификации. Два места требуют отдельной независимости вычисленных
    результатов от доказательств нормализуемости: фаза [prepare] и
    продолжение [RRuleProduct]. Однозначность относится к метке и
    конфигурации при существовании двух переходов; она не утверждает,
    что произвольное дерево имеет переход. Свидетели нормализуемости не
    сравниваются: сравниваются вычисленные результаты. *)

(** Результат унификации задаёт ответ либо остановку без ответа. *)
Definition unify_answer (r : option state) : label * configuration :=
  match r with
  | Some s => (RAnswer s, RStop)
  | None => (RDeadEnd, RStop)
  end.

(** Успешное сопоставление правила запускает его тело. *)
Definition unify_body {B} ctx (env : environment B) level
    (body : RF.goal B) (r : option state) : label * configuration :=
  match r with
  | Some s => (RTick, RRunning (RLeaf ctx env level body s))
  | None => (RDeadEnd, RStop)
  end.

(** Планировщик суммы переносит метку и переставляет живые ветви. *)
Definition sum_result right (r : label * configuration) :=
  match r with
  | (l, RStop) => (l, RRunning right)
  | (l, RRunning tree) => (l, RRunning (RSum right tree))
  end.

(** Планировщик обычного произведения запускает продолжение на ответе. *)
Definition product_result (k : continuation) (r : label * configuration) :=
  match r with
  | (RAnswer s, RStop) => (RTick, RRunning (resume k s))
  | (RAnswer s, RRunning tree) =>
      (RTick, RRunning (RSum (resume k s) (RProduct tree k)))
  | (_, RStop) => (RTick, RStop)
  | (_, RRunning tree) => (RTick, RRunning (RProduct tree k))
  end.

(** Переход [RRuleProduct] использует предъявленный сертификат
    нормализуемости только для вычисления continuation-дерева. *)
Definition rule_product_graph_result (k : rule_continuation)
    (r out : label * configuration) : Prop :=
  match r with
  | (RAnswer s, RStop) =>
      exists S : store_normalizes (store s),
        out = (RTick, RRunning (resume_rule k s S))
  | (RAnswer s, RRunning left') =>
      exists S : store_normalizes (store s),
        out = (RTick, RRunning
          (RSum (resume_rule k s S) (RRuleProduct left' k)))
  | (l, RStop) =>
      match l with
      | RAnswer _ => False
      | _ => out = (RTick, RStop)
      end
  | (l, RRunning left') =>
      match l with
      | RAnswer _ => False
      | _ => out = (RTick, RRunning (RRuleProduct left' k))
      end
  end.

(** В частном древовидном фрагменте обход сохраняет независимость
    нормализации термов от сертификата. *)
Lemma tree_map_norm_witness_independent : forall s
    (S S' : store_normalizes s) (tree : RP.goal_tree Empty_set),
  RP.tree_map_term (RP.norm_term s S) tree =
  RP.tree_map_term (RP.norm_term s S') tree.
Proof.
  intros s S S' tree.
  induction tree as [p t|t1 t2| | |left IHleft right IHright|
    left IHleft right IHright]; simpl.
  - f_equal. apply RSF.rule_norm_term_witness_independent.
  - f_equal; apply RSF.rule_norm_term_witness_independent.
  - reflexivity.
  - reflexivity.
  - f_equal; [exact IHleft|exact IHright].
  - f_equal; [exact IHleft|exact IHright].
Qed.

(** Два вычисления [prepare] с разными сертификатами нормализуемости
    имеют один и тот же результат. Нормализованные формулы, передаваемые
    полному сопоставителю через [match_closed_goals], совпадают по
    [RuleSearchSchedulingFairness.rule_norm_witness_independent]. *)
Lemma prepare_witness_independent : forall B level (s : state)
    (S S' : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)),
  RP.prepare level s S env q n a d =
  RP.prepare level s S' env q n a d.
Proof.
  intros B level s S S' env q n a d.
  unfold RP.prepare.
  destruct (RP.allocate_fresh level n s) as [vs s'] eqn:Fresh.
  unfold RP.match_closed_goals.
  rewrite !((proj1 RSF.rule_norm_witness_independent) _ _ (store s) S S').
  reflexivity.
Qed.

(** Вычисленный результат подготовки переводится в узел шага одной
    функцией, чтобы равенство результатов не сравнивало зависимые
    доказательства и не требовало их равенства. *)
Definition prepare_result {B} (ctx : RF.context) (env : environment B)
    (level : nat) (q k : RF.goal B)
    (prepared : option (list variable * RF.goal B * RF.clause B *
      StoreImpl.t * state)) : label * configuration :=
  match prepared with
  | Some (((((vs, a'), d'), sigma), s')) =>
      (RTick, RRunning (RRuleProduct (RLeaf ctx env level q s')
        {| rr_context := ctx; rr_binders := B; rr_env := env;
           rr_level := level; rr_query := q; rr_open_premise := a';
           rr_open_conclusion := d'; rr_fresh := vs;
           rr_match_store := sigma; rr_continuation := k |}))
  | None => (RPrepareReject, RStop)
  end.

(** Структурный граф связывает исходный узел и результат одним
    отношением. Зависимые данные раскрываются под исходным индексом. *)
Fixpoint step_graph (t : search_tree) (out : label * configuration) : Prop :=
  match t with
  | RLeaf ctx env level g s =>
      (match g in RF.goal B return environment B -> Prop with
       | RF.GAtom p term => fun e =>
           out = (RTick, RRunning
             (RSelect ctx ctx level p (instantiate e term) s))
       | RF.GEq a b => fun e =>
           exists r, unify [(instantiate e a, instantiate e b)] s r /\
             out = unify_answer r
       | RF.GTrue => fun _ => out = (RAnswer s, RStop)
       | RF.GFalse => fun _ => out = (RDeadEnd, RStop)
       | RF.GAnd a b => fun e =>
           out = (RTick, RRunning (RProduct (RLeaf ctx e level a s)
             {| rcont_context := ctx; rcont_binders := _;
                rcont_env := e; rcont_level := level; rcont_goal := b |}))
       | RF.GOr a b => fun e =>
           out = (RTick, RRunning
             (RSum (RLeaf ctx e level a s) (RLeaf ctx e level b s)))
       | RF.GExists g => fun e =>
           out = (RTick, RRunning (RLeaf ctx
             (extend_environment (fst (fresh level s)) e) level g
             (snd (fresh level s))))
       | RF.GForall g => fun e =>
           out = (RTick, RRunning (RLeaf ctx
             (extend_environment (EVar (next_id s, S level)) e) (S level) g
             {| store := store s; next_id := S (next_id s) |}))
       | RF.GImplies d g => fun e =>
           out = (RTick, RRunning (RLeaf
             ({| RF.closure_binders := _; RF.closure_clause := d;
                 RF.closure_env := e |} :: ctx) e level g s))
       | RF.GRule q n a d k => fun e =>
           out = (RTick, RRunning (RPrepare ctx e level q n a d k s))
       end) env
  | RSelect ctx remaining level p target s =>
      match remaining with
      | [] => out = (RDeadEnd, RStop)
      | c :: rest =>
          out = (RTick, RRunning
            (RSum (RBackchain ctx (RF.closure_env c) level
                    (RF.closure_clause c) p target s)
                  (RSelect ctx rest level p target s)))
      end
  | RBackchain ctx env level d p target s =>
      (match d in RF.clause B return environment B -> Prop with
       | RF.DAnd a b => fun e =>
           out = (RTick, RRunning
             (RSum (RBackchain ctx e level a p target s)
                   (RBackchain ctx e level b p target s)))
       | RF.DForall d' => fun e =>
           out = (RTick, RRunning (RBackchain ctx
             (extend_environment (fst (fresh level s)) e) level d' p target
             (snd (fresh level s))))
       | RF.DAtom q head => fun e =>
           if Nat.eq_dec q p then
             exists r, unify [(instantiate e head, target)] s r /\
               out = unify_answer r
           else out = (RDeadEnd, RStop)
       | RF.DImplies body q head => fun e =>
           if Nat.eq_dec q p then
             exists r, unify [(instantiate e head, target)] s r /\
               out = unify_body ctx e level body r
           else out = (RDeadEnd, RStop)
       end) env
  | RPrepare ctx env level q n a d k s =>
      exists S : store_normalizes (store s),
        out = prepare_result ctx env level q k
          (RP.prepare level s S env q n a d)
  | RSum lhs rhs =>
      exists r, step_graph lhs r /\ out = sum_result rhs r
  | RProduct lhs k =>
      exists r, step_graph lhs r /\ out = product_result k r
  | RRuleProduct lhs k =>
      exists r, step_graph lhs r /\ rule_product_graph_result k r out
  end.

(** Каждый переход исходного отношения входит в структурный граф. *)
Lemma step_graph_of_step : forall t l c, step t l c -> step_graph t (l, c).
Proof.
  intros t l c H. induction H; simpl in *; subst;
    try solve [reflexivity | eexists; split; eauto; reflexivity].
  all: try (exists S; simpl; rewrite H; reflexivity).
  all: try solve [eexists; split; eauto; reflexivity].
  all: repeat match goal with
    | |- context [Nat.eq_dec ?a ?b] =>
        destruct (Nat.eq_dec a b) as [E|E]; [subst|]
    end.
  all: try contradiction.
  all: try solve [reflexivity].
  all: try solve [eexists; split; [eassumption|]; simpl; reflexivity].
  all: try solve [
    eexists; split; [eassumption|]; simpl in *;
    try (exists S; reflexivity);
    destruct l; simpl in *; try contradiction; reflexivity].
Qed.

(** Одинаковый исходный результат [RRuleProduct] даёт одинаковый
    результирующий граф даже при разных свидетелях нормализуемости. *)
Lemma rule_product_graph_result_unique : forall k r x y,
    rule_product_graph_result k r x ->
    rule_product_graph_result k r y -> x = y.
Proof.
  intros k [l c] x y. destruct l as [| |s|]; destruct c as [|left'];
    simpl; try (intros Hx Hy; congruence).
  - intros [S Hx] [S' Hy].
    rewrite (RSF.resume_rule_witness_independent k s S S') in Hx.
    congruence.
  - intros [S Hx] [S' Hy].
    rewrite (RSF.resume_rule_witness_independent k s S S') in Hx.
    congruence.
Qed.

(** Структурный граф функционален. Для [prepare] сравниваются результаты
    вычисления, но не доказательства нормализуемости как доказательные
    объекты. *)
Lemma step_graph_unique : forall t x y,
    step_graph t x -> step_graph t y -> x = y.
Proof.
  induction t; intros x y HX HY; simpl in HX, HY.
  - destruct g; simpl in HX, HY; try congruence.
    all: destruct HX as [res1 [HX ->]]; destruct HY as [res2 [HY ->]];
      f_equal; eapply unify_deterministic; eauto.
  - destruct c0 as [|[B clause env] rest]; simpl in HX, HY; congruence.
  - destruct c0; simpl in HX, HY;
      repeat match goal with
      | H : context [Nat.eq_dec ?a ?b] |- _ => destruct (Nat.eq_dec a b)
      end; try congruence.
    all: destruct HX as [res1 [HX ->]]; destruct HY as [res2 [HY ->]];
      f_equal; eapply unify_deterministic; eauto.
  - destruct HX as [S HX]. destruct HY as [S' HY].
    pose proof (@prepare_witness_independent B n s S S' e g n0 g0 c0)
      as PrepareEq.
    rewrite HX, HY. f_equal. exact PrepareEq.
  - destruct HX as [r [HX ->]]. destruct HY as [r' [HY ->]].
    f_equal. eapply IHt1; eauto.
  - destruct HX as [r [HX ->]]. destruct HY as [r' [HY ->]].
    f_equal. eapply IHt; eauto.
  - destruct HX as [res1 [HX HX']]. destruct HY as [res2 [HY HY']].
    pose proof (IHt _ _ HX HY) as E. subst res2.
    eapply rule_product_graph_result_unique; eassumption.
Qed.

(** Шаг поиска однозначен: оба перехода принадлежат функциональному
    структурному графу. *)
Theorem step_unique : forall t l1 l2 c1 c2,
    step t l1 c1 -> step t l2 c2 -> l1 = l2 /\ c1 = c2.
Proof.
  intros t l1 l2 c1 c2 H1 H2.
  pose proof (step_graph_unique t (l1, c1) (l2, c2)
    (step_graph_of_step _ _ _ H1) (step_graph_of_step _ _ _ H2)) as E.
  now injection E.
Qed.

(** Готовое условие функциональности перехода, используемое
    доказательствами справедливости. *)
Theorem functional_step_relation : RSF.functional_step_relation.
Proof.
  intros t l1 c1 l2 c2 H1 H2. eapply step_unique; eassumption.
Qed.
