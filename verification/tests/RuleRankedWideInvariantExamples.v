From Stdlib Require Import Arith Lia.
From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Import Pure.Uniform.PureUniform
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  tests.RuleSearchCompletenessWide.
Require Rule.RuleFormulas.
Require Rule.RuleTranslation.
Require Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariants
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Unification.Unification.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.

(** Локальная старая обязанность выполняется для произвольного запроса,
    закона и правой ветви, когда левая ветвь продолжения равна истине.
    Это только локальное утверждение, не глобальный инвариант. *)
Lemma local_old_true_or : forall B (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (bad : RF.goal B) ctx env old level,
  local_symbolic_rule q n a d (RF.GOr RF.GTrue bad) ctx env old level.
Proof.
  unfold local_symbolic_rule. intros.
  cbn. apply U_or_l. apply U_true.
Qed.

(** Широкая локальная обязанность выполняется с рангом нуль и границей,
    равной максимуму двух независимо заданных границ. Правая ветвь может
    содержать произвольный синтаксис, включая вложенные конструкции [rule].
    Само по себе это не доказывает обязательства вложенных конструкций. *)
Lemma local_wide_true_or : forall B (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (bad : RF.goal B) ctx env old level,
  ranked_symbolic_local_wide q n a d (RF.GOr RF.GTrue bad)
    ctx env old level.
Proof.
  unfold ranked_symbolic_local_wide. intros.
  exists (Nat.max bound m), 1, 0. repeat split; try lia.
  cbn. apply RU_or_l. apply RU_true.
Qed.

Print Assumptions local_old_true_or.
Print Assumptions local_wide_true_or.

(** Замкнутый факт, получаемый в качестве производной. *)
Definition example_fact {B} : RF.clause B := RF.DAtom 0 (Cst 0).

(** Атомарный запрос к производному факту. *)
Definition example_atom {B} : RF.goal B := RF.GAtom 0 (Cst 0).

(** Правило с истинным запросом и продолжением, использующим производную. *)
Definition example_rule {B} : RF.goal B :=
  RF.GRule RF.GTrue 0 RF.GTrue example_fact example_atom.

(** Вычисление подготовки не зависит от окружения и начального решения. *)
Lemma example_prepare : forall B old level initial (env : Terms.environment B),
  symbolic_prepare old level initial env RF.GTrue 0 RF.GTrue example_fact =
    Some ([], RF.GTrue, example_fact, StoreImpl.empty).
Proof. intros. reflexivity. Qed.

(** Символическая производная замкнутого факта совпадает с ним. *)
Lemma example_derived : forall B theta matching (env : Terms.environment B) ctx,
  RulePreparationSymbolicGeneralization.symbolic_derived theta matching env
    RF.GTrue RF.GTrue example_fact [] ctx = example_fact.
Proof. intros. reflexivity. Qed.

(** Атом нельзя вывести из пустой программы. *)
Lemma example_atom_not_empty : forall n level B (env : Terms.environment B),
  ~ uniform n level [] B env (RuleTranslation.translate_goal example_atom).
Proof.
  intros n level B env U. inversion U; subst. contradiction.
Qed.

(** Старая локальная обязанность выводит атом из конкретной производной. *)
Lemma example_local_old : forall B ctx (env : Terms.environment B) old level,
  local_symbolic_rule RF.GTrue 0 RF.GTrue example_fact example_atom
    ctx env old level.
Proof.
  intros B ctx env old level. unfold local_symbolic_rule.
  intros initial vs a' d' matching Init Prep.
  rewrite example_prepare in Prep. inversion Prep; subst.
  intros bound target theta residual T Q R F1 F2 Query Law.
  cbn zeta. rewrite example_derived. cbn.
  eapply U_atom.
  - left. reflexivity.
  - cbn. apply UB_fact. reflexivity.
Qed.

(** Широкая локальная обязанность пользуется фактом с нулевым рангом. *)
Lemma example_local_wide : forall B ctx (env : Terms.environment B) old level,
  ranked_symbolic_local_wide RF.GTrue 0 RF.GTrue example_fact example_atom
    ctx env old level.
Proof.
  intros B ctx env old level. unfold ranked_symbolic_local_wide.
  intros CW EW GW initial vs a' d' matching Init Prep.
  rewrite example_prepare in Prep. inversion Prep; subst.
  intros bound btheta m ht rt hq hk rq rk target theta residual
    Bound Mid T Q R F1 F2 Abs QueryTheta Query Law.
  cbn zeta. rewrite example_derived.
  exists (Nat.max bound m), 1, 0. repeat split; try lia.
  cbn. eapply RU_atom.
  - left. reflexivity.
  - cbn. apply RUB_fact. reflexivity.
Qed.

Print Assumptions example_prepare.
Print Assumptions example_derived.
Print Assumptions example_atom_not_empty.
Print Assumptions example_local_old.
Print Assumptions example_local_wide.

(** Начальное конечное дерево символических подформул. *)
Inductive example_source : symbolic_formula -> Prop :=
| example_source_root :
    example_source (Symbolic_goal Empty_set (@example_rule Empty_set))
| example_source_child : forall parent child,
    example_source parent -> symbolic_child parent child -> example_source child.

(** Вычислимый список непосредственных подформул. *)
Definition example_children (f : symbolic_formula) : list symbolic_formula :=
  match f with
  | Symbolic_goal _ g =>
      match g with
      | RF.GAnd a b | RF.GOr a b => [Symbolic_goal _ a; Symbolic_goal _ b]
      | RF.GExists a | RF.GForall a => [Symbolic_goal _ a]
      | RF.GImplies d a => [Symbolic_clause _ d; Symbolic_goal _ a]
      | RF.GRule q _ a d k =>
          [Symbolic_goal _ q; Symbolic_goal _ a; Symbolic_clause _ d;
           Symbolic_goal _ k]
      | _ => []
      end
  | Symbolic_clause _ d =>
      match d with
      | RF.DImplies g _ _ => [Symbolic_goal _ g]
      | RF.DForall a => [Symbolic_clause _ a]
      | RF.DAnd a b => [Symbolic_clause _ a; Symbolic_clause _ b]
      | _ => []
      end
  end.

(** Индуктивное отношение подформулы включено в вычислимый список. *)
Lemma example_child_in_children : forall parent child,
  symbolic_child parent child -> In child (example_children parent).
Proof. intros parent child H. destruct H; simpl; auto. Qed.

(** Все узлы исходного дерева явно перечислены. *)
Definition example_source_nodes : list symbolic_formula :=
  [Symbolic_goal Empty_set (@example_rule Empty_set);
   Symbolic_goal Empty_set RF.GTrue;
   Symbolic_clause Empty_set (@example_fact Empty_set);
   Symbolic_goal Empty_set (@example_atom Empty_set)].

(** Перечисление замкнуто по непосредственным подформулам. *)
Lemma example_source_nodes_closed : forall f child,
  In f example_source_nodes -> symbolic_child f child ->
  In child example_source_nodes.
Proof.
  intros f child Member Child.
  apply example_child_in_children in Child.
  unfold example_source_nodes in Member.
  repeat destruct Member as [E|Member]; try contradiction;
    subst f; cbn [example_children example_rule example_fact example_atom]
      in Child;
    repeat destruct Child as [E|Child]; try contradiction;
    subst child; unfold example_source_nodes, example_rule, example_fact,
      example_atom; simpl; auto 20.
Qed.

(** Исходное дерево содержится в перечисленном списке. *)
Lemma example_source_nodes_complete : forall f,
  example_source f -> In f example_source_nodes.
Proof.
  intros f H. induction H.
  - unfold example_source_nodes. simpl; auto.
  - eapply example_source_nodes_closed; eauto.
Qed.

(** Равенство целых упакованных узлов не требует отождествления типов. *)
Definition example_rule_exact (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal _ (RF.GRule _ _ _ _ _) =>
      f = Symbolic_goal Empty_set (@example_rule Empty_set)
  | _ => True
  end.

(** В исходном дереве имеется ровно одна конструкция [rule]. *)
Lemma example_source_rule_exact : forall f,
  example_source f -> example_rule_exact f.
Proof.
  intros f Source. apply example_source_nodes_complete in Source.
  unfold example_source_nodes in Source.
  repeat destruct Source as [E|Source]; try contradiction;
    subst f; reflexivity.
Qed.

(** Признак замкнутого производного факта не сравнивает типы имён. *)
Definition example_fact_test (f : symbolic_formula) : bool :=
  match f with
  | Symbolic_clause _ (RF.DAtom 0 (Cst 0)) => true
  | _ => false
  end.

(** У такого факта нет непосредственных символических подформул. *)
Lemma example_fact_child : forall parent child,
  symbolic_child parent child ->
  example_fact_test parent = true -> example_fact_test child = true.
Proof. intros parent child Child. destruct Child; simpl; discriminate. Qed.

(** Для правила свойство вычисляет форму каждой успешной производной. *)
Definition example_derive_obligation (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      forall env : Terms.environment B,
      (match g in RF.goal C return Terms.environment C -> Prop with
      | RF.GRule q n a d _ =>
          fun env => forall old level initial
            vs a' d' matching theta ctx,
          symbolic_prepare old level initial env q n a d =
            Some (vs, a', d', matching) ->
          example_fact_test (Symbolic_clause _
            (RulePreparationSymbolicGeneralization.symbolic_derived theta
              (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx)) = true
      | _ => fun _ => True
      end) env
  | _ => True
  end.

(** Все успешно подготовленные производные корневого правила — факт. *)
Lemma example_derive_obligation_root :
  example_derive_obligation (Symbolic_goal Empty_set (@example_rule Empty_set)).
Proof.
  cbn [example_derive_obligation example_rule].
  intros env old level initial vs a' d' matching theta ctx Prep.
  rewrite example_prepare in Prep. inversion Prep; subst.
  rewrite example_derived. reflexivity.
Qed.

(** Замыкание состоит из исходного дерева и производного факта. *)
Lemma example_reachable_classification : forall f,
  symbolic_reachable (@example_rule Empty_set) [] f ->
  example_source f \/ example_fact_test f = true.
Proof.
  intros f Reach. induction Reach.
  - left. constructor.
  - contradiction.
  - destruct IHReach as [Source|Fact].
    + left. eapply example_source_child; eauto.
    + right. eapply example_fact_child; eauto.
  - destruct IHReach as [Source|Fact].
    + right.
      pose proof (example_source_rule_exact _ Source) as Exact.
      cbn [example_rule_exact] in Exact.
      pose proof example_derive_obligation_root as Obligation.
      rewrite <- Exact in Obligation.
      cbn [example_derive_obligation] in Obligation.
      eapply Obligation; eauto.
    + discriminate Fact.
Qed.

(** Любое достижимое правило уже принадлежит исходному дереву. *)
Lemma example_reachable_rule_exact :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k,
  symbolic_reachable (@example_rule Empty_set) []
    (Symbolic_goal B (RF.GRule q n a d k)) ->
  Symbolic_goal B (RF.GRule q n a d k) =
    Symbolic_goal Empty_set (@example_rule Empty_set).
Proof.
  intros B q n a d k Reach.
  destruct (example_reachable_classification _ Reach) as [Source|Fact].
  - exact (example_source_rule_exact _ Source).
  - discriminate Fact.
Qed.

(** Обе локальные обязанности задаются по упакованной формуле. *)
Definition example_obligations (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      forall ctx old level (env : Terms.environment B),
      (match g in RF.goal C return Terms.environment C -> Prop with
       | RF.GRule q n a d k => fun env =>
           local_symbolic_rule q n a d k ctx env old level /\
           ranked_symbolic_local_wide q n a d k ctx env old level
       | _ => fun _ => True
       end) env
  | _ => True
  end.

(** Корневой узел удовлетворяет обеим обязанностям во всех контекстах. *)
Lemma example_obligations_root :
  example_obligations (Symbolic_goal Empty_set (@example_rule Empty_set)).
Proof.
  cbn [example_obligations example_rule].
  intros. split; [apply example_local_old | apply example_local_wide].
Qed.

(** Старый глобальный инвариант для пустой программы и данного правила. *)
Theorem example_symbolic_invariant :
  symbolic_invariant (@example_rule Empty_set) [].
Proof.
  unfold symbolic_invariant.
  intros B q n a d k ctx env old level Reach Context CW EW GW.
  pose proof (example_reachable_rule_exact B q n a d k Reach) as Exact.
  pose proof example_obligations_root as Obligations.
  rewrite <- Exact in Obligations.
  cbn [example_obligations] in Obligations.
  exact (proj1 (Obligations ctx old level env)).
Qed.

(** Широкий глобальный инвариант проверяет те же достижимые правила. *)
Theorem example_ranked_symbolic_invariant_wide :
  ranked_symbolic_invariant_wide (@example_rule Empty_set) [].
Proof.
  unfold ranked_symbolic_invariant_wide.
  intros B q n a d k ctx env old level Reach Context CW EW GW.
  pose proof (example_reachable_rule_exact B q n a d k Reach) as Exact.
  pose proof example_obligations_root as Obligations.
  rewrite <- Exact in Obligations.
  cbn [example_obligations] in Obligations.
  exact (proj2 (Obligations ctx old level env)).
Qed.

(** Исходный перевод действительно выводим в пустой программе: закон
    применяется к атому и его посылка [True] выполняется. *)
Theorem example_uniform_root : forall bound level,
  uniform bound level [] Empty_set Terms.closed_environment
    (RuleTranslation.translate_goal (@example_rule Empty_set)).
Proof.
  intros bound level.
  cbn [example_rule example_fact example_atom RuleTranslation.translate_goal
    RuleTranslation.translate_clause RuleTranslation.law
    RuleTranslation.guard_close RuleGuard.pure_guard].
  apply U_and; [apply U_true|].
  apply U_implies. eapply U_atom.
  - left. reflexivity.
  - cbn. apply UB_rule; [reflexivity|apply U_true].
Qed.

Print Assumptions example_reachable_classification.
Print Assumptions example_reachable_rule_exact.
Print Assumptions example_symbolic_invariant.
Print Assumptions example_ranked_symbolic_invariant_wide.
Print Assumptions example_uniform_root.

(** Начальное состояние с пустым хранилищем и границей ноль. *)
Definition example_initial : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Исходное состояние корректно. *)
Lemma example_initial_wf : RuleSearch.state_wf example_initial.
Proof.
  unfold RuleSearch.state_wf, fresh_state, store_below, store_normalizes,
    scoped_store, example_initial. simpl.
  split.
  - intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
  - split; intros x t Lookup; rewrite StoreImpl.lookup_empty in Lookup;
      discriminate.
Qed.

(** Подготовка нулевого телескопа не меняет состояние и всегда успешна. *)
Lemma example_real_prepare : forall B (env : Terms.environment B) level s
    (S : store_normalizes (store s)),
  RulePreparation.prepare level s S env RF.GTrue 0 RF.GTrue example_fact =
    Some ([], RF.GTrue, example_fact, StoreImpl.empty, s).
Proof. intros. reflexivity. Qed.

(** Исходный лист корректен на границе ноль. *)
Lemma example_initial_leaf_wf :
  RuleSearch.leaf_wf [] Terms.closed_environment 0
    (@example_rule Empty_set) example_initial.
Proof.
  unfold RuleSearch.leaf_wf. split; [apply example_initial_wf|].
  split; [constructor|]. split; [intros []|].
  cbn [example_rule example_fact example_atom RF.goal_wf RF.clause_wf
    PureFormulas.formula_term_wf]. tauto.
Qed.

(** Производное замыкание, добавляемое в пустую программу. *)
Definition example_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := example_fact;
     RF.closure_env := Terms.closed_environment |}.

(** Конечная фактическая трасса выдаёт исходное состояние как ответ. *)
Theorem example_emits_initial :
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf [] Terms.closed_environment 0
      (@example_rule Empty_set) example_initial) example_initial.
Proof.
  unfold example_rule.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RuleSearch.Step_rule_enter.
  - eapply RuleReductionSyntacticTrace.Emits_step.
    + eapply RuleSearch.Step_prepare_success
        with (S := proj1 (proj2 example_initial_wf)).
      apply example_real_prepare.
    + eapply RuleReductionSyntacticTrace.Emits_step.
      * eapply RuleSearch.Step_rule_product_answer_stop
          with (S := proj1 (proj2 example_initial_wf)).
        apply RuleSearch.Step_true.
      * change (RuleReductionSyntacticTrace.emits
          (RuleSearch.RLeaf [example_closure] Terms.closed_environment 0
            example_atom example_initial) example_initial).
        unfold example_atom.
        eapply RuleReductionSyntacticTrace.Emits_step.
        -- eapply RuleSearch.Step_atom. reflexivity.
        -- eapply RuleReductionSyntacticTrace.Emits_step.
           ++ apply RuleSearch.Step_select_cons.
           ++ eapply RuleReductionSyntacticTrace.Emits_answer.
              apply RuleSearch.Step_sum_stop.
              unfold example_closure, example_fact.
              eapply RuleSearch.Step_back_atom_success.
              ** reflexivity.
              ** split.
                 --- apply Unification.store_normalizes_normal_work.
                     exact (proj1 (proj2 example_initial_wf)).
                 --- eapply Unification.Unify_walk; [constructor|constructor|].
                     apply Unification.Unify_equal. constructor.
Qed.

Print Assumptions example_initial_wf.
Print Assumptions example_real_prepare.
Print Assumptions example_initial_leaf_wf.
Print Assumptions example_emits_initial.

(** Синтаксическая форма единственного допустимого вызова правила. *)
Definition example_rule_shape {B} (q : RF.goal B) (n : nat) :
    RF.goal (RF.binders n B) -> RF.clause (RF.binders n B) ->
    RF.goal B -> Prop :=
  match n as m return RF.goal (RF.binders m B) ->
      RF.clause (RF.binders m B) -> RF.goal B -> Prop with
  | 0 => fun a d k =>
      q = RF.GTrue /\ a = RF.GTrue /\ d = example_fact /\ k = example_atom
  | _ => fun _ _ _ => False
  end.

(** Активные цели состоят из атомов, истины и правила указанной формы. *)
Definition example_goal_shape {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAtom _ _ | RF.GTrue => True
  | RF.GRule q n a d k => example_rule_shape q n a d k
  | _ => False
  end.

(** Активные программные формулы являются фактами. *)
Definition example_clause_shape {B} (d : RF.clause B) : Prop :=
  match d with RF.DAtom _ _ => True | _ => False end.

(** Контекст содержит только факты. *)
Definition example_context_shape (ctx : RF.context) : Prop :=
  Forall (fun c => example_clause_shape (RF.closure_clause c)) ctx.

(** Сохранённое продолжение содержит точный результат подготовки. *)
Definition example_cont_shape (k : RuleSearch.rule_continuation) : Prop :=
  example_context_shape (RuleSearch.rr_context k) /\
  RuleSearch.rr_query k = RF.GTrue /\
  RuleSearch.rr_open_premise k = RF.GTrue /\
  RuleSearch.rr_open_conclusion k = example_fact /\
  RuleSearch.rr_fresh k = [] /\
  RuleSearch.rr_match_store k = StoreImpl.empty /\
  RuleSearch.rr_continuation k = example_atom.

(** Инвариант активного дерева и сохранённых продолжений. *)
Fixpoint example_tree_shape (t : RuleSearch.search_tree) : Prop :=
  match t with
  | RuleSearch.RLeaf ctx _ _ g _ =>
      example_context_shape ctx /\ example_goal_shape g
  | RuleSearch.RSelect ctx rest _ _ _ _ =>
      example_context_shape ctx /\ example_context_shape rest
  | RuleSearch.RBackchain ctx _ _ d _ _ _ =>
      example_context_shape ctx /\ example_clause_shape d
  | RuleSearch.RPrepare ctx _ _ q n a d k _ =>
      example_context_shape ctx /\ example_rule_shape q n a d k
  | RuleSearch.RSum lhs rhs => example_tree_shape lhs /\ example_tree_shape rhs
  | RuleSearch.RProduct _ _ => False
  | RuleSearch.RRuleProduct lhs k =>
      example_tree_shape lhs /\ example_cont_shape k
  end.

(** Начальная конфигурация имеет указанную форму. *)
Lemma example_initial_shape :
  example_tree_shape (RuleSearch.RLeaf [] Terms.closed_environment 0
    (@example_rule Empty_set) example_initial).
Proof.
  cbn [example_tree_shape example_context_shape example_goal_shape
    example_rule example_rule_shape]. repeat constructor.
Qed.

(** Закрытое заключение порождает тот же факт в любом контексте. *)
Lemma example_real_derive : forall B (env : Terms.environment B) s
    (S : store_normalizes (store s)) ctx,
  RulePreparationDerive.derive_ctx s S env RF.GTrue RF.GTrue example_fact
    [] StoreImpl.empty ctx = example_fact.
Proof. intros. reflexivity. Qed.

(** Продолжение после ответа сохраняет форму дерева. *)
Lemma example_resume_shape : forall k s
    (S : store_normalizes (store s)),
  example_cont_shape k ->
  example_tree_shape (RuleSearch.resume_rule k s S).
Proof.
  intros [ctx B env level q a d vs sigma k] s Sn Shape.
  unfold example_cont_shape in Shape. cbn in Shape.
  destruct Shape as [Ctx [-> [-> [-> [-> [-> ->]]]]]].
  unfold RuleSearch.resume_rule.
  cbv beta iota zeta delta [RuleSearch.rr_context RuleSearch.rr_binders
    RuleSearch.rr_env RuleSearch.rr_level RuleSearch.rr_query
    RuleSearch.rr_open_premise RuleSearch.rr_open_conclusion RuleSearch.rr_fresh
    RuleSearch.rr_match_store RuleSearch.rr_continuation].
  rewrite example_real_derive.
  split; [|exact I].
  unfold example_context_shape in *. constructor; [exact I|exact Ctx].
Qed.

(** Один переход сохраняет форму дерева и его активных продолжений. *)
Lemma example_step_shape : forall t lab next,
  RuleSearch.step t lab next ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
  example_tree_shape t ->
  match next with
  | RuleSearch.RStop => True
  | RuleSearch.RRunning t' => example_tree_shape t'
  end.
Proof.
  intros t lab next Step. induction Step; intros bound Structural Shape;
    cbn [example_tree_shape example_goal_shape example_clause_shape
      RuleSearchInvariants.tree_structural] in *; try tauto.
  - destruct n as [|n]; cbn [example_rule_shape] in Shape; try tauto.
    destruct Shape as [Ctx [-> [-> [-> ->]]]].
    rewrite example_real_prepare in H.
    inversion H; subst vs a' d' sigma s'.
    split.
    + split; [exact Ctx|exact I].
    + unfold example_cont_shape. cbn. repeat split; assumption || reflexivity.
  - destruct Shape as [Ctx Remaining].
    unfold example_context_shape in Remaining.
    inversion Remaining; subst. cbn in *. tauto.
  - destruct Structural as [L R]. destruct Shape as [Lshape Rshape].
    split; [exact Rshape|]. eapply IHStep; eassumption.
  - destruct Structural as [inner [Le [L K]]].
    destruct Shape as [Lshape Kshape]. split; [|exact Kshape].
    eapply IHStep; eassumption.
  - destruct Shape as [_ Kshape]. now apply example_resume_shape.
  - destruct Structural as [inner [Le [L K]]].
    destruct Shape as [Lshape Kshape]. split.
    + now apply example_resume_shape.
    + split; [|exact Kshape]. eapply IHStep; eassumption.
Qed.

(** Конечная достижимость сохраняет форму и структурную корректность. *)
Lemma example_reaches_shape : forall t u,
  RuleSearch.tree_reaches t u ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
  example_tree_shape t ->
  RuleSearchInvariants.tree_structural bound u /\ example_tree_shape u.
Proof.
  intros t u Reach. induction Reach; intros bound Structural Shape.
  - auto.
  - apply IHReach.
    + exact (proj1 (RuleSearchInvariants.structural_step
        t l (RuleSearch.RRunning u) bound Structural H)).
    + exact (example_step_shape t l (RuleSearch.RRunning u) H bound
        Structural Shape).
Qed.

(** Активное поддерево наследует форму с собственной внутренней границей. *)
Lemma example_active_shape : forall t sub,
  active_subtree t sub ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
  example_tree_shape t ->
  exists inner, RuleSearchInvariants.tree_structural inner sub /\
    example_tree_shape sub.
Proof.
  intros t sub Active. induction Active; intros bound Structural Shape.
  - exists bound. auto.
  - cbn [RuleSearchInvariants.tree_structural example_tree_shape] in *.
    eapply (IHActive bound); tauto.
  - cbn [RuleSearchInvariants.tree_structural example_tree_shape] in *.
    eapply (IHActive bound); tauto.
  - cbn [example_tree_shape] in Shape. contradiction.
  - cbn [RuleSearchInvariants.tree_structural example_tree_shape] in *.
    destruct Structural as [inner [_ [Left _]]]. destruct Shape as [LeftS _].
    eapply (IHActive inner); eassumption.
Qed.

(** В каждом достижимом активном узле подготовка действительно успешна. *)
Theorem example_reachable_prepare_succeeds :
  forall u B ctx (env : Terms.environment B) level q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (S : store_normalizes (store s)),
  RuleSearch.tree_reaches
    (RuleSearch.RLeaf [] Terms.closed_environment 0
      (@example_rule Empty_set) example_initial) u ->
  active_subtree u (RuleSearch.RPrepare ctx env level q n a d k s) ->
  exists vs a' d' sigma prepared,
    RulePreparation.prepare level s S env q n a d =
      Some (vs, a', d', sigma, prepared).
Proof.
  intros u B ctx env level q n a d k s Sn Reach Active.
  assert (Root : RuleSearchInvariants.tree_structural 0
    (RuleSearch.RLeaf [] Terms.closed_environment 0
      (@example_rule Empty_set) example_initial)).
  { cbn [RuleSearchInvariants.tree_structural].
    split; [apply example_initial_leaf_wf|simpl; lia]. }
  destruct (example_reaches_shape _ _ Reach 0 Root example_initial_shape)
    as [Struct Shape].
  destruct (example_active_shape _ _ Active 0 Struct Shape) as [inner [W F]].
  cbn [example_tree_shape] in F. destruct F as [_ Form].
  destruct n as [|n]; cbn [example_rule_shape] in Form; try contradiction.
  destruct Form as [-> [-> [-> ->]]].
  do 5 eexists. apply example_real_prepare.
Qed.

(** Исходное точное условие сопоставления для данного листа. *)
Theorem example_initial_matching_well_formed :
  matching_well_formed
    (RuleSearch.RLeaf [] Terms.closed_environment 0
      (@example_rule Empty_set) example_initial).
Proof.
  intros u B ctx env level q n a d k s Sn Reach Active rho Scoped Model Uniform.
  eapply example_reachable_prepare_succeeds; eassumption.
Qed.

(** Тождественная подстановка допустима и моделирует пустое хранилище. *)
Lemma example_initial_identity_model :
  scoped_instance (fun x => LVar x) /\
  store_model (fun x => LVar x) (store example_initial).
Proof.
  split; [apply scoped_identity|].
  intros x t Lookup. cbn [example_initial] in Lookup.
  rewrite StoreImpl.lookup_empty in Lookup. discriminate.
Qed.

Print Assumptions example_step_shape.
Print Assumptions example_reachable_prepare_succeeds.
Print Assumptions example_initial_matching_well_formed.
Print Assumptions example_initial_identity_model.
