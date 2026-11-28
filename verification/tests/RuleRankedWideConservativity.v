From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Pure.Uniform.PureUniform
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  tests.RuleSearchCompletenessWide.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.Preparation.RulePreparationDerive Rule.RuleInstantiation.
Require Rule.Preparation.RulePreparation Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariants
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Unification.Unification.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module MS := RuleMatchingSyntax.
Module RS := RuleSearch.

(** Два различных символа предикатов и две различные константы. *)
Definition conservativity_s {B} : RF.goal B :=
  RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue.

(** Внешнее правило и его продолжение из проверяемого примера. *)
Definition conservativity_r {B} : RF.goal B :=
  RF.GRule (RF.GEq (Cst 0) (Cst 0)) 1
    (RF.GEq (BVar None) (BVar None))
    (RF.DAtom 1 (BVar None))
    (RF.GOr (RF.GAtom 1 (Cst 1)) conservativity_s).

(** Единственный факт в предполагаемом производном контексте. *)
Definition conservativity_fact : marked_closure :=
  {| marked_binders := Empty_set;
     marked_body := MDAtom 1 (Cst 0);
     marked_env := closed_environment |}.

(** Результат точного сопоставления свежего имени с константой нуль. *)
Definition conservativity_match : StoreImpl.t :=
  StoreImpl.set (0, 0) (Cst 0) StoreImpl.empty.

(** Подготовка сравнивает оба вхождения одной переменной с нулём. *)
Lemma conservativity_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    (RF.GEq (Cst 0) (Cst 0)) 1
    (RF.GEq (BVar None) (BVar None)) (RF.DAtom 1 (BVar None)) =
  Some ([(0, 0)], RF.GEq (LVar (0, 0)) (LVar (0, 0)),
    RF.DAtom 1 (LVar (0, 0)), conservativity_match).
Proof.
  unfold symbolic_prepare, symbolic_fresh, conservativity_match.
  cbn.
  rewrite StoreImpl.lookup_empty.
  cbn.
  rewrite StoreImpl.lookup_set_eq.
  reflexivity.
Qed.

(** После сопоставления производная равна замкнутому факту [P 0]. *)
Lemma conservativity_derived :
  RulePreparationSymbolicGeneralization.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x conservativity_match) closed_environment
    (RF.GEq (Cst 0) (Cst 0))
    (RF.GEq (LVar (0, 0)) (LVar (0, 0)))
    (RF.DAtom 1 (LVar (0, 0))) [(0, 0)] [] =
  RF.DAtom 1 (Cst 0).
Proof.
  unfold RulePreparationSymbolicGeneralization.symbolic_derived, conservativity_match.
  cbn.
  rewrite StoreImpl.lookup_set_eq.
  reflexivity.
Qed.

(** Старое локальное условие внешнего правила выполняется в любом
    контексте: продолжение доказывается по ветви вложенного правила. *)
Lemma conservativity_r_local_old : forall B (env : environment B) ctx old level,
  local_symbolic_rule (RF.GEq (Cst 0) (Cst 0)) 1
    (RF.GEq (BVar None) (BVar None)) (RF.DAtom 1 (BVar None))
    (@RF.GOr B (RF.GAtom 1 (Cst 1)) conservativity_s) ctx env old level.
Proof.
  intros B env ctx old level.
  unfold local_symbolic_rule.
  intros. cbn [conservativity_s].
  apply U_or_r. apply U_and; [apply U_true|].
  apply U_implies. apply U_true.
Qed.

(** Старое локальное условие вложенного правила тривиально. *)
Lemma conservativity_s_local_old : forall B (env : environment B) ctx old level,
  local_symbolic_rule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue
    ctx env old level.
Proof.
  intros B env ctx old level.
  unfold local_symbolic_rule. intros. cbn. apply U_true.
Qed.

(** Факт под произвольным конечным телескопом; голова не ограничивается. *)
Inductive conservativity_spine : forall B, RF.clause B -> Prop :=
| conservativity_spine_atom : forall B p (t : term B),
    conservativity_spine B (RF.DAtom p t)
| conservativity_spine_forall : forall B (d : RF.clause (option B)),
    conservativity_spine (option B) d ->
    conservativity_spine B (RF.DForall d).

(** Подстановка сохраняет форму телескопа факта. *)
Lemma conservativity_spine_subst : forall B (d : RF.clause B),
  conservativity_spine B d -> forall sigma,
  conservativity_spine B (RD.sigma_subst_clause sigma d).
Proof.
  intros B d H. induction H; intro sigma; simpl; constructor; auto.
Qed.

(** Закрытие одного имени сохраняет форму телескопа факта. *)
Lemma conservativity_spine_close : forall B (d : RF.clause B),
  conservativity_spine B d -> forall x sh ms,
  conservativity_spine (option B) (RD.closeCen x sh ms d).
Proof.
  intros B d H. induction H; intros x sh ms; simpl; constructor; auto.
Qed.

(** Закрытие списка имён добавляет только всеобщие кванторы. *)
Lemma conservativity_spine_close_many : forall xs B (d : RF.clause B),
  conservativity_spine B d ->
  conservativity_spine B (RD.close_many xs d).
Proof.
  induction xs as [|x xs IH]; intros B d H.
  - exact H.
  - cbn [RD.close_many fold_right]. constructor. unfold RD.close_body.
    apply conservativity_spine_close. now apply IH.
Qed.

(** Любая символическая производная телескопа факта остаётся телескопом
    факта независимо от окружения, сопоставления и решений. *)
Lemma conservativity_spine_derived : forall B theta matching
    (env : environment B) q a (d : RF.clause B) vs ctx,
  conservativity_spine B d ->
  conservativity_spine B (SG.symbolic_derived theta matching env q a d vs ctx).
Proof.
  intros B theta matching env q a d vs ctx H.
  unfold SG.symbolic_derived.
  apply conservativity_spine_close_many.
  apply conservativity_spine_subst. now apply conservativity_spine_subst.
Qed.

(** Вычислимое распознавание факта под произвольным числом кванторов. *)
Fixpoint conservativity_spine_test {B} (d : RF.clause B) : bool :=
  match d with
  | RF.DAtom _ _ => true
  | RF.DForall body => conservativity_spine_test body
  | _ => false
  end.

(** Индуктивная форма распознаётся вычислимой проверкой. *)
Lemma conservativity_spine_test_sound : forall B (d : RF.clause B),
  conservativity_spine B d -> conservativity_spine_test d = true.
Proof.
  intros B d H. induction H; simpl; auto.
Qed.

(** Признак упакованной производной формулы. *)
Definition conservativity_spine_formula (f : symbolic_formula) : bool :=
  match f with
  | Symbolic_goal _ _ => false
  | Symbolic_clause _ d => conservativity_spine_test d
  end.

(** Непосредственные подформулы телескопа факта имеют ту же форму. *)
Lemma conservativity_spine_child : forall parent child,
  symbolic_child parent child ->
  conservativity_spine_formula parent = true ->
  conservativity_spine_formula child = true.
Proof.
  intros parent child Child. destruct Child; simpl; try discriminate; auto.
Qed.

(** Конечное исходное дерево подформул. *)
Inductive conservativity_source : symbolic_formula -> Prop :=
| conservativity_source_root :
    conservativity_source (Symbolic_goal Empty_set (@conservativity_r Empty_set))
| conservativity_source_child : forall parent child,
    conservativity_source parent -> symbolic_child parent child ->
    conservativity_source child.

(** Вычислимый список непосредственных подформул полного синтаксиса. *)
Definition conservativity_children (f : symbolic_formula) : list symbolic_formula :=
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

(** Каждая непосредственная подформула входит в вычисленный список. *)
Lemma conservativity_child_in_children : forall parent child,
  symbolic_child parent child -> In child (conservativity_children parent).
Proof. intros parent child H. destruct H; simpl; auto. Qed.

(** Все исходные узлы, включая посылку в типе с дополнительным связующим. *)
Definition conservativity_source_nodes : list symbolic_formula :=
  [Symbolic_goal Empty_set (@conservativity_r Empty_set);
   Symbolic_goal Empty_set (RF.GEq (Cst 0) (Cst 0));
   Symbolic_goal (option Empty_set) (RF.GEq (BVar None) (BVar None));
   Symbolic_clause (option Empty_set) (RF.DAtom 1 (BVar None));
   Symbolic_goal Empty_set
     (RF.GOr (RF.GAtom 1 (Cst 1)) (@conservativity_s Empty_set));
   Symbolic_goal Empty_set (RF.GAtom 1 (Cst 1));
   Symbolic_goal Empty_set (@conservativity_s Empty_set);
   Symbolic_goal Empty_set RF.GTrue;
   Symbolic_clause Empty_set (RF.DAtom 0 (Cst 0))].

(** Перечисление замкнуто по непосредственным подформулам. *)
Lemma conservativity_nodes_closed : forall f child,
  In f conservativity_source_nodes -> symbolic_child f child ->
  In child conservativity_source_nodes.
Proof.
  intros f child Member Child.
  apply conservativity_child_in_children in Child.
  unfold conservativity_source_nodes in Member.
  repeat destruct Member as [E|Member]; try contradiction;
    subst f; cbn [conservativity_children conservativity_r conservativity_s]
      in Child;
    repeat destruct Child as [E|Child]; try contradiction;
    subst child; unfold conservativity_source_nodes, conservativity_r,
      conservativity_s; simpl; auto 20.
Qed.

(** Исходное дерево включено в явный конечный список. *)
Lemma conservativity_source_complete : forall f,
  conservativity_source f -> In f conservativity_source_nodes.
Proof.
  intros f H. induction H.
  - unfold conservativity_source_nodes. simpl; auto.
  - eapply conservativity_nodes_closed; eauto.
Qed.

(** При успешной подготовке открытое заключение любого узла исходного
    дерева остаётся фактом под кванторами. *)
Definition conservativity_prepared_obligation (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      forall env : environment B,
      (match g in RF.goal C return environment C -> Prop with
       | RF.GRule q n a d _ => fun env =>
           forall old level initial vs a' d' matching,
           symbolic_prepare old level initial env q n a d =
             Some (vs, a', d', matching) ->
           conservativity_spine _ d'
       | _ => fun _ => True
       end) env
  | _ => True
  end.

(** Оба исходных правила имеют атомарное заключение после подготовки. *)
Lemma conservativity_source_prepared : forall f,
  conservativity_source f -> conservativity_prepared_obligation f.
Proof.
  intros f Source. apply conservativity_source_complete in Source.
  unfold conservativity_source_nodes in Source.
  repeat destruct Source as [E|Source]; try contradiction; subst f;
    cbn [conservativity_prepared_obligation conservativity_r conservativity_s];
    try (intros; exact I).
  all: intros env old level initial vs a' d' matching Prepare;
    unfold symbolic_prepare in Prepare; cbn zeta in Prepare;
    match type of Prepare with
    | context [match ?result with Some _ => _ | None => _ end] =>
        destruct result eqn:Matched
    end; try discriminate; inversion Prepare; subst;
    cbn [RI.open_telescope_clause RI.open_clause RI.rename_open_clause];
    constructor.
Qed.

(** Любая достижимая формула является исходным узлом либо производным
    телескопом факта; дополнительные правила не возникают. *)
Lemma conservativity_reachable_classification : forall f,
  symbolic_reachable (@conservativity_r Empty_set) [] f ->
  conservativity_source f \/ conservativity_spine_formula f = true.
Proof.
  intros f Reach. induction Reach.
  - left. constructor.
  - contradiction.
  - destruct IHReach as [Source|Spine].
    + left. eapply conservativity_source_child; eauto.
    + right. eapply conservativity_spine_child; eauto.
  - destruct IHReach as [Source|Spine].
    + right. simpl. apply conservativity_spine_test_sound.
      apply conservativity_spine_derived.
      pose proof (conservativity_source_prepared _ Source) as P.
      cbn [conservativity_prepared_obligation] in P.
      eapply P; eauto.
    + discriminate Spine.
Qed.

(** Локальная старая обязанность упакованной формулы. *)
Definition conservativity_old_obligation (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      forall ctx old level (env : environment B),
      (match g in RF.goal C return environment C -> Prop with
       | RF.GRule q n a d k => fun env =>
           local_symbolic_rule q n a d k ctx env old level
       | _ => fun _ => True
       end) env
  | _ => True
  end.

(** Оба исходных узла [GRule] удовлетворяют старой локальной обязанности. *)
Lemma conservativity_source_old : forall f,
  conservativity_source f -> conservativity_old_obligation f.
Proof.
  intros f Source. apply conservativity_source_complete in Source.
  unfold conservativity_source_nodes in Source.
  repeat destruct Source as [E|Source]; try contradiction; subst f;
    cbn [conservativity_old_obligation conservativity_r conservativity_s];
    try (intros; exact I).
  - intros. apply conservativity_r_local_old.
  - intros. apply conservativity_s_local_old.
Qed.

(** Старый глобальный символический инвариант для пустой программы. *)
Theorem conservativity_symbolic_invariant :
  symbolic_invariant (@conservativity_r Empty_set) [].
Proof.
  unfold symbolic_invariant.
  intros B q n a d k ctx env old level Reach Context CW EW GW.
  destruct (conservativity_reachable_classification _ Reach) as [Source|Spine].
  - pose proof (conservativity_source_old _ Source) as Old.
    cbn [conservativity_old_obligation] in Old.
    exact (Old ctx old level env).
  - discriminate Spine.
Qed.

(** Начальное состояние содержит пустое хранилище и счётчик нуль. *)
Definition conservativity_initial : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Пустое начальное состояние корректно. *)
Lemma conservativity_initial_wf : RS.state_wf conservativity_initial.
Proof.
  unfold RS.state_wf, fresh_state, store_below, store_normalizes,
    scoped_store, conservativity_initial. simpl.
  split.
  - intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
  - split; intros x t Lookup; rewrite StoreImpl.lookup_empty in Lookup;
      discriminate.
Qed.

(** Начальный лист корректен на нулевой границе. *)
Lemma conservativity_initial_leaf_wf :
  RS.leaf_wf [] closed_environment 0 (@conservativity_r Empty_set)
    conservativity_initial.
Proof.
  unfold RS.leaf_wf. split; [apply conservativity_initial_wf|].
  split; [constructor|]. split; [intros []|].
  cbn [conservativity_r conservativity_s RF.goal_wf RF.clause_wf
    PureFormulas.formula_term_wf]. tauto.
Qed.

(** Нормализация не меняет логическое имя, отсутствующее в хранилище. *)
Lemma conservativity_normal_fresh : forall s (S : store_normalizes s) v,
  StoreImpl.lookup v s = None -> normal_form s S (LVar v) = LVar v.
Proof.
  intros s S v H. apply (proj1 (normal_iff_normal_form s S _ _)).
  constructor. constructor. exact H.
Qed.

(** Реальная подготовка внешнего правила сопоставляет оба вхождения
    свежей переменной с одной и той же константой. *)
Lemma conservativity_real_prepare_r : forall B (env : environment B) level s
    (S : store_normalizes (store s)),
  store_below (next_id s) (store s) ->
  RP.prepare level s S env (RF.GEq (Cst 0) (Cst 0)) 1
    (RF.GEq (BVar None) (BVar None)) (RF.DAtom 1 (BVar None)) =
  Some ([(next_id s, level)],
    RF.GEq (LVar (next_id s, level)) (LVar (next_id s, level)),
    RF.DAtom 1 (LVar (next_id s, level)),
    StoreImpl.set (next_id s, level) (Cst 0) StoreImpl.empty,
    {| store := store s; next_id := Datatypes.S (next_id s) |}).
Proof.
  intros B env level s Sn Below.
  assert (Fresh : StoreImpl.lookup (next_id s, level) (store s) = None).
  { destruct (StoreImpl.lookup (next_id s, level) (store s)) as [t|] eqn:E;
      [|reflexivity].
    exfalso. destruct (Below _ _ E) as [H _]. simpl in H. lia. }
  unfold RP.prepare, RP.match_closed_goals.
  cbn [RP.allocate_fresh RI.open_telescope_goal RI.open_telescope_clause
    RI.open_goal RI.open_clause RI.rename_open_goal RI.rename_open_clause
    RI.rename_open_term RP.close_goal RP.subst_binders_goal
    RP.subst_binders_clause RP.subst_binders_term RP.norm_goal RP.norm_clause
    RP.norm_term RP.norm_var].
  cbv beta iota zeta delta [fst snd hd map lift_runtime
    RP.subst_binders_term RP.norm_term RP.norm_var].
  rewrite (conservativity_normal_fresh _ Sn _ Fresh).
  unfold MS.match_goal_full, MS.build_gpair, MS.match_gpair, MS.env_opening.
  cbn. rewrite StoreImpl.lookup_empty.
  destruct (Nat.eq_dec (next_id s) (next_id s)); [|contradiction].
  destruct (Nat.eq_dec level level); [|contradiction].
  cbn. rewrite StoreImpl.lookup_set_eq. reflexivity.
Qed.

(** Подготовка вложенного правила не выделяет имён и всегда успешна. *)
Lemma conservativity_real_prepare_s : forall B (env : environment B) level s
    (S : store_normalizes (store s)),
  RP.prepare level s S env RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) =
    Some ([], RF.GTrue, RF.DAtom 0 (Cst 0), StoreImpl.empty, s).
Proof. intros. reflexivity. Qed.

(** После любого нормализуемого ответа внешняя производная равна [P 0]. *)
Lemma conservativity_real_derive_r : forall B (env : environment B) s
    (S : store_normalizes (store s)) v ctx,
  RD.derive_ctx s S env (RF.GEq (Cst 0) (Cst 0))
    (RF.GEq (LVar v) (LVar v)) (RF.DAtom 1 (LVar v)) [v]
    (StoreImpl.set v (Cst 0) StoreImpl.empty) ctx =
  RF.DAtom 1 (Cst 0).
Proof.
  intros B env s Sn v ctx.
  unfold RD.derive_ctx, RD.derive, store_lookup_instance.
  cbv beta iota zeta delta [RD.goal_free_norm RD.clause_free_norm
    RD.term_free_norm RD.list_minus app filter RD.sigma_subst_clause
    solution_term].
  rewrite StoreImpl.lookup_set_eq.
  reflexivity.
Qed.

(** Производная вложенного правила равна замкнутому факту [H 0]. *)
Lemma conservativity_real_derive_s : forall B (env : environment B) s
    (S : store_normalizes (store s)) ctx,
  RD.derive_ctx s S env RF.GTrue RF.GTrue (RF.DAtom 0 (Cst 0))
    [] StoreImpl.empty ctx = RF.DAtom 0 (Cst 0).
Proof. intros. reflexivity. Qed.

(** Точные две формы достижимых конструкций [rule]. *)
Definition conservativity_rule_shape {B} (q : RF.goal B) (n : nat) :
    RF.goal (RF.binders n B) -> RF.clause (RF.binders n B) ->
    RF.goal B -> Prop :=
  match n as m return RF.goal (RF.binders m B) ->
      RF.clause (RF.binders m B) -> RF.goal B -> Prop with
  | 0 => fun a d k =>
      q = RF.GTrue /\ a = RF.GTrue /\ d = RF.DAtom 0 (Cst 0) /\ k = RF.GTrue
  | 1 => fun a d k =>
      q = RF.GEq (Cst 0) (Cst 0) /\
      a = RF.GEq (BVar None) (BVar None) /\
      d = RF.DAtom 1 (BVar None) /\
      k = RF.GOr (RF.GAtom 1 (Cst 1)) conservativity_s
  | _ => fun _ _ _ => False
  end.

(** Активные цели состоят из равенств, истины, атомов, дизъюнкций и
    двух фиксированных конструкций правила. *)
Fixpoint conservativity_goal_shape {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAtom _ _ | RF.GEq _ _ | RF.GTrue => True
  | RF.GOr a b => conservativity_goal_shape a /\ conservativity_goal_shape b
  | RF.GRule q n a d k => conservativity_rule_shape q n a d k
  | _ => False
  end.

(** Активные программные формулы являются фактами. *)
Definition conservativity_clause_shape {B} (d : RF.clause B) : Prop :=
  match d with RF.DAtom _ _ => True | _ => False end.

(** Каждый элемент активного контекста является фактом. *)
Definition conservativity_context_shape (ctx : RF.context) : Prop :=
  Forall (fun c => conservativity_clause_shape (RF.closure_clause c)) ctx.

(** Сохранённое продолжение фиксирует результат соответствующей подготовки. *)
Definition conservativity_cont_shape (k : RS.rule_continuation) : Prop :=
  conservativity_context_shape (RS.rr_context k) /\
  ((RS.rr_query k = RF.GTrue /\
    RS.rr_open_premise k = RF.GTrue /\
    RS.rr_open_conclusion k = RF.DAtom 0 (Cst 0) /\
    RS.rr_fresh k = [] /\ RS.rr_match_store k = StoreImpl.empty /\
    RS.rr_continuation k = RF.GTrue) \/
   (exists v,
    RS.rr_query k = RF.GEq (Cst 0) (Cst 0) /\
    RS.rr_open_premise k = RF.GEq (LVar v) (LVar v) /\
    RS.rr_open_conclusion k = RF.DAtom 1 (LVar v) /\
    RS.rr_fresh k = [v] /\
    RS.rr_match_store k = StoreImpl.set v (Cst 0) StoreImpl.empty /\
    RS.rr_continuation k =
      RF.GOr (RF.GAtom 1 (Cst 1)) conservativity_s)).

(** Форма активного дерева и сохранённых продолжений реального поиска. *)
Fixpoint conservativity_tree_shape (t : RS.search_tree) : Prop :=
  match t with
  | RS.RLeaf ctx _ _ g _ =>
      conservativity_context_shape ctx /\ conservativity_goal_shape g
  | RS.RSelect ctx rest _ _ _ _ =>
      conservativity_context_shape ctx /\ conservativity_context_shape rest
  | RS.RBackchain ctx _ _ d _ _ _ =>
      conservativity_context_shape ctx /\ conservativity_clause_shape d
  | RS.RPrepare ctx _ _ q n a d k _ =>
      conservativity_context_shape ctx /\ conservativity_rule_shape q n a d k
  | RS.RSum lhs rhs => conservativity_tree_shape lhs /\ conservativity_tree_shape rhs
  | RS.RProduct _ _ => False
  | RS.RRuleProduct lhs k =>
      conservativity_tree_shape lhs /\ conservativity_cont_shape k
  end.

(** Начальное дерево имеет требуемую форму. *)
Lemma conservativity_initial_tree_shape :
  conservativity_tree_shape
    (RS.RLeaf [] closed_environment 0 (@conservativity_r Empty_set)
      conservativity_initial).
Proof.
  cbn [conservativity_tree_shape conservativity_context_shape
    conservativity_goal_shape conservativity_r conservativity_rule_shape].
  repeat constructor.
Qed.

(** Продолжение после ответа сохраняет форму как внешнего, так и
    вложенного правила. *)
Lemma conservativity_resume_shape : forall k s
    (S : store_normalizes (store s)),
  conservativity_cont_shape k -> conservativity_tree_shape (RS.resume_rule k s S).
Proof.
  intros [ctx B env level q a d vs sigma k] s Sn Shape.
  unfold conservativity_cont_shape in Shape. cbn in Shape.
  destruct Shape as [Ctx [Sshape|[v Rshape]]].
  - destruct Sshape as [-> [-> [-> [-> [-> ->]]]]].
    unfold RS.resume_rule.
    cbv beta iota zeta delta [RS.rr_context RS.rr_binders RS.rr_env RS.rr_level
      RS.rr_query RS.rr_open_premise RS.rr_open_conclusion RS.rr_fresh
      RS.rr_match_store RS.rr_continuation].
    rewrite conservativity_real_derive_s.
    split; [|exact I].
    unfold conservativity_context_shape in *. constructor; [exact I|exact Ctx].
  - destruct Rshape as [-> [-> [-> [-> [-> ->]]]]].
    unfold RS.resume_rule.
    cbv beta iota zeta delta [RS.rr_context RS.rr_binders RS.rr_env RS.rr_level
      RS.rr_query RS.rr_open_premise RS.rr_open_conclusion RS.rr_fresh
      RS.rr_match_store RS.rr_continuation].
    rewrite conservativity_real_derive_r.
    split.
    + unfold conservativity_context_shape in *. constructor; [exact I|exact Ctx].
    + cbn [conservativity_goal_shape conservativity_s conservativity_rule_shape].
      repeat constructor.
Qed.

(** Один переход структурно корректного дерева сохраняет форму. *)
Lemma conservativity_step_shape : forall t lab next,
  RS.step t lab next ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
  conservativity_tree_shape t ->
  match next with
  | RS.RStop => True
  | RS.RRunning t' => conservativity_tree_shape t'
  end.
Proof.
  intros t lab next Step. induction Step; intros bound Structural Shape;
    cbn [conservativity_tree_shape conservativity_goal_shape
      conservativity_clause_shape RuleSearchInvariants.tree_structural] in *;
    try tauto.
  - destruct Shape as [Ctx Form].
    destruct n as [|[|n]]; cbn [conservativity_rule_shape] in Form;
      try contradiction.
    + destruct Form as [-> [-> [-> ->]]].
      rewrite conservativity_real_prepare_s in H.
      inversion H; subst vs a' d' sigma s'.
      split.
      * split; [exact Ctx|exact I].
      * unfold conservativity_cont_shape. cbn. split; [exact Ctx|].
        left. repeat split; reflexivity.
    + destruct Form as [-> [-> [-> ->]]].
      unfold RS.prepare_wf, RS.leaf_wf in Structural.
      destruct Structural as [[State _] _].
      rewrite (conservativity_real_prepare_r B env level s S (proj1 State)) in H.
      inversion H; subst vs a' d' sigma s'.
      split.
      * split; [exact Ctx|exact I].
      * unfold conservativity_cont_shape. cbn. split; [exact Ctx|].
        right. exists (next_id s, level). repeat split; reflexivity.
  - destruct Shape as [Ctx Remaining].
    unfold conservativity_context_shape in Remaining.
    inversion Remaining; subst. cbn in *. tauto.
  - destruct Structural as [L R]. destruct Shape as [Lshape Rshape].
    split; [exact Rshape|]. eapply IHStep; eassumption.
  - destruct Structural as [inner [Le [L K]]].
    destruct Shape as [Lshape Kshape]. split; [|exact Kshape].
    eapply IHStep; eassumption.
  - destruct Shape as [_ Kshape]. now apply conservativity_resume_shape.
  - destruct Structural as [inner [Le [L K]]].
    destruct Shape as [Lshape Kshape]. split.
    + now apply conservativity_resume_shape.
    + split; [|exact Kshape]. eapply IHStep; eassumption.
Qed.

(** Конечная достижимость сохраняет форму и структурную корректность. *)
Lemma conservativity_reaches_shape : forall t u,
  RS.tree_reaches t u ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
  conservativity_tree_shape t ->
  RuleSearchInvariants.tree_structural bound u /\ conservativity_tree_shape u.
Proof.
  intros t u Reach. induction Reach; intros bound Structural Shape.
  - auto.
  - apply IHReach.
    + exact (proj1 (RuleSearchInvariants.structural_step
        t l (RS.RRunning u) bound Structural H)).
    + exact (conservativity_step_shape t l (RS.RRunning u) H bound
        Structural Shape).
Qed.

(** Активное поддерево наследует форму с собственной внутренней границей. *)
Lemma conservativity_active_shape : forall t sub,
  active_subtree t sub ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
  conservativity_tree_shape t ->
  exists inner, RuleSearchInvariants.tree_structural inner sub /\
    conservativity_tree_shape sub.
Proof.
  intros t sub Active. induction Active; intros bound Structural Shape.
  - exists bound. auto.
  - cbn [RuleSearchInvariants.tree_structural conservativity_tree_shape] in *.
    eapply (IHActive bound); tauto.
  - cbn [RuleSearchInvariants.tree_structural conservativity_tree_shape] in *.
    eapply (IHActive bound); tauto.
  - cbn [conservativity_tree_shape] in Shape. contradiction.
  - cbn [RuleSearchInvariants.tree_structural conservativity_tree_shape] in *.
    destruct Structural as [inner [_ [Left _]]]. destruct Shape as [LeftS _].
    eapply (IHActive inner); eassumption.
Qed.

(** Всякая достижимая активная подготовка действительно успешна. *)
Theorem conservativity_reachable_prepare_succeeds :
  forall u B ctx (env : environment B) level q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (S : store_normalizes (store s)),
  RS.tree_reaches
    (RS.RLeaf [] closed_environment 0 (@conservativity_r Empty_set)
      conservativity_initial) u ->
  active_subtree u (RS.RPrepare ctx env level q n a d k s) ->
  exists vs a' d' sigma prepared,
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared).
Proof.
  intros u B ctx env level q n a d k s Sn Reach Active.
  assert (Root : RuleSearchInvariants.tree_structural 0
    (RS.RLeaf [] closed_environment 0 (@conservativity_r Empty_set)
      conservativity_initial)).
  { cbn [RuleSearchInvariants.tree_structural].
    split; [apply conservativity_initial_leaf_wf|simpl; lia]. }
  destruct (conservativity_reaches_shape _ _ Reach 0 Root
    conservativity_initial_tree_shape) as [Struct Shape].
  destruct (conservativity_active_shape _ _ Active 0 Struct Shape)
    as [inner [W F]].
  cbn [RuleSearchInvariants.tree_structural RS.prepare_wf RS.leaf_wf] in W.
  cbn [conservativity_tree_shape] in F. destruct F as [_ Form].
  destruct n as [|[|n]]; cbn [conservativity_rule_shape] in Form;
    try contradiction.
  - destruct Form as [-> [-> [-> ->]]].
    do 5 eexists. apply conservativity_real_prepare_s.
  - destruct Form as [-> [-> [-> ->]]].
    destruct W as [[State _] _].
    do 5 eexists. exact (conservativity_real_prepare_r B env level s Sn
      (proj1 State)).
Qed.

(** Исходное условие сопоставления выполнено без усиления и без
    предположения о наличии ответа. *)
Theorem conservativity_initial_matching_well_formed :
  matching_well_formed
    (RS.RLeaf [] closed_environment 0 (@conservativity_r Empty_set)
      conservativity_initial).
Proof.
  intros u B ctx env level q n a d k s Sn Reach Active rho Scoped Model Uniform.
  eapply conservativity_reachable_prepare_succeeds; eassumption.
Qed.

(** Состояние после выделения единственного свежего имени правила [R]. *)
Definition conservativity_allocated : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Выделение имени не меняет пустое хранилище. *)
Lemma conservativity_allocated_normal :
  store_normalizes (store conservativity_allocated).
Proof.
  exact (proj1 (proj2 conservativity_initial_wf)).
Qed.

(** Замыкание факта [P 0] в продолжении внешнего правила. *)
Definition conservativity_rule_fact : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 1 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Замыкание факта [H 0] в продолжении вложенного правила. *)
Definition conservativity_nested_fact : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 0 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Равные константы унифицируются без изменения выделенного состояния. *)
Lemma conservativity_allocated_unify_equal :
  Unification.unify [(Cst 0, Cst 0)] conservativity_allocated
    (Some conservativity_allocated).
Proof.
  split.
  - apply Unification.store_normalizes_normal_work.
    exact conservativity_allocated_normal.
  - eapply Unification.Unify_walk; [constructor|constructor|].
    apply Unification.Unify_equal. constructor.
Qed.

(** Различные константы не унифицируются в выделенном состоянии. *)
Lemma conservativity_allocated_unify_distinct :
  Unification.unify [(Cst 0, Cst 1)] conservativity_allocated None.
Proof.
  split.
  - apply Unification.store_normalizes_normal_work.
    exact conservativity_allocated_normal.
  - eapply Unification.Unify_walk; [constructor|constructor|].
    apply Unification.Unify_clash. constructor. discriminate.
Qed.

(** Конечная фактическая трасса выдаёт ответ через вложенное правило;
    шаги суммы явно учитывают чередование с неуспешной ветвью [P 1]. *)
Theorem conservativity_emits_allocated :
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf [] closed_environment 0 (@conservativity_r Empty_set)
      conservativity_initial) conservativity_allocated.
Proof.
  unfold conservativity_r.
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RS.Step_rule_enter.
  - eapply RuleReductionSyntacticTrace.Emits_step.
    + eapply RS.Step_prepare_success
        with (S := proj1 (proj2 conservativity_initial_wf)).
      pose proof (conservativity_real_prepare_r Empty_set closed_environment 0
        conservativity_initial (proj1 (proj2 conservativity_initial_wf))
        (proj1 conservativity_initial_wf)) as Prepare.
      exact Prepare.
    + eapply RuleReductionSyntacticTrace.Emits_step.
      * eapply RS.Step_rule_product_answer_stop
          with (S := conservativity_allocated_normal).
        eapply RS.Step_eq_success; [reflexivity|reflexivity|].
        apply conservativity_allocated_unify_equal.
      * unfold RS.resume_rule.
        cbn [RS.rr_context RS.rr_binders RS.rr_env RS.rr_level
          RS.rr_query RS.rr_open_premise RS.rr_open_conclusion RS.rr_fresh
          RS.rr_match_store RS.rr_continuation].
        rewrite conservativity_real_derive_r.
        change (RuleReductionSyntacticTrace.emits
          (RS.RLeaf [conservativity_rule_fact] closed_environment 0
            (RF.GOr (RF.GAtom 1 (Cst 1)) conservativity_s)
            conservativity_allocated) conservativity_allocated).
        eapply RuleReductionSyntacticTrace.Emits_step.
        -- apply RS.Step_or.
        -- eapply RuleReductionSyntacticTrace.Emits_step.
           ++ apply RS.Step_sum_more. eapply RS.Step_atom. reflexivity.
           ++ unfold conservativity_s at 1.
              eapply RuleReductionSyntacticTrace.Emits_step.
              ** apply RS.Step_sum_more. apply RS.Step_rule_enter.
              ** eapply RuleReductionSyntacticTrace.Emits_step.
                 --- apply RS.Step_sum_more. apply RS.Step_select_cons.
                 --- eapply RuleReductionSyntacticTrace.Emits_step.
                     +++ apply RS.Step_sum_more.
                         eapply RS.Step_prepare_success
                           with (S := conservativity_allocated_normal).
                         apply conservativity_real_prepare_s.
                     +++ eapply RuleReductionSyntacticTrace.Emits_step.
                         *** apply RS.Step_sum_more.
                             apply RS.Step_sum_stop.
                             unfold conservativity_rule_fact.
                             eapply RS.Step_back_atom_failure; [reflexivity|].
                             apply conservativity_allocated_unify_distinct.
                         *** eapply RuleReductionSyntacticTrace.Emits_step.
                             { apply RS.Step_sum_more.
                               eapply RS.Step_rule_product_answer_stop
                                 with (S := conservativity_allocated_normal).
                               apply RS.Step_true. }
                             unfold RS.resume_rule.
                             cbn [RS.rr_context RS.rr_binders
                               RS.rr_env RS.rr_level RS.rr_query
                               RS.rr_open_premise RS.rr_open_conclusion
                               RS.rr_fresh RS.rr_match_store RS.rr_continuation].
                             rewrite conservativity_real_derive_s.
                             eapply RuleReductionSyntacticTrace.Emits_step.
                             { apply RS.Step_sum_stop. apply RS.Step_select_nil. }
                             apply RuleReductionSyntacticTrace.Emits_answer
                               with (next := RS.RStop).
                             apply RS.Step_true.
Qed.

(** Помеченный исходный закон внешнего правила. *)
Definition conservativity_law : marked_closure :=
  {| marked_binders := Empty_set;
     marked_body := MDForall
       (MDImplies (MGEq (BVar None) (BVar None)) 1 (BVar None));
     marked_env := closed_environment |}.

(** Исходное продолжение выводится с рангом нуль, подставляя [1]
    во всеобщий закон и выбирая левую ветвь дизъюнкции. *)
Lemma conservativity_source_continuation :
  exists h, ranked_uniform h 0 0 0 [conservativity_law]
    Empty_set closed_environment
    (marked_translate_goal
      (RF.GOr (RF.GAtom 1 (Cst 1)) (@conservativity_s Empty_set))).
Proof.
  cbn [marked_translate_goal].
  eexists. apply RU_or_l. eapply RU_atom.
  - left. reflexivity.
  - cbn [conservativity_law]. eapply RUB_forall with (witness := Cst 1).
    + unfold proof_term, ids_below. cbn. tauto.
    + apply RUB_rule; [reflexivity|]. apply RU_eq. reflexivity.
  Unshelve. all: exact 0.
Qed.

(** При любом ограничении и любой высоте факт [P 0] не выводит [P 1]. *)
Lemma conservativity_atom_not_ranked : forall h r bound level B
    (env : environment B),
  ~ ranked_uniform h r bound level [conservativity_fact]
      B env (MGAtom 1 (Cst 1)).
Proof.
  intros h r bound level B env H.
  inversion H; subst.
  match goal with
  | I : In _ [_] |- _ => simpl in I; destruct I as [E|E];
      [subst | contradiction]
  end.
  match goal with
  | E : existT _ _ ?t = existT _ _ (Cst 1) |- _ =>
      let T := fresh "T" in
      pose proof (f_equal
        (fun z : {X : Type & term X} =>
           match z with existT _ _ (Cst n) => Some n | _ => None end) E) as T;
      destruct t; simpl in T; try discriminate; inversion T; subst
  end.
  unfold conservativity_fact in H10. simpl in H10.
  inversion H10; subst.
  match goal with
  | E : existT _ _ ?t = existT _ _ (Cst 0) |- _ =>
      let T := fresh "T" in
      pose proof (f_equal
        (fun z : {X : Type & term X} =>
           match z with existT _ _ (Cst n) => Some n | _ => None end) E) as T;
      destruct t; simpl in T; try discriminate; inversion T; subst
  end.
  discriminate.
Qed.

(** Выбор вложенного правила обязательно даёт положительный ранг. *)
Lemma conservativity_s_not_rank_zero : forall h bound level,
  ~ ranked_uniform h 0 bound level [conservativity_fact]
      Empty_set closed_environment
      (marked_translate_goal (@conservativity_s Empty_set)).
Proof.
  intros h bound level H.
  cbn [conservativity_s marked_translate_goal] in H.
  inversion H; subst; simpl in *; discriminate.
Qed.

(** Синтаксический признак целей, для которых обе альтернативы плохи:
    атом [P 1] не соответствует факту, помеченная конъюнкция требует
    положительного ранга, а дизъюнкция наследует оба препятствия. *)
Fixpoint conservativity_bad {B} (g : marked_goal B) : Prop :=
  match g with
  | MGAtom 1 (Cst 1) => True
  | MGAnd true _ _ => True
  | MGOr a b => conservativity_bad a /\ conservativity_bad b
  | _ => False
  end.

(** Все цели с этим признаком недоказуемы при нулевом ранге. *)
Lemma conservativity_bad_not_ranked :
  forall h r bound level ctx B (env : environment B) g,
  ranked_uniform h r bound level ctx B env g ->
  ctx = [conservativity_fact] -> r = 0 -> conservativity_bad g -> False.
Proof.
  intros h r bound level ctx B env g H.
  induction H; intros Context Rank Bad; cbn [conservativity_bad] in Bad;
    try contradiction.
  - destruct tag; cbn [conjunction_rank] in Rank; [discriminate|contradiction].
  - destruct Bad as [A _]. eapply IHranked_uniform; eauto.
  - destruct Bad as [_ A]. eapply IHranked_uniform; eauto.
  - destruct p as [|[|p]]; try contradiction.
    destruct t; try contradiction.
    destruct n0 as [|[|n0]]; try contradiction.
    subst d.
    eapply conservativity_atom_not_ranked.
    eapply RU_atom; eassumption.
Qed.

(** При любых высоте и границе продолжение из производного факта не имеет
    вывода ранга нуль. *)
Theorem conservativity_continuation_not_rank_zero : forall h bound level,
  ~ ranked_uniform h 0 bound level [conservativity_fact]
      Empty_set closed_environment
      (marked_translate_goal
        (RF.GOr (RF.GAtom 1 (Cst 1)) (@conservativity_s Empty_set))).
Proof.
  intros h bound level H.
  eapply conservativity_bad_not_ranked; [exact H|reflexivity|reflexivity|].
  cbn [marked_translate_goal conservativity_s conservativity_bad]. auto.
Qed.

(** Внешнее правило нарушает широкое локальное условие на тождественной
    подстановке и пустом контексте. *)
Theorem conservativity_r_not_local_wide :
  ~ ranked_symbolic_local_wide (RF.GEq (Cst 0) (Cst 0)) 1
    (RF.GEq (BVar None) (BVar None)) (RF.DAtom 1 (BVar None))
    (RF.GOr (RF.GAtom 1 (Cst 1)) (@conservativity_s Empty_set))
    [] closed_environment 0 0.
Proof.
  intro Local.
  unfold ranked_symbolic_local_wide in Local.
  assert (CW : RF.context_wf 0 0 []) by constructor.
  assert (EW : PureFormulas.environment_wf 0 0 closed_environment)
    by (intros []).
  assert (GW : RF.goal_wf 0 0 (@conservativity_r Empty_set)).
  { cbn [conservativity_r conservativity_s RF.goal_wf RF.clause_wf
      PureFormulas.formula_term_wf]. tauto. }
  unfold conservativity_r in GW.
  specialize (Local CW EW GW
    (fun x => LVar x) [(0, 0)]
    (RF.GEq (LVar (0, 0)) (LVar (0, 0))) (RF.DAtom 1 (LVar (0, 0)))
    conservativity_match scoped_identity conservativity_prepare).
  destruct conservativity_source_continuation as [hk Source].
  specialize (Local 0 0 1 0 0 0 hk 0 0
    (fun x => LVar x) (fun x => LVar x) (fun x => LVar x)).
  assert (Factor0 : RulePreparationSymbolicInterface.symbolic_factor 0
    (fun x => LVar x) (fun x => LVar x) (fun x => LVar x)).
  { intros x H. cbn in H. lia. }
  assert (Factor1 : RulePreparationSymbolicInterface.symbolic_factor 1
    (fun x => LVar x) (fun x => LVar x) (fun x => LVar x)).
  { intros x H. reflexivity. }
  assert (Query : ranked_uniform 0 0 0 0 [] Empty_set
    (solution_environment (fun x => LVar x) closed_environment)
    (MGEq (Cst 0) (Cst 0))).
  { apply RU_eq. reflexivity. }
  specialize (Local (le_n 0) (le_n 1)
    scoped_identity scoped_identity scoped_identity Factor0 Factor1
    (fun x => eq_refl) Query Query).
  cbn [marked_solution_context marked_solution_closure marked_translate_context
    marked_solution_goal marked_translate_goal marked_translate_clause
    marked_law marked_guard_close marked_guard] in Local.
  match type of Local with ?P -> _ => assert (Source' : P) end.
  {
    cbn [marked_solution_context marked_solution_closure marked_translate_context
      marked_solution_goal marked_translate_goal marked_translate_clause
      marked_law marked_guard_close marked_guard conservativity_s
      solution_term] in *.
    eapply (proj1 ranked_uniform_pointwise_mutual); [exact Source| |].
    - unfold marked_context_pointwise, conservativity_law.
      split; intros c [<-|[]]; eexists; split;
        [left; reflexivity | constructor; intros [] |
         left; reflexivity | constructor; intros []].
    - intros [].
  }
  specialize (Local Source').
  rewrite conservativity_derived in Local.
  destruct Local as [bound' [h [rank [_ [_ [R Output]]]]]].
  assert (rank = 0) by (cbn in R; lia). subst rank.
  eapply conservativity_continuation_not_rank_zero.
  eapply (proj1 ranked_uniform_pointwise_mutual); [exact Output| |].
  - cbn [marked_solution_context marked_solution_closure marked_translate_context
      marked_translate_clause marked_solution_clause solution_term].
    unfold marked_context_pointwise, conservativity_fact.
    split; intros c [<-|[]]; eexists; split;
      [left; reflexivity | constructor; intros [] |
       left; reflexivity | constructor; intros []].
  - intros [].
Qed.

(** Следовательно, глобальный широкий инвариант ложен уже в корне
    и при пустом символическом контексте. *)
Theorem conservativity_not_ranked_wide :
  ~ ranked_symbolic_invariant_wide (@conservativity_r Empty_set) [].
Proof.
  intro Wide. apply conservativity_r_not_local_wide.
  unfold ranked_symbolic_invariant_wide in Wide.
  eapply Wide.
  - apply Reach_root.
  - intros c H. contradiction.
  - constructor.
  - intros [].
  - cbn [conservativity_r conservativity_s RF.goal_wf RF.clause_wf
      PureFormulas.formula_term_wf]. tauto.
Qed.

(** Строгое разделение условий: корректный начальный лист с исходным
    символическим инвариантом и точным условием сопоставления выдаёт
    конечный ответ, но широкий ранговый инвариант на нём ложен.
    Завершение всех ветвей поиска здесь не утверждается. *)
Theorem conservativity_separation :
  RS.leaf_wf [] closed_environment 0 (@conservativity_r Empty_set)
    conservativity_initial /\
  symbolic_invariant (@conservativity_r Empty_set) [] /\
  matching_well_formed
    (RS.RLeaf [] closed_environment 0 (@conservativity_r Empty_set)
      conservativity_initial) /\
  RuleReductionSyntacticTrace.emits
    (RS.RLeaf [] closed_environment 0 (@conservativity_r Empty_set)
      conservativity_initial) conservativity_allocated /\
  ~ ranked_symbolic_invariant_wide (@conservativity_r Empty_set) [].
Proof.
  split; [exact conservativity_initial_leaf_wf|].
  split; [exact conservativity_symbolic_invariant|].
  split; [exact conservativity_initial_matching_well_formed|].
  split; [exact conservativity_emits_allocated|].
  exact conservativity_not_ranked_wide.
Qed.

(** Синтаксис продолжения действительно содержит именно эти две ветви.
    Две предыдущие леммы являются структурной частью контрпримера; они
    не доказывают ложность глобального инварианта. *)
Lemma conservativity_continuation_shape :
  marked_translate_goal
    (RF.GOr (RF.GAtom 1 (Cst 1)) (@conservativity_s Empty_set)) =
  MGOr (MGAtom 1 (Cst 1))
    (marked_translate_goal (@conservativity_s Empty_set)).
Proof.
  reflexivity.
Qed.

Print Assumptions conservativity_atom_not_ranked.
Print Assumptions conservativity_s_not_rank_zero.
Print Assumptions conservativity_continuation_shape.
Print Assumptions conservativity_prepare.
Print Assumptions conservativity_derived.
Print Assumptions conservativity_r_local_old.
Print Assumptions conservativity_s_local_old.
Print Assumptions conservativity_source_continuation.
Print Assumptions conservativity_bad_not_ranked.
Print Assumptions conservativity_continuation_not_rank_zero.
Print Assumptions conservativity_r_not_local_wide.
Print Assumptions conservativity_not_ranked_wide.
Print Assumptions conservativity_symbolic_invariant.
Print Assumptions conservativity_initial_matching_well_formed.
Print Assumptions conservativity_emits_allocated.
Print Assumptions conservativity_separation.
