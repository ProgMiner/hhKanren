From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Rule.RuleFormulas
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.MatchingSyntax.RuleMatchingSyntax
  Unification.Unification Rule.Search.RuleSearch
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform Rule.RuleTranslation
  Pure.Search.PureSearchCompleteness
  Rule.RuleTranslationContext
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module MS := RuleMatchingSyntax.
Module RS := RuleSearch.
Module U := Unification.
Module UR := RuleReductionSyntacticUniformReduction.

(** * Проверка конкретного кандидата на контрпример *)

(** Код предиката временной гипотезы. *)
Definition ce_m : nat := 0.

(** Код предиката производной программной формулы. *)
Definition ce_p : nat := 1.

(** Код предиката результирующей цели. *)
Definition ce_t : nat := 2.

(** Закрытая по именам форма запроса; тип имён произволен. *)
Definition ce_a {B} (t : term B) : RF.goal B :=
  RF.GImplies (RF.DAtom ce_m t) (RF.GAtom ce_t (Cst 0)).

(** Вызов правила с одним локальным связанным именем. *)
Definition ce_rule {B} : RF.goal B :=
  RF.GRule (ce_a (Cst 0)) 1 (ce_a (BVar None))
    (RF.DAtom ce_p (BVar None)) (RF.GAtom ce_t (Cst 0)).

(** Исходная программная формула с четырьмя альтернативами. *)
Definition ce_clause {B} : RF.clause B :=
  RF.DImplies
    (RF.GOr (RF.GAtom ce_m (Cst 0))
      (RF.GOr (RF.GAtom ce_m (Cst 1))
        (RF.GOr (RF.GAtom ce_p (Cst 1)) ce_rule)))
    ce_t (Cst 0).

(** Свежая переменная не меняется нормализацией. *)
Lemma ce_normal_fresh : forall s (S : store_normalizes s) v,
  StoreImpl.lookup v s = None ->
  normal_form s S (LVar v) = LVar v.
Proof.
  intros s S v H. apply (proj1 (normal_iff_normal_form s S _ _)).
  constructor. constructor. exact H.
Qed.

(** В полном сопоставителе свежая переменная посылки связывается с нулём. *)
Lemma ce_prepare_exact : forall B (env : environment B) level s
    (S : store_normalizes (store s)),
  store_below (next_id s) (store s) ->
  RP.prepare level s S env (ce_a (Cst 0)) 1
    (ce_a (BVar None)) (RF.DAtom ce_p (BVar None)) =
  Some ([(next_id s, level)], ce_a (LVar (next_id s, level)),
    RF.DAtom ce_p (LVar (next_id s, level)),
    StoreImpl.set (next_id s, level) (Cst 0) StoreImpl.empty,
    {| store := store s; next_id := Datatypes.S (next_id s) |}).
Proof.
  intros B env level s Sn Below.
  assert (Fresh : StoreImpl.lookup (next_id s, level) (store s) = None).
  { destruct (StoreImpl.lookup (next_id s, level) (store s)) as [t|] eqn:E;
      [|reflexivity].
    exfalso. destruct (Below _ _ E) as [H _]. simpl in H. lia. }
  unfold RP.prepare, RP.match_closed_goals.
  cbn [RP.allocate_fresh RP.norm_goal RuleInstantiation.open_telescope_goal
    RuleInstantiation.open_telescope_clause RuleInstantiation.open_layers
     RuleInstantiation.open_goal
    RuleInstantiation.open_clause RuleInstantiation.rename_open_goal
     RuleInstantiation.rename_open_clause TermBinders.rename_open_term
     TermBinders.subst_binders_term Terms.term_fold
    ce_a ce_m ce_p ce_t
    RP.close_goal RP.subst_binders_goal RP.subst_binders_clause
    RuleInstantiation.sigma_subst_goal
     RuleInstantiation.sigma_subst_clause Terms.solution_term
    normal_substitution].
  cbv beta iota zeta delta [fst snd hd map lift_runtime
     TermBinders.subst_binders_term Terms.term_fold Terms.solution_term
     normal_substitution].
  rewrite (ce_normal_fresh _ Sn _ Fresh).
  unfold MS.match_goal_full, MS.build_gpair, MS.match_gpair, MS.env_opening.
  cbn. rewrite StoreImpl.lookup_empty.
  destruct (Nat.eq_dec (next_id s) (next_id s)); [|contradiction].
  destruct (Nat.eq_dec level level); [reflexivity|contradiction].
Qed.

(** После любого нормализуемого ответа закрытый запрос и связанный
    сопоставлением телескоп порождают в точности факт [P 0]. *)
Lemma ce_derive_exact : forall B (env : environment B) s
    (S : store_normalizes (store s)) v ctx,
  RD.derive_ctx s S env (ce_a (Cst 0)) (ce_a (LVar v))
    (RF.DAtom ce_p (LVar v)) [v]
    (StoreImpl.set v (Cst 0) StoreImpl.empty) ctx =
  RF.DAtom ce_p (Cst 0).
Proof.
  intros B env s Sn v ctx.
  unfold RD.derive_ctx, RD.derive, store_lookup_instance.
   cbv beta iota zeta delta [ce_a RuleSupport.goal_support_by
       RuleSupport.clause_support_by Terms.term_fold
      Utils.list_minus app filter RD.sigma_subst_clause
    solution_term].
  rewrite StoreImpl.lookup_set_eq.
  reflexivity.
Qed.

(** Замыкание исходной программной формулы. *)
Definition ce_program_clause : RF.closure :=
  {| RF.closure_binders := Empty_set; RF.closure_clause := ce_clause;
     RF.closure_env := closed_environment |}.

(** Замыкание производного факта. *)
Definition ce_fact : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom ce_p (Cst 0);
     RF.closure_env := closed_environment |}.

(** Контекст после конечного числа применений правила. *)
Definition ce_context (j : nat) : RF.context :=
  repeat ce_fact j ++ [ce_program_clause].

(** Различные константы не унифицируются ни при каком хранилище. *)
Lemma ce_unify_distinct_constants : forall s a b out,
  a <> b -> ~ U.unify [(Cst a, Cst b)] s (Some out).
Proof.
  intros s a b out Ne [Norm Work].
  assert (Bad : U.unify [(Cst a, Cst b)] s None).
  { split; [exact Norm|].
    eapply U.Unify_walk; [constructor|constructor|].
    apply U.Unify_clash. constructor. exact Ne. }
  pose proof (U.unify_deterministic _ _ _ _ (conj Norm Work) Bad) as E.
  discriminate E.
Qed.

(** Успешная унификация одинаковых констант возвращает исходное состояние. *)
Lemma ce_unify_same_constant : forall s a out,
  U.unify [(Cst a, Cst a)] s (Some out) -> out = s.
Proof.
  intros s a out [Norm Work].
  assert (Same : U.unify [(Cst a, Cst a)] s (Some s)).
  { split; [exact Norm|].
    eapply U.Unify_walk; [constructor|constructor|].
    apply U.Unify_equal. constructor. }
  pose proof (U.unify_deterministic _ _ _ _ (conj Norm Work) Same) as E.
  now injection E.
Qed.

(** Член повторённого списка совпадает с повторяемым элементом. *)
Lemma ce_in_repeat : forall (A : Type) (x y : A) n,
  In x (repeat y n) -> x = y.
Proof.
  intros A x y n. induction n as [|n IH]; simpl; [tauto|].
  intros [E|E]; [symmetry; exact E|now apply IH].
Qed.

(** Атом, отличный от головы исходной программы и от производного факта,
    не может выдать ответ в контексте любой длины. *)
Lemma ce_other_atom_no_bounded_answer :
  forall fuel B (env : environment B) level j s out p c,
  p <> ce_t -> (p <> ce_p \/ c <> 0) ->
  ~ UR.bounded_emits fuel
      (RS.RLeaf (ce_context j) env level (RF.GAtom p (Cst c)) s) out.
Proof.
  intros fuel B env level j s out p c Other Different E.
  destruct fuel as [|fuel]; [inversion E|].
  apply UR.bounded_atom_factor in E.
  destruct (UR.bounded_select_factor _ _ _ _ _ _ _ _ E)
    as [cl [InCl Back]].
  unfold ce_context in InCl. apply in_app_iff in InCl.
  destruct InCl as [Repeated|Program].
  - apply ce_in_repeat in Repeated. subst cl.
    pose proof (UR.bounded_back_fact_unifies _ _ _ _ _ _ _ _ _ _ _ Back)
      as [Pred Unify].
    cbn [ce_fact] in Pred, Unify.
    destruct Different as [Different|Different]; [congruence|].
    eapply (ce_unify_distinct_constants s 0 c out); [congruence|exact Unify].
  - simpl in Program. destruct Program as [Eq|[]]. subst cl.
    destruct fuel as [|fuel]; [inversion Back|].
    apply UR.bounded_back_rule_factor in Back.
    destruct Back as [Pred _]. cbn [ce_program_clause ce_clause] in Pred.
    congruence.
Qed.

(** Все замыкания кандидата корректны при произвольных границе и уровне. *)
Lemma ce_context_wf : forall j bound level,
  RF.context_wf bound level (ce_context j).
Proof.
  intros j bound level. unfold ce_context, RF.context_wf.
  induction j as [|j IH]; simpl.
  - constructor; [|constructor].
    unfold RF.closure_wf, ce_program_clause, ce_clause, ce_rule, ce_a.
    cbn [RF.closure_env RF.closure_clause RF.goal_wf RF.clause_wf
       TermBinders.formula_term_wf Terms.term_fold].
    split; [intros []|]. tauto.
  - constructor; [|exact IH].
    unfold RF.closure_wf, ce_fact.
    cbn [RF.closure_env RF.closure_clause RF.clause_wf
       TermBinders.formula_term_wf Terms.term_fold].
    split; [intros []|exact I].
Qed.

(** Увеличение счётчика без изменения хранилища сохраняет корректность. *)
Lemma ce_state_succ_wf : forall s,
  RS.state_wf s ->
  RS.state_wf {| store := store s; next_id := S (next_id s) |}.
Proof.
  intros s [Fresh [Norm Scoped]]. split.
  - unfold fresh_state, store_below in *.
    intros x t L. destruct (Fresh x t L) as [H T]. split; [simpl; lia|].
    eapply (ids_below_mono (next_id s)); [simpl; lia|exact T].
  - split; assumption.
Qed.

(** Запрос корректен во всех контекстах кандидата при корректном состоянии. *)
Lemma ce_query_wf : forall j s,
  RS.state_wf s ->
  RS.leaf_wf (ce_context j) closed_environment 0 (ce_a (Cst 0)) s.
Proof.
  intros j s W. unfold RS.leaf_wf.
  split; [exact W|]. split; [apply ce_context_wf|]. split.
  - intros [].
   - cbn [ce_a RF.goal_wf RF.clause_wf
       TermBinders.formula_term_wf Terms.term_fold].
    tauto.
Qed.

(** Ответ тела исходной программной формулы обязан происходить из
    альтернативы с рекурсивным вызовом правила. *)
Lemma ce_body_requires_rule : forall fuel j s out,
  UR.bounded_emits fuel
    (RS.RLeaf (ce_context j) closed_environment 0
      (RF.GOr (RF.GAtom ce_m (Cst 0))
        (RF.GOr (RF.GAtom ce_m (Cst 1))
          (RF.GOr (RF.GAtom ce_p (Cst 1)) ce_rule))) s) out ->
  UR.bounded_emits fuel
    (RS.RLeaf (ce_context j) closed_environment 0 ce_rule s) out.
Proof.
  intros fuel j s out E.
  destruct fuel as [|f]; [inversion E|].
  apply UR.bounded_or_factor in E. destruct E as [E|E].
  - exfalso. eapply (ce_other_atom_no_bounded_answer _ _ _ _ _ _ _ ce_m 0); [unfold ce_m, ce_t; lia|
      left; unfold ce_m, ce_p; lia|exact E].
  - destruct f as [|f]; [inversion E|].
    apply UR.bounded_or_factor in E. destruct E as [E|E].
    + exfalso. eapply (ce_other_atom_no_bounded_answer _ _ _ _ _ _ _ ce_m 1);
        [unfold ce_m, ce_t; lia|left; unfold ce_m, ce_p; lia|exact E].
    + destruct f as [|f]; [inversion E|].
      apply UR.bounded_or_factor in E. destruct E as [E|E].
      * exfalso. eapply (ce_other_atom_no_bounded_answer _ _ _ _ _ _ _ ce_p 1);
          [unfold ce_p, ce_t; lia|right; lia|exact E].
      * eapply UR.bounded_emits_mono; [exact E|lia].
Qed.

(** Ответ цели [T 0] в контексте кандидата требует строго более короткого
    ответа рекурсивного вызова правила на том же состоянии. *)
Lemma ce_t_requires_rule : forall fuel j s out,
  UR.bounded_emits (S fuel)
    (RS.RLeaf (ce_context j) closed_environment 0
      (RF.GAtom ce_t (Cst 0)) s) out ->
  UR.bounded_emits fuel
    (RS.RLeaf (ce_context j) closed_environment 0 ce_rule s) out.
Proof.
  intros fuel j s out E.
  apply UR.bounded_atom_factor in E.
  destruct (UR.bounded_select_factor _ _ _ _ _ _ _ _ E)
    as [cl [InCl Back]].
  unfold ce_context in InCl. apply in_app_iff in InCl.
  destruct InCl as [Repeated|Program].
  - apply ce_in_repeat in Repeated. subst cl.
    pose proof (UR.bounded_back_fact_unifies _ _ _ _ _ _ _ _ _ _ _ Back)
      as [Pred _].
    cbn [ce_fact ce_p ce_t] in Pred. discriminate.
  - simpl in Program. destruct Program as [Eq|[]]. subst cl.
    destruct fuel as [|f]; [inversion Back|].
    apply UR.bounded_back_rule_factor in Back.
    destruct Back as [_ [mid [Unify Body]]].
    cbn [ce_program_clause ce_clause] in Unify, Body.
    apply ce_unify_same_constant in Unify. subst mid.
    apply ce_body_requires_rule in Body.
    eapply UR.bounded_emits_mono; [exact Body|lia].
Qed.

(** Ни один конечный бюджет не позволяет правилу выдать ответ при любом
    корректном состоянии и любом числе уже добавленных фактов. *)
Theorem ce_rule_no_bounded_answer : forall fuel j s out,
  RS.state_wf s ->
  ~ UR.bounded_emits fuel
    (RS.RLeaf (ce_context j) closed_environment 0 ce_rule s) out.
Proof.
  induction fuel as [|fuel IH]; intros j s out W E; [inversion E|].
  unfold ce_rule in E. apply UR.bounded_rule_enter_factor in E.
  destruct fuel as [|fuel]; [inversion E|].
  apply UR.bounded_prepare_factor in E.
  destruct E as (Sin & vs & a & d & sigma & prepared & mid & Smid &
    Prepare & Query & Continue).
  pose proof (ce_prepare_exact Empty_set closed_environment 0 s Sin (proj1 W))
    as Exact.
  rewrite Exact in Prepare. inversion Prepare; subst vs a d sigma prepared.
  assert (MidWF : RS.state_wf mid).
  { eapply (proj1 (UR.bounded_leaf_answer_safe _ _ _ _ _ _ _ _
      (ce_query_wf j _ (ce_state_succ_wf s W)) Query)). }
  unfold RS.resume_rule in Continue.
  cbv beta iota zeta delta [RS.rr_context RS.rr_binders RS.rr_env RS.rr_level RS.rr_query
    RS.rr_open_premise RS.rr_open_conclusion RS.rr_fresh RS.rr_match_store
    RS.rr_continuation] in Continue.
  rewrite ce_derive_exact in Continue.
  change (UR.bounded_emits fuel
    (RS.RLeaf (ce_context (S j)) closed_environment 0
      (RF.GAtom ce_t (Cst 0)) mid) out) in Continue.
  destruct fuel as [|fuel]; [inversion Continue|].
  apply ce_t_requires_rule in Continue.
  eapply (IH (S j) mid out MidWF).
  eapply UR.bounded_emits_mono; [exact Continue|lia].
Qed.

(** На любой конечной трассе корректный вызов правила не выдаёт ответа. *)
Theorem ce_rule_no_emits : forall j s out,
  RS.state_wf s ->
  ~ RuleReductionSyntacticTrace.emits
      (RS.RLeaf (ce_context j) closed_environment 0 ce_rule s) out.
Proof.
  intros j s out W E.
  destruct (UR.emits_has_bound _ _ E) as [fuel Bound].
  exact (ce_rule_no_bounded_answer fuel j s out W Bound).
Qed.

(** Ни одно исполнение, в частности ни одно справедливое, не содержит
    метки ответа исходного правила при корректном состоянии. *)
Theorem ce_rule_no_stream_answer : forall j s out tr,
  RS.state_wf s ->
  RS.executes
    (RS.RRunning (RS.RLeaf (ce_context j) closed_environment 0 ce_rule s)) tr ->
  ~ in_stream (RS.RAnswer out) tr.
Proof.
  intros j s out tr W Exec In.
  eapply ce_rule_no_emits; [exact W|].
  eapply RuleReductionSyntacticStreamBridge.in_stream_answer_emits; eauto.
Qed.

(** Начальное состояние с пустым хранилищем и нулевой границей. *)
Definition ce_initial : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Начальное состояние удовлетворяет точному инварианту безопасности. *)
Lemma ce_initial_wf : RS.state_wf ce_initial.
Proof.
  unfold RS.state_wf, fresh_state, store_below, store_normalizes,
    scoped_store, ce_initial. simpl.
  split.
  - intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
  - split; intros x t Lookup; rewrite StoreImpl.lookup_empty in Lookup;
      discriminate.
Qed.

(** Вся начальная задача корректна при нулевой границе и нулевом уровне. *)
Lemma ce_initial_leaf_wf :
  RS.leaf_wf (ce_context 0) closed_environment 0 ce_rule ce_initial.
Proof.
  unfold RS.leaf_wf. split; [apply ce_initial_wf|].
  split; [apply ce_context_wf|]. split; [intros []|].
  cbn [ce_rule ce_a RF.goal_wf RF.clause_wf
     TermBinders.formula_term_wf Terms.term_fold]. tauto.
Qed.

(** В любом исполнении именно начальной задачи отсутствуют ответы. *)
Theorem ce_initial_no_answer : forall out tr,
  RS.executes
    (RS.RRunning (RS.RLeaf (ce_context 0) closed_environment 0
      ce_rule ce_initial)) tr ->
  ~ in_stream (RS.RAnswer out) tr.
Proof.
  intros out tr Run.
  eapply ce_rule_no_stream_answer; [apply ce_initial_wf|exact Run].
Qed.

(** Замыкание чистого перевода исходной программной формулы. *)
Definition ce_pure_clause : PureFormulas.closure :=
  {| PureFormulas.closure_binders := Empty_set;
     PureFormulas.closure_clause := RuleTranslation.translate_clause ce_clause;
     PureFormulas.closure_env := closed_environment |}.

(** Чистый перевод правила имеет равномерный вывод уже на нулевой границе:
    для продолжения закон специализируется на единицу, а его посылка
    доказывается временным фактом [M 1]. *)
Theorem ce_pure_uniform :
  uniform 0 0 [ce_pure_clause] Empty_set closed_environment
    (RuleTranslation.translate_goal ce_rule).
Proof.
  unfold ce_rule. cbn [RuleTranslation.translate_goal RuleTranslation.law].
  apply U_and.
  - apply U_implies.
    eapply U_atom with (c := ce_pure_clause); [simpl; auto|].
    unfold ce_pure_clause. cbn [PureFormulas.closure_binders
      PureFormulas.closure_env PureFormulas.closure_clause].
    apply UB_rule; [reflexivity|].
    cbn [ce_clause RuleTranslation.translate_clause RuleTranslation.translate_goal].
    apply U_or_l.
    eapply U_atom; [left; reflexivity|]. apply UB_fact. reflexivity.
  - apply U_implies.
    eapply U_atom with (c := ce_pure_clause); [simpl; auto|].
    unfold ce_pure_clause. cbn [PureFormulas.closure_binders
      PureFormulas.closure_env PureFormulas.closure_clause].
    apply UB_rule; [reflexivity|].
    cbn [ce_clause RuleTranslation.translate_clause RuleTranslation.translate_goal].
    apply U_or_r. apply U_or_r. apply U_or_l.
    eapply U_atom; [left; reflexivity|].
    eapply UB_forall with (witness := Cst 1).
    + split; [unfold ids_below; simpl; tauto|simpl; exact I].
    + apply UB_rule; [reflexivity|].
      apply U_implies.
      eapply U_atom with (c := ce_pure_clause); [simpl; auto|].
      unfold ce_pure_clause. cbn [PureFormulas.closure_binders
        PureFormulas.closure_env PureFormulas.closure_clause].
      apply UB_rule; [reflexivity|].
      cbn [ce_clause RuleTranslation.translate_clause
        RuleTranslation.translate_goal].
      apply U_or_r. apply U_or_l.
      eapply U_atom; [left; reflexivity|]. apply UB_fact. reflexivity.
Qed.

(** Чистое решение в форме исходного условия с тождественной моделью. *)
Theorem ce_pure_uniform_identity :
  uniform 0 0
    (solution_context (fun x => LVar x)
      (RuleTranslationContext.translate_context (ce_context 0)))
    Empty_set
    (solution_environment (fun x => LVar x) closed_environment)
    (solution_goal (fun x => LVar x)
      (RuleTranslation.translate_goal ce_rule)).
Proof.
  rewrite (proj1 solution_formula_identity).
  eapply (proj1 lifting_uniform_pointwise_mutual); [exact ce_pure_uniform| |].
  - unfold lifting_context_rel, ce_context, solution_context.
    cbv beta iota zeta delta [RuleTranslationContext.translate_context
      RuleTranslationContext.translate_closure solution_closure ce_program_clause
      map repeat app RF.closure_clause RF.closure_env RF.closure_binders].
    rewrite (proj2 solution_formula_identity).
    split.
    + intros c [E|[]]. subst c. eexists. split; [left; reflexivity|].
      unfold ce_pure_clause. cbn [RuleTranslationContext.translate_closure
        solution_closure ce_program_clause]. constructor. intros [].
    + intros c [E|[]]. subst c. exists ce_pure_clause. split; [left; reflexivity|].
      unfold ce_pure_clause. cbn [RuleTranslationContext.translate_closure
        solution_closure ce_program_clause]. constructor. intros [].
  - intros [].
Qed.

(** Точная форма единственной разрешённой конструкции [GRule], включая
    зависимый от длины телескопа тип посылки и заключения. *)
Definition ce_rule_shape {B} (q : RF.goal B) (n : nat) :
    RF.goal (RF.binders n B) -> RF.clause (RF.binders n B) ->
    RF.goal B -> Prop :=
  match n as m return RF.goal (RF.binders m B) ->
      RF.clause (RF.binders m B) -> RF.goal B -> Prop with
  | 1 => fun a d k =>
      q = ce_a (Cst 0) /\ a = ce_a (BVar None) /\
      d = RF.DAtom ce_p (BVar None) /\ k = RF.GAtom ce_t (Cst 0)
  | _ => fun _ _ _ => False
  end.

(** Синтаксический инвариант допускает обычные атомы, импликации и
    дизъюнкции, но все вхождения правила имеют форму кандидата. *)
Fixpoint ce_goal_shape {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAtom _ _ => True
  | RF.GOr a b => ce_goal_shape a /\ ce_goal_shape b
  | RF.GImplies d a => ce_clause_shape d /\ ce_goal_shape a
  | RF.GRule q n a d k => ce_rule_shape q n a d k
  | _ => False
  end
(** Программные формулы инварианта состоят из фактов и правил с телом
    допустимой формы; всеобщность и конъюнкция здесь не возникают. *)
with ce_clause_shape {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies g _ _ => ce_goal_shape g
  | _ => False
  end.

(** Каждое лексическое замыкание контекста сохраняет допустимую форму. *)
Definition ce_context_shape (ctx : RF.context) : Prop :=
  Forall (fun c => ce_clause_shape (RF.closure_clause c)) ctx.

(** Данные продолжения правила фиксируют точный результат полного matcher,
    но не ограничивают состояние последующего ответа запроса. *)
Definition ce_rule_cont_shape (k : RS.rule_continuation) : Prop :=
  ce_context_shape (RS.rr_context k) /\
  exists v,
    RS.rr_query k = ce_a (Cst 0) /\
    RS.rr_open_premise k = ce_a (LVar v) /\
    RS.rr_open_conclusion k = RF.DAtom ce_p (LVar v) /\
    RS.rr_fresh k = [v] /\
    RS.rr_match_store k = StoreImpl.set v (Cst 0) StoreImpl.empty /\
    RS.rr_continuation k = RF.GAtom ce_t (Cst 0).

(** Инвариант активного дерева включает сохранённое продолжение правила;
    обычное произведение недостижимо, так как конъюнкций в целях нет. *)
Fixpoint ce_tree_shape (t : RS.search_tree) : Prop :=
  match t with
  | RS.RLeaf ctx _ _ g _ => ce_context_shape ctx /\ ce_goal_shape g
  | RS.RSelect ctx rest _ _ _ _ =>
      ce_context_shape ctx /\ ce_context_shape rest
  | RS.RBackchain ctx _ _ d _ _ _ =>
      ce_context_shape ctx /\ ce_clause_shape d
  | RS.RPrepare ctx _ _ q n a d k _ =>
      ce_context_shape ctx /\ ce_rule_shape q n a d k
  | RS.RSum lhs rhs => ce_tree_shape lhs /\ ce_tree_shape rhs
  | RS.RProduct _ _ => False
  | RS.RRuleProduct lhs k => ce_tree_shape lhs /\ ce_rule_cont_shape k
  end.

(** Начальное дерево обладает синтаксическим инвариантом. *)
Lemma ce_initial_tree_shape :
  ce_tree_shape (RS.RLeaf (ce_context 0) closed_environment 0 ce_rule ce_initial).
Proof.
  cbn [ce_tree_shape ce_context ce_context_shape ce_program_clause ce_clause
    ce_goal_shape ce_clause_shape ce_rule ce_rule_shape ce_a].
  repeat constructor.
Qed.

(** Любой нормализуемый ответ запроса возобновляет допустимое дерево:
    в сохранённый контекст добавляется ровно факт [P 0]. *)
Lemma ce_resume_rule_shape : forall k s (S : store_normalizes (store s)),
  ce_rule_cont_shape k -> ce_tree_shape (RS.resume_rule k s S).
Proof.
  intros [ctx B env level q a d vs sigma k] s Sn Shape.
  unfold ce_rule_cont_shape in Shape. cbn in Shape.
  destruct Shape as [Ctx [v [-> [-> [-> [-> [-> ->]]]]]]].
  unfold RS.resume_rule.
  cbv beta iota zeta delta [RS.rr_context RS.rr_binders RS.rr_env RS.rr_level
    RS.rr_query RS.rr_open_premise RS.rr_open_conclusion RS.rr_fresh
    RS.rr_match_store RS.rr_continuation].
  rewrite ce_derive_exact.
  split; [|exact I].
  unfold ce_context_shape in *. constructor; [exact I|exact Ctx].
Qed.

(** Полученный после выбора программный замыкатель обладает формой
    любого из элементов допустимого остатка контекста. *)
Lemma ce_context_shape_cons : forall B (d : RF.clause B) env rest,
  ce_context_shape
    ({| RF.closure_binders := B; RF.closure_clause := d;
        RF.closure_env := env |} :: rest) ->
  ce_clause_shape d /\ ce_context_shape rest.
Proof.
  intros B d env rest H. inversion H; subst. auto.
Qed.

(** Один фактический переход корректного дерева сохраняет его форму. *)
Lemma ce_step_shape : forall t lab next,
  RS.step t lab next ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
  ce_tree_shape t ->
  match next with
  | RS.RStop => True
  | RS.RRunning t' => ce_tree_shape t'
  end.
Proof.
  intros t lab next Step. induction Step; intros bound Structural Shape;
    cbn [ce_tree_shape ce_goal_shape ce_clause_shape
      RuleSearchInvariants.tree_structural] in *; try tauto.
  - destruct Shape as [Ctx [D G]]. split; [|exact G].
    unfold ce_context_shape in *. constructor; assumption.
  - destruct Shape as [Ctx Form].
    destruct n as [|[|n]]; cbn [ce_rule_shape] in Form; try contradiction.
    destruct Form as [-> [-> [-> ->]]].
    unfold RS.prepare_wf, RS.leaf_wf in Structural.
    destruct Structural as [[State _] _].
    rewrite (ce_prepare_exact B env level s S (proj1 State)) in H.
    inversion H; subst vs a' d' sigma s'.
    split.
    + split; [exact Ctx|]. cbn [ce_a ce_goal_shape ce_clause_shape]. tauto.
    + unfold ce_rule_cont_shape. cbn.
      split; [exact Ctx|]. exists (next_id s, level). repeat split.
  - destruct Shape as [Ctx Remaining].
    apply ce_context_shape_cons in Remaining as [Clause Rest].
    tauto.
  - destruct Structural as [L R]. destruct Shape as [Lshape Rshape].
    split; [exact Rshape|]. eapply IHStep; eassumption.
  - destruct Structural as [inner [Le [L K]]].
    destruct Shape as [Lshape Kshape]. split; [|exact Kshape].
    eapply IHStep; eassumption.
  - destruct Shape as [_ Kshape]. now apply ce_resume_rule_shape.
  - destruct Structural as [inner [Le [L K]]].
    destruct Shape as [Lshape Kshape]. split.
    + now apply ce_resume_rule_shape.
    + split; [|exact Kshape]. eapply IHStep; eassumption.
Qed.

(** Конечный префикс фактической LTS сохраняет форму одновременно со
    структурной корректностью исходного дерева. *)
Lemma ce_reaches_shape : forall t u,
  RS.tree_reaches t u ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
  ce_tree_shape t ->
  RuleSearchInvariants.tree_structural bound u /\ ce_tree_shape u.
Proof.
  intros t u Reach. induction Reach; intros bound Structural Shape.
  - auto.
  - apply IHReach.
    + exact (proj1 (RuleSearchInvariants.structural_step
        t l (RS.RRunning u) bound Structural H)).
    + exact (ce_step_shape t l (RS.RRunning u) H bound Structural Shape).
Qed.

(** Каждое активное поддерево наследует форму и структурную корректность,
    возможно с собственной внутренней границей имён. *)
Lemma ce_active_shape : forall t sub,
  RuleSearchCompletenessMatchingEligibility.active_subtree t sub ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
  ce_tree_shape t ->
  exists inner, RuleSearchInvariants.tree_structural inner sub /\
    ce_tree_shape sub.
Proof.
  intros t sub Active. induction Active; intros bound Structural Shape.
  - exists bound. auto.
  - cbn [RuleSearchInvariants.tree_structural ce_tree_shape] in *.
    eapply (IHActive bound); tauto.
  - cbn [RuleSearchInvariants.tree_structural ce_tree_shape] in *.
    eapply (IHActive bound); tauto.
  - cbn [ce_tree_shape] in Shape. contradiction.
  - cbn [RuleSearchInvariants.tree_structural ce_tree_shape] in *.
    destruct Structural as [inner [_ [Left _]]]. destruct Shape as [LeftS _].
    eapply (IHActive inner); eassumption.
Qed.

(** Любой достижимый активный узел подготовки на самом деле успешно
    сопоставляется, независимо от существования чистого решения. *)
Theorem ce_reachable_prepare_succeeds :
  forall u B ctx (env : environment B) level q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k s (S : store_normalizes (store s)),
  RS.tree_reaches
    (RS.RLeaf (ce_context 0) closed_environment 0 ce_rule ce_initial) u ->
  RuleSearchCompletenessMatchingEligibility.active_subtree u (RS.RPrepare ctx env level q n a d k s) ->
  exists vs a' d' sigma prepared,
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared).
Proof.
  intros u B ctx env level q n a d k s Sn Reach Active.
  assert (Root :
    RuleSearchInvariants.tree_structural 0
      (RS.RLeaf (ce_context 0) closed_environment 0 ce_rule ce_initial)).
  { cbn [RuleSearchInvariants.tree_structural].
    split; [apply ce_initial_leaf_wf|simpl; lia]. }
  destruct (ce_reaches_shape _ _ Reach 0 Root ce_initial_tree_shape)
    as [Struct Shape].
  destruct (ce_active_shape _ _ Active 0 Struct Shape) as [inner [W F]].
  cbn [RuleSearchInvariants.tree_structural RS.prepare_wf RS.leaf_wf] in W.
  cbn [ce_tree_shape] in F. destruct F as [_ Form].
  destruct n as [|[|n]]; cbn [ce_rule_shape] in Form; try contradiction.
  destruct Form as [-> [-> [-> ->]]].
  destruct W as [[State _] _].
  do 5 eexists. exact (ce_prepare_exact B env level s Sn (proj1 State)).
Qed.

(** Исходное глобальное условие проверки сопоставления выполнено в точном
    определении: на всех достижимых активных узлах успешна сама подготовка. *)
Theorem ce_initial_matching_well_formed :
  RuleSearchCompletenessMatchingEligibility.matching_well_formed
    (RS.RLeaf (ce_context 0) closed_environment 0 ce_rule ce_initial).
Proof.
  intros u B ctx env level q n a d k s Sn Reach Active rho Scoped Model Uniform.
  eapply ce_reachable_prepare_succeeds; eassumption.
Qed.

(** Конкретный разрыв между чистым выводом и выдачей ответа при исходном
    точном условии сопоставления. Утверждение охватывает любые исполнения
    полной LTS и не требует предположения об их справедливости. *)
Theorem ce_matching_operational_gap :
  RS.leaf_wf (ce_context 0) closed_environment 0 ce_rule ce_initial /\
  RuleSearchCompletenessMatchingEligibility.matching_well_formed
    (RS.RLeaf (ce_context 0) closed_environment 0 ce_rule ce_initial) /\
  scoped_instance (fun x => LVar x) /\
  store_model (fun x => LVar x) (store ce_initial) /\
  uniform 0 0
    (solution_context (fun x => LVar x)
      (RuleTranslationContext.translate_context (ce_context 0)))
    Empty_set
    (solution_environment (fun x => LVar x) closed_environment)
    (solution_goal (fun x => LVar x)
      (RuleTranslation.translate_goal ce_rule)) /\
  forall out tr,
    RS.executes
      (RS.RRunning (RS.RLeaf (ce_context 0) closed_environment 0
        ce_rule ce_initial)) tr ->
    ~ in_stream (RS.RAnswer out) tr.
Proof.
  split; [apply ce_initial_leaf_wf|].
  split; [apply ce_initial_matching_well_formed|].
  split; [apply scoped_identity|].
  split.
  - intros x t Lookup. cbn [ce_initial] in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate.
  - split; [apply ce_pure_uniform_identity|].
    intros out tr Run. eapply ce_initial_no_answer; exact Run.
Qed.

Print Assumptions ce_step_shape.
Print Assumptions ce_reaches_shape.
Print Assumptions ce_active_shape.
Print Assumptions ce_reachable_prepare_succeeds.
Print Assumptions ce_initial_matching_well_formed.
Print Assumptions ce_matching_operational_gap.
Print Assumptions ce_prepare_exact.
Print Assumptions ce_derive_exact.
Print Assumptions ce_unify_distinct_constants.
Print Assumptions ce_unify_same_constant.
Print Assumptions ce_other_atom_no_bounded_answer.
Print Assumptions ce_context_wf.
Print Assumptions ce_state_succ_wf.
Print Assumptions ce_query_wf.
Print Assumptions ce_body_requires_rule.
Print Assumptions ce_t_requires_rule.
Print Assumptions ce_rule_no_bounded_answer.
Print Assumptions ce_rule_no_emits.
Print Assumptions ce_rule_no_stream_answer.
Print Assumptions ce_initial_wf.
Print Assumptions ce_initial_leaf_wf.
Print Assumptions ce_initial_no_answer.
Print Assumptions ce_pure_uniform.
Print Assumptions ce_pure_uniform_identity.
