From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Positions.HMPositionsFresh
  HM.Positions.HMPositionsFamily
  HM.Positions.HMPositionsRawContext HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalTelescope
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

Require Import tests.HMPositionsFamilyHistory.
Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsRawContextHistory.
Require Import Substitution.SubstitutionCanonical.

(** * Данные непосредственного предшественника правила *)

(** При известном достижимом предшественнике [exists] фактический переход
    сохраняет контекст и входную [alpha], но может изменить целевую [rho]
    на новой ячейке. Ограничение сырого контекста и каноничность на границе
    до выделения следуют из достижимости предшественника, а не постулируются
    для произвольной последующей позиции.

    Теорема строит указанные данные по заданному предшественнику; она не
    утверждает существования такого предшественника для всякой позиции [rule]. *)
Theorem hm_reachable_exists_rule_predecessor_data :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho rho'
      (q : RF.goal (option B)) n
      (a : RF.goal (RF.binders n (option B)))
      (d : RF.clause (RF.binders n (option B))) k,
    RF.goal_wf root_old root_level (hm_query e t) ->
    symbolic_canonical_shape root_old root_alpha ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho
        (RF.GExists (RF.GRule q n a d k))) ->
    scoped_instance rho' -> same_below old rho rho' ->
    (forall x, x <> (old, level) -> rho' x = rho x) ->
    RF.context_wf old level ctx /\
    symbolic_canonical_shape old alpha /\
    alpha (old, level) = LVar (old, level) /\
    (forall x, fst x < old -> ~ In old (term_ids (alpha x))) /\
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal (option B) ctx
        (extend_environment (LVar (old, level)) env) (S old) level
        alpha rho' (RF.GRule q n a d k)).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho rho' q n a d k RootWF RootCanon Reach Scoped Same Frame.
  assert (Raw : RF.context_wf old level ctx).
  { eapply hm_raw_reachable_exists_preallocation; eauto. }
  assert (Canon : symbolic_canonical_shape old alpha).
  { pose proof (hm_family_reachable_input_canonical e t root_old root_level
      root_alpha root_rho RootCanon _ Reach) as Input.
    exact Input. }
  destruct (hm_indexed_exists_direct_rule B ctx env old level alpha rho rho'
    q n a d k Canon Scoped Same Frame) as [Step [_ [Fixed Avoid]]].
  split; [exact Raw|]. split; [exact Canon|].
  split; [exact Fixed|]. split; [exact Avoid|].
  eapply guided_indexed_reachable_step; eauto.
Qed.

(** Свойство рекурсивно просматривает цели под конъюнкцией, дизъюнкцией,
    кванторами и в продолжении импликации. Для встреченного [GRule] оно
    требует один открываемый параметр и атомы статического предиката HM
    в запросе, посылке и продолжении; заключение правила и посылка
    импликации этим определением не просматриваются. Условия относятся
    к синтаксису формул, а не к runtime-термам выражений. *)
Fixpoint hm_complete_rule_goal_shape {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAnd a b | RF.GOr a b =>
      hm_complete_rule_goal_shape a /\ hm_complete_rule_goal_shape b
  | RF.GExists a | RF.GForall a => hm_complete_rule_goal_shape a
  | RF.GImplies _ a => hm_complete_rule_goal_shape a
  | RF.GRule q n a _ k =>
      n = 1 /\
      (exists x, q = RF.GAtom hm_typeof x) /\
      (exists x, a = RF.GAtom hm_typeof x) /\
      (exists x, k = RF.GAtom hm_typeof x)
  | _ => True
  end.

(** Фаза обратного вывода хранит то же свойство для цели под телескопом. *)
Fixpoint hm_complete_rule_clause_shape {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies g _ _ => hm_complete_rule_goal_shape g
  | RF.DForall body => hm_complete_rule_clause_shape body
  | RF.DAnd a b =>
      hm_complete_rule_clause_shape a /\ hm_complete_rule_clause_shape b
  end.

(** Фактные схемы, включая реальные производные правила, не создают целей
    и потому не вводят новых синтаксических вхождений [GRule]. *)
Lemma hm_complete_binder_fact_rule_shape :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d -> hm_complete_rule_clause_shape d.
Proof.
  intros B d. induction d; intros b Fact; simpl in *; auto.
  - contradiction.
  - eapply IHd. exact Fact.
  - destruct Fact. split; eauto.
Qed.

(** Инвариант одновременно ограничивает весь сохранённый контекст и
    текущий прямой либо обратный фокус. *)
Definition hm_complete_rule_position_shape (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx _ _ _ _ _ g =>
      Forall (fun c => hm_complete_rule_clause_shape (RF.closure_clause c)) ctx /\
      hm_complete_rule_goal_shape g
  | Guided_indexed_back _ ctx _ _ _ _ _ d _ _ =>
      Forall (fun c => hm_complete_rule_clause_shape (RF.closure_clause c)) ctx /\
      hm_complete_rule_clause_shape d
  end.

(** Исходная программа имеет одноарные правила только с атомными HM
    запросом и продолжением. *)
Lemma hm_complete_program_rule_shape :
    Forall (fun c => hm_complete_rule_clause_shape (RF.closure_clause c))
      hm_context.
Proof.
  unfold hm_context, hm_program.
  cbn [hm_complete_rule_clause_shape hm_complete_rule_goal_shape
    lookup_zero lookup_succ type_int type_bool type_var type_lam type_app
    type_pair type_let].
  repeat constructor; simpl; try exact I;
    repeat split; try exact I; repeat eexists; reflexivity.
Qed.

(** Каждый индексированный переход сохраняет усиленную синтаксическую
    форму; для добавления производной используется доказанное происхождение
    фактного заключения, а не ограничение результата поиска. *)
Theorem hm_complete_step_rule_shape :
    forall parent child,
    guided_indexed_step parent child ->
    hm_family_position_control parent ->
    hm_complete_rule_position_shape parent ->
    hm_complete_rule_position_shape child.
Proof.
  intros parent child Step. destruct Step;
    cbn [hm_family_position_control hm_complete_rule_position_shape];
    intros [Context Control] [All Focus]; simpl in *; try tauto.
  - destruct Control as [[b [typ Shape]] Goal]. subst d.
    split; [constructor; simpl; auto|exact Focus].
  - split; [exact All|].
    apply Forall_forall with
      (x := {| RF.closure_binders := C; RF.closure_clause := d;
               RF.closure_env := ce |}) in All; auto.
  - destruct Focus as [_ [[arg Q] _]]. subst q. split; [exact All|exact I].
  - destruct Focus as [_ [_ [_ [arg K]]]]. subst k.
    destruct Control as [Query [Continue [b [typ Shape]]]]. subst d.
    destruct (hm_prepare_open_binding B env old l alpha q n a b typ
      vs a' d' matching H0) as [typ' Prepared].
    subst d'. split; [|exact I].
    constructor; [|exact All]. simpl.
    apply hm_complete_binder_fact_rule_shape with (b := b).
    apply hm_family_raw_derived_fact.
    apply hm_binding_fact_is_binder_tree.
Qed.

(** Усиленное свойство выполняется для каждой позиции минимального
    семейства независимо от успешности поиска. *)
Theorem hm_complete_reachable_rule_shape :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_rule_position_shape p.
Proof.
  intros e t old level alpha rho p Reach.
  assert (Control : forall p,
    hm_indexed_family e t old level alpha rho p -> hm_family_position_control p).
  { intros. now apply hm_family_reachable_position_control with
      (e := e) (t := t) (old := old) (level := level) (alpha := alpha) (rho := rho). }
  unfold hm_indexed_family in Reach. induction Reach.
  - split; [apply hm_complete_program_rule_shape|exact I].
  - eapply hm_complete_step_rule_shape; eauto.
Qed.

(** В частности, произвольная достижимая позиция [rule] имеет ровно один
    открываемый параметр, а её запрос, посылка и продолжение — атомы типизации HM.
    Равенство их конкретным термам [type_let] и происхождение связующих
    требуют дальнейшего фазового усиления. *)
Corollary hm_complete_reachable_rule_arity :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    n = 1 /\ (exists x, q = RF.GAtom hm_typeof x) /\
      (exists x, a = RF.GAtom hm_typeof x) /\
      (exists x, k = RF.GAtom hm_typeof x).
Proof.
  intros. pose proof (hm_complete_reachable_rule_shape _ _ _ _ _ _ _ H) as Shape.
  exact (proj2 Shape).
Qed.
