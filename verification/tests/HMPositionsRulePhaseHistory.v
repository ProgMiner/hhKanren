From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Positions.HMPositionsFamily HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalTelescope HM.Positions.HMPositionsRulePayload
  HM.Positions.HMPositionsFresh HM.Positions.HMPositionsRawContext
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

Require Import HM.Positions.HMPositionsRulePhase.
Require Import tests.HMPositionsFamilyHistory.
Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsRawContextHistory.
Require Import Substitution.SubstitutionCanonical.

(** * Специализации старого семейства с фиксированным корнем *)

(** Все достижимые позиции удовлетворяют фазовому условию независимо
    от существования успешного ответа. *)
Theorem hm_complete_reachable_phase :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_phase_position p.
Proof.
  intros e t old level alpha rho p Reach.
  assert (Control : forall p,
    hm_indexed_family e t old level alpha rho p -> hm_family_position_control p).
  { intros. eapply hm_family_reachable_position_control; eauto. }
  unfold hm_indexed_family in Reach. induction Reach.
  - split; [apply hm_complete_phase_program|exact I].
  - eapply hm_complete_phase_step; eauto.
Qed.

(** У всякой достижимой позиции правила есть достижимый непосредственный
    предшественник [exists]. Само ребро сохранено как свидетельство, поэтому
    его условия на исходную и новую оценки не заменяются равенством оценок. *)
Theorem hm_complete_reachable_rule_has_exists_parent :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_position_is_rule p ->
    exists parent,
      hm_indexed_family e t old level alpha rho parent /\
      hm_complete_position_is_exists parent /\
      guided_indexed_step parent p.
Proof.
  intros e t old level alpha rho p Reach Rule.
  unfold hm_indexed_family in Reach.
  destruct Reach as [|parent child Parent Step].
  - cbn [hm_complete_position_is_rule hm_query typeof] in Rule.
    contradiction.
  - exists parent. split; [exact Parent|].
    split; [|exact Step].
    eapply hm_complete_rule_step_from_exists; [exact Step| |exact Rule].
    eapply hm_complete_reachable_phase. exact Parent.
Qed.

(** Обратное происхождение каждого достижимого правила предъявляет
    достижимого предшественника и точное ребро с исходной оценкой [rho]. *)
Corollary hm_complete_reachable_rule_exists_edge :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_position_is_rule p ->
    exists parent,
      hm_indexed_family e t old level alpha rho parent /\
      hm_complete_exists_edge parent p.
Proof.
  intros e t old level alpha rho p Reach Rule.
  destruct (hm_complete_reachable_rule_has_exists_parent
    e t old level alpha rho p Reach Rule) as (parent & Parent & Exists & Step).
  exists parent. split; [exact Parent|].
  eapply hm_complete_exists_parent_edge; eauto.
Qed.

(** Корректность сырого контекста и свежесть выделяемой ячейки проверяются
    на границе предшественника, до увеличения счётчика. *)
Definition hm_complete_preallocation (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx _ old level alpha _ (RF.GExists _) =>
      RF.context_wf old level ctx /\
      symbolic_canonical_shape old alpha /\
      alpha (old, level) = LVar (old, level) /\
      (forall x, fst x < old -> ~ In old (term_ids (alpha x)))
  | _ => False
  end.

(** Предшественник произвольного достижимого правила удовлетворяет сырой
    границе и каноничности ещё до выделения ячейки. *)
Theorem hm_complete_reachable_rule_preallocation :
    forall e t old level alpha rho p,
    RF.goal_wf old level (hm_query e t) ->
    symbolic_canonical_shape old alpha ->
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_position_is_rule p ->
    exists parent,
      hm_indexed_family e t old level alpha rho parent /\
      hm_complete_exists_edge parent p /\ hm_complete_preallocation parent.
Proof.
  intros e t old level alpha rho p RootWF RootCanon Reach Rule.
  destruct (hm_complete_reachable_rule_exists_edge
    e t old level alpha rho p Reach Rule) as (parent & Parent & Edge).
  exists parent. split; [exact Parent|]. split; [exact Edge|].
  destruct Edge as [B ctx env slot lev input target target' g Scoped Same Frame].
  cbn [hm_complete_preallocation].
  assert (Raw : RF.context_wf slot lev ctx).
  { eapply hm_raw_reachable_exists_preallocation; eauto. }
  assert (Canon : symbolic_canonical_shape slot input).
  { exact (hm_family_reachable_input_canonical e t old level alpha rho
      RootCanon _ Parent). }
  destruct (hm_canonical_exists_fresh slot lev input Canon) as [Fixed [Avoid _]].
  split; [exact Raw|]. split; [exact Canon|]. split; assumption.
Qed.

(** Усиленное ребро хранит также корректность всего старого окружения.
    Следовательно, любой терм, прочитанный из него через [Some], ограничен
    границей до выделения новой переменной. *)
Inductive hm_complete_bounded_exists_edge :
    guided_indexed_position -> guided_indexed_position -> Prop :=
| hm_complete_bounded_exists_edge_intro :
    forall B ctx (env : environment B) old level alpha rho rho'
      (g : RF.goal (option B)),
    RF.context_wf old level ctx ->
    environment_wf old level env ->
    symbolic_canonical_shape old alpha ->
    alpha (old, level) = LVar (old, level) ->
    (forall x, fst x < old -> ~ In old (term_ids (alpha x))) ->
    scoped_instance rho' -> same_below old rho rho' ->
    (forall x, x <> (old, level) -> rho' x = rho x) ->
    hm_complete_bounded_exists_edge
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GExists g))
      (Guided_indexed_goal (option B) ctx
        (extend_environment (LVar (old, level)) env) (S old) level
        alpha rho' g).

(** Непосредственный предшественник достижимого правила несёт корректность
    не только контекста, но и своего полного окружения. *)
Theorem hm_complete_reachable_rule_bounded_edge :
    forall e t old level alpha rho p,
    RF.goal_wf old level (hm_query e t) ->
    symbolic_canonical_shape old alpha ->
    hm_indexed_family e t old level alpha rho p ->
    hm_complete_position_is_rule p ->
    exists parent,
      hm_indexed_family e t old level alpha rho parent /\
      hm_complete_bounded_exists_edge parent p.
Proof.
  intros e t old level alpha rho p RootWF RootCanon Reach Rule.
  destruct (hm_complete_reachable_rule_preallocation
    e t old level alpha rho p RootWF RootCanon Reach Rule)
    as (parent & Parent & Edge & Pre).
  destruct Edge as [B ctx env slot lev input target target' g Scoped Same Frame].
  cbn [hm_complete_preallocation] in Pre.
  destruct Pre as (Raw & Canon & Fixed & Avoid).
  pose proof (hm_raw_reachable_wf e t old level alpha rho RootWF _ Parent)
    as WF.
  cbn [hm_raw_position_wf] in WF.
  destruct WF as (_ & Env & _).
  eexists. split; [exact Parent|].
  constructor; assumption.
Qed.
