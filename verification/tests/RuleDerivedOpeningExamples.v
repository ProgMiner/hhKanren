From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge Rule.Search.RuleSearchBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Search.Invariants.RuleSearchInvariantsSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.Invariants.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

Require Export Rule.Derived.RuleDerivedWitnesses.

Require Import Rule.Derived.RuleDerivedOpening.
(** Без корректности исходного окружения обратный перенос неверен: даже
    неиспользуемое связанное имя проверяется правилом всеобщности. Открытие
    удаляет это имя, поэтому раскрытая цель имеет корректное окружение.
    Инверсия правила всеобщности вынуждает корректность исходного окружения,
    которой противоречит идентификатор логической переменной при границе ноль.
    Этот пример не удовлетворяет и предпосылке допустимости [w]. *)
Lemma pure_open_reverse_needs_environment_wf :
  let w : runtime_term := LVar (0, 0) in
  let e : environment unit := fun _ => w in
  let pm : unit -> option Empty_set := fun _ => None in
  let g : goal unit := GForall GTrue in
  (forall b, e b = match pm b with None => w | Some c =>
    closed_environment c end) /\
  uniform 0 0 [] Empty_set closed_environment (pure_open_goal pm w g) /\
  ~ uniform 0 0 [] unit e g.
Proof.
  cbn zeta. split; [reflexivity|]. split.
  - simpl. apply U_forall.
    + constructor.
    + intros [].
    + simpl. exact I.
    + apply U_true.
  - assert (F : forall n l D B (e : environment B) g,
      uniform n l D B e g ->
      match g with GForall _ => environment_wf n l e | _ => True end).
    { intros n l D B e g H. destruct H; simpl; auto. }
    intro H. pose proof (F 0 0 [] unit _ _ H tt) as E.
    destruct E as [Ids _]. unfold ids_below in Ids. simpl in Ids.
    specialize (Ids 0 (or_introl eq_refl)). lia.
Qed.


(** Одностороннего отношения контекстов, достаточного при прямом переносе,
    недостаточно для обратного: дополнительный факт в раскрытом контексте
    может быть единственной причиной выводимости атома. Пустой исходный
    контекст удовлетворяет прямому отношению вакуумно, но не доказывает атом. *)
Lemma pure_open_reverse_needs_context_back :
  let e : environment unit := fun _ => Cst 0 in
  let pm : unit -> option unit := @Some unit in
  let g : goal unit := GAtom 0 (Cst 0) in
  let c : closure := {| closure_binders := unit;
    closure_clause := DAtom 0 (Cst 0); closure_env := e |} in
  pure_open_context_rel (Cst 0) [] [c] /\
  uniform 0 0 [c] unit e (pure_open_goal pm (Cst 0) g) /\
  ~ uniform 0 0 [] unit e g.
Proof.
  cbn zeta. split.
  - intros c I. inversion I.
  - split.
    + simpl. eapply U_atom.
      * simpl. auto.
      * apply UB_fact. reflexivity.
    + intro U.
      destruct (herbrand_uniform_atomic_back 0 0 [] unit _
        (GAtom 0 (Cst 0)) U) as [c [I _]].
      inversion I.
Qed.


