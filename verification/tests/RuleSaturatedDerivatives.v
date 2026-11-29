From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module SG := RulePreparationSymbolicGeneralization.
Module RSound := RuleTranslationContext.

(** * Самоподдерживающаяся производная при глобальном насыщении

    Пример опровергает консервативность насыщения всеми производными из
    [symbolic_reachable], если не сохранять порядок доказательств запросов.
    Он не опровергает полноту для исходного выводимого запроса. *)

(** Запрос и образец одинаковы, а заключение повторяет запрос. *)
Definition saturated_atom : RF.goal Empty_set := RF.GAtom 0 (Cst 0).

(** Продолжение истинно, поэтому локальный контракт выполнен безусловно. *)
Definition saturated_rule : RF.goal Empty_set :=
  RF.GRule saturated_atom 0 saturated_atom (RF.DAtom 0 (Cst 0)) RF.GTrue.

(** Производная замкнута в пустом окружении. *)
Definition saturated_fact : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 0 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Полный matcher успешно сопоставляет запрос с собой. *)
Lemma saturated_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    saturated_atom 0 saturated_atom (RF.DAtom 0 (Cst 0)) =
  Some ([], saturated_atom, RF.DAtom 0 (Cst 0), StoreImpl.empty).
Proof. reflexivity. Qed.

(** Точная производная есть сам факт, независимо от контекста. *)
Lemma saturated_derived : forall ctx,
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
    saturated_atom saturated_atom (RF.DAtom 0 (Cst 0)) [] ctx =
  RF.DAtom 0 (Cst 0).
Proof. reflexivity. Qed.

(** Контракт выполняется для всех контекстов и окружений, не только
    для контекстов насыщения. *)
Lemma saturated_local_contract :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule saturated_atom 0 saturated_atom
    (RF.DAtom 0 (Cst 0)) RF.GTrue ctx env old level.
Proof.
  intros ctx env old level.
  unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepare bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  cbn zeta. simpl. constructor.
Qed.

(** Факт принадлежит фактическому символическому замыканию пустой программы:
    конструктор достижимости не требует предварительного вывода запроса. *)
Lemma saturated_fact_reachable :
  symbolic_reachable saturated_rule []
    (Symbolic_clause Empty_set (RF.closure_clause saturated_fact)).
Proof.
  change (symbolic_reachable saturated_rule []
    (Symbolic_clause Empty_set (RF.DAtom 0 (Cst 0)))).
  rewrite <- (saturated_derived []).
  eapply Reach_derived with
    (q := saturated_atom) (n := 0) (a := saturated_atom)
    (d := RF.DAtom 0 (Cst 0)) (k := RF.GTrue)
    (ctx := []) (env := closed_environment) (old := 0) (level := 0)
    (initial := fun x => LVar x) (vs := []) (a' := saturated_atom)
    (d' := RF.DAtom 0 (Cst 0)) (matching := StoreImpl.empty).
  - apply Reach_root.
  - intros c H. inversion H.
  - constructor.
  - intros [].
  - unfold saturated_atom. simpl. tauto.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x H. simpl. reflexivity.
  - exact saturated_prepare.
Qed.

(** Из исходной пустой программы запрос не выводится при любой границе. *)
Lemma saturated_query_unprovable : forall bound level,
  ~ uniform bound level [] Empty_set closed_environment
      (RT.translate_goal saturated_atom).
Proof.
  intros bound level U.
  pose proof (herbrand_uniform_atomic_back _ _ _ _ _ _ U) as H.
  simpl in H. destruct H as [c [H _]]. inversion H.
Qed.

(** Насыщенная программа уже выводит и запрос, и весь чистый перевод
    правила. Единственный использованный факт зависит от самого запроса. *)
Lemma saturated_cycle :
  uniform 0 0 (RSound.translate_context [saturated_fact]) Empty_set
    closed_environment (RT.translate_goal saturated_atom) /\
  uniform 0 0 (RSound.translate_context [saturated_fact]) Empty_set
    closed_environment (RT.translate_goal saturated_rule).
Proof.
  assert (A : uniform 0 0 (RSound.translate_context [saturated_fact])
    Empty_set closed_environment (RT.translate_goal saturated_atom)).
  { eapply U_atom with (c := RSound.translate_closure saturated_fact).
    - simpl. auto.
    - unfold RSound.translate_closure, saturated_fact. simpl.
      apply UB_fact. reflexivity. }
  split; [exact A|].
  unfold saturated_rule. simpl. apply U_and; [exact A|].
  apply U_implies. constructor.
Qed.

Print Assumptions saturated_prepare.
Print Assumptions saturated_derived.
Print Assumptions saturated_local_contract.
Print Assumptions saturated_fact_reachable.
Print Assumptions saturated_query_unprovable.
Print Assumptions saturated_cycle.
