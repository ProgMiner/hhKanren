From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Unification.Unification Rule.RuleFormulas Rule.Search.RuleSearch
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  HM.Program.HMProgram tests.HMProgramExamples.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module Trace := RuleReductionSyntacticTrace.

(** * Независимые экземпляры обобщённого связывания

    Здесь проверяется настоящий обратный вывод по схеме, вычисленной
    [hm_let_synthetic_derive]. Это локальный тест самой схемы и унификации,
    а не трасса всего запроса [let]. *)

(** Состояние после раскрытия всеобщего квантора схемы. *)
Definition hm_let_instance_fresh : state :=
  {| store := StoreImpl.empty; next_id := 4 |}.

(** Состояние экземпляра, в котором свежая переменная типа связана константой. *)
Definition hm_let_instance_answer (c : nat) : state :=
  put (3, 1) (Cst c) hm_let_instance_fresh.

(** Атом [binding] для конкретного экземпляра [c → c]. *)
Definition hm_let_instance_target (c : nat) : runtime_term :=
  Con (EVar (0, 1)) (tarrow (Cst c) (Cst c)).

(** Унификация головы схемы с конкретным экземпляром использует одну свежую
    переменную в обеих позициях стрелки. *)
Lemma hm_let_instance_unify : forall c,
  unify
    [(Con (EVar (0, 1)) (tarrow (LVar (3, 1)) (LVar (3, 1))),
      hm_let_instance_target c)]
    hm_let_instance_fresh (Some (hm_let_instance_answer c)).
Proof.
  intros c. split.
  - apply store_normalizes_normal_work.
    unfold hm_let_instance_fresh. simpl. exact hm_empty_normalizes.
  - unfold hm_let_instance_target, tarrow.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    + apply Walk_free, StoreImpl.lookup_empty.
    + constructor.
    + eapply Unify_left_success with (u := Cst c)
        (s' := hm_let_instance_fresh).
      * discriminate.
      * eapply Lower_walk; constructor.
      * eapply Unify_walk.
        { eapply Walk_bound.
          { cbn [put store]. apply StoreImpl.lookup_set_eq. }
          { constructor. } }
        { constructor. }
        apply Unify_equal.
        unfold hm_let_instance_answer. constructor.
Qed.

(** Для произвольной константы конечная настоящая обратная цепочка схемы
    раскрывает универсальный квантор и выдаёт соответствующее состояние. *)
Lemma hm_let_instance_emits : forall c,
  Trace.emits
    (RS.RBackchain [] closed_environment 1 hm_let_synthetic_scheme hm_binding
      (hm_let_instance_target c) hm_prepared_state)
    (hm_let_instance_answer c).
Proof.
  intros c. unfold hm_let_synthetic_scheme.
  eapply Trace.Emits_step; [apply RS.Step_back_forall|].
  eapply Trace.Emits_answer.
  eapply RS.Step_back_atom_success.
  - reflexivity.
  - change (unify
      [(Con (EVar (0, 1)) (tarrow (LVar (3, 1)) (LVar (3, 1))),
        hm_let_instance_target c)]
      hm_let_instance_fresh (Some (hm_let_instance_answer c))).
    apply hm_let_instance_unify.
Qed.

(** Одна и та же схема имеет отдельные конечные выводы для [int] и [bool]:
    каждый начинает с отдельного исходного состояния и выделяет новую
    переменную. Это не доказательство исполнения обеих целей в одном [let]. *)
Theorem hm_let_scheme_int_and_bool :
  Trace.emits
    (RS.RBackchain [] closed_environment 1 hm_let_synthetic_scheme hm_binding
      (hm_let_instance_target 11) hm_prepared_state)
    (hm_let_instance_answer 11) /\
  Trace.emits
    (RS.RBackchain [] closed_environment 1 hm_let_synthetic_scheme hm_binding
      (hm_let_instance_target 12) hm_prepared_state)
    (hm_let_instance_answer 12).
Proof. split; apply hm_let_instance_emits. Qed.

(** Именно формула, вычисленная [derive_ctx] на изолированном входе,
    допускает два проверенных независимых обратных вывода. *)
Theorem hm_let_derived_int_and_bool :
  let d := RulePreparationDerive.derive_ctx hm_prepared_state
    hm_empty_normalizes closed_environment hm_let_synthetic_query
    hm_open_premise hm_open_conclusion [(2, 1)] hm_let_synthetic_match [] in
  Trace.emits
    (RS.RBackchain [] closed_environment 1 d hm_binding
      (hm_let_instance_target 11) hm_prepared_state)
    (hm_let_instance_answer 11) /\
  Trace.emits
    (RS.RBackchain [] closed_environment 1 d hm_binding
      (hm_let_instance_target 12) hm_prepared_state)
    (hm_let_instance_answer 12).
Proof.
  cbn zeta. rewrite hm_let_synthetic_derive.
  exact hm_let_scheme_int_and_bool.
Qed.

Print Assumptions hm_let_instance_unify.
Print Assumptions hm_let_instance_emits.
Print Assumptions hm_let_scheme_int_and_bool.
Print Assumptions hm_let_derived_int_and_bool.
