From Stdlib Require Import List.
Import ListNotations.
Require Import Substitution.Substitution Substitution.SubstitutionNormal
  HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeTyping HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.HMDeclarativeTypeCodec
  HM.Declarative.HMDeclarativeContextRepresentation
  HM.Lexical.HMLexical HM.Lexical.HMLexicalSuppliedFrames
  HM.Positions.HMPositionsRawContext
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  HM.W.HMWExecution HM.W.HMWSearch
  HM.W.HMWPrincipalAnswer.

(** * Проверки W и его связи с типизацией и поиском *)

(** Тождественная функция получает один свежий параметр,
    общий для области и результата стрелки. *)
Example hm_w_identity_computes :
  hm_w_infer [] (ELam (EVar 0)) = Some (TArrow (TVar 1) (TVar 1)).
Proof. reflexivity. Qed.

(** Точка входа извлечения в OCaml — один замкнутый булев тест.
    При вычислении применения W вызывает унификатор и читает результат.
    Скрипт [hmw_extraction_smoke.sh] проверяет, что тест даёт [true]. *)
Definition hm_w_identity_application_smoke : bool :=
  match hm_w_infer [] (EApp (ELam (EVar 0)) EInt) with
  | Some TInt => true
  | _ => false
  end.

(** Два обращения к [id] инстанцируют одну схему независимо.
    Принятие этого типа доказывается декларативным выводом через
    [hm_w_accepts_iff_typing], а не редукцией вычислителя W. *)
Example hm_w_polymorphic_let :
  hm_w_accepts []
    (ELet (ELam (EVar 0)) (EPair (EApp (EVar 0) EInt) (EApp (EVar 0) EBool)))
    (TPair TInt TBool).
Proof.
  apply hm_w_accepts_iff_typing.
  eapply HT_Let with (a := TArrow (TVar 0) (TVar 0)).
  - apply HT_Lam. eapply HT_Var; [reflexivity|].
    apply instance_mono. reflexivity.
  - apply HT_Pair.
    + eapply HT_App with (a := TInt); [|constructor].
      eapply HT_Var; [reflexivity|].
      apply Gen_instance_iff. exists [(0, TInt)]. split; [intros x []|].
      reflexivity.
    + eapply HT_App with (a := TBool); [|constructor].
      eapply HT_Var; [reflexivity|].
      apply Gen_instance_iff. exists [(0, TBool)]. split; [intros x []|].
      reflexivity.
Qed.

(** Целое не может быть функцией. Отказ следует из отсутствия
    декларативного вывода, а не проверяется редукцией W. *)
Example hm_w_rejects_integer_application :
  hm_w_infer [] (EApp EInt EInt) = None.
Proof.
  apply hm_w_infer_failure. intros [t D]. inversion D; subst.
  match goal with H : hm_has_type [] EInt (TArrow _ _) |- _ =>
    inversion H
  end.
Qed.

(** Мономорфный параметр внешнего Γ нельзя уточнить до стрелки.
    Отказ снова следует из отсутствия декларативного вывода. *)
Example hm_w_keeps_environment_rigid :
  hm_w_infer [mono (TVar 0)] (EApp (EVar 0) EInt) = None.
Proof.
  apply hm_w_infer_failure. intros [t D]. inversion D; subst.
  match goal with H : hm_has_type _ (EVar 0) (TArrow _ _) |- _ =>
    inversion H; subst
  end.
  match goal with At : nth_error _ 0 = Some ?s |- _ =>
    simpl in At; inversion At; subst s
  end.
  match goal with I : instance (mono (TVar 0)) (TArrow _ _) |- _ =>
    apply instance_mono in I; discriminate
  end.
Qed.

(** В пустом окружении граница до выдачи порта равна нулю; таким
    образом исходный порт имеет ID и уровень ноль, а счётчик равен 1. *)
Corollary hm_w_fixed_query_empty : forall E,
  hm_w_fixed_query [] [] [] E 0 1 (0, 0).
Proof.
  intro E. apply hm_w_fixed_query_fresh_port.
  - apply hm_raw_program_wf.
  - split; [intros i []|exact I].
  - apply hm_supplied_frames_of_stack, hm_supplied_empty.
  - intros rho. split; [reflexivity|].
    exists []. split.
    + unfold hm_decl_context_representation. simpl.
      split; [constructor|auto].
    + split; intros c [].
Qed.

(** В множестве ответов исходного запроса ровно одно сырое состояние.
    Его нормальная форма кодирует главную стрелку тождества. *)
Example hm_w_fohh_identity_singleton :
  exists out A,
    (forall other, search_answer
      (hm_w_type_root [] [] (ELam (EVar 0)) 0 1 (0, 0)) other <->
      other = out) /\
    store_normalizes (store out) /\
    (forall N : store_normalizes (store out),
      normal_substitution (store out) N (0, 0) = hm_open_eigen_encode_type A) /\
    hm_w_same_type_up_to_names [] (TArrow (TVar 1) (TVar 1)) A.
Proof.
  pose proof (hm_w_fixed_query_answer_set [] [] [] (ELam (EVar 0))
    0 1 (0, 0) (hm_w_fixed_query_empty _)) as Contract.
  cbn zeta in Contract. rewrite hm_w_identity_computes in Contract.
  destruct (Contract ltac:(intros x []))
    as (out & A & One & Normal & Read & _ & Same & _).
  exists out, A. repeat split.
  - apply (proj1 (One _)); assumption.
  - apply (proj2 (One _)); assumption.
  - exact Normal.
  - intro N. exact (proj1 (Read N)).
  - exact Same.
Qed.

(** Отказ W исключает даже сырые ответы, для которых не проверялся сорт. *)
Example hm_w_fohh_failed_application_empty :
  forall out, ~ search_answer
    (hm_w_type_root [] [] (EApp EInt EInt) 0 1 (0, 0)) out.
Proof.
  pose proof (hm_w_fixed_query_answer_set [] [] [] (EApp EInt EInt)
    0 1 (0, 0) (hm_w_fixed_query_empty _)) as Contract.
  cbn zeta in Contract. now rewrite hm_w_rejects_integer_application in Contract.
Qed.
