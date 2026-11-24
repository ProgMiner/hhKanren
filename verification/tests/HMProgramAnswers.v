From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Rule.RuleFormulas Rule.Search.RuleSearch
  Rule.Reduction.Certificate.RuleReductionCertificateFinite
  Rule.Reduction.Certificate.RuleReductionCertificateConstructors
  HM.Program.HMProgram.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module Cert := RuleReductionCertificateFinite.
Module Build := RuleReductionCertificateConstructors.

(** * Конечный ответ для закрытой константы HM

    Свидетельство использует настоящий список программных замыканий,
    унификацию и справедливый планировщик [RuleSearch]. *)

(** Пустое начальное состояние для закрытого запроса. *)
Definition hm_initial : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Состояние после инстанцирования всеобщего окружения клаузы [int]. *)
Definition hm_int_fresh : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Результат связывает свежее окружение с пустым окружением HM. *)
Definition hm_int_answer : state :=
  put (0, 0) hnil hm_int_fresh.

(** Закрытое программное замыкание правила для целочисленной константы. *)
Definition hm_int_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := type_int;
     RF.closure_env := closed_environment |}.

(** Начальный лист корректен относительно всех девяти клауз программы. *)
Lemma hm_int_leaf_wf :
  RS.leaf_wf hm_context closed_environment 0 (hm_query hint tint) hm_initial.
Proof.
  unfold RS.leaf_wf, RS.state_wf, fresh_state, store_below,
    store_normalizes, scoped_store, hm_initial.
  simpl.
  split.
  - split.
    + intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
    + split; intros x t H; rewrite StoreImpl.lookup_empty in H; discriminate.
  - split.
    + unfold hm_context, hm_program, RF.context_wf, RF.closure_wf.
      simpl. repeat (constructor; [split; [intros []|simpl; tauto]|]).
      constructor.
    + split.
      * intros [].
      * simpl. tauto.
Qed.

(** Конкретное вхождение клаузы [int] в статическом контексте. *)
Lemma hm_int_member : In hm_int_closure hm_context.
Proof. unfold hm_context, hm_program, hm_int_closure; simpl; auto. Qed.

(** Унификация головы выбранной клаузы с начальной целью. *)
Lemma hm_int_unify :
  unify [(args3 hint (LVar (0, 0)) tint, args3 hint hnil tint)]
    hm_int_fresh (Some hm_int_answer).
Proof.
  split.
  - apply store_normalizes_normal_work.
    unfold hm_int_fresh. simpl. intros x t H.
    rewrite StoreImpl.lookup_empty in H. discriminate.
  - unfold args3, hint, hnil, tint, hm_int_fresh, hm_int_answer. simpl.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_pair; [discriminate|].
    eapply Unify_walk.
    { apply Walk_free. apply StoreImpl.lookup_empty. }
    { constructor. }
    eapply Unify_left_success with (u := Cst 2)
      (s' := {| store := StoreImpl.empty; next_id := 1 |}).
    { discriminate. }
    { apply Lower_walk with (u := Cst 2); constructor. }
    eapply Unify_walk; [constructor|constructor|].
    apply Unify_equal.
    change (unify_work [] (put (0, 0) hnil hm_int_fresh)
      (Some (put (0, 0) hnil hm_int_fresh))).
    constructor.
Qed.

(** Выбранная ветвь настоящего поиска содержит конечный сертификат ответа. *)
Theorem hm_int_certificate :
  Cert.finite_certificate
    (RS.RLeaf hm_context closed_environment 0 (hm_query hint tint) hm_initial)
    hm_int_answer.
Proof.
  unfold hm_query, typeof.
  eapply Build.certificate_atom_member with (c := hm_int_closure).
  - exact hm_int_leaf_wf.
  - apply hm_int_member.
  - unfold hm_int_closure. simpl.
    unfold type_int.
    apply Build.certificate_back_forall.
    eapply Cert.Cert_back_answer.
    eapply RS.Step_back_atom_success.
    + reflexivity.
    + change (unify
        [(args3 hint (LVar (0, 0)) tint, args3 hint hnil tint)]
        hm_int_fresh (Some hm_int_answer)).
      exact hm_int_unify.
Qed.

(** Справедливое исполнение исходного запроса действительно содержит ответ,
    а не только сертификат внутреннего узла. *)
Theorem hm_int_stream_answer :
  exists tr,
    RS.executes
      (RS.RRunning
        (RS.RLeaf hm_context closed_environment 0
          (hm_query hint tint) hm_initial)) tr /\
    in_stream (RS.RAnswer hm_int_answer) tr.
Proof.
  eapply Cert.finite_certificate_structural_answer with (bound := 0).
  - simpl. split; [exact hm_int_leaf_wf|lia].
  - exact hm_int_certificate.
Qed.

(** Единственная запись ответа связывает служебную переменную окружения
    с пустым окружением; тип запроса задан точно как [int]. *)
Lemma hm_int_answer_binding :
  StoreImpl.lookup (0, 0) (store hm_int_answer) = Some hnil.
Proof. unfold hm_int_answer, put. simpl. apply StoreImpl.lookup_set_eq. Qed.

(** Других связей в ответе нет: свежая переменная клаузы не является
    переменной типа исходного закрытого запроса. *)
Lemma hm_int_answer_other : forall x,
  x <> (0, 0) -> StoreImpl.lookup x (store hm_int_answer) = None.
Proof.
  intros x H. unfold hm_int_answer, hm_int_fresh, put. simpl.
  rewrite StoreImpl.lookup_set_neq by exact H.
  apply StoreImpl.lookup_empty.
Qed.

(** Хранилище ответа нормализуемо: единственная связь указывает на константу. *)
Lemma hm_int_answer_normalizes : store_normalizes (store hm_int_answer).
Proof.
  intros x t H.
  destruct (variable_eq_dec x (0, 0)) as [E|E].
  - subst x. rewrite hm_int_answer_binding in H. inversion H; subst t.
    exists hnil. apply Normal_constant.
    eapply Walk_bound.
    + apply hm_int_answer_binding.
    + apply Walk_constant.
  - rewrite hm_int_answer_other in H by exact E. discriminate.
Qed.

(** Нормализованный запрошенный тип ответа остаётся [int]. *)
Lemma hm_int_answer_type_normal :
  normal_form (store hm_int_answer) hm_int_answer_normalizes tint = tint.
Proof.
  apply normal_iff_normal_form. apply Normal_constant, Walk_constant.
Qed.

Print Assumptions hm_int_unify.
Print Assumptions hm_int_certificate.
Print Assumptions hm_int_stream_answer.
Print Assumptions hm_int_answer_binding.
Print Assumptions hm_int_answer_other.
Print Assumptions hm_int_answer_normalizes.
Print Assumptions hm_int_answer_type_normal.
