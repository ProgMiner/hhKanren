From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution Pure.PureFormulas
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.Search.RuleSearch
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Reduction.Certificate.RuleReductionCertificateFinite
  Rule.Reduction.Certificate.RuleReductionCertificateConstructors
  Rule.Reduction.Demand.RuleReductionDemandAnnotations.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module Cert := RuleReductionCertificateFinite.
Module Build := RuleReductionCertificateConstructors.
Module Demand := RuleReductionDemandAnnotations.

(** * Проверка сертификата и аннотации без предположений об ответе *)

(** Пустое состояние тестового поиска. *)
Definition certificate_example_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Корректность закрытой дизъюнкции двух истинных целей. *)
Lemma certificate_example_or_wf :
  RS.leaf_wf [] closed_environment 0 (RF.GOr RF.GTrue RF.GTrue)
    certificate_example_state.
Proof.
  unfold RS.leaf_wf, RS.state_wf, fresh_state, store_below, store_normalizes,
    scoped_store, certificate_example_state. simpl.
  split.
  - split.
    + intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate.
    + split; intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate.
  - split; [constructor|]. split; [intros []|]. simpl. tauto.
Qed.

(** Сертификат непосредственно выбирает правую ветвь. *)
Example certificate_example_right :
  Cert.finite_certificate
    (RS.RLeaf [] closed_environment 0 (RF.GOr RF.GTrue RF.GTrue)
      certificate_example_state) certificate_example_state.
Proof.
  apply Build.certificate_or_right.
  - apply certificate_example_or_wf.
  - eapply Cert.Cert_leaf_answer. apply RS.Step_true.
Qed.

(** Из сертификата получается ответ любого исполнения, не только одного
    заранее выбранного потока. *)
Example certificate_example_any_execution : forall tr,
  RS.executes (RS.RRunning
    (RS.RLeaf [] closed_environment 0 (RF.GOr RF.GTrue RF.GTrue)
      certificate_example_state)) tr ->
  in_stream (RS.RAnswer certificate_example_state) tr.
Proof.
  intros. eapply Cert.finite_certificate_answer.
  - apply certificate_example_right.
  - exact H.
Qed.

(** Чистый вывод двукратно обращается к одному помеченному вхождению. *)
Example certificate_example_two_demands :
  Demand.demand_uniform 0 0 [(true, Demand.demand_example_fact)] Empty_set
    closed_environment (Demand.demand_example_goal 1) 2.
Proof.
  exact (Demand.demand_example_annotated 1).
Qed.

(** Вложенная в продолжение конструкция [GRule] с истинным запросом. *)
Definition certificate_inner_rule (B : Type) : RF.goal B :=
  RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue.

(** Внешнее правило передаёт управление вложенному правилу. *)
Definition certificate_outer_rule (B : Type) : RF.goal B :=
  RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0))
    (certificate_inner_rule B).

(** Проверка настоящих подготовки и производной на двух уровнях вложенности.
    Начальная корректность дана как обычная структурная предпосылка, но ни
    ответ, ни исполнение, ни готовый сертификат не предполагаются. *)
Example certificate_nested_forward : forall B ctx (env : environment B) level s
    (S : store_normalizes (store s)),
  RS.leaf_wf ctx env level (certificate_outer_rule B) s ->
  Cert.finite_certificate
    (RS.RLeaf ctx env level (certificate_outer_rule B) s) s.
Proof.
  intros B ctx env level s S W.
  unfold certificate_outer_rule in W |- *.
  set (rc := RuleSearchScheduling.prepared_rule_continuation B ctx env level
    RF.GTrue RF.GTrue (RF.DAtom 0 (Cst 0)) [] StoreImpl.empty
    (certificate_inner_rule B)).
  assert (ProductW : RuleSearchInvariants.tree_structural (next_id s)
    (RS.RRuleProduct (RS.RLeaf ctx env level RF.GTrue s) rc)).
  { unfold rc, RuleSearchScheduling.prepared_rule_continuation.
    eapply RuleSearchInvariants.prepare_success_structural with
      (S := S) (n := 0) (a := RF.GTrue) (d := RF.DAtom 0 (Cst 0));
      [exact W|lia|reflexivity]. }
  pose proof (RuleSearchScheduling.rule_product_answer_resume_future_ready
    (next_id s) (RS.RLeaf ctx env level RF.GTrue s) rc
    (RS.RLeaf ctx env level RF.GTrue s) s ProductW (RS.Reaches_refl _)
    (RS.Step_true B ctx env level s) S) as Ready.
  pose proof (Ready _ (RS.Reaches_refl _)) as InnerW.
  eapply Cert.finite_certificate_forward with
    (S := S) (vs := []) (a' := RF.GTrue) (d' := RF.DAtom 0 (Cst 0))
    (sigma := StoreImpl.empty) (prepared := s) (mid := s) (Smid := S).
  - exact W.
  - reflexivity.
  - eapply Cert.Cert_leaf_answer. apply RS.Step_true.
  - change (Cert.finite_certificate (RS.resume_rule rc s S) s).
    unfold rc, RS.resume_rule, RuleSearchScheduling.prepared_rule_continuation
      in InnerW |- *.
    cbn in InnerW |- *.
    unfold certificate_inner_rule in InnerW |- *.
    eapply Cert.finite_certificate_forward with
      (S := S) (vs := []) (a' := RF.GTrue) (d' := RF.DAtom 0 (Cst 0))
      (sigma := StoreImpl.empty) (prepared := s) (mid := s) (Smid := S).
    + exact InnerW.
    + reflexivity.
    + eapply Cert.Cert_leaf_answer. apply RS.Step_true.
    + cbn [RS.resume_rule RuleSearchScheduling.prepared_rule_continuation].
      eapply Cert.Cert_leaf_answer. apply RS.Step_true.
Qed.

Print Assumptions certificate_example_right.
Print Assumptions certificate_example_any_execution.
Print Assumptions certificate_example_two_demands.
Print Assumptions certificate_nested_forward.

(** Проверка зависимостей перенесённых результатов. *)
Require Import
  Rule.Reduction.Certificate.RuleReductionCertificateFinite
  Rule.Reduction.Certificate.RuleReductionCertificateConstructors
  Rule.Reduction.Demand.RuleReductionDemandAnnotations
  Rule.Reduction.Certificate.RuleReductionCertificateExtraction
  Rule.Reduction.Certificate.RuleReductionCertificateForward
  Rule.Reduction.Demand.RuleReductionDemandRaising
  Rule.Reduction.Demand.RuleReductionDemandReplay
  Rule.Reduction.Demand.RuleReductionDemandInnermost.

Print Assumptions RuleReductionCertificateFinite.finite_product_emits.
Print Assumptions RuleReductionCertificateFinite.finite_rule_product_emits.
Print Assumptions RuleReductionCertificateFinite.finite_certificate_emits.
Print Assumptions RuleReductionCertificateFinite.finite_certificate_forward.
Print Assumptions RuleReductionCertificateFinite.finite_certificate_answer.
Print Assumptions
  RuleReductionCertificateFinite.finite_certificate_structural_answer.
Print Assumptions RuleReductionCertificateConstructors.certificate_and.
Print Assumptions
  RuleReductionCertificateConstructors.certificate_or_left.
Print Assumptions
  RuleReductionCertificateConstructors.certificate_or_right.
Print Assumptions RuleReductionCertificateConstructors.certificate_exists.
Print Assumptions RuleReductionCertificateConstructors.certificate_forall.
Print Assumptions
  RuleReductionCertificateConstructors.certificate_implies.
Print Assumptions
  RuleReductionCertificateConstructors.certificate_back_forall.
Print Assumptions
  RuleReductionCertificateConstructors.certificate_back_rule.
Print Assumptions
  RuleReductionCertificateConstructors.certificate_back_and_left.
Print Assumptions
  RuleReductionCertificateConstructors.certificate_back_and_right.
Print Assumptions
  RuleReductionCertificateConstructors.certificate_select_member.
Print Assumptions
  RuleReductionCertificateConstructors.certificate_atom_member.
Print Assumptions RuleReductionDemandAnnotations.demand_erasure_mutual.
Print Assumptions RuleReductionDemandAnnotations.demand_member_lift.
Print Assumptions RuleReductionDemandAnnotations.demand_annotation_mutual.
Print Assumptions
  RuleReductionDemandAnnotations.derived_context_has_demand.
Print Assumptions
  RuleReductionDemandAnnotations.demand_zero_elimination_mutual.
Print Assumptions
  RuleReductionDemandAnnotations.derived_zero_demand_elimination.
Print Assumptions RuleReductionDemandAnnotations.demand_example_annotated.
Print Assumptions RuleReductionDemandAnnotations.demand_example_unbounded.
Print Assumptions
  RuleReductionCertificateExtraction.extract_true_certificate.
Print Assumptions
  RuleReductionCertificateExtraction.extract_equality_certificate.
Print Assumptions
  RuleReductionCertificateExtraction.extract_back_fact_certificate.
Print Assumptions
  RuleReductionCertificateForward.forward_query_to_annotated_continuation.
Print Assumptions
  RuleReductionCertificateForward.forward_certificates_represent.
Print Assumptions RuleReductionDemandRaising.demand_shift_mutual.
Print Assumptions RuleReductionDemandRaising.demand_rename_pointwise_member.
Print Assumptions RuleReductionDemandRaising.demand_forall_bound.
Print Assumptions RuleReductionDemandRaising.demand_bound_mutual.
Print Assumptions RuleReductionDemandReplay.demand_replay_zero.
Print Assumptions RuleReductionDemandReplay.demand_replay_annotate.
Print Assumptions RuleReductionDemandInnermost.innermost_marked_member.
Print Assumptions RuleReductionDemandInnermost.innermost_selected_mutual.
Print Assumptions RuleReductionDemandInnermost.innermost_unmarked_erase.
Print Assumptions RuleReductionDemandInnermost.innermost_selected_unmarked.
Print Assumptions RuleReductionDemandInnermost.innermost_positive_continuation.
Print Assumptions RuleReductionDemandInnermost.innermost_selected_wf_mutual.
Print Assumptions RuleReductionDemandInnermost.innermost_selected_wf_bounded.
Print Assumptions
  RuleReductionDemandInnermost.innermost_positive_continuation_wf.
