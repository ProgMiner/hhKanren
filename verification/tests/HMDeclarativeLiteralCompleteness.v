From Stdlib Require Import List Lia.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalStack
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeContext
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsObservation HM.Constraints.HMConstraintsInduction
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  Rule.Preparation.RulePreparationSymbolicInstantiation
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Export tests.HMDeclarativeCompletenessDecode.
Require Import HM.Declarative.Completeness.HMDeclarativeCompletenessCertificate
  tests.HMDeclarativeLiteralCertificate.
Require Import Substitution.SubstitutionCanonical.

(** * Обратное отражение чистого вывода HM

    Отражение относится к закодированному типу и представленному
    окружению, а не к произвольным несортированным ответам FOHH.
    Сортируются образы конечной системы ограничений, а не все
    промежуточные свидетели исходного вывода. *)

(** Чистый ранговый вывод закодированного запроса отражается в
    декларативную типизацию. Из него извлекаются конечные ограничения;
    сортированная модель и общее декодирование слотов сохраняют Γ и
    целевой код. Свидетельство сворачивается в декларативный вывод:
    в случае [let] одна принципиальная схема правой части покрывает
    все востребованные экземпляры. Декларативный вывод не предполагается. *)
Theorem hm_declarative_uniform_complete :
  forall g e t names keys local bound level height rank,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys local ->
  ranked_uniform height rank bound level
    (marked_translate_context (local ++ hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (encode_expr e) (hm_names keys) (encode_type names t))) ->
  hm_has_type g e t.
Proof.
  intros g e t names keys local bound level height rank Inject Rep Derivation.
  set (frames := map (fun p => hm_cfact (snd p) (marked_translate_closure
    (hm_decl_scheme_frame names (snd p) (fst p)))) (combine g keys)).
  assert (Linear : hm_layout_stack_linear frames).
  { unfold frames. apply hm_decl_represented_stack_linear. }
  assert (Lexical : hm_lexical_stack keys (marked_translate_context local)).
  { now apply hm_decl_represented_lexical_stack with (names := names) (g := g). }
  assert (Observed : hm_observed_stack (fun x => LVar x) keys frames
    (marked_translate_context local)).
  { unfold frames. rewrite <- (hm_decl_represented_stack_context
      names g keys local Rep).
    destruct Rep as [Unique [Length _]].
    now apply hm_decl_represented_observed_identity. }
  assert (Focused : ranked_uniform height rank bound level
    (marked_translate_context local ++
      marked_solution_context (fun x => LVar x) (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (encode_expr e) (hm_names keys) (encode_type names t)))).
  { eapply (proj1 ranked_uniform_pointwise_mutual); [| |intros []].
    - unfold marked_translate_context in Derivation. rewrite map_app in Derivation.
      exact Derivation.
    - apply hm_decl_context_pointwise_prefix, hm_decl_marked_identity_context. }
  assert (Scope : hm_layout_wellscoped frames (encode_expr e)).
  { eapply hm_observed_clean_layout_scope;
      [apply scoped_identity|exact Observed|exact Lexical|exact Linear|
       apply encode_expr_ground|exact Focused]. }
  set (start := S (Utils.finite_nat_max
    (term_ids (encode_type names t) ++
     map fst (hm_observed_frames_support frames) ++
     map (fun x => fst (names x)) (env_fv g)))).
  assert (TargetBound : ids_below start (encode_type names t)).
  { intros x X. unfold start.
    pose proof (Utils.finite_nat_max_member
      (term_ids (encode_type names t) ++
       map fst (hm_observed_frames_support frames) ++
       map (fun y => fst (names y)) (env_fv g))
      x ltac:(apply in_or_app; now left)). lia. }
  assert (FrameBound : forall x,
    In x (hm_observed_frames_support frames) -> fst x < start).
  { intros x X. unfold start.
    pose proof (Utils.finite_nat_max_member
      (term_ids (encode_type names t) ++
       map fst (hm_observed_frames_support frames) ++
       map (fun y => fst (names y)) (env_fv g))
      (fst x) ltac:(apply in_or_app; right;
        apply in_or_app; left; now apply in_map)). lia. }
  assert (EnvBound : forall x, In x (env_fv g) -> fst (names x) < start).
  { intros x X. unfold start.
    pose proof (Utils.finite_nat_max_member
      (term_ids (encode_type names t) ++
       map fst (hm_observed_frames_support frames) ++
       map (fun y => fst (names y)) (env_fv g))
      (fst (names x)) ltac:(apply in_or_app; right;
        apply in_or_app; right; apply in_map_iff;
        exists x; split; [reflexivity|exact X])). lia. }
  destruct (hm_wellscoped_layout_exists frames (encode_expr e) Scope
    (encode_type names t) start level) as [out Layout].
  assert (FramesSorted : Forall hm_decl_layout_frame_sorted frames).
  { unfold frames. apply hm_decl_represented_stack_sorted. }
  assert (FocusedIdentity : ranked_uniform height rank bound level
    (marked_translate_context local ++
      marked_solution_context (fun x => LVar x) (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (encode_expr e) (hm_names keys)
        (Terms.subst_logical (fun x => LVar x) (encode_type names t))))).
  { rewrite subst_logical_identity. exact Focused. }
  destruct (hm_decl_ranked_finite_type_certificate
    names g keys local t (fun x => LVar x) height rank bound level
    (fun x => LVar x) keys frames (marked_translate_context local)
    (encode_expr e) start out
    Inject Rep scoped_identity Observed Lexical Linear FramesSorted
    (encode_expr_ground e) TargetBound FrameBound
    ltac:(intros x X; split; [now apply EnvBound|constructor])
    ltac:(rewrite subst_logical_identity; apply encode_type_sorted)
    FocusedIdentity Layout)
    as (pi & extended & output & PiScoped & PiModel & PiSorted & EnvSame &
      Support & TargetSame & ExtInject & ExtRep & TargetCode & OutputCode &
      SlotDecode).
  assert (OutputEqual : output = t).
  { apply (encode_type_injective extended ExtInject).
    rewrite OutputCode, TargetCode, subst_logical_identity. reflexivity. }
  subst output.
  assert (FreeFixed : forall x, In x (env_fv g) ->
    pi (extended x) = LVar (extended x)).
  { intros x X.
    pose proof (hm_decl_same_context_free_names names extended g keys local
      Inject ExtInject Rep ExtRep x X) as Same.
    rewrite <- Same, (EnvSame x X). reflexivity. }
  assert (FactReady : forall s key, In (s, key) (combine g keys) ->
     hm_decl_cert_fact_ready (encode_type extended) pi key
      (marked_translate_closure (hm_decl_scheme_frame extended key s)) s).
  { intros s key Member. apply hm_decl_represented_fact_ready; [exact ExtInject|].
    intros x X. apply FreeFixed. unfold env_fv. apply in_flat_map.
    exists s. split; [now apply in_combine_l in Member|exact X]. }
  assert (OwnerStack :
     hm_decl_cost_owner_stack (encode_type extended) pi frames
       (map hm_cert_owner_scheme g)).
  { unfold frames. rewrite (hm_decl_represented_frames_same
      names extended g keys local Rep ExtRep).
    apply hm_decl_represented_owner_stack.
    - destruct Rep as [_ [Length _]]. exact Length.
    - exact FactReady. }
  assert (TargetModel :
    encode_type extended t = Terms.subst_logical pi (encode_type names t)).
  { rewrite TargetCode, TargetSame, subst_logical_identity. reflexivity. }
  destruct Layout as [cost Cost].
   exact (hm_decl_cost_initial_fold frames e t (encode_type extended) pi g
     (encode_type names t) start level out cost
     (hm_decl_cert_logical_code extended ExtInject) OwnerStack Cost
     TargetModel PiModel SlotDecode).
Qed.
