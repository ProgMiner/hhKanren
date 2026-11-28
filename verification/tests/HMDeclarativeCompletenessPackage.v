From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.Unification HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalLookup
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsObservation HM.Constraints.HMConstraintsModelInduction
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRelative
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeInstance
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeReindex
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  tests.HMDeclarativeCompletenessLawUseAlternative
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Единый пакет относительной принципиальности для [let] *)

(** Совместная модель сортированной системы порождает одно решение и одну
    схему, независимо от числа последующих использований. Кодирование
    меняется только вне конечных имён Γ и фиксированного внешнего результата.
    Другие модели могут иметь произвольные scoped-образы вне портов Γ. *)
Theorem hm_decl_relative_gen_package :
  forall names g keys ctx result work slot fixed,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  scoped_instance fixed -> equations_model fixed work ->
  (forall x, In x (env_fv g) -> fixed (names x) = LVar (names x)) ->
  exists extended principal bound pi,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended result = encode_type names result /\
    (forall x, In x (env_fv g) -> extended x = names x) /\
    scoped_instance pi /\ equations_model pi work /\
    fst slot < bound /\ encode_type extended principal = pi slot /\
    (forall x, In x (env_fv g) ->
      fst (extended x) < bound /\ pi (extended x) = LVar (extended x)) /\
    (forall model, scoped_instance model -> equations_model model work ->
      (forall x, In x (env_fv g) ->
        model (extended x) = LVar (extended x)) ->
      exists delta, scoped_instance delta /\
        forall x, fst x < bound ->
          model x = Terms.instance delta (pi x)) /\
    (forall model use, scoped_instance model -> equations_model model work ->
      (forall x, In x (env_fv g) ->
        model (extended x) = LVar (extended x)) ->
      model slot = encode_type extended use ->
      HMDeclarativeSyntax.instance (Gen g principal) use).
Proof.
  intros names g keys ctx result work slot fixed Inject Rep Work Scoped Model Env.
  set (ports := map names (env_fv g)).
  assert (PortSorted : forall v, In v ports ->
    hm_type_code (fun _ => False) (fixed v)).
  { intros v V. unfold ports in V. apply in_map_iff in V as [x [<- X]].
    rewrite (Env x X). constructor. }
  destruct (hm_decl_relative_empty_above work ports fixed (S (fst slot))
    Work Scoped Model PortSorted)
    as [bound [pi [Above [PiScoped [PiModel [Port [Sorted Relative]]]]]]].
  assert (Old : fst slot < bound) by lia.
  destruct (hm_decl_reindex_sorted_principal names g keys ctx result (pi slot)
    Inject Rep (Sorted slot Old)) as [extended [principal [ExtInject
      [ExtRep [Target [TypeCode [_ ContextNames]]]]]]].
  assert (EnvNames : forall x, In x (env_fv g) -> extended x = names x).
  { intros x X. destruct (hm_decl_env_fv_scheme_names g x X) as [s [S Member]].
    now apply (ContextNames s x S). }
  assert (Ports : forall x, In x (env_fv g) ->
    fst (extended x) < bound /\ pi (extended x) = LVar (extended x)).
  { intros x X. rewrite (EnvNames x X).
    assert (V : In (names x) ports) by (unfold ports; now apply in_map).
    destruct (Port _ V) as [Below Equal].
    rewrite Equal, (Env x X). auto. }
  assert (Factor : forall model, scoped_instance model ->
    equations_model model work ->
    (forall x, In x (env_fv g) ->
      model (extended x) = LVar (extended x)) ->
    exists delta, scoped_instance delta /\
      forall x, fst x < bound ->
        model x = Terms.instance delta (pi x)).
  { intros m S M A. apply Relative; auto.
    intros v V. unfold ports in V. apply in_map_iff in V as [x [<- X]].
    rewrite (Env x X). specialize (A x X). now rewrite (EnvNames x X) in A. }
  exists extended, principal, bound, pi.
  split; [exact ExtInject|]. split; [exact ExtRep|]. split; [exact Target|].
  split; [exact EnvNames|]. split; [exact PiScoped|]. split; [exact PiModel|].
  split; [exact Old|]. split; [exact TypeCode|]. split; [exact Ports|].
  split; [exact Factor|].
  intros model use S M A Output.
  eapply hm_decl_relative_principal_gen_instance; eauto.
Qed.

(** Один чистый вывод RHS и один его layout задают одну схему для всех
    фактических обратных использований сохранённого закона, удовлетворяющих
    условиям лексического replay и переноса layout. Молодые переменные
    каждого использования обрабатываются его собственным кодированием,
    тогда как принципиальный тип и переиндексирование выбираются один раз.

    Выражения типов каждого применения кодируются общим [extended]; данная
    лемма не утверждает пока, что произвольные несортированные
    промежуточные свидетели всего продолжения имеют такую форму. *)
Theorem hm_decl_ranked_rhs_all_real_uses :
  forall names g keys ctx outer_result source h r proof_bound old_level rho
    stack_names frames old value slot old_start out key,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  scoped_instance rho ->
  hm_observed_stack rho stack_names frames old ->
  hm_lexical_stack stack_names old ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_layout_wellscoped frames value ->
  hm_ground_expression value ->
  hm_layout_expr frames value (LVar slot) old_start old_level out ->
  snd slot = old_level -> fst slot < old_start ->
  ~ In slot (hm_observed_frames_support frames) ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < old_start) ->
  (exists context_bound,
    context_wf context_bound old_level (erase_context old)) ->
  (forall x, In x (env_fv g) ->
    fst (names x) < fst slot /\ rho (names x) = LVar (names x)) ->
  ranked_uniform h r proof_bound old_level
    (old ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 value (hm_names stack_names) (rho slot))) ->
  exists extended principal,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended outer_result = encode_type names outer_result /\
    (forall use B hu ru nu level use_source later
      (env : environment B) law new_slot new_start,
      (forall d, In d later ->
        exists k, ~ In k stack_names /\
          hm_environment_keyed_tree k (marked_env d) (marked_body d)) ->
      hm_lexical_law_at stack_names key value env law ->
      ranked_uniform_back hu ru nu level
        (later ++ old ++
          marked_solution_context use_source (marked_translate_context hm_context))
        B env law hm_binding (Con (Terms.EVar key) (encode_type extended use)) ->
      old_level <= level -> snd new_slot = level ->
      fst new_slot < new_start ->
      ~ In new_slot (hm_observed_frames_support frames) ->
      (forall x, In x (hm_observed_frames_support frames) -> fst x < new_start) ->
      HMDeclarativeSyntax.instance (Gen g principal) use).
Proof.
  intros names g keys ctx outer_result source h r proof_bound old_level rho
    stack_names frames old value slot old_start out key Inject Rep Scoped
    Observed Stack Linear Frames Scope Ground Layout SlotLevel SlotStart SlotFresh
    FrameBound OldWF Env Derivation.
  assert (TargetBound : ids_below old_start (LVar slot)).
  { unfold ids_below. simpl. intros i [E|[]]. now subst i. }
  assert (D : ranked_uniform h r proof_bound old_level
    (old ++ marked_solution_context source (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 value (hm_names stack_names) (Terms.instance rho (LVar slot))))).
  { exact Derivation. }
  destruct (hm_observed_canonical_layout_model source h r proof_bound old_level
    rho stack_names frames old value (LVar slot) old_start out Scoped Observed
    Stack Linear Ground TargetBound FrameBound D Layout)
    as [table [_ [_ [FixedScoped [Same [_ FixedModel]]]]]].
  set (fixed := hm_constraint_extend table rho).
  assert (FixedEnv : forall x, In x (env_fv g) ->
    fixed (names x) = LVar (names x)).
  { intros x X. destruct (Env x X) as [Below E].
    unfold fixed. rewrite Same; [exact E|lia]. }
  assert (Work : Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) (hm_layout_work out)).
  { eapply hm_decl_layout_sorted; [exact Layout|exact Frames|constructor]. }
  destruct (hm_decl_relative_gen_package names g keys ctx outer_result
    (hm_layout_work out) slot fixed Inject Rep Work FixedScoped FixedModel FixedEnv)
    as (extended & principal & bound & pi & ExtInject & ExtRep & ResultCode &
      EnvNames & PiScoped & PiModel & SlotBound & PrincipalCode & Ports &
      Relative & Instances).
  exists extended, principal. split; [exact ExtInject|].
  split; [exact ExtRep|]. split; [exact ResultCode|].
  intros use B hu ru nu level use_source later env law new_slot new_start
    Later Law Back Level NewLevel NewStart NewFresh NewFrames.
  eapply (hm_decl_real_law_use_gen_instance B hu ru nu level use_source later
    stack_names old env law key value frames rho slot old_start old_level out
    new_slot new_start 15 extended g principal use pi bound); eauto; try lia.
  - intros x X. rewrite (EnvNames x X).
    destruct (Env x X) as [OldID Rho].
    destruct (Ports x X) as [PBound PValue].
    rewrite (EnvNames x X) in PBound, PValue. auto.
Qed.
