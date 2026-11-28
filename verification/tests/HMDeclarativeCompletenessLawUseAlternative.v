From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.Unification
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalLookup
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsCanonical
  HM.Cover.HMCoverEncoding HM.Cover.HMCoverLawUse
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeInstance
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

Require Import tests.HMDeclarativeCompletenessLawUse.
Require Import
  tests.HMDeclarativeLiteralDecode.
Require Import Substitution.SubstitutionCanonical.

(** * Обратное отражение фактического использования закона [let] *)

(** Кодированная молодая модель даёт экземпляр той же схемы, если она
    факторизуется через принципиальный тип и совпадает на портах Γ.
    Здесь не требуется сортированности кодированной модели: её временные
    константы устраняются до построения конечной подстановки HM. *)
Theorem hm_decl_encoded_model_gen_instance :
  forall names g principal result pi model slot bound delta base xs,
  (forall x y, names x = names y -> x = y) ->
  fst slot < bound ->
  pi slot = encode_type names principal ->
  (forall x, In x (env_fv g) ->
    fst (names x) < bound /\ pi (names x) = LVar (names x) /\
    model (names x) = LVar (names x)) ->
  (forall x, fst x < bound ->
    model x = Terms.instance delta (pi x)) ->
  14 < base ->
  model slot = hm_cover_encode base xs (encode_type names result) ->
  HMDeclarativeSyntax.instance (Gen g principal) result.
Proof.
  intros names g principal result pi model slot bound delta base xs Inject
    Slot TypeCode Ports Factor Base Output.
  eapply hm_decl_factor_encoded_gen_instance with
    (rho := fun x => hm_cover_decode base xs (delta x)); [exact Inject| |].
  - rewrite <- (hm_decl_decode_instance_type names principal delta base xs Base).
    rewrite <- TypeCode, <- (Factor slot Slot), Output.
    now apply hm_decl_type_decode_encode.
  - intros x X. destruct (Ports x X) as [Old [P M]].
    specialize (Factor (names x) Old). rewrite P in Factor. simpl in Factor.
    rewrite <- Factor, M. reflexivity.
Qed.

(** Один реальный обратный фокус сохранённого закона даёт экземпляр общей
    принципиальной схемы. Тип использования может содержать молодые
    логические имена: они кодируются при построении модели и декодируются
    после факторизации. Реальное использование и replay не заменяются
    предположением о декларативном выводе.

    Здесь явно перечислены условия отдельного фокуса из
    [hm_cover_fixed_law_encoded_model]. Доказательство их одновременного
    сохранения для всех узлов продолжения является отдельной задачей. *)
Theorem hm_decl_real_law_use_gen_instance :
  forall (B : Type) h r n level source later stack_names old
    (env : environment B) c key value frames rho slot old_start old_level out
    new_slot new_start base names g principal result pi factor_bound,
  hm_lexical_stack stack_names old ->
  (forall d, In d later ->
    exists k, ~ In k stack_names /\
      hm_environment_keyed_tree k (marked_env d) (marked_body d)) ->
  hm_lexical_law_at stack_names key value env c ->
  ranked_uniform_back h r n level
    (later ++ old ++
      marked_solution_context source (marked_translate_context hm_context))
    B env c hm_binding (Con (Terms.EVar key) (encode_type names result)) ->
  hm_layout_wellscoped frames value ->
  hm_layout_expr frames value (LVar slot) old_start old_level out ->
  old_level <= level -> snd slot = old_level -> snd new_slot = level ->
  fst slot < old_start -> fst new_slot < new_start ->
  ~ In slot (hm_observed_frames_support frames) ->
  ~ In new_slot (hm_observed_frames_support frames) ->
  (forall x, In x (hm_observed_frames_support frames) ->
    fst x < old_start /\ fst x < new_start) ->
  scoped_instance rho ->
  hm_observed_stack rho stack_names frames old ->
  (exists context_bound,
    context_wf context_bound old_level (erase_context old)) ->
  hm_layout_stack_linear frames ->
  (forall x y, names x = names y -> x = y) ->
  fst slot < factor_bound ->
  pi slot = encode_type names principal ->
  (forall x, In x (env_fv g) ->
    fst (names x) < fst slot /\
    fst (names x) < factor_bound /\
    rho (names x) = LVar (names x) /\
    pi (names x) = LVar (names x)) ->
  (forall model, scoped_instance model ->
    equations_model model (hm_layout_work out) ->
    (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
    exists delta, scoped_instance delta /\
      forall x, fst x < factor_bound ->
        model x = Terms.instance delta (pi x)) ->
  14 < base ->
  HMDeclarativeSyntax.instance (Gen g principal) result.
Proof.
  intros B h r n level source later stack_names old env c key value frames rho
    slot old_start old_level out new_slot new_start base names g principal result
    pi factor_bound Stack Later Law Back Scope Layout Level SlotLevel NewLevel
    SlotStart NewStart SlotFresh NewFresh FrameBounds Scoped Observed OldWF Linear
    Inject FactorBound TypeCode Ports Relative Base.
  assert (Abs : guided_absorbs rho symbolic_identity).
  { intros x. reflexivity. }
  destruct (hm_cover_fixed_law_encoded_model h r n level source later stack_names
    old B env c key value hm_binding (Con (Terms.EVar key) (encode_type names result))
    frames rho symbolic_identity slot old_start old_level out new_slot new_start
    base Stack Later Law Back Scope Layout Level SlotLevel NewLevel SlotStart
    NewStart SlotFresh NewFresh FrameBounds Scoped
    (symbolic_identity_canonical_shape (fst slot)) Abs Observed OldWF Linear)
    as (witness & hb & model & xs & Witness & Height & Pred & Head &
      ModelScoped & Same & ModelAbs & Equations & Freeze & Outside & Output & Decode).
  assert (WitnessEqual : witness = encode_type names result).
  { injection Head. auto. }
  subst witness.
  assert (ModelPorts : forall x, In x (env_fv g) ->
    model (names x) = LVar (names x)).
  { intros x X. destruct (Ports x X) as [Old [_ [Rho _]]].
    rewrite (Same (names x) Old). exact Rho. }
  destruct (Relative model ModelScoped Equations ModelPorts) as [delta [_ Factor]].
  eapply hm_decl_encoded_model_gen_instance
    with (pi := pi) (model := model) (slot := slot) (bound := factor_bound)
      (delta := delta) (base := base) (xs := xs); eauto.
  intros x X. destruct (Ports x X) as [_ [Bound [_ Pi]]].
  split; [exact Bound|]. split; [exact Pi|now apply ModelPorts].
Qed.
