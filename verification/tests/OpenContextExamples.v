From Stdlib Require Import List Lia Sorting.Permutation.
From Stdlib Require Arith.Cantor.
Import ListNotations.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.Preparation.RulePreparationDerive
  Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Search.RuleSearch Rule.Search.RuleSearchRepresentedSemantic
  Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  tests.RuleReductionCertificateFinite
  tests.RuleReductionCertificateConstructors
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  HM.Program.HMProgram HM.Lexical.HMLexical
   HM.Positions.HMPositionsRawContext HM.Positions.HMPositionsSaved
  HM.Positions.HMPositionsRuleLiteral HM.Positions.HMPositionsFamily
  HM.Invariant.HMInvariantTargetNames HM.Cover.HMCover
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.Soundness.HMDeclarativeSoundness
  HM.Declarative.HMDeclarativeKripke
  HM.Declarative.HMDeclarativeEquivalence
  tests.HMDeclarativeOpenSpecializations.

Module RS := RuleSearch.
Require Import
  tests.HMDeclarativeCanonicalContext
  tests.HMDeclarativeEmptyContext
  tests.HMDeclarativeNormalAnswer.
Require Import HM.Lexical.HMLexicalSuppliedFrames.
Require Import Substitution.SubstitutionCanonical.

(** * Запросы с предоставленными лексическими схемами *)

(** Имена переменных типа кодируются на нулевом уровне. *)
Local Definition sample_names (x : nat) : variable := (x, 0).

(** Один образ [rho] используется и выходным типом, и локальным кадром. *)
Local Definition sample_rho (x : variable) : runtime_term :=
  match x with
  | (0, 0) => tint
  | (1, 0) => hm_names [(3, 0)]
  | (2, 0) => hvar hzero
  | _ => LVar x
  end.

(** Все три аргумента — логические переменные. Предоставленный локальный
    кадр имеет открытый тип; та же подстановка присваивает [int] ему и
    выходному аргументу. Сам список ключей схемы не создаёт. *)
Example hm_open_context_shared_instance :
  let local := [hm_decl_scheme_frame sample_names (3, 0)
    (mono (TVar 0))] in
  open_solution_valid
    (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment
    (RuleTranslation.translate_goal
      (typeof (LVar (2, 0)) (LVar (1, 0)) (LVar (0, 0)))) sample_rho.
Proof.
  cbv zeta.
  set (frame := hm_decl_scheme_frame sample_names (3, 0) (mono (TVar 0))).
  assert (Rep : hm_open_context_representation sample_rho (LVar (1, 0))
      [frame] [mono TInt] [(3, 0)]).
  { split; [reflexivity|].
    exists [hm_decl_scheme_frame Cantor.of_nat (3, 0) (mono TInt)].
    split.
    - apply hm_decl_context_representation_cons.
      + apply hm_decl_context_representation_nil.
      + intros [].
    - change (marked_context_pointwise
        [marked_solution_closure sample_rho (marked_translate_closure frame)]
        [marked_translate_closure
          (hm_open_context_scheme_frame (3, 0) (mono TInt))]).
      apply hm_decl_context_pointwise_cons; [|apply marked_context_pointwise_refl].
      unfold frame, hm_open_context_scheme_frame, hm_decl_scheme_frame,
        marked_translate_closure, marked_solution_closure.
      constructor. intros []. }
  apply (proj2 (hm_open_context_kripke_equivalence [frame]
    (LVar (1, 0)) (LVar (2, 0)) (LVar (0, 0)) sample_rho
    [mono TInt] TInt [(3, 0)] Rep eq_refl)).
  exists (HMDeclarativeSyntax.EVar 0). split; [reflexivity|].
  eapply HT_Var with (s := mono TInt); [reflexivity|].
  apply instance_mono. reflexivity.
Qed.

(** Предоставленная схема [∀a. a] не становится мономорфной, хотя
    подстановка того же запроса присваивает [int] логическому имени,
    которым обозначен её квантор до закрытия. Решение для исходной
    дыры выражения — [var 0], а не целочисленная константа. *)
Example hm_open_context_polymorphic_variable_inhabits_int :
  let s := Gen [] (TVar 0) in
  let local := hm_open_context_canonical [s] [(3, 0)] in
  open_solution_valid (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment
    (RuleTranslation.translate_goal
      (typeof (LVar (2, 0)) (LVar (1, 0)) tint))
    sample_rho /\
  Terms.subst_logical sample_rho (LVar (2, 0)) =
    encode_expr (HMDeclarativeSyntax.EVar 0).
Proof.
  cbv zeta.
  set (s := Gen [] (TVar 0)).
  set (local := hm_open_context_canonical [s] [(3, 0)]).
  assert (Rep : hm_open_context_representation sample_rho (LVar (1, 0))
      local [s] [(3, 0)]).
  { apply hm_open_context_provided_representation.
    - constructor; [intros []|constructor].
    - reflexivity.
    - reflexivity.
    - simpl. tauto. }
  split; [|reflexivity].
  apply (proj2 (hm_open_context_kripke_equivalence local (LVar (1, 0))
    (LVar (2, 0)) tint sample_rho [s] TInt [(3, 0)] Rep eq_refl)).
  exists (HMDeclarativeSyntax.EVar 0). split; [reflexivity|].
  eapply HT_Var with (s := s); [reflexivity|].
  exists [(0, TInt)]. reflexivity.
Qed.

(** В пустом частном случае тот же экземпляр [var 0] не типизируется.
    Идентификатор дыры и её подстановка сами не предоставляют схему. *)
Example hm_open_context_polymorphic_variable_requires_frame :
  ~ open_solution_valid (RuleTranslationContext.translate_context hm_context)
      closed_environment
      (RuleTranslation.translate_goal (hm_query (LVar (2, 0)) tint))
      sample_rho.
Proof.
  intro Valid.
  assert (Rep : hm_open_context_representation sample_rho hnil
      [] [] []).
  { split; [reflexivity|]. exists []. split.
    - apply hm_decl_context_representation_nil.
    - apply marked_context_pointwise_refl. }
  apply (proj1 (hm_open_context_kripke_equivalence [] hnil (LVar (2, 0))
    tint sample_rho [] TInt [] Rep eq_refl)) in Valid.
  destruct Valid as [E [Expr Typed]].
  change (encode_expr (HMDeclarativeSyntax.EVar 0) = encode_expr E) in Expr.
  apply encode_expr_injective in Expr. subst E.
  inversion Typed; subst. discriminate.
Qed.

(** Образ дыры выражения дважды обращается к одной предоставленной [id]:
    первая аппликация берёт экземпляр [int → int], вторая — [bool → bool].
    В корне нет ни встроенной [id], ни [let], порождающего её схему. *)
Example hm_open_context_polymorphic_id_two_instances :
  let v := HMDeclarativeSyntax.EVar 0 in
  let E := EPair (EApp v EInt) (EApp v EBool) in
  let s := Gen [] (TArrow (TVar 0) (TVar 0)) in
  let local := hm_open_context_canonical [s] [(3, 0)] in
  let rho := fun _ : variable => encode_expr E in
  open_solution_valid (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment
    (RuleTranslation.translate_goal
      (typeof (LVar (2, 0)) (hm_names [(3, 0)]) (tpair tint tbool))) rho.
Proof.
  cbv zeta.
  set (v := HMDeclarativeSyntax.EVar 0).
  set (E := EPair (EApp v EInt) (EApp v EBool)).
  set (s := Gen [] (TArrow (TVar 0) (TVar 0))).
  set (local := hm_open_context_canonical [s] [(3, 0)]).
  set (rho := fun _ : variable => encode_expr E).
  assert (Rep : hm_open_context_representation rho (hm_names [(3, 0)])
      local [s] [(3, 0)]).
  { apply hm_open_context_provided_representation.
    - constructor; [intros []|constructor].
    - reflexivity.
    - reflexivity.
    - simpl. tauto. }
  apply (proj2 (hm_open_context_kripke_equivalence local (hm_names [(3, 0)])
    (LVar (2, 0)) (tpair tint tbool) rho [s] (TPair TInt TBool)
    [(3, 0)] Rep eq_refl)).
  exists E. split; [reflexivity|]. unfold E.
  apply HT_Pair.
  - eapply HT_App with (a := TInt); [|constructor].
    eapply HT_Var with (s := s); [reflexivity|].
    exists [(0, TInt)]. reflexivity.
  - eapply HT_App with (a := TBool); [|constructor].
    eapply HT_Var with (s := s); [reflexivity|].
    exists [(0, TBool)]. reflexivity.
Qed.

(** ** Фактическая выдача переменной с предоставленным типом [∀a. a] *)

(** Один кадр исходного окружения, не построенный поиском. *)
Local Definition sample_poly_frame :=
  hm_open_context_scheme_frame (3, 0) (Gen [] (TVar 0)).

(** Контекст оставляет все девять клауз без изменений. *)
Local Definition sample_poly_context := sample_poly_frame :: hm_context.

(** Следующий идентификатор расположен за дырой и предоставленным ключом. *)
Local Definition sample_start_state :=
  {| store := StoreImpl.empty; next_id := 4 |}.

(** Корневой лист: выражение — логическая дыра, окружение — отдельный
    вход, а тип запроса — [int]. *)
Local Definition sample_inhabitation_leaf :=
  RS.RLeaf sample_poly_context closed_environment 0
    (typeof (LVar (2, 0)) (hm_names [(3, 0)]) tint) sample_start_state.

(** Локальные вычисления для конечного сертификата: чтение конкретного
    хранилища, разыменование, понижение, унификация и нормализация.
    Тактики собирают выводы исходных отношений, не моделируют новый поиск. *)
Local Ltac sample_lookup :=
  cbn [store put snd fst fresh next_id sample_start_state];
  first [apply StoreImpl.lookup_set_eq |
    rewrite StoreImpl.lookup_set_neq by discriminate; sample_lookup |
    apply StoreImpl.lookup_empty].

Local Ltac sample_walk :=
  first [apply Walk_free; sample_lookup
  | eapply Walk_bound; [sample_lookup|sample_walk]
  | apply Walk_eigen | apply Walk_constant | apply Walk_pair].

Local Ltac sample_lower :=
  eapply Lower_walk; [sample_walk|];
  lazymatch goal with
  | |- lower_head _ (LVar _) _ _ =>
    apply Lower_variable; [discriminate|simpl; lia]
  | |- lower_head _ (Terms.EVar _) _ _ => apply Lower_eigen; simpl; lia
  | |- lower_head _ (Cst _) _ _ => apply Lower_constant
  | |- lower_head _ (Con _ _) _ _ =>
    eapply Lower_pair_success; [sample_lower|sample_lower]
  end.

Local Ltac sample_unify_work :=
  first [apply Unify_done|
    eapply Unify_walk; [sample_walk|sample_walk|];
    first [apply Unify_equal | eapply Unify_pair; [discriminate|]
    | eapply Unify_left_success; [discriminate|sample_lower|]
    | eapply Unify_right_success; [exact I|sample_lower|]];
    sample_unify_work].

Local Ltac sample_store_members H :=
  cbn [sample_start_state store put fresh fst snd next_id] in H;
  lazymatch type of H with
  | StoreImpl.lookup ?x (StoreImpl.set ?y ?u ?s) = Some ?t =>
    let Eq := fresh "Eq" in
    destruct (variable_eq_dec x y) as [Eq|Eq];
    [ subst x; rewrite StoreImpl.lookup_set_eq in H; injection H as <- |
      rewrite StoreImpl.lookup_set_neq in H by exact Eq;
      sample_store_members H ]
  | StoreImpl.lookup ?x StoreImpl.empty = Some ?t =>
    rewrite StoreImpl.lookup_empty in H; discriminate
  end.

Local Ltac sample_normal :=
  first [eapply Normal_pair; [sample_walk|sample_normal|sample_normal] |
    eapply Normal_constant; sample_walk | eapply Normal_eigen; sample_walk |
    eapply Normal_variable; sample_walk].

Local Ltac sample_normalizes :=
  unfold store_normalizes; let H := fresh "L" in
  intros ? ? H; sample_store_members H; eexists; sample_normal.

Local Ltac sample_unify :=
  cbv beta iota zeta fix delta [Terms.apply_bound_env extend_environment args3
    hvar hzero hcons hnil tint hm_names v0 v1 v2 v3 binding_fact fresh fst snd
    sample_start_state next_id close_many close_body closeCen closeTerm
    lift_runtime encode_type sample_names Gen gen_vars hm_type_fold env_fv];
  split; [apply store_normalizes_normal_work; sample_normalizes|
    sample_unify_work].

(** Локальные проверки границ в конкретных состояниях этой ветви. *)
Local Ltac sample_runtime_wf :=
  unfold runtime_term_wf, ids_below; simpl; split;
  [ intros ? H; repeat destruct H as [H|H]; try contradiction; subst; lia
  | intuition lia ].

Local Ltac sample_state_wf :=
  unfold state_wf, fresh_state, store_below, scoped_store;
  split;
  [ intros ? ? H; sample_store_members H;
    try (split; [simpl; lia|unfold ids_below; simpl; intros ? ?; intuition lia])
  | split; [sample_normalizes|
      intros ? ? H; sample_store_members H; simpl; intuition lia] ].

Local Ltac sample_leaf_wf :=
  unfold RS.leaf_wf;
  split; [sample_state_wf|];
  split;
  [ unfold sample_poly_context; constructor;
    [ split; [intros []|unfold sample_poly_frame, hm_open_context_scheme_frame;
          simpl; intuition lia]
    | apply hm_raw_program_wf ]
  | split;
    [ unfold environment_wf; intros b;
      repeat lazymatch type of b with option _ => destruct b as [b|] end;
      try destruct b; sample_runtime_wf
    | unfold typeof, lookup, binding, args3; simpl; intuition lia ] ].

(** Сертификат выбирает [type_var], затем [lookup_zero] и факт схемы.
    При раскрытии квантора схемы унификация получает именно [int]. *)
Local Lemma sample_inhabitation_certificate :
  exists out, finite_certificate sample_inhabitation_leaf out /\
    forall N : store_normalizes (store out),
      normal_substitution (store out) N (2, 0) =
        encode_expr (HMDeclarativeSyntax.EVar 0).
Proof.
  eexists. split.
  - unfold sample_inhabitation_leaf, typeof.
    eapply certificate_atom_member with (c := {| closure_binders := Empty_set;
      closure_env := closed_environment; closure_clause := type_var |}).
    + sample_leaf_wf.
    + unfold sample_poly_context, hm_context, hm_program. simpl. tauto.
    + cbn [closure_binders closure_clause closure_env type_var].
      do 3 apply certificate_back_forall.
      eapply certificate_back_rule.
      * sample_unify.
      * apply certificate_exists.
        eapply certificate_and.
        -- sample_leaf_wf.
        -- unfold lookup. eapply certificate_atom_member with
             (c := {| closure_binders := Empty_set;
               closure_env := closed_environment;
               closure_clause := lookup_zero |}).
           ++ sample_leaf_wf.
           ++ unfold sample_poly_context, hm_context, hm_program. simpl. tauto.
           ++ cbn [closure_binders closure_clause closure_env lookup_zero].
              do 2 apply certificate_back_forall.
              eapply Cert_back_answer, RS.Step_back_atom_success;
                [reflexivity|sample_unify].
        -- unfold binding.
           eapply certificate_atom_member with (c := sample_poly_frame).
           ++ sample_leaf_wf.
           ++ unfold sample_poly_context. now left.
            ++ cbn [sample_poly_frame hm_open_context_scheme_frame
                 sigma_subst_clause hm_decl_scheme_frame closure_binders
                 closure_clause closure_env Gen gen_vars hm_type_fold env_fv
                 filter nodup sample_names map close_many].
              apply certificate_back_forall.
              eapply Cert_back_answer, RS.Step_back_atom_success;
                [reflexivity|sample_unify].
  - intros N. unfold normal_substitution.
    apply (proj1 (normal_iff_normal_form _ _ _ _)).
    unfold hm_expr_fold, hm_index, hvar, hzero.
    sample_normal.
Qed.

(** Ответ действительно находится в потоке исполнения исходного листа.
    Нормальная форма дыры — код [var 0]. Типизацию именно этого выражения
    выводит теорема корректности отдельного ответа. *)
Example hm_open_context_polymorphic_variable_search :
  exists out tr (N : store_normalizes (store out)),
    RS.executes (RS.RRunning sample_inhabitation_leaf) tr /\
    in_stream (RS.RAnswer out) tr /\
    Terms.subst_logical (normal_substitution (store out) N) (LVar (2, 0)) =
      encode_expr (HMDeclarativeSyntax.EVar 0) /\
    hm_has_type [Gen [] (TVar 0)] (HMDeclarativeSyntax.EVar 0) TInt.
Proof.
  destruct sample_inhabitation_certificate as [out [Cert Normal]].
  assert (Root : RS.leaf_wf sample_poly_context closed_environment 0
    (typeof (LVar (2, 0)) (hm_names [(3, 0)]) tint) sample_start_state)
    by sample_leaf_wf.
  destruct (finite_certificate_structural_answer sample_inhabitation_leaf
    out 4 ltac:(split; [exact Root|constructor]) Cert)
    as [tr [Run Found]].
  destruct (represented_answer_state_wf _ _ _ _ _ _ _ _ Root Run Found)
    as [_ [N _]].
  exists out, tr, N. repeat split; try assumption; try exact (Normal N).
  set (rho := normal_substitution (store out) N).
  assert (Rep : hm_open_context_representation rho (hm_names [(3, 0)])
      [sample_poly_frame] [Gen [] (TVar 0)] [(3, 0)]).
  { apply hm_open_context_provided_representation.
    - constructor; [intros []|constructor].
    - reflexivity.
    - reflexivity.
    - simpl. tauto. }
  destruct (hm_open_context_normal_answer_declarative [sample_poly_frame]
    (hm_names [(3, 0)]) (LVar (2, 0)) tint [Gen [] (TVar 0)] TInt
    [(3, 0)] 0 sample_start_state out tr N
    Rep eq_refl Root Run Found) as [E [Expr Typing]].
  change (rho (2, 0) = encode_expr E) in Expr.
  unfold rho in Expr. rewrite (Normal N) in Expr.
  apply encode_expr_injective in Expr. now subst E.
Qed.

Print Assumptions hm_open_context_shared_instance.
Print Assumptions hm_open_context_polymorphic_variable_inhabits_int.
Print Assumptions hm_open_context_polymorphic_variable_requires_frame.
Print Assumptions hm_open_context_polymorphic_id_two_instances.
Print Assumptions hm_open_context_polymorphic_variable_search.

(** Локальная [id] предоставлена, а два вложенных [let] используют её
    схему. Во внешнем вызове выражение, список ключей и тип — независимые
    незаполненные логические переменные пустого хранилища. *)
Example hm_open_context_free_env_let_every_trace :
  let v := HMDeclarativeSyntax.EVar 0 in
  let E := ELet (ELet v v) (EPair (EApp v EInt) (EApp v EBool)) in
  let scheme := Gen [] (TArrow (TVar 0) (TVar 0)) in
  let gamma := [scheme] in
  let keys := [(3, 0)] in
  let local := hm_open_context_canonical gamma keys in
  let rho := fun x : variable =>
    match x with
    | (0, 0) => tpair tint tbool
    | (1, 0) => hm_names keys
    | (2, 0) => encode_expr E
    | _ => LVar x
    end in
  let q := typeof (LVar (2, 0)) (LVar (1, 0)) (LVar (0, 0)) in
  let root := RS.RRunning
    (RS.RLeaf (local ++ hm_context) closed_environment 0 q sample_start_state) in
  (exists tr, RS.executes root tr) /\
  (forall tr, RS.executes root tr -> exists out,
    in_stream (RS.RAnswer out) tr /\
    represents_below (next_id sample_start_state) rho out).
Proof.
  intros v E scheme gamma keys local rho q root.
  assert (Unique : NoDup keys).
  { constructor; [intros []|constructor]. }
  assert (Rep : hm_open_context_representation rho (LVar (1, 0))
      local gamma keys).
  { apply hm_open_context_provided_representation; try reflexivity.
    - exact Unique.
    - unfold gamma, scheme. simpl. tauto. }
  assert (WF : RS.leaf_wf (local ++ hm_context) closed_environment 0
      q sample_start_state).
  { split; [sample_state_wf|]. split.
    - constructor; [|apply hm_raw_program_wf].
      split; [intros []|].
      vm_compute. repeat split; lia.
    - split; [intros []|].
      cbn [q typeof args3 RS.RF.goal_wf Terms.term_fold sample_start_state].
      repeat split; simpl; lia. }
  assert (Scoped : scoped_instance rho).
  { intros [i l]. destruct i as [|[|[|i]]], l; simpl; repeat split; lia. }
  assert (Model : store_model rho (store sample_start_state)).
  { intros x t Lookup. simpl in Lookup. rewrite StoreImpl.lookup_empty in Lookup.
    discriminate. }
  assert (Typed : hm_has_type gamma E (TPair TInt TBool)).
  { unfold E. eapply HT_Let with (a := TArrow (TVar 0) (TVar 0)).
    - eapply HT_Let with (a := TArrow (TVar 0) (TVar 0)).
      + eapply HT_Var; [reflexivity|]. exists []. reflexivity.
      + eapply HT_Var; [reflexivity|]. exists []. reflexivity.
    - apply HT_Pair.
      + eapply HT_App with (a := TInt); [|constructor].
        eapply HT_Var; [reflexivity|]. exists [(0, TInt)]. reflexivity.
      + eapply HT_App with (a := TBool); [|constructor].
        eapply HT_Var; [reflexivity|]. exists [(0, TBool)]. reflexivity. }
  split.
  - unfold root. eapply RuleSearchScheduling.structural_execution_exists.
    apply RuleSearchInvariants.leaf_structural_initial. exact WF.
  - apply (proj1 (hm_open_context_declarative_iff_answer local
      (LVar (1, 0)) (LVar (2, 0)) (LVar (0, 0)) gamma (TPair TInt TBool)
      keys 0 sample_start_state (proj1 (proj2 (proj1 WF))) rho
       (hm_open_context_canonical_supplied_frames gamma keys Unique eq_refl)
      Rep eq_refl WF Model Scoped)).
    exists E. now split.
Qed.

Print Assumptions hm_open_context_free_env_let_every_trace.

(** Буквальный мономорфный факт с eigen-ключом в голове. *)
Local Definition sample_mono_fact key (typ : runtime_term) : RuleFormulas.closure :=
  {| RuleFormulas.closure_binders := Empty_set;
     RuleFormulas.closure_clause := binding_fact (Terms.EVar key) typ;
     RuleFormulas.closure_env := closed_environment |}.

(** В фактическом контексте сначала стоит [k1 : bool], затем [k2 : int].
    Цель [var 0] при среде [k2; k1] должна выбрать второй факт и получить
    [int]. В исходном пустом хранилище весь аргумент среды свободен. *)
Example hm_open_context_permuted_keys_free_env_every_trace :
  let k1 := (3, 0) in
  let k2 := (2, 0) in
  let local := [sample_mono_fact k1 tbool; sample_mono_fact k2 tint] in
  let rho := fun x : variable =>
    match x with
    | (0, 0) => tint
    | (1, 0) => hm_names [k2; k1]
    | _ => LVar x
    end in
  let e := encode_expr (HMDeclarativeSyntax.EVar 0) in
  let env := LVar (1, 0) in
  let q := typeof e env (LVar (0, 0)) in
  let root := RS.RRunning
    (RS.RLeaf (local ++ hm_context) closed_environment 0 q sample_start_state) in
  (exists tr, RS.executes root tr) /\
  (forall tr, RS.executes root tr -> exists out,
    in_stream (RS.RAnswer out) tr /\
    represents_below (next_id sample_start_state) rho out).
Proof.
  intros k1 k2 local rho e env q root.
  assert (Frames : hm_supplied_frames [k2; k1] local).
  { eapply hm_supplied_frames_permute_keys with (keys := [k1; k2]).
    - apply perm_swap.
    - apply hm_supplied_frames_of_stack.
      do 2 (constructor;
        [|unfold k1, k2; simpl; intuition discriminate
         |split; [reflexivity|eexists; reflexivity]]).
      constructor. }
  assert (Rep : hm_open_context_representation rho env local
      [mono TInt; mono TBool] [k2; k1]).
  { split; [reflexivity|].
    exists [hm_decl_scheme_frame Cantor.of_nat k2 (mono TInt);
      hm_decl_scheme_frame Cantor.of_nat k1 (mono TBool)].
    split.
    - do 2 (apply hm_decl_context_representation_cons;
        [|unfold k1, k2; simpl; intuition discriminate]).
      apply hm_decl_context_representation_nil.
    - cbn [local marked_solution_context marked_translate_context map].
      split; intros c [<-|[<-|[]]]; eexists; split;
        [now right; left|constructor; intros []
        |now left|constructor; intros []
        |now right; left|constructor; intros []
        |now left|constructor; intros []]. }
  assert (WF : RS.leaf_wf (local ++ hm_context) closed_environment 0
      q sample_start_state).
  { split; [sample_state_wf|]. split.
    - do 2 (constructor; [split; [intros []|vm_compute; repeat split; lia]|]).
      apply hm_raw_program_wf.
    - split; [intros []|].
      cbn [q typeof args3 RS.RF.goal_wf Terms.term_fold sample_start_state].
      repeat split; simpl; lia. }
  assert (Scoped : scoped_instance rho).
  { unfold rho. intros [i l]. destruct i as [|[|i]], l;
      simpl; repeat split; lia. }
  assert (Model : store_model rho (store sample_start_state)).
  { intros x t Lookup. simpl in Lookup. rewrite StoreImpl.lookup_empty in Lookup.
    discriminate. }
  split.
  - unfold root. eapply RuleSearchScheduling.structural_execution_exists.
    apply RuleSearchInvariants.leaf_structural_initial. exact WF.
  - apply (proj1 (hm_open_context_declarative_iff_answer local env e
      (LVar (0, 0)) [mono TInt; mono TBool] TInt [k2; k1] 0
      sample_start_state (proj1 (proj2 (proj1 WF))) rho
      Frames Rep eq_refl WF Model Scoped)).
    exists (HMDeclarativeSyntax.EVar 0). split; [reflexivity|].
    eapply HT_Var; [reflexivity|]. apply instance_mono. reflexivity.
Qed.

Print Assumptions hm_open_context_permuted_keys_free_env_every_trace.

(** Окружение буквального [let] перед выделением слота matcher.
    Нулевой идентификатор среды пока свободен; [hint] не читает его. *)
Local Definition unrestricted_query_env :
    environment (hm_cover_let_binders Empty_set) :=
  extend_environment (LVar (2, 1)) (extend_environment (Terms.EVar (1, 1))
    (extend_environment tint (extend_environment (LVar (0, 0))
      (extend_environment hint (extend_environment hint closed_environment))))).

(** Ответ запроса константы фиксирует тип, но не требует заполнить среду. *)
Local Definition unrestricted_query_pi (x : variable) : runtime_term :=
  match x with (2, 1) => tint | _ => LVar x end.

(** Один остаток заполняет только исходную дыру окружения. *)
Local Definition unrestricted_query_delta (x : variable) : runtime_term :=
  match x with (0, 0) => hnil | _ => LVar x end.

(** Родительская цель требует заполненной среды, хотя константная правая
    часть сама по себе на неё не накладывает ограничений. *)
Local Definition unrestricted_query_rho (x : variable) : runtime_term :=
  Terms.subst_logical unrestricted_query_delta (unrestricted_query_pi x).

(** Произвольное ребро [GI_rule_query] может потерять целевое чтение:
    RHS-константа типизируется даже при незаполненной среде. Это пример
    именно для семейства, не контрпример к полноте фактического поиска. *)
Example hm_open_context_unrestricted_query_can_drop_reading :
  let parent := Guided_indexed_goal _ hm_context unrestricted_query_env
    3 1 symbolic_identity unrestricted_query_rho
    (hm_complete_literal_rule Empty_set) in
  let child := Guided_indexed_goal _ hm_context unrestricted_query_env
    4 1 symbolic_identity unrestricted_query_pi
    (@hm_cover_let_query Empty_set) in
  guided_indexed_step parent child /\
  hm_target_origin parent /\ ~ hm_target_origin child.
Proof.
  cbn beta zeta. split.
  - change (hm_complete_literal_rule Empty_set) with
      (RuleFormulas.GRule (@hm_cover_let_query Empty_set) 1
        (@hm_cover_let_premise Empty_set) (@hm_cover_let_binding Empty_set)
        (@hm_cover_let_continuation Empty_set)).
    eapply GI_rule_query with (delta := unrestricted_query_delta)
      (vs := [(3, 1)]) (a' := typeof v5 v3 (LVar (3, 1)))
      (d' := binding_fact v1 (LVar (3, 1)))
      (matching := StoreImpl.set (3, 1) (LVar (2, 1)) StoreImpl.empty)
      (bound := 4).
    + apply symbolic_identity_canonical_shape.
    + vm_compute. now rewrite StoreImpl.lookup_empty.
    + intros [i l]. destruct i as [|[|[|i]]], l as [|[|l]];
        simpl; repeat split; lia.
    + intros [i l]. destruct i, l; simpl; repeat split; lia.
    + intros x. reflexivity.
    + intros x _. reflexivity.
    + set (frame := {| RuleFormulas.closure_binders := Empty_set;
        RuleFormulas.closure_clause := type_int;
        RuleFormulas.closure_env := closed_environment |}).
      eapply U_atom with (c := solution_closure unrestricted_query_pi
        (RuleTranslationContext.translate_closure frame)).
      * apply in_map. apply in_map. unfold frame, hm_context, hm_program.
        simpl. tauto.
      * change (uniform_back 4 1
          (solution_context unrestricted_query_pi
            (RuleTranslationContext.translate_context hm_context))
          Empty_set (solution_environment unrestricted_query_pi
            closed_environment)
          (PureFormulas.DForall
            (PureFormulas.DAtom hm_typeof (args3 hint v0 tint)))
          hm_typeof (args3 hint (LVar (0, 0)) tint)).
        eapply UB_forall with (witness := LVar (0, 0)).
        -- split; [intros i [<-|[]]; simpl; lia|simpl; lia].
        -- apply UB_fact. reflexivity.
  - split.
    + exists [], []. split; [reflexivity|]. split; [constructor|].
      exists (Some (1, 1)). intros theta Same.
      assert (Names : theta (0, 0) = hnil).
      { symmetry. exact (Same (0, 0) ltac:(simpl; lia)). }
      cbn [hm_complete_literal_rule hm_saved_goal].
      exists (1, 1), (Some None), v0.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; cbn [typeof hm_saved_goal hm_saved_target];
        split; [|discriminate| |discriminate]; intros _;
        eexists; eexists;
        cbn [unrestricted_query_env args3 hcons hm_names Terms.apply_bound_env
          extend_environment Terms.subst_logical v0 v1 v2 v3 v4 v5];
        now rewrite Names.
    + intros [names [locals [_ [_ [pending Read]]]]].
      specialize (Read unrestricted_query_pi ltac:(intros x _; reflexivity)).
      cbn [hm_cover_let_query typeof hm_saved_goal hm_saved_target] in Read.
      destruct (proj1 Read eq_refl) as [e [t Eq]].
      cbn [args3 unrestricted_query_env unrestricted_query_pi Terms.apply_bound_env
        extend_environment v0 v3 v5 Terms.subst_logical] in Eq.
      destruct names; discriminate.
Qed.

Print Assumptions hm_open_context_unrestricted_query_can_drop_reading.
