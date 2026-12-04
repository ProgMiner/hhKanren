From Stdlib Require Import List Arith Lia.
Require Import Terms Pure.PureFormulas Unification.Unification HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsObservation HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsLinear HM.Constraints.HMConstraintsWitness
  HM.Cover.HMCoverLayoutLift HM.Cover.HMCoverWitness HM.Cover.HMCoverOpening
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeSubstitution HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.HMDeclarativeContextPoly
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  HM.Declarative.Completeness.HMDeclarativeCompletenessCertificate
  tests.HMDeclarativeRankedConstraints tests.HMDeclarativeLiteralDecode
  HM.Declarative.Completeness.HMDeclarativeCompletenessCommon
  Rule.Reduction.Ranked.RuleReductionRankedUniform Rule.Derived.RuleDerivedTelescope
  Rule.Derived.RuleDerivedWitnesses.
Require Rule.Preparation.RulePreparationSymbolicGeneralization Rule.RuleFormulas
  Rule.Preparation.RulePreparationDerive.
Import ListNotations.
Module SG := RulePreparationSymbolicGeneralization.
Module RF := RuleFormulas.
Module RD := RulePreparationDerive.

(** * Ранговый сертификат для буквального кодирования типов *)

(** Представленный контекст является лексическим стеком с теми же
    eigen-ключами; все его кадры — факты, а не сохранённые законы. *)
Lemma hm_decl_represented_lexical_stack : forall names g keys local,
  hm_decl_context_representation names g keys local ->
  hm_lexical_stack keys (marked_translate_context local).
Proof.
  intros names g. induction g as [|s rest IH]; intros keys local Rep.
  - destruct Rep as [_ [Length Context]]. destruct keys; [|discriminate].
    subst local. constructor.
  - destruct keys as [|key keys]; [destruct Rep as [_ [Length _]]; discriminate|].
    destruct Rep as [Unique [Length Context]].
    inversion Unique as [|? ? Fresh UniqueTail]; subst.
    simpl. apply hm_lexical_push.
    + apply IH. unfold hm_decl_context_representation. simpl.
      repeat split; auto.
    + exact Fresh.
    + left. apply hm_layout_linear_is_fact.
      apply hm_decl_represented_frame_linear.
Qed.

(** Фактный стек представленных схем наблюдается относительно тождественной
    модели. Совпадение окружений проверяется поточечно; равенство функций
    и предположение о сортировке произвольных свидетелей не нужны. *)
Lemma hm_decl_represented_observed_identity : forall names g keys,
  NoDup keys -> length g = length keys ->
  hm_observed_stack (fun x => LVar x) keys
    (map (fun p => hm_cfact (snd p) (marked_translate_closure
      (hm_decl_scheme_frame names (snd p) (fst p)))) (combine g keys))
    (map (fun p => marked_translate_closure
      (hm_decl_scheme_frame names (snd p) (fst p))) (combine g keys)).
Proof.
  intros names g. induction g as [|s rest IH]; intros [|key keys] Unique Length;
    simpl in *; try discriminate.
  - constructor.
  - inversion Unique as [|? ? Fresh UniqueTail]; subst.
    set (c := marked_translate_closure (hm_decl_scheme_frame names key s)).
    assert (Fact : hm_lexical_fact_tree key (marked_env c) (marked_body c)).
    { apply hm_layout_linear_is_fact. unfold c.
      apply hm_decl_represented_frame_linear. }
    destruct c as [B d env]. simpl in Fact |- *.
    pose proof (hm_observed_stack_fact (fun x => LVar x) keys
      (map (fun p => hm_cfact (snd p) (marked_translate_closure
        (hm_decl_scheme_frame names (snd p) (fst p)))) (combine rest keys))
      (map (fun p => marked_translate_closure
        (hm_decl_scheme_frame names (snd p) (fst p))) (combine rest keys))
      key B d env env (IH keys UniqueTail ltac:(lia)) Fresh Fact
      ltac:(intros b _; unfold solution_environment; symmetry;
        apply subst_logical_identity))
      as Observed.
    rewrite (hm_cover_fact_solution_identity B d env key Fact) in Observed.
    exact Observed.
Qed.

(** Два инъективных кодирования одного и того же представленного контекста
    совпадают на свободных именах Γ. Доказательство сравнивает конечные
    списки поддержки, не сравнивая сами функции кодирования. *)
Lemma hm_decl_same_context_free_names : forall names extended g keys local,
  (forall x y, names x = names y -> x = y) ->
  (forall x y, extended x = extended y -> x = y) ->
  hm_decl_context_representation names g keys local ->
  hm_decl_context_representation extended g keys local ->
  forall x, In x (env_fv g) -> names x = extended x.
Proof.
  intros names extended g keys local Inject ExtInject Rep ExtRep.
  assert (MapSupport : forall (f : nat -> variable) xs,
    flat_map (fun x => term_logical_support (LVar (f x) : runtime_term)) xs =
      map f xs).
  { intros f xs. induction xs; simpl; auto. }
  pose proof (hm_decl_context_support_images names (fun x => LVar x)
    g keys local Inject Rep) as Left.
  pose proof (hm_decl_context_support_images extended (fun x => LVar x)
    g keys local ExtInject ExtRep) as Right.
  rewrite !MapSupport in Left, Right.
  assert (Equal : map names (env_fv g) = map extended (env_fv g)) by congruence.
  clear Left Right MapSupport.
  generalize (env_fv g) Equal. clear Equal g Rep ExtRep Inject ExtInject.
  intros xs. induction xs as [|a rest IH]; intros Equal x X; simpl in *;
    [contradiction|].
  injection Equal as Head Tail. destruct X as [<-|X]; [exact Head|].
  now apply IH.
Qed.

(** При двух представлениях одного контекста символические фактные кадры
    совпадают буквально: их ключи берутся из одного списка, а замыкания —
    из одного помеченного контекста. *)
Lemma hm_decl_represented_frames_same : forall names extended g keys local,
  hm_decl_context_representation names g keys local ->
  hm_decl_context_representation extended g keys local ->
  map (fun p => hm_cfact (snd p) (marked_translate_closure
    (hm_decl_scheme_frame names (snd p) (fst p)))) (combine g keys) =
  map (fun p => hm_cfact (snd p) (marked_translate_closure
    (hm_decl_scheme_frame extended (snd p) (fst p)))) (combine g keys).
Proof.
  intros names extended g keys local Rep ExtRep.
  pose proof (hm_decl_represented_stack_context names g keys local Rep) as L.
  pose proof (hm_decl_represented_stack_context extended g keys local ExtRep) as R.
  assert (Closures :
    map (fun p => marked_translate_closure
      (hm_decl_scheme_frame names (snd p) (fst p))) (combine g keys) =
    map (fun p => marked_translate_closure
      (hm_decl_scheme_frame extended (snd p) (fst p))) (combine g keys))
    by congruence.
  clear L R Rep ExtRep local.
  revert keys Closures. induction g as [|s rest IH]; intros [|key keys] Equal;
    simpl in *; try reflexivity.
  assert (Head : marked_translate_closure (hm_decl_scheme_frame names key s) =
    marked_translate_closure (hm_decl_scheme_frame extended key s)).
  { pose proof (f_equal
      (fun xs => hd (marked_translate_closure (hm_decl_scheme_frame names key s)) xs)
      Equal) as E. exact E. }
  assert (Tail :
    map (fun p => marked_translate_closure
      (hm_decl_scheme_frame names (snd p) (fst p))) (combine rest keys) =
    map (fun p => marked_translate_closure
      (hm_decl_scheme_frame extended (snd p) (fst p))) (combine rest keys)).
  { exact (f_equal (@tl _) Equal). }
  f_equal; [now rewrite Head|now apply IH].
Qed.

(** Тождественная подстановка сохраняет помеченные цели и клаузы
    структурно, включая кванторы и правила. *)
Lemma hm_decl_marked_identity_formulas :
  (forall B (goal : marked_goal B),
    marked_solution_goal (fun x => LVar x) goal = goal) /\
  (forall B (clause : marked_clause B),
    marked_solution_clause (fun x => LVar x) clause = clause).
Proof.
  apply marked_formula_ind; simpl; intros;
    rewrite ?hm_cover_solution_term_identity; congruence.
Qed.

(** Тождественная подстановка контекста сохраняет каждое замыкание
    поточечно. Среды функций не сравниваются на равенство. *)
Lemma hm_decl_marked_identity_context : forall ctx,
  marked_context_pointwise ctx (marked_solution_context (fun x => LVar x) ctx).
Proof.
  intros ctx. unfold marked_context_pointwise, marked_solution_context.
  assert (Same : forall c,
    marked_closure_pointwise c (marked_solution_closure (fun x => LVar x) c)).
  { intros [B clause env]. unfold marked_solution_closure. simpl.
    rewrite (proj2 hm_decl_marked_identity_formulas B clause).
    constructor. intros x. unfold solution_environment. symmetry.
    apply subst_logical_identity. }
  split.
  - intros c C. exists (marked_solution_closure (fun x => LVar x) c).
    split; [now apply in_map|apply Same].
  - intros c C. apply in_map_iff in C as [d [<- D]].
    exists d. split; [exact D|apply Same].
Qed.

(** Общий префикс не нарушает поточечного соответствия контекстов. *)
Lemma hm_decl_context_pointwise_prefix : forall prefix left right,
  marked_context_pointwise left right ->
  marked_context_pointwise (prefix ++ left) (prefix ++ right).
Proof.
  intros prefix left right Tail.
  apply marked_context_pointwise_app; [apply marked_context_pointwise_refl|].
  exact Tail.
Qed.

(** Общая сортированная модель и единое кодирование всех её слотов
    строятся из фактического вывода. Образы свободных имён Γ при [rho]
    могут быть произвольными составными типами; они сохраняются буквально.
    Выходной образ также декодируется тем же кодированием.

    Это ещё не декларативный вывод: для [let] нужно объединить конечные
    запросы к одному RHS в одну типизируемую схему. *)
Theorem hm_decl_ranked_finite_type_certificate :
  forall names g keys ctx target source h r proof_bound level rho stack_names
    frames local e start out,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  scoped_instance rho ->
  hm_observed_stack rho stack_names frames local ->
  hm_lexical_stack stack_names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  ids_below start (encode_type names target) ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  (forall x, In x (env_fv g) ->
    fst (names x) < start /\ hm_type_code (fun _ => False) (rho (names x))) ->
  hm_type_code (fun _ => False)
    (Terms.subst_logical rho (encode_type names target)) ->
  ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names stack_names)
        (Terms.subst_logical rho (encode_type names target)))) ->
  hm_layout_expr frames e (encode_type names target) start level out ->
  exists pi extended output,
    scoped_instance pi /\ equations_model pi (hm_layout_work out) /\
    (forall x, hm_type_code (fun _ => False) (pi x)) /\
    (forall x, In x (env_fv g) -> pi (names x) = rho (names x)) /\
    SG.symbolic_context_support pi ctx = SG.symbolic_context_support rho ctx /\
    Terms.subst_logical pi (encode_type names target) =
      Terms.subst_logical rho (encode_type names target) /\
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended target = encode_type names target /\
    encode_type extended output =
      Terms.subst_logical rho (encode_type names target) /\
    (forall x, In x (hm_layout_slots out) ->
      exists t, encode_type extended t = pi x).
Proof.
  intros names g keys ctx target source h r proof_bound level rho stack_names
    frames local e start out Inject Rep Scoped Observed Lexical Linear Frames
    Ground TargetBound FrameBound Env OutputSorted Derivation Layout.
  set (observations :=
    encode_type names target :: map (fun x => LVar (names x)) (env_fv g)).
  assert (ObsBound : Forall (ids_below start) observations).
  { unfold observations. constructor; [exact TargetBound|].
    apply Forall_forall. intros t Member.
    apply in_map_iff in Member as [x [<- X]].
    unfold ids_below. simpl. intros i [Equal|[]]. subst i. exact (proj1 (Env x X)). }
  assert (ObsSorted : Forall (hm_type_code (fun _ => False)) observations).
  { unfold observations. constructor; [apply encode_type_sorted|].
    apply Forall_forall. intros t Member.
    apply in_map_iff in Member as [x [<- _]]. constructor. }
  assert (ObsImages : Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.subst_logical rho t)) observations).
  { unfold observations. constructor; [exact OutputSorted|].
    apply Forall_forall. intros t Member.
    apply in_map_iff in Member as [x [<- X]]. simpl. exact (proj2 (Env x X)). }
  destruct (hm_decl_observed_ranked_sorted_model source h r proof_bound level rho
    stack_names frames local e (encode_type names target) start out observations
    Scoped Observed Lexical Linear Frames Ground TargetBound FrameBound Derivation
    Layout (encode_type_sorted _ names target) ObsBound ObsSorted ObsImages)
    as [pi [PiScoped [PiSorted [PiEquations Preserve]]]].
  assert (PiModel : equations_model pi (hm_layout_work out)).
  { unfold equations_model in *. inversion PiEquations; assumption. }
  assert (EnvSame : forall x, In x (env_fv g) ->
    pi (names x) = rho (names x)).
  { intros x X. specialize (Preserve (LVar (names x))).
    assert (Member : In (LVar (names x)) observations).
    { unfold observations. right. apply in_map_iff. exists x. auto. }
    specialize (Preserve Member). exact Preserve. }
  assert (OutputSame : Terms.subst_logical pi (encode_type names target) =
    Terms.subst_logical rho (encode_type names target)).
  { apply Preserve. unfold observations. now left. }
  set (types := Terms.subst_logical rho (encode_type names target) ::
    map pi (hm_layout_slots out)).
  assert (AllSorted : Forall (hm_type_code (fun _ => False)) types).
  { unfold types. constructor; [exact OutputSorted|].
    apply Forall_forall. intros t Member.
    apply in_map_iff in Member as [x [<- _]]. apply PiSorted. }
  destruct (hm_decl_reindex_finite_types names g keys ctx target types
    Inject Rep AllSorted)
    as [extended [ExtInject [ExtRep [Target [Decode _]]]]].
  destruct (Decode (Terms.subst_logical rho (encode_type names target)))
    as [output Output].
  { unfold types. now left. }
  exists pi, extended, output.
  split; [exact PiScoped|]. split; [exact PiModel|].
  split; [exact PiSorted|]. split; [exact EnvSame|].
  split.
  - exact (hm_decl_context_ports_preserve_support names g keys ctx rho pi
      Inject Rep EnvSame).
  - split; [exact OutputSame|].
    split; [exact ExtInject|]. split; [exact ExtRep|].
    split; [exact Target|]. split; [exact Output|].
    intros x X. apply Decode. unfold types. right. now apply in_map.
Qed.

(** Достаточное условие корректности фактного кадра через фактическое
    раскрытие его телескопа. Назначение [opened] может зависеть от запуска;
    оно фиксирует только свободные имена схемы и не ограничивает
    неиспользуемые образы. Само построение [opened] из представленного
    закрытого кадра доказывается отдельно. *)
Lemma hm_decl_cert_fact_ready_from_opening :
  forall names pi key c s,
  (forall x y, names x = names y -> x = y) ->
  (forall start level stop slots typ,
    hm_layout_fact (marked_body c) (marked_env c) key start level =
      Some (stop, slots, typ) ->
    exists opened,
      (forall x, In x (scheme_fv s) -> opened (names x) = LVar (names x)) /\
      Terms.subst_logical opened (encode_type names (scheme_body s)) =
        Terms.subst_logical pi typ) ->
   hm_decl_cert_fact_ready (encode_type names) pi key c s.
Proof.
  intros names pi key c s Inject Opening start level stop slots typ t Run Code.
  destruct (Opening start level stop slots typ Run) as [opened [Fixed Equal]].
  eapply hm_decl_factor_encoded_scheme_instance; [exact Inject| |exact Fixed].
  now rewrite Equal, <- Code.
Qed.

(** Представленный полиморфный кадр корректен для общей модели, которая
    фиксирует свободные имена его схемы. Результаты кванторов могут быть
    любыми FOHH-термами; сорт и декодирование нужны только окончательному
    наблюдаемому типу, как в [hm_decl_factor_encoded_scheme_instance]. *)
Theorem hm_decl_represented_fact_ready : forall names pi key s,
  (forall x y, names x = names y -> x = y) ->
  (forall x, In x (scheme_fv s) -> pi (names x) = LVar (names x)) ->
   hm_decl_cert_fact_ready (encode_type names) pi key
    (marked_translate_closure (hm_decl_scheme_frame names key s)) s.
Proof.
  intros names pi key s Inject Fixed.
  apply hm_decl_cert_fact_ready_from_opening; [exact Inject|].
  intros start level stop slots typ Run.
  destruct (hm_decl_represented_fact_symbolic_open names key s start level
    stop slots typ Inject Run) as [opened [OpenFixed Equal]].
  exists (fun x => Terms.subst_logical pi (opened x)). split.
  - intros x X. rewrite (OpenFixed x X). simpl. now apply Fixed.
  - rewrite <- subst_logical_compose, Equal. reflexivity.
Qed.

(** Код монотипов с логическими листьями удовлетворяет контракту свёртки. *)
Lemma hm_decl_cert_logical_code : forall names,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_cert_type_code (encode_type names).
Proof.
  intros names Inject. constructor; try reflexivity.
  now apply encode_type_injective.
Qed.
