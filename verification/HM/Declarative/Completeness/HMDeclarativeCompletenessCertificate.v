From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.Unification
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsLinear
  HM.Constraints.HMConstraintsWitness HM.Cover.HMCoverLayoutLift
  HM.Cover.HMCoverWitness HM.Cover.HMCoverOpening
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.HMDeclarativeContextPoly
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsContext
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsObserved
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeFinite
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeInstance
  HM.Declarative.Completeness.HMDeclarativeCompletenessCommon
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Derived.RuleDerivedTelescope Rule.Derived.RuleDerivedWitnesses.
Require Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive.

Module SG := RulePreparationSymbolicGeneralization.
Module RF := RuleFormulas.
Module RD := RulePreparationDerive.

(** * Конечное типовое свидетельство из чистого вывода

    Сначала из рангового вывода и раскладки получают модель типовых
    уравнений и согласованное декодирование слотов. Затем фактные кадры
    сопоставляются схемам, а структурное свидетельство сворачивается в
    декларативный вывод. В случае [let] отдельные использования правой
    части собираются под одной обобщённой схемой. *)

(** Одноатомный телескоп с жёстким eigen-ключом представлен явно, без
    ограничения на тип атома или на его свободные логические имена. *)
Fixpoint hm_decl_eigen_linear {B} (key : variable) (c : RF.clause B) : Prop :=
  match c with
  | RF.DAtom p head =>
      p = hm_binding /\ exists typ, head = Con (Terms.EVar key) typ
  | RF.DForall body => hm_decl_eigen_linear key body
  | _ => False
  end.

(** Закрытие логической переменной не изменяет жёсткий eigen-ключ. *)
Lemma hm_decl_eigen_linear_close : forall B (c : RF.clause B) key,
  hm_decl_eigen_linear key c -> forall x sh ms,
    hm_decl_eigen_linear key (RD.closeCen x sh ms c).
Proof.
  intros B c. induction c; intros key Shape x sh ms; simpl in *;
    try contradiction.
  - destruct Shape as [-> [typ ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHc.
Qed.

(** Конечное закрытие схемы сохраняет её одноатомную линейную форму. *)
Lemma hm_decl_eigen_linear_close_many : forall xs B (c : RF.clause B) key,
  hm_decl_eigen_linear key c ->
  hm_decl_eigen_linear key (RD.close_many xs c).
Proof.
  induction xs as [|x xs IH]; intros B c key Shape.
  - exact Shape.
  - unfold RD.close_many in *. simpl. unfold RD.close_body.
    apply hm_decl_eigen_linear_close. now apply IH.
Qed.

(** Перевод такого телескопа даёт линейный факт для любого окружения. *)
Lemma hm_decl_eigen_linear_translate : forall B (c : RF.clause B) key env,
  hm_decl_eigen_linear key c ->
  hm_layout_linear_fact key env (marked_translate_clause c).
Proof.
  intros B c. induction c; intros key env Shape; simpl in *; try contradiction.
  - destruct Shape as [-> [typ ->]]. split; [reflexivity|].
    exists (Terms.instantiate env typ). reflexivity.
  - intros w. now apply IHc.
Qed.

(** Каждый фактический кадр представленной схемы линеен при любых именах
    типов; повторные обращения к схеме этим не ограничиваются. *)
Lemma hm_decl_represented_frame_linear : forall names key s,
  hm_layout_linear_fact key
    (marked_env (marked_translate_closure (hm_decl_scheme_frame names key s)))
    (marked_body (marked_translate_closure (hm_decl_scheme_frame names key s))).
Proof.
  intros names key s. cbn [marked_translate_closure hm_decl_scheme_frame].
  apply hm_decl_eigen_linear_translate.
  apply hm_decl_eigen_linear_close_many. unfold binding_fact. simpl.
  split; [reflexivity|eexists; reflexivity].
Qed.

(** Весь исходный стек представленных схем удовлетворяет линейности layout. *)
Lemma hm_decl_represented_stack_linear : forall names g keys,
  hm_layout_stack_linear
    (map (fun p => hm_cfact (snd p) (marked_translate_closure
      (hm_decl_scheme_frame names (snd p) (fst p)))) (combine g keys)).
Proof.
  intros names g keys key c Member.
  apply in_map_iff in Member as [[s k] [Equal InPair]].
  simpl in Equal. inversion Equal; subst.
  apply hm_decl_represented_frame_linear.
Qed.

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
        apply instance_identity))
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
    apply instance_identity. }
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
  intros prefix left right [Forward Back]. split; intros c Member;
    apply in_app_or in Member as [Local|Tail].
  - exists c. split; [apply in_or_app; now left|].
    destruct c as [B d env]. constructor. reflexivity.
  - destruct (Forward c Tail) as [d [D Rel]].
    exists d. split; [apply in_or_app; now right|exact Rel].
  - exists c. split; [apply in_or_app; now left|].
    destruct c as [B d env]. constructor. reflexivity.
  - destruct (Back c Tail) as [d [D Rel]].
    exists d. split; [apply in_or_app; now right|exact Rel].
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
    (Terms.instance rho (encode_type names target)) ->
  ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names stack_names)
        (Terms.instance rho (encode_type names target)))) ->
  hm_layout_expr frames e (encode_type names target) start level out ->
  exists pi extended output,
    scoped_instance pi /\ equations_model pi (hm_layout_work out) /\
    (forall x, hm_type_code (fun _ => False) (pi x)) /\
    (forall x, In x (env_fv g) -> pi (names x) = rho (names x)) /\
    SG.symbolic_context_support pi ctx = SG.symbolic_context_support rho ctx /\
    Terms.instance pi (encode_type names target) =
      Terms.instance rho (encode_type names target) /\
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended target = encode_type names target /\
    encode_type extended output =
      Terms.instance rho (encode_type names target) /\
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
    hm_type_code (fun _ => False) (Terms.instance rho t)) observations).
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
  assert (OutputSame : Terms.instance pi (encode_type names target) =
    Terms.instance rho (encode_type names target)).
  { apply Preserve. unfold observations. now left. }
  set (types := Terms.instance rho (encode_type names target) ::
    map pi (hm_layout_slots out)).
  assert (AllSorted : Forall (hm_type_code (fun _ => False)) types).
  { unfold types. constructor; [exact OutputSorted|].
    apply Forall_forall. intros t Member.
    apply in_map_iff in Member as [x [<- _]]. apply PiSorted. }
  destruct (hm_decl_reindex_finite_types names g keys ctx target types
    Inject Rep AllSorted)
    as [extended [ExtInject [ExtRep [Target [Decode _]]]]].
  destruct (Decode (Terms.instance rho (encode_type names target)))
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

(** * Конечное дерево использования схем и сохранённых законов *)

(** Фактный кадр допускает экземпляры схемы; кадр закона хранит конечный
    список всех его фактических запросов. *)
Inductive hm_decl_cert_capability : Type :=
| hm_cert_scheme : hm_scheme -> hm_decl_cert_capability
| hm_cert_uses : list hm_type -> hm_decl_cert_capability.

(** Локальная проверка обращения к факту или конечному списку запросов. *)
Definition hm_decl_cert_accepts (cap : hm_decl_cert_capability)
    (t : hm_type) : Prop :=
  match cap with
  | hm_cert_scheme s => HMDeclarativeSyntax.instance s t
  | hm_cert_uses ts => In t ts
  end.

(** Все раскрытия RHS одного [let] проверяются в сохранённом старом стеке;
    список непуст и при неиспользованном связывании. Извлечение этого дерева
    из несортированного чистого вывода является отдельным переходом. *)
Inductive hm_decl_type_certificate :
    list hm_decl_cert_capability -> hm_expr -> hm_type -> Prop :=
| hm_cert_var : forall caps index cap t,
    nth_error caps index = Some cap ->
    hm_decl_cert_accepts cap t ->
    hm_decl_type_certificate caps (HMDeclarativeSyntax.EVar index) t
| hm_cert_int : forall caps,
    hm_decl_type_certificate caps EInt TInt
| hm_cert_bool : forall caps,
    hm_decl_type_certificate caps EBool TBool
| hm_cert_lambda : forall caps body a b,
    hm_decl_type_certificate (hm_cert_scheme (mono a) :: caps) body b ->
    hm_decl_type_certificate caps (ELam body) (TArrow a b)
| hm_cert_apply : forall caps f a input output,
    hm_decl_type_certificate caps f (TArrow input output) ->
    hm_decl_type_certificate caps a input ->
    hm_decl_type_certificate caps (EApp f a) output
| hm_cert_pair : forall caps a b ta tb,
    hm_decl_type_certificate caps a ta ->
    hm_decl_type_certificate caps b tb ->
    hm_decl_type_certificate caps (EPair a b) (TPair ta tb)
| hm_cert_let : forall caps rhs body uses result,
    uses <> [] ->
    (forall t, In t uses -> hm_decl_type_certificate caps rhs t) ->
    hm_decl_type_certificate (hm_cert_uses uses :: caps) body result ->
    hm_decl_type_certificate caps (ELet rhs body) result.

(** Возможность справа допускает все обращения, разрешённые слева.
    Отношение не требует равенства схем и применимо к расширению конечного
    списка запросов раскрытого закона. *)
Definition hm_decl_cert_cap_le (left right : hm_decl_cert_capability) : Prop :=
  forall t, hm_decl_cert_accepts left t -> hm_decl_cert_accepts right t.

(** Расширение возможностей стека сохраняет всё конечное дерево, в том
    числе старые хвосты RHS под вложенными связываниями. *)
Theorem hm_decl_certificate_monotone :
  forall caps e t, hm_decl_type_certificate caps e t ->
  forall extended, Forall2 hm_decl_cert_cap_le caps extended ->
    hm_decl_type_certificate extended e t.
Proof.
  intros caps e t Certificate.
  induction Certificate as
    [caps index cap t At Accept
    |caps|caps
    |caps body a b Body IH
    |caps f a input output Fn IHFn Arg IHArg
    |caps a b ta tb Left IHLeft Right IHRight
    |caps rhs body uses result Nonempty Rhs IHRhs Body IHBody];
    intros extended Ext.
  - revert index cap At Accept.
    induction Ext as [|old new olds news More Ext IH];
      intros [|index] cap At Accept; simpl in At; try discriminate.
    + inversion At; subst cap. eapply hm_cert_var; [reflexivity|].
      now apply More.
    + pose proof (IH index cap At Accept) as Var.
      inversion Var as [caps' i' cap' t' Lookup Allowed| | | | | |]; subst.
      eapply hm_cert_var; [simpl; exact Lookup|exact Allowed].
  - constructor.
  - constructor.
  - apply hm_cert_lambda. apply IH. constructor; [|exact Ext].
    intros u U. exact U.
  - eapply hm_cert_apply; eauto.
  - apply hm_cert_pair; auto.
  - eapply hm_cert_let with (uses := uses); [exact Nonempty| |].
    + intros u U. now apply IHRhs.
    + apply IHBody. constructor; [|exact Ext]. intros u U. exact U.
Qed.

(** Совмещение двух стеков с общей структурой: фактные схемы сохраняются,
    а конечные запросы одного закона объединяются конкатенацией. *)
Inductive hm_decl_cert_merge :
    list hm_decl_cert_capability -> list hm_decl_cert_capability ->
    list hm_decl_cert_capability -> Prop :=
| hm_cert_merge_nil : hm_decl_cert_merge [] [] []
| hm_cert_merge_scheme : forall s left right merged,
    hm_decl_cert_merge left right merged ->
    hm_decl_cert_merge (hm_cert_scheme s :: left) (hm_cert_scheme s :: right)
      (hm_cert_scheme s :: merged)
| hm_cert_merge_uses : forall a b left right merged,
    hm_decl_cert_merge left right merged ->
    hm_decl_cert_merge (hm_cert_uses a :: left) (hm_cert_uses b :: right)
      (hm_cert_uses (a ++ b) :: merged).

(** Два стека согласованы по владельцам кадров и фактным схемам; отдельные
    ветви могут накопить разные конечные запросы к одним и тем же законам. *)
Inductive hm_decl_cert_compatible :
    list hm_decl_cert_capability -> list hm_decl_cert_capability -> Prop :=
| hm_cert_compatible_nil : hm_decl_cert_compatible [] []
| hm_cert_compatible_scheme : forall s left right,
    hm_decl_cert_compatible left right ->
    hm_decl_cert_compatible (hm_cert_scheme s :: left) (hm_cert_scheme s :: right)
| hm_cert_compatible_uses : forall a b left right,
    hm_decl_cert_compatible left right ->
    hm_decl_cert_compatible (hm_cert_uses a :: left) (hm_cert_uses b :: right).

(** Согласованные стеки всегда имеют конечное совместное объединение. *)
Lemma hm_decl_cert_compatible_merge : forall left right,
  hm_decl_cert_compatible left right ->
  exists merged, hm_decl_cert_merge left right merged.
Proof.
  intros left right Compatible. induction Compatible.
  - exists []. constructor.
  - destruct IHCompatible as [merged Merge].
    exists (hm_cert_scheme s :: merged). now constructor.
  - destruct IHCompatible as [merged Merge].
    exists (hm_cert_uses (a ++ b) :: merged). now constructor.
Qed.

(** Оба объединяемых стека включаются в общий; повторные обращения и
    непустые или пустые частные списки не требуют устранения дубликатов. *)
Lemma hm_decl_cert_merge_inclusions : forall left right merged,
  hm_decl_cert_merge left right merged ->
  Forall2 hm_decl_cert_cap_le left merged /\
  Forall2 hm_decl_cert_cap_le right merged.
Proof.
  intros left right merged Merge. induction Merge.
  - split; constructor.
  - destruct IHMerge as [L R]. split; constructor; auto;
      intros t T; exact T.
  - destruct IHMerge as [L R]. split; constructor; auto;
      intros t T; simpl in *; apply in_or_app; auto.
Qed.

(** Объединённый стек одновременно сохраняет оба дерева, что позволяет
    накапливать запросы двух ветвей применения или пары до обработки [let]. *)
Theorem hm_decl_certificate_merge_branches :
  forall left right merged e1 e2 t1 t2,
  hm_decl_cert_merge left right merged ->
  hm_decl_type_certificate left e1 t1 ->
  hm_decl_type_certificate right e2 t2 ->
  hm_decl_type_certificate merged e1 t1 /\
  hm_decl_type_certificate merged e2 t2.
Proof.
  intros left right merged e1 e2 t1 t2 Merge L R.
  destruct (hm_decl_cert_merge_inclusions left right merged Merge) as [LI RI].
  split; eapply hm_decl_certificate_monotone; eauto.
Qed.

(** Для двух совместимых ветвей общий стек действительно существует;
    обе ветви переносятся в него без дополнительных предположений. *)
Corollary hm_decl_certificate_compatible_branches :
  forall left right e1 e2 t1 t2,
  hm_decl_cert_compatible left right ->
  hm_decl_type_certificate left e1 t1 ->
  hm_decl_type_certificate right e2 t2 ->
  exists merged,
    hm_decl_cert_merge left right merged /\
    hm_decl_type_certificate merged e1 t1 /\
    hm_decl_type_certificate merged e2 t2.
Proof.
  intros left right e1 e2 t1 t2 Compatible L R.
  destruct (hm_decl_cert_compatible_merge left right Compatible) as [merged M].
  exists merged. split; [exact M|].
  eapply hm_decl_certificate_merge_branches; eauto.
Qed.

(** Лексический владелец кадра: факт имеет фиксированную схему, закон —
    точное выражение RHS, раскрываемое только в старом хвосте стека. *)
Inductive hm_decl_cert_owner : Type :=
| hm_cert_owner_scheme : hm_scheme -> hm_decl_cert_owner
| hm_cert_owner_law : hm_expr -> hm_decl_cert_owner.

(** Фактный телескоп корректно интерпретируется схемой, если каждый его
    структурно раскрытый и декодированный результат является экземпляром
    схемы. Это локальная характеристика кадра, а не предположение о
    типизации выражения или существовании сертификата. *)
Definition hm_decl_cert_fact_ready (code : hm_type -> runtime_term)
    pi key c s : Prop :=
  forall start level stop slots typ t,
    hm_layout_fact (marked_body c) (marked_env c) key start level =
      Some (stop, slots, typ) ->
    code t = Terms.instance pi typ ->
    HMDeclarativeSyntax.instance s t.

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
      Terms.instance opened (encode_type names (scheme_body s)) =
        Terms.instance pi typ) ->
   hm_decl_cert_fact_ready (encode_type names) pi key c s.
Proof.
  intros names pi key c s Inject Opening start level stop slots typ t Run Code.
  destruct (Opening start level stop slots typ Run) as [opened [Fixed Equal]].
  eapply hm_decl_factor_encoded_scheme_instance; [exact Inject| |exact Fixed].
  now rewrite Equal, <- Code.
Qed.

(** Вектор открытия атомарного факта задаёт ту же трассу свидетелей;
    требования допустимости вектора здесь можно забыть. *)
Lemma hm_decl_fact_vector_trace :
  forall ws n level B (env : environment B) (c : marked_clause B) key typ,
  hm_cover_fact_vector n level hm_binding (Con (Terms.EVar key) typ) ws env c ->
  hm_fact_witness_trace c env key typ ws.
Proof.
  induction ws as [|w ws IH]; intros n level B env c key typ Vector;
    destruct c; cbn [hm_cover_fact_vector hm_fact_witness_trace] in *;
    try tauto.
  destruct Vector as [_ Tail]. exists w, ws. split; [reflexivity|].
  eapply IH. exact Tail.
Qed.

(** Число внешних кванторов фактного телескопа. *)
Fixpoint hm_decl_fact_depth {B} (c : marked_clause B) : nat :=
  match c with
  | MDForall body => S (hm_decl_fact_depth body)
  | _ => 0
  end.

(** Успешное раскрытие резервирует ровно по слоту на внешний квантор. *)
Lemma hm_decl_layout_fact_depth : forall B (c : marked_clause B)
  env key start level stop slots typ,
  hm_layout_fact c env key start level = Some (stop, slots, typ) ->
  length slots = hm_decl_fact_depth c.
Proof.
  intros B c. induction c; intros env key start level stop slots typ Run;
    cbn [hm_layout_fact hm_decl_fact_depth] in *; try discriminate.
  - destruct (Nat.eq_dec n hm_binding); [|discriminate].
    destruct (Terms.instantiate env t) as [x|x|x|k|a b]; try discriminate.
    destruct a as [z|k|z|tag|u v]; try discriminate.
    destruct (variable_eq_dec k key); try discriminate.
    now inversion Run.
  - destruct (hm_layout_fact c (extend_environment (LVar (start, level)) env)
      key (S start) level) as [[[next tail] result]|] eqn:Inner;
      try discriminate.
    inversion Run; subst. simpl. f_equal. eapply IHc. exact Inner.
Qed.

(** Закрытие одного логического имени не изменяет число уже имевшихся
    внешних кванторов клаузы. *)
Lemma hm_decl_close_preserves_fact_depth : forall B (c : RF.clause B) x sh ms,
  hm_decl_fact_depth (marked_translate_clause (RD.closeCen x sh ms c)) =
  hm_decl_fact_depth (marked_translate_clause c).
Proof.
  intros B c. induction c; intros x sh ms; simpl; auto.
Qed.

(** Закрытие списка имён добавляет в телескоп по одному квантору на имя. *)
Lemma hm_decl_close_many_fact_depth : forall xs B (head : term B) pred,
  hm_decl_fact_depth
    (marked_translate_clause (RD.close_many xs (RF.DAtom pred head))) =
  length xs.
Proof.
  induction xs as [|x xs IH]; intros B head pred; [reflexivity|].
  unfold RD.close_many in *. simpl. unfold RD.close_body.
  simpl. rewrite hm_decl_close_preserves_fact_depth. now rewrite IH.
Qed.

(** Структурное раскрытие представленной схемы эквивалентно одновременному
    назначению её кванторам выделенных слотов. Свободные имена кодированного
    тела остаются тождественными; повторная подстановка в свидетели не
    выполняется. *)
Lemma hm_decl_represented_fact_symbolic_open :
  forall names key s start level stop slots typ,
  (forall x y, names x = names y -> x = y) ->
  hm_layout_fact
    (marked_body (marked_translate_closure (hm_decl_scheme_frame names key s)))
    (marked_env (marked_translate_closure (hm_decl_scheme_frame names key s)))
    key start level = Some (stop, slots, typ) ->
  exists opened,
    (forall x, In x (scheme_fv s) -> opened (names x) = LVar (names x)) /\
    Terms.instance opened (encode_type names (scheme_body s)) = typ.
Proof.
  intros names key s start level stop slots typ Inject Run.
  set (qs := map names (scheme_bound s)).
  set (head := (Con (Terms.EVar key) (lift_runtime
    (encode_type names (scheme_body s))) : term Empty_set)).
  set (d := RD.close_many qs (RF.DAtom hm_binding head)).
  assert (Run' : hm_layout_fact (marked_translate_clause d) closed_environment
    key start level = Some (stop, slots, typ)).
  { unfold d, qs, head, binding_fact.
    exact Run. }
  assert (Unique : NoDup qs).
  { unfold qs. assert (MapUnique : forall xs, NoDup xs -> NoDup (map names xs)).
    { intros xs ND. induction ND; simpl; constructor; auto.
      intros InCode. apply in_map_iff in InCode as [y [E Y]].
      apply Inject in E. subst y. contradiction. }
    apply MapUnique. apply scheme_bound_nodup. }
  assert (Length : length (map (fun v => (LVar v : runtime_term)) slots) =
    length qs).
  { rewrite length_map.
    rewrite (hm_decl_layout_fact_depth _ _ _ _ _ _ _ _ _ Run').
    unfold d. apply hm_decl_close_many_fact_depth. }
  assert (Valid : Forall (proof_term stop level) (map LVar slots)).
  { apply Forall_forall. intros w W.
    apply in_map_iff in W as [v [<- V]].
    destruct (hm_layout_fact_slots_fresh _ _ _ _ _ _ _ _ _ Run')
      as [_ Range].
    apply Forall_forall with (x := v) in Range; [|exact V].
    destruct v as [i l]. simpl in Range. destruct Range as [[Low High] Lev].
    unfold proof_term, ids_below. simpl. split; [intros j [<-|[]]; lia|lia]. }
  set (assignment := fun v =>
    if in_dec variable_eq_dec v qs
    then quantified_witness_assignment qs (map LVar slots) v else LVar v).
  assert (Open : pure_open_many (map LVar slots)
    (erase_clause (marked_translate_clause d)) =
    Some (solution_clause assignment
      (RuleTranslation.translate_clause (RF.DAtom hm_binding head)))).
  { assert (Identity : marked_solution_clause (fun x => LVar x)
      (marked_translate_clause d) = marked_translate_clause d).
    { apply hm_cover_fact_solution_identity with (env := closed_environment)
        (key := key).
      apply hm_layout_linear_is_fact.
      unfold d, qs, head.
      apply hm_decl_eigen_linear_translate.
      apply hm_decl_eigen_linear_close_many. simpl.
      split; [reflexivity|eexists; reflexivity]. }
    rewrite <- Identity, (proj2 erase_marked_solution), (proj2 erase_marked_translate).
    unfold d, assignment.
    now apply close_many_parallel_open. }
  assert (Vector : hm_cover_fact_vector stop level hm_binding
    (Con (Terms.EVar key)
      (Terms.instance assignment (encode_type names (scheme_body s))))
    (map LVar slots) closed_environment (marked_translate_clause d)).
  { pose proof (hm_cover_fact_vector_from_pure_open (map LVar slots) stop level
      Empty_set closed_environment (marked_translate_clause d) hm_binding
      (solution_term assignment head) Valid Open) as V.
    unfold head in V. cbn [solution_term Terms.instantiate] in V.
    rewrite solution_term_lift_runtime, instantiate_lift_runtime in V. exact V. }
  assert (Trace1 : hm_fact_witness_trace (marked_translate_clause d)
    closed_environment key typ (map LVar slots)).
  { eapply hm_layout_fact_trace. exact Run'. }
  assert (Trace2 : hm_fact_witness_trace (marked_translate_clause d)
    closed_environment key
    (Terms.instance assignment (encode_type names (scheme_body s)))
    (map LVar slots)).
  { now apply hm_decl_fact_vector_trace with (n := stop) (level := level). }
  assert (Linear : hm_layout_linear_fact key closed_environment
    (marked_translate_clause d)).
  { unfold d, qs, head. apply hm_decl_eigen_linear_translate.
    apply hm_decl_eigen_linear_close_many. simpl.
    split; [reflexivity|eexists; reflexivity]. }
  assert (Equal : typ =
    Terms.instance assignment (encode_type names (scheme_body s))).
  { eapply hm_linear_trace_type_unique; eauto. }
  exists assignment. split.
  - intros x X. apply scheme_fv_spec in X as [_ NotBound].
    unfold assignment. destruct (in_dec variable_eq_dec (names x) qs) as [In|Out].
    + unfold qs in In. apply in_map_iff in In as [y [E Y]].
      apply Inject in E. subst y. contradiction.
    + reflexivity.
  - now symmetry.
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
  exists (fun x => Terms.instance pi (opened x)). split.
  - intros x X. rewrite (OpenFixed x X). simpl. now apply Fixed.
  - rewrite <- instance_compose, Equal. reflexivity.
Qed.

(** Соответствие символического layout-стека и декларативных владельцев
    при одной общей модели. Мономорфный кадр декодируется в точности;
    закон хранит буквально закодированный RHS. *)
Inductive hm_decl_cost_owner_stack (code : hm_type -> runtime_term)
    (pi : variable -> runtime_term) :
    list hm_constraint_frame -> list hm_decl_cert_owner -> Prop :=
 | hm_decl_cost_owner_nil : hm_decl_cost_owner_stack code pi [] []
| hm_decl_cost_owner_mono : forall typ a frames owners,
     Terms.instance pi typ = code a ->
     hm_decl_cost_owner_stack code pi frames owners ->
     hm_decl_cost_owner_stack code pi (hm_cmono typ :: frames)
      (hm_cert_owner_scheme (mono a) :: owners)
| hm_decl_cost_owner_fact : forall key c s frames owners,
     hm_decl_cert_fact_ready code pi key c s ->
     hm_decl_cost_owner_stack code pi frames owners ->
     hm_decl_cost_owner_stack code pi (hm_cfact key c :: frames)
      (hm_cert_owner_scheme s :: owners)
| hm_decl_cost_owner_law : forall rhs frames owners,
     hm_decl_cost_owner_stack code pi frames owners ->
     hm_decl_cost_owner_stack code pi (hm_claw (encode_expr rhs) :: frames)
      (hm_cert_owner_law rhs :: owners).

(** Если каждая представленная схема корректно раскрывается в общей
    модели, исходный стек layout получает в точности фактных владельцев Γ. *)
Lemma hm_decl_represented_owner_stack :
   forall names code pi g keys,
  length g = length keys ->
  (forall s key, In (s, key) (combine g keys) ->
     hm_decl_cert_fact_ready code pi key
      (marked_translate_closure (hm_decl_scheme_frame names key s)) s) ->
   hm_decl_cost_owner_stack code pi
    (map (fun p => hm_cfact (snd p) (marked_translate_closure
      (hm_decl_scheme_frame names (snd p) (fst p)))) (combine g keys))
    (map hm_cert_owner_scheme g).
Proof.
   intros names code pi g.
   induction g as [|s rest IH]; intros [|key keys] Length Ready;
    simpl in *; try discriminate.
  - constructor.
  - constructor.
    + apply Ready. now left.
    + apply IH; [lia|]. intros q k Member. apply Ready. now right.
Qed.

(** Закон на произвольной позиции layout имеет того же владельца и тот же
    сохранённый хвост в декларативном стеке. Предыдущие кадры отсекаются
    синхронно; требование о сертификате RHS здесь не вводится. *)
Lemma hm_decl_cost_owner_law_origin :
  forall names pi frames owners,
  hm_decl_cost_owner_stack names pi frames owners ->
  forall index value,
    nth_error frames index = Some (hm_claw value) ->
    exists rhs prefix older,
      value = encode_expr rhs /\
      owners = prefix ++ hm_cert_owner_law rhs :: older /\
      length prefix = index /\
      hm_decl_cost_owner_stack names pi (skipn (S index) frames) older.
Proof.
  intros names pi frames owners Stack.
  induction Stack as
    [|typ a frames owners Code Stack IH
     |key c s frames owners Ready Stack IH
     |rhs frames owners Stack IH];
    intros [|index] value At; simpl in At; try discriminate.
  - destruct (IH index value At)
      as [rhs [prefix [older [Equal [Owners [Length Tail]]]]]].
    exists rhs, (hm_cert_owner_scheme (mono a) :: prefix), older.
    simpl. repeat split; auto. now rewrite Owners.
  - destruct (IH index value At)
      as [rhs [prefix [older [Equal [Owners [Length Tail]]]]]].
    exists rhs, (hm_cert_owner_scheme s :: prefix), older.
    simpl. repeat split; auto. now rewrite Owners.
  - inversion At; subst value.
    exists rhs, [], owners. simpl. repeat split; auto.
  - destruct (IH index value At)
      as [found [prefix [older [Equal [Owners [Length Tail]]]]]].
    exists found, (hm_cert_owner_law rhs :: prefix), older.
    simpl. repeat split; auto. now rewrite Owners.
Qed.

(** Реестр законов связывает каждый фактически запрошенный тип с конечным
    сертификатом RHS в точном сохранённом хвосте. Реестр не утверждает
    существования таких сертификатов из layout: это задача извлечения. *)
Inductive hm_decl_cert_ledger :
    list hm_decl_cert_owner -> list hm_decl_cert_capability -> Prop :=
| hm_cert_ledger_nil : hm_decl_cert_ledger [] []
| hm_cert_ledger_scheme : forall s owners caps,
    hm_decl_cert_ledger owners caps ->
    hm_decl_cert_ledger (hm_cert_owner_scheme s :: owners)
      (hm_cert_scheme s :: caps)
| hm_cert_ledger_law : forall rhs uses owners caps,
    hm_decl_cert_ledger owners caps ->
    (forall t, In t uses -> hm_decl_type_certificate caps rhs t) ->
    hm_decl_cert_ledger (hm_cert_owner_law rhs :: owners)
      (hm_cert_uses uses :: caps).

(** До обхода layout каждый закон имеет пустой реестр запросов, тогда как
    факты уже несут свои исходные схемы. *)
Fixpoint hm_decl_cert_empty_caps (owners : list hm_decl_cert_owner) :
    list hm_decl_cert_capability :=
  match owners with
  | [] => []
  | hm_cert_owner_scheme s :: rest =>
      hm_cert_scheme s :: hm_decl_cert_empty_caps rest
  | hm_cert_owner_law _ :: rest =>
      hm_cert_uses [] :: hm_decl_cert_empty_caps rest
  end.

(** Пустой реестр корректен для любого стека владельцев: у закона пока
    нет требований, для которых нужно предъявлять сертификат RHS. *)
Lemma hm_decl_cert_empty_ledger : forall owners,
  hm_decl_cert_ledger owners (hm_decl_cert_empty_caps owners).
Proof.
  induction owners as [|[s|rhs] rest IH]; simpl.
  - constructor.
  - now constructor.
  - constructor; [exact IH|]. intros t [].
Qed.

(** Пустые младшие владельцы добавляются перед уже построенным реестром;
    запросы старого хвоста при этом не изменяются. *)
Lemma hm_decl_cert_ledger_prefix_empty : forall prefix owners caps,
  hm_decl_cert_ledger owners caps ->
  hm_decl_cert_ledger (prefix ++ owners)
    (hm_decl_cert_empty_caps prefix ++ caps) /\
  skipn (length prefix) (hm_decl_cert_empty_caps prefix ++ caps) = caps.
Proof.
  induction prefix as [|[s|rhs] rest IH]; intros owners caps Ledger; simpl.
  - auto.
  - destruct (IH owners caps Ledger) as [Valid Tail].
    split; [now constructor|exact Tail].
  - destruct (IH owners caps Ledger) as [Valid Tail].
    split.
    + constructor; [exact Valid|]. intros t [].
    + exact Tail.
Qed.

(** Позиция мономорфного кадра layout выбирает мономорфного владельца с
    тем же декодированным образом в общей модели. *)
Lemma hm_decl_cost_owner_mono_at :
  forall names pi frames owners,
  hm_decl_cost_owner_stack names pi frames owners ->
  forall index typ, nth_error frames index = Some (hm_cmono typ) ->
  exists a,
    nth_error owners index = Some (hm_cert_owner_scheme (mono a)) /\
     Terms.instance pi typ = names a.
Proof.
  intros names pi frames owners Stack.
  induction Stack as
    [|u a frames owners Code Stack IH
     |key c s frames owners Ready Stack IH
     |rhs frames owners Stack IH];
    intros [|index] typ At; simpl in At; try discriminate.
  - inversion At; subst typ. exists a. auto.
  - destruct (IH index typ At) as [b [Owner Image]].
    exists b. simpl. auto.
  - destruct (IH index typ At) as [b [Owner Image]].
    exists b. simpl. auto.
  - destruct (IH index typ At) as [b [Owner Image]].
    exists b. simpl. auto.
Qed.

(** Факт на позиции layout выбирает владельца с локально корректной
    полиморфной схемой при той же общей модели. *)
Lemma hm_decl_cost_owner_fact_at :
  forall names pi frames owners,
  hm_decl_cost_owner_stack names pi frames owners ->
  forall index key c, nth_error frames index = Some (hm_cfact key c) ->
  exists s,
    nth_error owners index = Some (hm_cert_owner_scheme s) /\
    hm_decl_cert_fact_ready names pi key c s.
Proof.
  intros names pi frames owners Stack.
  induction Stack as
    [|u a frames owners Code Stack IH
     |key c s frames owners Ready Stack IH
     |rhs frames owners Stack IH];
    intros [|index] k d At; simpl in At; try discriminate.
  - destruct (IH index k d At) as [v [Owner Fact]].
    exists v. simpl. auto.
  - inversion At; subst k d. exists s. auto.
  - destruct (IH index k d At) as [v [Owner Fact]].
    exists v. simpl. auto.
  - destruct (IH index k d At) as [v [Owner Fact]].
    exists v. simpl. auto.
Qed.

(** Фактный владелец сохраняется на той же позиции пустого реестра. *)
Lemma hm_decl_cert_empty_scheme_at : forall owners index s,
  nth_error owners index = Some (hm_cert_owner_scheme s) ->
  nth_error (hm_decl_cert_empty_caps owners) index = Some (hm_cert_scheme s).
Proof.
  induction owners as [|[s'|rhs] rest IH]; intros [|index] s At;
    simpl in *; try discriminate; eauto.
  inversion At. reflexivity.
Qed.

(** Обращение к закону извлекает его единый список и сертификаты RHS
    именно в сохранённом суффиксе, независимо от более поздних кадров. *)
Lemma hm_decl_cert_ledger_law_origin :
  forall owners caps, hm_decl_cert_ledger owners caps ->
  forall index rhs,
    nth_error owners index = Some (hm_cert_owner_law rhs) ->
    exists uses,
      nth_error caps index = Some (hm_cert_uses uses) /\
      forall t, In t uses ->
        hm_decl_type_certificate (skipn (S index) caps) rhs t.
Proof.
  intros owners caps Ledger.
  induction Ledger as [|s owners caps Ledger IH|rhs uses owners caps Ledger IH Uses];
    intros [|index] value At; simpl in At; try discriminate.
  - destruct (IH index value At) as [ts [Lookup Certificates]].
    exists ts. simpl. auto.
  - inversion At; subst value. exists uses. simpl. auto.
  - destruct (IH index value At) as [ts [Lookup Certificates]].
    exists ts. simpl. auto.
Qed.

(** Объединение реестров сохраняет привязку каждого запроса к одному и
    тому же сохранённому RHS; сертификаты старых хвостов переносятся
    монотонностью в объединённый хвост. *)
Theorem hm_decl_cert_ledger_merge :
  forall owners left right merged,
  hm_decl_cert_ledger owners left ->
  hm_decl_cert_ledger owners right ->
  hm_decl_cert_merge left right merged ->
  hm_decl_cert_ledger owners merged.
Proof.
  intros owners left right merged Left.
  revert right merged.
  induction Left as [|s owners left Left IH|rhs a owners left Left IH LA];
    intros right merged Right Merge.
  - inversion Right; subst. inversion Merge; constructor.
  - inversion Right as [|s' owners' right' RightTail|]; subst.
    inversion Merge; subst. constructor. eapply IH; eauto.
  - inversion Right as [| |rhs' b owners' right' RightTail LB]; subst.
    inversion Merge; subst.
    constructor.
    + eapply IH; eauto.
    + intros t Member. apply in_app_or in Member as [A|B].
      * destruct (hm_decl_cert_merge_inclusions _ _ _ H4) as [Incl _].
        eapply hm_decl_certificate_monotone; [now apply LA|exact Incl].
      * destruct (hm_decl_cert_merge_inclusions _ _ _ H4) as [_ Incl].
        eapply hm_decl_certificate_monotone; [now apply LB|exact Incl].
Qed.

(** Реестры одного и того же лексического стека всегда совместимы:
    владельцы определяют вид и фактную схему каждого кадра. *)
Lemma hm_decl_cert_ledgers_compatible : forall owners left right,
  hm_decl_cert_ledger owners left ->
  hm_decl_cert_ledger owners right ->
  hm_decl_cert_compatible left right.
Proof.
  intros owners left right Left. revert right.
  induction Left; intros right Right; inversion Right; subst; constructor; eauto.
Qed.

(** Два реестра одного стека можно объединить конструктивно вместе со
    всеми сертификатами сохранённых RHS. *)
Corollary hm_decl_cert_ledgers_merge_exists : forall owners left right,
  hm_decl_cert_ledger owners left ->
  hm_decl_cert_ledger owners right ->
  exists merged,
    hm_decl_cert_merge left right merged /\
    hm_decl_cert_ledger owners merged.
Proof.
  intros owners left right L R.
  destruct (hm_decl_cert_compatible_merge left right
    (hm_decl_cert_ledgers_compatible owners left right L R)) as [merged M].
  exists merged. split; [exact M|].
  exact (hm_decl_cert_ledger_merge owners left right merged L R M).
Qed.

(** Согласование независимых ветвей пары объединяет их запросы к каждому
    владельцу и сразу строит одно дерево с общей лексической средой. *)
Theorem hm_decl_cert_ledger_pair :
  forall owners left right e1 e2 t1 t2,
  hm_decl_cert_ledger owners left ->
  hm_decl_cert_ledger owners right ->
  hm_decl_type_certificate left e1 t1 ->
  hm_decl_type_certificate right e2 t2 ->
  exists merged,
    hm_decl_cert_ledger owners merged /\
    hm_decl_type_certificate merged (EPair e1 e2) (TPair t1 t2).
Proof.
  intros owners left right e1 e2 t1 t2 L R C1 C2.
  destruct (hm_decl_cert_ledgers_merge_exists owners left right L R)
    as [merged [Merge Ledger]].
  destruct (hm_decl_certificate_merge_branches left right merged e1 e2 t1 t2
    Merge C1 C2) as [M1 M2].
  exists merged. split; [exact Ledger|]. now apply hm_cert_pair.
Qed.

(** Для применения одно и то же объединение сохраняет стрелочный тип
    функции и общий тип аргумента, не отождествляя их независимо. *)
Theorem hm_decl_cert_ledger_apply :
  forall owners left right f arg input output,
  hm_decl_cert_ledger owners left ->
  hm_decl_cert_ledger owners right ->
  hm_decl_type_certificate left f (TArrow input output) ->
  hm_decl_type_certificate right arg input ->
  exists merged,
    hm_decl_cert_ledger owners merged /\
    hm_decl_type_certificate merged (EApp f arg) output.
Proof.
  intros owners left right f arg input output L R C1 C2.
  destruct (hm_decl_cert_ledgers_merge_exists owners left right L R)
    as [merged [Merge Ledger]].
  destruct (hm_decl_certificate_merge_branches left right merged f arg
    (TArrow input output) input Merge C1 C2) as [M1 M2].
  exists merged. split; [exact Ledger|]. eapply hm_cert_apply; eauto.
Qed.

(** Запись одного нового использования в кадр на заданной позиции не
    изменяет остальные кадры и сохраняет их порядок. *)
Inductive hm_decl_cert_record : nat -> hm_type ->
    list hm_decl_cert_capability -> list hm_decl_cert_capability -> Prop :=
| hm_cert_record_here : forall t uses caps,
    hm_decl_cert_record 0 t (hm_cert_uses uses :: caps)
      (hm_cert_uses (t :: uses) :: caps)
| hm_cert_record_later : forall index t cap before after,
    hm_decl_cert_record index t before after ->
    hm_decl_cert_record (S index) t (cap :: before) (cap :: after).

(** Запись запроса только расширяет возможности исходного стека. *)
Lemma hm_decl_cert_record_inclusion : forall index t before after,
  hm_decl_cert_record index t before after ->
  Forall2 hm_decl_cert_cap_le before after.
Proof.
  intros index t before after Record. induction Record.
  - constructor.
    + intros u U. simpl in *. now right.
    + induction caps; constructor; auto. intros u U. exact U.
  - constructor; [intros u U; exact U|exact IHRecord].
Qed.

(** Если новая копия RHS имеет сертификат в сохранённом хвосте, запись
    этого использования сохраняет весь реестр и выдаёт сертификат самого
    индексного обращения. Более поздние владельцы не подменяют старый
    стек, на котором проверяется RHS. *)
Theorem hm_decl_cert_ledger_record_law :
  forall owners caps, hm_decl_cert_ledger owners caps ->
  forall index rhs t,
    nth_error owners index = Some (hm_cert_owner_law rhs) ->
    hm_decl_type_certificate (skipn (S index) caps) rhs t ->
    exists updated,
      hm_decl_cert_record index t caps updated /\
      hm_decl_cert_ledger owners updated /\
      hm_decl_type_certificate updated (HMDeclarativeSyntax.EVar index) t.
Proof.
  intros owners caps Ledger.
  induction Ledger as [|s owners caps Ledger IH|value uses owners caps Ledger IH Uses];
    intros [|index] rhs t At Rhs; simpl in At; try discriminate.
  - simpl in Rhs. destruct (IH index rhs t At Rhs)
      as [updated [Record [Valid Var]]].
    exists (hm_cert_scheme s :: updated). split; [now constructor|].
    split; [now constructor|].
    inversion Var as [caps' i cap u Lookup Accept| | | | | |]; subst.
    eapply hm_cert_var; [simpl; exact Lookup|exact Accept].
  - inversion At; subst rhs. simpl in Rhs.
    exists (hm_cert_uses (t :: uses) :: caps). split; [constructor|].
    split.
    + constructor; [exact Ledger|]. intros u [Equal|Member].
      * now subst u.
      * now apply Uses.
    + eapply hm_cert_var; [reflexivity|]. simpl. now left.
  - simpl in Rhs. destruct (IH index rhs t At Rhs)
      as [updated [Record [Valid Var]]].
    exists (hm_cert_uses uses :: updated). split; [now constructor|].
    split.
    + constructor; [exact Valid|]. intros u Member.
      eapply hm_decl_certificate_monotone.
      * now apply Uses.
      * now apply hm_decl_cert_record_inclusion with (index := index) (t := t).
    + inversion Var as [caps' i cap u Lookup Accept| | | | | |]; subst.
      eapply hm_cert_var; [simpl; exact Lookup|exact Accept].
Qed.

(** Структурный шаг [hm_cost_law]: если индукция уже построила сертификат
    раскрытого RHS в сохранённом суффиксе, запрос добавляется к его
    лексическому владельцу и получается сертификат индексного обращения.
    Предпосылка о сертификате RHS явная и не заменяет общую теорему
    извлечения из layout. *)
Theorem hm_decl_cost_law_certificate_step :
  forall prefix older index rhs typ start level out cost owners caps t,
  length prefix = index ->
  hm_layout_cost older (encode_expr rhs) typ start level out cost ->
  hm_decl_cert_ledger owners caps ->
  nth_error owners index = Some (hm_cert_owner_law rhs) ->
  hm_decl_type_certificate (skipn (S index) caps) rhs t ->
  exists updated,
    hm_layout_cost (prefix ++ hm_claw (encode_expr rhs) :: older)
      (encode_expr (HMDeclarativeSyntax.EVar index)) typ start level out cost /\
    hm_decl_cert_record index t caps updated /\
    hm_decl_cert_ledger owners updated /\
    hm_decl_type_certificate updated (HMDeclarativeSyntax.EVar index) t.
Proof.
  intros prefix older index rhs typ start level out cost owners caps t
    Length Cost Ledger Owner Rhs.
  destruct (hm_decl_cert_ledger_record_law owners caps Ledger index rhs t
    Owner Rhs) as [updated [Record [Valid Var]]].
  exists updated. split.
  - simpl. now apply hm_cost_law.
  - auto.
Qed.

(** Синхронный случай раскрытия закона: индекс владельца извлекается из
    соответствия стеков, а сертификат RHS передаётся индукционным
    продолжением для точного сохранённого суффикса. *)
Theorem hm_decl_cost_owner_law_record :
  forall names pi prefix older index value typ start level out cost owners caps t,
  length prefix = index ->
  hm_layout_cost older value typ start level out cost ->
  hm_decl_cost_owner_stack names pi (prefix ++ hm_claw value :: older) owners ->
  hm_decl_cert_ledger owners caps ->
  (forall rhs, value = encode_expr rhs ->
    hm_decl_type_certificate (skipn (S index) caps) rhs t) ->
  exists rhs updated,
    value = encode_expr rhs /\
    hm_layout_cost (prefix ++ hm_claw value :: older)
      (encode_expr (HMDeclarativeSyntax.EVar index)) typ start level out cost /\
    hm_decl_cert_record index t caps updated /\
    hm_decl_cert_ledger owners updated /\
    hm_decl_type_certificate updated (HMDeclarativeSyntax.EVar index) t.
Proof.
  intros names pi prefix older index value typ start level out cost owners caps t
    Length Cost Stack Ledger Recursive.
  assert (At : nth_error (prefix ++ hm_claw value :: older) index =
    Some (hm_claw value)).
  { rewrite nth_error_app2 by lia.
    replace (index - length prefix) with 0 by lia. reflexivity. }
  destruct (hm_decl_cost_owner_law_origin names pi _ _ Stack index value At)
    as [rhs [owner_prefix [owner_tail [Value [Owners [OwnerLength Tail]]]]]].
  assert (Owner : nth_error owners index = Some (hm_cert_owner_law rhs)).
  { rewrite Owners, nth_error_app2 by lia.
    replace (index - length owner_prefix) with 0 by lia. reflexivity. }
  destruct (hm_decl_cert_ledger_record_law owners caps Ledger index rhs t Owner
    (Recursive rhs Value)) as [updated [Record [Valid Var]]].
  exists rhs, updated. split; [exact Value|].
  split.
  - simpl. now apply hm_cost_law.
  - auto.
Qed.

(** Завершение владельца [let]: реестр предоставляет сертификаты всех
    обращений продолжения, отдельный сертификат гарантирует типизируемость
    RHS даже без обращений. Результат — один конечный список всех запросов. *)
Theorem hm_decl_certificate_close_let :
  forall owners caps rhs uses body result initial,
  hm_decl_cert_ledger (hm_cert_owner_law rhs :: owners)
    (hm_cert_uses uses :: caps) ->
  hm_decl_type_certificate caps rhs initial ->
  hm_decl_type_certificate (hm_cert_uses uses :: caps) body result ->
  hm_decl_type_certificate caps (ELet rhs body) result.
Proof.
  intros owners caps rhs uses body result initial Ledger Initial Body.
  inversion Ledger as [| |rhs' uses' owners' caps' Old All]; subst.
  eapply hm_cert_let with (uses := initial :: uses).
  - discriminate.
  - intros t [Equal|Member]; [now subst t|now apply All].
  - eapply hm_decl_certificate_monotone; [exact Body|].
    apply hm_decl_cert_record_inclusion with (index := 0) (t := initial).
    constructor.
Qed.

(** Декларативное окружение реализует все фактические возможности
    сертификата; схемы могут быть более общими, чем исходные кадры. *)
Definition hm_decl_cert_env (caps : list hm_decl_cert_capability)
    (g : hm_env) : Prop :=
  Forall2 (fun cap scheme =>
    forall t, hm_decl_cert_accepts cap t ->
      HMDeclarativeSyntax.instance scheme t) caps g.

(** Сворачивание конечного дерева не добавляет аксиом и не предполагает
    типизации RHS: она получается индуктивно для каждого сохранённого
    использования. Общая принципиальная теорема выбирает один вывод RHS
    и одну схему, покрывающую все запрошенные типы одновременно. *)
Theorem hm_decl_certificate_fold :
  forall caps e t, hm_decl_type_certificate caps e t ->
  forall g, hm_decl_cert_env caps g -> hm_has_type g e t.
Proof.
  intros caps e t Certificate.
  induction Certificate as
    [caps index cap t At Accept
    |caps|caps
    |caps body a b Body IH
    |caps f a input output Fn IHFn Arg IHArg
    |caps a b ta tb Left IHLeft Right IHRight
    |caps rhs body uses result Nonempty Rhs IHRhs Body IHBody];
    intros g Env.
  - unfold hm_decl_cert_env in Env.
    revert index cap At Accept.
    induction Env as [|cap' scheme caps g More Env IH];
      intros [|index] cap At Accept; simpl in At; try discriminate.
    + inversion At; subst cap. eapply HT_Var; [reflexivity|].
      now apply More.
    + pose proof (IH index cap At Accept) as Var.
      inversion Var as [g' index' s t' Lookup Inst| | | | | |]; subst.
      eapply HT_Var; [simpl; exact Lookup|exact Inst].
  - constructor.
  - constructor.
  - apply HT_Lam. apply IH. constructor; [|exact Env].
    intros t Inst. exact Inst.
  - eapply HT_App; eauto.
  - apply HT_Pair; auto.
  - assert (All : Forall (hm_has_type g rhs) uses).
    { apply Forall_forall. intros t T. apply (IHRhs t T g Env). }
    destruct (hm_decl_finite_common_generalization g rhs uses Nonempty All)
      as [principal [Typed Covers]].
    eapply HT_Let with (a := principal); [exact Typed|].
    apply IHBody. constructor; [|exact Env].
    intros t Member. now apply Covers.
Qed.

(** Начальный декларативный контекст представлен фактными возможностями
    ровно своих схем; искусственных ограничений на экземпляры нет. *)
Lemma hm_decl_certificate_initial_env : forall g,
  hm_decl_cert_env (map hm_cert_scheme g) g.
Proof.
  induction g as [|s rest IH]; simpl; constructor; auto.
Qed.

(** После построения конечного дерева для исходного контекста его
    сворачивание непосредственно даёт требуемое декларативное суждение. *)
Corollary hm_decl_certificate_initial_sound : forall g e t,
  hm_decl_type_certificate (map hm_cert_scheme g) e t ->
  hm_has_type g e t.
Proof.
  intros g e t Certificate.
  eapply hm_decl_certificate_fold; [exact Certificate|].
  apply hm_decl_certificate_initial_env.
Qed.

(** Извлечение единого конечного дерева из структурного layout и одной
    общей модели. Все выделенные слоты декодируются одним отображением имён;
    факты и сохранённые законы задаются точным соответствием владельцев.
    Свидетельство RHS в получаемом реестре не является входной гипотезой.

    Фактные возможности остаются явной характеристикой исходных кадров;
    при применении к корневому запросу её ещё нужно вывести из
    [hm_decl_context_representation]. *)
Record hm_decl_cert_type_code (code : hm_type -> runtime_term) : Prop := {
  hm_decl_cert_code_injective : forall a b, code a = code b -> a = b;
  hm_decl_cert_code_int : code TInt = tint;
  hm_decl_cert_code_bool : code TBool = tbool;
  hm_decl_cert_code_arrow : forall a b, code (TArrow a b) =
    tarrow (code a) (code b);
  hm_decl_cert_code_pair : forall a b, code (TPair a b) =
    tpair (code a) (code b)
}.

(** Код монотипов с логическими листьями удовлетворяет контракту свёртки. *)
Lemma hm_decl_cert_logical_code : forall names,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_cert_type_code (encode_type names).
Proof.
  intros names Inject. constructor; try reflexivity.
  now apply encode_type_injective.
Qed.

(** Свёртка по выводу layout использует одну модель уравнений: типы
    берутся из её портов, а выражение восстанавливается отдельно по его
    коду. При обращении к закону сертификат правой части строится в
    сохранённом хвосте стека; запрошенный тип заносится в реестр именно
    этого закона. В узле [let] реестры обеих ветвей объединяются, и
    локальный закон закрывается всеми его записанными запросами. *)
Theorem hm_decl_cost_certificate_extract :
  forall frames value typ start level out cost,
  hm_layout_cost frames value typ start level out cost ->
  forall names pi owners e t,
   hm_decl_cert_type_code names ->
  hm_decl_cost_owner_stack names pi frames owners ->
  encode_expr e = value ->
   names t = Terms.instance pi typ ->
  equations_model pi (hm_layout_work out) ->
  (forall x, In x (hm_layout_slots out) ->
     exists a, names a = pi x) ->
  exists caps,
    hm_decl_cert_ledger owners caps /\
    hm_decl_type_certificate caps e t.
Proof.
  intros frames value typ start level out cost Cost.
  induction Cost; intros names pi owners e t Inject Stack Expr TypeCode Model Decode.
  - assert (E : e = EInt).
    { apply encode_expr_injective. exact Expr. }
    subst e.
    assert (T : t = TInt).
     { apply (hm_decl_cert_code_injective names Inject).
      unfold equations_model in Model. simpl in Model.
      inversion Model as [|? ? Equation _]. simpl in Equation.
       now rewrite TypeCode, Equation, (hm_decl_cert_code_int names Inject). }
    subst t. exists (hm_decl_cert_empty_caps owners).
    split; [apply hm_decl_cert_empty_ledger|constructor].
  - assert (E : e = EBool).
    { apply encode_expr_injective. exact Expr. }
    subst e.
    assert (T : t = TBool).
     { apply (hm_decl_cert_code_injective names Inject).
      unfold equations_model in Model. simpl in Model.
      inversion Model as [|? ? Equation _]. simpl in Equation.
       now rewrite TypeCode, Equation, (hm_decl_cert_code_bool names Inject). }
    subst t. exists (hm_decl_cert_empty_caps owners).
    split; [apply hm_decl_cert_empty_ledger|constructor].
  - assert (E : e = HMDeclarativeSyntax.EVar i)
      by (apply encode_expr_injective; exact Expr).
    subst e.
    destruct (hm_decl_cost_owner_mono_at names pi stack owners Stack i u H)
      as [a [Owner Image]].
    assert (T : t = a).
     { apply (hm_decl_cert_code_injective names Inject).
      unfold equations_model in Model. simpl in Model.
      inversion Model as [|? ? Equation _]. simpl in Equation.
      rewrite TypeCode, Equation, Image. reflexivity. }
    subst t. exists (hm_decl_cert_empty_caps owners).
    split; [apply hm_decl_cert_empty_ledger|].
    eapply hm_cert_var with (cap := hm_cert_scheme (mono a)).
    + now apply hm_decl_cert_empty_scheme_at.
    + simpl. apply instance_mono. reflexivity.
  - assert (E : e = HMDeclarativeSyntax.EVar i)
      by (apply encode_expr_injective; exact Expr).
    subst e.
    destruct (hm_decl_cost_owner_fact_at names pi stack owners Stack i key c H)
      as [s [Owner Ready]].
    assert (Instance : HMDeclarativeSyntax.instance s t).
    { eapply Ready; [exact H1|].
      unfold equations_model in Model. simpl in Model.
      inversion Model as [|? ? Equation _]. simpl in Equation.
      now rewrite TypeCode, Equation. }
    exists (hm_decl_cert_empty_caps owners).
    split; [apply hm_decl_cert_empty_ledger|].
    eapply hm_cert_var with (cap := hm_cert_scheme s).
    + now apply hm_decl_cert_empty_scheme_at.
    + exact Instance.
  - assert (E : e = HMDeclarativeSyntax.EVar i)
      by (apply encode_expr_injective; exact Expr).
    subst e.
    assert (At : nth_error (prefix ++ hm_claw value :: older) i =
      Some (hm_claw value)).
    { rewrite nth_error_app2 by lia.
      replace (i - length prefix) with 0 by lia. reflexivity. }
    destruct (hm_decl_cost_owner_law_origin names pi _ _ Stack i value At)
      as [rhs [owner_prefix [owner_tail [Value [Owners [Length Tail]]]]]].
    assert (Saved : skipn (S i) (prefix ++ hm_claw value :: older) = older).
    { rewrite <- H, skipn_app, skipn_all2 by lia.
      replace (S (length prefix) - length prefix) with 1 by lia. reflexivity. }
    rewrite Saved in Tail.
    destruct (IHCost names pi owner_tail rhs t Inject Tail
      ltac:(symmetry; exact Value) TypeCode Model Decode)
      as [old_caps [OldLedger Rhs]].
    assert (BaseLedger :
      hm_decl_cert_ledger (hm_cert_owner_law rhs :: owner_tail)
        (hm_cert_uses [] :: old_caps)).
    { constructor; [exact OldLedger|]. intros u []. }
    destruct (hm_decl_cert_ledger_prefix_empty owner_prefix _ _ BaseLedger)
      as [FullLedger Suffix].
    assert (Owner : nth_error owners i = Some (hm_cert_owner_law rhs)).
    { rewrite Owners, nth_error_app2 by lia.
      replace (i - length owner_prefix) with 0 by lia. reflexivity. }
    assert (SavedRhs : hm_decl_type_certificate
      (skipn (S i)
        (hm_decl_cert_empty_caps owner_prefix ++ hm_cert_uses [] :: old_caps))
      rhs t).
    { assert (Sizes : forall p, length (hm_decl_cert_empty_caps p) = length p).
      { intros p. induction p as [|[s|r] rest IH]; simpl; now try rewrite IH. }
      pose proof (Sizes owner_prefix) as Size.
      rewrite <- Length, skipn_app, skipn_all2 by lia.
      replace (S (length owner_prefix) -
        length (hm_decl_cert_empty_caps owner_prefix)) with 1 by lia.
      simpl. exact Rhs. }
    rewrite Owners in Owner.
    destruct (hm_decl_cert_ledger_record_law _ _ FullLedger i rhs t Owner SavedRhs)
      as [updated [_ [Ledger Var]]].
    exists updated. split; [now rewrite Owners|exact Var].
  - destruct e; simpl in Expr; try discriminate.
    injection Expr as BodyCode.
    destruct (Decode (start, level) ltac:(simpl; now left)) as [a A].
    destruct (Decode (S start, level) ltac:(simpl; right; now left)) as [b B].
    assert (T : t = TArrow a b).
     { apply (hm_decl_cert_code_injective names Inject).
      unfold equations_model in Model. simpl in Model.
      inversion Model as [|? ? Equation _]. simpl in Equation.
       rewrite TypeCode, Equation, (hm_decl_cert_code_arrow names Inject).
       simpl. unfold tarrow. simpl.
      now rewrite A, B. }
    subst t.
    assert (InnerModel : equations_model pi (hm_layout_work inner)).
    { unfold equations_model in *. simpl in Model. now inversion Model. }
    assert (InnerDecode : forall x, In x (hm_layout_slots inner) ->
       exists u, names u = pi x).
    { intros x X. apply Decode. simpl. now right; right. }
    destruct (IHCost names pi (hm_cert_owner_scheme (mono a) :: owners)
      e b Inject
      ltac:(constructor; [simpl; symmetry; exact A|exact Stack])
      BodyCode ltac:(simpl; exact B) InnerModel InnerDecode)
      as [caps [Ledger BodyCert]].
    inversion Ledger as [|s own tail Tail|]; subst.
    exists tail. split; [exact Tail|]. now apply hm_cert_lambda.
  - destruct e; simpl in Expr; try discriminate.
    injection Expr as FCode XCode.
    destruct (Decode (start, level) ltac:(simpl; now left)) as [input Input].
    assert (LeftModel : equations_model pi (hm_layout_work left)).
    { unfold equations_model in *. simpl in Model.
      now apply Forall_app in Model as [L R]. }
    assert (RightModel : equations_model pi (hm_layout_work right)).
    { unfold equations_model in *. simpl in Model.
      now apply Forall_app in Model as [L R]. }
    assert (LeftDecode : forall v, In v (hm_layout_slots left) ->
       exists q, names q = pi v).
    { intros v V. apply Decode. simpl. right. apply in_or_app. now left. }
    assert (RightDecode : forall v, In v (hm_layout_slots right) ->
       exists q, names q = pi v).
    { intros v V. apply Decode. simpl. right. apply in_or_app. now right. }
     assert (FnType : names (TArrow input t) =
      Terms.instance pi (tarrow (LVar (start, level)) typ)).
     { rewrite (hm_decl_cert_code_arrow names Inject).
       unfold tarrow. simpl. now rewrite Input, TypeCode. }
    destruct (IHCost1 names pi owners e1 (TArrow input t) Inject Stack FCode
      FnType LeftModel LeftDecode) as [lc [LL FC]].
    destruct (IHCost2 names pi owners e2 input Inject Stack XCode
      ltac:(simpl; exact Input) RightModel RightDecode) as [rc [RL XC]].
    exact (hm_decl_cert_ledger_apply owners lc rc e1 e2 input t LL RL FC XC).
  - destruct e; simpl in Expr; try discriminate.
    injection Expr as LCode RCode.
    destruct (Decode (start, level) ltac:(simpl; now left)) as [ta A].
    destruct (Decode (S start, level) ltac:(simpl; right; now left)) as [tb B].
    assert (T : t = TPair ta tb).
     { apply (hm_decl_cert_code_injective names Inject).
      unfold equations_model in Model. simpl in Model.
      inversion Model as [|? ? Equation _]. simpl in Equation.
       rewrite TypeCode, Equation, (hm_decl_cert_code_pair names Inject).
       simpl. unfold tpair. simpl.
      now rewrite A, B. }
    subst t.
    assert (LeftModel : equations_model pi (hm_layout_work left)).
    { unfold equations_model in *. simpl in Model.
      inversion Model as [|? ? _ Tail]. now apply Forall_app in Tail as [L R]. }
    assert (RightModel : equations_model pi (hm_layout_work right)).
    { unfold equations_model in *. simpl in Model.
      inversion Model as [|? ? _ Tail]. now apply Forall_app in Tail as [L R]. }
    assert (LeftDecode : forall v, In v (hm_layout_slots left) ->
       exists q, names q = pi v).
    { intros v V. apply Decode. simpl. right. right. apply in_or_app. now left. }
    assert (RightDecode : forall v, In v (hm_layout_slots right) ->
       exists q, names q = pi v).
    { intros v V. apply Decode. simpl. right. right. apply in_or_app. now right. }
    destruct (IHCost1 names pi owners e1 ta Inject Stack LCode
      ltac:(simpl; exact A) LeftModel LeftDecode) as [lc [LL LC]].
    destruct (IHCost2 names pi owners e2 tb Inject Stack RCode
      ltac:(simpl; exact B) RightModel RightDecode) as [rc [RL RC]].
    exact (hm_decl_cert_ledger_pair owners lc rc e1 e2 ta tb LL RL LC RC).
  - destruct e; simpl in Expr; try discriminate.
    injection Expr as RhsCode BodyCode. subst value.
    destruct (Decode (start, S level) ltac:(simpl; now left)) as [initial Initial].
    assert (FirstModel : equations_model pi (hm_layout_work first)).
    { unfold equations_model in *. simpl in Model.
      now apply Forall_app in Model as [L R]. }
    assert (SecondModel : equations_model pi (hm_layout_work second)).
    { unfold equations_model in *. simpl in Model.
      now apply Forall_app in Model as [L R]. }
    assert (FirstDecode : forall v, In v (hm_layout_slots first) ->
       exists q, names q = pi v).
    { intros v V. apply Decode. simpl. right. apply in_or_app. now left. }
    assert (SecondDecode : forall v, In v (hm_layout_slots second) ->
       exists q, names q = pi v).
    { intros v V. apply Decode. simpl. right. apply in_or_app. now right. }
    destruct (IHCost1 names pi owners e1 initial Inject Stack eq_refl
      ltac:(simpl; exact Initial) FirstModel FirstDecode) as [fc [FL RhsCert]].
    destruct (IHCost2 names pi (hm_cert_owner_law e1 :: owners) e2 t Inject
      ltac:(constructor; exact Stack) BodyCode TypeCode SecondModel SecondDecode)
      as [bc [BL BodyCert]].
    inversion BL as [| |rhs uses owners' tail Tail Uses]; subst.
    destruct (hm_decl_cert_ledgers_merge_exists owners fc tail FL Tail)
      as [merged [Merge MergedLedger]].
    destruct (hm_decl_cert_merge_inclusions fc tail merged Merge) as [FInc BInc].
    assert (MergedRhs : hm_decl_type_certificate merged e1 initial).
    { eapply hm_decl_certificate_monotone; eauto. }
    assert (MergedBody :
      hm_decl_type_certificate (hm_cert_uses uses :: merged) e2 t).
    { eapply hm_decl_certificate_monotone; [exact BodyCert|].
      constructor; [intros q Q; exact Q|exact BInc]. }
    assert (MergedOwner :
      hm_decl_cert_ledger (hm_cert_owner_law e1 :: owners)
        (hm_cert_uses uses :: merged)).
    { constructor; [exact MergedLedger|]. intros q Q.
      eapply hm_decl_certificate_monotone; [now apply Uses|exact BInc]. }
    exists merged. split; [exact MergedLedger|].
    eapply hm_decl_certificate_close_let; eauto.
Qed.

(** Реестр, состоящий только из исходных фактных владельцев, не содержит
    искусственных законов и в точности совпадает со схемами Γ. *)
Lemma hm_decl_cert_ledger_initial_caps : forall g caps,
  hm_decl_cert_ledger (map hm_cert_owner_scheme g) caps ->
  caps = map hm_cert_scheme g.
Proof.
  induction g as [|s rest IH]; intros caps Ledger; simpl in *.
  - inversion Ledger. reflexivity.
  - inversion Ledger as [|s' owners' caps' Tail|]; subst.
    simpl. f_equal. now apply IH.
Qed.

(** Структурный layout исходного фактного стека отражается в декларативную
    типизацию после построения одной модели и единого декодирования слотов.
    Соответствие фактных кадров схемам остаётся явно заданным свойством
    стека; ранговый вывод и его несортированные свидетели сюда не входят. *)
Theorem hm_decl_cost_initial_fold :
  forall frames e t names pi g target start level out cost,
   hm_decl_cert_type_code names ->
  hm_decl_cost_owner_stack names pi frames (map hm_cert_owner_scheme g) ->
  hm_layout_cost frames (encode_expr e) target start level out cost ->
   names t = Terms.instance pi target ->
  equations_model pi (hm_layout_work out) ->
  (forall x, In x (hm_layout_slots out) ->
     exists a, names a = pi x) ->
  hm_has_type g e t.
Proof.
  intros frames e t names pi g target start level out cost Inject Stack Cost
    TypeCode Model Decode.
  destruct (hm_decl_cost_certificate_extract frames (encode_expr e) target
    start level out cost Cost names pi (map hm_cert_owner_scheme g) e t
    Inject Stack eq_refl TypeCode Model Decode) as [caps [Ledger Certificate]].
  rewrite (hm_decl_cert_ledger_initial_caps g caps Ledger) in Certificate.
  now apply hm_decl_certificate_initial_sound.
Qed.
