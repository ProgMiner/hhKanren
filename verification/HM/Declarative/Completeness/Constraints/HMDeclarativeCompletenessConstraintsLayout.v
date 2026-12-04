From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Pure.PureFormulas Unification.UnificationEquations
  HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Declarative.HMDeclarativeTypeEncoding HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeContext
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRepair.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.

(** * Сортировка уравнений раскладки HM

    Типовой шаблон отличает связанный слот схемы от жёсткого ключа
    факта. Он нужен, чтобы выделить типовые уравнения раскладки,
    к которым применимо сортирующее стирание модели. *)

(** ** Типовые шаблоны и открытие фактных телескопов *)

(** Типовой шаблон допускает связанные имена для открытия схемы, но не
    допускает eigen-листья или произвольные конструкторы. *)
Inductive hm_decl_type_template (B : Type) : term B -> Prop :=
| hm_dtt_logic : forall x, hm_decl_type_template B (LVar x)
| hm_dtt_bound : forall b, hm_decl_type_template B (BVar b)
| hm_dtt_int : hm_decl_type_template B tint
| hm_dtt_bool : hm_decl_type_template B tbool
| hm_dtt_arrow : forall a b,
    hm_decl_type_template B a -> hm_decl_type_template B b ->
    hm_decl_type_template B (tarrow a b)
| hm_dtt_pair : forall a b,
    hm_decl_type_template B a -> hm_decl_type_template B b ->
    hm_decl_type_template B (tpair a b).

(** Код любого декларативного типа является допустимым шаблоном. *)
Lemma hm_decl_encoded_template : forall B names t,
  hm_decl_type_template B (lift_runtime (encode_type names t)).
Proof.
  intros B names t. induction t; simpl.
  - constructor.
  - constructor.
  - constructor.
  - unfold tarrow in *. simpl. constructor; assumption.
  - unfold tpair in *. simpl. constructor; assumption.
Qed.

(** Закрытие переменной сохраняет типовой шаблон при произвольной глубине
    телескопа и произвольном переносе связанных имён. *)
Lemma hm_decl_template_close : forall B (t : term B),
  hm_decl_type_template B t -> forall x sh ms,
  hm_decl_type_template (option B) (RD.closeTerm x sh ms t).
Proof.
  unfold RuleClosing.closeTerm.
  intros B t Template. induction Template; intros x0 sh ms; simpl.
  - destruct (variable_eq_dec x x0); constructor.
  - constructor.
  - constructor.
  - constructor.
  - unfold tarrow in *. simpl. constructor; auto.
  - unfold tpair in *. simpl. constructor; auto.
Qed.

(** Атом связывания и телескоп кванторов с типовым шаблоном. Ключ не
    ограничивается здесь, поскольку он не является частью типа. *)
Inductive hm_decl_template_fact : forall B, RF.clause B -> Prop :=
| hm_dtf_atom : forall B key typ,
    hm_decl_type_template B typ ->
    hm_decl_template_fact B (RF.DAtom hm_binding (Con key typ))
| hm_dtf_all : forall B d,
    hm_decl_template_fact (option B) d ->
    hm_decl_template_fact B (RF.DForall d).

(** Закрытие сохраняет форму типизированного атомарного телескопа. *)
Lemma hm_decl_template_fact_close : forall B (d : RF.clause B),
  hm_decl_template_fact B d -> forall x sh ms,
  hm_decl_template_fact (option B) (RD.closeCen x sh ms d).
Proof.
  intros B d Fact. induction Fact; intros x sh ms; simpl.
  - constructor. now apply hm_decl_template_close.
  - constructor. apply IHFact.
Qed.

(** Закрытие конечного списка имён сохраняет типовой телескоп схемы. *)
Lemma hm_decl_template_fact_close_many : forall xs B (d : RF.clause B),
  hm_decl_template_fact B d -> hm_decl_template_fact B (RD.close_many xs d).
Proof.
  induction xs; intros B d Fact; [exact Fact|].
  unfold RD.close_many in *. simpl. constructor.
  apply hm_decl_template_fact_close. now apply IHxs.
Qed.

(** Если открытые связанные имена сортированы, инстанцирование типового
    шаблона также сортировано. *)
Lemma hm_decl_template_instantiate : forall B (t : term B),
  hm_decl_type_template B t -> forall env,
  (forall b, hm_type_code (fun _ => False) (env b)) ->
  hm_type_code (fun _ => False) (Terms.apply_bound_env env t).
Proof.
  intros B t T. induction T; intros env Env; simpl; try constructor; auto;
    unfold tarrow, tpair in *; simpl; constructor; auto.
Qed.

(** Структурное открытие типового телескопа даёт сортированный результат:
    все выделяемые свидетели являются логическими переменными. *)
Lemma hm_decl_template_fact_layout : forall B (d : RF.clause B),
  hm_decl_template_fact B d -> forall env key start level stop slots typ,
  (forall b, hm_type_code (fun _ => False) (env b)) ->
  hm_layout_fact (marked_translate_clause d) env key start level =
    Some (stop, slots, typ) ->
  hm_type_code (fun _ => False) typ.
Proof.
  intros B d Fact. induction Fact; intros env k start level stop slots result
    Env Run; simpl in Run.
  - destruct (Nat.eq_dec hm_binding hm_binding); [|contradiction].
    simpl in Run.
    destruct (Terms.apply_bound_env env key) as [x|x|x|c|a b]; try discriminate.
    destruct (variable_eq_dec x k); try discriminate.
    inversion Run; subst. now apply hm_decl_template_instantiate.
  - destruct (hm_layout_fact (marked_translate_clause d)
      (extend_environment (LVar (start, level)) env) k (S start) level)
      as [[[next tail] t]|] eqn:Inner; try discriminate.
    inversion Run; subst. eapply IHFact; [|exact Inner].
    intros [b|]; simpl; [apply Env|constructor].
Qed.

(** ** Сортировка кадров и порождённых уравнений *)

(** Мономорфный кадр содержит сортированный тип; фактный кадр обязан
    возвращать сортированный тип при структурном открытии телескопа.
    Сохранённый закон не содержит готового типа: его RHS анализируется
    рекурсивно в старом суффиксе стека. *)
Definition hm_decl_layout_frame_sorted (f : hm_constraint_frame) : Prop :=
  match f with
  | hm_cmono t => hm_type_code (fun _ => False) t
  | hm_cfact key c =>
      forall start level stop slots t,
        hm_layout_fact (marked_body c) (marked_env c) key start level =
          Some (stop, slots, t) ->
        hm_type_code (fun _ => False) t
  | hm_claw _ => True
  end.

(** Каждая представленная схема имеет сортированный фактный кадр.
    Кванторы схемы раскрываются свежими логическими слотами layout; никаких
    предположений о произвольной подстановке решения здесь нет. *)
Lemma hm_decl_represented_frame_sorted : forall names key s,
  hm_decl_layout_frame_sorted
    (hm_cfact key (marked_translate_closure
      (hm_decl_scheme_frame names key s))).
Proof.
  intros names key s start level stop slots typ Run.
  cbn [marked_translate_closure hm_decl_scheme_frame] in Run.
  eapply hm_decl_template_fact_layout; [| |exact Run].
  - apply hm_decl_template_fact_close_many.
    unfold binding_fact. constructor. apply hm_decl_encoded_template.
  - intros b. destruct b.
Qed.

(** Отображение представленных схем в фактные кадры сохраняет сортировку
    для любого списка схем и ключей; равенство длин здесь не требуется. *)
Lemma hm_decl_represented_stack_sorted : forall names g keys,
  Forall hm_decl_layout_frame_sorted
    (map (fun p => hm_cfact (snd p) (marked_translate_closure
      (hm_decl_scheme_frame names (snd p) (fst p)))) (combine g keys)).
Proof.
  intros names g. induction g as [|s g IH]; intros [|key keys]; simpl.
  - constructor.
  - constructor.
  - constructor.
  - constructor; [apply hm_decl_represented_frame_sorted|apply IH].
Qed.

(** Фактные замыкания данного стека в точности совпадают с переводом
    представленного лексического контекста, в том же порядке. *)
Lemma hm_decl_represented_stack_context : forall names g keys local,
  hm_decl_context_representation names g keys local ->
  map (fun p => marked_translate_closure
      (hm_decl_scheme_frame names (snd p) (fst p))) (combine g keys) =
    marked_translate_context local.
Proof.
  intros names g keys local [_ [_ Context]].
  subst local. unfold marked_translate_context. now rewrite map_map.
Qed.

(** Обе стороны каждого уравнения имеют сорт монотипа. *)
Definition hm_decl_layout_work_sorted (work : list equation) : Prop :=
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work.

(** Структурный layout порождает исключительно типовые уравнения при
    сортированном результате и сортированных лексических кадрах. В случае
    закона индукция использует именно сохранённый старый суффикс. *)
Theorem hm_decl_layout_cost_sorted :
  forall stack expr typ start level out cost,
  hm_layout_cost stack expr typ start level out cost ->
  Forall hm_decl_layout_frame_sorted stack ->
  hm_type_code (fun _ => False) typ ->
  hm_decl_layout_work_sorted (hm_layout_work out).
Proof.
  intros stack expr typ start level out cost Layout.
  induction Layout; intros Stack SortedType; unfold hm_decl_layout_work_sorted in *;
    simpl in *.
  - repeat constructor; assumption.
  - repeat constructor; assumption.
  - constructor; [|constructor]. split; [exact SortedType|].
    apply nth_error_In in H.
    apply Forall_forall with (x := hm_cmono u) in Stack; auto.
  - constructor; [|constructor]. split; [exact SortedType|].
    apply nth_error_In in H.
    apply Forall_forall with (x := hm_cfact key c) in Stack; auto.
    eapply Stack; eauto.
  - apply IHLayout; [|exact SortedType].
    apply Forall_app in Stack as [_ Tail]. inversion Tail; assumption.
  - constructor.
    + split; [exact SortedType|]. constructor; constructor.
    + apply IHLayout; [constructor; [constructor|exact Stack]|constructor].
  - apply Forall_app. split.
    + apply IHLayout1; [exact Stack|]. constructor; [constructor|exact SortedType].
    + apply IHLayout2; [exact Stack|constructor].
  - constructor.
    + split; [exact SortedType|]. constructor; constructor.
    + apply Forall_app. split.
      * apply IHLayout1; [exact Stack|constructor].
      * apply IHLayout2; [exact Stack|constructor].
  - apply Forall_app. split.
    + apply IHLayout1; [exact Stack|constructor].
    + apply IHLayout2; [constructor; [exact I|exact Stack]|exact SortedType].
Qed.

(** Та же классификация для общедоступного отношения без индекса стоимости. *)
Corollary hm_decl_layout_sorted :
  forall stack expr typ start level out,
  hm_layout_expr stack expr typ start level out ->
  Forall hm_decl_layout_frame_sorted stack ->
  hm_type_code (fun _ => False) typ ->
  hm_decl_layout_work_sorted (hm_layout_work out).
Proof.
  intros stack expr typ start level out [cost Layout] Stack SortedType.
  eapply hm_decl_layout_cost_sorted; eauto.
Qed.

(** ** Исправление общей модели раскладки *)

(** Если левая сторона добавленного уравнения выражения ground, а правая
    является её образом в исходной модели, уравнение сохраняется при
    совершенно произвольной новой модели. *)
Lemma hm_decl_ground_equation_preserved :
  forall e f rho sigma,
  hm_ground_expression e ->
  Terms.subst_logical rho e = f ->
  Terms.subst_logical sigma e = Terms.subst_logical sigma f.
Proof.
  intros e f rho sigma Ground Equal.
  rewrite (hm_ground_expression_instance e Ground rho) in Equal.
  subst f. reflexivity.
Qed.

(** Если канонический вход имеет типовой сорт на каждом имени, сортирующее
    исправление сохраняет его поточечное поглощение. Это условная лемма:
    произвольный вход FOHH, содержащий также выражения и окружения, ей не
    удовлетворяет автоматически. *)
Lemma hm_decl_repair_absorbs_sorted_input :
  forall rho alpha,
  (forall x, hm_type_code (fun _ => False) (alpha x)) ->
  guided_absorbs rho alpha ->
  guided_absorbs (fun x => hm_repair_type (rho x)) alpha.
Proof.
  intros rho alpha Sorted Abs x.
  rewrite <- (hm_repair_instance (alpha x) (Sorted x) rho).
  now rewrite Abs.
Qed.

(** Любая последующая одновременная подстановка сохраняет поглощение входа;
    это позволяет совместить исправление с конечным фильтром имён. *)
Lemma hm_decl_absorbs_postcompose : forall rho alpha delta,
  guided_absorbs rho alpha ->
  guided_absorbs (fun x => Terms.subst_logical delta (rho x)) alpha.
Proof.
  intros rho alpha delta Abs x. rewrite <- subst_logical_compose.
  now rewrite Abs.
Qed.

(** Сортировка уравнений layout позволяет исправить модель, не меняя
    значения выбранных типовых наблюдений. Логические имена в образах
    новой модели берутся только из значений этих наблюдений. Уравнение
    для кода выражения без runtime-переменных сохраняется отдельно:
    оно не типовое. *)
Theorem hm_decl_layout_repair_ground_model :
  forall stack expr typ start level out e f rho observations,
  hm_layout_expr stack expr typ start level out ->
  Forall hm_decl_layout_frame_sorted stack ->
  hm_type_code (fun _ => False) typ ->
  hm_ground_expression e ->
  Terms.subst_logical rho e = f ->
  Forall (hm_type_code (fun _ => False)) observations ->
  Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.subst_logical rho t)) observations ->
  equations_model rho (hm_layout_work out) ->
  scoped_instance rho ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    (forall x y, In y (term_logical_support (sigma x)) ->
      In y (flat_map
        (fun t => term_logical_support (Terms.subst_logical rho t)) observations)) /\
    equations_model sigma ((e, f) :: hm_layout_work out) /\
    (forall t, In t observations ->
      Terms.subst_logical sigma t = Terms.subst_logical rho t).
Proof.
  intros stack expr typ start level out e f rho observations Layout Stack
    TypeSorted Ground Equal Obs Results Model Scoped.
  assert (Work : hm_decl_layout_work_sorted (hm_layout_work out)).
  { eapply hm_decl_layout_sorted; eauto. }
  destruct (hm_repair_canonical_finite_model (hm_layout_work out)
    observations rho Work Obs Results Model Scoped)
    as [sigma [S [Sorted [Support [Equations Same]]]]].
  exists sigma. repeat split; auto.
  unfold equations_model in *. constructor; [|exact Equations].
  simpl. eapply hm_decl_ground_equation_preserved; eauto.
Qed.

(** Для лексического стека, буквально полученного из представленного Γ,
    сортировка кадров следует из кодирования схем, а не задаётся
    дополнительной гипотезой о существовании типового вывода. *)
Corollary hm_decl_represented_layout_repair :
  forall names g keys expr result start level out e f rho observations,
  hm_layout_expr
    (map (fun p => hm_cfact (snd p) (marked_translate_closure
      (hm_decl_scheme_frame names (snd p) (fst p)))) (combine g keys))
    expr (encode_type names result) start level out ->
  hm_ground_expression e ->
  Terms.subst_logical rho e = f ->
  Forall (hm_type_code (fun _ => False)) observations ->
  Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.subst_logical rho t)) observations ->
  equations_model rho (hm_layout_work out) ->
  scoped_instance rho ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    equations_model sigma ((e, f) :: hm_layout_work out) /\
    (forall t, In t observations ->
      Terms.subst_logical sigma t = Terms.subst_logical rho t).
Proof.
  intros names g keys expr result start level out e f rho observations
    Layout Ground Equal Obs Results Model Scoped.
  destruct (hm_decl_layout_repair_ground_model _ _ _ _ _ _ _ _ _ _
    Layout (hm_decl_represented_stack_sorted names g keys)
    (encode_type_sorted _ names result) Ground Equal Obs Results Model Scoped)
    as [sigma [S [Sorted [_ [Equations Same]]]]].
  exists sigma. auto.
Qed.
