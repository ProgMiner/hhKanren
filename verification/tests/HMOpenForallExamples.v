From Stdlib Require Import List Lia.
From Stdlib Require Arith.Cantor.
Import ListNotations.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.RuleTranslation
  Rule.Search.RuleSearch Rule.RuleTranslationContext
  Rule.Search.Invariants.RuleSearchInvariants
  HM.Program.HMProgram HM.Declarative.HMDeclarativeSyntax
  HM.Lexical.HMLexical
  HM.Positions.HMPositionsRawContext
  HM.Declarative.HMDeclarativeTyping HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeTypeEncoding HM.Declarative.HMDeclarativeKripke
  HM.Declarative.HMDeclarativeEquivalence
  HM.Declarative.HMDeclarativeTypeCodec
  HM.Declarative.HMDeclarativeForallEquivalence
  tests.HMDeclarativeOpenSpecializations.
Require Import
  tests.HMDeclarativeCanonicalContext
  tests.HMOpenForallEnvironment.
Require Import HM.Lexical.HMLexicalSuppliedFrames.

(** * Примеры буквального всеобщего запроса *)

(** Первые два идентификатора зарезервированы для дырок уровня ноль. *)
Local Definition example_state : state :=
  {| store := StoreImpl.empty; next_id := 2 |}.

(** Корректность корня при пустом хранилище сводится к области цели. *)
Local Lemma example_root : forall k e t,
   RuleFormulas.goal_wf 2 0 (hm_open_forall_query k e hnil t) ->
   RuleSearch.leaf_wf hm_context closed_environment 0
     (hm_open_forall_query k e hnil t) example_state.
Proof.
  intros k e t G.
  unfold RuleSearch.leaf_wf, RuleSearch.state_wf, fresh_state, store_below,
    store_normalizes, scoped_store.
  simpl. split.
  - split.
    + intros x v H. rewrite StoreImpl.lookup_empty in H. discriminate.
    + split; intros x v H; rewrite StoreImpl.lookup_empty in H; discriminate.
  - split.
    + unfold hm_context, hm_program, RuleFormulas.context_wf,
        RuleFormulas.closure_wf.
      simpl. repeat (constructor; [split; [intros []|simpl; tauto]|]).
      constructor.
    + split; [intros []|exact G].
Qed.

(** Любая подстановка удовлетворяет пустому начальному хранилищу. *)
Local Lemma example_model : forall rho, store_model rho (store example_state).
Proof.
  intros rho x t H. simpl in H.
  rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** Пустой префикс представляет пустое окружение при любой подстановке. *)
Local Lemma example_nil_representation : forall rho,
  hm_open_context_representation rho hnil [] [] [].
Proof.
  intro rho. apply (hm_open_context_provided_representation rho hnil [] []);
    [constructor|reflexivity|reflexivity|intros x []].
Qed.

(** Каноническое декларативное имя жёсткого листа. *)
Local Definition example_rigid i l : hm_type :=
  TVar (Cantor.to_nat (S (2 * i), l)).

(** Декларативное имя восстанавливает любой жёсткий лист без переименования. *)
Local Lemma example_rigid_code : forall i l,
  hm_open_eigen_encode_type (example_rigid i l) = Terms.EVar (i, l).
Proof.
  intros i l. unfold example_rigid, hm_open_eigen_encode_type.
  cbn [encode_type Terms.subst_logical]. rewrite Cantor.cancel_of_to.
  apply hm_open_eigen_leaf_rigid.
Qed.

(** Кодирование стрелки применяется к обоим подтипам. *)
Local Lemma example_arrow_code : forall A B,
  hm_open_eigen_encode_type (TArrow A B) =
    tarrow (hm_open_eigen_encode_type A) (hm_open_eigen_encode_type B).
Proof. reflexivity. Qed.

(** Кодирование пары применяется к обоим подтипам. *)
Local Lemma example_pair_code : forall A B,
  hm_open_eigen_encode_type (TPair A B) =
    tpair (hm_open_eigen_encode_type A) (hm_open_eigen_encode_type B).
Proof. reflexivity. Qed.

(** Одно выражение реализует [forall a. a -> u -> a]. *)
Local Definition example_const : hm_expr :=
  ELam (ELam (HMDeclarativeSyntax.EVar 1)).

(** Одна подстановка заполняет выражение и старую дыру типа. Второй образ
    — нижнее eigen-имя с тем же числовым идентификатором, что у будущего
    параметра, но с другим уровнем. *)
Local Definition example_fill (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then encode_expr example_const
  else if variable_eq_dec x (1, 0) then Terms.EVar (2, 0)
  else LVar x.

(** Выражение не содержит имён FOHH, а свободный жёсткий лист — уровня ноль. *)
Local Lemma example_fill_scoped : scoped_instance example_fill.
Proof.
  intros x. unfold example_fill.
  destruct (variable_eq_dec x (0, 0)) as [->|NE]; [simpl; tauto|].
  destruct (variable_eq_dec x (1, 0)) as [->|NE']; simpl; lia.
Qed.

(** В шаблоне [forall a. a -> u -> a] только [a] связан квантором. *)
Local Definition example_const_type : term (option Empty_set) :=
  tarrow (BVar None) (tarrow (LVar (1, 0)) (BVar None)).

(** Общезначимость буквального [GForall] и фактическое население каждой
    трассы не требуют, чтобы нижний образ [rho] укладывался в старый
    диапазон идентификаторов. Требуется сохранение уровня. *)
Example hm_open_forall_const_with_old_type_hole :
  let e : runtime_term := LVar (0, 0) in
  let t := example_const_type in
   let g := hm_open_forall_query 1 e hnil t in
  let c := RuleSearch.RRunning (RuleSearch.RLeaf hm_context
    closed_environment 0 g example_state) in
  Terms.subst_logical example_fill e = encode_expr example_const /\
  Terms.subst_logical example_fill (hm_open_forall_type 1 0 example_state t) =
    tarrow (Terms.EVar (2, 1))
      (tarrow (Terms.EVar (2, 0)) (Terms.EVar (2, 1))) /\
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal g) example_fill /\
  (exists tr, RuleSearch.executes c tr) /\
  (forall tr, RuleSearch.executes c tr ->
     exists out, in_stream (RuleSearch.RAnswer out) tr /\
       represents_below (next_id example_state) example_fill out).
Proof.
  cbn zeta.
  assert (W : RuleSearch.leaf_wf hm_context closed_environment 0
     (hm_open_forall_query 1 (LVar (0, 0)) hnil example_const_type)
     example_state).
  { apply example_root. simpl. repeat split; lia. }
  assert (D : hm_open_forall_declarative_instance 1 (LVar (0, 0))
    example_const_type [] 0 example_state example_fill).
  { exists example_const,
      (TArrow (example_rigid 2 1)
        (TArrow (example_rigid 2 0) (example_rigid 2 1))).
    split; [reflexivity|]. split.
    - rewrite !example_arrow_code, !example_rigid_code. reflexivity.
    - apply HT_Lam, HT_Lam. eapply HT_Var; [reflexivity|].
      apply instance_mono. reflexivity. }
  do 2 (split; [reflexivity|]).
  split.
  - exact (proj2 (proj1 (hm_open_forall_declarative_instance_iff_kripke
      _ [] _ hnil _ [] [] _ _ _ (example_nil_representation _) W
      example_fill_scoped) D)).
  - split.
    + pose proof (leaf_future_ready _ _ _ _ _ _ W) as Ready.
      eexists. exact (RuleSearch.ready_trace_executes
        (RuleSearch.RRunning (RuleSearch.RLeaf hm_context closed_environment
           0 (hm_open_forall_query 1 (LVar (0, 0)) hnil example_const_type)
          example_state)) Ready).
      + exact (proj2 (proj1 (hm_open_forall_declarative_instance_iff_answer
          _ [] _ hnil _ [] [] _ _ (proj1 (proj2 (proj1 W))) _
          (hm_supplied_frames_of_stack _ _ hm_supplied_empty)
          (example_nil_representation _) W
          (example_model _) example_fill_scoped) D)).
Qed.

(** [forall a. a -> a]: тождественная функция одна и та же для всех
    значений параметра. Здесь используется мост от всех HM-оценок к
    общезначимости буквального [GForall]. *)
Example hm_open_forall_identity :
  let E := ELam (HMDeclarativeSyntax.EVar 0) in
  let t : term (option Empty_set) := tarrow (BVar None) (BVar None) in
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal
       (hm_open_forall_query 1 (encode_expr E) hnil t)) (fun x => LVar x).
Proof.
  cbn zeta.
  set (E := ELam (HMDeclarativeSyntax.EVar 0)).
  set (t := (tarrow (BVar None) (BVar None) : term (option Empty_set))).
  assert (W : RuleSearch.leaf_wf hm_context closed_environment 0
     (hm_open_forall_query 1 (encode_expr E) hnil t) example_state)
    by (apply example_root; simpl; tauto).
  assert (Code : Terms.subst_logical (fun x => LVar x)
    (hm_open_forall_type 1 0 example_state t) =
    hm_open_eigen_encode_type
      (TArrow (example_rigid 2 1) (example_rigid 2 1))).
  { rewrite example_arrow_code, !example_rigid_code. reflexivity. }
  apply (proj2 (hm_open_forall_kripke_iff_all_type_values _ _ _ E _ _ _ _
    W scoped_identity (subst_logical_identity (encode_expr E)) Code)).
  intros logical eigen. apply HT_Lam. eapply HT_Var; [reflexivity|].
  apply instance_mono. reflexivity.
Qed.

(** Два разных связанных имени: внешний [Some None], внутренний [None]. *)
Local Definition example_two_type : term (option (option Empty_set)) :=
  let a := BVar (Some None) in
  let b := BVar None in
  tarrow a (tarrow b (tpair b a)).

(** Одно выражение работает для независимо выбранных [a] и [b].
    Проверяем также порядок выделения eigen-имён. *)
Example hm_open_forall_two_binders :
  let E := ELam (ELam (EPair (HMDeclarativeSyntax.EVar 0)
    (HMDeclarativeSyntax.EVar 1))) in
  let e := encode_expr E in
  let t := example_two_type in
  hm_open_forall_type 2 0 example_state t =
    tarrow (Terms.EVar (2, 1)) (tarrow (Terms.EVar (3, 2))
      (tpair (Terms.EVar (3, 2)) (Terms.EVar (2, 1)))) /\
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal
       (hm_open_forall_query 2 e hnil t)) (fun x => LVar x).
Proof.
  cbn zeta. split; [reflexivity|].
  assert (W : RuleSearch.leaf_wf hm_context closed_environment 0
    (hm_open_forall_query 2 (encode_expr (ELam (ELam (EPair
       (HMDeclarativeSyntax.EVar 0) (HMDeclarativeSyntax.EVar 1))))) hnil
      example_two_type) example_state)
    by (apply example_root; simpl; tauto).
  refine (proj2 (proj1 (hm_open_forall_declarative_instance_iff_kripke
    _ [] _ hnil _ [] [] _ _ _ (example_nil_representation _) W
    scoped_identity) _)).
  exists (ELam (ELam (EPair (HMDeclarativeSyntax.EVar 0)
    (HMDeclarativeSyntax.EVar 1)))),
    (TArrow (example_rigid 2 1) (TArrow (example_rigid 3 2)
      (TPair (example_rigid 3 2) (example_rigid 2 1)))).
  split; [reflexivity|]. split.
  - rewrite !example_arrow_code, example_pair_code, !example_rigid_code.
    reflexivity.
  - apply HT_Lam, HT_Lam, HT_Pair; eapply HT_Var; [reflexivity| |reflexivity|];
      apply instance_mono; reflexivity.
Qed.

(** Тождественная функция декларативно типизируется только стрелкой
    с одинаковыми областью и кообластью. *)
Local Lemma example_identity_shape : forall T,
  hm_has_type [] (ELam (HMDeclarativeSyntax.EVar 0)) T ->
  exists A, T = TArrow A A.
Proof.
  intros T Typ. inversion Typ; subst.
  match goal with
  | H : hm_has_type _ (HMDeclarativeSyntax.EVar 0) _ |- _ =>
      inversion H; subst
  end.
  match goal with
  | H : nth_error [mono _] 0 = Some _ |- _ => inversion H; subst
  end.
  match goal with
  | H : HMDeclarativeSyntax.instance (mono _) _ |- _ =>
      apply instance_mono in H; subst
  end.
  eauto.
Qed.

(** Тождественное выражение не решает [forall a. a -> u], если [u]
    появилась до квантора. Для решения пришлось бы подставить за старую
    дыру свежий параметр уровня один, что запрещено для любой [rho]. *)
Example hm_open_forall_no_capture :
  let e := encode_expr (ELam (HMDeclarativeSyntax.EVar 0)) in
  let t : term (option Empty_set) := tarrow (BVar None) (LVar (1, 0)) in
  forall rho, scoped_instance rho ->
    ~ hm_open_forall_declarative_instance 1 e t [] 0 example_state rho.
Proof.
  cbn zeta. intros rho Scoped [E [T [Expr [Code Typ]]]].
  change (encode_expr (ELam (HMDeclarativeSyntax.EVar 0)) = encode_expr E)
    in Expr.
  apply encode_expr_injective in Expr. subst E.
  destruct (example_identity_shape _ Typ) as [A ->].
  rewrite example_arrow_code in Code.
  change (tarrow (Terms.EVar (2, 1)) (rho (1, 0)) =
    tarrow (hm_open_eigen_encode_type A) (hm_open_eigen_encode_type A)) in Code.
  apply hm_tarrow_injective in Code as [Left Right].
  pose proof (Scoped (1, 0)) as Low. rewrite Right, <- Left in Low.
  simpl in Low. lia.
Qed.

(** Схема [∀a. a × rigid] сохраняет свободный жёсткий лист, совпадающий
    с лексическим ключом кадра. *)
Local Definition example_supplied_scheme : hm_scheme :=
  {| scheme_bound := [0];
     scheme_body := TPair (TVar 0) (example_rigid 1 0);
     scheme_bound_nodup := ltac:(constructor; [intros []|constructor]) |}.

(** Предоставленный кадр связан с ключом уровня ноль. *)
Local Definition example_supplied_frame :=
  hm_open_context_scheme_frame (1, 0) example_supplied_scheme.

(** В теле внешнего телескопа связан только первый компонент пары. *)
Local Definition example_supplied_type : term (option Empty_set) :=
  tpair (BVar None) (Terms.EVar (1, 0)).

(** Аргумент среды — дыра, раскрываемая уже входным хранилищем. *)
Local Definition example_supplied_state : state :=
  {| store := StoreImpl.set (0, 0) (hm_names [(1, 0)]) StoreImpl.empty;
     next_id := 2 |}.

(** Единственная видимая связь ведёт к списку из одного ключа. *)
Local Lemma example_supplied_lookup : forall x t,
  StoreImpl.lookup x (store example_supplied_state) = Some t ->
  x = (0, 0) /\ t = hm_names [(1, 0)].
Proof.
  intros x t H. cbn [example_supplied_state store] in H.
  destruct (variable_eq_dec x (0, 0)) as [->|NE].
  - rewrite StoreImpl.lookup_set_eq in H. now injection H as <-.
  - rewrite StoreImpl.lookup_set_neq, StoreImpl.lookup_empty in H
      by exact NE. discriminate.
Qed.

(** Нормальная форма дыры окружения — список из одного ключа. *)
Local Lemma example_supplied_names_normal :
  normal (store example_supplied_state) (LVar (0, 0))
    (hm_names [(1, 0)]).
Proof.
  eapply normal_bound; [apply StoreImpl.lookup_set_eq|].
  cbn [hm_names hcons hnil].
  repeat first [eapply Normal_pair; [constructor| |]
    | apply Normal_eigen; constructor | apply Normal_constant; constructor].
Qed.

(** Место внешней схемы и место раскрываемой дыры не добавляются
    телескопом; новый параметр [2,1] не совпадает с ключом [1,0].
    Из типизации для заданного параметра получаем население каждой трассы,
    а из сортированного населения — существование декларативного типа. *)
Example hm_open_forall_supplied_polymorphic_variable :
  let local := [example_supplied_frame] in
  let gamma := [example_supplied_scheme] in
  let e := encode_expr (HMDeclarativeSyntax.EVar 0) in
  let env := LVar (0, 0) in
  let t := example_supplied_type in
  let g := hm_open_forall_query 1 e env t in
  let c := RuleSearch.RRunning (RuleSearch.RLeaf (local ++ hm_context)
    closed_environment 0 g example_supplied_state) in
  exists N : store_normalizes (store example_supplied_state),
    let rho := normal_substitution (store example_supplied_state) N in
    (exists tr, RuleSearch.executes c tr) /\
    (forall tr, RuleSearch.executes c tr ->
      exists out, in_stream (RuleSearch.RAnswer out) tr /\
        represents_below (next_id example_supplied_state) rho out) /\
    hm_open_forall_declarative_instance 1 e t gamma 0 example_supplied_state rho.
Proof.
  cbn zeta.
  assert (N : store_normalizes (store example_supplied_state)).
  { intros x t H. apply example_supplied_lookup in H as [-> ->].
    eexists. exact example_supplied_names_normal. }
  exists N.
  set (rho := normal_substitution (store example_supplied_state) N).
  assert (Names : Terms.subst_logical rho (LVar (0, 0)) = hm_names [(1, 0)]).
  { apply (proj1 (normal_iff_normal_form _ N _ _)).
    exact example_supplied_names_normal. }
  assert (S : scoped_store (store example_supplied_state)).
  { intros x t H. apply example_supplied_lookup in H as [-> ->].
    simpl. intuition lia. }
  assert (W : RuleSearch.leaf_wf ([example_supplied_frame] ++ hm_context)
    closed_environment 0 (hm_open_forall_query 1
      (encode_expr (HMDeclarativeSyntax.EVar 0)) (LVar (0, 0))
      example_supplied_type)
    example_supplied_state).
  { split; [|split; [|split; [intros []|simpl; intuition lia]]].
    - split; [|now split].
      intros x t H. apply example_supplied_lookup in H as [-> ->].
      unfold ids_below. simpl. intuition lia.
    - constructor; [split; [intros []|simpl; intuition lia]
      |apply hm_raw_program_wf]. }
  split.
  - eexists. exact (RuleSearch.ready_trace_executes
      (RuleSearch.RRunning (RuleSearch.RLeaf ([example_supplied_frame] ++
        hm_context) closed_environment 0 (hm_open_forall_query 1
        (encode_expr (HMDeclarativeSyntax.EVar 0)) (LVar (0, 0))
        example_supplied_type)
        example_supplied_state)) (leaf_future_ready _ _ _ _ _ _ W)).
  - assert (Unique : NoDup [(1, 0)]) by (constructor; [intros []|constructor]).
    pose proof (hm_open_context_canonical_supplied_frames [example_supplied_scheme]
      [(1, 0)] Unique eq_refl) as Stack.
    assert (Rep : hm_open_context_representation rho (LVar (0, 0))
        [example_supplied_frame] [example_supplied_scheme] [(1, 0)]).
    { apply (hm_open_context_provided_representation rho (LVar (0, 0))
        [example_supplied_scheme] [(1, 0)]).
      - exact Unique.
      - reflexivity.
      - exact Names.
      - intros x [<-|[]]. reflexivity. }
    pose proof (normal_substitution_is_model _ N) as Model.
    pose proof (normal_substitution_scoped _ N S) as Scoped.
    set (T := TPair (example_rigid 2 1) (example_rigid 1 0)).
    assert (TypeEq : Terms.subst_logical rho
      (hm_open_forall_type 1 0 example_supplied_state example_supplied_type) =
      hm_open_eigen_encode_type T).
    { unfold T. rewrite example_pair_code, !example_rigid_code. reflexivity. }
    pose proof (hm_open_forall_declarative_iff_answer 1 _ _ _ _ _ _ _
       0 example_supplied_state N rho Stack Rep TypeEq W Model Scoped)
      as Fixed.
    assert (D : exists E, Terms.subst_logical rho
      (encode_expr (HMDeclarativeSyntax.EVar 0)) = encode_expr E /\
      hm_has_type [example_supplied_scheme] E T).
    { exists (HMDeclarativeSyntax.EVar 0). split; [reflexivity|].
      eapply HT_Var; [reflexivity|].
      exists [(0, example_rigid 2 1)]. reflexivity. }
    pose proof (proj1 Fixed D) as All.
    split; [exact All|].
    apply (proj2 (hm_open_forall_declarative_instance_iff_answer
       1 _ _ _ _ _ _ 0 example_supplied_state N rho Stack Rep W
      Model Scoped)).
    split; [rewrite TypeEq; apply hm_open_eigen_encode_sorted|exact All].
Qed.

(** Эта оценка раскрывает [env]; начальное хранилище остаётся пустым. *)
Local Definition example_supplied_env_target (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then hm_names [(1, 0)] else LVar x.

(** Внешний [forall] вводит параметр первого компонента. Затем [let]
    использует предоставленную схему в правой части и в продолжении.
    Список ключей нигде предварительно не записывается в хранилище. *)
Example hm_open_forall_supplied_let_with_free_env :
  let v := HMDeclarativeSyntax.EVar 0 in
  let E := ELet v v in
  let env := LVar (0, 0) in
  let ctx := [example_supplied_frame] ++ hm_context in
  let q := hm_open_forall_query 1 (encode_expr E) env example_supplied_type in
  let c := RuleSearch.RRunning
    (RuleSearch.RLeaf ctx closed_environment 0 q example_state) in
  (exists tr, RuleSearch.executes c tr) /\
  forall tr, RuleSearch.executes c tr ->
  exists out, in_stream (RuleSearch.RAnswer out) tr /\
    represents_below (next_id example_state) example_supplied_env_target out.
Proof.
  intros v E env ctx q c.
  assert (W : RuleSearch.leaf_wf ctx closed_environment 0 q example_state).
  { split.
    - split.
      + intros x t H. simpl in H.
        rewrite StoreImpl.lookup_empty in H. discriminate.
      + split; intros x t H; simpl in H;
          rewrite StoreImpl.lookup_empty in H; discriminate.
    - split.
      + constructor; [split; [intros []|simpl; intuition lia]
          |apply hm_raw_program_wf].
      + split; [intros []|simpl; intuition lia]. }
  assert (Scoped : scoped_instance example_supplied_env_target).
  { intros x. unfold example_supplied_env_target.
    destruct (variable_eq_dec x (0, 0)) as [->|_]; simpl; intuition lia. }
  assert (Unique : NoDup [(1, 0)]) by (constructor; [intros []|constructor]).
  pose proof (hm_open_context_canonical_supplied_frames [example_supplied_scheme]
    [(1, 0)] Unique eq_refl) as Stack.
  assert (Rep : hm_open_context_representation example_supplied_env_target
    env [example_supplied_frame] [example_supplied_scheme] [(1, 0)]).
  { apply (hm_open_context_provided_representation example_supplied_env_target
      env [example_supplied_scheme] [(1, 0)]);
      [exact Unique|reflexivity|reflexivity|].
    intros x [<-|[]]. reflexivity. }
  set (T := TPair (example_rigid 2 1) (example_rigid 1 0)).
  assert (TypeEq : Terms.subst_logical example_supplied_env_target
      (hm_open_forall_type 1 0 example_state example_supplied_type) =
    hm_open_eigen_encode_type T).
  { unfold T. rewrite example_pair_code, !example_rigid_code. reflexivity. }
  split.
  - eexists. exact (RuleSearch.ready_trace_executes c
      (leaf_future_ready _ _ _ _ _ _ W)).
  - apply (proj1 (hm_open_forall_declarative_iff_answer 1
      [example_supplied_frame] (encode_expr E) env example_supplied_type
      [example_supplied_scheme] T [(1, 0)] 0 example_state
      (proj1 (proj2 (proj1 W))) example_supplied_env_target
      Stack Rep TypeEq W (example_model _) Scoped)).
    exists E. split; [reflexivity|]. unfold E.
    eapply HT_Let with (a := scheme_body example_supplied_scheme).
    + eapply HT_Var; [reflexivity|apply instance_body].
    + eapply HT_Var; [reflexivity|].
      exists [(0, example_rigid 2 1)]. reflexivity.
Qed.

(** Сортированность результата и представимость предоставленных схем
    связывают представляющий ответ с декларативной типизацией в [gamma]. *)
Theorem hm_open_forall_declarative_instance_iff_trace :
  forall k local e env t gamma keys level s (N : store_normalizes (store s))
    rho tr,
  hm_supplied_frames keys local ->
  hm_open_context_representation rho env local gamma keys ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
    (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s)) tr ->
  (hm_open_forall_declarative_instance k e t gamma level s rho <->
   hm_type_code (fun _ => True)
     (Terms.subst_logical rho (hm_open_forall_type k level s t)) /\
   exists out, in_stream (RuleSearch.RAnswer out) tr /\
     represents_below (next_id s) rho out).
Proof.
  intros k local e env t gamma keys level s N rho tr Stack Rep W Model
    Scoped Run.
  rewrite (hm_open_forall_declarative_instance_iff_kripke _ _ _ _ _ _ _ _ _ _
    Rep W Scoped).
  exact (and_iff_compat_l _
    (hm_open_forall_kripke_valid_iff_represented_trace k local e env t keys
      level s N rho tr Stack (proj1 Rep) W Model Scoped Run)).
Qed.

Print Assumptions hm_open_forall_image_independent.
Print Assumptions hm_open_forall_env_fresh.
Print Assumptions hm_open_forall_env_injective.
Print Assumptions hm_open_forall_atomic_root.
Print Assumptions hm_open_forall_kripke_open.
Print Assumptions hm_open_forall_kripke_valid_iff_represented_trace.
Print Assumptions hm_open_forall_kripke_valid_iff_represented_answer.
Print Assumptions hm_open_forall_declarative_instance_iff_kripke.
Print Assumptions hm_open_forall_kripke_iff_all_type_values.
Print Assumptions hm_open_forall_declarative_instance_iff_trace.
Print Assumptions hm_open_forall_declarative_iff_answer.
Print Assumptions hm_open_forall_declarative_instance_iff_answer.
Print Assumptions hm_open_forall_const_with_old_type_hole.
Print Assumptions hm_open_forall_identity.
Print Assumptions hm_open_forall_two_binders.
Print Assumptions hm_open_forall_no_capture.
Print Assumptions hm_open_forall_supplied_polymorphic_variable.
Print Assumptions hm_open_forall_supplied_let_with_free_env.
