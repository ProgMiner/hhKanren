From Stdlib Require Import List Arith Lia.
Require Import Terms Unification.Unification HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecode
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRelative
  HM.Declarative.HMDeclarativeTypeEncoding HM.Declarative.HMDeclarativeContext
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeInstance
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsPrincipal
  Pure.PureFormulas HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsObservation HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsModelInduction
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  Rule.Reduction.Ranked.RuleReductionRankedUniform Rule.Search.Freshness.RuleSearchFreshness.
Import ListNotations.

(** * Декодирование слотов с сохранением буквальных кодов *)

(** Если FOHH-подстановка фиксирует свободные имена произвольной схемы,
    а полученный тип точно декодируется, он является её декларативным
    экземпляром. Декодируются только реально встречающиеся связанные имена:
    вакуумным кванторам не требуются отсортированные свидетели. *)
Theorem hm_decl_factor_encoded_scheme_instance :
  forall names s result rho,
  (forall x y, names x = names y -> x = y) ->
  Terms.instance rho (encode_type names (scheme_body s)) =
    encode_type names result ->
  (forall x, In x (scheme_fv s) -> rho (names x) = LVar (names x)) ->
  HMDeclarativeSyntax.instance s result.
Proof.
  intros names s result rho Inject Equal Fixed.
  set (used := filter (fun x => existsb (Nat.eqb x) (scheme_bound s))
    (type_fv (scheme_body s))).
  destruct (hm_decl_finite_decoded_substitution (encode_type names)
    (fun x => rho (names x)) used)
    as [theta [Present Absent]].
  { intros x X. unfold used in X. apply filter_In in X as [InBody _].
    eapply hm_decl_principal_images_encoded_result; eauto. }
  assert (Agree : forall x, In x (type_fv (scheme_body s)) ->
    rho (names x) =
      encode_type names (instantiate_type (scheme_bound s) theta (TVar x))).
  { intros x X. simpl.
    destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E.
    - assert (Member : In x used).
      { unfold used. apply filter_In. auto. }
      destruct (Present x Member) as [a [Lookup Code]].
      now rewrite Lookup.
    - assert (Free : In x (scheme_fv s)).
      { apply scheme_fv_spec. split; [exact X|].
        intro B. apply hm_mem_spec in B. congruence. }
      now rewrite (Fixed x Free). }
  assert (Code : Terms.instance rho (encode_type names (scheme_body s)) =
    encode_type names (instantiate_type (scheme_bound s) theta (scheme_body s))).
  { now apply encode_type_instance_agree. }
  rewrite Equal in Code.
  apply (encode_type_injective names Inject) in Code.
  exists theta. unfold instantiate. symmetry. exact Code.
Qed.

(** Экземпляр FOHH сортированного принципиального типа, который фиксирует
    свободные имена Γ и имеет точно закодированный результат, является
    экземпляром стандартного HM-обобщения. Подстановка FOHH вне фактически
    используемых имён произвольна и не обязана сохранять сорт. *)
Theorem hm_decl_factor_encoded_gen_instance :
  forall names g principal result rho,
  (forall x y, names x = names y -> x = y) ->
  Terms.instance rho (encode_type names principal) = encode_type names result ->
  (forall x, In x (env_fv g) -> rho (names x) = LVar (names x)) ->
  HMDeclarativeSyntax.instance (Gen g principal) result.
Proof.
  intros names g principal result rho Inject Equal Fixed.
  destruct (hm_decl_finite_decoded_substitution (encode_type names)
    (fun x => rho (names x)) (gen_vars g principal))
    as [theta [Present Absent]].
  { intros x X. apply gen_vars_spec in X as [FV _].
    eapply hm_decl_principal_images_encoded_result; eauto. }
  assert (EnvFixed : forall x, In x (env_fv g) -> subst_lookup x theta = None).
  { intros x Env. apply Absent. intro InGen.
    apply gen_vars_spec in InGen. tauto. }
  assert (Agree : forall x, In x (type_fv principal) ->
    rho (names x) = encode_type names (type_subst theta (TVar x))).
  { intros x InType. simpl.
    destruct (in_dec Nat.eq_dec x (gen_vars g principal)) as [InGen|NotGen].
    - destruct (Present x InGen) as [t [Look Image]].
      rewrite Look. symmetry. exact Image.
    - assert (InEnv : In x (env_fv g)).
      { destruct (in_dec Nat.eq_dec x (env_fv g)); auto.
        exfalso. apply NotGen, gen_vars_spec. auto. }
      rewrite (EnvFixed x InEnv). simpl. now apply Fixed. }
  assert (Code : Terms.instance rho (encode_type names principal) =
      encode_type names (type_subst theta principal)).
  { now apply hm_decl_type_subst_encoded_agree. }
  rewrite Equal in Code.
  apply encode_type_injective in Code; [|exact Inject].
  subst result. now apply Gen_instance_subst.
Qed.

(** Одно относительное принципиальное решение задаёт одну схему [Gen Γ τ]
    для всех моделей системы с фиксированными портами окружения. Для каждой
    такой модели её закодированный результат является экземпляром этой
    схемы; конкретная остаточная подстановка может зависеть от модели. *)
Theorem hm_decl_relative_principal_gen_instance :
  forall names g work bound pi slot principal,
  (forall x y, names x = names y -> x = y) ->
  fst slot < bound ->
  pi slot = encode_type names principal ->
  (forall x, In x (env_fv g) ->
    fst (names x) < bound /\ pi (names x) = LVar (names x)) ->
  (forall model, scoped_instance model -> equations_model model work ->
    (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
    exists epsilon, scoped_instance epsilon /\
      forall x, fst x < bound ->
        model x = Terms.instance epsilon (pi x)) ->
  forall model result,
    scoped_instance model -> equations_model model work ->
    (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
    model slot = encode_type names result ->
    HMDeclarativeSyntax.instance (Gen g principal) result.
Proof.
  intros names g work bound pi slot principal Inject Slot Principal Ports
    Relative model result Scoped Model Env Result.
  destruct (Relative model Scoped Model Env) as [epsilon [_ Factor]].
  eapply hm_decl_factor_encoded_gen_instance; [exact Inject| |].
  - rewrite <- Principal, <- (Factor slot Slot). exact Result.
  - intros x X. destruct (Ports x X) as [Old Fixed].
    specialize (Factor (names x) Old). rewrite Fixed in Factor. simpl in Factor.
    rewrite <- Factor. now apply Env.
Qed.

(** Перестановка двух полных runtime-имён, включая их уровни;
    при совпадении аргументов она тождественна. *)
Definition hm_decl_swap_names (a b x : variable) : variable :=
  if variable_eq_dec x a then b
  else if variable_eq_dec x b then a else x.

(** Перестановка является инволюцией и потому не отождествляет имена. *)
Lemma hm_decl_swap_names_involutive : forall a b x,
  hm_decl_swap_names a b (hm_decl_swap_names a b x) = x.
Proof.
  intros a b x. unfold hm_decl_swap_names.
  repeat destruct (variable_eq_dec _ _); congruence.
Qed.

(** Инъективность перестановки не требует равенства функций. *)
Lemma hm_decl_swap_names_injective : forall a b x y,
  hm_decl_swap_names a b x = hm_decl_swap_names a b y -> x = y.
Proof.
  intros a b x y Equal.
  apply (f_equal (hm_decl_swap_names a b)) in Equal.
  now rewrite !hm_decl_swap_names_involutive in Equal.
Qed.

(** Конечный список индексов допускает новый натуральный индекс. *)
Lemma hm_decl_fresh_nat_index : forall xs : list nat, exists n, ~ In n xs.
Proof.
  intros xs.
  assert (Bound : exists m, forall x, In x xs -> x <= m).
  { induction xs as [|x xs [m IH]].
    - exists 0. intros y [].
    - exists (Nat.max x m). intros y [E|Y].
      + subst y. lia.
      + specialize (IH y Y). lia. }
  destruct Bound as [m Bound]. exists (S m). intro In.
  specialize (Bound (S m) In). lia.
Qed.

(** Одно дополнительное имя включается в образ кодирования, при этом все
    ранее закреплённые индексы и инъективность сохраняются буквально. *)
Lemma hm_decl_extend_one_name :
  forall (names : nat -> variable) (protected : list nat) (v : variable),
  (forall x y, names x = names y -> x = y) ->
  exists extended index,
    (forall x y, extended x = extended y -> x = y) /\
    (forall x, In x protected -> extended x = names x) /\
    extended index = v.
Proof.
  intros names protected v Inject.
  destruct (in_dec variable_eq_dec v (map names protected)) as [Present|Absent].
  - apply in_map_iff in Present as [index [Equal Member]].
    exists names, index. repeat split; auto.
  - destruct (hm_decl_fresh_nat_index protected) as [index Fresh].
    set (extended := fun x => hm_decl_swap_names (names index) v (names x)).
    exists extended, index. split.
    + intros x y Equal. apply Inject.
      now apply (hm_decl_swap_names_injective (names index) v).
    + split.
      * intros x Member. unfold extended, hm_decl_swap_names.
        destruct (variable_eq_dec (names x) (names index)) as [Same|Different].
        -- apply Inject in Same. subst x. contradiction.
        -- destruct (variable_eq_dec (names x) v) as [Same|Different'].
           ++ exfalso. apply Absent. rewrite <- Same. now apply in_map.
           ++ reflexivity.
      * unfold extended, hm_decl_swap_names.
        destruct (variable_eq_dec (names index) (names index)); congruence.
Qed.

(** Конечное множество runtime-имён включается в образ нового инъективного
    кодирования; значения на произвольном конечном наборе индексов
    сохраняются. Исходное кодирование не предполагается сюръективным. *)
Theorem hm_decl_extend_finite_names :
  forall (values : list variable) (names : nat -> variable) (protected : list nat),
  (forall x y, names x = names y -> x = y) ->
  exists extended,
    (forall x y, extended x = extended y -> x = y) /\
    (forall x, In x protected -> extended x = names x) /\
    (forall v, In v values -> exists x, extended x = v).
Proof.
  induction values as [|v values IH]; intros names protected Inject.
  - exists names. repeat split; auto. intros v [].
  - destruct (hm_decl_extend_one_name names protected v Inject)
      as [middle [index [MidInject [Preserve Value]]]].
    destruct (IH middle (index :: protected) MidInject)
      as [extended [ExtInject [Keep Cover]]].
    exists extended. split; [exact ExtInject|]. split.
    + intros x Member. rewrite Keep by now right. now apply Preserve.
    + intros w [Equal|Member].
      * subst w. exists index. rewrite Keep by now left. exact Value.
      * now apply Cover.
Qed.

(** Согласие отображений только на свободных именах сохраняет код типа. *)
Lemma hm_decl_encode_type_finite_names : forall t names extended,
  (forall x, In x (type_fv t) -> extended x = names x) ->
  encode_type extended t = encode_type names t.
Proof.
  induction t; intros names extended Agree; simpl in *; try reflexivity.
  - now rewrite Agree by now left.
  - unfold tarrow in *. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
  - unfold tpair in *. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
Qed.

(** Для буквального сохранения схемы защищаются как все имена её тела,
    так и все связанные имена, включая вакуумные кванторы. *)
Definition hm_decl_scheme_names (s : hm_scheme) : list nat :=
  scheme_bound s ++ type_fv (scheme_body s).

(** Код представленного кадра сохраняется, если на всех этих конечных
    именах отображения совпадают. *)
Lemma hm_decl_scheme_frame_finite_names : forall names extended key s,
  (forall x, In x (hm_decl_scheme_names s) -> extended x = names x) ->
  hm_decl_scheme_frame extended key s = hm_decl_scheme_frame names key s.
Proof.
  intros names extended key s Agree. unfold hm_decl_scheme_frame.
  assert (Bound : map extended (scheme_bound s) = map names (scheme_bound s)).
  { apply map_ext_in. intros x X. apply Agree.
    unfold hm_decl_scheme_names. apply in_or_app. now left. }
  assert (Body : encode_type extended (scheme_body s) =
      encode_type names (scheme_body s)).
  { apply hm_decl_encode_type_finite_names. intros x X. apply Agree.
    unfold hm_decl_scheme_names. apply in_or_app. now right. }
  now rewrite Bound, Body.
Qed.

(** Лексическое представление Γ сохраняется буквально, а не только по
    свободной поддержке, если защищены имена всех его схем. *)
Lemma hm_decl_context_finite_names :
  forall names extended g keys ctx,
  hm_decl_context_representation names g keys ctx ->
  (forall s x, In s g -> In x (hm_decl_scheme_names s) ->
    extended x = names x) ->
  hm_decl_context_representation extended g keys ctx.
Proof.
  intros names extended g keys ctx [Unique [Length Context]] Agree.
  split; [exact Unique|]. split; [exact Length|].
  rewrite Context. apply map_ext_in. intros [s key] Member. simpl. symmetry.
  apply hm_decl_scheme_frame_finite_names. intros x X.
  apply Agree with (s := s); [|exact X].
  apply in_combine_l in Member. exact Member.
Qed.

(** Сортированный принципиальный runtime-тип всегда декодируется после
    конечного переиндексирования. Новое инъективное отображение сохраняет
    буквально и представленный Γ, и закодированный целевой тип. *)
Theorem hm_decl_reindex_sorted_principal :
  forall names g keys ctx result principal,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  hm_type_code (fun _ => False) principal ->
  exists extended decoded,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended result = encode_type names result /\
    encode_type extended decoded = principal /\
    (forall x, In x (type_fv result) -> extended x = names x) /\
    (forall s x, In s g -> In x (hm_decl_scheme_names s) ->
      extended x = names x).
Proof.
  intros names g keys ctx result principal Inject Rep Sorted.
  set (protected := type_fv result ++ flat_map hm_decl_scheme_names g).
  destruct (hm_decl_extend_finite_names (term_logical_support principal)
    names protected Inject) as [extended [ExtInject [Keep Cover]]].
  assert (ResultAgree : forall x, In x (type_fv result) ->
    extended x = names x).
  { intros x X. apply Keep. unfold protected. apply in_or_app. now left. }
  assert (ContextAgree : forall s x, In s g ->
    In x (hm_decl_scheme_names s) -> extended x = names x).
  { intros s x S X. apply Keep. unfold protected. apply in_or_app. right.
    apply in_flat_map. exists s. auto. }
  destruct (hm_decl_decode_sorted_type extended principal Sorted)
    as [decoded Decode].
  { intros v Occ. apply Cover. now apply runtime_support_occurs. }
  exists extended, decoded. split; [exact ExtInject|].
  split; [eapply hm_decl_context_finite_names; eauto|].
  split; [now apply hm_decl_encode_type_finite_names|].
  split; [exact Decode|]. auto.
Qed.

(** Свободное имя окружения обязательно содержится в теле одной из его
    схем и потому защищается при конечном переиндексировании. *)
Lemma hm_decl_env_fv_scheme_names : forall g x,
  In x (env_fv g) ->
  exists s, In s g /\ In x (hm_decl_scheme_names s).
Proof.
  intros g x InEnv. unfold env_fv in InEnv.
  apply in_flat_map in InEnv as [s [S X]].
  apply scheme_fv_spec in X as [Body _].
  exists s. split; [exact S|].
  unfold hm_decl_scheme_names. apply in_or_app. now right.
Qed.

(** Условная общая схема из относительного принципиального решения:
    переиндексирование строится внутри доказательства и не ограничивает
    произвольные модели переименованиями. Результат и представление Γ
    сохраняются буквально; любая совместимая модель данного layout с
    закодированным целевым типом даёт экземпляр одной схемы. *)
Theorem hm_decl_reindexed_relative_gen :
  forall names g keys ctx result work bound pi slot,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  fst slot < bound ->
  hm_type_code (fun _ => False) (pi slot) ->
  (forall x, In x (env_fv g) ->
    fst (names x) < bound /\ pi (names x) = LVar (names x)) ->
  (forall model, scoped_instance model -> equations_model model work ->
    (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
    exists epsilon, scoped_instance epsilon /\
      forall x, fst x < bound ->
        model x = Terms.instance epsilon (pi x)) ->
  exists extended principal,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended result = encode_type names result /\
    encode_type extended principal = pi slot /\
    (forall model, scoped_instance model -> equations_model model work ->
      (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
      model slot = encode_type names result ->
      HMDeclarativeSyntax.instance (Gen g principal) result).
Proof.
  intros names g keys ctx result work bound pi slot Inject Rep Slot Sorted
    Ports Relative.
  destruct (hm_decl_reindex_sorted_principal names g keys ctx result (pi slot)
    Inject Rep Sorted) as [extended [principal [ExtInject [ExtRep
      [Target [TypeCode [ResultNames ContextNames]]]]]]].
  assert (EnvNames : forall x, In x (env_fv g) -> extended x = names x).
  { intros x X. destruct (hm_decl_env_fv_scheme_names g x X)
      as [s [S Member]]. now apply (ContextNames s x S). }
  exists extended, principal. split; [exact ExtInject|].
  split; [exact ExtRep|]. split; [exact Target|]. split; [exact TypeCode|].
  intros model Scoped Model Env Goal.
  eapply (hm_decl_relative_principal_gen_instance
    extended g work bound pi slot principal).
  - exact ExtInject.
  - exact Slot.
  - symmetry. exact TypeCode.
  - intros x X. rewrite (EnvNames x X). now apply Ports.
  - intros m S M A. apply Relative; auto.
    intros x X. specialize (A x X). now rewrite (EnvNames x X) in A.
  - exact Scoped.
  - exact Model.
  - intros x X. rewrite (EnvNames x X). now apply Env.
  - now rewrite Target.
Qed.

(** Из совместной модели сортированной системы строится одна
    декларативная схема, покрывающая любой её закодированный результат при
    фиксированном представленном Γ. Принципиальность и конечное изменение
    кодирования доказываются здесь; декларативный вывод не предполагается.

    Фиксация свободных портов описывает буквальное представление данного
    Γ. За его пределами допускаются произвольные scoped-образы модели. *)
Theorem hm_decl_system_relative_gen :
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
    scoped_instance pi /\ equations_model pi work /\
    fst slot < bound /\ encode_type extended principal = pi slot /\
    (forall model, scoped_instance model -> equations_model model work ->
      (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
      model slot = encode_type names result ->
      HMDeclarativeSyntax.instance (Gen g principal) result).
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
  assert (EnvPorts : forall x, In x (env_fv g) ->
    fst (names x) < bound /\ pi (names x) = LVar (names x)).
  { intros x X. assert (V : In (names x) ports).
    { unfold ports. now apply in_map. }
    destruct (Port _ V) as [Below Equal]. rewrite Equal, (Env x X). auto. }
  assert (Rel : forall m, scoped_instance m -> equations_model m work ->
    (forall x, In x (env_fv g) -> m (names x) = LVar (names x)) ->
    exists epsilon, scoped_instance epsilon /\
      forall x, fst x < bound ->
        m x = Terms.instance epsilon (pi x)).
  { intros m S M A. apply Relative; auto.
    intros v V. unfold ports in V. apply in_map_iff in V as [x [<- X]].
    rewrite (Env x X). now apply A. }
  destruct (hm_decl_reindexed_relative_gen names g keys ctx result work bound
    pi slot Inject Rep Old (Sorted slot Old) EnvPorts Rel)
    as [extended [principal [ExtInject [ExtRep [Target [TypeCode Every]]]]]].
  exists extended, principal, bound, pi.
  split; [exact ExtInject|]. split; [exact ExtRep|]. split; [exact Target|].
  split; [exact PiScoped|]. split; [exact PiModel|]. split; [exact Old|].
  split; [exact TypeCode|exact Every].
Qed.

(** Из чистого вывода извлекается допустимая модель фактического layout,
    которая сохраняет старые свободные имена Γ. Относительная
    принципиальность и конечное переиндексирование дают одну схему:
    любая модель этой же системы, фиксирующая эти имена и кодирующая
    целевой тип в выходном порте, даёт экземпляр схемы. Декларативный
    вывод и извлечение моделей для отдельных обращений к [let] не
    входят в это утверждение. *)
Theorem hm_decl_ranked_layout_relative_gen :
  forall names g keys ctx result source h r proof_bound level rho
    stack_names frames local e slot start out,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  scoped_instance rho ->
  hm_observed_stack rho stack_names frames local ->
  hm_lexical_stack stack_names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  fst slot < start ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  (forall x, In x (env_fv g) ->
    fst (names x) < start /\ rho (names x) = LVar (names x)) ->
  ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names stack_names) (rho slot))) ->
  hm_layout_expr frames e (LVar slot) start level out ->
  exists extended principal bound pi,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended result = encode_type names result /\
    scoped_instance pi /\ equations_model pi (hm_layout_work out) /\
    fst slot < bound /\ encode_type extended principal = pi slot /\
    (forall model, scoped_instance model ->
      equations_model model (hm_layout_work out) ->
      (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
      model slot = encode_type names result ->
      HMDeclarativeSyntax.instance (Gen g principal) result).
Proof.
  intros names g keys ctx result source h r proof_bound level rho stack_names
    frames local e slot start out Inject Rep Scoped Stack Lexical Linear Frames
    Ground Slot FrameBound Env Derivation Layout.
  assert (TargetBound : ids_below start (LVar slot)).
  { unfold ids_below. simpl. intros i [E|[]]. now subst i. }
  assert (Derivation' : ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names stack_names) (Terms.instance rho (LVar slot))))).
  { exact Derivation. }
  destruct (hm_observed_canonical_layout_model source h r proof_bound level rho
    stack_names frames local e (LVar slot) start out Scoped Stack Lexical Linear
    Ground TargetBound FrameBound Derivation' Layout)
    as [table [_ [_ [S [Same [_ M]]]]]].
  assert (Work : Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) (hm_layout_work out)).
  { eapply hm_decl_layout_sorted; [exact Layout|exact Frames|constructor]. }
  eapply hm_decl_system_relative_gen; [exact Inject|exact Rep|exact Work|
    exact S|exact M|].
  intros x X. destruct (Env x X) as [Old Fixed].
  rewrite (Same (names x) Old). exact Fixed.
Qed.

(** Для конечного семейства сортированных runtime-типов выбирается одно
    инъективное кодирование, позволяющее декодировать все его элементы.
    Коды целевого типа и всех схем представленного Γ сохраняются
    буквально, включая имена вакуумных кванторов. *)
Theorem hm_decl_reindex_finite_types :
  forall names g keys ctx target types,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  Forall (hm_type_code (fun _ => False)) types ->
  exists extended,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended target = encode_type names target /\
    (forall t, In t types -> exists a, encode_type extended a = t) /\
    (forall x, In x (type_fv target) -> extended x = names x) /\
    (forall s x, In s g -> In x (hm_decl_scheme_names s) ->
      extended x = names x).
Proof.
  intros names g keys ctx target types Inject Rep Sorted.
  set (protected := type_fv target ++ flat_map hm_decl_scheme_names g).
  destruct (hm_decl_extend_finite_names
    (flat_map term_logical_support types) names protected Inject)
    as [extended [ExtInject [Keep Cover]]].
  assert (TargetAgree : forall x, In x (type_fv target) ->
    extended x = names x).
  { intros x X. apply Keep. unfold protected. apply in_or_app. now left. }
  assert (ContextAgree : forall s x, In s g ->
    In x (hm_decl_scheme_names s) -> extended x = names x).
  { intros s x S X. apply Keep. unfold protected. apply in_or_app. right.
    apply in_flat_map. exists s. auto. }
  exists extended. split; [exact ExtInject|].
  split; [eapply hm_decl_context_finite_names; eauto|].
  split; [now apply hm_decl_encode_type_finite_names|].
  split.
  - intros t T. apply hm_decl_decode_sorted_type.
    + now apply Forall_forall with (x := t) in Sorted.
    + intros v Occ. apply Cover. apply in_flat_map.
      exists t. split; [exact T|]. now apply runtime_support_occurs.
  - now split.
Qed.

(** Одна таблица декодирует все значения конечного списка слотов. Благодаря
    инъективности равным runtime-типам не могут соответствовать различные
    декларативные типы; согласованность не зависит от порядка слотов. *)
Corollary hm_decl_reindex_finite_slots :
  forall names g keys ctx target (slots : list variable)
    (pi : variable -> runtime_term),
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  (forall x, In x slots -> hm_type_code (fun _ => False) (pi x)) ->
  exists extended,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended target = encode_type names target /\
    (forall x, In x slots -> exists a, encode_type extended a = pi x) /\
    (forall a b, encode_type extended a = encode_type extended b -> a = b).
Proof.
  intros names g keys ctx target slots pi Inject Rep Sorted.
  assert (All : Forall (hm_type_code (fun _ => False)) (map pi slots)).
  { apply Forall_forall. intros t T.
    apply in_map_iff in T as [x [<- X]]. now apply Sorted. }
  destruct (hm_decl_reindex_finite_types names g keys ctx target (map pi slots)
    Inject Rep All) as [extended [ExtInject [ExtRep [Target [Decode _]]]]].
  exists extended. split; [exact ExtInject|]. split; [exact ExtRep|].
  split; [exact Target|]. split.
  - intros x X. apply Decode. now apply in_map.
  - now apply encode_type_injective.
Qed.

(** Значения слотов можно собрать в конечный синхронный вектор. Повторное
    появление одного слота даёт буквально один и тот же декларативный тип;
    это сохраняет общие переменные между ветвями применения и пары. *)
Theorem hm_decl_reindex_slot_vector :
  forall names g keys ctx target (slots : list variable)
    (pi : variable -> runtime_term),
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  (forall x, In x slots -> hm_type_code (fun _ => False) (pi x)) ->
  exists extended values,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended target = encode_type names target /\
    Forall2 (fun x a => encode_type extended a = pi x) slots values /\
    (forall x a b,
      In (x, a) (combine slots values) ->
      In (x, b) (combine slots values) -> a = b).
Proof.
  intros names g keys ctx target slots pi Inject Rep Sorted.
  destruct (hm_decl_reindex_finite_slots names g keys ctx target slots pi
    Inject Rep Sorted) as [extended [ExtInject [ExtRep [Target [Decode Unique]]]]].
  assert (Vector : forall xs,
    (forall x, In x xs -> exists a, encode_type extended a = pi x) ->
    exists values, Forall2 (fun x a => encode_type extended a = pi x) xs values).
  { induction xs as [|x xs IH]; intros Available.
    - exists []. constructor.
    - destruct (Available x ltac:(now left)) as [a A].
      destruct (IH ltac:(intros y Y; apply Available; now right)) as [rest R].
      exists (a :: rest). now constructor. }
  destruct (Vector slots Decode) as [values Corresponds].
  exists extended, values. split; [exact ExtInject|].
  split; [exact ExtRep|]. split; [exact Target|]. split; [exact Corresponds|].
  intros x a b A B. apply Unique.
  assert (Lookup : forall xs ys,
    Forall2 (fun z t => encode_type extended t = pi z) xs ys ->
    forall z t, In (z, t) (combine xs ys) -> encode_type extended t = pi z).
  { intros xs ys Relation. induction Relation; intros z t Member; simpl in Member.
    - contradiction.
    - destruct Member as [Equal|Member].
      + inversion Equal; subst. exact H.
      + now apply IHRelation. }
  rewrite (Lookup slots values Corresponds x a A).
  symmetry. now apply (Lookup slots values Corresponds x b B).
Qed.
