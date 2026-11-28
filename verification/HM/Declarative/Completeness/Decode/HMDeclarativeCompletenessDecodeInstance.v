From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Unification.Unification HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecode
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRelative.

(** * Экземпляры принципиальной схемы и общая оценка окружения

    Декодирование используемых образов даёт конечную подстановку HM.
    Фиксация свободных имён отличает экземпляр одной схемы от
    одновременного изменения всего окружения. *)

(** Конечному списку имён с декодируемыми образами можно конструктивно
    сопоставить конечную HM-подстановку. Вне списка поиск пуст;
    повторения имён не требуют единственности декодирующего свидетеля. *)
Lemma hm_decl_finite_decoded_substitution :
  forall (code : hm_type -> runtime_term) image xs,
  (forall x, In x xs -> exists t, code t = image x) ->
  exists theta,
    (forall x, In x xs ->
      exists t, subst_lookup x theta = Some t /\
        code t = image x) /\
    (forall x, ~ In x xs -> subst_lookup x theta = None).
Proof.
  intros code image xs. induction xs as [|a xs IH]; intros Decode.
  - exists []. simpl. split; [intros x []|auto].
  - destruct (Decode a ltac:(now left)) as [t T].
    destruct (IH ltac:(intros x X; apply Decode; now right))
      as [theta [Present Absent]].
    exists ((a, t) :: theta). split.
    + intros x [E|X].
      * subst x. simpl. rewrite Nat.eqb_refl. exists t. auto.
      * simpl. destruct (Nat.eqb x a) eqn:Equal.
        -- apply Nat.eqb_eq in Equal. subst x. exists t. auto.
        -- now apply Present.
    + intros x Out. simpl.
      assert (Ne : Nat.eqb x a = false).
      { apply Nat.eqb_neq. intro E. apply Out. now left. }
      rewrite Ne. apply Absent. intro X. apply Out. now right.
Qed.

(** Поточечное соответствие образов на свободных именах переносится на весь
    тип, без условий на прочие имена подстановки FOHH. *)
Lemma hm_decl_type_subst_encoded_agree : forall names t theta rho,
  (forall x, In x (type_fv t) ->
    rho (names x) = encode_type names (type_subst theta (TVar x))) ->
  Terms.instance rho (encode_type names t) =
    encode_type names (type_subst theta t).
Proof.
  intros names t. induction t; intros theta rho Agree; simpl in *.
  - apply Agree. now left.
  - reflexivity.
  - reflexivity.
  - unfold tarrow. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
  - unfold tpair. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
Qed.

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
