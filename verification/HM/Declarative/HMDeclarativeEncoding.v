From Stdlib Require Import List Bool Arith.
Import ListNotations.
Require Import Terms TermBinders HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTypeEncoding.

(** * Символическое кодирование декларативного синтаксиса

    Имена типов кодируются логическими переменными FOHH, а не eigen-именами.
    Идентификаторы и уровни задаёт отображение кодирования. Ground-код
    выражения может содержать свободные индексы де Брейна: это не означает
    типизируемости в пустом окружении. Жёсткие параметры открытого запроса
    требуют отдельного кодирования свободных типовых имён через eigen-имена. *)

(** ** Коды выражений и индексов *)

(** Код индекса использует существующее представление [hm_index]. *)
Definition encode_expr : hm_expr -> runtime_term :=
  hm_expr_fold (fun u : unit => u) (fun _ i => hvar (hm_index i))
    hint hbool hlam happ hpair hlet tt.

(** Все семь форм выражений дают ground-код, даже при свободных индексах. *)
Lemma encode_expr_ground : forall e, hm_ground_expression (encode_expr e).
Proof. induction e; simpl; constructor; assumption. Qed.

(** Код выражения не требует выделения ни одного runtime-имени. *)
Lemma encode_expr_wf : forall E n level,
  formula_term_wf n level (encode_expr E).
Proof.
  intros E n level. induction E; simpl; auto.
  induction n0; simpl; auto.
Qed.

(** Каждому ground-коду соответствует декларативное выражение. *)
Lemma encode_expr_ground_complete : forall r,
    hm_ground_expression r -> exists e, encode_expr e = r.
Proof.
  intros r H; induction H; unfold encode_expr in *.
  - exists EInt; reflexivity.
  - exists EBool; reflexivity.
  - exists (HMDeclarativeSyntax.EVar i); reflexivity.
  - destruct IHhm_ground_expression as [e E].
    exists (ELam e); simpl; now rewrite E.
  - destruct IHhm_ground_expression1 as [e E].
    destruct IHhm_ground_expression2 as [w F].
    exists (EApp e w); simpl; now rewrite E, F.
  - destruct IHhm_ground_expression1 as [e E].
    destruct IHhm_ground_expression2 as [w F].
    exists (EPair e w); simpl; now rewrite E, F.
  - destruct IHhm_ground_expression1 as [e E].
    destruct IHhm_ground_expression2 as [w F].
    exists (ELet e w); simpl; now rewrite E, F.
Qed.

(** Унарное кодирование натурального индекса инъективно. *)
Lemma hm_index_encode_injective : forall i j,
    hm_index i = hm_index j -> i = j.
Proof.
  induction i; destruct j; simpl; intros H; try discriminate; auto.
  f_equal; apply IHi; unfold hsucc in H; now injection H.
Qed.

(** Различные теги и инъективность индекса определяют выражение однозначно. *)
Lemma encode_expr_injective : forall e f, encode_expr e = encode_expr f -> e = f.
Proof.
  induction e; destruct f; simpl; intros H; try discriminate.
  - f_equal. apply hm_index_encode_injective. now injection H.
  - reflexivity.
  - reflexivity.
  - f_equal. apply IHe. now injection H.
  - injection H as H1 H2. f_equal; auto.
  - injection H as H1 H2. f_equal; auto.
  - injection H as H1 H2. f_equal; auto.
Qed.

(** ** Коды монотипов и вхождения имён *)

(** Отображение имён задаёт и идентификатор, и уровень логической переменной. *)
Fixpoint encode_type (names : nat -> variable) (t : hm_type) : runtime_term :=
  match t with
  | TVar x => LVar (names x)
  | TInt => tint
  | TBool => tbool
  | TArrow a b => tarrow (encode_type names a) (encode_type names b)
  | TPair a b => tpair (encode_type names a) (encode_type names b)
  end.

(** Код любого монотипа сортирован при любой политике eigen-имён. *)
Lemma encode_type_sorted : forall rigid names t,
    hm_type_code rigid (encode_type names t).
Proof. intros rigid names t; induction t; simpl; constructor; assumption. Qed.

(** Инъективное отображение имён делает кодирование типов инъективным. *)
Lemma encode_type_injective : forall names,
    (forall x y, names x = names y -> x = y) ->
    forall t u, encode_type names t = encode_type names u -> t = u.
Proof.
  intros names N t; induction t; destruct u; simpl; intros H;
    try discriminate.
  - f_equal. apply N. now injection H.
  - reflexivity.
  - reflexivity.
  - apply hm_tarrow_injective in H as [A B]. f_equal; auto.
  - apply hm_tpair_injective in H as [A B]. f_equal; auto.
Qed.

(** Свободные имена типа в точности соответствуют вхождениям логических
    переменных в его коде, если отображение имён инъективно. *)
Lemma encode_type_occurs : forall names,
    (forall x y, names x = names y -> x = y) ->
    forall t x, occurs (names x) (encode_type names t) <-> In x (type_fv t).
Proof.
  intros names N t; induction t; intros x; simpl.
  - split.
    + intros H; inversion H; subst. left. apply N; symmetry; assumption.
    + intros [H|[]]; subst; constructor.
  - split; [intros H; inversion H|tauto].
  - split; [intros H; inversion H|tauto].
  - unfold tarrow; split.
    + intros H; inversion H; subst; try match goal with
      | Hc : occurs _ (Cst _) |- _ => inversion Hc end.
      match goal with Hc : occurs _ (Con _ _) |- _ =>
        inversion Hc; subst end; apply in_or_app; [left|right];
        [apply IHt1|apply IHt2]; assumption.
    + intros H; apply in_app_or in H; destruct H.
      * apply Occurs_right, Occurs_left, IHt1; assumption.
      * apply Occurs_right, Occurs_right, IHt2; assumption.
  - unfold tpair; split.
    + intros H; inversion H; subst; try match goal with
      | Hc : occurs _ (Cst _) |- _ => inversion Hc end.
      match goal with Hc : occurs _ (Con _ _) |- _ =>
        inversion Hc; subst end; apply in_or_app; [left|right];
        [apply IHt1|apply IHt2]; assumption.
    + intros H; apply in_app_or in H; destruct H.
      * apply Occurs_right, Occurs_left, IHt1; assumption.
      * apply Occurs_right, Occurs_right, IHt2; assumption.
Qed.

(** ** Перевод конечных подстановок *)

(** Конкретная подстановка FOHH использует частичное декодирование.
    Она меняет только распознанные связанные имена, для которых задан
    образ; остальные имена оставляет неподвижными. *)
Definition encode_substitution (names : nat -> variable)
    (decode : variable -> option nat) (bound : list nat) (s : hm_subst)
    (v : variable) : runtime_term :=
  match decode v with
  | None => LVar v
  | Some x =>
      if existsb (Nat.eqb x) bound then
        match subst_lookup x s with
        | Some t => encode_type names t
        | None => LVar v
        end
      else LVar v
  end.

(** Любая подстановка FOHH, совпадающая на свободных именах с образами
    инстанцирования HM, коммутирует с кодированием. Вне поддержки она
    произвольна; в частности, условие применимо к допустимой scoped [rho]. *)
Lemma encode_type_instance_agree : forall names t bound s rho,
    (forall x, In x (type_fv t) ->
      rho (names x) = encode_type names (instantiate_type bound s (TVar x))) ->
    Terms.subst_logical rho (encode_type names t) =
      encode_type names (instantiate_type bound s t).
Proof.
  intros names t; induction t; intros bound s rho A; simpl in *.
  - apply A; auto.
  - reflexivity.
  - reflexivity.
  - unfold tarrow; simpl. f_equal; f_equal.
    + apply IHt1. intros x H; apply A; apply in_or_app; auto.
    + apply IHt2. intros x H; apply A; apply in_or_app; auto.
  - unfold tpair; simpl. f_equal; f_equal.
    + apply IHt1. intros x H; apply A; apply in_or_app; auto.
    + apply IHt2. intros x H; apply A; apply in_or_app; auto.
Qed.

(** Конечная подстановка использует частичный обратный декодер; это условие
    исключает смешение имён и не накладывает запретов на имена в образах. *)
Lemma encode_substitution_commutes : forall names decode bound s t,
    (forall x, decode (names x) = Some x) ->
    Terms.subst_logical (encode_substitution names decode bound s)
      (encode_type names t) =
    encode_type names (instantiate_type bound s t).
Proof.
  intros names decode bound s t D. apply encode_type_instance_agree.
  intros x _. unfold encode_substitution. rewrite D. simpl.
  destruct (existsb (Nat.eqb x) bound); [destruct (subst_lookup x s)|];
    reflexivity.
Qed.

(** Конечная подстановка допустима на всех старых уровнях, когда каждый
    используемый образ допустим на уровне заменяемой FOHH-переменной.
    Остальные имена сохраняются тождественно. *)
Lemma encode_substitution_scoped : forall names decode bound s,
    (forall v x t, decode v = Some x ->
      existsb (Nat.eqb x) bound = true -> subst_lookup x s = Some t ->
      scoped_term (snd v) (encode_type names t)) ->
    scoped_instance (encode_substitution names decode bound s).
Proof.
  intros names decode bound s A v. unfold encode_substitution.
  destruct (decode v) as [x|] eqn:D; [|simpl; auto].
  destruct (existsb (Nat.eqb x) bound) eqn:B; [|simpl; auto].
  destruct (subst_lookup x s) as [t|] eqn:S; [eapply A; eauto|simpl; auto].
Qed.

(** При допустимой подстановке коммутирующий код сохраняет также уровень.
    Подстановка может быть произвольной на всех остальных переменных. *)
Lemma encode_type_scoped_instance : forall names t bound s rho level,
    scoped_instance rho -> scoped_term level (encode_type names t) ->
    (forall x, In x (type_fv t) ->
      rho (names x) = encode_type names (instantiate_type bound s (TVar x))) ->
    scoped_term level (encode_type names (instantiate_type bound s t)).
Proof.
  intros names t bound s rho level R T A.
  rewrite <- (encode_type_instance_agree names t bound s rho A).
  now apply subst_logical_scoped.
Qed.

(** ** Поддержка схем и кванторы обобщения *)

(** Обобщаемые имена — в точности вхождения в коде типа, отсутствующие
    в свободных переменных контекста; сравнение производится как множеств,
    а не как списков с повторениями. *)
Lemma encode_gen_vars_spec : forall names,
    (forall x y, names x = names y -> x = y) ->
    forall g t x,
      In x (scheme_bound (Gen g t)) <->
      occurs (names x) (encode_type names t) /\ ~ In x (env_fv g).
Proof.
  intros names N g t x; simpl. rewrite gen_vars_spec.
  rewrite (encode_type_occurs names N t x). reflexivity.
Qed.

(** Свободная логическая переменная кода схемы не связывается списком
    кванторов схемы; фиксируется только принадлежность, не кратность. *)
Definition encoded_scheme_free (names : nat -> variable) (s : hm_scheme)
    (v : variable) : Prop :=
  exists x, In x (scheme_fv s) /\ v = names x.

(** Поддержка контекста есть объединение поддержек его схем. *)
Definition encoded_env_free (names : nat -> variable) (g : hm_env)
    (v : variable) : Prop :=
  exists s, In s g /\ encoded_scheme_free names s v.

(** Объединение свободных переменных схем совпадает с поддержкой [env_fv]. *)
Lemma encoded_env_free_spec : forall names g v,
    encoded_env_free names g v <->
    exists x, In x (env_fv g) /\ v = names x.
Proof.
  intros names g v; unfold encoded_env_free, encoded_scheme_free, env_fv.
  split.
  - intros [s [S [x [X E]]]]. exists x; split; auto.
    apply in_flat_map; exists s; auto.
  - intros [x [X E]]. apply in_flat_map in X as [s [S X]].
    exists s; split; auto. exists x; auto.
Qed.

(** Для инъективных имён множество переменных обобщения совпадает с
    разностью поддержек кода типа и кодированного контекста. *)
Lemma encode_gen_support : forall names,
    (forall x y, names x = names y -> x = y) ->
    forall g t x,
      In x (scheme_bound (Gen g t)) <->
      occurs (names x) (encode_type names t) /\
      ~ encoded_env_free names g (names x).
Proof.
  intros names N g t x; rewrite encode_gen_vars_spec by exact N.
  rewrite encoded_env_free_spec. split; intros [A B]; split; auto.
  - intros [y [Y E]]. apply N in E; subst; contradiction.
  - intros X; apply B; exists x; auto.
Qed.
