From Stdlib Require Import List Bool Arith.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeContext
  Rule.Reduction.Symbolic.RuleReductionSymbolicSupport
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.

(** * Поддержка полиморфных лексических кадров

    Закрытые имена схемы не дают вклада в поддержку, даже если свободные
    имена получают составные образы. Поэтому поддержку представленного
    контекста можно читать по свободным именам Γ, не раскрывая все
    варианты инстанцирования схем. *)

(** ** Закрытие фактного телескопа и маскирование имён *)

(** Формулы, состоящие из атома и конечного телескопа кванторов. *)
Inductive hm_decl_fact : forall B, RF.clause B -> Prop :=
| hm_decl_fact_atom : forall B p (t : term B),
    hm_decl_fact B (RF.DAtom p t)
| hm_decl_fact_all : forall B (d : RF.clause (option B)),
    hm_decl_fact (option B) d -> hm_decl_fact B (RF.DForall d).

(** Закрытие сохраняет форму атома с телескопом. *)
Lemma hm_decl_fact_close : forall B (d : RF.clause B),
  hm_decl_fact B d -> forall x sh ms,
  hm_decl_fact (option B) (RD.closeCen x sh ms d).
Proof.
  intros B d Fact. induction Fact; intros x sh ms; simpl.
  - constructor.
  - constructor. apply IHFact.
Qed.

(** Последовательное закрытие сохраняет форму атома с телескопом. *)
Lemma hm_decl_fact_close_many : forall xs B (d : RF.clause B),
  hm_decl_fact B d -> hm_decl_fact B (RD.close_many xs d).
Proof.
  induction xs; intros B d Fact; [exact Fact|].
  unfold RD.close_many in *. simpl. constructor.
  apply hm_decl_fact_close. apply IHxs. exact Fact.
Qed.

(** Поддержка одного закрытого терма вычисляется заменой закрываемого
    логического имени на константу до применения оценки. Окружения обоих
    термов здесь константны, как при обходе телескопа схемы. *)
Lemma hm_decl_close_term_support :
  forall B (t : term B) x (sh : B -> option B) (ms : RD.mstream B) mu env env',
  (forall b, env b = Cst 0) -> (forall b, env' b = Cst 0) ->
  SG.symbolic_term_support mu env' (RD.closeTerm x sh ms t) =
  SG.symbolic_term_support
    (fun y => if variable_eq_dec y x then Cst 0 else mu y)
    env t.
Proof.
  unfold SG.symbolic_term_support, RuleSupport.term_support_by,
    RuleClosing.closeTerm.
  intros B t. induction t; intros x sh ms mu env env' Env Env'; simpl.
  - destruct (variable_eq_dec v x); simpl; [now rewrite Env'|reflexivity].
  - reflexivity.
  - now rewrite Env, Env'.
  - reflexivity.
  - f_equal; eauto.
Qed.

(** Тот же расчёт проходит через произвольное число кванторов атома. *)
Lemma hm_decl_fact_close_support :
  forall B (d : RF.clause B), hm_decl_fact B d ->
  forall x sh ms mu env env',
  (forall b, env b = Cst 0) -> (forall b, env' b = Cst 0) ->
  SG.symbolic_clause_support mu env' (RD.closeCen x sh ms d) =
  SG.symbolic_clause_support
    (fun y => if variable_eq_dec y x then Cst 0 else mu y)
    env d.
Proof.
  intros B d Fact. induction Fact; intros x sh ms mu env env' Env Env'; simpl.
  - now apply hm_decl_close_term_support.
  - apply IHFact; intros [b|]; simpl; auto.
Qed.

(** Маскирование списка имён исполняется до применения оставшейся оценки. *)
Definition hm_decl_mask (xs : list variable) (mu : variable -> runtime_term)
    (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x xs then Cst 0 else mu x.

(** Маска не требует ограничения образов свободных имён. *)
Lemma hm_decl_mask_cons : forall xs mu x y,
  hm_decl_mask xs
    (fun z => if variable_eq_dec z x then Cst 0 else mu z) y =
  hm_decl_mask (x :: xs) mu y.
Proof.
  intros xs mu x y. unfold hm_decl_mask.
  destruct (in_dec variable_eq_dec y xs), (variable_eq_dec y x),
    (in_dec variable_eq_dec y (x :: xs)); simpl in *; intuition congruence.
Qed.

(** Поточечное совпадение оценок сохраняет поддержку терма и атомарного
    телескопа без равенства функций. *)
Lemma hm_decl_term_support_pointwise : forall B (t : term B) env mu nu,
  (forall x, mu x = nu x) ->
  SG.symbolic_term_support mu env t = SG.symbolic_term_support nu env t.
Proof.
  unfold SG.symbolic_term_support, RuleSupport.term_support_by.
  intros B t. induction t; intros env mu nu Same; simpl; try reflexivity.
  - now rewrite Same.
  - f_equal. remember (env b) as u. clear Hequ.
    induction u; simpl; try reflexivity; auto.
    now rewrite IHu1, IHu2.
  - f_equal; eauto.
Qed.

(** Равенство поддержки переносится под каждый квантор. *)
Lemma hm_decl_fact_support_pointwise :
  forall B (d : RF.clause B), hm_decl_fact B d ->
  forall env mu nu, (forall x, mu x = nu x) ->
  SG.symbolic_clause_support mu env d = SG.symbolic_clause_support nu env d.
Proof.
  intros B d Fact. induction Fact; intros env mu nu Same; simpl.
  - now apply hm_decl_term_support_pointwise.
  - now apply IHFact.
Qed.

(** Полное закрытие атомарного телескопа эквивалентно маскированию его
    связанных логических имён до оценки свободных имён. *)
Theorem hm_decl_close_many_support :
  forall xs B (d : RF.clause B), hm_decl_fact B d ->
  forall mu env, (forall b, env b = Cst 0) ->
  SG.symbolic_clause_support mu env (RD.close_many xs d) =
  SG.symbolic_clause_support (hm_decl_mask xs mu) env d.
Proof.
  induction xs as [|x xs IH]; intros B d Fact mu env Env.
  - unfold RD.close_many, hm_decl_mask. simpl.
    apply hm_decl_fact_support_pointwise; auto.
  - change (SG.symbolic_clause_support mu
      (fun o => match o with None => Cst 0 | Some b => env b end)
      (RD.close_body x (RD.close_many xs d)) =
      SG.symbolic_clause_support (hm_decl_mask (x :: xs) mu) env d).
    unfold RD.close_body.
    rewrite (hm_decl_fact_close_support B (RD.close_many xs d)
      (hm_decl_fact_close_many xs B d Fact) x _ _ mu env
      (fun o => match o with None => Cst 0 | Some b => env b end)).
    + rewrite (IH B d Fact _ env Env).
      apply hm_decl_fact_support_pointwise; [exact Fact|].
      intros y. apply hm_decl_mask_cons.
    + exact Env.
    + intros [b|]; simpl; auto.
Qed.

(** ** Поддержка схемы и представленного окружения *)

(** Поддержка образа кода типа — конкатенация поддержек образов всех его
    переменных; образы могут быть произвольными термами. *)
Lemma hm_decl_encode_support_images : forall names rho t,
  term_logical_support (Terms.subst_logical rho (encode_type names t)) =
  flat_map (fun x => term_logical_support (rho (names x))) (type_fv t).
Proof.
  unfold term_logical_support, type_fv.
  intros names rho t. induction t; simpl; try reflexivity;
    unfold tarrow, tpair; simpl;
    rewrite ?IHt1, ?IHt2, ?flat_map_app, ?app_nil_r;
    reflexivity.
Qed.

(** Инъективное кодирование сохраняет принадлежность списку кванторов. *)
Lemma hm_decl_bound_image : forall (names : nat -> variable),
  (forall x y, names x = names y -> x = y) ->
  forall bound x, In (names x) (map names bound) <-> In x bound.
Proof.
  intros names Inject bound x. split.
  - intros H. apply in_map_iff in H as [y [E H]].
    apply Inject in E. now subst y.
  - apply in_map.
Qed.

(** Буквальная поддержка схемы получается применением μ только к её
    свободным именам. μ может отображать их в термы с любыми именами,
    в том числе совпадающими с именами исходных кванторов. *)
Theorem hm_decl_scheme_frame_support :
  forall names mu key s,
  (forall x y, names x = names y -> x = y) ->
  SG.symbolic_clause_support mu
    (RF.closure_env (hm_decl_scheme_frame names key s))
    (RF.closure_clause (hm_decl_scheme_frame names key s)) =
  flat_map (fun x => term_logical_support (mu (names x))) (scheme_fv s).
Proof.
  intros names mu key [bound body Unique] Inject.
  change (SG.symbolic_clause_support mu closed_environment
    (RD.close_many (map names bound)
      (binding_fact (Terms.EVar key) (lift_runtime (encode_type names body)))) =
    flat_map (fun x => term_logical_support (mu (names x)))
      (scheme_fv {| scheme_bound := bound; scheme_body := body;
                    scheme_bound_nodup := Unique |})).
  rewrite hm_decl_close_many_support.
  2: { constructor. }
  2: { intros b. destruct b. }
    cbn [binding_fact RuleSupport.clause_support_by Terms.term_fold].
  change (SG.symbolic_term_support (hm_decl_mask (map names bound) mu)
    closed_environment (lift_runtime (encode_type names body)) =
    flat_map (fun x => term_logical_support (mu (names x)))
      (filter (fun x => negb (existsb (Nat.eqb x) bound)) (type_fv body))).
  rewrite symbolic_term_support_instantiated, apply_bound_env_lift_runtime.
  rewrite hm_decl_encode_support_images.
  unfold scheme_fv. simpl.
  generalize (type_fv body). intro xs.
  induction xs as [|x xs IH]; simpl; [reflexivity|].
  rewrite IH. unfold hm_decl_mask.
  destruct (in_dec variable_eq_dec (names x) (map names bound)) as [In|Out].
  - apply (hm_decl_bound_image names Inject bound x) in In.
    assert (E : existsb (Nat.eqb x) bound = true).
    { apply existsb_exists. exists x. split; auto. apply Nat.eqb_refl. }
    now rewrite E.
  - assert (Not : ~ In x bound).
    { intro H. apply Out. now apply in_map. }
    assert (E : existsb (Nat.eqb x) bound = false).
    { destruct (existsb (Nat.eqb x) bound) eqn:E; [|reflexivity].
      apply existsb_exists in E as [y [Y E]]. apply Nat.eqb_eq in E.
      subst y. contradiction. }
    now rewrite E.
Qed.

(** Поддержка всего представленного окружения — объединение поддержек
    образов свободных переменных его схем, без ограничений на μ. *)
Theorem hm_decl_context_support_images :
  forall names mu g keys ctx,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  SG.symbolic_context_support mu ctx =
  flat_map (fun x => term_logical_support (mu (names x))) (env_fv g).
Proof.
  intros names mu g. induction g as [|s g IH]; intros keys ctx Inject Rep.
  - destruct Rep as [_ [Length Context]].
    destruct keys; [|discriminate]. subst ctx. reflexivity.
  - destruct keys as [|key keys]; [destruct Rep as [_ [L _]]; discriminate|].
    destruct Rep as [Unique [Length Context]].
    inversion Unique as [|? ? Fresh TailUnique]; subst.
    simpl in Length.
    change (SG.symbolic_clause_support mu
      (RF.closure_env (hm_decl_scheme_frame names key s))
      (RF.closure_clause (hm_decl_scheme_frame names key s)) ++
      SG.symbolic_context_support mu
        (map (fun p => hm_decl_scheme_frame names (snd p) (fst p))
          (combine g keys)) =
      flat_map (fun x => term_logical_support (mu (names x)))
        (scheme_fv s ++ env_fv g)).
    rewrite flat_map_app, (hm_decl_scheme_frame_support names mu key s Inject).
    f_equal. eapply IH with (keys := keys); [exact Inject|].
    unfold hm_decl_context_representation. repeat split; auto.
Qed.

(** При переименовании свободных имён получается буквальный список [FV Γ];
    связанным именам и образам μ вне [FV Γ] никаких условий не требуется. *)
Theorem hm_decl_context_support_renamed :
  forall names renamed mu g keys ctx,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  (forall x, In x (env_fv g) -> mu (names x) = LVar (renamed x)) ->
  SG.symbolic_context_support mu ctx = map renamed (env_fv g).
Proof.
  intros names renamed mu g keys ctx Inject Rep Agree.
  rewrite (hm_decl_context_support_images names mu g keys ctx Inject Rep).
  assert (H : forall xs,
    (forall x, In x xs -> mu (names x) = LVar (renamed x)) ->
    flat_map (fun x => term_logical_support (mu (names x))) xs =
      map renamed xs).
  { induction xs as [|x xs IH]; intros A; simpl; [reflexivity|].
    rewrite A by now left. simpl. f_equal.
    apply IH. intros y Y. apply A. now right. }
  now apply H.
Qed.

(** ** Добавление замкнутой статической программы *)

(** Статическая программа HM не содержит свободных логических имён;
    поэтому её добавление не изменяет поддержку лексических кадров. *)
Lemma hm_decl_base_context_support_empty : forall mu,
  SG.symbolic_context_support mu hm_context = [].
Proof.
  intros mu.
  unfold SG.symbolic_context_support, hm_context, hm_program.
  cbn [map flat_map].
  unfold lookup_zero, lookup_succ, type_int, type_bool, type_var, type_lam,
    type_app, type_pair, type_let, typeof, lookup, binding, binding_fact, args3,
    hzero, hsucc, hnil, hcons, hint, hbool, hvar, hlam, happ, hpair, hlet,
    tint, tbool, tarrow, tpair, hm_typeof, hm_binding, hm_lookup,
    v0, v1, v2, v3, v4, v5, v6.
   cbn [RF.closure_env RF.closure_clause RuleSupport.clause_support_by
      RuleSupport.goal_support_by RD.env_binders
    Terms.subst_logical term_fold].
  reflexivity.
Qed.

(** Добавленная статическая программа не влияет на множество свободных имён. *)
Lemma hm_decl_context_with_base_support : forall mu ctx,
  SG.symbolic_context_support mu (ctx ++ hm_context) =
  SG.symbolic_context_support mu ctx.
Proof.
  intros mu ctx. unfold SG.symbolic_context_support.
  rewrite flat_map_app.
  change (SG.symbolic_context_support mu ctx ++
    SG.symbolic_context_support mu hm_context =
    SG.symbolic_context_support mu ctx).
  now rewrite hm_decl_base_context_support_empty, app_nil_r.
Qed.
