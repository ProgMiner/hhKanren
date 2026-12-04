From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  Rule.Reduction.Symbolic.RuleReductionSymbolicSupport
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.RuleFormulas.
Require Export HM.Declarative.HMDeclarativeContextRepresentation.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.

(** * Лексическое представление декларативного окружения

    Имена типов кодируются логическими переменными; ключи кадров являются
    eigen-именами и попарно различны. Кванторы принадлежат каждой схеме,
    а не общему окружению. Здесь вычисляется мономорфная поддержка
    канонических кадров; общий расчёт для схем с кванторами дан
    в [HMDeclarativeContextPoly]. *)

(** Подстановка на коде монотипа может переименовывать его переменные
    произвольным отображением, не ограничивая остальные логические имена. *)
Lemma hm_decl_type_solution_support :
  forall names renamed mu t,
  (forall x, In x (type_fv t) -> mu (names x) = LVar (renamed x)) ->
  term_logical_support (Terms.subst_logical mu (encode_type names t)) =
    map renamed (type_fv t).
Proof.
  intros names renamed mu t. induction t; intros Agree;
    cbn [type_fv encode_type] in *.
  - cbn [subst_logical]. rewrite Agree by now left. reflexivity.
  - reflexivity.
  - reflexivity.
  - change (term_logical_support (subst_logical mu (encode_type names t1)) ++
      term_logical_support (subst_logical mu (encode_type names t2)) =
      map renamed (type_fv t1 ++ type_fv t2)).
    rewrite IHt1, IHt2, map_app; auto;
      intros x X; apply Agree; apply in_or_app; auto.
  - change (term_logical_support (subst_logical mu (encode_type names t1)) ++
      term_logical_support (subst_logical mu (encode_type names t2)) =
      map renamed (type_fv t1 ++ type_fv t2)).
    rewrite IHt1, IHt2, map_app; auto;
      intros x X; apply Agree; apply in_or_app; auto.
Qed.

(** Для мономорфного кадра поддержка образа равна образу свободных
    переменных типа; eigen-ключ не вносит логических переменных. *)
Lemma hm_decl_mono_frame_support :
  forall names renamed mu key t,
  (forall x, In x (type_fv t) -> mu (names x) = LVar (renamed x)) ->
  SG.symbolic_clause_support mu
    (RF.closure_env (hm_decl_scheme_frame names key (mono t)))
    (RF.closure_clause (hm_decl_scheme_frame names key (mono t))) =
  map renamed (type_fv t).
Proof.
  intros names renamed mu key t Agree.
  cbn [hm_decl_scheme_frame mono RD.close_many binding_fact
      RuleSupport.clause_support_by Terms.term_fold].
  change (SG.symbolic_term_support mu closed_environment
    (lift_runtime (encode_type names t)) = map renamed (type_fv t)).
  rewrite symbolic_term_support_instantiated, apply_bound_env_lift_runtime.
  now apply hm_decl_type_solution_support.
Qed.

(** Поддержка стека мономорфных кадров — образ свободных переменных всех
    типов. Это покрывает лямбда-кадры, но не полиморфные кадры [let]. *)
Theorem hm_decl_mono_context_support :
  forall names renamed mu ts keys ctx,
  hm_decl_context_representation names (map mono ts) keys ctx ->
  (forall x, In x (env_fv (map mono ts)) ->
    mu (names x) = LVar (renamed x)) ->
  SG.symbolic_context_support mu ctx =
    map renamed (env_fv (map mono ts)).
Proof.
  intros names renamed mu ts. induction ts as [|t ts IH];
    intros keys ctx Rep Agree.
  - destruct Rep as [_ [Length Context]].
    destruct keys; [|discriminate]. subst ctx. reflexivity.
  - destruct keys as [|key keys]; [destruct Rep as [_ [L _]]; discriminate|].
    destruct Rep as [Unique [Length Context]].
    inversion Unique as [|? ? Fresh TailUnique]; subst.
    simpl in Length.
    change (SG.symbolic_clause_support mu
      (RF.closure_env (hm_decl_scheme_frame names key (mono t)))
      (RF.closure_clause (hm_decl_scheme_frame names key (mono t))) ++
      SG.symbolic_context_support mu
        (map (fun p => hm_decl_scheme_frame names (snd p) (fst p))
          (combine (map mono ts) keys)) =
      map renamed (scheme_fv (mono t) ++ env_fv (map mono ts))).
    assert (FreeMono : scheme_fv (mono t) = type_fv t).
    { unfold scheme_fv, mono. simpl.
      induction (type_fv t); simpl; now rewrite ?IHl. }
    rewrite FreeMono, map_app.
    rewrite (hm_decl_mono_frame_support names renamed mu key t).
    + f_equal. eapply IH with (keys := keys).
      * unfold hm_decl_context_representation. repeat split; auto.
      * intros x X. apply Agree. simpl. rewrite FreeMono.
        apply in_or_app. now right.
    + intros x X. apply Agree. simpl. rewrite FreeMono.
      apply in_or_app. now left.
Qed.

(** Для представленного мономорфного окружения множество кванторов
    фактической формулы разности совпадает с [Gen]. Инъективность нужна,
    чтобы два декларативных имени не слились при переименовании. *)
Theorem hm_decl_mono_generalization_support :
  forall names renamed mu ts keys ctx t x,
  (forall x y, renamed x = renamed y -> x = y) ->
  hm_decl_context_representation names (map mono ts) keys ctx ->
  (forall y, In y (env_fv (map mono ts)) ->
    mu (names y) = LVar (renamed y)) ->
  (In (renamed x)
    (nodup variable_eq_dec
      (RD.list_minus (term_logical_support (encode_type renamed t))
        (SG.symbolic_context_support mu ctx))) <->
   In x (scheme_bound (Gen (map mono ts) t))).
Proof.
  intros names renamed mu ts keys ctx t x Inject Rep Agree.
  rewrite (hm_decl_mono_context_support names renamed mu ts keys ctx Rep Agree).
  rewrite nodup_In, RD.list_minus_spec.
  cbn [Gen scheme_bound].
  rewrite gen_vars_spec.
  rewrite <- (encode_type_occurs renamed Inject t x).
  rewrite runtime_support_occurs.
  split; intros [A B]; split; auto.
  - intros X. apply B. now apply in_map.
  - intros X. apply in_map_iff in X as [y [Equal InEnv]].
    apply Inject in Equal. subst y. contradiction.
Qed.
