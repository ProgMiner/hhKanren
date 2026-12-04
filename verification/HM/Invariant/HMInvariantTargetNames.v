From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.Uniform.PureUniformStructural
  Substitution.Substitution
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalTelescope
  HM.Lexical.HMLexicalStack
  HM.Positions.HMPositionsFamily
  HM.Positions.HMPositionsSaved HM.Positions.HMPositionsRawContext
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Import HM.Lexical.HMLexicalSuppliedFrames.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.

(** * Целевое чтение имён среды в направляемом HM-поиске

    Список ключей не обязан быть раскрыт входным хранилищем. Вместо этого
    он читается оценкой, которую текущая ветвь должна представить.
    Чтение устойчиво к переназначению имён за границей: например, шаг
    существования назначает свежий свидетель именно там. Для обычных
    рёбер чтение переносится на следующую позицию; у ребра запроса
    [rule] оно проверяется для выбранной направляющей подстановки. *)

(** Выбранная голова устанавливает чтение среды тела в любой оценке,
    уравнивающей голову с адресатом и раскрывающей среду адресата. *)
Fixpoint hm_target_back {B} (names : list variable) old level
    (env : environment B) (d : RF.clause B) (p : nat)
    (target : runtime_term) : Prop :=
  (match d in RF.clause C return environment C -> Prop with
   | RF.DAtom _ _ => fun _ => True
   | RF.DImplies g head_p head => fun e =>
       p = head_p -> forall theta,
       hm_saved_target names theta p target ->
       subst_logical theta (apply_bound_env e head) = subst_logical theta target ->
       hm_saved_goal names None e theta g
   | RF.DForall body => fun e =>
       hm_target_back names (S old) level
         (extend_environment (LVar (old, level)) e) body p target
   | RF.DAnd a b => fun e =>
       hm_target_back names old level e a p target /\
       hm_target_back names old level e b p target
   end) env.

(** Обычные и обратные цели читают ключи при всех оценках, совпадающих
    ниже текущей границы. Обратная цель хранит дополнительно контракт
    выбранной клаузы, ещё не выполнившей унификацию головы. *)
Definition hm_target_focus (names : list variable)
    (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ _ env old _ _ rho g =>
      exists pending, forall theta, same_below old rho theta ->
        hm_saved_goal names pending env theta g
  | Guided_indexed_back _ _ env old level _ rho d pred target =>
      (forall theta, same_below old rho theta ->
        hm_saved_target names theta pred target) /\
      hm_target_back names old level env d pred target
  end.

(** Чтение использует именно имена действительного лексического стека. *)
Definition hm_target_origin (p : guided_indexed_position) : Prop :=
  exists names locals,
    hm_family_position_context p = locals ++ hm_context /\
    hm_family_origin_stack names locals /\
    hm_target_focus names p.

(** Если голова типизации уравнена с известным адресатом, второй
    инстанцированный аргумент головы совпадает со списком ключей. *)
Local Lemma hm_target_head_names :
    forall B (env : environment B) (e ns t : term B) names theta target,
    hm_saved_target names theta hm_typeof target ->
    subst_logical theta (apply_bound_env env (args3 e ns t)) =
      subst_logical theta target ->
    subst_logical theta (apply_bound_env env ns) = hm_names names.
Proof.
  intros B env e ns t names theta target [TypeCase _] Eq.
  destruct (TypeCase eq_refl) as [value [typ Value]].
  rewrite Value in Eq. unfold args3 in Eq.
  cbn [apply_bound_env subst_logical] in Eq.
  now inversion Eq.
Qed.

(** Правило применения передаёт один список ключей обеим подцелям. *)
Local Lemma hm_target_type_app_back : forall names old l pred target,
    hm_target_back names old l closed_environment type_app pred target.
Proof.
  intros names old l pred target. cbn [type_app hm_target_back].
  intros -> theta Target Eq.
  pose proof (hm_target_head_names _ _ _ _ _ _ _ _ Target Eq) as Names.
  cbn [v1 apply_bound_env extend_environment subst_logical] in Names.
  cbn [hm_saved_goal]. intro w. split;
    cbn [typeof hm_saved_goal hm_saved_target apply_bound_env args3 subst_logical];
    split; intros P; try discriminate;
    eexists; eexists;
    cbn [v0 v1 v2 v3 v4 apply_bound_env extend_environment subst_logical];
    rewrite Names; reflexivity.
Qed.

(** Правило пары передаёт один список после проверки конструктора типа. *)
Local Lemma hm_target_type_pair_back : forall names old l pred target,
    hm_target_back names old l closed_environment type_pair pred target.
Proof.
  intros names old l pred target. cbn [type_pair hm_target_back].
  intros -> theta Target Eq.
  pose proof (hm_target_head_names _ _ _ _ _ _ _ _ Target Eq) as Names.
  cbn [v1 apply_bound_env extend_environment subst_logical] in Names.
  cbn [hm_saved_goal]. intros w1 w2. split; [exact I|]. split;
    cbn [typeof hm_saved_goal hm_saved_target apply_bound_env args3 subst_logical];
    split; intros P; try discriminate;
    eexists; eexists;
    cbn [v0 v1 v2 v3 v4 v5 apply_bound_env extend_environment subst_logical];
    rewrite Names; reflexivity.
Qed.

(** Абстракция использует новый eigen-ключ перед прежним списком. *)
Local Lemma hm_target_type_lam_back : forall names old l pred target,
    hm_target_back names old l closed_environment type_lam pred target.
Proof.
  intros names old l pred target. cbn [type_lam hm_target_back].
  intros -> theta Target Eq.
  pose proof (hm_target_head_names _ _ _ _ _ _ _ _ Target Eq) as Names.
  cbn [v1 apply_bound_env extend_environment subst_logical] in Names.
  cbn [hm_saved_goal]. intros w1 w2. split; [exact I|].
  intros key. exists key, None, v2. repeat split; try reflexivity.
  cbn [typeof hm_saved_goal hm_saved_target].
  - intros _. eexists. eexists.
    cbn [args3 hcons v0 v1 v2 v3 v4 v5 apply_bound_env extend_environment subst_logical].
    rewrite Names. reflexivity.
  - discriminate.
Qed.

(** Буквальный [let] читает прежний список в запросе и расширенный
    список в продолжении. Типовой свидетель не влияет на это чтение. *)
Local Lemma hm_target_type_let_back : forall names old l pred target,
    hm_target_back names old l closed_environment type_let pred target.
Proof.
  intros names old l pred target. cbn [type_let hm_target_back].
  intros -> theta Target Eq.
  pose proof (hm_target_head_names _ _ _ _ _ _ _ _ Target Eq) as Names.
  cbn [v1 apply_bound_env extend_environment subst_logical] in Names.
  cbn [hm_saved_goal]. intros key w.
  exists key, (Some None), v0. repeat split; try reflexivity;
    cbn [typeof hm_saved_goal hm_saved_target]; try discriminate;
    intros _; eexists; eexists;
    cbn [args3 hcons v0 v1 v2 v3 v4 v5 v6
      apply_bound_env extend_environment subst_logical];
    rewrite Names; reflexivity.
Qed.

(** Поиск индекса начинается с полного списка ключей. *)
Local Lemma hm_target_type_var_back : forall names old l pred target,
    hm_target_back names old l closed_environment type_var pred target.
Proof.
  intros names old l pred target. cbn [type_var hm_target_back].
  intros -> theta Target Eq.
  pose proof (hm_target_head_names _ _ _ _ _ _ _ _ Target Eq) as Names.
  cbn [v1 apply_bound_env extend_environment subst_logical] in Names.
  cbn [hm_saved_goal]. intros w. split.
  - cbn [lookup hm_saved_goal hm_saved_target]. split; [discriminate|].
    intros _. exists [], names. eexists. eexists. split; [reflexivity|].
    cbn [args3 v0 v1 v2 v3 apply_bound_env extend_environment subst_logical].
    rewrite Names. reflexivity.
  - cbn [binding hm_saved_goal hm_saved_target].
    split; discriminate.
Qed.

(** При рекурсивном поиске индекса уравнение головы снимает ровно один
    ключ с адресуемого суффикса. *)
Local Lemma hm_target_lookup_succ_back : forall names old l pred target,
    hm_target_back names old l closed_environment lookup_succ pred target.
Proof.
  intros names old l pred target. cbn [lookup_succ hm_target_back].
  intros -> theta [_ Target] Eq.
  destruct (Target eq_refl) as [prefix [suffix [index [name [Names Value]]]]].
  rewrite Value in Eq.
  cbn [args3 hsucc hcons v0 v1 v2 v3 apply_bound_env extend_environment subst_logical]
    in Eq.
  destruct suffix as [|key tail]; [discriminate|].
  cbn [hm_names hcons args3] in Eq.
  unfold args3, hcons in Eq.
  assert (Rest : theta (S (S old), l) = hm_names tail) by congruence.
  cbn [hm_saved_goal lookup hm_saved_target]. split; [discriminate|].
  intros _. exists (prefix ++ [key]), tail. eexists. eexists. split.
  - rewrite Names. now rewrite <- app_assoc.
  - cbn [args3 v0 v1 v2 v3 apply_bound_env extend_environment subst_logical].
    rewrite Rest. reflexivity.
Qed.

(** Контракт выбора действует для всей статической программы. *)
Local Lemma hm_target_program_back : forall d names old l pred target,
    In d hm_program ->
    hm_target_back names old l closed_environment d pred target.
Proof.
  intros d names old l pred target Prog. unfold hm_program in Prog.
  destruct Prog as [E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]; subst d;
    try exact I; eauto using hm_target_lookup_succ_back,
      hm_target_type_var_back, hm_target_type_lam_back,
      hm_target_type_app_back, hm_target_type_pair_back,
      hm_target_type_let_back.
Qed.

(** Фактный кадр, введённый лямбдой или [let], не передаёт среду телу. *)
Local Lemma hm_target_fact_back :
    forall B (d : RF.clause B) b, hm_binder_fact_tree b d ->
    forall names old l env pred target,
    hm_target_back names old l env d pred target.
Proof.
  intros B d. induction d; intros b Fact names old l env pred target;
    simpl in *; try contradiction; eauto.
  destruct Fact. split; eauto.
Qed.

(** Предоставленная схема после открытия кванторов также не имеет тела. *)
Local Lemma hm_target_supplied_back :
    forall B (d : RF.clause B) key, hm_supplied_binding key d ->
    forall names old l env pred target,
    hm_target_back names old l env d pred target.
Proof.
  intros B d. induction d; intros key Fact names old l env pred target;
    simpl in *; try contradiction; eauto.
Qed.

(** Фактор и поглощение вместе дают совпадение самой остаточной оценки
    с целью на старых идентификаторах, без ограничения уровней. *)
Local Lemma hm_target_factor_same :
    forall old rho mu sigma,
    SI.symbolic_factor old rho mu sigma -> guided_absorbs sigma mu ->
    same_below old rho sigma.
Proof.
  intros old rho mu sigma Factor Abs x Old. rewrite <- (Factor x Old).
  apply Abs.
Qed.

(** В корне достаточно чтения при [rho]. Сырая граница аргумента [ns]
    переносит его на любую подстановку, совпадающую с [rho] ниже границы.
    Канонический вход [alpha] при этом не обязан раскрывать [ns]. *)
Theorem hm_target_open_root :
    forall local e ns t keys old level alpha rho,
    hm_supplied_stack keys local ->
    ids_below old ns -> subst_logical rho ns = hm_names keys ->
    hm_target_origin
      (Guided_indexed_goal Empty_set (local ++ hm_context) closed_environment
        old level alpha rho (typeof e ns t)).
Proof.
  intros local e ns t keys old level alpha rho Stack Old Names.
  exists keys, local. split; [reflexivity|].
  split.
  { clear Names. induction Stack; [constructor|].
    now apply hm_family_origin_supplied. }
  exists None. intros theta Agree.
  cbn [hm_saved_goal typeof hm_saved_target].
  split; [|discriminate]. intros _.
  exists (subst_logical theta e), (subst_logical theta t).
  rewrite apply_bound_env_runtime. cbn [args3 subst_logical].
  now rewrite <- (subst_logical_same_below old rho theta ns Old Agree), Names.
Qed.

(** При сырой корректности и свежести обычные рёбра сохраняют целевое
    чтение, включая продолжение [rule]. Факторизация вместе с поглощением
    даёт нужное совпадение ниже старой границы; в обратном фокусе сырая
    корректность ограничивает имена головы и адресата. Для запроса [rule]
    новое целевое решение выбирает локальный контракт, а не эта лемма. *)
Theorem hm_target_origin_step :
    forall parent child,
    guided_indexed_step parent child ->
    hm_raw_position_wf parent ->
    hm_family_position_fresh parent ->
    hm_target_origin parent ->
    ~ guided_indexed_query_edge parent child ->
    hm_target_origin child.
Proof.
  intros parent child Step Raw Fresh
    (names & locals & Context & Origin & Focus) NotQuery.
  destruct Step;
    cbn [hm_target_focus hm_family_position_context guided_indexed_query_edge]
      in *.
  - destruct Focus as [pending F]. exists names, locals.
    split; [exact Context|]. split; [exact Origin|]. exists pending.
    intros theta Agree. exact (proj1 (F theta Agree)).
  - destruct Focus as [pending F]. exists names, locals.
    split; [exact Context|]. split; [exact Origin|]. exists pending.
    intros theta Agree.
    destruct H as [Grow [_ [_ [_ [Factor Abs]]]]].
    assert (Same : same_below old rho theta).
    { eapply same_below_trans; [exact Grow| |exact Agree].
      eapply hm_target_factor_same; eauto. }
    exact (proj2 (F theta Same)).
  - destruct Focus as [pending F]. exists names, locals.
    split; [exact Context|]. split; [exact Origin|]. exists pending.
    intros theta Agree. exact (proj1 (F theta Agree)).
  - destruct Focus as [pending F]. exists names, locals.
    split; [exact Context|]. split; [exact Origin|]. exists pending.
    intros theta Agree. exact (proj2 (F theta Agree)).
  - destruct Focus as [pending F]. exists names, locals.
    split; [exact Context|]. split; [exact Origin|]. exists pending.
    intros theta Agree. apply F.
    eapply same_below_trans; [|exact H0|exact Agree]. lia.
  - destruct Focus as [pending F]. exists names, locals.
    split; [exact Context|]. split; [exact Origin|]. exists (Some (old, S l)).
    intros theta Agree. apply F. intros x X. apply Agree. lia.
  - destruct Focus as [pending F].
    assert (Rho : same_below old rho rho) by (intros x X; reflexivity).
    destruct (F rho Rho) as
      [key [b [typ [Pending [Shape [Key Body]]]]]].
    cbn [hm_family_position_fresh hm_family_goal_fresh] in Fresh.
    destruct Fresh as [_ [[b' [typ' [key' [Shape' [Key' Fresh]]]]] _]].
    rewrite Shape in Shape'. unfold binding_fact in Shape'.
    assert (b = b') by congruence. subst b'.
    rewrite Key in Key'. inversion Key'; subst key'.
    assert (NotIn : ~ In key names).
    { eapply (hm_family_context_fresh_raw_stack names locals ctx key);
        [exact (hm_family_origin_is_raw names locals Origin)|
          exact Context|exact Fresh]. }
    subst d. exists (key :: names),
      ({| RF.closure_binders := B;
          RF.closure_clause := binding_fact (BVar b) typ;
          RF.closure_env := env |} :: locals).
    split; [now rewrite Context|].
    split; [now apply hm_family_origin_lambda|]. exists None.
    intros theta Agree. destruct (F theta Agree) as
      [key' [b' [typ'' [Pending' [Shape'' [Key'' Body']]]]]].
    rewrite Pending in Pending'. inversion Pending'; subst key'. exact Body'.
  - destruct Focus as [pending F].
    exists names, locals. split; [exact Context|]. split; [exact Origin|].
    split; [exact F|].
    rewrite Context in H. apply in_app_or in H as [Member|Member].
    + pose proof (hm_family_origin_is_raw names locals Origin) as RawStack.
      destruct (hm_saved_raw_member_fact names locals RawStack _ Member)
        as [[b Fact]|[key Scheme]].
      * eapply hm_target_fact_back. exact Fact.
      * eapply hm_target_supplied_back. exact Scheme.
    + unfold hm_context in Member. apply in_map_iff in Member as
        [program_clause [Eq Prog]].
      change (hm_target_back names old l
        (RF.closure_env {| RF.closure_binders := C;
          RF.closure_clause := d; RF.closure_env := ce |})
        (RF.closure_clause {| RF.closure_binders := C;
          RF.closure_clause := d; RF.closure_env := ce |})
        p (apply_bound_env env t)).
      rewrite <- Eq. simpl. now apply hm_target_program_back.
  - destruct Focus as [Target Back].
    exists names, locals. split; [exact Context|]. split; [exact Origin|].
    exists None. intros theta Agree.
    assert (Same : same_below old rho theta).
    { eapply same_below_trans; [exact (proj1 H0)| |exact Agree].
      eapply hm_target_factor_same; eauto. }
    eapply Back; [reflexivity|exact (Target theta Same)|].
    cbn [hm_raw_position_wf RF.clause_wf] in Raw.
    destruct Raw as [_ [Env [[_ Head] [Tgt _]]]].
    assert (HeadIDs : ids_below old (apply_bound_env env head)).
    { pose proof (instantiate_wf head env old l _ Head Env eq_refl) as WF.
      exact (proj1 WF). }
    rewrite <- (subst_logical_same_below old rho theta _ HeadIDs Same),
      <- (subst_logical_same_below old rho theta _ Tgt Same).
    exact H.
  - destruct Focus as [Target [Left Right]].
    exists names, locals. split; [exact Context|]. split; [exact Origin|].
    split; [exact Target|exact Left].
  - destruct Focus as [Target [Left Right]].
    exists names, locals. split; [exact Context|]. split; [exact Origin|].
    split; [exact Target|exact Right].
  - destruct Focus as [Target Back].
    exists names, locals. split; [exact Context|]. split; [exact Origin|].
    split; [|exact Back]. intros theta Agree. apply Target.
    eapply same_below_trans; [|exact H0|exact Agree]. lia.
  - exfalso. apply NotQuery. reflexivity.
  - destruct Focus as [pending F].
    assert (Rho : same_below old rho rho) by (intros x X; reflexivity).
    destruct (F rho Rho) as
      [key [b [typ [Pending [Shape [Key [Query Body]]]]]]].
    cbn [hm_family_position_fresh hm_family_goal_fresh] in Fresh.
    destruct Fresh as [_ [_ [_ [b' [typ' [key' [Shape' [Key' Fresh]]]]]]]].
    rewrite Shape in Shape'. unfold binding_fact in Shape'.
    assert (Outer :
      RuleFormulas.binders_outer n b = RuleFormulas.binders_outer n b')
      by congruence.
    apply hm_saved_telescope_outer_injective in Outer. subst b'.
    rewrite Key in Key'. inversion Key'; subst key'.
    assert (NotIn : ~ In key names).
    { eapply (hm_family_context_fresh_raw_stack names locals ctx key);
        [exact (hm_family_origin_is_raw names locals Origin)|
          exact Context|exact Fresh]. }
    subst d.
    destruct (hm_prepare_open_binding B env old l alpha q n a b typ
      vs a' d' matching H0) as [opened Prepared]. subst d'.
    exists (key :: names),
      ({| RF.closure_binders := B;
          RF.closure_clause := SG.symbolic_derived mu
            (fun x => StoreImpl.lookup x matching) env q a'
            (binding_fact (BVar b) opened) vs ctx;
          RF.closure_env := env |} :: locals).
    split; [now rewrite Context|]. split.
    + rewrite Context. eapply hm_family_origin_let; eauto.
      apply hm_binding_fact_is_binder_tree.
    + exists None. intros theta Agree.
      assert (Same : same_below old rho theta).
      { match goal with R : guided_indexed_refinement _ _ _ _ _ _ |- _ =>
          destruct R as [Grow [_ [_ [_ [Factor Abs]]]]]
        end.
        eapply same_below_trans; [exact Grow| |exact Agree].
        eapply hm_target_factor_same; eauto. }
      destruct (F theta Same) as
        [key' [b' [typ'' [Pending' [Shape'' [Key'' [_ Body']]]]]]].
      rewrite Pending in Pending'. inversion Pending'; subst key'.
      exact Body'.
Qed.
