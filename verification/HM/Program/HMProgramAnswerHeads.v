From Stdlib Require Import List Arith Lia Sorting.Permutation.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Substitution.SubstitutionNormal
  Unification.Unification
  Unification.UnificationSoundness
  HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalSuppliedFrames HM.Lexical.HMLexicalDerived
  HM.Lexical.HMLexicalTelescope HM.Program.HMProgramMatchingControl
  Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Search.RuleSearchAnswerMultiplicity.
Require Rule.RuleFormulas Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch
  Rule.Derived.RuleDerivedActualWitnesses.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.

(** * Однозначный выбор статической головы и лексического факта

    Статические головы различаются предикатом и наблюдаемыми входами;
    в лексическом стеке один жёсткий ключ выбирает не более одного
    линейного факта. Контракты выбора ограничивают число выдач,
    не обещая успеха унификации головы. *)

(** Если обе стороны упакованы как три аргумента, успешная унификация
    устанавливает равенство соответствующих полей. *)
Lemma hm_success_fields : forall a b c x y z s mid rho,
  unify [(args3 a b c, args3 x y z)] s (Some mid) ->
  store_model rho (store mid) ->
  store_model rho (store s) /\
  subst_logical rho a = subst_logical rho x /\
  subst_logical rho b = subst_logical rho y /\
  subst_logical rho c = subst_logical rho z.
Proof.
  intros a b c x y z s mid rho U M.
  destruct (unify_single_model_sound _ _ _ _ _ U M) as [A Eq].
  cbn [args3 subst_logical] in Eq. injection Eq. auto.
Qed.

(** Жёсткие входные поля цели передаются голове после унификации. *)
Lemma hm_success_inputs : forall a b c x y z s mid X Y,
  unify [(args3 a b c, args3 x y z)] s (Some mid) ->
  state_observes s x X -> state_observes s y Y ->
  state_observes mid a X /\ state_observes mid b Y.
Proof.
  intros a b c x y z s mid X Y U ObsX ObsY. split;
    intros rho M;
    destruct (hm_success_fields _ _ _ _ _ _ _ _ _ U M) as [I [A [B C]]];
    [rewrite A; now apply ObsX|rewrite B; now apply ObsY].
Qed.

(** Одна лексическая клауза содержит ровно один факт под конечным
    телескопом. Ключ при любом раскрытии остаётся заданным eigen-именем. *)
Fixpoint hm_linear_key {B} (d : RF.clause B) :
    environment B -> variable -> Prop :=
  match d in RF.clause C return environment C -> variable -> Prop with
  | RF.DAtom p h => fun env key =>
      p = hm_binding /\ exists typ, apply_bound_env env h = Con (EVar key) typ
  | RF.DForall body => fun env key => forall w,
      hm_linear_key body (extend_environment w env) key
  | _ => fun _ _ => False
  end.

(** Буквальная форма предоставленного факта даёт требуемый вход. *)
Lemma hm_linear_supplied : forall B (d : RF.clause B) env key,
  hm_supplied_binding key d -> hm_linear_key d env key.
Proof.
  intros B d. induction d; intros env key H; simpl in *;
    try contradiction; auto.
  - destruct H as [-> (typ & ->)]. split; [reflexivity|].
    exists (apply_bound_env env typ). reflexivity.
Qed.

(** Преобразования вывода [let] сохраняют связанный жёсткий ключ.
    Фактность необходима отдельно: клауза не получит тела или суммы. *)
Lemma hm_linear_binder : forall B (d : RF.clause B) b env key,
  hm_rule_binder_keyed b d -> hm_matching_fact_clause d ->
  env b = EVar key -> hm_linear_key d env key.
Proof.
  intros B d. induction d; intros b env key H Fact E; simpl in *;
    try contradiction.
  - destruct H as [-> (typ & ->)]. split; [reflexivity|].
    exists (apply_bound_env env typ). simpl. now rewrite E.
  - intro w. eapply IHd with (b := Some b); eauto.
Qed.

(** Реальная производная из открытого фактного заключения имеет один
    жёсткий ключ независимо от вычисленного типа и его обобщения. *)
Lemma hm_linear_derived : forall B s (N : store_normalizes (store s))
    (env : environment B) q a (d : RF.clause B) vs sigma ctx b key,
  hm_rule_binder_keyed b d -> hm_matching_fact_clause d ->
  env b = EVar key ->
  hm_linear_key (RD.derive_ctx s N env q a d vs sigma ctx) env key.
Proof.
  intros B s N env q a d vs sigma ctx b key Keyed Fact E.
  eapply hm_linear_binder with (b := b); [|now apply hm_matching_derive_fact|].
  - unfold RD.derive_ctx, RD.derive.
    apply hm_rule_binder_keyed_close_many.
    apply hm_rule_binder_keyed_substitution.
    now apply hm_rule_binder_keyed_substitution.
  - exact E.
Qed.

(** При раскрытии заключения [let] типовой параметр может измениться,
    но ключ остаётся тем же связанным именем внешнего окружения. *)
Lemma hm_actual_open_binding : forall B (env : environment B) s
    (N : store_normalizes (store s)) level q n a b
    (typ : term (RF.binders n B)) vs a' d' sigma prepared,
  RP.prepare level s N env q n a
    (binding_fact (BVar (RuleFormulas.binders_outer n b)) typ) =
    Some (vs, a', d', sigma, prepared) ->
  exists u : term B, d' = binding_fact (BVar b) u.
Proof.
  intros B env s N level q n a b typ vs a' d' sigma prepared P.
  destruct (RuleDerivedActualWitnesses.prepare_opened_telescope_exact
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ P) as [_ ->].
  apply hm_telescope_open_binding.
Qed.

(** Клаузы могут переставляться планировщиком, но для каждого eigen-имени
    в лексическом контексте остаётся ровно один кандидат. *)
Definition hm_linear_stack (keys : list variable) (local : RF.context) : Prop :=
  exists ordered, Permutation local ordered /\ NoDup keys /\
    Forall2 (fun key c =>
      hm_linear_key (RF.closure_clause c) (RF.closure_env c) key) keys ordered.

(** Исходный стек предоставленных фактов является линейным. *)
Lemma hm_linear_stack_supplied : forall keys local,
  hm_supplied_frames keys local -> hm_linear_stack keys local.
Proof.
  intros keys local (ordered & Perm & Stack).
  exists ordered. split; [exact Perm|].
  clear local Perm.
  induction Stack as [|k ks c cs S [Nd F] New H].
  - split; constructor.
  - split; constructor; auto. now apply hm_linear_supplied.
Qed.

(** Свежий ключ добавляет к старому стеку одну линейную клаузу. *)
Lemma hm_linear_stack_push : forall keys local key c,
  hm_linear_stack keys local -> ~ In key keys ->
  hm_linear_key (RF.closure_clause c) (RF.closure_env c) key ->
  hm_linear_stack (key :: keys) (c :: local).
Proof.
  intros keys local key c (ordered & Perm & Nd & F) New C.
  exists (c :: ordered). repeat split; constructor; assumption.
Qed.

(** Факт с другим предикатом не отвечает; при запросе [binding]
    несовпадающие ключи не унифицируются. *)
Lemma hm_linear_back_spec : forall B (d : RF.clause B) env key ctx level
    p t s query n (P : state -> Prop),
  hm_linear_key d env key -> RS.backchain_wf ctx env level d t s ->
  (p = hm_binding -> exists typ, t = Con (EVar query) typ) ->
  (p = hm_binding -> key = query -> 1 <= n /\ forall out, P out) ->
  answer_spec (RS.RBackchain ctx env level d p t s) n P.
Proof.
  intros B d. induction d;
    intros env key ctx level p target s query n' P Linear W Target Keep;
    cbn [hm_linear_key] in Linear; try contradiction.
  - destruct Linear as [-> (typ & Head)].
    eapply spec_back_atom; [exact W|].
    intros out <- U Out.
    destruct (Target eq_refl) as (ty & ->). rewrite Head in U.
    destruct Out as [_ [N _]].
    pose proof (proj2 (unify_single_model_sound _ _ _ _ _ U
      (normal_substitution_is_model _ N))) as Eq.
    cbn [subst_logical] in Eq. assert (key = query) by congruence.
    destruct (Keep eq_refl H) as [A C]. auto.
  - eapply spec_back_forall; [exact W|]. intro W'.
    eapply IHd; eauto.
Qed.

(** Вариант для сырого логического порта ключа: его жёсткий образ уже
    установлен ответом [lookup] и не изменяется дальнейшей унификацией. *)
Lemma hm_linear_back_observed : forall B (d : RF.clause B) env key ctx level
    raw typ s query n (P : state -> Prop),
  hm_linear_key d env key ->
  RS.backchain_wf ctx env level d (Con raw typ) s ->
  state_observes s raw (EVar query) ->
  (key = query -> 1 <= n /\ forall out, P out) ->
  answer_spec (RS.RBackchain ctx env level d hm_binding (Con raw typ) s)
    n P.
Proof.
  intros B d. induction d; intros env key ctx level raw typ s query n' P
    Linear W Obs Keep; cbn [hm_linear_key] in Linear; try contradiction.
  - destruct Linear as [-> (ty & Head)].
    eapply spec_back_atom; [exact W|].
    intros out _ U Out. rewrite Head in U.
    destruct Out as [_ [N _]].
    set (rho := normal_substitution (store out) N).
    destruct (unify_single_model_sound _ _ _ _ rho U
      (normal_substitution_is_model _ N)) as [Mo Eq].
    cbn [subst_logical] in Eq. rewrite (Obs rho Mo) in Eq.
    assert (key = query) by congruence.
    destruct (Keep H) as [A C]. auto.
  - eapply spec_back_forall; [exact W|]. intro W'.
    eapply IHd; eauto.
Qed.

(** Для двух статических предикатов весь лексический префикс имеет
    нулевой бюджет: в нём только факты [binding]. *)
Lemma hm_select_locals_other : forall keys local ctx level p t s P,
  hm_linear_stack keys local -> p <> hm_binding ->
  select_specs ctx level p t s P local 0.
Proof.
  intros keys local ctx level p t s P (ordered & Perm & Nd & F) Ne.
  eapply select_specs_permute with (a := ordered); [now symmetry|].
  clear local Perm Nd.
  induction F as [|key c keys ordered K Pair IH]; [constructor|].
  change 0 with (0 + 0). econstructor; [|exact IH].
  intro W. eapply hm_linear_back_spec with (query := (0, 0));
    [exact K|exact W| |].
  all: intros E; contradiction.
Qed.

(** При обращении к лексическому стеку бюджет равен одному только если
    ключ присутствует. При отсутствии ключа он равен нулю. *)
Lemma hm_select_locals_binding : forall keys local ctx level raw typ s key,
  hm_linear_stack keys local -> state_observes s raw (EVar key) ->
  select_specs ctx level hm_binding (Con raw typ) s (fun _ => True) local
    (if in_dec variable_eq_dec key keys then 1 else 0).
Proof.
  intros keys local ctx level raw typ s key (ordered & Perm & Nd & F) Obs.
  eapply select_specs_permute with (a := ordered); [now symmetry|].
  clear local Perm.
  induction F as [|k c keys ordered K Pair IH]; [constructor|].
  inversion Nd as [|? ? New Nd']; subst. specialize (IH Nd').
  destruct (variable_eq_dec key k) as [->|Ne].
  - destruct (in_dec variable_eq_dec k (k :: keys)) as [_|Bad];
      [|exfalso; apply Bad; now left].
    destruct (in_dec variable_eq_dec k keys); [contradiction|].
    change 1 with (1 + 0). econstructor; [|exact IH].
    intro W. eapply hm_linear_back_observed; [exact K|exact W|exact Obs|].
    auto.
  - assert (Mem : In key (k :: keys) <-> In key keys) by
      (simpl; intuition congruence).
    destruct (in_dec variable_eq_dec key (k :: keys));
      destruct (in_dec variable_eq_dec key keys); try tauto;
      [change 1 with (0 + 1)|change 0 with (0 + 0)];
      econstructor; try exact IH;
      intro W; eapply hm_linear_back_observed;
    try exact K; try exact W; try exact Obs; intuition congruence.
Qed.

(** Контракт одной статической клаузы с пустым окружением. *)
Definition hm_static_spec ctx level p target s P d n : Prop :=
  RS.backchain_wf ctx closed_environment level d target s ->
  answer_spec (RS.RBackchain ctx closed_environment level d p target s) n P.

(** Каждая из девяти клауз образует один отдельный кандидат при выборе. *)
Lemma hm_static_select :
  forall ctx level p target s P nz ns ni nb nv nl na np nt,
  hm_static_spec ctx level p target s P lookup_zero nz ->
  hm_static_spec ctx level p target s P lookup_succ ns ->
  hm_static_spec ctx level p target s P type_int ni ->
  hm_static_spec ctx level p target s P type_bool nb ->
  hm_static_spec ctx level p target s P type_var nv ->
  hm_static_spec ctx level p target s P type_lam nl ->
  hm_static_spec ctx level p target s P type_app na ->
  hm_static_spec ctx level p target s P type_pair np ->
  hm_static_spec ctx level p target s P type_let nt ->
  select_specs ctx level p target s P hm_context
    (nz + (ns + (ni + (nb + (nv + (nl + (na + (np + (nt + 0))))))))).
Proof.
  intros. unfold hm_context, hm_program. simpl.
  repeat (econstructor; [eassumption|]). constructor.
Qed.

(** Статические клаузы состоят из телескопа и ровно одной головы.
    Этот разбор не отождествляет зависимые окружения. *)
Ltac hm_open_static_clause :=
  unfold hm_static_spec;
  unfold lookup_zero, lookup_succ, type_int, type_bool, type_var, type_lam,
    type_app, type_pair, type_let;
  let W := fresh "BackWf" in
  intro W;
  repeat (eapply spec_back_forall; [exact W|clear W; intro W]);
  first [eapply spec_back_atom; [exact W|]
        |eapply spec_back_rule; [exact W|]].

(** Ни одна статическая клауза не отвечает на предикат [binding]. *)
Lemma hm_select_program_binding : forall ctx level target s,
  select_specs ctx level hm_binding target s (fun _ => True) hm_context 0.
Proof.
  intros. apply (hm_static_select _ _ _ _ _ _ 0 0 0 0 0 0 0 0 0);
    hm_open_static_clause; intros ? Bad; discriminate Bad.
Qed.

(** Если поиск имени завершился ответом, в нём третий порт содержит
    именно ключ из [nth_error]; иначе контракт не предъявляет ответа. *)
Definition hm_lookup_post keys i raw (out : state) : Prop :=
  exists key, nth_error keys i = Some key /\ state_observes out raw (EVar key).

(** Для фиксированных индекса и списка имён достаточно одной головы
    [lookup]. Рекурсия идёт по уже раскрытому натуральному индексу. *)
Theorem hm_spec_lookup : forall i xs keys local B (env : environment B)
    level x names raw s,
  hm_linear_stack keys local ->
  RS.leaf_wf (local ++ hm_context) env level (lookup x names raw) s ->
  state_observes s (apply_bound_env env x) (hm_index i) ->
  state_observes s (apply_bound_env env names) (hm_names xs) ->
  answer_spec (RS.RLeaf (local ++ hm_context) env level
    (lookup x names raw) s) 1 (hm_lookup_post xs i (apply_bound_env env raw)).
Proof.
  induction i as [|i IH]; intros xs keys local B env level x names raw s
    Linear W Index Names.
  all: apply spec_atom; [exact W|].
  all: cbn [apply_bound_env args3].
  all: change 1 with (0 + 1); apply select_specs_app;
    [eapply hm_select_locals_other; [exact Linear|discriminate]|].
  - apply (hm_static_select _ _ _ _ _ _ 1 0 0 0 0 0 0 0 0).
    3-9: hm_open_static_clause; intros ? Bad; discriminate Bad.
    + hm_open_static_clause. intros out _ U Out. split; [lia|].
      destruct xs as [|key xs].
      * pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
          U Index Names) as [_ Obs].
        destruct (state_observes_consistent _ _ _ Out Obs) as [rho Eq].
        discriminate Eq.
      * exists key. split; [reflexivity|]. intros rho Mo.
        destruct (hm_success_fields _ _ _ _ _ _ _ _ _ U Mo)
          as [Init [_ [EqName EqResult]]].
        rewrite (Names rho Init) in EqName. cbn [subst_logical hcons] in EqName.
        cbn [v0 v1 apply_bound_env extend_environment] in EqName, EqResult.
        cbn [fresh fst subst_logical] in EqResult.
        injection EqName. congruence.
    + hm_open_static_clause. intros mid _ U W' _.
      pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
        U Index Names) as [Obs _].
      destruct (state_observes_consistent _ _ _ (proj1 W') Obs) as [rho E].
      discriminate E.
  - apply (hm_static_select _ _ _ _ _ _ 0 1 0 0 0 0 0 0 0).
    3-9: hm_open_static_clause; intros ? Bad; discriminate Bad.
    + hm_open_static_clause. intros out _ U Out.
      pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
        U Index Names) as [Obs _].
      destruct (state_observes_consistent _ _ _ Out Obs) as [rho E].
      discriminate E.
    + hm_open_static_clause. intros mid _ U W' _.
      pose proof (hm_success_inputs _ _ _ _ _ _ _ _ _ _
        U Index Names) as [ObsI ObsNs].
      destruct xs as [|key xs].
      * destruct (state_observes_consistent _ _ _ (proj1 W') ObsNs)
          as [rho Eq]. discriminate Eq.
      * cbn [apply_bound_env hsucc hcons] in ObsI, ObsNs.
        match type of ObsI with
        | state_observes _ (Con _ ?a) _ =>
          assert (Idx : state_observes mid a (hm_index i))
        end.
        { intros rho Model. specialize (ObsI rho Model).
          cbn [subst_logical hm_index] in ObsI. unfold hsucc in ObsI.
          now injection ObsI. }
        match type of ObsNs with
        | state_observes _ (Con _ (Con _ ?a)) _ =>
          assert (Tail : state_observes mid a (hm_names xs))
        end.
        { intros rho Model. specialize (ObsNs rho Model).
          cbn [subst_logical hm_names] in ObsNs. unfold hcons in ObsNs.
          now injection ObsNs. }
        destruct (IH xs keys local _ _ _ _ _ _ _ Linear W' Idx Tail)
          as [N Post].
        split; [exact N|]. intros out E.
        destruct (Post out E) as (k & K & Obs).
        exists k. split; [exact K|].
        intros rho Mo. specialize (Obs rho Mo).
        destruct (emits_reaches _ _ E) as (v & c & Reach & Ans).
        assert (Ext : lookup_extends (store mid) (store out)).
        { eapply leaf_answer_lookup_extends; eassumption. }
        destruct (hm_success_fields _ _ _ _ _ _ _ _ _ U
          (store_model_restrict _ _ _ Ext Mo)) as [_ [_ [_ Eq]]].
        cbn [apply_bound_env v0 extend_environment] in Eq, Obs.
        congruence.
Qed.
