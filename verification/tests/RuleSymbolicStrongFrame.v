From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionCanonical
  Unification.Unification
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGUFrame.
Require Rule.RuleFormulas Rule.RuleInstantiation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolic
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness
  Rule.Search.Freshness.RuleSearchFreshnessSupport
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module RS := RuleSearch.
Module SI := RulePreparationSymbolicInterface.

(** * Усиленное сохранение защищённых имён при символическом сведении

    Этой ветви недостаточно неподвижности имён: требуется также сохранять
    их отсутствие в оценках термов. Эти условия используются в тестах
    символического вывода с входной и выходной оценками. *)

(** Отношение frame для двух оценок: защищённые имена не появляются ни в
    одном терме, чья входная оценка была свободна от них. Границы и
    конечность носителя терма отдельно не предполагаются. *)
Definition symbolic_frame_extension
    (protected : list variable) (initial out : variable -> runtime_term) : Prop :=
  forall t, Terms.rt_absent protected (subst_logical initial t) ->
    Terms.rt_absent protected (subst_logical out t).


(** Frame последовательно выполненных шагов сохраняется с тем же списком
    защищённых имён, не требуя равенства промежуточных оценок функций. *)
Lemma symbolic_frame_extension_trans :
  forall protected initial middle out,
    symbolic_frame_extension protected initial middle ->
    symbolic_frame_extension protected middle out ->
    symbolic_frame_extension protected initial out.
Proof.
  intros protected initial middle out First Second t T.
  apply Second, First, T.
Qed.

(** Свежий внутренний телескоп не пересекается с внешним защитным списком,
    который уже расположен ниже текущей границы. Все его имена попадают
    ниже расширенной границы и неподвижны для канонической входной оценки.
    Сравниваются полные пары имя–уровень; раздельность следует уже из ID. *)
Lemma symbolic_framed_nested_allocation :
  forall protected s level count initial,
    Terms.variable_ids_below protected (next_id s) ->
    symbolic_canonical_shape (next_id s) initial ->
    (forall v w, In v protected ->
      In w (fst (RP.allocate_fresh level count s)) -> v <> w) /\
    (forall w, In w (fst (RP.allocate_fresh level count s)) ->
      fst w < next_id (snd (RP.allocate_fresh level count s)) /\
      initial w = LVar w).
Proof.
  intros protected s level count initial Below Canon.
  pose proof (RP.allocate_fresh_bounds level count s) as Bounds.
  assert (Get : forall w, In w (fst (RP.allocate_fresh level count s)) ->
    next_id s <= fst w < next_id s + count /\ snd w = level).
  { intros w W. apply Forall_forall with (x := w) in Bounds; assumption. }
  split.
  - intros v w V W Equal. subst w.
    specialize (Below v V). specialize (Get v W). lia.
  - intros w W. specialize (Get w W) as [[Low High] Level].
    split.
    + rewrite RP.allocate_fresh_next. exact High.
    + apply (proj1 (proj2 (proj2 Canon))). exact Low.
Qed.

(** Сильный frame переносит отсутствие защищённых имён в образах всех
    незащищённых переменных. Условие на исходную оценку сформулировано
    поточечно, охватывает все уровни и не требует конечности её носителя. *)
Lemma symbolic_frame_extension_preserves_clean_images :
  forall protected initial out,
    symbolic_frame_extension protected initial out ->
    (forall x, ~ In x protected ->
      Terms.rt_absent protected (initial x)) ->
    forall x, ~ In x protected ->
      Terms.rt_absent protected (out x).
Proof.
  intros protected initial out Frame Clean x X.
  change (Terms.rt_absent protected (subst_logical out (LVar x))).
  apply Frame. change (Terms.rt_absent protected (initial x)).
  now apply Clean.
Qed.

(** Точная символическая производная не вносит внешний frame, если её
    открытое заключение и видимые образы matcher свободны от frame, а
    входная оценка не вносила его в образы незащищённых имён и ответ
    сохраняет сильный frame. [close_many] может переставлять и закрывать
    имена, но не создаёт новых свободных логических имён.

    Условия свежести matcher и входных образов здесь явные; ниже они
    выводятся для представленного store случая. Это не доказательство
    существования framed-подвывода или полного [pure -> plus]. *)
Theorem symbolic_derived_strong_frame_fresh :
  forall B (env : environment B) q a (d : RF.clause B) vs ctx matching
    protected initial answer,
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.match_store_fresh protected matching ->
    (forall x, ~ In x protected ->
      Terms.rt_absent protected (initial x)) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
        env q a d vs ctx).
Proof.
  intros B env q a d vs ctx matching protected initial answer
    D Match Clean Frame.
  assert (AnswerClean : forall x, ~ In x protected ->
    Terms.rt_absent protected (answer x)).
  { eapply symbolic_frame_extension_preserves_clean_images; eauto. }
  assert (ImageClean : forall x, ~ In x protected ->
    Terms.rt_absent protected
      (match StoreImpl.lookup x matching with
       | Some t => t | None => LVar x end)).
  { intros x X v V Occ.
    destruct (StoreImpl.lookup x matching) as [t|] eqn:L.
    - exact (Match x t L v V Occ).
    - inversion Occ; subst v. exact (X V). }
  unfold SG.symbolic_derived.
  apply RuleSearchFreshnessSupport.close_many_fresh.
  apply (proj2 (RuleSearchFreshnessSupport.sigma_subst_fresh protected)).
  - exact AnswerClean.
  - apply (proj2 (RuleSearchFreshnessSupport.sigma_subst_fresh protected)).
    + exact ImageClean.
    + exact D.
Qed.

(** Для канонического входа, представленного фактическим свежим store,
    необходимые свежесть открытого заключения и образов matcher выводятся
    из самой успешной подготовки. Внешний frame ниже текущей границы;
    исходные запрос, посылка, заключение и окружение свежи относительно
    него, а store не содержит его ни в ключах, ни в значениях.

    Полученная производная использует произвольный символический ответ,
    сохраняющий сильный frame, без требования существования фактического
    ответа запроса. Это представленный store случай; утверждение не
    переносит автоматически свежесть matcher на произвольную каноническую
    оценку с бесконечной поддержкой. *)
Theorem symbolic_derived_prepared_store_frame_fresh :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) ctx initial vs a' d' matching
    protected answer,
    RS.state_wf s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    Store.store_absent protected (store s) ->
    Terms.variable_ids_below protected (next_id s) ->
    RuleSearchFreshness.goal_fresh protected q ->
    RuleSearchFreshness.goal_fresh protected a ->
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.env_fresh protected env ->
    RulePreparationSymbolic.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx).
Proof.
  intros B level s Sin env q n a d ctx initial vs a' d' matching
    protected answer SW Canon Same Store Below Q A D Env Prep Frame.
  assert (ActualPrep : RP.prepare level s Sin env q n a d =
    Some (vs, a', d', matching, snd (RP.allocate_fresh level n s))).
  { eapply symbolic_rule_initial_prepare_actual; eauto. }
  destruct (RuleSearchFreshnessSupport.prepare_opened_fresh B level s Sin
    env q n a d vs a' d' matching (snd (RP.allocate_fresh level n s))
    protected ActualPrep Below A D) as [OpenA OpenD].
  assert (Match : RuleSearchFreshness.match_store_fresh protected matching).
  { eapply RuleSearchFreshnessSupport.prepare_match_store_absent;
      eauto. }
  assert (Normal : symbolic_canonical_shape (next_id s)
    (normal_substitution (store s) Sin)).
  { destruct SW as [Fresh [_ Scoped]].
    apply symbolic_canonical_shape_from_store; assumption. }
  assert (Pointwise : forall x,
    initial x = normal_substitution (store s) Sin x).
  { eapply symbolic_canonical_same_pointwise; eauto. }
  assert (Clean : forall x, ~ In x protected ->
    Terms.rt_absent protected (initial x)).
  { intros x X. rewrite Pointwise.
    eapply RuleSearchFreshness.normal_absent.
    - apply normal_substitution_correct.
    - intros v V Occ. inversion Occ; subst v. contradiction.
    - exact Store. }
  eapply symbolic_derived_strong_frame_fresh; eauto.
Qed.

(** Полностью store-free часть подготовки для внешнего frame: если
    оценённый закрытый запрос свеж, то видимые образы точного полного
    matcher свежи; открытие заключения свежим вложенным телескопом также
    сохраняет свежесть. Здесь не требуется представимость [initial]
    конкретным store, и успешная подготовка не заменяется гипотезой
    существования ответа запроса. *)
Lemma symbolic_prepare_outer_frame_fresh :
  forall B old level (initial : variable -> runtime_term)
    (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' matching protected,
    Terms.variable_ids_below protected old ->
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.goal_fresh protected
      (RD.sigma_subst_goal initial (RP.close_goal env q)) ->
    RulePreparationSymbolic.symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', matching) ->
    RuleSearchFreshness.clause_fresh protected d' /\
    RuleSearchFreshness.match_store_fresh protected matching.
Proof.
  intros B old level initial env q n a d vs a' d' matching protected
    Below D Query Prep.
  unfold RulePreparationSymbolic.symbolic_prepare in Prep.
  destruct (RuleMatchingSyntax.match_goal_full closed_environment
    RP.empty_binder_eq (Terms.variable_block old level n)
    (RD.sigma_subst_goal initial
      (RP.close_goal env
        (RI.open_telescope_goal (Cst 0)
          (map (fun x => LVar x) (Terms.variable_block old level n)) n a)))
    (RD.sigma_subst_goal initial (RP.close_goal env q)) StoreImpl.empty)
    as [sigma|] eqn:Match; try discriminate.
  inversion Prep; subst vs a' d' matching.
  split.
  - apply RuleSearchFreshnessSupport.open_telescope_clause_fresh.
    + intros v V Occ. inversion Occ.
    + apply Forall_forall. intros t T.
      apply in_map_iff in T. destruct T as [w [E W]]. subst t.
      intros v V Occ. inversion Occ; subst v.
      specialize (Below w V).
      unfold Terms.variable_block in W.
      apply in_map_iff in W. destruct W as [i [E I]].
      subst w. simpl in Below. lia.
    + exact D.
  - assert (Good :
      RuleMatchingSyntaxFullInvariant.store_good
        (fun x => ~ In x protected) (fun _ => True) sigma).
    { eapply RuleMatchingSyntaxFullInvariant.match_closed_goal_good.
      - exact Match.
      - apply (proj2 (proj1 RuleSearchFreshnessSupport.formula_good_fresh
          _ _ _)). exact Query.
      - intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate. }
    intros x t L.
    apply (proj2 (RuleSearchFreshness.rt_absent_term_fresh protected t)).
    change (RuleSearchFreshness.term_fresh protected t).
    apply (proj1 (RuleSearchFreshnessSupport.term_good_fresh _ _ _)).
    now apply (Good x t).
Qed.

(** Свежесть точной производной без store при той же успешной
    символической подготовке. Помимо сильного frame явно используется
    чистота входных образов вне frame и оценённого закрытого запроса:
    в полной индукции ещё необходимо вывести эти условия для каждого
    вложенного узла из исходного инварианта контекста и окружения. *)
Theorem symbolic_derived_store_free_prepared_frame_fresh :
  forall B old level (initial : variable -> runtime_term)
    (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    ctx vs a' d' matching protected answer,
    Terms.variable_ids_below protected old ->
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.goal_fresh protected
      (RD.sigma_subst_goal initial (RP.close_goal env q)) ->
    RulePreparationSymbolic.symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', matching) ->
    (forall x, ~ In x protected ->
      Terms.rt_absent protected (initial x)) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx).
Proof.
  intros B old level initial env q n a d ctx vs a' d' matching protected
    answer Below D Query Prep Clean Frame.
  destruct (symbolic_prepare_outer_frame_fresh B old level initial env q n a d
    vs a' d' matching protected Below D Query Prep) as [OpenD Match].
  eapply symbolic_derived_strong_frame_fresh; eauto.
Qed.

(** Свежесть оценённого закрытого запроса следует из свежести исходного
    запроса и всех значений его лексического окружения, а также чистоты
    образов входной оценки вне frame. Перевод закрытия и последующая
    подстановка проходят по полному взаимному синтаксису, включая вложенные
    правила; никакой фактический store или ответ поиска не используется. *)
Lemma symbolic_closed_query_strong_frame_fresh :
  forall B (env : environment B) (q : RF.goal B) initial protected,
    RuleSearchFreshness.goal_fresh protected q ->
    RuleSearchFreshness.env_fresh protected env ->
    (forall x, ~ In x protected ->
      Terms.rt_absent protected (initial x)) ->
    RuleSearchFreshness.goal_fresh protected
      (RD.sigma_subst_goal initial (RP.close_goal env q)).
Proof.
  intros B env q initial protected Q Env Clean.
  apply (proj1 (RuleSearchFreshnessSupport.sigma_subst_fresh protected)).
  - exact Clean.
  - apply (proj1 (proj1 RuleSearchFreshnessSupport.formula_good_fresh _ _ _)).
    unfold RP.close_goal.
    eapply (proj1 RuleMatchingSyntaxFullInvariant.subst_binders_formulas_good
      B q).
    + intros b. apply (proj2 (RuleSearchFreshnessSupport.term_good_fresh _ _ _)).
      unfold RuleSearchFreshness.term_fresh.
      exact (proj1 (RuleSearchFreshness.rt_absent_term_fresh protected (env b))
        (Env b)).
    + apply (proj2 (proj1 RuleSearchFreshnessSupport.formula_good_fresh _ _ _)).
      exact Q.
Qed.

(** В результате свежесть символической производной полностью выводится
    из успешной store-free подготовки, свежих исходного запроса,
    заключения и окружения и поддерживаемого сильного frame. Условия
    чистоты входной оценки и frame остаются индукционным инвариантом, а не
    новым требованием к пользователю; существование такого вывода ещё не
    утверждается этой леммой. *)
Corollary symbolic_derived_source_frame_fresh :
  forall B old level (initial : variable -> runtime_term)
    (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    ctx vs a' d' matching protected answer,
    Terms.variable_ids_below protected old ->
    RuleSearchFreshness.goal_fresh protected q ->
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.env_fresh protected env ->
    RulePreparationSymbolic.symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', matching) ->
    (forall x, ~ In x protected ->
      Terms.rt_absent protected (initial x)) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx).
Proof.
  intros B old level initial env q n a d ctx vs a' d' matching protected
    answer Below Q D Env Prep Clean Frame.
  eapply symbolic_derived_store_free_prepared_frame_fresh; eauto.
  eapply symbolic_closed_query_strong_frame_fresh; eauto.
Qed.

(** Повторное применение оценки ответа к уже построенной символической
    производной также не вносит защищённые имена: исходный сильный frame
    переносит чистоту образов, а подстановка сохраняет свежесть полного
    синтаксиса. Мост [bridge_translate_sigma_subst] позволяет затем
    переписать эту формулу как перевод с чистой подстановкой. *)
Corollary symbolic_derived_strong_frame_after_answer :
  forall B (env : environment B) q a (d : RF.clause B) vs ctx matching
    protected initial answer,
    RuleSearchFreshness.clause_fresh protected d ->
    RuleSearchFreshness.match_store_fresh protected matching ->
    (forall x, ~ In x protected ->
      Terms.rt_absent protected (initial x)) ->
    symbolic_frame_extension protected initial answer ->
    RuleSearchFreshness.clause_fresh protected
      (RD.sigma_subst_clause answer
        (SG.symbolic_derived answer (fun x => StoreImpl.lookup x matching)
          env q a d vs ctx)).
Proof.
  intros B env q a d vs ctx matching protected initial answer
    D Match Clean Frame.
  apply (proj2 (RuleSearchFreshnessSupport.sigma_subst_fresh protected)).
  - eapply symbolic_frame_extension_preserves_clean_images; eauto.
  - eapply symbolic_derived_strong_frame_fresh; eauto.
Qed.

(** Усиленный атомарный MGU хранит и неподвижность защищённых имён, и
    сохранение их отсутствия во всех входных термах. *)
Definition symbolic_strong_framed_mgu old new initial a b protected out : Prop :=
  symbolic_framed_pair_mgu old new initial a b protected out /\
  symbolic_frame_extension protected initial out.

(** ** Выбор локального MGU без входного хранилища *)

(** Если [gamma] переводит каждое неподвижное для [alpha] имя в
    [alpha]-нормальный терм, то она сохраняет [alpha]-нормальность любого
    терма. Это условие относится только к именам, которые действительно
    могут встречаться в нормальных образах, а не ко всей области изменений
    произвольной бесконечной оценки. *)
Lemma symbolic_gamma_preserves_alpha_normal :
  forall alpha gamma,
    (forall v, alpha v = LVar v ->
      subst_logical alpha (gamma v) = gamma v) ->
    forall t, subst_logical alpha t = t ->
      subst_logical alpha (subst_logical gamma t) = subst_logical gamma t.
Proof.
  intros alpha gamma Stable t.
  induction t as [x|x|x|c|a IHa b IHb]; intro Normal; simpl in *;
    try reflexivity.
  - apply Stable. exact Normal.
  - destruct x.
  - inversion Normal as [[A B]]. rewrite A, B.
    now rewrite (IHa A), (IHb B).
Qed.

(** Практическое достаточное условие идемпотентности композиции: достаточно
    нормальности образов [gamma] на неподвижных именах [alpha]. На любых
    иных, в том числе бесконечно многих именах, значения [gamma] не
    ограничиваются этим условием. *)
Corollary symbolic_compose_idempotent_from_fixed_images :
  forall alpha gamma,
    (forall x, subst_logical alpha (alpha x) = alpha x) ->
    (forall x, subst_logical gamma (gamma x) = gamma x) ->
    (forall v, alpha v = LVar v ->
      subst_logical alpha (gamma v) = gamma v) ->
    forall x,
      subst_logical (fun y => subst_logical gamma (alpha y))
        (subst_logical gamma (alpha x)) = subst_logical gamma (alpha x).
Proof.
  intros alpha gamma AlphaIdem GammaIdem Stable.
  apply symbolic_compose_idempotent_if_alpha_stable; [exact GammaIdem|].
  intro x. apply symbolic_gamma_preserves_alpha_normal; auto.
Qed.

(** В каждой из уже оценённых сторон всякое живое логическое имя
    неподвижно для идемпотентной входной оценки. Это верно и для
    бесконечной оценки, произвольного уровня и вложенных пар. *)
Lemma symbolic_evaluated_term_live_fixed :
  forall alpha t v,
    (forall x, subst_logical alpha (alpha x) = alpha x) ->
    In v (term_logical_support (subst_logical alpha t)) ->
    alpha v = LVar v.
Proof.
  intros alpha t v Idem Live.
  eapply symbolic_fixed_term_live; [|exact Live].
  apply Terms.subst_logical_idempotent. exact Idem.
Qed.

(** Нормальный результат фактической унификации уже оценённых термов
    сохраняет [alpha]-нормальность каждого имени, фиксируемого [alpha].
    Входной store пуст, а его счётчик равен исходной границе [old].

    Доказательство не перечисляет потенциально бесконечные изменения
    [alpha]. Для каждого имени [v], которое [alpha] не фиксирует,
    каноничность даёт [fst v < old], а идемпотентность исключает [v] из
    обеих оценённых сторон. Применяя доказанный frame унификации к
    одноэлементному списку [[v]], получаем отсутствие [v] в выходном
    store; нормализация фиксированного входного имени не может внести [v].
    Новые alias-имена с ID не меньше [old] допустимы: [alpha] их фиксирует.
    Утверждение не предполагает успех поиска правила или конечность [alpha]. *)
Theorem symbolic_evaluated_unifier_preserves_alpha_normal :
  forall old alpha a b actual (Sout : store_normalizes (store actual)),
    symbolic_canonical_shape old alpha ->
    unify [(subst_logical alpha a, subst_logical alpha b)]
      {| store := StoreImpl.empty; next_id := old |} (Some actual) ->
    forall x, alpha x = LVar x ->
      subst_logical alpha (normal_substitution (store actual) Sout x) =
        normal_substitution (store actual) Sout x.
Proof.
  intros old alpha a b actual Sout Canon U x FixedX.
  destruct Canon as [AlphaScope [AlphaBelow [AlphaFresh AlphaIdem]]].
  apply symbolic_term_fixed_by_live_names.
  intros v Live.
  destruct (runtime_term_eq_dec (alpha v) (LVar v)) as [Fixed|NotFixed].
  - exact Fixed.
  - exfalso.
    assert (Old : fst v < old).
    { destruct (Nat.lt_ge_cases (fst v) old); auto.
      exfalso. apply NotFixed. now apply AlphaFresh. }
    assert (Different : v <> x).
    { intro E. subst v. contradiction. }
    assert (AbsentA : Terms.rt_absent [v] (subst_logical alpha a)).
    { intros w [E|[]] Occ. subst w. apply NotFixed.
      eapply symbolic_evaluated_term_live_fixed; [exact AlphaIdem|].
      apply (proj2 (Terms.runtime_support_occurs _ _)). exact Occ. }
    assert (AbsentB : Terms.rt_absent [v] (subst_logical alpha b)).
    { intros w [E|[]] Occ. subst w. apply NotFixed.
      eapply symbolic_evaluated_term_live_fixed; [exact AlphaIdem|].
      apply (proj2 (Terms.runtime_support_occurs _ _)). exact Occ. }
    assert (AbsentStore :
      Store.store_absent [v] StoreImpl.empty).
    { split.
      - intros w _. apply StoreImpl.lookup_empty.
      - intros z t H. rewrite StoreImpl.lookup_empty in H. discriminate. }
    assert (Below : Terms.variable_ids_below [v] old).
    { intros w [E|[]]. subst w. exact Old. }
    assert (Work : RuleSearchFreshness.work_absent [v]
      [(subst_logical alpha a, subst_logical alpha b)]).
    { constructor; [simpl; auto|constructor]. }
    pose proof (RuleSearchFreshness.unify_preserves_absent [v]
      [(subst_logical alpha a, subst_logical alpha b)]
      {| store := StoreImpl.empty; next_id := old |} actual U Below Work
      AbsentStore) as OutputAbsent.
    assert (InputAbsent : Terms.rt_absent [v] (LVar x)).
    { intros w [E|[]] Occ. subst w. inversion Occ. subst. contradiction. }
    pose proof (RuleSearchFreshness.normal_absent (store actual) (LVar x)
      (normal_substitution (store actual) Sout x) [v]
      (normal_substitution_correct (store actual) Sout x)
      InputAbsent OutputAbsent v (or_introl eq_refl)) as NotIn.
    apply NotIn. apply (proj1 (Terms.runtime_support_occurs _ _)).
    exact Live.
Qed.

(** Каноничность композиции с фактическим унификатором оценённых термов.
    Условия на результат унификатора выражены обычной канонической формой;
    отдельная нормальность его диапазона не постулируется: она следует из
    [symbolic_evaluated_unifier_preserves_alpha_normal].

    Здесь [new] может быть больше [old] из-за понижения уровней. Никакой
    конечности поддержки исходной оценки не требуется. *)
Theorem symbolic_evaluated_actual_compose_canonical :
  forall old new alpha a b actual (Sout : store_normalizes (store actual)),
    old <= new ->
    symbolic_canonical_shape old alpha ->
    symbolic_canonical_shape new (normal_substitution (store actual) Sout) ->
    unify [(subst_logical alpha a, subst_logical alpha b)]
      {| store := StoreImpl.empty; next_id := old |} (Some actual) ->
    symbolic_canonical_shape new
      (fun x => subst_logical (normal_substitution (store actual) Sout) (alpha x)).
Proof.
  intros old new alpha a b actual Sout Bound Alpha Gamma U.
  destruct Alpha as [AS [AB [AF AI]]].
  destruct Gamma as [GS [GB [GF GI]]].
  unfold symbolic_canonical_shape. split.
  - now apply scoped_instance_compose.
  - split.
    + intros x X.
      destruct (Nat.lt_ge_cases (fst x) old) as [Before|After].
      * eapply symbolic_instance_ids_below_transfer with (old := old).
        -- exact Bound.
        -- now apply AB.
        -- intros y Y. apply GB. lia.
      * rewrite AF by exact After. simpl. now apply GB.
    + split.
      * intros x X. rewrite AF by lia. simpl. apply GF. exact X.
      * apply symbolic_compose_idempotent_from_fixed_images.
        -- exact AI.
        -- exact GI.
        -- intros v Fixed.
           eapply symbolic_evaluated_unifier_preserves_alpha_normal;
             [repeat split; eassumption|exact U|exact Fixed].
Qed.

(** Store-free выбор локального MGU для произвольной канонической [alpha],
    в том числе с бесконечной областью изменений. Конкретный пустой store
    используется только внутри доказательства для унификации двух уже
    конечных оценённых термов; возвращаемые спецификация и остаток не
    содержат store.

    Защитные имена ниже исходной границы должны быть неподвижны для [alpha]
    и отсутствовать в обеих оценённых сторонах. Эти условия явно описывают
    требуемый frame и не являются условием существования ответа правила.
    Одна предъявленная scoped-модель исходной оценки и уравнения исключает
    отказ унификатора; факторизация действует на всех старых ID и уровнях.
    Выход сохраняет отсутствие защищённых имён в любом терме, если они
    отсутствовали после входной оценки. Ни конечности [alpha], ни
    ограниченности образов цели не требуется. *)
Theorem symbolic_select_store_free_framed_mgu :
  forall old alpha a b protected target,
    symbolic_canonical_shape old alpha ->
    ids_below old a -> ids_below old b ->
    Terms.variable_ids_below protected old ->
    (forall v, In v protected -> alpha v = LVar v) ->
    Terms.rt_absent protected (subst_logical alpha a) ->
    Terms.rt_absent protected (subst_logical alpha b) ->
    scoped_instance target -> Terms.instance_absorbs target alpha ->
    subst_logical target a = subst_logical target b ->
    exists new out residual,
      symbolic_framed_pair_mgu old new alpha a b protected out /\
      scoped_instance residual /\ Terms.instance_absorbs residual out /\
      SI.symbolic_factor old target out residual /\
      forall t, Terms.rt_absent protected (subst_logical alpha t) ->
        Terms.rt_absent protected (subst_logical out t).
Proof.
  intros old alpha a b protected target Alpha A B Below Fixed FA FB
    TargetScope TargetAlpha Equation.
  set (s := {| store := StoreImpl.empty; next_id := old |}).
  assert (SW : RS.state_wf s).
  { unfold s, RS.state_wf. simpl. split.
    - unfold fresh_state, store_below. simpl.
      intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
    - split; [exact SubstitutionNormal.empty_store_normalizes|].
      unfold scoped_store. intros x t H.
      rewrite StoreImpl.lookup_empty in H. discriminate. }
  assert (EvalA : ids_below old (subst_logical alpha a)).
  { eapply symbolic_instance_ids_below_transfer with (old := old);
      [lia|exact A|].
    intros x X. exact (proj1 (proj2 Alpha) x X). }
  assert (EvalB : ids_below old (subst_logical alpha b)).
  { eapply symbolic_instance_ids_below_transfer with (old := old);
      [lia|exact B|].
    intros x X. exact (proj1 (proj2 Alpha) x X). }
  assert (Store : Store.store_absent protected (store s)).
  { unfold s. simpl. split.
    - intros v _. apply StoreImpl.lookup_empty.
    - intros v t H. rewrite StoreImpl.lookup_empty in H. discriminate. }
  assert (TargetModel : store_model target (store s)).
  { unfold s. simpl. intros v t H.
    rewrite StoreImpl.lookup_empty in H. discriminate. }
  assert (Evaluated :
    subst_logical target (subst_logical alpha a) = subst_logical target (subst_logical alpha b)).
  { rewrite !(Terms.instance_absorbs_term target alpha TargetAlpha).
    exact Equation. }
  destruct (symbolic_select_actual_local_mgu protected
    (subst_logical alpha a) (subst_logical alpha b) s
    SubstitutionNormal.empty_store_normalizes target
    SW EvalA EvalB Below FA FB Store TargetScope TargetModel Evaluated)
    as [actual [Sout [unused [AW [U [ActualMGU [Absent [GammaFixed
      [UnusedScope [UnusedAbs UnusedFactor]]]]]]]]]].
  set (gamma := normal_substitution (store actual) Sout).
  assert (GammaMGU : symbolic_pair_mgu old (next_id actual) symbolic_identity
    (subst_logical alpha a) (subst_logical alpha b) gamma).
  { eapply symbolic_pair_mgu_initial_pointwise; [|exact ActualMGU].
    intros x. unfold s, symbolic_identity. simpl.
    apply symbolic_empty_normal_pointwise. }
  assert (Bound : old <= next_id actual) by exact (proj1 GammaMGU).
  assert (GammaCanon : symbolic_canonical_shape (next_id actual) gamma)
    by exact (proj1 (proj2 GammaMGU)).
  assert (CompCanon : symbolic_canonical_shape (next_id actual)
    (fun x => subst_logical gamma (alpha x))).
  { unfold gamma. eapply symbolic_evaluated_actual_compose_canonical;
      [exact Bound|exact Alpha|exact GammaCanon|exact U]. }
  assert (CompMGU : symbolic_pair_mgu old (next_id actual) alpha a b
    (fun x => subst_logical gamma (alpha x))).
  { eapply symbolic_evaluated_mgu_compose; eauto. }
  destruct CompMGU as [N [Canon [Abs [Solved Principal]]]].
  destruct (Principal target TargetScope TargetAlpha Equation)
    as [residual [ResidualScope [ResidualAbs Factor]]].
  exists (next_id actual), (fun x => subst_logical gamma (alpha x)), residual.
  split.
  - split.
    + split; [exact N|]. split; [exact Canon|]. split; [exact Abs|].
      split; [exact Solved|exact Principal].
    + intros v V. rewrite Fixed by exact V. simpl. apply GammaFixed. exact V.
  - split; [exact ResidualScope|]. split; [exact ResidualAbs|].
    split; [exact Factor|].
    intros t FreshTerm. rewrite <- subst_logical_compose.
    unfold gamma.
    rewrite (instance_normal_substitution (store actual)
      (normal_substitution (store actual) Sout)
      (fun x => normal_substitution_correct (store actual) Sout x)
      (subst_logical alpha t) (normal_form (store actual) Sout (subst_logical alpha t))
      (normal_form_correct (store actual) Sout (subst_logical alpha t))).
    eapply RuleSearchFreshness.normal_absent;
      [apply normal_form_correct|exact FreshTerm|exact Absent].
Qed.
