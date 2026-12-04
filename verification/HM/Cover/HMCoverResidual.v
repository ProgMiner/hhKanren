From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Unification.Unification
  HM.Cover.HMCoverEncoding HM.Cover.HMCoverWitness
  HM.Cover.HMCoverGeneralization HM.Program.HMProgram
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationDerive
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.

Module SI := RulePreparationSymbolicInterface.
Module SG := RulePreparationSymbolicGeneralization.
Module RD := RulePreparationDerive.
Module RF := RuleFormulas.

(** * Локальный остаток после кодированной модели *)

(** Принципиальность заданной системы применяется к уже построенной
    кодированной модели. Полученный остаток позволяет декодировать тип
    выбранного использования и выбрать конечный вектор свидетелей.
    Декодирование не становится от этого глобальной scoped-подстановкой;
    согласование свободных имён с общим остатком доказывается отдельно. *)

(** Принципиальность применима к кодированной модели при пустом входном
    хранилище. Полученный остаток [epsilon] допустим глобально, однако
    декодирующее преобразование термов намеренно не объявляется scoped
    подстановкой. Две факторизации дают одно и то же значение выходного
    слота после [pi] и после [gamma ∘ mu]. *)
Theorem hm_cover_principal_decoded_output :
    forall work s alpha pi mu gamma model slot base xs witness p q,
    store s = StoreImpl.empty ->
    scoped_instance model -> guided_absorbs model alpha ->
    equations_model model work ->
    (forall m, store_model m (store s) -> scoped_instance m ->
      guided_absorbs m alpha -> equations_model m work ->
      exists epsilon, scoped_instance epsilon /\
        SI.symbolic_factor p m pi epsilon) ->
    SI.symbolic_factor q pi mu gamma ->
    fst slot < p -> fst slot < q ->
    hm_cover_decode base xs (model slot) = witness ->
    exists epsilon,
      scoped_instance epsilon /\
      hm_cover_decode base xs (subst_logical epsilon (pi slot)) = witness /\
      hm_cover_decode base xs
        (subst_logical epsilon (subst_logical gamma (mu slot))) = witness.
Proof.
  intros work s alpha pi mu gamma model slot base xs witness p q Empty
    Scoped Abs Equations Principal Factor BelowP BelowQ Decode.
  assert (Store : store_model model (store s)).
  { rewrite Empty. intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup.
    discriminate. }
  destruct (Principal model Store Scoped Abs Equations)
    as [epsilon [Residual FactorModel]].
  exists epsilon. split; [exact Residual|].
  unfold SI.symbolic_factor in FactorModel, Factor.
  rewrite (Factor slot BelowQ), (FactorModel slot BelowP).
  now split.
Qed.

(** Декодирование и две одновременные подстановки сохраняют структуру
    внешних [Con]. Поэтому значение любого реально встречающегося
    логического имени является подтермом полученного локального значения.
    Свежесть констант здесь не нужна: она требуется для декодирования
    исходного кодированного значения, но не для сохранения внешней пары. *)
Lemma hm_cover_decoded_occurrence_scoped :
    forall t gamma epsilon base xs level x,
    scoped_term level
      (hm_cover_decode base xs (subst_logical epsilon (subst_logical gamma t))) ->
    In x (term_logical_support t) ->
    scoped_term level
      (hm_cover_decode base xs (subst_logical epsilon (gamma x))).
Proof.
  induction t as [y|y|y|c|a IHa b IHb];
    intros gamma epsilon base xs level x Scoped Used; simpl in Used.
  - destruct Used as [Equal|[]]. subst x. exact Scoped.
  - contradiction.
  - destruct y.
  - contradiction.
  - cbn [subst_logical Terms.term_fold] in Scoped.
    destruct Scoped as [Left Right]. apply in_app_or in Used.
    destruct Used as [InLeft|InRight]; [eapply IHa|eapply IHb]; eauto.
Qed.

(** Если декодированный образ целого типа равен допустимому текущему
    свидетелю, каждое использованное в типе логическое имя даёт
    индивидуально допустимый свидетель того же текущего мира. *)
Corollary hm_cover_decoded_occurrence_witness :
    forall t gamma epsilon base xs level witness x,
    scoped_term level witness ->
    hm_cover_decode base xs (subst_logical epsilon (subst_logical gamma t)) = witness ->
    In x (term_logical_support t) ->
    scoped_term level
      (hm_cover_decode base xs (subst_logical epsilon (gamma x))).
Proof.
  intros t gamma epsilon base xs level witness x Scoped Equal Used.
  eapply hm_cover_decoded_occurrence_scoped; [now rewrite Equal|exact Used].
Qed.

(** Для имён, реально входящих в тип использования, выбирается значение
    локального декодирующего отображения. Остальным именам телескопа
    назначается закрытая константа: они не влияют на раскрываемую голову. *)
Definition hm_cover_local_vector_witness
    (t : runtime_term) (gamma epsilon : variable -> runtime_term)
    (base : nat) (xs : list hm_cover_leaf) (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x (term_logical_support t)
  then hm_cover_decode base xs (subst_logical epsilon (gamma x))
  else Cst 0.

(** Все значения предложенного вектора допустимы на текущем уровне; на
    реально используемых именах они в точности равны локальному [K].
    Это не устанавливает равенства свободных alias с единой [beta]. *)
Theorem hm_cover_local_vector_scoped :
    forall t gamma epsilon base xs level witness,
    scoped_term level witness ->
    hm_cover_decode base xs (subst_logical epsilon (subst_logical gamma t)) = witness ->
    (forall x, scoped_term level
      (hm_cover_local_vector_witness t gamma epsilon base xs x)) /\
    (forall x, In x (term_logical_support t) ->
      hm_cover_local_vector_witness t gamma epsilon base xs x =
        hm_cover_decode base xs (subst_logical epsilon (gamma x))).
Proof.
  intros t gamma epsilon base xs level witness Scoped Equal. split.
  - intros x. unfold hm_cover_local_vector_witness.
    destruct (in_dec variable_eq_dec x (term_logical_support t)) as [Used|Absent].
    + eapply hm_cover_decoded_occurrence_witness; eauto.
    + simpl. exact I.
  - intros x Used. unfold hm_cover_local_vector_witness.
    destruct (in_dec variable_eq_dec x (term_logical_support t)); congruence.
Qed.

(** Произвольный конечный телескоп получает общую границу ID для этого
    вектора; на используемых именах сохраняется точное значение [K].
    Полученная граница зависит от конечных значений, а не от глобального
    ограничения образов остатка. *)
Theorem hm_cover_local_vector_proof_terms :
    forall t gamma epsilon base xs level witness quantified initial,
    scoped_term level witness ->
    hm_cover_decode base xs (subst_logical epsilon (subst_logical gamma t)) = witness ->
    exists bound,
      initial <= bound /\
      Forall (runtime_term_wf bound level)
        (map (hm_cover_local_vector_witness t gamma epsilon base xs) quantified) /\
      (forall x, In x (term_logical_support t) ->
        hm_cover_local_vector_witness t gamma epsilon base xs x =
          hm_cover_decode base xs (subst_logical epsilon (gamma x))).
Proof.
  intros t gamma epsilon base xs level witness quantified initial Scoped Equal.
  destruct (hm_cover_local_vector_scoped t gamma epsilon base xs level witness
    Scoped Equal) as [Each Exact].
  destruct (hm_cover_witness_vector_bound quantified
    (hm_cover_local_vector_witness t gamma epsilon base xs) level initial)
    as [bound [Above Valid]].
  - intros x Used. apply Each.
  - exists bound. auto.
Qed.

(** Принципиальная факторизация кодированной модели даёт единый остаток
    и допустимый конечный вектор для любого заданного телескопа.
    Точность значений доказана на вхождениях [mu slot]; совпадение
    остальных свободных имён с общей [beta] является отдельным условием. *)
Theorem hm_cover_principal_local_vector :
    forall work s alpha pi mu gamma model slot base xs witness p q
      level quantified initial,
    store s = StoreImpl.empty ->
    scoped_instance model -> guided_absorbs model alpha ->
    equations_model model work ->
    (forall m, store_model m (store s) -> scoped_instance m ->
      guided_absorbs m alpha -> equations_model m work ->
      exists epsilon, scoped_instance epsilon /\
        SI.symbolic_factor p m pi epsilon) ->
    SI.symbolic_factor q pi mu gamma ->
    fst slot < p -> fst slot < q ->
    scoped_term level witness ->
    hm_cover_decode base xs (model slot) = witness ->
    exists epsilon bound,
      scoped_instance epsilon /\ initial <= bound /\
      hm_cover_decode base xs (subst_logical epsilon (pi slot)) = witness /\
      Forall (runtime_term_wf bound level)
        (map (hm_cover_local_vector_witness (mu slot) gamma epsilon base xs)
          quantified) /\
      (forall x, In x (term_logical_support (mu slot)) ->
        hm_cover_local_vector_witness (mu slot) gamma epsilon base xs x =
          hm_cover_decode base xs (subst_logical epsilon (gamma x))).
Proof.
  intros work s alpha pi mu gamma model slot base xs witness p q level
    quantified initial Empty Scoped Abs Equations Principal Factor BelowP BelowQ
    Witness Decode.
  destruct (hm_cover_principal_decoded_output work s alpha pi mu gamma model slot
    base xs witness p q Empty Scoped Abs Equations Principal Factor BelowP BelowQ
    Decode) as (epsilon & Residual & Output & TypeEq).
  destruct (hm_cover_local_vector_proof_terms (mu slot) gamma epsilon base xs
    level witness quantified initial Witness TypeEq)
    as (bound & Above & Valid & Exact).
  exists epsilon, bound. auto.
Qed.

(** Равенство целых термов переносится на каждое логическое вхождение:
    обе стороны сохраняют внешние конструкторы [Con], и их инъективность
    даёт равенство соответствующего подтерма. Это утверждение не требует
    ни свежести констант, ни глобальной scoped-допустимости декодирования. *)
Lemma hm_cover_decoded_occurrence_agree :
    forall t gamma epsilon beta base xs x,
    hm_cover_decode base xs (subst_logical epsilon (subst_logical gamma t)) =
      subst_logical beta t ->
    In x (term_logical_support t) ->
    hm_cover_decode base xs (subst_logical epsilon (gamma x)) = beta x.
Proof.
  induction t as [y|y|y|c|a IHa b IHb];
    intros gamma epsilon beta base xs x Equal Used; simpl in Used.
  - destruct Used as [Same|[]]. subst x. exact Equal.
  - contradiction.
  - destruct y.
  - contradiction.
  - cbn [subst_logical Terms.term_fold] in Equal.
    injection Equal as Left Right. apply in_app_or in Used.
    destruct Used as [InLeft|InRight]; [eapply IHa|eapply IHb]; eauto.
Qed.

(** Любое имя поддержки запроса, не закрытое фактическим телескопом,
    находится в полной поддержке старого контекста либо среди явно
    захваченных имён посылки и заключения. Утверждение следует из точного
    вычисления [symbolic_derived] и не отождествляет эти два источника. *)
Lemma hm_cover_nonquantified_query_origin :
    forall B (mu : variable -> runtime_term) matching (env : environment B)
      q a (d : RF.clause B) vs ctx x,
    In x (SG.symbolic_goal_support mu env q) ->
    ~ In x (hm_cover_quantified mu matching env q a d vs ctx) ->
    In x (SG.symbolic_context_support mu ctx) \/
    In x (hm_cover_captured mu env a d vs).
Proof.
  intros B mu matching env q a d vs ctx x Query NotQuantified.
  destruct (in_dec variable_eq_dec x (SG.symbolic_context_support mu ctx))
    as [Context|NotContext]; [now left|].
  destruct (in_dec variable_eq_dec x (hm_cover_captured mu env a d vs))
    as [Captured|NotCaptured]; [now right|].
  exfalso. apply NotQuantified.
  unfold hm_cover_quantified. apply nodup_In. apply in_or_app. left.
  apply RD.list_minus_spec. split; [|exact NotCaptured].
  apply RD.list_minus_spec. now split.
Qed.

(** Если образ выражения при [mu] является ground, факторизация ниже его
    сырой границы заставляет образ при [pi] совпасть с ним. Отдельное
    ground-условие на [value] здесь не требуется, как и ground-свойство
    входной [alpha] или успешный поиск. *)
Lemma hm_cover_ground_factor_rigidity :
    forall expr value mu gamma pi bound,
    ids_below bound expr ->
    SI.symbolic_factor bound pi mu gamma ->
    subst_logical pi expr = value ->
    hm_ground_expression (subst_logical mu expr) ->
    subst_logical mu expr = value.
Proof.
  intros expr value mu gamma pi bound IDs Factor Pi Ground.
  assert (Composition : subst_logical gamma (subst_logical mu expr) = subst_logical pi expr).
  { rewrite subst_logical_compose.
    apply subst_logical_same_below with (n := bound); [exact IDs|].
    intros x Used. now apply Factor. }
  rewrite (hm_ground_expression_instance _ Ground gamma) in Composition.
  now rewrite Pi in Composition.
Qed.

(** Первое уравнение расширенной системы действительно фиксирует
    выражение под любой её моделью; для ground-значения повторная
    подстановка тождественна. *)
Lemma hm_cover_frozen_equation_model :
    forall expr value work pi,
    hm_ground_expression value ->
    equations_model pi ((expr, value) :: work) ->
    subst_logical pi expr = value.
Proof.
  intros expr value work pi Ground Model.
  unfold equations_model in Model. inversion Model as [|? ? Head Tail]; subst.
  simpl in Head. rewrite (hm_ground_expression_instance value Ground pi) in Head.
  exact Head.
Qed.

(** Отдельное равенство заморозки и модель исходного layout дают модель
    расширенной системы. Такая форма точно согласует интерфейс, в котором
    [pi expr = value] и модель уравнений экспортируются раздельно. *)
Lemma hm_cover_frozen_equation_intro :
    forall expr value work pi,
    hm_ground_expression value ->
    subst_logical pi expr = value ->
    equations_model pi work ->
    equations_model pi ((expr, value) :: work).
Proof.
  intros expr value work pi Ground Value Model.
  unfold equations_model in *. constructor; [|exact Model].
  simpl. rewrite Value. symmetry. now apply hm_ground_expression_instance.
Qed.

(** Любая покрывающая подстановка, у которой образ выражения ground,
    сохраняет его фактическое значение, зафиксированное расширенной
    принципиальной системой. Само ground-свойство является отдельным
    семантическим обязательством и здесь не постулируется для [alpha]. *)
Theorem hm_cover_frozen_expression_stable :
    forall expr value work pi mu gamma bound,
    ids_below bound expr ->
    SI.symbolic_factor bound pi mu gamma ->
    hm_ground_expression value ->
    equations_model pi ((expr, value) :: work) ->
    hm_ground_expression (subst_logical mu expr) ->
    subst_logical mu expr = value.
Proof.
  intros expr value work pi mu gamma bound IDs Factor Ground Equations MuGround.
  eapply hm_cover_ground_factor_rigidity; [exact IDs|exact Factor| |exact MuGround].
  exact (hm_cover_frozen_equation_model expr value work pi Ground Equations).
Qed.

(** Декодирование сохраняет терм, исходные константы которого не попадают
    в конечный интервал кодирования. Логические и eigen-имена сохраняются
    без дополнительных ограничений. *)
Lemma hm_cover_decode_avoids_constants :
    forall t base xs,
    (forall c, In c (term_constants t) ->
      c < base \/ base + length xs <= c) ->
    hm_cover_decode base xs t = t.
Proof.
  induction t as [y|y|y|c|a IHa b IHb]; intros base xs Fresh;
    unfold hm_cover_decode in *; simpl in *.
  - reflexivity.
  - reflexivity.
  - destruct y.
  - destruct (Fresh c (or_introl eq_refl)) as [Before|After].
    + assert (Test : (base <=? c) = false) by (apply Nat.leb_gt; lia).
      now rewrite Test.
    + assert (Test : (base <=? c) = true) by (apply Nat.leb_le; lia).
      rewrite Test.
      assert (Outside : nth_error xs (c - base) = None).
      { apply nth_error_None. lia. }
      now rewrite Outside.
  - f_equal.
    + apply IHa. intros c Used. apply Fresh. apply in_or_app. now left.
    + apply IHb. intros c Used. apply Fresh. apply in_or_app. now right.
Qed.

(** На сыром старом терме два остатка дают одинаковый результат после
    декодирования, если модели совпадают на старых ключах, каждая из них
    факторизуется через общий [pi], а конечный образ исходной модели не
    содержит кодирующих констант. Уровни старых ключей произвольны. *)
Lemma hm_cover_factored_old_term_agree :
    forall t bound factor_bound model rho pi epsilon delta base xs,
    bound <= factor_bound -> ids_below bound t ->
    same_below bound model rho ->
    SI.symbolic_factor factor_bound model pi epsilon ->
    SI.symbolic_factor factor_bound rho pi delta ->
    (forall c, In c (term_constants (subst_logical rho t)) ->
      c < base \/ base + length xs <= c) ->
    hm_cover_decode base xs (subst_logical epsilon (subst_logical pi t)) =
      subst_logical delta (subst_logical pi t).
Proof.
  intros t bound factor_bound model rho pi epsilon delta base xs Below IDs
    Same FactorModel FactorRho Fresh.
  assert (ModelTerm : subst_logical epsilon (subst_logical pi t) = subst_logical model t).
  { rewrite subst_logical_compose.
    apply subst_logical_same_below with (n := bound); [exact IDs|].
    intros x X. apply FactorModel. lia. }
  assert (RhoTerm : subst_logical delta (subst_logical pi t) = subst_logical rho t).
  { rewrite subst_logical_compose.
    apply subst_logical_same_below with (n := bound); [exact IDs|].
    intros x X. apply FactorRho. lia. }
  rewrite ModelTerm, RhoTerm.
  rewrite (subst_logical_same_below bound model rho t IDs Same).
  now apply hm_cover_decode_avoids_constants.
Qed.

(** Каждое логическое вхождение в образе старого сырого терма имеет один
    и тот же свободный alias при локальном остатке и единой композиции
    [beta = delta ∘ gamma]. Доказательство учитывает всю пару имени и
    не требует ограничений ID или уровней в образах подстановок. *)
Theorem hm_cover_old_term_free_alias :
    forall t bound factor_bound model rho pi epsilon delta mu gamma base xs y,
    bound <= factor_bound -> ids_below bound t ->
    same_below bound model rho ->
    SI.symbolic_factor factor_bound model pi epsilon ->
    SI.symbolic_factor factor_bound rho pi delta ->
    SI.symbolic_factor factor_bound pi mu gamma ->
    (forall c, In c (term_constants (subst_logical rho t)) ->
      c < base \/ base + length xs <= c) ->
    In y (term_logical_support (subst_logical mu t)) ->
    hm_cover_decode base xs (subst_logical epsilon (gamma y)) =
      subst_logical delta (gamma y).
Proof.
  intros t bound factor_bound model rho pi epsilon delta mu gamma base xs y
    Bound IDs Same FactorModel FactorRho FactorGamma Fresh Used.
  assert (GammaTerm : subst_logical gamma (subst_logical mu t) = subst_logical pi t).
  { rewrite subst_logical_compose.
    apply subst_logical_same_below with (n := bound); [exact IDs|].
    intros x X. apply FactorGamma. lia. }
  assert (BetaTerm :
    subst_logical (fun x => subst_logical delta (gamma x)) (subst_logical mu t) =
      subst_logical delta (subst_logical pi t)).
  { rewrite <- subst_logical_compose. now rewrite GammaTerm. }
  eapply hm_cover_decoded_occurrence_agree
    with (t := subst_logical mu t) (gamma := gamma)
      (beta := fun x => subst_logical delta (gamma x)); [|exact Used].
  rewrite GammaTerm, BetaTerm.
  eapply hm_cover_factored_old_term_agree; eauto.
Qed.
