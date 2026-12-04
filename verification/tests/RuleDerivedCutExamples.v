Require Import tests.PureUniformAllBoundCut.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge Rule.Search.RuleSearchBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Search.Invariants.RuleSearchInvariantsSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.Invariants.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.
Require Export Pure.Uniform.PureUniformBoundedCut.
Require tests.PureUniformBoundedCutAssumptions.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

(** * Граница применимости разреза производной программной формулы

    Существующая предпосылка [clause_realizable_below] требует одного и того
    же переноса при всех границах и уровнях. Ниже приведён конкретный
    успешный [prepare], его вычисленный [derive_ctx] и конечный вывод запроса,
    для которых эта предпосылка ложна: при нулевой границе необходимый
    свидетель закона не является [runtime_term_wf]. Это не контрпример к
    корректности поиска при его настоящей границе, равной двум. Второй
    пример показывает необходимость корректности префикса при внутреннем
    [U_forall]. Поэтому для фактических свидетелей используется
    [uniform_replace_wf], а не всеуровневая реализуемость. *)

(** Исходное состояние: переменная [(0,0)] уже находится в области. *)
Definition derived_example_initial : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** После выделения новой переменной [(1,0)] хранилище остаётся пустым. *)
Definition derived_example_answer : state :=
  {| store := StoreImpl.empty; next_id := 2 |}.

(** Нормализуемость пустого хранилища: поиск любого ключа возвращает
    отсутствие, поэтому требуемое условие выполняется вакуумно. *)
Lemma derived_example_normalizes : store_normalizes StoreImpl.empty.
Proof.
  intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate.
Qed.

(** В пустом хранилище нормализация не изменяет runtime-терм: все его
    логические переменные несвязаны, значит, он уже в нормальной форме. *)
Lemma derived_example_normal_form : forall
    (S : store_normalizes StoreImpl.empty) t,
  normal_form StoreImpl.empty S t = t.
Proof.
  intros S t. apply normal_iff_normal_form. apply unbound_normal_self.
  unfold unbound_term. intros. apply StoreImpl.lookup_empty.
Qed.

(** Программа содержит факт, доказывающий запрос и удерживающий его
    свободную переменную от обобщения при [derive_ctx]. *)
Definition derived_example_context : RF.context :=
  [{| RF.closure_binders := Empty_set;
      RF.closure_env := closed_environment;
      RF.closure_clause := RF.DAtom 0 (LVar (0, 0)) |}].

(** Подготовка сопоставляет свежую логическую переменную закона с переменной
    запроса. Раскрытие вычислений использует тождественность нормализации
    пустым хранилищем и возвращает указанное сопоставление. *)
Lemma derived_example_prepare :
  RP.prepare 0 derived_example_initial derived_example_normalizes
    closed_environment (RF.GAtom 0 (LVar (0, 0))) 1
    (RF.GAtom 0 (BVar None)) (RF.DAtom 1 (BVar None)) =
  Some ([(1, 0)], RF.GAtom 0 (LVar (1, 0)), RF.DAtom 1 (LVar (1, 0)),
    StoreImpl.set (1, 0) (LVar (0, 0)) StoreImpl.empty,
    derived_example_answer).
Proof.
  unfold RP.prepare, derived_example_initial, derived_example_answer.
  cbn [RP.allocate_fresh fst snd map
    RuleInstantiation.open_telescope_goal
    RuleInstantiation.open_telescope_clause
    RuleInstantiation.open_layers
    RuleInstantiation.rename_open_goal RuleInstantiation.rename_open_clause
     Terms.term_fold].
  cbn [RuleInstantiation.open_goal RuleInstantiation.open_clause
     RuleInstantiation.rename_open_goal RuleInstantiation.rename_open_clause
     TermBinders.rename_open_term TermBinders.subst_binders_term
     Terms.term_fold hd next_id store].
  unfold RP.match_closed_goals.
    cbn [RP.norm_goal RP.close_goal RP.subst_binders_goal Terms.term_fold
      TermBinders.subst_binders_term
     RuleInstantiation.sigma_subst_goal Terms.solution_term
     normal_substitution].
  cbn [lift_runtime TermBinders.subst_binders_term Terms.term_fold
    Terms.solution_term normal_substitution].
  unfold normal_substitution.
  rewrite !derived_example_normal_form.
  unfold RuleMatchingSyntax.match_goal_full.
  cbn [lift_runtime RuleMatchingSyntax.build_gpair].
  destruct (Nat.eq_dec 0 0) as [_|N]; [|contradiction].
  cbn [RuleMatchingSyntax.match_gpair RuleMatchingSyntax.reveal_term].
  destruct (Nat.eq_dec 0 0) as [_|N]; [|contradiction].
  cbn [RuleMatchingSyntax.match_term_full RuleMatchingSyntax.term_to_runtime].
  rewrite ?StoreImpl.lookup_empty. reflexivity.
Qed.

(** Результат настоящего [derive_ctx] — факт с той же переменной запроса.
    Вычисление списков имён показывает отсутствие обобщаемых переменных;
    подстановка сопоставления заменяет выделенную переменную переменной запроса. *)
Lemma derived_example_derive :
  RD.derive_ctx derived_example_answer derived_example_normalizes
    closed_environment (RF.GAtom 0 (LVar (0, 0)))
    (RF.GAtom 0 (LVar (1, 0))) (RF.DAtom 1 (LVar (1, 0)))
    [(1, 0)] (StoreImpl.set (1, 0) (LVar (0, 0)) StoreImpl.empty)
    derived_example_context = RF.DAtom 1 (LVar (0, 0)).
Proof.
  unfold RD.derive_ctx, RD.derive, store_lookup_instance,
    RD.context_free_support,
    derived_example_context, derived_example_answer.
  cbn [flat_map store RD.goal_free_norm RD.clause_free_norm
    RuleSupport.goal_support_by RuleSupport.clause_support_by
    RuleSupport.term_support_by Terms.term_fold].
  rewrite !derived_example_normal_form.
  cbn [term_fold Utils.list_minus filter nodup app].
  rewrite StoreImpl.lookup_set_eq.
   cbn [RD.sigma_subst_clause Terms.solution_term].
  rewrite StoreImpl.lookup_set_eq.
  unfold RD.closure_free_support.
  cbn [RF.closure_env RF.closure_clause].
  cbn [RD.clause_free_norm RuleSupport.clause_support_by
    RuleSupport.term_support_by Terms.term_fold].
  rewrite !derived_example_normal_form.
  cbn [term_fold Utils.list_minus filter nodup app
    variable_eq_dec in_dec].
  cbn [RD.close_many RP.norm_clause RuleInstantiation.sigma_subst_clause
    Terms.solution_term lift_runtime].
  unfold normal_substitution. rewrite derived_example_normal_form. reflexivity.
Qed.

(** Чистый образ закона [forall x. 0(x) => 1(x)]. *)
Definition derived_example_law : closure :=
  {| closure_binders := Empty_set;
     closure_env := closed_environment;
     closure_clause :=
       RT.law 1 (RT.translate_goal (RF.GAtom 0 (BVar None)))
         (RT.translate_clause (RF.DAtom 1 (BVar None))) |}.

(** Чистый образ исходного факта программы. *)
Definition derived_example_fact : closure :=
  {| closure_binders := Empty_set;
     closure_env := closed_environment;
     closure_clause := DAtom 0 (LVar (0, 0)) |}.

(** Чистый образ вычисленной производной программной формулы. *)
Definition derived_example_derived : closure :=
  {| closure_binders := Empty_set;
     closure_env := closed_environment;
     closure_clause := DAtom 1 (LVar (0, 0)) |}.

(** Запрос имеет конечный равномерный вывод при настоящей границе ответа:
    выбирается имеющийся факт, чья голова непосредственно совпадает с целью. *)
Lemma derived_example_query_uniform :
  uniform 2 0 [derived_example_fact] Empty_set closed_environment
    (GAtom 0 (LVar (0, 0))).
Proof.
  eapply U_atom with (c := derived_example_fact).
  - left. reflexivity.
  - apply UB_fact. reflexivity.
Qed.

(** Для этого же конкретного примера перенос обратной цепочки действительно
    выполняется на всякой границе не меньше единицы и при произвольном
    префиксе контекста. Свидетель закона — именно переменная запроса;
    её корректность следует из границы, а тело закона — из факта программы. *)
Lemma derived_example_realizable_above :
  forall n l, 1 <= n ->
  forall (d1 : context) B (e : environment B) p (t : term B),
    uniform_back n l (d1 ++ [derived_example_law; derived_example_fact])
      Empty_set closed_environment (DAtom 1 (LVar (0, 0))) p
      (apply_bound_env e t) ->
    uniform n l (d1 ++ [derived_example_law; derived_example_fact])
      B e (GAtom p t).
Proof.
  intros n l N d1 B e p t Bk.
  pose proof (uniform_back_fact_pred n l _ Empty_set closed_environment
    1 (LVar (0, 0)) p (apply_bound_env e t) Bk) as P.
  subst p.
  pose proof (uniform_back_fact_head n l _ Empty_set closed_environment
    1 (LVar (0, 0)) 1 (apply_bound_env e t) Bk) as E.
  simpl in E.
  eapply U_atom with (c := derived_example_law).
  - apply in_or_app. right. simpl. auto.
  - change (uniform_back n l (d1 ++ [derived_example_law; derived_example_fact])
      Empty_set closed_environment
      (DForall (DImplies (GAtom 0 (BVar None)) 1 (BVar None))) 1
      (apply_bound_env e t)).
    eapply UB_forall with (witness := LVar (0, 0)).
    + unfold runtime_term_wf, ids_below. simpl.
      split; [intros i [<-|[]]; lia|lia].
    + eapply UB_rule.
      * simpl. exact E.
      * eapply U_atom with (c := derived_example_fact).
        -- apply in_or_app. right. simpl. auto.
        -- apply UB_fact. reflexivity.
Qed.

(** Для вычисленного примера любое продолжение переносится на закон при
    границе не меньше единицы; вложенные цели продолжения не ограничиваются.
    Применяется общая лемма замены с предыдущим локальным переносом. *)
Corollary derived_example_replace :
  forall n l, 1 <= n -> forall B (e : environment B) g,
    uniform n l [derived_example_derived; derived_example_fact] B e g ->
    uniform n l [derived_example_law; derived_example_fact] B e g.
Proof.
  intros n l N B e g U.
  eapply PureUniformBoundedCutAssumptions.uniform_replace_above;
    [| |exact U].
  - split.
    + intros [].
    + simpl. auto.
  - intros n' l' NN LL d1 B' e' p t Bk.
    eapply derived_example_realizable_above; [lia|exact Bk].
Qed.

(** Даже для этих реальных подготовки и результата требуемая старым
    разрезом всеуровневая реализуемость ложна. При границе [0] обратная
    цепочка производного факта существует, но закон должен использовать
    свидетеля [LVar (0,0)], чей идентификатор не меньше границы. Другой
    имеющийся факт имеет несовпадающий предикат. *)
Theorem derived_example_not_universally_realizable :
  ~ clause_realizable_below derived_example_derived
      [derived_example_law; derived_example_fact].
Proof.
  intros H.
  assert (Bk : uniform_back 0 0
      [derived_example_law; derived_example_fact] Empty_set closed_environment
      (DAtom 1 (LVar (0, 0))) 1 (LVar (0, 0))).
  { apply UB_fact. reflexivity. }
  pose proof (H 0 0 [] Empty_set closed_environment 1 (LVar (0, 0)) Bk)
    as U.
  apply uniform_atom_inv in U. destruct U as [c [I B]].
  simpl in I. destruct I as [E|[E|[]]]; subst c.
  - change (uniform_back 0 0 [derived_example_law; derived_example_fact]
      Empty_set closed_environment
      (DForall (DImplies (GAtom 0 (BVar None)) 1 (BVar None)))
      1 (LVar (0, 0))) in B.
    apply uniform_back_forall_elim in B. destruct B as [w [W B]].
    assert (Obs : forall n l d B0 (e : environment B0) (cl : clause B0) p t,
        uniform_back n l d B0 e cl p t ->
        match cl in clause X return environment X -> Prop with
        | DImplies _ _ h => fun e0 => apply_bound_env e0 h = t
        | _ => fun _ => True
        end e).
    { intros. destruct H0; simpl; auto. }
    pose proof (Obs _ _ _ _ _ _ _ _ B) as E. simpl in E. subst w.
    unfold runtime_term_wf, ids_below in W. simpl in W.
    destruct W as [W _]. specialize (W 0 (or_introl eq_refl)). lia.
  - change (uniform_back 0 0 [derived_example_law; derived_example_fact]
      Empty_set closed_environment (DAtom 0 (LVar (0, 0))) 1
      (LVar (0, 0))) in B.
    pose proof (uniform_back_fact_pred 0 0
      [derived_example_law; derived_example_fact] Empty_set closed_environment
      0 (LVar (0, 0)) 1 (LVar (0, 0)) B) as E.
    discriminate E.
Qed.


(** * Корректность префикса при внутренних [U_forall]

    Ограничения снизу на числа недостаточно: [uniform_cut_above] допускает
    произвольный префикс, в том числе некорректный. Если доказательство запроса
    внутри программы применяет [U_forall], такой префикс может заблокировать
    повторное использование запроса. *)

(** Программа доказывает предикат [0] через всеобщую тривиальную цель. *)
Definition forall_example_program : closure :=
  {| closure_binders := Empty_set; closure_env := closed_environment;
     closure_clause := DImplies (GForall GTrue) 0 (Cst 0) |}.

(** Тот же программный пункт до перевода в чистый язык. *)
Definition forall_example_context : RF.context :=
  [{| RF.closure_binders := Empty_set; RF.closure_env := closed_environment;
      RF.closure_clause := RF.DImplies (RF.GForall RF.GTrue) 0 (Cst 0) |}].

(** Закон с нулевым телескопом: из запроса выводится новый факт. *)
Definition forall_example_law : closure :=
  {| closure_binders := Empty_set; closure_env := closed_environment;
     closure_clause := DImplies (GAtom 0 (Cst 0)) 1 (Cst 0) |}.

(** Производный факт для этого закона. *)
Definition forall_example_derived : closure :=
  {| closure_binders := Empty_set; closure_env := closed_environment;
     closure_clause := DAtom 1 (Cst 0) |}.

(** Некорректный на уровне ноль префикс с отличным предикатом. *)
Definition forall_example_bad : closure :=
  {| closure_binders := Empty_set; closure_env := closed_environment;
     closure_clause := DAtom 2 (EVar (0, 5)) |}.

(** Подготовка без выделения переменных успешно сопоставляет запрос сам
    с собой и сохраняет исходное состояние. Обе части равенства вычисляются
    к одному результату, поэтому достаточно рефлексивности. *)
Lemma forall_example_prepare :
  RP.prepare 0 derived_example_initial derived_example_normalizes
    closed_environment (RF.GAtom 0 (Cst 0)) 0
    (RF.GAtom 0 (Cst 0)) (RF.DAtom 1 (Cst 0)) =
  Some ([], RF.GAtom 0 (Cst 0), RF.DAtom 1 (Cst 0),
    StoreImpl.empty, derived_example_initial).
Proof.
  reflexivity.
Qed.

(** [derive_ctx] действительно вычисляет указанный производный факт:
    обе части равенства совпадают по вычислению. *)
Lemma forall_example_derive :
  RD.derive_ctx derived_example_initial derived_example_normalizes
    closed_environment (RF.GAtom 0 (Cst 0)) (RF.GAtom 0 (Cst 0))
    (RF.DAtom 1 (Cst 0)) [] StoreImpl.empty forall_example_context =
  RF.DAtom 1 (Cst 0).
Proof.
  reflexivity.
Qed.

(** На корректном исходном контексте запрос имеет конечный вывод, в котором
    тело правила доказывается через [U_forall]. Выбирается программная
    формула, а её всеобщая посылка доказывается правилом истинной цели. *)
Lemma forall_example_query_uniform :
  uniform 1 0 [forall_example_program] Empty_set closed_environment
    (GAtom 0 (Cst 0)).
Proof.
  eapply U_atom with (c := forall_example_program).
  - left. reflexivity.
  - apply UB_rule; [reflexivity|].
    apply U_forall.
    + constructor; [split; [intros []|simpl; auto]|constructor].
    + intros [].
    + exact I.
    + apply U_true.
Qed.

(** В данном контексте запрос не выводим: его единственная подходящая
    программная формула требует [U_forall], а присутствующее некорректное замыкание
    исключает проверку [context_wf]. Разбор выбранной программной формулы
    исключает две головы по предикату, а третью — по некорректности контекста. *)
Lemma forall_example_query_bad_context :
  ~ uniform 1 0 [forall_example_bad; forall_example_law;
                  forall_example_program] Empty_set closed_environment
      (GAtom 0 (Cst 0)).
Proof.
  intros U.
  assert (RuleObs : forall n l d B (e : environment B) (c : clause B) p t,
      uniform_back n l d B e c p t ->
      match c in clause X return environment X -> Prop with
      | DImplies g q _ => fun e0 =>
          p = q /\ uniform n l d _ e0 g
      | _ => fun _ => True
      end e).
  { intros. destruct H; simpl; auto. }
  apply uniform_atom_inv in U. destruct U as [c [I B]].
  simpl in I. destruct I as [E|[E|[E|[]]]]; subst c.
  - change (uniform_back 1 0
      [forall_example_bad; forall_example_law; forall_example_program]
      Empty_set closed_environment (DAtom 2 (EVar (0, 5))) 0 (Cst 0)) in B.
    pose proof (uniform_back_fact_pred 1 0 _ Empty_set closed_environment
      2 (EVar (0, 5)) 0 (Cst 0) B) as E. discriminate E.
  - change (uniform_back 1 0
      [forall_example_bad; forall_example_law; forall_example_program]
      Empty_set closed_environment
      (DImplies (GAtom 0 (Cst 0)) 1 (Cst 0)) 0 (Cst 0)) in B.
    pose proof (RuleObs _ _ _ _ _ _ _ _ B) as [E _]. discriminate E.
  - change (uniform_back 1 0
      [forall_example_bad; forall_example_law; forall_example_program]
      Empty_set closed_environment
      (DImplies (GForall GTrue) 0 (Cst 0)) 0 (Cst 0)) in B.
    pose proof (RuleObs _ _ _ _ _ _ _ _ B) as [_ Body].
    pose proof (uniform_forall_premises 1 0
      [forall_example_bad; forall_example_law; forall_example_program]
      Empty_set closed_environment (GForall GTrue) Body) as [W _].
    inversion W as [|? ? Bad _]; subst.
    destruct Bad as [_ Bad].
    simpl in Bad. lia.
Qed.

(** Даже при настоящей границе [1] перенос назад через вычисленный
    производный факт не выполняется для произвольного префикса: закон
    вынужден обратиться к запросу в контексте с некорректным замыканием. *)
Theorem forall_example_arbitrary_prefix_fails :
  ~ (forall (d1 : context) B (e : environment B) p (t : term B),
      uniform_back 1 0 (d1 ++ [forall_example_law; forall_example_program])
        (closure_binders forall_example_derived)
        (closure_env forall_example_derived)
        (closure_clause forall_example_derived) p (apply_bound_env e t) ->
      uniform 1 0 (d1 ++ [forall_example_law; forall_example_program])
        B e (GAtom p t)).
Proof.
  intros Real.
  assert (Bk : uniform_back 1 0
      [forall_example_bad; forall_example_law; forall_example_program]
      Empty_set closed_environment (DAtom 1 (Cst 0)) 1 (Cst 0)).
  { apply UB_fact. reflexivity. }
  pose proof (Real [forall_example_bad] Empty_set closed_environment
    1 (Cst 0) Bk) as U.
  apply uniform_atom_inv in U. destruct U as [c [I B]].
  simpl in I. destruct I as [E|[E|[E|[]]]]; subst c.
  - change (uniform_back 1 0
      [forall_example_bad; forall_example_law; forall_example_program]
      Empty_set closed_environment
      (DAtom 2 (EVar (0, 5))) 1 (Cst 0)) in B.
    pose proof (uniform_back_fact_pred 1 0 _ Empty_set closed_environment
      2 (EVar (0, 5)) 1 (Cst 0) B) as E. discriminate E.
  - change (uniform_back 1 0
      [forall_example_bad; forall_example_law; forall_example_program]
      Empty_set closed_environment
      (DImplies (GAtom 0 (Cst 0)) 1 (Cst 0)) 1 (Cst 0)) in B.
    assert (RuleObs : forall n l d B0 (e : environment B0)
        (c : clause B0) p t, uniform_back n l d B0 e c p t ->
        match c in clause X return environment X -> Prop with
        | DImplies g _ _ => fun e0 => uniform n l d _ e0 g
        | _ => fun _ => True
        end e).
    { intros. destruct H; simpl; auto. }
    apply forall_example_query_bad_context.
    exact (RuleObs _ _ _ _ _ _ _ _ B).
  - change (uniform_back 1 0
      [forall_example_bad; forall_example_law; forall_example_program]
      Empty_set closed_environment
      (DImplies (GForall GTrue) 0 (Cst 0)) 1 (Cst 0)) in B.
    assert (Pred : forall n l d B0 (e : environment B0)
        (c : clause B0) p t, uniform_back n l d B0 e c p t ->
        match c with DImplies _ q _ => p = q | _ => True end).
    { intros. destruct H; simpl; auto. }
    pose proof (Pred _ _ _ _ _ _ _ _ B) as E. discriminate E.
Qed.


(** В примере с внутренним [U_forall] производная программная формула реализуема во всех
    корректных расширениях программы. Здесь корректность контекста
    используется именно для проверки посылки [U_forall]. Инверсия цепочки
    производного факта определяет голову; затем используются закон и
    программная формула, а истинная цель доказывается под квантором. *)
Lemma forall_example_realizable_wf :
  forall n l (d1 : context),
    context_wf n l (d1 ++ [forall_example_law; forall_example_program]) ->
    forall B (e : environment B) p (t : term B),
      uniform_back n l (d1 ++ [forall_example_law; forall_example_program])
        (closure_binders forall_example_derived)
        (closure_env forall_example_derived)
        (closure_clause forall_example_derived) p (apply_bound_env e t) ->
      uniform n l (d1 ++ [forall_example_law; forall_example_program])
        B e (GAtom p t).
Proof.
  intros n l d1 CW B e p t Bk.
  change (uniform_back n l (d1 ++ [forall_example_law; forall_example_program])
    Empty_set closed_environment (DAtom 1 (Cst 0)) p (apply_bound_env e t)) in Bk.
  pose proof (uniform_back_fact_pred n l _ Empty_set closed_environment
    1 (Cst 0) p (apply_bound_env e t) Bk) as Ep.
  pose proof (uniform_back_fact_head n l _ Empty_set closed_environment
    1 (Cst 0) p (apply_bound_env e t) Bk) as Et.
  subst p.
  eapply U_atom with (c := forall_example_law).
  - apply in_or_app. right. simpl. auto.
  - change (uniform_back n l
      (d1 ++ [forall_example_law; forall_example_program])
      Empty_set closed_environment (DImplies (GAtom 0 (Cst 0)) 1 (Cst 0))
      1 (apply_bound_env e t)).
    apply UB_rule; [exact Et|].
    eapply U_atom with (c := forall_example_program).
    + apply in_or_app. right. simpl. auto.
    + apply UB_rule; [reflexivity|].
      apply U_forall.
      * exact CW.
      * intros [].
      * exact I.
      * apply U_true.
Qed.

(** При корректной исходной секвенции вычисленный производный факт можно
    заменить законом даже для произвольной чистой цели продолжения.
    Общая лемма замены применяется с предыдущим локальным переносом. *)
Corollary forall_example_replace_wf :
  forall n l B (e : environment B) g,
    context_wf n l [forall_example_derived; forall_example_program] ->
    environment_wf n l e -> goal_wf n l g ->
    uniform n l [forall_example_derived; forall_example_program] B e g ->
    uniform n l [forall_example_law; forall_example_program] B e g.
Proof.
  intros n l B e g CW EW GW U.
  eapply uniform_replace_wf; [| |exact CW|exact EW|exact GW|exact U].
  - split; [intros []|simpl; auto].
  - intros n' l' _ _ d1 W B' e' p t Bk.
    eapply forall_example_realizable_wf; eauto.
Qed.
