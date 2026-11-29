From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolic
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  tests.RuleReductionRankedConcrete
  tests.RuleRankedProductivity.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.

(** * Семь административных кванторов конкретной производной

    Все переменные запроса имеют старые идентификаторы от нуля до шести.
    Контекст универсально доказывает [P], а заключение и продолжение —
    константный факт [Q]. Имена обобщаются по запросу, хотя не встречаются
    в заключении. Символическая подготовка действительно даёт указанный
    matcher, а не только искусственно выбранную подстановку. Семь
    кванторов добавляются производной программной формуле и остаются после
    чистого перевода.

    Пример отделяет высоту вывода от полезной меры прогресса: чистый вывод
    с законом имеет высоту пять, тогда как продолжение с этой производной
    не выводится на высоте семь. Контекстный разрез далее устраняет этот
    частный административный рост без оценки высоты. Никакой из этих
    фактов не является контрпримером полноте поиска. *)

(** Терм запроса содержит ровно семь старых логических имён. *)
Definition concrete_term : runtime_term :=
  Con (LVar (0, 0)) (Con (LVar (1, 0)) (Con (LVar (2, 0))
    (Con (LVar (3, 0)) (Con (LVar (4, 0))
      (Con (LVar (5, 0)) (LVar (6, 0))))))).

(** Программа [forall z. P(z)]. *)
Definition concrete_program : RF.context :=
  [{| RF.closure_binders := Empty_set;
      RF.closure_clause := RF.DForall (RF.DAtom 0 (BVar None));
      RF.closure_env := closed_environment |}].

(** Запрос [P(T)] и открытый образец [P(v)]. *)
Definition concrete_query : RF.goal Empty_set := RF.GAtom 0 concrete_term.
Definition concrete_open_premise : RF.goal Empty_set :=
  RF.GAtom 0 (LVar (7, 0)).

(** Заключение [Q(0)] не содержит ни одной переменной запроса. *)
Definition concrete_conclusion : RF.clause Empty_set := RF.DAtom 1 (Cst 0).

(** Явный домен сопоставления содержит свежую переменную даже в случае,
    когда её значение не используется в заключении. *)
Definition concrete_matching (x : variable) : option runtime_term :=
  if variable_eq_dec x (7, 0) then Some concrete_term else None.

(** Константный факт под [n] неиспользуемыми кванторами. *)
Fixpoint concrete_fact {B} (n : nat) : RF.clause B :=
  match n with
  | 0 => RF.DAtom 1 (Cst 0)
  | S k => RF.DForall (concrete_fact k)
  end.

(** Реальная символическая операция добавляет все семь кванторов. *)
Lemma concrete_symbolic_derived :
  SG.symbolic_derived (fun x => LVar x) concrete_matching closed_environment
    concrete_query concrete_open_premise concrete_conclusion [(7, 0)]
    concrete_program = concrete_fact 7.
Proof. vm_compute. reflexivity. Qed.

(** Исходный закрытый образец использует связанное имя rule. *)
Definition concrete_premise : RF.goal (option Empty_set) :=
  RF.GAtom 0 (BVar None).

(** Заключение под тем же связующим также константно. *)
Definition concrete_bound_conclusion : RF.clause (option Empty_set) :=
  RF.DAtom 1 (Cst 0).

(** Полная rule-цель с константным продолжением. *)
Definition concrete_rule : RF.goal Empty_set :=
  RF.GRule concrete_query 1 concrete_premise concrete_bound_conclusion
    (RF.GAtom 1 (Cst 0)).

(** Полный matcher связывает единственное свежее имя с термом запроса.
    Вычисление раскрывает подготовку; последнее чтение пустого хранилища
    подтверждает, что других связей нет. *)
Lemma concrete_symbolic_match :
  symbolic_prepare 7 0 (fun x => LVar x) closed_environment concrete_query 1
    concrete_premise concrete_bound_conclusion =
  Some ([(7, 0)], concrete_open_premise, concrete_conclusion,
    StoreImpl.set (7, 0) concrete_term StoreImpl.empty).
Proof.
  unfold symbolic_prepare, concrete_query, concrete_premise,
    concrete_bound_conclusion, concrete_open_premise, concrete_conclusion,
    symbolic_fresh.
  cbn.
  rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** С фактической частичной функцией результата matcher получается та же
    семикратно квантифицированная производная. *)
Lemma concrete_matched_derived :
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x
      (StoreImpl.set (7, 0) concrete_term StoreImpl.empty))
    closed_environment concrete_query concrete_open_premise
    concrete_conclusion [(7, 0)] concrete_program = concrete_fact 7.
Proof.
  cbv beta zeta delta [SG.symbolic_derived].
  cbn [filter].
  rewrite StoreImpl.lookup_set_eq.
  vm_compute. reflexivity.
Qed.

(** Перевод не устраняет административные кванторы. *)
Lemma concrete_derived_translation :
  RT.translate_clause (SG.symbolic_derived (fun x => LVar x)
    concrete_matching closed_environment concrete_query concrete_open_premise
    concrete_conclusion [(7, 0)] concrete_program) = pure_fact 7.
Proof. rewrite concrete_symbolic_derived. reflexivity. Qed.

(** Чистая программа, полученная переводом [forall z. P(z)]. *)
Definition pure_program : PureFormulas.context :=
  [{| PureFormulas.closure_binders := Empty_set;
      PureFormulas.closure_clause :=
        PureFormulas.DForall (PureFormulas.DAtom 0 (BVar None));
      PureFormulas.closure_env := closed_environment |}].

(** Закон [forall z. P(z) => Q(0)]. *)
Definition pure_law : PureFormulas.closure :=
  {| PureFormulas.closure_binders := Empty_set;
     PureFormulas.closure_clause := PureFormulas.DForall
       (PureFormulas.DImplies (PureFormulas.GAtom 0 (BVar None)) 1 (Cst 0));
     PureFormulas.closure_env := closed_environment |}.

(** Производная [forall^7. Q(0)]. *)
Definition pure_derived : PureFormulas.closure :=
  {| PureFormulas.closure_binders := Empty_set;
     PureFormulas.closure_clause := pure_fact 7;
     PureFormulas.closure_env := closed_environment |}.

(** Структурный перевод полного [GRule] совпадает с использованной ниже
    конъюнкцией запроса и локального закона. *)
Lemma concrete_rule_translation :
  RT.translate_goal concrete_rule =
  PureFormulas.GAnd (PureFormulas.GAtom 0 concrete_term)
    (PureFormulas.GImplies (PureFormulas.DForall
      (PureFormulas.DImplies (PureFormulas.GAtom 0 (BVar None)) 1 (Cst 0)))
      (PureFormulas.GAtom 1 (Cst 0))).
Proof. reflexivity. Qed.

(** Терму запроса разрешено быть свидетелем на границе семь и уровне ноль. *)
Lemma concrete_term_wf : proof_term 7 0 concrete_term.
Proof.
  unfold concrete_term, runtime_wf, proof_term, ids_below.
  simpl. split; [intros i H; intuition subst; lia|repeat split; lia].
Qed.

(** Запрос имеет равномерный вывод с ограничением высоты два: выбирается
    программная формула [forall z. P(z)] и специализируется термом запроса. *)
Lemma concrete_query_height :
  bounded_uniform 2 7 0 pure_program Empty_set closed_environment
    (PureFormulas.GAtom 0 concrete_term).
Proof.
  eapply BU_atom with (c :=
    {| PureFormulas.closure_binders := Empty_set;
       PureFormulas.closure_clause :=
         PureFormulas.DForall (PureFormulas.DAtom 0 (BVar None));
       PureFormulas.closure_env := closed_environment |}).
  - now left.
  - simpl. eapply BUB_forall with (witness := concrete_term).
    + exact concrete_term_wf.
    + apply BUB_fact. reflexivity.
Qed.

(** Продолжение выводится из закона и программы с ограничением высоты пять:
    закон специализируется термом запроса, после чего используется предыдущая
    программная формула для его предпосылки. *)
Lemma concrete_law_height :
  bounded_uniform 5 7 0 (pure_law :: pure_program) Empty_set
    closed_environment (PureFormulas.GAtom 1 (Cst 0)).
Proof.
  eapply BU_atom with (c := pure_law); [now left|].
  unfold pure_law; simpl.
  eapply BUB_forall with (witness := concrete_term).
  - exact concrete_term_wf.
  - eapply BUB_rule; [reflexivity|].
    eapply BU_atom with (c :=
      {| PureFormulas.closure_binders := Empty_set;
         PureFormulas.closure_clause :=
           PureFormulas.DForall (PureFormulas.DAtom 0 (BVar None));
         PureFormulas.closure_env := closed_environment |}).
    + now right; left.
    + simpl. eapply BUB_forall with (witness := concrete_term).
      * exact concrete_term_wf.
      * apply BUB_fact. reflexivity.
Qed.

(** Весь чистый перевод правила имеет вывод высоты семь. *)
Lemma concrete_rule_height :
  bounded_uniform 7 7 0 pure_program Empty_set closed_environment
    (PureFormulas.GAnd (PureFormulas.GAtom 0 concrete_term)
      (PureFormulas.GImplies (PureFormulas.DForall
        (PureFormulas.DImplies (PureFormulas.GAtom 0 (BVar None)) 1 (Cst 0)))
        (PureFormulas.GAtom 1 (Cst 0)))).
Proof.
  apply BU_and.
  - eapply (proj1 bounded_uniform_height_mono); [exact concrete_query_height|lia].
  - apply BU_implies. exact concrete_law_height.
Qed.

(** Производная позволяет вывести продолжение на высоте восемь. *)
Lemma concrete_derived_height_eight :
  bounded_uniform 8 7 0 (pure_derived :: pure_program) Empty_set
    closed_environment (PureFormulas.GAtom 1 (Cst 0)).
Proof.
  eapply BU_atom with (c := pure_derived); [now left|].
  unfold pure_derived. cbn [pure_fact].
  do 7 (eapply BUB_forall with (witness := Cst 0);
    [split; [intros i []|exact I]|]).
  apply BUB_fact. reflexivity.
Qed.

(** На высоте семь продолжение с конкретной производной не выводится:
    семь универсальных правил уже исчерпывают бюджет после атомарного
    выбора. Исходная программная формула имеет другой номер предиката. *)
Lemma concrete_derived_not_height_seven :
  ~ bounded_uniform 7 7 0 (pure_derived :: pure_program) Empty_set
    closed_environment (PureFormulas.GAtom 1 (Cst 0)).
Proof.
  intro U.
  pose proof (bounded_uniform_atom_observation _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs.
  destruct (Obs 6 eq_refl) as [c [[E|[E|[]]] Back]]; subst c.
  - unfold pure_derived in Back. cbn [pure_fact] in Back. simpl in Back.
    do 6 (
      let O := fresh "Observe" in
      let Next := fresh "Next" in
      match goal with
      | H : bounded_uniform_back (S ?n) _ _ _ _ _
          (PureFormulas.DForall _) _ _ |- _ =>
          pose proof (bounded_uniform_back_forall_observation
            _ _ _ _ _ _ _ _ _ H) as O;
          simpl in O; destruct (O n eq_refl) as [? [? Next]];
          clear H O
      end).
    match goal with
    | H : bounded_uniform_back 0 _ _ _ _ _ (PureFormulas.DForall _) _ _ |- _ =>
        exact (bounded_uniform_back_zero_observation _ _ _ _ _ _ _ _ _
          H eq_refl)
    end.
  - cbn [pure_program] in Back.
    pose proof (bounded_uniform_back_forall_observation
      _ _ _ _ _ _ _ _ _ Back) as O.
    simpl in O. destruct (O 5 eq_refl) as [w [_ Fact]].
    pose proof (uniform_back_fact_observation _ _ _ _ _ _ _ _
      ((proj2 bounded_uniform_forget) _ _ _ _ _ _ _ _ _ Fact)) as F.
    simpl in F. destruct F as [E _]. discriminate E.
Qed.

(** Предлагаемая оценка административного роста [h -> S h] неверна уже
    для этой конкретной производной: входная высота равна пяти. *)
Lemma concrete_derived_not_productive :
  ~ productive_continuation 7 0 (pure_law :: pure_program)
      (pure_derived :: pure_program) closed_environment closed_environment
      (PureFormulas.GAtom 1 (Cst 0)) (PureFormulas.GAtom 1 (Cst 0)).
Proof.
  intro Productive.
  apply concrete_derived_not_height_seven.
  eapply (proj1 bounded_uniform_height_mono).
  - exact (Productive 5 concrete_law_height).
  - lia.
Qed.


Require Import tests.RuleReductionRankedAdministrativeCut.

(** Замыкание фактической символической производной семивариабельного
    примера: домен подстановки считывается из результата полного matcher. *)
Definition concrete_symbolic_closure : PureFormulas.closure :=
  {| PureFormulas.closure_binders := Empty_set;
     PureFormulas.closure_clause := RuleTranslation.translate_clause
       (RulePreparationSymbolicGeneralization.symbolic_derived (fun x => LVar x)
         (fun x => StoreImpl.lookup x
           (StoreImpl.set (7, 0) concrete_term StoreImpl.empty))
         closed_environment concrete_query concrete_open_premise
         concrete_conclusion [(7, 0)] concrete_program);
     PureFormulas.closure_env := closed_environment |}.

(** Для конкретной производной из контрпримера все семь административных
    кванторов поглощаются контекстным разрезом при любом чистом
    продолжении, границе и уровне. Это не устанавливает продуктивности
    Rule-поиска и не задаёт убывающего ранга для произвольных производных. *)
Corollary concrete_symbolic_administrative_cut :
  forall bound level base B (env : environment B) goal,
  uniform bound level (concrete_symbolic_closure :: base) B env goal <->
  uniform bound level (administrative_closure 0 :: base) B env goal.
Proof.
  intros. unfold concrete_symbolic_closure.
  rewrite concrete_matched_derived.
  change (uniform bound level (administrative_closure 7 :: base) B env goal <->
    uniform bound level (administrative_closure 0 :: base) B env goal).
  apply administrative_uniform_equiv.
Qed.
