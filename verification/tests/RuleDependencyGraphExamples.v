From Stdlib Require Import List Arith Lia Wellfounded.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformTransport Rule.RuleFormulas
  Rule.RuleTranslation Rule.RuleTranslationContext
  Substitution.SubstitutionNormal
  Rule.Preparation.RulePreparationSymbolic
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  tests.RuleSymbolicAccessibility
  Rule.Reduction.Demand.RuleReductionDemandAnnotations.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module SG := RulePreparationSymbolicGeneralization.
Require tests.RuleSymbolicInterfaceExamples.
Module SIE := RuleSymbolicInterfaceExamples.
Module SI := RulePreparationSymbolicInterface.


Require Import Rule.Reduction.Lexical.RuleReductionLexicalDependencyGraph
  tests.RuleLexicalSaturation tests.RuleOrdinarySearchBridge.

Require Import Streams Substitution.Substitution
  Pure.Uniform.PureUniformObservations Pure.Search.PureSearchLifting
  Rule.Search.RuleSearchSoundness Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Certificate.RuleReductionCertificateFinite.

Module DGRS := RuleSearch.
Module DGRP := RulePreparation.
Module DGCert := RuleReductionCertificateFinite.
Module DGSched := RuleSearchScheduling.
Module DGSI := RuleSearchInvariants.
Module DGTrace := RuleReductionSyntacticTrace.

Require tests.RuleReductionRankedStructural.
Require Import Unification.Unification Rule.Reduction.Certificate.RuleReductionCertificateConstructors.

Require Import tests.PureSearchUnboundedLifting.
Module DGConstruct := RuleReductionCertificateConstructors.
Module DGLex := RuleLexicalSaturation.

(** * Полные условия не запрещают бесконечную операционную ветвь

    Следующие общие леммы используют точные определения существующего
    инварианта и [matching_well_formed]. Отсутствие [GRule] здесь — только
    свойство рассматриваемого входа, а не ограничение формулировки общей
    полноты. *)

From Stdlib Require Import Bool.

(** Свобода от [GRule] для обеих категорий символических формул. *)
Definition dependency_formula_rule_free (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g => RuleOrdinarySearchBridge.grule_free_goal g
  | Symbolic_clause B d => RuleOrdinarySearchBridge.grule_free_clause d
  end.

(** Непосредственная подформула формулы без [GRule] также свободна от него. *)
Lemma dependency_rule_free_child : forall f child,
  symbolic_child f child -> dependency_formula_rule_free f ->
  dependency_formula_rule_free child.
Proof.
  intros f child Child Free. destruct Child;
    unfold dependency_formula_rule_free, RuleOrdinarySearchBridge.grule_free_goal,
      RuleOrdinarySearchBridge.grule_free_clause in *;
    cbn in *; try discriminate; try assumption;
    apply andb_true_iff in Free; tauto.
Qed.

(** Замыкание задачи без [GRule] не может породить ни одного вызова:
    случай производной требует уже достижимого вызова. *)
Lemma dependency_rule_free_reachable :
  forall B (root : RF.goal B) program,
  RuleOrdinarySearchBridge.grule_free_goal root ->
  RuleOrdinarySearchBridge.grule_free_context program ->
  forall f, symbolic_reachable root program f -> dependency_formula_rule_free f.
Proof.
  intros B root program Root Program f Reach. induction Reach.
  - exact Root.
  - unfold dependency_formula_rule_free, RuleOrdinarySearchBridge.grule_free_clause.
    unfold RuleOrdinarySearchBridge.grule_free_context,
      RuleOrdinarySearchBridge.grule_free_b_context in Program.
    apply forallb_forall with (x := c) in Program; assumption.
  - eapply dependency_rule_free_child; eauto.
  - unfold dependency_formula_rule_free, RuleOrdinarySearchBridge.grule_free_goal
      in IHReach. simpl in IHReach. discriminate.
Qed.

(** Точный универсальный [symbolic_invariant] выполнен для любой такой
    задачи: его предпосылка достижимости вызова невозможна. *)
Theorem dependency_rule_free_symbolic_invariant :
  forall B (root : RF.goal B) program,
  RuleOrdinarySearchBridge.grule_free_goal root ->
  RuleOrdinarySearchBridge.grule_free_context program ->
  symbolic_invariant root program.
Proof.
  intros B root program Root Program C q n a d k ctx env old level Reach.
  pose proof (dependency_rule_free_reachable B root program Root Program _ Reach)
    as Impossible.
  unfold dependency_formula_rule_free, RuleOrdinarySearchBridge.grule_free_goal
    in Impossible. simpl in Impossible. discriminate.
Qed.


(** Если всё активное дерево переводится в чистый поиск, переводится и
    любое его активное поддерево. [RPrepare] и продукт правила перевода
    не имеют. *)
Lemma dependency_translatable_active : forall tree subtree,
  active_subtree tree subtree ->
  forall p, RuleOrdinarySearchBridge.translate_tree tree = Some p ->
  exists q, RuleOrdinarySearchBridge.translate_tree subtree = Some q.
Proof.
  intros tree subtree Active. induction Active; intros p Translation.
  - now exists p.
  - simpl in Translation.
    destruct (RuleOrdinarySearchBridge.translate_tree l) eqn:L; [|discriminate].
    destruct (RuleOrdinarySearchBridge.translate_tree r) eqn:R; [|discriminate].
    eapply IHActive; reflexivity.
  - simpl in Translation.
    destruct (RuleOrdinarySearchBridge.translate_tree l) eqn:L; [|discriminate].
    destruct (RuleOrdinarySearchBridge.translate_tree r) eqn:R; [|discriminate].
    eapply IHActive; reflexivity.
  - simpl in Translation.
    destruct (RuleOrdinarySearchBridge.grule_free_b_context (DGRS.rcont_context k));
      [|discriminate].
    destruct (RuleOrdinarySearchBridge.grule_free_b_goal (DGRS.rcont_goal k));
      [|discriminate].
    destruct (RuleOrdinarySearchBridge.translate_tree l) eqn:L; [|discriminate].
    eapply IHActive; reflexivity.
  - simpl in Translation. discriminate.
Qed.

(** Любое достижимое дерево переводимого чистого фрагмента продолжает
    переводиться: используется доказанная симуляция настоящего шага. *)
Lemma dependency_translatable_reaches : forall tree reached,
  DGRS.tree_reaches tree reached ->
  forall p, RuleOrdinarySearchBridge.translate_tree tree = Some p ->
  exists q, RuleOrdinarySearchBridge.translate_tree reached = Some q.
Proof.
  intros tree reached Reach. induction Reach; intros p Translation.
  - now exists p.
  - destruct (RuleOrdinarySearchBridge.translate_step _ _ _ _ Translation H)
      as [label [next [_ [_ Related]]]].
    destruct next; simpl in Related; [contradiction|].
    eapply IHReach. exact Related.
Qed.

(** Глобальное определение [matching_well_formed] выполнено для любого
    переводимого дерева без ослабления условий: ни один достижимый активный
    узел подготовки не может появиться. *)
Theorem dependency_translatable_matching : forall tree p,
  RuleOrdinarySearchBridge.translate_tree tree = Some p ->
  matching_well_formed tree.
Proof.
  intros tree p Translation reached B ctx env level q n a d k s S
    Reach Active rho Scoped Model Uniform.
  destruct (dependency_translatable_reaches _ _ Reach _ Translation) as [image T].
  destruct (dependency_translatable_active _ _ Active _ T) as [subimage Sub].
  simpl in Sub. discriminate.
Qed.


(** Коиндуктивный сертификат того, что поток не заканчивается и каждая
    наблюдаемая метка не является ответом. *)
CoInductive dependency_never_answers : stream -> Prop :=
| Dependency_never_answers_cons : forall label tail,
    (forall s, label <> DGRS.RAnswer s) ->
    dependency_never_answers tail ->
    dependency_never_answers (Cons label tail).
(** В потоке с таким сертификатом нет ответа на конечной позиции. *)
Lemma dependency_never_answers_no_answer : forall s tr,
  dependency_never_answers tr -> ~ in_stream (DGRS.RAnswer s) tr.
Proof.
  intros s tr Never In.
  remember (DGRS.RAnswer s) as answer eqn:Eq.
  revert Never Eq.
  induction In as [x tail|x head tail Member IH]; intros Never Eq.
  - inversion Never as [label rest NotAnswer Next]; subst.
    exact (NotAnswer s eq_refl).
  - inversion Never as [label rest NotAnswer Next]; subst.
    exact (IH Next eq_refl).
Qed.

(** Поток с коиндуктивным сертификатом не является конечным. *)
Lemma dependency_never_answers_not_finite : forall tr,
  dependency_never_answers tr -> ~ finite tr.
Proof.
  intros tr Never Finite. induction Finite.
  - inversion Never.
  - inversion Never as [label rest NotAnswer Next]; subst. now apply IHFinite.
Qed.

(** * Достижимость контекстов бесконечной цепочки выборов

    Этот пример ограничивает индукцию по всем зависимостям: даже если каждое
    замыкание контекста символически достижимо, возможна бесконечная цепь.
    Он не исключает существования другого, конечного выбора. *)

(** Рекурсивное правило встречается в исходной программе. *)
Lemma dependency_rule_reachable :
  symbolic_reachable choice_atom (choice_context 0)
    (Symbolic_goal Empty_set choice_rule).
Proof.
  eapply Reach_child.
  - eapply Reach_program with (c := choice_recursive). simpl. auto.
  - unfold choice_recursive. simpl. apply Child_clause_body.
Qed.

(** Факт, добавляемый на каждом обходе, достижим уже в пустом контексте.
    Здесь используются именно полный matcher и конкретная производная. *)
Lemma dependency_derived_reachable :
  symbolic_reachable choice_atom (choice_context 0)
    (Symbolic_clause Empty_set (RF.closure_clause choice_derived)).
Proof.
  change (symbolic_reachable choice_atom (choice_context 0)
    (Symbolic_clause Empty_set (RF.DAtom 1 (Cst 0)))).
  rewrite <- (choice_symbolic_derived []).
  eapply Reach_derived with
    (q := RF.GTrue) (n := 0) (a := RF.GTrue)
    (d := RF.DAtom 1 (Cst 0)) (k := choice_continuation)
    (ctx := []) (env := closed_environment) (old := 0) (level := 0)
    (initial := fun x => LVar x) (vs := []) (a' := RF.GTrue)
    (d' := RF.DAtom 1 (Cst 0)) (matching := StoreImpl.empty).
  - exact dependency_rule_reachable.
  - intros c H. inversion H.
  - constructor.
  - intros [].
  - unfold choice_continuation, choice_atom. simpl. tauto.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x H. simpl. reflexivity.
  - exact choice_symbolic_prepare.
Qed.

(** Все вхождения каждого контекста цепочки находятся в исходном
    символическом замыкании, включая повторные копии производной. *)
Lemma dependency_context_reachable : forall n,
  symbolic_context_reachable choice_atom (choice_context 0) (choice_context n).
Proof.
  induction n as [|n IH].
  - intros c H. now apply Reach_program.
  - intros c H. simpl in H. destruct H as [<-|H].
    + exact dependency_derived_reachable.
    + now apply IH.
Qed.

(** Ограничение отношения выборов только парами с достижимыми контекстами. *)
Definition dependency_edge (child parent : choice_node) : Prop :=
  choice_edge child parent /\
  symbolic_context_reachable choice_atom (choice_context 0) (fst child) /\
  symbolic_context_reachable choice_atom (choice_context 0) (fst parent).

(** Три ребра цикла остаются после этого ограничения: число копий
    производной может расти, но новые формулы не требуются. *)
Lemma dependency_edges : forall n,
  dependency_edge (choice_B n) (choice_A n) /\
  dependency_edge (choice_C n) (choice_B n) /\
  dependency_edge (choice_A (S n)) (choice_C n).
Proof.
  intro n. destruct (choice_edge_cycle n) as [AB [BC CA]].
  repeat split.
  - exact AB.
  - apply dependency_context_reachable.
  - apply dependency_context_reachable.
  - exact BC.
  - apply dependency_context_reachable.
  - apply dependency_context_reachable.
  - exact CA.
  - apply dependency_context_reachable.
  - apply dependency_context_reachable.
Qed.

(** Даже это ограниченное отношение не допускает индукции по доступности
    всех рёбер: оно содержит бесконечное повторение трёх доказанных шагов. *)
Theorem dependency_edges_not_well_founded : ~ well_founded dependency_edge.
Proof.
  assert (NoAcc : forall node, Acc dependency_edge node ->
    forall n, node = choice_A n \/ node = choice_B n \/ node = choice_C n ->
      False).
  { intros node Accessible. induction Accessible as [node Prev IH].
    intros n [A|[B|C]]; subst node.
    - destruct (dependency_edges n) as [AB _].
      eapply (IH (choice_B n) AB n). now right; left.
    - destruct (dependency_edges n) as [_ [BC _]].
      eapply (IH (choice_C n) BC n). now right; right.
    - destruct (dependency_edges n) as [_ [_ CA]].
      eapply (IH (choice_A (S n)) CA (S n)). now left. }
  intro WF. eapply (NoAcc (choice_A 0) (WF (choice_A 0)) 0). now left.
Qed.

(** Бесконечная цепь проходит только через достижимые контексты, причём
    локальный контракт правила выполнен для всех контекстов и уровней. *)
Theorem dependency_reachable_cycle :
  (forall n, symbolic_context_reachable choice_atom (choice_context 0)
    (choice_context n)) /\
  (forall ctx (env : environment Empty_set) old level,
    local_symbolic_rule RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0))
      choice_continuation ctx env old level) /\
  ~ well_founded dependency_edge.
Proof.
  split; [exact dependency_context_reachable|].
  split; [exact choice_local_contract|exact dependency_edges_not_well_founded].
Qed.

(** * Минимальный контекст с самозависимостью по замыканиям

    Один конъюнктивный программный объект содержит правило для [P] и факт
    для [Q]. Тело правила запускает реальный [GRule], чей запрос — [Q].
    В конечном чистом выводе сначала выбирается этот объект для [P], а
    затем то же вхождение — для запроса [Q]. При склеивании вершин по
    вхождению замыкания получается петля, хотя дерево вывода конечно.
    Это не контрпример полноте и не неустранимая SCC дерева вхождений. *)

(** Запрос правила. *)
Definition dependency_scc_query : RF.goal Empty_set := RF.GAtom 1 (Cst 0).

(** Правило с настоящим запросом и истинным продолжением. *)
Definition dependency_scc_rule : RF.goal Empty_set :=
  RF.GRule dependency_scc_query 0 dependency_scc_query
    (RF.DAtom 2 (Cst 0)) RF.GTrue.

(** Единственное исходное замыкание содержит два различных конъюнкта. *)
Definition dependency_scc_clause : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAnd
       (RF.DImplies dependency_scc_rule 0 (Cst 0))
       (RF.DAtom 1 (Cst 0));
     RF.closure_env := closed_environment |}.

(** Минимальная по длине непустая программа примера. *)
Definition dependency_scc_program : RF.context := [dependency_scc_clause].

(** Исходный атом, для которого вызывается правило. *)
Definition dependency_scc_root : RF.goal Empty_set := RF.GAtom 0 (Cst 0).

(** Локальный контракт [GRule] выполняется для всех контекстов и уровней,
    включая любые достижимые подконтексты. *)
Lemma dependency_scc_local : forall ctx env old level,
  local_symbolic_rule dependency_scc_query 0 dependency_scc_query
    (RF.DAtom 2 (Cst 0)) RF.GTrue ctx env old level.
Proof.
  intros ctx env old level. unfold local_symbolic_rule.
  intros. cbn zeta. simpl. constructor.
Qed.

(** Полный matcher успешно подготавливает это правило. *)
Lemma dependency_scc_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    dependency_scc_query 0 dependency_scc_query (RF.DAtom 2 (Cst 0)) =
  Some ([], dependency_scc_query, RF.DAtom 2 (Cst 0), StoreImpl.empty).
Proof. reflexivity. Qed.

(** Чистый конечный вывод фиксирует два выбора одного и того же исходного
    вхождения: второй находится именно внутри запроса правила. *)
Lemma dependency_scc_finite_self_dependency :
  let c := RuleTranslationContext.translate_closure dependency_scc_clause in
  dependency_origin_uniform 0 0 [(Some 0, c)] Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_scc_root) [0; 0] /\
  dependency_origin_uniform 0 0 [(Some 0, c)] Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_scc_query) [0].
Proof.
  cbn zeta. split.
  - eapply DOU_atom with (origin := Some 0)
      (c := RuleTranslationContext.translate_closure dependency_scc_clause)
      (u := [0]).
    + simpl. auto.
    + unfold dependency_scc_clause, dependency_scc_rule, dependency_scc_query.
      simpl. apply DOB_and_l. apply DOB_rule; [reflexivity|].
      change (dependency_origin_uniform 0 0
        [(Some 0, RuleTranslationContext.translate_closure dependency_scc_clause)]
        Empty_set closed_environment
        (PF.GAnd (PF.GAtom 1 (Cst 0))
          (PF.GImplies
            (RuleTranslation.law 0 (PF.GAtom 1 (Cst 0)) (PF.DAtom 2 (Cst 0)))
            PF.GTrue)) ([0] ++ [])).
      apply DOU_and.
      * eapply DOU_atom with (origin := Some 0)
          (c := RuleTranslationContext.translate_closure dependency_scc_clause)
          (u := []).
        -- simpl. auto.
        -- unfold dependency_scc_clause. simpl.
           apply DOB_and_r. constructor. reflexivity.
      * apply DOU_implies. constructor.
  - eapply DOU_atom with (origin := Some 0)
      (c := RuleTranslationContext.translate_closure dependency_scc_clause) (u := []).
    + simpl. auto.
    + unfold dependency_scc_clause. simpl.
      apply DOB_and_r. constructor. reflexivity.
Qed.

(** Никакой контекст меньшей длины не может доказать атомарный запрос.
    Следовательно, замена исходного контекста меньшим не устраняет эту
    петлю, сохраняя тот же запрос; другой способ доказательства без
    уменьшения контекста этим фактом не исключается. *)
Lemma dependency_scc_query_minimal : forall bound level reduced,
  length reduced < length dependency_scc_program ->
  ~ uniform bound level (RuleTranslationContext.translate_context reduced)
      Empty_set closed_environment
      (RuleTranslation.translate_goal dependency_scc_query).
Proof.
  intros bound level [|c tail] Short U.
  - apply herbrand_uniform_atomic_back in U.
    destruct U as [c [Member _]]. inversion Member.
  - unfold dependency_scc_program in Short. simpl in Short. lia.
Qed.


(** Пример минимален и в смысле [dependency_pair_minimal], для любого
    предъявленного нормализуемого состояния, любого matching и любой пары
    продолжения и закона. Запрос-константа не зависит от подстановки;
    предпосылки о существовании соответствующей пары выводов здесь нет. *)
Lemma dependency_scc_pair_minimal :
  forall mid (Smid : store_normalizes (store mid)) a' d' vs matching
    k law bound level target,
  dependency_pair_minimal mid Smid closed_environment dependency_scc_query
    a' d' vs matching k law dependency_scc_program bound level target.
Proof.
  intros mid Smid a' d' vs matching k law bound level target
    [|c tail] Subset Query Law Derived.
  - cbn [solution_context RuleTranslationContext.translate_context
      dependency_scc_query RuleTranslation.translate_goal solution_goal] in Query.
    apply herbrand_uniform_atomic_back in Query.
    destruct Query as [chosen [Member _]]. inversion Member.
  - unfold dependency_scc_program. simpl. lia.
Qed.


(** Обнаруженное правило действительно символически достижимо из задачи:
    оно находится в первом конъюнкте исходного замыкания. *)
Lemma dependency_scc_rule_reachable :
  symbolic_reachable dependency_scc_root dependency_scc_program
    (Symbolic_goal Empty_set dependency_scc_rule).
Proof.
  eapply Reach_child.
  - eapply Reach_child.
    + eapply Reach_program with (c := dependency_scc_clause).
      unfold dependency_scc_program. now left.
    + unfold dependency_scc_clause. simpl. apply Child_clause_and_l.
  - unfold dependency_scc_clause. simpl. apply Child_clause_body.
Qed.

(** Оба чистых вывода для локальной пары существуют на единственном
    замыкании при любых подстановках: запрос использует правый конъюнкт,
    продолжение — истина. Поэтому минимальность примера не вакуумна. *)
Lemma dependency_scc_pair_proofs : forall theta target bound level,
  let law := {| PF.closure_binders := Empty_set;
    PF.closure_clause := RuleTranslation.law 0
      (RuleTranslation.translate_goal dependency_scc_query)
      (RuleTranslation.translate_clause (RF.DAtom 2 (Cst 0)));
    PF.closure_env := closed_environment |} in
  uniform bound level
    (solution_context theta
      (RuleTranslationContext.translate_context dependency_scc_program))
    Empty_set (solution_environment theta closed_environment)
    (solution_goal theta (RuleTranslation.translate_goal dependency_scc_query)) /\
  uniform bound level
    (solution_context target
      (law :: RuleTranslationContext.translate_context dependency_scc_program))
    Empty_set (solution_environment target closed_environment)
    (solution_goal target (RuleTranslation.translate_goal (@RF.GTrue Empty_set))).
Proof.
  intros theta target bound level. cbn zeta. split.
  - eapply U_atom with (c := solution_closure theta
      (RuleTranslationContext.translate_closure dependency_scc_clause)).
    + unfold dependency_scc_program, solution_context,
        RuleTranslationContext.translate_context. simpl. now left.
    + unfold dependency_scc_clause, solution_closure,
        RuleTranslationContext.translate_closure. simpl.
      apply UB_and_r. constructor. reflexivity.
  - simpl. constructor.
Qed.


(** Два одинаковых защитных замыкания несут одно и то же имя. *)
Definition dependency_duplicate_guard : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 3 (LVar (0, 0));
     RF.closure_env := closed_environment |}.

(** Запрос, поддержка которого пересекает оба защитных вхождения. *)
Definition dependency_duplicate_query : RF.goal Empty_set :=
  RF.GAtom 0 (LVar (0, 0)).

(** Консервативный проход оставляет оба guard, хотя один можно удалить
    без изменения конкретной символической производной. Пример показывает
    ограничение именно этого правила, а не невозможность другого прохода. *)
Theorem dependency_relevant_mask_duplicate_guard :
  let ctx := [dependency_duplicate_guard; dependency_duplicate_guard] in
  let theta := fun x => LVar x in
  let needed := SG.symbolic_goal_support theta closed_environment
    dependency_duplicate_query in
  let keep := dependency_relevant_mask theta needed [] ctx in
  keep 0 = true /\ keep 1 = true /\
  (forall matching a d vs,
    SG.symbolic_derived theta matching closed_environment dependency_duplicate_query
      a d vs ctx =
    SG.symbolic_derived theta matching closed_environment dependency_duplicate_query
      a d vs [dependency_duplicate_guard]) /\
  length [dependency_duplicate_guard] <
    length (dependency_mask_context keep ctx).
Proof.
  cbn zeta. split; [reflexivity|]. split; [reflexivity|].
  split.
  - intros matching a d vs. apply dependency_derived_support_stable.
    intros x InQuery. unfold dependency_duplicate_query in InQuery.
    cbn [SG.symbolic_goal_support SG.symbolic_term_support
      term_logical_support] in InQuery.
    destruct InQuery as [<-|[]].
    unfold SG.symbolic_context_support, dependency_duplicate_guard.
    cbn [flat_map SG.symbolic_clause_support SG.symbolic_term_support
      term_logical_support]. simpl. tauto.
  - vm_compute. auto.
Qed.

(** Всеобщий факт для запроса с логической переменной. *)
Definition dependency_duplicate_query_fact : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DForall (RF.DAtom 0 (BVar None));
     RF.closure_env := closed_environment |}.

(** Фактическая конечная пара: запрос использует только позицию ноль,
    продолжение истинно, а два неиспользованных guard дублируют поддержку. *)
Definition dependency_duplicate_guard_program : RF.context :=
  [dependency_duplicate_query_fact;
   dependency_duplicate_guard; dependency_duplicate_guard].

(** Дерево запроса действительно выбирает лишь первый программный факт. *)
Lemma dependency_duplicate_guard_query_origin :
  dependency_origin_uniform 1 0
    (dependency_origin_image RuleTranslationContext.translate_closure
      (dependency_number_from 0 dependency_duplicate_guard_program))
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_duplicate_query) [0].
Proof.
  eapply DOU_atom with (origin := Some 0)
    (c := RuleTranslationContext.translate_closure dependency_duplicate_query_fact)
    (u := []).
  - simpl. auto.
  - unfold dependency_duplicate_query_fact,
      RuleTranslationContext.translate_closure. simpl.
    eapply DOB_forall with (witness := LVar (0, 0)).
    + unfold runtime_wf, proof_term, ids_below. simpl.
      split; [intros i [<-|[]]; auto|auto].
    + apply DOB_fact. reflexivity.
Qed.

(** Даже для предъявленного нетривиального вывода запроса консервативный
    проход оставляет оба неиспользованных guard. Один из них может быть
    удалён без изменения производной и без затрагивания выбранного факта.
    Это ограничение прохода, а не опровержение существования оптимального. *)
Theorem dependency_relevant_pass_not_irredundant :
  let ctx := dependency_duplicate_guard_program in
  let theta := fun x => LVar x in
  let needed := SG.symbolic_goal_support theta closed_environment
    dependency_duplicate_query in
  let keep := dependency_relevant_mask theta needed [0] ctx in
  keep 0 = true /\ keep 1 = true /\ keep 2 = true /\
  (forall matching a d vs,
    SG.symbolic_derived theta matching closed_environment dependency_duplicate_query
      a d vs ctx =
    SG.symbolic_derived theta matching closed_environment dependency_duplicate_query
      a d vs [dependency_duplicate_query_fact; dependency_duplicate_guard]) /\
  length [dependency_duplicate_query_fact; dependency_duplicate_guard] <
    length (dependency_mask_context keep ctx).
Proof.
  cbn zeta. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split.
  - intros matching a d vs. apply dependency_derived_support_stable.
    intros x InQuery. unfold dependency_duplicate_query in InQuery.
    cbn [SG.symbolic_goal_support SG.symbolic_term_support
      term_logical_support] in InQuery.
    destruct InQuery as [<-|[]].
    unfold SG.symbolic_context_support, dependency_duplicate_guard_program,
      dependency_duplicate_guard, dependency_duplicate_query_fact.
    cbn [flat_map SG.symbolic_clause_support SG.symbolic_term_support
      term_logical_support]. simpl. tauto.
  - vm_compute. auto.
Qed.


(** Удаление второго guard в этом примере сохраняет то же дерево
    происхождения запроса и его исходный номер [0], без повторного поиска
    чистого доказательства. *)
Lemma dependency_duplicate_guard_same_origin_after_removal :
  dependency_origin_uniform 1 0
    (filter (dependency_origin_kept (fun i => Nat.ltb i 2))
      (dependency_origin_image RuleTranslationContext.translate_closure
        (dependency_number_from 0 dependency_duplicate_guard_program)))
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_duplicate_query) [0].
Proof.
  eapply (proj1 dependency_origin_filter_mutual);
    [exact dependency_duplicate_guard_query_origin|].
  intros i [<-|[]]. reflexivity.
Qed.
(** * Фактическое правило без уменьшения числа выбранных программных формул

    Запрос истинен, исходная программа пуста, продолжение — атом [1(0)].
    Чистый вывод продолжения с законом обязан выбрать единственное
    гипотетическое вхождение закона; после фактического ответа запроса
    вывод продолжения обязан выбрать единственное вхождение производной.
    Поэтому число таких выбранных вхождений равно единице в обоих случаях.
    Это не исключает другую, более тонкую меру и не опровергает полноту. *)

(** Исходное состояние с пустым хранилищем. *)
Definition dependency_rank_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Для пустого хранилища нормализация не требует разрешения связей. *)
Lemma dependency_rank_state_normal :
  store_normalizes (store dependency_rank_state).
Proof.
  intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
Qed.

(** Продолжение фактического правила. *)
Definition dependency_rank_goal : RF.goal Empty_set := RF.GAtom 1 (Cst 0).

(** [GRule] добавляет константный факт для этого продолжения. *)
Definition dependency_rank_rule : RF.goal Empty_set :=
  RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0)) dependency_rank_goal.

(** Конкретный закон чистого перевода. *)
Definition dependency_rank_law : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DImplies PF.GTrue 1 (Cst 0);
     PF.closure_env := closed_environment |}.

(** Конкретная производная фактического ответа запроса. *)
Definition dependency_rank_derived : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DAtom 1 (Cst 0);
     PF.closure_env := closed_environment |}.

(** Закон действительно является переводом исходного правила. *)
Lemma dependency_rank_translation :
  RuleTranslation.translate_goal dependency_rank_rule =
  PF.GAnd PF.GTrue
    (PF.GImplies (PF.closure_clause dependency_rank_law) (PF.GAtom 1 (Cst 0))).
Proof. reflexivity. Qed.

(** Реальная подготовка с полным matcher не отклоняет запрос. *)
Lemma dependency_rank_prepare :
  DGRP.prepare 0 dependency_rank_state dependency_rank_state_normal
    closed_environment RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0)) =
  Some ([], RF.GTrue, RF.DAtom 1 (Cst 0), StoreImpl.empty, dependency_rank_state).
Proof. reflexivity. Qed.

(** Реальный запрос выдаёт указанное исходное состояние в один шаг. *)
Lemma dependency_rank_query_certificate :
  DGCert.finite_certificate
    (DGRS.RLeaf [] closed_environment 0 RF.GTrue dependency_rank_state)
    dependency_rank_state.
Proof.
  eapply DGCert.Cert_leaf_answer. apply DGRS.Step_true.
Qed.

(** Фактическая операция [derive_ctx] даёт именно константный факт. *)
Lemma dependency_rank_actual_derived :
  RulePreparationDerive.derive_ctx dependency_rank_state
    dependency_rank_state_normal closed_environment RF.GTrue RF.GTrue
    (RF.DAtom 1 (Cst 0)) [] StoreImpl.empty [] = RF.DAtom 1 (Cst 0).
Proof.
  rewrite <- SG.symbolic_derived_derive_ctx. reflexivity.
Qed.

(** Сам операционный продукт действительно переходит после этого ответа
    к продолжению с конкретной производной; это не абстрактный выбор
    чистого доказательства. *)
Lemma dependency_rank_actual_resume :
  DGRS.step
    (DGRS.RRuleProduct
      (DGRS.RLeaf [] closed_environment 0 RF.GTrue dependency_rank_state)
      (DGSched.prepared_rule_continuation Empty_set [] closed_environment 0
        RF.GTrue RF.GTrue (RF.DAtom 1 (Cst 0)) [] StoreImpl.empty
        dependency_rank_goal))
    DGRS.RTick
    (DGRS.RRunning (DGRS.RLeaf
      [{| RF.closure_binders := Empty_set;
          RF.closure_clause := RF.DAtom 1 (Cst 0);
          RF.closure_env := closed_environment |}]
      closed_environment 0 dependency_rank_goal dependency_rank_state)).
Proof.
  change (DGRS.step
    (DGRS.RRuleProduct
      (DGRS.RLeaf [] closed_environment 0 RF.GTrue dependency_rank_state)
      (DGSched.prepared_rule_continuation Empty_set [] closed_environment 0
        RF.GTrue RF.GTrue (RF.DAtom 1 (Cst 0)) [] StoreImpl.empty
        dependency_rank_goal))
    DGRS.RTick
    (DGRS.RRunning (DGRS.resume_rule
      (DGSched.prepared_rule_continuation Empty_set [] closed_environment 0
        RF.GTrue RF.GTrue (RF.DAtom 1 (Cst 0)) [] StoreImpl.empty
        dependency_rank_goal) dependency_rank_state dependency_rank_state_normal))).
  eapply DGRS.Step_rule_product_answer_stop. apply DGRS.Step_true.
Qed.

(** Выбранный исходный вывод закона обращается к нему один раз. *)
Lemma dependency_rank_law_one :
  demand_uniform 0 0 [(true, dependency_rank_law)] Empty_set closed_environment
    (PF.GAtom 1 (Cst 0)) 1.
Proof.
  change (demand_uniform 0 0 [(true, dependency_rank_law)] Empty_set
    closed_environment (PF.GAtom 1 (Cst 0)) (demand_cost true + 0)).
  eapply DU_atom with (mark := true) (c := dependency_rank_law); [now left|].
  unfold dependency_rank_law. simpl. apply DB_rule; [reflexivity|constructor].
Qed.

(** Выбранный вывод с фактической производной тоже обращается к ней один раз. *)
Lemma dependency_rank_derived_one :
  demand_uniform 0 0 [(true, dependency_rank_derived)] Empty_set closed_environment
    (PF.GAtom 1 (Cst 0)) 1.
Proof.
  change (demand_uniform 0 0 [(true, dependency_rank_derived)] Empty_set
    closed_environment (PF.GAtom 1 (Cst 0)) (demand_cost true + 0)).
  eapply DU_atom with (mark := true) (c := dependency_rank_derived); [now left|].
  unfold dependency_rank_derived. simpl. constructor. reflexivity.
Qed.

(** Ни один вывод продолжения не имеет нулевой стоимости: без единственного
    программного вхождения атом невозможен. Это относится и к закону,
    и к производной и потому не зависит от выбора другого вывода. *)
Lemma dependency_rank_no_zero : forall c,
  ~ demand_uniform 0 0 [(true, c)] Empty_set closed_environment
      (PF.GAtom 1 (Cst 0)) 0.
Proof.
  intros c D.
  pose proof (derived_zero_demand_elimination 0 0 c [] Empty_set
    closed_environment (PF.GAtom 1 (Cst 0)) D) as U.
  apply herbrand_uniform_atomic_back in U.
  destruct U as [chosen [Member _]]. inversion Member.
Qed.

(** На этом реальном переходе минимальные стоимости до и после равны:
    мера «число выбранных программных вхождений» не убывает строго даже
    для конечных оптимальных выводов и пустой исходной программы. *)
Theorem dependency_actual_rule_no_dependency_count_descent :
  demand_uniform 0 0 [(true, dependency_rank_law)] Empty_set closed_environment
    (PF.GAtom 1 (Cst 0)) 1 /\
  demand_uniform 0 0 [(true, dependency_rank_derived)] Empty_set closed_environment
    (PF.GAtom 1 (Cst 0)) 1 /\
  ~ demand_uniform 0 0 [(true, dependency_rank_law)] Empty_set closed_environment
    (PF.GAtom 1 (Cst 0)) 0 /\
  ~ demand_uniform 0 0 [(true, dependency_rank_derived)] Empty_set closed_environment
    (PF.GAtom 1 (Cst 0)) 0.
Proof.
  repeat split; eauto using dependency_rank_law_one, dependency_rank_derived_one,
    dependency_rank_no_zero.
Qed.


(** Локальный контракт этого фактического правила выполняется для любого
    контекста и на любых границах и уровнях: производная содержит нужный
    константный факт, независимо от решений и support контекста. *)
Lemma dependency_rank_local_all_contexts :
  forall B ctx (env : environment B) old level,
  local_symbolic_rule (@RF.GTrue B) 0 RF.GTrue (RF.DAtom 1 (Cst 0))
    (RF.GAtom 1 (Cst 0)) ctx env old level.
Proof.
  intros B ctx env old level.
  unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepare bound target theta residual
    Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  unfold symbolic_prepare in Prepare. cbn in Prepare.
  inversion Prepare; subst vs a' d' matching.
  cbn zeta.
  unfold SG.symbolic_derived.
  cbn [SG.symbolic_goal_support SG.symbolic_clause_support
    SG.symbolic_term_support SG.symbolic_context_support SG.RD.list_minus].
  cbn [RuleTranslation.translate_clause solution_context solution_closure
    solution_goal solution_term].
  eapply U_atom; [now left|].
  apply UB_fact. reflexivity.
Qed.


(** От исходного листа фактически достижимо продолжение с этим единственным
    производным фактом: вход в правило, полная подготовка и ответ запроса
    предъявлены как три шага операционной семантики. *)
Lemma dependency_rank_root_reaches_continuation :
  DGRS.tree_reaches
    (DGRS.RLeaf [] closed_environment 0 dependency_rank_rule dependency_rank_state)
    (DGRS.RLeaf
      [{| RF.closure_binders := Empty_set;
          RF.closure_clause := RF.DAtom 1 (Cst 0);
          RF.closure_env := closed_environment |}]
      closed_environment 0 dependency_rank_goal dependency_rank_state).
Proof.
  unfold dependency_rank_rule.
  eapply DGRS.Reaches_step; [apply DGRS.Step_rule_enter|].
  eapply DGRS.Reaches_step.
  - eapply DGRS.Step_prepare_success with (S := dependency_rank_state_normal).
    exact dependency_rank_prepare.
  - eapply DGRS.Reaches_step; [exact dependency_rank_actual_resume|].
    constructor.
Qed.

(** Исходный чистый перевод всего правила действительно выводим;
    условие не является вакуумным. *)
Lemma dependency_rank_source_uniform :
  uniform 0 0 [] Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_rank_rule).
Proof.
  rewrite dependency_rank_translation.
  apply U_and; [constructor|]. apply U_implies.
  eapply U_atom with (c := dependency_rank_law); [now left|].
  unfold dependency_rank_law. simpl. apply UB_rule; [reflexivity|constructor].
Qed.

(** Нулевая стоимость невозможна, поэтому единица — нижняя граница
    для любого аннотированного вывода на единственном помеченном вхождении. *)
Lemma dependency_rank_any_count_positive : forall c count,
  demand_uniform 0 0 [(true, c)] Empty_set closed_environment
    (PF.GAtom 1 (Cst 0)) count ->
  1 <= count.
Proof.
  intros c [|count] D.
  - exfalso. eapply dependency_rank_no_zero. exact D.
  - lia.
Qed.


(** * Возрастание лексического компонента на выбранном конечном выводе

    Используется уже построенный пример [dependency_scc_*], а не новый
    цикл возможных вариантов. Единственная исходная программная позиция
    выбирается в предъявленном конечном выводе дважды: для корневого
    атома и для запроса вложенного [GRule]. Фактическая обратная цепочка
    между этими шагами раскрывает тело той же программной формулы. *)

Require tests.RuleReductionRankedStructural.

(** Обратная цепочка в этом конкретном конечном выборе действительно
    активирует тело с [GRule]. В отличие от контрпримера по всем возможным
    ветвям, здесь исходный конечный вывод уже выбирает именно это
    программное вхождение; запасная ветвь не используется. *)
Lemma dependency_selected_origin_backchain_reaches_rule :
  exists tree,
  DGRS.tree_reaches
    (DGRS.RLeaf dependency_scc_program closed_environment 0
      dependency_scc_root dependency_rank_state) tree /\
  active_subtree tree
    (DGRS.RLeaf dependency_scc_program closed_environment 0
      dependency_scc_rule dependency_rank_state).
Proof.
  eexists. split.
  - unfold dependency_scc_root.
    eapply DGRS.Reaches_step.
    + eapply DGRS.Step_atom. reflexivity.
    + eapply DGRS.Reaches_step.
      * unfold dependency_scc_program at 1.
        unfold dependency_scc_clause.
        apply DGRS.Step_select_cons.
      * eapply DGRS.Reaches_step.
        -- apply DGRS.Step_sum_more. apply DGRS.Step_back_and.
        -- eapply DGRS.Reaches_step.
           ++ apply DGRS.Step_sum_stop. apply DGRS.Step_select_nil.
           ++ eapply DGRS.Reaches_step.
              ** apply DGRS.Step_sum_more.
                 eapply DGRS.Step_back_implies_success; [reflexivity|].
                 exact RuleReductionRankedStructural.rank_recursive_unify.
              ** constructor.
  - apply Active_sum_right. constructor.
Qed.

(** Даже на этом единственном выбранном конечном выводе переход по
    обратной цепочке сохраняет множество исходных программных позиций
    и увеличивает число [GRule] в активной цели с нуля до единицы.
    Следовательно, пара «число различных выбранных позиций; число [GRule]
    активной цели» не убывает на каждом шаге этого вывода.

    Множество позиций не выдаётся здесь за общий алгоритм построения SCC:
    оно лишь фиксирует одну позицию, повторно использованную в конкретном
    выводе. Сохранение иной меры SCC или существование другой продуктивной
    ветви данным утверждением не исключается. *)
Theorem dependency_selected_lexical_rank_increases :
  exists tree,
  DGRS.tree_reaches
    (DGRS.RLeaf dependency_scc_program closed_environment 0
      dependency_scc_root dependency_rank_state) tree /\
  active_subtree tree
    (DGRS.RLeaf dependency_scc_program closed_environment 0
      dependency_scc_rule dependency_rank_state) /\
  dependency_origin_uniform 0 0
    [(Some 0, RuleTranslationContext.translate_closure dependency_scc_clause)]
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_scc_root) [0; 0] /\
  length (nodup Nat.eq_dec [0; 0]) = 1 /\
  RuleReductionRankedStructural.goal_rule_count dependency_scc_root = 0 /\
  RuleReductionRankedStructural.goal_rule_count dependency_scc_rule = 1 /\
  ~ dependency_pair_lex_lt
    (length (nodup Nat.eq_dec [0; 0]),
      RuleReductionRankedStructural.goal_rule_count dependency_scc_rule)
    (length (nodup Nat.eq_dec [0; 0]),
      RuleReductionRankedStructural.goal_rule_count dependency_scc_root).
Proof.
  destruct dependency_selected_origin_backchain_reaches_rule as [tree [Reach Active]].
  exists tree. split; [exact Reach|]. split; [exact Active|].
  split; [exact (proj1 dependency_scc_finite_self_dependency)|].
  unfold dependency_scc_root, dependency_scc_rule, dependency_scc_query,
    dependency_pair_lex_lt. simpl. lia.
Qed.


(** Для корневого атома этого контекста переключение чистого вывода не
    устраняет раскрытие тела с [GRule]: правый конъюнкт — факт другого
    предиката, а левый конъюнкт имеет именно это тело. Утверждение
    извлекает тело из любого чистого вывода, не предполагая единственности
    самого доказательства и не используя равенство зависимых пар. *)
Lemma dependency_selected_rule_forced : forall bound level,
  uniform bound level
    (RuleTranslationContext.translate_context dependency_scc_program)
    Empty_set closed_environment (RuleTranslation.translate_goal dependency_scc_root) ->
  uniform bound level
    (RuleTranslationContext.translate_context dependency_scc_program)
    Empty_set closed_environment (RuleTranslation.translate_goal dependency_scc_rule).
Proof.
  intros bound level U.
  apply herbrand_uniform_atomic_back in U.
  destruct U as [chosen [Member Back]].
  unfold dependency_scc_program, RuleTranslationContext.translate_context in Member.
  simpl in Member. destruct Member as [Eq|[]]. subst chosen.
  unfold RuleTranslationContext.translate_closure, dependency_scc_clause in Back.
  simpl in Back.
  pose proof (uniform_back_and_observation _ _ _ _ _ _ _ _ Back) as Choice.
  simpl in Choice. destruct Choice as [Left|Right].
  - pose proof (uniform_back_rule_observation _ _ _ _ _ _ _ _ Left) as Body.
    simpl in Body. exact (proj2 (proj2 Body)).
  - pose proof (uniform_back_fact_observation _ _ _ _ _ _ _ _ Right) as Fact.
    simpl in Fact. destruct Fact as [Impossible _]. discriminate.
Qed.

(** Обязательный шаг с лексическим ростом остаётся даже при разрешении
    выбирать любой конечный чистый вывод корневого атома. Это по-прежнему
    не исключает меру, зависящую от структуры доказательства целиком,
    стека или происхождения операционного сертификата. *)
Theorem dependency_forced_backchain_blocks_goal_count :
  (forall bound level,
    uniform bound level
      (RuleTranslationContext.translate_context dependency_scc_program)
      Empty_set closed_environment
      (RuleTranslation.translate_goal dependency_scc_root) ->
    uniform bound level
      (RuleTranslationContext.translate_context dependency_scc_program)
      Empty_set closed_environment
      (RuleTranslation.translate_goal dependency_scc_rule)) /\
  RuleReductionRankedStructural.goal_rule_count dependency_scc_root <
    RuleReductionRankedStructural.goal_rule_count dependency_scc_rule /\
  ~ dependency_pair_lex_lt
    (1, RuleReductionRankedStructural.goal_rule_count dependency_scc_rule)
    (1, RuleReductionRankedStructural.goal_rule_count dependency_scc_root).
Proof.
  split; [exact dependency_selected_rule_forced|].
  unfold dependency_scc_root, dependency_scc_rule, dependency_scc_query,
    dependency_pair_lex_lt. simpl. lia.
Qed.


(** Из любого вывода корневого атома извлекается и вывод запроса вложенного
    правила: чистый перевод [GRule] требует обе стороны конъюнкции.
    Таким образом, возврат к той же единственной программной позиции
    не устраняется выбором другой ветви продолжения правила. *)
Lemma dependency_selected_query_forced : forall bound level,
  uniform bound level
    (RuleTranslationContext.translate_context dependency_scc_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_scc_root) ->
  uniform bound level
    (RuleTranslationContext.translate_context dependency_scc_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_scc_query).
Proof.
  intros bound level Root.
  pose proof (dependency_selected_rule_forced bound level Root) as Rule.
  unfold dependency_scc_rule in Rule. simpl in Rule.
  pose proof (uniform_and_observation _ _ _ _ _ _ Rule) as Both.
  simpl in Both. exact (proj1 Both).
Qed.
(** * Минимальная высота при обязательной смене ветви

    Расширяем ранее проверенный пример реального полного matcher: справа
    сохраняется короткий, но недоступный после конкретной производной
    экземпляр закона; слева находится произвольно длинная конечная
    тавтология. Локальный контракт выполнен во всех контекстах именно за
    счёт левой ветви. Мы не утверждаем глобальных matching или инварианта
    для всей задачи и не делаем вывода о полноте поиска. *)
(** Продолжение с длинной левой и короткой правой альтернативами. *)
Definition dependency_long_continuation : RF.goal Empty_set :=
  RF.GOr (dependency_truth_spine 7) DGLex.lexical_right.

(** Настоящий [GRule] использует тот же полный matcher, что и ранее
    проверенный пример; изменено только его продолжение. *)
Definition dependency_long_rule : RF.goal Empty_set :=
  RF.GRule DGLex.lexical_query 1 DGLex.lexical_premise
    DGLex.lexical_conclusion dependency_long_continuation.

(** Точный локальный контракт выполняется для каждого контекста,
    границы и уровня, независимо от выбранных допустимых решений:
    доказательство может всегда переключиться на левую альтернативу. *)
Lemma dependency_long_local_all_contexts :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule DGLex.lexical_query 1 DGLex.lexical_premise
    DGLex.lexical_conclusion dependency_long_continuation ctx env old level.
Proof.
  intros ctx env old level. unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepare bound target theta residual
    Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  cbn zeta. unfold dependency_long_continuation. simpl.
  apply U_or_l. repeat (apply U_and; [constructor|]). constructor.
Qed.

(** Подготовка использует фактический полный matcher и тот же конкретный
    результат сопоставления, что и исходный пример. *)
Lemma dependency_long_symbolic_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    DGLex.lexical_query 1 DGLex.lexical_premise DGLex.lexical_conclusion =
  Some ([(0, 0)], DGLex.lexical_open_premise, DGLex.lexical_open_conclusion,
    DGLex.lexical_matching).
Proof. exact DGLex.lexical_inner_prepare. Qed.

(** Точная символическая производная данного полного matcher — [1(0)]. *)
Lemma dependency_long_exact_derived :
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x DGLex.lexical_matching) closed_environment
    DGLex.lexical_query DGLex.lexical_open_premise DGLex.lexical_open_conclusion
    [(0, 0)] DGLex.lexical_program = RF.DAtom 1 (Cst 0).
Proof. exact DGLex.lexical_inner_derived. Qed.
(** С законом короткий исходный вывод выбирает правую альтернативу:
    закон специализируется на [1], а программный факт доказывает посылку. *)
Lemma dependency_long_source_continuation_height :
  bounded_uniform 5 0 0
    (SIE.counterexample_law ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_continuation).
Proof.
  unfold dependency_long_continuation. simpl.
  apply BU_or_r.
  eapply BU_atom with (c := SIE.counterexample_law); [now left|].
  unfold SIE.counterexample_law. simpl.
  eapply BUB_forall with (witness := Cst 1).
  - split; [intros i []|exact I].
  - eapply BUB_rule; [reflexivity|].
    eapply BU_atom with (c := SIE.counterexample_input).
    + simpl. now right; right; left.
    + unfold SIE.counterexample_input. simpl. apply BUB_fact. reflexivity.
Qed.

(** Весь исходный чистый перевод, а не только выбранное продолжение,
    имеет конечный вывод высоты семь. *)
Lemma dependency_long_source_rule_height :
  bounded_uniform 7 0 0
    (RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_rule).
Proof.
  unfold dependency_long_rule. simpl.
  apply BU_and.
  - eapply BU_atom with (c := SIE.counterexample_query_fact).
    + simpl. now left.
    + unfold SIE.counterexample_query_fact. simpl. apply BUB_fact. reflexivity.
  - apply BU_implies. exact dependency_long_source_continuation_height.
Qed.

(** После конкретного push правая альтернатива не выводима вообще, а
    левая требует высоты не меньше семи ещё до применения дизъюнкции.
    Поэтому любой вывод продолжения имеет высоту больше семи. *)
Lemma dependency_long_derived_not_height_seven :
  ~ bounded_uniform 7 0 0
    (SIE.counterexample_derived ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_continuation).
Proof.
  intro U.
  change (bounded_uniform 7 0 0
    (SIE.counterexample_derived ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (PF.GOr (dependency_pure_truth_spine 7) (PF.GAtom 1 (Cst 1)))) in U.
  pose proof (bounded_uniform_or_observation _ _ _ _ _ _ _ U) as Choice.
  simpl in Choice. destruct (Choice 6 eq_refl) as [Left|Right].
  - eapply (dependency_truth_spine_height_lower 7 6); [lia|exact Left].
  - apply SIE.counterexample_derived_insufficient.
    exact ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ Right).
Qed.

(** Тем не менее конечный вывод фактического продолжения существует:
    он переключается на длинную левую ветвь и имеет высоту восемь. *)
Lemma dependency_long_derived_height_eight :
  bounded_uniform 8 0 0
    (SIE.counterexample_derived ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_continuation).
Proof.
  change (bounded_uniform 8 0 0
    (SIE.counterexample_derived ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (PF.GOr (dependency_pure_truth_spine 7) (PF.GAtom 1 (Cst 1)))).
  apply BU_or_l. apply dependency_truth_spine_height.
Qed.

(** Никакой выбор нового доказательства, включая переключение ветви OR,
    не даёт высоты не больше исходного вывода всего [GRule]. Контракт
    при этом выполняется на всех контекстах, а конечный вывод существует.
    Это опровержение одной конкретной оценки высоты, а не лексикографической
    меры по произвольным деревьям происхождения и не контрпример полноте. *)
Theorem dependency_long_no_smaller_continuation :
  (forall ctx (env : environment Empty_set) old level,
    local_symbolic_rule DGLex.lexical_query 1 DGLex.lexical_premise
      DGLex.lexical_conclusion dependency_long_continuation ctx env old level) /\
  bounded_uniform 7 0 0
    (RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_rule) /\
  (forall height, height <= 7 ->
    ~ bounded_uniform height 0 0
      (SIE.counterexample_derived ::
        RuleTranslationContext.translate_context DGLex.lexical_program)
      Empty_set closed_environment
      (RuleTranslation.translate_goal dependency_long_continuation)) /\
  bounded_uniform 8 0 0
    (SIE.counterexample_derived ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_continuation).
Proof.
  split; [exact dependency_long_local_all_contexts|].
  split; [exact dependency_long_source_rule_height|]. split.
  - intros height Le U. apply dependency_long_derived_not_height_seven.
    eapply (proj1 bounded_uniform_height_mono); eauto.
  - exact dependency_long_derived_height_eight.
Qed.


(** После подготовки одной переменной счётчик увеличивается, а хранилище
    остаётся пустым. *)
Definition dependency_long_prepared_state : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Нормальная форма терма в пустом хранилище совпадает с ним. *)
Lemma dependency_long_empty_normal_form :
  forall (S : store_normalizes StoreImpl.empty) t,
  normal_form StoreImpl.empty S t = t.
Proof.
  intros S t. apply normal_iff_normal_form.
  apply unbound_normal_self. intros x H. apply StoreImpl.lookup_empty.
Qed.

(** Нормализация терма формулы в пустом хранилище — тождество. *)
Lemma dependency_long_empty_norm_term :
  forall (S : store_normalizes StoreImpl.empty) B (t : term B),
  DGRP.norm_term StoreImpl.empty S t = t.
Proof.
  intros S B t. induction t as [x|x|b|c|a IHa b IHb]; cbn [DGRP.norm_term].
  - unfold DGRP.norm_var. rewrite dependency_long_empty_normal_form. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** Настоящая [prepare] действительно выделяет свежее имя и возвращает
    тот же полный matcher, который использован при вычислении производной.
    Это вычисление отдельное от существования ответа запроса. *)
Lemma dependency_long_actual_prepare :
  DGRP.prepare 0 dependency_rank_state dependency_rank_state_normal
    closed_environment DGLex.lexical_query 1 DGLex.lexical_premise
    DGLex.lexical_conclusion =
  Some ([(0, 0)], DGLex.lexical_open_premise, DGLex.lexical_open_conclusion,
    DGLex.lexical_matching, dependency_long_prepared_state).
Proof.
  assert (Alloc : DGRP.allocate_fresh 0 1 dependency_rank_state =
    ([(0, 0)], dependency_long_prepared_state)) by reflexivity.
  assert (OpenA : RuleInstantiation.open_telescope_goal (B := Empty_set) (Cst 0)
    [LVar (0, 0)] 1 DGLex.lexical_premise = DGLex.lexical_open_premise)
    by reflexivity.
  assert (OpenD : RuleInstantiation.open_telescope_clause (B := Empty_set) (Cst 0)
    [LVar (0, 0)] 1 DGLex.lexical_conclusion = DGLex.lexical_open_conclusion)
    by reflexivity.
  unfold DGRP.prepare. rewrite Alloc. cbn [map]. rewrite OpenA, OpenD.
  unfold dependency_rank_state, dependency_long_prepared_state,
    DGLex.lexical_query, DGLex.lexical_open_premise,
    DGLex.lexical_open_conclusion, DGLex.lexical_matching in *.
  cbn [store]. unfold DGRP.match_closed_goals.
  cbn [DGRP.close_goal DGRP.subst_binders_goal DGRP.subst_binders_term DGRP.norm_goal].
  rewrite !dependency_long_empty_norm_term.
  unfold RuleMatchingSyntax.match_goal_full.
  cbn [RuleMatchingSyntax.build_gpair
    RuleMatchingSyntax.match_gpair RuleMatchingSyntax.reveal_term
    RuleMatchingSyntax.match_term_full RuleMatchingSyntax.term_to_runtime].
  destruct (Nat.eq_dec 0 0) as [_|N]; [|contradiction].
  cbn [RuleMatchingSyntax.match_gpair RuleMatchingSyntax.reveal_term
    RuleMatchingSyntax.match_term_full RuleMatchingSyntax.term_to_runtime].
  destruct (Nat.eq_dec 0 0) as [_|N]; [|contradiction].
  cbn [RuleMatchingSyntax.match_term_full RuleMatchingSyntax.term_to_runtime].
  rewrite StoreImpl.lookup_empty. reflexivity.
Qed.


(** Пустое хранилище подготовленного состояния также нормализуемо. *)
Lemma dependency_long_prepared_normal :
  store_normalizes (store dependency_long_prepared_state).
Proof.
  intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
Qed.

(** Для конкретного подготовленного состояния реальная [derive_ctx]
    возвращает тот же факт, что и символическое вычисление. Это не
    утверждает, что запрос уже ответил этим состоянием. *)
Lemma dependency_long_actual_derived :
  RulePreparationDerive.derive_ctx dependency_long_prepared_state
    dependency_long_prepared_normal closed_environment DGLex.lexical_query
    DGLex.lexical_open_premise DGLex.lexical_open_conclusion [(0, 0)]
    DGLex.lexical_matching DGLex.lexical_program = RF.DAtom 1 (Cst 0).
Proof.
  rewrite <- SG.symbolic_derived_derive_ctx.
  unfold dependency_long_prepared_state, normal_substitution,
    DGLex.lexical_matching, DGLex.lexical_query, DGLex.lexical_open_premise,
    DGLex.lexical_open_conclusion, DGLex.lexical_program.
  cbv beta zeta delta [SG.symbolic_derived].
  cbn [store filter SG.RD.sigma_subst_clause solution_term].
  repeat rewrite StoreImpl.lookup_set_eq.
  repeat rewrite dependency_long_empty_normal_form.
  vm_compute. reflexivity.
Qed.


(** Невозможность короткой правой ветви не зависит от границы вывода:
    среди трёх фактов только производная имеет предикат [1], но её
    аргумент — [0], а требуется [1]. *)
Lemma dependency_long_right_impossible_all_bounds : forall bound level,
  ~ uniform bound level
    (SIE.counterexample_derived ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment (PF.GAtom 1 (Cst 1)).
Proof.
  intros bound level U.
  apply herbrand_uniform_atomic_back in U.
  destruct U as [c [Member Back]].
  simpl in Member. destruct Member as [Eq|[Eq|[Eq|[]]]]; subst c.
  - pose proof (uniform_back_fact_observation _ _ _ _ _ _ _ _ Back) as Obs.
    simpl in Obs. destruct Obs as [_ Eq]. discriminate.
  - pose proof (uniform_back_fact_observation _ _ _ _ _ _ _ _ Back) as Obs.
    simpl in Obs. destruct Obs as [Eq _]. discriminate.
  - pose proof (uniform_back_fact_observation _ _ _ _ _ _ _ _ Back) as Obs.
    simpl in Obs. destruct Obs as [Eq _]. discriminate.
Qed.

(** Нижняя оценка высоты продолжения сохраняется при фактической
    увеличенной границе [1] и вообще при любой границе и уровне. *)
Lemma dependency_long_derived_height_gap_all_bounds : forall bound level height,
  height <= 7 ->
  ~ bounded_uniform height bound level
    (SIE.counterexample_derived ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_continuation).
Proof.
  intros bound level height Le U.
  assert (Raised : bounded_uniform 7 bound level
    (SIE.counterexample_derived ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (PF.GOr (dependency_pure_truth_spine 7) (PF.GAtom 1 (Cst 1)))).
  { eapply (proj1 bounded_uniform_height_mono); [|exact Le].
    exact U. }
  pose proof (bounded_uniform_or_observation _ _ _ _ _ _ _ Raised) as Choice.
  simpl in Choice. destruct (Choice 6 eq_refl) as [Left|Right].
  - eapply (dependency_truth_spine_height_lower 7 6); [lia|exact Left].
  - apply (dependency_long_right_impossible_all_bounds bound level).
    exact ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ Right).
Qed.


(** Равные константы унифицируются и после фактической аллокации. *)
Lemma dependency_long_prepared_unify :
  unify [(Cst 0, Cst 0)] dependency_long_prepared_state
    (Some dependency_long_prepared_state).
Proof.
  apply (proj2 (unify_iff_unify_work _ _ _ dependency_long_prepared_normal)).
  eapply Unify_walk.
  - apply Walk_constant.
  - apply Walk_constant.
  - apply Unify_equal. apply Unify_done.
Qed.

(** Запрос корректен в исходной программе при увеличенной границе. *)
Lemma dependency_long_query_leaf_wf :
  DGRS.leaf_wf DGLex.lexical_program closed_environment 0 DGLex.lexical_query
    dependency_long_prepared_state.
Proof.
  unfold DGRS.leaf_wf. split.
  - unfold DGRS.state_wf. split.
    + unfold fresh_state, store_below, dependency_long_prepared_state. simpl.
      intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
    + split; [apply dependency_long_prepared_normal|].
      unfold scoped_store, dependency_long_prepared_state. simpl.
      intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
  - split.
    + unfold DGLex.lexical_program, RF.context_wf.
      constructor; [simpl; split; [intros []|exact I]|].
      constructor; [simpl; split; [intros []|exact I]|].
      constructor.
    + split; [intros []|]. simpl. exact I.
Qed.

(** Фактический запрос после успешной подготовки имеет конечный сертификат
    ответа именно [dependency_long_prepared_state]; нужный программный
    факт выбирается реальным планировщиком. *)
Lemma dependency_long_query_certificate :
  DGCert.finite_certificate
    (DGRS.RLeaf DGLex.lexical_program closed_environment 0 DGLex.lexical_query
      dependency_long_prepared_state)
    dependency_long_prepared_state.
Proof.
  eapply DGConstruct.certificate_atom_member with
    (c := {| RF.closure_binders := Empty_set;
             RF.closure_clause := RF.DAtom 0 (Cst 0);
             RF.closure_env := closed_environment |}).
  - exact dependency_long_query_leaf_wf.
  - unfold DGLex.lexical_program. simpl. now left.
  - eapply DGCert.Cert_back_answer.
    eapply DGRS.Step_back_atom_success; [reflexivity|].
    exact dependency_long_prepared_unify.
Qed.


(** Фактический ответ запроса представляет тождественную подстановку на
    всей границе подготовленного состояния и на всех уровнях. *)
Lemma dependency_long_query_represents_identity :
  represents_below (next_id dependency_long_prepared_state)
    (fun x => LVar x) dependency_long_prepared_state.
Proof.
  apply model_represents_itself; [apply scoped_identity|].
  intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
Qed.

(** Операционное замыкание продолжения содержит фактическую производную,
    вычисленную по предъявленному ответу запроса. *)
Definition dependency_long_actual_context : RF.context :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RulePreparationDerive.derive_ctx
       dependency_long_prepared_state dependency_long_prepared_normal
       closed_environment DGLex.lexical_query DGLex.lexical_open_premise
       DGLex.lexical_open_conclusion [(0, 0)] DGLex.lexical_matching
       DGLex.lexical_program;
     RF.closure_env := closed_environment |} :: DGLex.lexical_program.

(** Его чистый перевод содержит именно ранее исследованный факт [1(0)]. *)
Lemma dependency_long_actual_context_translation :
  RuleTranslationContext.translate_context dependency_long_actual_context =
  SIE.counterexample_derived ::
    RuleTranslationContext.translate_context DGLex.lexical_program.
Proof.
  unfold dependency_long_actual_context.
  rewrite dependency_long_actual_derived. reflexivity.
Qed.

(** Уточнённый контрпример простой оценке поддерева: реальная [prepare],
    сертификат и представляющий ответ запроса, точная [derive_ctx], полный
    локальный контракт для каждого контекста и конечные чистые выводы
    предъявлены вместе. Никакая высота продолжения не укладывается в семь,
    хотя исходное целое правило уже имеет вывод высоты семь.

    Теорема не утверждает глобального [symbolic_invariant] или
    [matching_well_formed] для всей задачи и не исключает меры,
    учитывающей происхождение либо смену представления доказательства. *)
Theorem dependency_long_actual_answer_no_height_descent :
  DGRP.prepare 0 dependency_rank_state dependency_rank_state_normal
    closed_environment DGLex.lexical_query 1 DGLex.lexical_premise
    DGLex.lexical_conclusion =
  Some ([(0, 0)], DGLex.lexical_open_premise, DGLex.lexical_open_conclusion,
    DGLex.lexical_matching, dependency_long_prepared_state) /\
  DGCert.finite_certificate
    (DGRS.RLeaf DGLex.lexical_program closed_environment 0 DGLex.lexical_query
      dependency_long_prepared_state) dependency_long_prepared_state /\
  represents_below (next_id dependency_long_prepared_state)
    (fun x => LVar x) dependency_long_prepared_state /\
  (forall ctx (env : environment Empty_set) old level,
    local_symbolic_rule DGLex.lexical_query 1 DGLex.lexical_premise
      DGLex.lexical_conclusion dependency_long_continuation ctx env old level) /\
  bounded_uniform 7 0 0
    (RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment (RuleTranslation.translate_goal dependency_long_rule) /\
  (forall height, height <= 7 ->
    ~ bounded_uniform height 1 0
      (RuleTranslationContext.translate_context dependency_long_actual_context)
      Empty_set closed_environment
      (RuleTranslation.translate_goal dependency_long_continuation)) /\
  bounded_uniform 8 1 0
    (RuleTranslationContext.translate_context dependency_long_actual_context)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_continuation).
Proof.
  split; [exact dependency_long_actual_prepare|].
  split; [exact dependency_long_query_certificate|].
  split; [exact dependency_long_query_represents_identity|].
  split; [exact dependency_long_local_all_contexts|].
  split; [exact dependency_long_source_rule_height|]. split.
  - intros height Bound. rewrite dependency_long_actual_context_translation.
    now apply dependency_long_derived_height_gap_all_bounds.
  - rewrite dependency_long_actual_context_translation.
    eapply (proj1 bounded_uniform_bound_mutual).
    + exact dependency_long_derived_height_eight.
    + lia.
Qed.


(** Любой исходный вывод продолжения высоты не более семи обязан выбрать
    правую ветвь: левая цепочка уже сама требует высоты семь и не
    помещается под внешнюю дизъюнкцию. *)
Lemma dependency_long_short_source_forces_right : forall height,
  height <= 7 ->
  bounded_uniform height 0 0
    (SIE.counterexample_law ::
      RuleTranslationContext.translate_context DGLex.lexical_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_continuation) ->
  exists branch_height, branch_height < height /\
    bounded_uniform branch_height 0 0
      (SIE.counterexample_law ::
        RuleTranslationContext.translate_context DGLex.lexical_program)
      Empty_set closed_environment (PF.GAtom 1 (Cst 1)).
Proof.
  intros [|height] Bound U.
  - exfalso. exact (bounded_uniform_zero_observation _ _ _ _ _ _ _ U eq_refl).
  - change (bounded_uniform (S height) 0 0
      (SIE.counterexample_law ::
        RuleTranslationContext.translate_context DGLex.lexical_program)
      Empty_set closed_environment
      (PF.GOr (dependency_pure_truth_spine 7) (PF.GAtom 1 (Cst 1)))) in U.
    pose proof (bounded_uniform_or_observation _ _ _ _ _ _ _ U) as Choice.
    simpl in Choice. destruct (Choice height eq_refl) as [Left|Right].
    + exfalso. eapply (dependency_truth_spine_height_lower 7 height);
        [lia|exact Left].
    + exists height. split; [lia|exact Right].
Qed.

(** Любой чистый вывод после фактического ответа, независимо от его
    высоты, напротив, вынужден выбрать левую ветвь. Это не утверждение о
    том, что короткий исходный вывод обязательно избирает поиск. *)
Lemma dependency_long_actual_continuation_forces_left : forall bound level,
  uniform bound level
    (RuleTranslationContext.translate_context dependency_long_actual_context)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_long_continuation) ->
  uniform bound level
    (RuleTranslationContext.translate_context dependency_long_actual_context)
    Empty_set closed_environment (dependency_pure_truth_spine 7).
Proof.
  intros bound level U.
  change (uniform bound level
    (RuleTranslationContext.translate_context dependency_long_actual_context)
    Empty_set closed_environment
    (PF.GOr (dependency_pure_truth_spine 7) (PF.GAtom 1 (Cst 1)))) in U.
  pose proof (uniform_or_observation _ _ _ _ _ _ U) as Choice.
  change (uniform bound level
      (RuleTranslationContext.translate_context dependency_long_actual_context)
      Empty_set closed_environment (dependency_pure_truth_spine 7) \/
    uniform bound level
      (RuleTranslationContext.translate_context dependency_long_actual_context)
      Empty_set closed_environment (PF.GAtom 1 (Cst 1))) in Choice.
  destruct Choice as [Left|Right]; [exact Left|].
  rewrite dependency_long_actual_context_translation in Right.
  exfalso. eapply dependency_long_right_impossible_all_bounds. exact Right.
Qed.
(** Программа с одним рекурсивным правилом [P(0) :- P(0)]. *)
Definition dependency_infinite_clause : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DImplies (RF.GAtom 0 (Cst 0)) 0 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Контекст бесконечной ветви. *)
Definition dependency_infinite_program : RF.context := [dependency_infinite_clause].

(** Атом бесконечной ветви. *)
Definition dependency_infinite_atom : RF.goal Empty_set := RF.GAtom 0 (Cst 0).

(** Исходная задача имеет и немедленно успешную альтернативу. *)
Definition dependency_infinite_root : RF.goal Empty_set :=
  RF.GOr RF.GTrue dependency_infinite_atom.

(** Единственное начальное состояние имеет пустое хранилище и счётчик. *)
Definition dependency_infinite_tree : DGRS.search_tree :=
  DGRS.RLeaf dependency_infinite_program closed_environment 0
    dependency_infinite_atom dependency_rank_state.

(** Вычислимый бесконечный поток: после трёх тактов регистрируется
    безуспешный пустой остаток выбора, затем цикл повторяется. *)
CoFixpoint dependency_infinite_ticks : stream :=
  Cons DGRS.RTick (Cons DGRS.RTick (Cons DGRS.RTick
    (Cons DGRS.RDeadEnd dependency_infinite_ticks))).

(** Повторяющаяся ветвь совершает четыре настоящих шага и возвращается
    к тому же листу. Справедливый выбор единственного правила и унификация
    не подменяются произвольным абстрактным ребром. *)
CoFixpoint dependency_infinite_execution :
  DGRS.executes (DGRS.RRunning dependency_infinite_tree) dependency_infinite_ticks.
Proof.
  rewrite (helper_eq dependency_infinite_ticks). cbn [helper].
  unfold dependency_infinite_tree at 1, dependency_infinite_atom.
  eapply DGRS.Executes_step; [eapply DGRS.Step_atom; reflexivity|].
  eapply DGRS.Executes_step.
  - unfold dependency_infinite_program at 1, dependency_infinite_clause.
    apply DGRS.Step_select_cons.
  - eapply DGRS.Executes_step.
    + apply DGRS.Step_sum_more.
      unfold dependency_infinite_clause. simpl.
      eapply DGRS.Step_back_implies_success; [reflexivity|].
      exact RuleReductionRankedStructural.rank_recursive_unify.
    + eapply DGRS.Executes_step.
      * apply DGRS.Step_sum_stop. apply DGRS.Step_select_nil.
      * fold dependency_infinite_ticks. exact dependency_infinite_execution.
Qed.

(** Вся задача сначала выдаёт ответ по левой ветви, после чего фактически
    продолжает бесконечное исполнение правой ветви. Это не контрпример
    существованию ответа или конечного сертификата для исходной задачи. *)
Lemma dependency_infinite_root_execution :
  DGRS.executes
    (DGRS.RRunning (DGRS.RLeaf dependency_infinite_program closed_environment 0
      dependency_infinite_root dependency_rank_state))
    (Cons DGRS.RTick (Cons (DGRS.RAnswer dependency_rank_state)
      dependency_infinite_ticks)).
Proof.
  unfold dependency_infinite_root.
  eapply DGRS.Executes_step; [apply DGRS.Step_or|].
  eapply DGRS.Executes_step.
  - apply DGRS.Step_sum_stop. apply DGRS.Step_true.
  - exact dependency_infinite_execution.
Qed.

(** Лист исходной задачи структурно корректен. *)
Lemma dependency_infinite_root_wf :
  DGRS.leaf_wf dependency_infinite_program closed_environment 0
    dependency_infinite_root dependency_rank_state.
Proof.
  unfold DGRS.leaf_wf. split.
  - unfold DGRS.state_wf. split.
    + unfold fresh_state, store_below, dependency_rank_state. simpl.
      intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
    + split; [apply dependency_rank_state_normal|].
      unfold scoped_store, dependency_rank_state. simpl.
      intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
  - split.
    + unfold dependency_infinite_program, RF.context_wf.
      constructor; [|constructor].
      unfold dependency_infinite_clause. simpl. split; [intros []|].
      change (True /\ True). tauto.
    + split; [intros []|]. unfold dependency_infinite_root,
        dependency_infinite_atom. simpl. tauto.
Qed.

(** Точный исходный инвариант выполнен для этой задачи. *)
Lemma dependency_infinite_symbolic_invariant :
  symbolic_invariant dependency_infinite_root dependency_infinite_program.
Proof.
  apply dependency_rule_free_symbolic_invariant; reflexivity.
Qed.

(** Глобальный [matching_well_formed] выполнен без изменения определения. *)
Lemma dependency_infinite_matching :
  matching_well_formed
    (DGRS.RLeaf dependency_infinite_program closed_environment 0
      dependency_infinite_root dependency_rank_state).
Proof.
  eapply dependency_translatable_matching. reflexivity.
Qed.

(** Чистый перевод задачи имеет разрешение в тождественной scoped-модели. *)
Lemma dependency_infinite_source_uniform :
  uniform 0 0
    (solution_context (fun x => LVar x)
      (RuleTranslationContext.translate_context dependency_infinite_program))
    Empty_set (solution_environment (fun x => LVar x) closed_environment)
    (solution_goal (fun x => LVar x)
      (RuleTranslation.translate_goal dependency_infinite_root)).
Proof. unfold dependency_infinite_root. simpl. apply U_or_l. constructor. Qed.
(** Явный периодический хвост действительно состоит только из тактов
    и безуспешных завершений отдельных ветвей. *)
CoFixpoint dependency_infinite_ticks_never_answers :
  dependency_never_answers dependency_infinite_ticks.
Proof.
  rewrite (helper_eq dependency_infinite_ticks). cbn [helper].
  constructor; [intros s Eq; discriminate|].
  constructor; [intros s Eq; discriminate|].
  constructor; [intros s Eq; discriminate|].
  constructor; [intros s Eq; discriminate|].
  fold dependency_infinite_ticks. exact dependency_infinite_ticks_never_answers.
Qed.
(** Исходная чистая цель имеет также ограниченный вывод высоты один:
    немедленно выбирается истинная левая ветвь. *)
Lemma dependency_infinite_source_bounded :
  bounded_uniform 1 (next_id dependency_rank_state) 0
    (solution_context (fun x => LVar x)
      (RuleTranslationContext.translate_context dependency_infinite_program))
    Empty_set (solution_environment (fun x => LVar x) closed_environment)
    (solution_goal (fun x => LVar x)
      (RuleTranslation.translate_goal dependency_infinite_root)).
Proof. unfold dependency_infinite_root. simpl. apply BU_or_l. constructor. Qed.

(** Все обычные предпосылки выполнены одновременно, но после первого
    ответа реальное справедливое исполнение продолжает бесконечный хвост
    без дополнительных ответов. Это строго слабее утверждения о том,
    что у исходной задачи нет продуктивной ветви: она здесь как раз есть. *)
Theorem dependency_full_hypotheses_allow_infinite_branch :
  symbolic_invariant dependency_infinite_root dependency_infinite_program /\
  DGRS.leaf_wf dependency_infinite_program closed_environment 0
    dependency_infinite_root dependency_rank_state /\
  matching_well_formed
    (DGRS.RLeaf dependency_infinite_program closed_environment 0
      dependency_infinite_root dependency_rank_state) /\
  scoped_instance (fun x => LVar x) /\
  store_model (fun x => LVar x) (store dependency_rank_state) /\
  uniform (next_id dependency_rank_state) 0
    (solution_context (fun x => LVar x)
      (RuleTranslationContext.translate_context dependency_infinite_program))
    Empty_set (solution_environment (fun x => LVar x) closed_environment)
    (solution_goal (fun x => LVar x)
      (RuleTranslation.translate_goal dependency_infinite_root)) /\
  bounded_uniform 1 (next_id dependency_rank_state) 0
    (solution_context (fun x => LVar x)
      (RuleTranslationContext.translate_context dependency_infinite_program))
    Empty_set (solution_environment (fun x => LVar x) closed_environment)
    (solution_goal (fun x => LVar x)
      (RuleTranslation.translate_goal dependency_infinite_root)) /\
  DGRS.executes
    (DGRS.RRunning (DGRS.RLeaf dependency_infinite_program closed_environment 0
      dependency_infinite_root dependency_rank_state))
    (Cons DGRS.RTick (Cons (DGRS.RAnswer dependency_rank_state)
      dependency_infinite_ticks)) /\
  (forall s, ~ in_stream (DGRS.RAnswer s) dependency_infinite_ticks) /\
  ~ finite dependency_infinite_ticks.
Proof.
  split; [exact dependency_infinite_symbolic_invariant|].
  split; [exact dependency_infinite_root_wf|].
  split; [exact dependency_infinite_matching|].
  split; [apply scoped_identity|].
  split.
  - intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup. discriminate.
  - split; [exact dependency_infinite_source_uniform|].
    split; [exact dependency_infinite_source_bounded|].
    split; [exact dependency_infinite_root_execution|]. split.
    + intro s. apply dependency_never_answers_no_answer.
      exact dependency_infinite_ticks_never_answers.
    + apply dependency_never_answers_not_finite.
      exact dependency_infinite_ticks_never_answers.
Qed.


(** Для той же задачи независимо существует конечный сертификат ответа:
    он выбирает левую ветвь дизъюнкции и не требует ответа рекурсивной. *)
Lemma dependency_infinite_root_certificate :
  DGCert.finite_certificate
    (DGRS.RLeaf dependency_infinite_program closed_environment 0
      dependency_infinite_root dependency_rank_state)
    dependency_rank_state.
Proof.
  unfold dependency_infinite_root.
  apply DGConstruct.certificate_or_left.
  - exact dependency_infinite_root_wf.
  - eapply DGCert.Cert_leaf_answer. apply DGRS.Step_true.
Qed.

(** Конечный сертификат и бесконечная безответная остаточная ветвь
    сосуществуют у одного и того же исходного дерева. Следовательно,
    требование завершения всех ветвей не является необходимым условием
    извлечения продуктивного сертификата. *)
Theorem dependency_certificate_and_infinite_tail :
  DGCert.finite_certificate
    (DGRS.RLeaf dependency_infinite_program closed_environment 0
      dependency_infinite_root dependency_rank_state)
    dependency_rank_state /\
  DGRS.executes
    (DGRS.RRunning (DGRS.RLeaf dependency_infinite_program closed_environment 0
      dependency_infinite_root dependency_rank_state))
    (Cons DGRS.RTick (Cons (DGRS.RAnswer dependency_rank_state)
      dependency_infinite_ticks)) /\
  (forall s, ~ in_stream (DGRS.RAnswer s) dependency_infinite_ticks) /\
  ~ finite dependency_infinite_ticks.
Proof.
  split; [exact dependency_infinite_root_certificate|].
  split; [exact dependency_infinite_root_execution|]. split.
  - intro s. apply dependency_never_answers_no_answer.
    exact dependency_infinite_ticks_never_answers.
  - apply dependency_never_answers_not_finite.
    exact dependency_infinite_ticks_never_answers.
Qed.


(** * Конечная поддержка не гарантирует строгого уменьшения

    В этом примере запрос настоящего [GRule] — атом с единственным фактом
    в программе. Продолжение истинно, поэтому локальный контракт выполнен
    для любого контекста; это не пример неустранимой SCC. *)

(** Запрос с константным аргументом. *)
Definition dependency_min_query : RF.goal Empty_set :=
  RF.GAtom 0 (Cst 0).

(** Единственное программное замыкание запроса. *)
Definition dependency_min_fact : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 0 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Исходная программа содержит ровно одно вхождение. *)
Definition dependency_min_program : RF.context := [dependency_min_fact].

(** Полная конструкция [GRule] с запросом и истинным продолжением. *)
Definition dependency_min_rule : RF.goal Empty_set :=
  RF.GRule dependency_min_query 0 dependency_min_query
    (RF.DAtom 1 (Cst 0)) RF.GTrue.

(** Контракт выполняется для всех контекстов и всех уровней, без какой-либо
    гипотезы о продуктивности или выборе ответа. *)
Lemma dependency_min_local : forall ctx env old level,
  local_symbolic_rule dependency_min_query 0 dependency_min_query
    (RF.DAtom 1 (Cst 0)) RF.GTrue ctx env old level.
Proof.
  intros ctx env old level. unfold local_symbolic_rule.
  intros. cbn zeta. simpl. constructor.
Qed.

(** Полный matcher действительно принимает этот запрос. *)
Lemma dependency_min_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    dependency_min_query 0 dependency_min_query (RF.DAtom 1 (Cst 0)) =
  Some ([], dependency_min_query, RF.DAtom 1 (Cst 0), StoreImpl.empty).
Proof. reflexivity. Qed.

(** Запрос имеет конечный чистый вывод на единственном факте. *)
Lemma dependency_min_query_proof :
  uniform 0 0 (RuleTranslationContext.translate_context dependency_min_program)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_min_query).
Proof.
  eapply U_atom with
    (c := RuleTranslationContext.translate_closure dependency_min_fact).
  - now left.
  - simpl. constructor. reflexivity.
Qed.

(** Ни один контекст строго меньшей длины не сохраняет этот вывод запроса.
    Значит, одна только конечность поддержки и локальный контракт не дают
    строгого уменьшения числа исходных замыканий. *)
Theorem dependency_min_no_strict_context :
  forall ctx,
  length ctx < length dependency_min_program ->
  ~ uniform 0 0 (RuleTranslationContext.translate_context ctx)
    Empty_set closed_environment
    (RuleTranslation.translate_goal dependency_min_query).
Proof.
  intros [|c ctx] Short U.
  - apply herbrand_uniform_atomic_back in U.
    destruct U as [c [Member _]]. inversion Member.
  - unfold dependency_min_program in Short. simpl in Short. lia.
Qed.

(** Два одинаковых программных замыкания допускают два разных
    позиционных вывода одного атома. Каждый из них отмечает другое
    вхождение как неиспользованное; равенство формул их не склеивает. *)
Lemma dependency_duplicate_positions_example :
  let c := RuleTranslationContext.translate_closure dependency_min_fact in
  let origins := [(Some 0, c); (Some 1, c)] in
  dependency_origin_uniform 0 0 origins Empty_set closed_environment
    (PF.GAtom 0 (Cst 0)) [0] /\
  dependency_origin_uniform 0 0 origins Empty_set closed_environment
    (PF.GAtom 0 (Cst 0)) [1] /\
  dependency_unused_mark [0] 1 = true /\
  dependency_unused_mark [1] 0 = true.
Proof.
  cbn zeta. repeat split.
  - eapply DOU_atom with (origin := Some 0)
      (c := RuleTranslationContext.translate_closure dependency_min_fact) (u := []).
    + simpl. auto.
    + simpl. constructor. reflexivity.
  - eapply DOU_atom with (origin := Some 1)
      (c := RuleTranslationContext.translate_closure dependency_min_fact) (u := []).
    + simpl. auto.
    + simpl. constructor. reflexivity.
Qed.
