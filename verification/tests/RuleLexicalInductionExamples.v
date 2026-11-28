From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformStructural
  Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Demand.RuleReductionDemandAnnotations
  Rule.Reduction.Lexical.RuleReductionLexicalDependencyGraph
  tests.RuleContextProgress.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.
Module RSound := RuleTranslationContext.
Module CP := RuleContextProgress.
Module DG := RuleReductionLexicalDependencyGraph.
Module RD := RulePreparationDerive.


Require Import Rule.Reduction.Lexical.RuleReductionLexicalInduction.
Require Import Rule.Preparation.RulePreparationSymbolic.

(** * Проверка support guard сильным локальным контрактом

    Наличие охраны поддержки нельзя само по себе считать препятствием для
    индукции: универсальный контракт проверяет также исходный контекст с
    охраной. Ниже для фактического полного matcher показано, что один
    естественный кандидат циклического препятствия им отвергается.
    Никакой вывод о полноте или существовании лексической LFP не делается. *)

(** Продолжение требует константный экземпляр заключения. *)
Definition guard_continuation : RF.goal Empty_set :=
  RF.GAtom 1 (Cst 0).

(** Закон при обычном чистом переводе доступен в продолжении. *)
Definition guard_law : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := RT.law 1 (RT.translate_goal CP.progress_premise)
       (RT.translate_clause CP.progress_conclusion);
     PF.closure_env := closed_environment |}.

(** В расширенном контексте запрос выводится без использования guard:
    исходная программа содержит всеобщий факт предиката [0]. *)
Lemma guard_extended_query :
  uniform 1 0
    (solution_context (fun x => LVar x)
      (RSound.translate_context (CP.progress_support :: CP.progress_program)))
    Empty_set (solution_environment (fun x => LVar x) closed_environment)
    (solution_goal (fun x => LVar x) (RT.translate_goal CP.progress_query)).
Proof.
  eapply U_atom.
  - simpl. right. left. reflexivity.
  - simpl. eapply UB_forall with (witness := LVar (0, 0)).
    + unfold runtime_wf, proof_term, ids_below. simpl.
      split; [intros i [<-|[]]; auto|auto].
    + apply UB_fact. reflexivity.
Qed.

(** Исходный закон позволяет получить константный экземпляр, используя тот
    же всеобщий программный факт. Охрана поддержки не участвует в выводе. *)
Lemma guard_extended_law_continuation :
  uniform 1 0
    (solution_context (fun x => LVar x)
      (guard_law :: RSound.translate_context
        (CP.progress_support :: CP.progress_program)))
    Empty_set (solution_environment (fun x => LVar x) closed_environment)
    (solution_goal (fun x => LVar x) (RT.translate_goal guard_continuation)).
Proof.
  eapply U_atom.
  - simpl. left. reflexivity.
  - simpl. eapply UB_forall with (witness := Cst 0).
    + split; [intros i []|exact I].
    + eapply UB_rule; [reflexivity|].
      eapply U_atom.
      * simpl. right. right. left. reflexivity.
      * simpl. eapply UB_forall with (witness := Cst 0).
        -- split; [intros i []|exact I].
        -- apply UB_fact. reflexivity.
Qed.

(** Точный вывод после замены закона невозможен и при тождественных
    исходном, запросном и остаточном решениях. *)
Lemma guard_extended_derived_impossible :
  ~ uniform 1 0
    (solution_context (fun x => LVar x)
      ({| PF.closure_binders := Empty_set;
          PF.closure_clause := RT.translate_clause
            (SG.symbolic_derived (fun x => LVar x)
              (fun x => StoreImpl.lookup x CP.progress_matching)
              closed_environment CP.progress_query CP.progress_open_premise
              CP.progress_open_conclusion [(1, 0)]
              (CP.progress_support :: CP.progress_program));
          PF.closure_env := closed_environment |} ::
       solution_context (fun x => LVar x)
         (RSound.translate_context (CP.progress_support :: CP.progress_program))))
    Empty_set
    (solution_environment (fun x => LVar x)
      (solution_environment (fun x => LVar x) closed_environment))
    (solution_goal (fun x => LVar x)
      (solution_goal (fun x => LVar x) (RT.translate_goal guard_continuation))).
Proof.
  rewrite CP.progress_derived_after.
  intro U.
  apply herbrand_uniform_atomic_back in U.
  destruct U as [c [InC Back]].
  simpl in InC.
  destruct InC as [E|[E|[E|[]]]]; subst c; simpl in Back.
  - apply CP.progress_back_atom_observation in Back.
    simpl in Back. destruct Back as [_ E]. discriminate.
  - apply CP.progress_back_head in Back. simpl in Back. intuition discriminate.
  - apply CP.progress_back_head in Back. simpl in Back. intuition discriminate.
Qed.

(** Поэтому обязательство универсального инварианта на этом контексте
    не выполнено: оно запрещает считать указанную последовательность
    полностью допустимым контрпримером к предполагаемой полноте. *)
Theorem support_guard_rejected_by_exact_contract :
  ~ local_symbolic_rule CP.progress_query 1 CP.progress_premise
      CP.progress_conclusion guard_continuation
      (CP.progress_support :: CP.progress_program) closed_environment 1 0.
Proof.
  intro Local.
  apply guard_extended_derived_impossible.
  eapply (Local (fun x => LVar x) [(1, 0)] CP.progress_open_premise
    CP.progress_open_conclusion CP.progress_matching).
  - apply scoped_identity.
  - exact CP.progress_prepare.
  - apply scoped_identity.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x Below. reflexivity.
  - intros x Below. reflexivity.
  - exact guard_extended_query.
  - exact guard_extended_law_continuation.
Qed.

(** Первое правило создаёт guard по истинному запросу и внутри своего
    продолжения запускает проверяемое правило; именно так guard находится
    в лексической области второго вызова. *)
Definition support_guard_rule : RF.goal Empty_set :=
  RF.GRule CP.progress_query 1 CP.progress_premise CP.progress_conclusion
    guard_continuation.

(** Внешний вызов создаёт guard; его продолжение — проверяемое правило. *)
Definition support_guard_root : RF.goal Empty_set :=
  RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 2 (LVar (0, 0))) support_guard_rule.

(** Контекст без guard корректен на границе исходного счётчика. *)
Lemma support_guard_program_wf : RF.context_wf 1 0 CP.progress_program.
Proof.
  unfold CP.progress_program, RF.context_wf.
  constructor.
  - simpl. split; [intros []|exact I].
  - constructor.
Qed.

(** Все исходные замыкания входят в символическое замыкание задачи. *)
Lemma support_guard_program_reachable :
  forall c, In c CP.progress_program ->
  symbolic_reachable support_guard_root CP.progress_program
    (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c)).
Proof. intros c H. now apply Reach_program. Qed.

(** Guard действительно получается точной операцией [symbolic_derived]
    из корневого вызова в исходной программе с полным matcher. *)
Lemma support_guard_reachable :
  symbolic_reachable support_guard_root CP.progress_program
    (Symbolic_clause Empty_set (RF.closure_clause CP.progress_support)).
Proof.
  rewrite <- CP.progress_support_derived.
  eapply Reach_derived with
    (q := RF.GTrue) (n := 0) (a := RF.GTrue)
    (d := RF.DAtom 2 (LVar (0, 0))) (k := support_guard_rule)
    (ctx := CP.progress_program) (env := closed_environment)
    (old := 1) (level := 0) (initial := fun x => LVar x)
    (vs := []) (a' := RF.GTrue) (d' := RF.DAtom 2 (LVar (0, 0)))
    (matching := StoreImpl.empty).
  - apply Reach_root.
  - exact support_guard_program_reachable.
  - exact support_guard_program_wf.
  - intros [].
  - unfold support_guard_rule, guard_continuation, CP.progress_query,
      CP.progress_premise, CP.progress_conclusion. simpl. intuition lia.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x Below. reflexivity.
  - exact CP.progress_support_prepare.
Qed.

(** Лексическое продолжение корневого правила символически достижимо. *)
Lemma support_guard_rule_reachable :
  symbolic_reachable support_guard_root CP.progress_program
    (Symbolic_goal Empty_set support_guard_rule).
Proof.
  unfold support_guard_root.
  eapply Reach_child; [apply Reach_root|apply Child_rule_continuation].
Qed.

(** Расширенный контекст тоже корректен на исходной границе: guard
    содержит единственное старое имя, а не свежее имя matcher. *)
Lemma support_guard_extended_wf :
  RF.context_wf 1 0 (CP.progress_support :: CP.progress_program).
Proof.
  constructor; [|exact support_guard_program_wf].
  unfold CP.progress_support, RF.closure_wf. simpl.
  split; [intros []|intuition lia].
Qed.

(** Несмотря на отказ инварианта, чистый перевод всей исходной цели имеет
    конечный вывод. Сначала доказывается запрос по всеобщему факту, затем
    закон внутреннего правила применяется к константе [0]. *)
Lemma support_guard_root_uniform :
  uniform 1 0 (RSound.translate_context CP.progress_program) Empty_set
    closed_environment (RT.translate_goal support_guard_root).
Proof.
  unfold support_guard_root, support_guard_rule, guard_continuation,
    CP.progress_query, CP.progress_premise, CP.progress_conclusion.
  simpl. apply U_and; [constructor|].
  apply U_implies. apply U_and.
  - eapply U_atom.
    + simpl. right. left. reflexivity.
    + simpl. eapply UB_forall with (witness := LVar (0, 0)).
      * unfold runtime_wf, proof_term, ids_below. simpl.
        split; [intros i [<-|[]]; auto|auto].
      * apply UB_fact. reflexivity.
  - apply U_implies. eapply U_atom.
    + simpl. left. reflexivity.
    + simpl. eapply UB_forall with (witness := Cst 0).
      * split; [intros i []|exact I].
      * eapply UB_rule; [reflexivity|].
        eapply U_atom.
        -- simpl. right. right. left. reflexivity.
        -- simpl. eapply UB_forall with (witness := Cst 0).
           ++ split; [intros i []|exact I].
           ++ apply UB_fact. reflexivity.
Qed.

(** Сильный инвариант действительно отвергает всю задачу, хотя guard и
    проверяемое правило достижимы, а полный matcher успешен. Отрицание не
    опирается на предположение недостижимости или инертности guard. *)
Theorem support_guard_reachable_but_invariant_fails :
  ~ symbolic_invariant support_guard_root CP.progress_program.
Proof.
  intro Inv.
  apply support_guard_rejected_by_exact_contract.
  eapply (Inv Empty_set CP.progress_query 1 CP.progress_premise
    CP.progress_conclusion guard_continuation
    (CP.progress_support :: CP.progress_program) closed_environment 1 0).
  - exact support_guard_rule_reachable.
  - intros c [E|H].
    + subst c. exact support_guard_reachable.
    + now apply support_guard_program_reachable.
  - exact support_guard_extended_wf.
  - intros [].
  - unfold guard_continuation, CP.progress_query, CP.progress_premise,
      CP.progress_conclusion. simpl. intuition lia.
Qed.

(** * Возврат к большему происхождению через обратную цепочку

    Здесь цикл проходит именно через тело точной производной, а не через
    произвольно выбранное продолжение. Существование цикла не исключает
    конечного продуктивного выбора и не опровергает общую полноту. *)

(** Атом, вызываемый телом производной. *)
Definition lexical_reentry_atom : RF.goal Empty_set := RF.GAtom 0 (Cst 0).

(** Заключение порождает рекурсивную программную формулу [p :- p]. *)
Definition lexical_reentry_conclusion : RF.clause Empty_set :=
  RF.DImplies lexical_reentry_atom 0 (Cst 0).

(** Левая ветвь обеспечивает контракт; правая реально использует атом,
    и может выбрать добавленную производную. *)
Definition lexical_reentry_rule : RF.goal Empty_set :=
  RF.GRule RF.GTrue 0 RF.GTrue lexical_reentry_conclusion
    (RF.GOr RF.GTrue lexical_reentry_atom).

(** Исходная программная клауза доказывает тот же атом через вызов
    породившего правила. Она остаётся в лексическом контексте. *)
Definition lexical_reentry_program_clause : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DImplies lexical_reentry_rule 0 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Программа состоит из одной рекурсивной альтернативы. *)
Definition lexical_reentry_program : RF.context :=
  [lexical_reentry_program_clause].

(** Реальный полный matcher успешно обрабатывает порождающий вызов. *)
Lemma lexical_reentry_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    RF.GTrue 0 RF.GTrue lexical_reentry_conclusion =
  Some ([], RF.GTrue, lexical_reentry_conclusion, StoreImpl.empty).
Proof. reflexivity. Qed.

(** Конкретная производная — именно [p :- p], не добавляемая аксиомой
    произвольная клауза. *)
Lemma lexical_reentry_derived : forall ctx,
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
    RF.GTrue RF.GTrue lexical_reentry_conclusion [] ctx =
  lexical_reentry_conclusion.
Proof. reflexivity. Qed.

(** Полный локальный контракт выполнен при любых контексте, подстановках,
    старой границе и уровне. *)
Lemma lexical_reentry_local :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule RF.GTrue 0 RF.GTrue lexical_reentry_conclusion
    (RF.GOr RF.GTrue lexical_reentry_atom) ctx env old level.
Proof.
  intros ctx env old level.
  unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepare bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  cbn zeta. simpl. apply U_or_l. constructor.
Qed.

(** Вызов действительно достижим как тело исходной программной клаузы. *)
Lemma lexical_reentry_rule_reachable :
  symbolic_reachable lexical_reentry_atom lexical_reentry_program
    (Symbolic_goal Empty_set lexical_reentry_rule).
Proof.
  eapply Reach_child.
  - eapply Reach_program with (c := lexical_reentry_program_clause).
    simpl. auto.
  - unfold lexical_reentry_program_clause. simpl. apply Child_clause_body.
Qed.

(** Производная также находится в наименьшем символическом замыкании:
    её подготовка производится настоящим полным matcher. *)
Lemma lexical_reentry_derived_reachable :
  symbolic_reachable lexical_reentry_atom lexical_reentry_program
    (Symbolic_clause Empty_set lexical_reentry_conclusion).
Proof.
  rewrite <- (lexical_reentry_derived []).
  eapply Reach_derived with
    (q := RF.GTrue) (n := 0) (a := RF.GTrue)
    (d := lexical_reentry_conclusion)
    (k := RF.GOr RF.GTrue lexical_reentry_atom)
    (ctx := []) (env := closed_environment) (old := 0) (level := 0)
    (initial := fun x => LVar x) (vs := []) (a' := RF.GTrue)
    (d' := lexical_reentry_conclusion) (matching := StoreImpl.empty).
  - exact lexical_reentry_rule_reachable.
  - intros c H. inversion H.
  - constructor.
  - intros [].
  - unfold lexical_reentry_conclusion, lexical_reentry_atom. simpl. tauto.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x H. reflexivity.
  - exact lexical_reentry_prepare.
Qed.

(** Исходный атом уже имеет конечный чистый вывод без производной:
    исходная клауза вызывает правило, которое выбирает истинную ветвь. *)
Lemma lexical_reentry_initial_uniform :
  uniform 0 0 (RSound.translate_context lexical_reentry_program) Empty_set
    closed_environment (RT.translate_goal lexical_reentry_atom).
Proof.
  eapply U_atom with
    (c := RSound.translate_closure lexical_reentry_program_clause).
  - unfold lexical_reentry_program. simpl. auto.
  - unfold RSound.translate_closure, lexical_reentry_program_clause. simpl.
    eapply UB_rule; [reflexivity|].
    unfold lexical_reentry_rule. simpl.
    apply U_and; [constructor|]. apply U_implies. apply U_or_l. constructor.
Qed.

(** После локального push контекст содержит обе реальные клаузы. *)
Definition lexical_reentry_derived_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := lexical_reentry_conclusion;
     RF.closure_env := closed_environment |}.
Definition lexical_reentry_context : RF.context :=
  lexical_reentry_derived_closure :: lexical_reentry_program.

(** Сам вызов имеет конечный чистый вывод, причём его продолжение не
    обращается к рекурсивной производной. *)
Lemma lexical_reentry_rule_uniform :
  uniform 0 0 (RSound.translate_context lexical_reentry_context) Empty_set
    closed_environment (RT.translate_goal lexical_reentry_rule).
Proof.
  unfold lexical_reentry_rule. simpl.
  apply U_and; [constructor|]. apply U_implies. apply U_or_l. constructor.
Qed.

(** В контексте после push атом можно доказать, выбрав исходную клаузу и
    перейдя к чистому выводу породившего правила. Это действительная
    обратная цепочка, а не абстрактное ребро между именами. *)
Lemma lexical_reentry_atom_via_program :
  uniform 0 0 (RSound.translate_context lexical_reentry_context) Empty_set
    closed_environment (RT.translate_goal lexical_reentry_atom).
Proof.
  eapply U_atom with
    (c := RSound.translate_closure lexical_reentry_program_clause).
  - unfold lexical_reentry_context, lexical_reentry_program. simpl. auto.
  - unfold RSound.translate_closure, lexical_reentry_program_clause. simpl.
    eapply UB_rule; [reflexivity|].
    exact lexical_reentry_rule_uniform.
Qed.

(** Обратная цепочка по точной производной порождает тот же атом; его
    предъявленный выше конечный вывод затем обращается к исходной клаузе. *)
Lemma lexical_reentry_derived_backchain :
  uniform_back 0 0 (RSound.translate_context lexical_reentry_context)
    Empty_set closed_environment (RT.translate_clause lexical_reentry_conclusion)
    0 (Cst 0).
Proof.
  unfold lexical_reentry_conclusion. simpl.
  eapply UB_rule; [reflexivity|].
  exact lexical_reentry_atom_via_program.
Qed.

(** Другой конечный вывод продолжения выбирает правую ветвь и действительно
    использует производную, чей подвывод возвращается к правилу программы. *)
Lemma lexical_reentry_continuation_via_derived :
  uniform 0 0 (RSound.translate_context lexical_reentry_context) Empty_set
    closed_environment
    (RT.translate_goal (RF.GOr RF.GTrue lexical_reentry_atom)).
Proof.
  simpl. apply U_or_r.
  eapply U_atom with
    (c := RSound.translate_closure lexical_reentry_derived_closure).
  - unfold lexical_reentry_context. simpl. auto.
  - unfold RSound.translate_closure, lexical_reentry_derived_closure. simpl.
    exact lexical_reentry_derived_backchain.
Qed.

(** Происхождение производной строго меньше породившего правила, но
    программная обратная цепочка возвращает правило того же исходного ранга:
    его тело и вызов атома образуют SCC из двух узлов. *)
Theorem lexical_reentry_strict_origin_but_return :
  lexical_shape_rule_count (lexical_clause_shape lexical_reentry_conclusion) <
    lexical_shape_rule_count (lexical_goal_shape lexical_reentry_rule) /\
  lexical_shape_rule_count (lexical_goal_shape lexical_reentry_atom) <
    lexical_shape_rule_count (lexical_goal_shape lexical_reentry_rule) /\
  symbolic_reachable lexical_reentry_atom lexical_reentry_program
    (Symbolic_goal Empty_set lexical_reentry_rule) /\
  (forall ctx (env : environment Empty_set) old level,
    local_symbolic_rule RF.GTrue 0 RF.GTrue lexical_reentry_conclusion
      (RF.GOr RF.GTrue lexical_reentry_atom) ctx env old level) /\
  uniform_back 0 0 (RSound.translate_context lexical_reentry_context)
    Empty_set closed_environment (RT.translate_clause lexical_reentry_conclusion)
    0 (Cst 0).
Proof.
  repeat split.
  - unfold lexical_reentry_conclusion, lexical_reentry_rule,
      lexical_reentry_atom. simpl. lia.
  - unfold lexical_reentry_rule, lexical_reentry_atom. simpl. lia.
  - exact lexical_reentry_rule_reachable.
  - exact lexical_reentry_local.
  - exact lexical_reentry_derived_backchain.
Qed.

(** В конкретном цикле с действительной производной обе атомарные
    секвенции выводимы, но расширенный контекст потомка нельзя ослабить
    обратно до исходного: добавленная программная формула отличается от
    исходной рекурсивной клаузы. Поэтому предыдущая лемма не удаляет такой
    повтор автоматически; для него нужен отдельный разрез производной. *)
Lemma lexical_reentry_expanded_context_not_weaken :
  ~ context_weaken 0 0 (RSound.translate_context lexical_reentry_context)
      (RSound.translate_context lexical_reentry_program).
Proof.
  intros [Forward _].
  specialize (Forward (RSound.translate_closure lexical_reentry_derived_closure)).
  assert (Member : In (RSound.translate_closure lexical_reentry_derived_closure)
    (RSound.translate_context lexical_reentry_context)).
  { unfold lexical_reentry_context. simpl. auto. }
  specialize (Forward Member).
  unfold lexical_reentry_program in Forward. simpl in Forward.
  destruct Forward as [Eq|[]].
  assert (Shape :
    (match PF.closure_clause (RSound.translate_closure lexical_reentry_derived_closure)
      with PF.DImplies (PF.GAtom _ _) _ _ => true | _ => false end) =
    (match PF.closure_clause (RSound.translate_closure lexical_reentry_program_clause)
      with PF.DImplies (PF.GAtom _ _) _ _ => true | _ => false end)).
  { now rewrite Eq. }
  unfold RSound.translate_closure, lexical_reentry_derived_closure,
    lexical_reentry_program_clause, lexical_reentry_conclusion,
    lexical_reentry_atom, lexical_reentry_rule in Shape.
  simpl in Shape. discriminate.
Qed.


(** * Обратный разрез может увеличить минимальную высоту

    Закон остаётся лексическим предположением; в операционном контексте его
    существование не утверждается. Пример использует конкретные запрос,
    полный matcher и точную производную, а не произвольную пару клауз. *)

(** Запрос требует одного шага разложения конъюнкции. *)
Definition lexical_cut_query : RF.goal Empty_set :=
  RF.GAnd RF.GTrue RF.GTrue.

(** Заключение и цель продолжения — один и тот же константный факт. *)
Definition lexical_cut_conclusion : RF.clause Empty_set := RF.DAtom 0 (Cst 0).
Definition lexical_cut_goal : RF.goal Empty_set := RF.GAtom 0 (Cst 0).

(** Правило без связанных имён сопоставляет запрос с точной копией. *)
Definition lexical_cut_rule : RF.goal Empty_set :=
  RF.GRule lexical_cut_query 0 lexical_cut_query lexical_cut_conclusion
    lexical_cut_goal.

(** Для любого входного решения полный matcher успешно сопоставляет
    константную структуру без свежих имён. *)
Lemma lexical_cut_prepare :
  forall old level initial (env : environment Empty_set),
  symbolic_prepare old level initial env lexical_cut_query 0 lexical_cut_query
    lexical_cut_conclusion =
  Some ([], lexical_cut_query, lexical_cut_conclusion, StoreImpl.empty).
Proof. reflexivity. Qed.

(** Производная — конкретный факт, независимо от контекста и решения. *)
Lemma lexical_cut_derived :
  forall theta matching (env : environment Empty_set) ctx,
  SG.symbolic_derived theta matching env lexical_cut_query lexical_cut_query
    lexical_cut_conclusion [] ctx = lexical_cut_conclusion.
Proof. reflexivity. Qed.

(** Полный локальный контракт выполнен во всех контекстах и при всех
    допустимых подстановках: продолжение выбирает конкретную производную. *)
Lemma lexical_cut_local :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule lexical_cut_query 0 lexical_cut_query
    lexical_cut_conclusion lexical_cut_goal ctx env old level.
Proof.
  intros ctx env old level.
  unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepare bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  rewrite lexical_cut_prepare in Prepare.
  inversion Prepare; subst vs a' d' matching.
  cbn zeta. rewrite lexical_cut_derived.
  simpl.
  eapply U_atom.
  - simpl. left. reflexivity.
  - simpl. apply UB_fact. reflexivity.
Qed.

(** Начальное состояние не содержит связей; никакие свежие имена не
    выделяются, поскольку телескоп правила пуст. *)
Definition lexical_cut_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Нормализация пустого хранилища конструктивна. *)
Lemma lexical_cut_state_normal : store_normalizes (store lexical_cut_state).
Proof.
  intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** Фактическая подготовка поиска выдаёт то же сопоставление и состояние. *)
Lemma lexical_cut_actual_prepare :
  RulePreparation.prepare 0 lexical_cut_state lexical_cut_state_normal
    closed_environment lexical_cut_query 0 lexical_cut_query
    lexical_cut_conclusion =
  Some ([], lexical_cut_query, lexical_cut_conclusion,
    StoreImpl.empty, lexical_cut_state).
Proof. reflexivity. Qed.

(** Запрос действительно выдаёт это же состояние конечной трассой; это
    не только чистое символическое решение запроса. *)
Lemma lexical_cut_actual_query_answer :
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf [] closed_environment 0 lexical_cut_query lexical_cut_state)
    lexical_cut_state.
Proof.
  unfold lexical_cut_query.
  eapply RuleReductionSyntacticTrace.Emits_step; [apply RuleSearch.Step_and|].
  eapply RuleReductionSyntacticTrace.Emits_step.
  - apply RuleSearch.Step_product_answer_stop. apply RuleSearch.Step_true.
  - eapply RuleReductionSyntacticTrace.Emits_answer. apply RuleSearch.Step_true.
Qed.

(** Производная, вычисленная именно по фактическому ответу, совпадает
    с указанным фактом без обращения к инварианту или трассе продолжения. *)
Lemma lexical_cut_actual_derive :
  RD.derive_ctx lexical_cut_state lexical_cut_state_normal
    closed_environment lexical_cut_query lexical_cut_query
    lexical_cut_conclusion [] StoreImpl.empty [] = lexical_cut_conclusion.
Proof. reflexivity. Qed.

(** Чистый факт и исходный охранённый закон живут в разных лексических
    расширениях одного и того же пустого базового контекста. *)
Definition lexical_cut_fact : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := RT.translate_clause lexical_cut_conclusion;
     PF.closure_env := closed_environment |}.
Definition lexical_cut_law : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := RT.law 0 (RT.translate_goal lexical_cut_query)
       (RT.translate_clause lexical_cut_conclusion);
     PF.closure_env := closed_environment |}.

(** Конкретный запрос выводится на высоте один даже без закона. *)
Lemma lexical_cut_query_height :
  bounded_uniform 1 0 0 [] Empty_set closed_environment
    (RT.translate_goal lexical_cut_query).
Proof. simpl. apply BU_and; constructor. Qed.

(** Продолжение после push производной выводится на высоте один. *)
Lemma lexical_cut_fact_height :
  bounded_uniform 1 0 0 [lexical_cut_fact] Empty_set closed_environment
    (RT.translate_goal lexical_cut_goal).
Proof.
  eapply BU_atom with (c := lexical_cut_fact); [now left|].
  unfold lexical_cut_fact, lexical_cut_conclusion. simpl.
  apply BUB_fact. reflexivity.
Qed.

(** После обратного разреза закон выводит продолжение на высоте три:
    сначала выбирается закон, затем доказывается конъюнктивный запрос. *)
Lemma lexical_cut_law_height :
  bounded_uniform 3 0 0 [lexical_cut_law] Empty_set closed_environment
    (RT.translate_goal lexical_cut_goal).
Proof.
  eapply BU_atom with (c := lexical_cut_law); [now left|].
  unfold lexical_cut_law, lexical_cut_query, lexical_cut_conclusion. simpl.
  apply BUB_rule; [reflexivity|]. apply BU_and; constructor.
Qed.

(** Чистый перевод всего правила до замены закона также имеет конечный
    вывод: конкретный вход удовлетворяет предпосылке исходной полноты. *)
Lemma lexical_cut_rule_source_height :
  bounded_uniform 5 0 0 [] Empty_set closed_environment
    (RT.translate_goal lexical_cut_rule).
Proof.
  unfold lexical_cut_rule. simpl. apply BU_and.
  - eapply (proj1 bounded_uniform_height_mono); [exact lexical_cut_query_height|lia].
  - apply BU_implies. exact lexical_cut_law_height.
Qed.

(** Высоты два уже недостаточно: у единственного применимого закона
    конъюнктивная посылка не выводится с нулевым остатком высоты. *)
Lemma lexical_cut_law_not_height_two :
  ~ bounded_uniform 2 0 0 [lexical_cut_law] Empty_set closed_environment
      (RT.translate_goal lexical_cut_goal).
Proof.
  intro U.
  pose proof (bounded_uniform_atom_observation _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct (Obs 1 eq_refl) as [c [[E|[]] Back]].
  subst c. unfold lexical_cut_law, lexical_cut_query, lexical_cut_conclusion
    in Back. simpl in Back.
  pose proof (bounded_uniform_back_rule_observation _ _ _ _ _ _ _ _ _ Back)
    as Rule.
  simpl in Rule. destruct (Rule 0 eq_refl) as [_ [_ Body]].
  exact (bounded_uniform_zero_observation _ _ _ _ _ _ _ Body eq_refl).
Qed.

(** Обратный разрез с исходным законом не сохраняет даже удвоенную
    единичную высоту конкретного вывода с производной. Утверждение не
    опровергает существование другой меры или конечной Rule-трассы. *)
Theorem lexical_exact_reverse_cut_increases_height :
  (forall ctx (env : environment Empty_set) old level,
    local_symbolic_rule lexical_cut_query 0 lexical_cut_query
      lexical_cut_conclusion lexical_cut_goal ctx env old level) /\
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    lexical_cut_query 0 lexical_cut_query lexical_cut_conclusion =
      Some ([], lexical_cut_query, lexical_cut_conclusion, StoreImpl.empty) /\
  bounded_uniform 1 0 0 [] Empty_set closed_environment
    (RT.translate_goal lexical_cut_query) /\
  bounded_uniform 1 0 0 [lexical_cut_fact] Empty_set closed_environment
    (RT.translate_goal lexical_cut_goal) /\
  ~ bounded_uniform 2 0 0 [lexical_cut_law] Empty_set closed_environment
    (RT.translate_goal lexical_cut_goal).
Proof.
  split; [exact lexical_cut_local|].
  split; [apply lexical_cut_prepare|].
  split; [exact lexical_cut_query_height|].
  split; [exact lexical_cut_fact_height|exact lexical_cut_law_not_height_two].
Qed.


(** * Количественный обратный разрез для конкретного факта

    В этом частном случае закон имеет постоянную стоимость раскрытия:
    производный факт заменяется законом с посылкой [True /\ True].
    Индукция ниже обрабатывает произвольную чистую цель и произвольные
    локальные префиксы, включая тела программных формул и кванторы.
    Она не предполагает существования ответа поиска или продуктивности. *)

(** Закон корректен на любых границе и уровне, поскольку не содержит
    свободных имён и его окружение пусто. *)
Lemma lexical_cut_law_wf : forall n l, PF.closure_wf n l lexical_cut_law.
Proof.
  intros n l. unfold lexical_cut_law, lexical_cut_query,
    lexical_cut_conclusion, PF.closure_wf. simpl.
  split; [intros []|]. tauto.
Qed.

(** Замена конкретного факта законом сохраняет корректность произвольного
    лексического префикса и базового контекста. *)
Lemma lexical_cut_replace_context_wf :
  forall n l prefix base,
  PF.context_wf n l (prefix ++ lexical_cut_fact :: base) ->
  PF.context_wf n l (prefix ++ lexical_cut_law :: base).
Proof.
  intros n l prefix base W.
  unfold PF.context_wf in *. apply Forall_forall.
  intros c Member. apply in_app_or in Member as [Member|[Eq|Member]].
  - apply Forall_forall with (x := c) in W; [exact W|].
    apply in_or_app. now left.
  - subst c. apply lexical_cut_law_wf.
  - apply Forall_forall with (x := c) in W; [exact W|].
    apply in_or_app. right. now right.
Qed.

(** Обратный разрез конкретной производной имеет аддитивную оценку [h+2].
    Каждое использование удаляемого факта обслуживается законом на высоте
    три; остальные переходы сохраняются индукцией. Префикс расширяется под
    каждой локальной импликацией, поэтому область действия закона явно
    сохраняется. Оценка относится к обоим взаимным видам вывода.

    Это оценка для одного конкретного [GRule], а не общая оценка по
    [derive_ctx]: переменные, дополнительные кванторы и произвольная
    посылка требуют отдельного количественного атомарного переноса. *)
Theorem lexical_cut_fact_reverse_bounded_mutual :
  forall base,
  (forall h n l ctx B (env : environment B) g,
    bounded_uniform h n l ctx B env g ->
    forall prefix, ctx = prefix ++ lexical_cut_fact :: base ->
    bounded_uniform (h + 2) n l (prefix ++ lexical_cut_law :: base) B env g) /\
  (forall h n l ctx B (env : environment B) d p t,
    bounded_uniform_back h n l ctx B env d p t ->
    forall prefix, ctx = prefix ++ lexical_cut_fact :: base ->
    bounded_uniform_back (h + 2) n l (prefix ++ lexical_cut_law :: base)
      B env d p t).
Proof.
  intro base. apply bounded_uniform_mutind; intros.
  - constructor.
  - now constructor.
  - eapply (proj1 bounded_uniform_height_mono) with (h := S (h + 2)).
    + apply BU_and; [eapply H|eapply H0]; eauto.
    + lia.
  - eapply (proj1 bounded_uniform_height_mono) with (h := S (h + 2)).
    + apply BU_or_l. eapply H; eauto.
    + lia.
  - eapply (proj1 bounded_uniform_height_mono) with (h := S (h + 2)).
    + apply BU_or_r. eapply H; eauto.
    + lia.
  - eapply (proj1 bounded_uniform_height_mono) with (h := S (h + 2)).
    + eapply BU_exists; [exact p|]. eapply H; eauto.
    + lia.
  - eapply (proj1 bounded_uniform_height_mono) with (h := S (h + 2)).
    + apply BU_forall.
      * eapply lexical_cut_replace_context_wf. now rewrite <- H0.
      * exact e0.
      * exact g0.
      * eapply H; eauto.
    + lia.
  - eapply (proj1 bounded_uniform_height_mono) with (h := S (h + 2)).
    + apply BU_implies.
      eapply H with
        (prefix := {| PF.closure_binders := B; PF.closure_clause := c;
                      PF.closure_env := e |} :: prefix).
      now rewrite H0.
    + lia.
  - rewrite H0 in i.
    assert (Choice : c = lexical_cut_fact \/ In c (prefix ++ base)).
    { apply in_app_or in i as [Left|[Eq|Right]].
      - right. apply in_or_app. now left.
      - now left.
      - right. apply in_or_app. now right. }
    destruct Choice as [Eq|Member].
    + subst c.
      pose proof (PureSearchLifting.uniform_back_fact_observation _ _ _ _ _
        _ _ _ ((proj2 bounded_uniform_forget) _ _ _ _ _ _ _ _ _ b)) as Obs.
      unfold lexical_cut_fact, lexical_cut_conclusion in Obs. simpl in Obs.
      destruct Obs as [Pred Head]. subst p.
      eapply (proj1 bounded_uniform_height_mono) with (h := 3); [|lia].
      eapply BU_atom with (c := lexical_cut_law).
      * apply in_or_app. right. now left.
      * unfold lexical_cut_law, lexical_cut_query, lexical_cut_conclusion.
        simpl. apply BUB_rule; [exact Head|]. apply BU_and; constructor.
    + eapply (proj1 bounded_uniform_height_mono) with (h := S (h + 2)).
      * eapply BU_atom with (c := c).
        -- apply in_app_or in Member as [Member|Member].
           ++ apply in_or_app. now left.
           ++ apply in_or_app. right. now right.
        -- eapply H; eauto.
      * lia.
  - constructor. assumption.
  - eapply (proj2 bounded_uniform_height_mono) with (h := S (h + 2)).
    + apply BUB_rule; [assumption|]. eapply H; eauto.
    + lia.
  - eapply (proj2 bounded_uniform_height_mono) with (h := S (h + 2)).
    + apply BUB_and_l. eapply H; eauto.
    + lia.
  - eapply (proj2 bounded_uniform_height_mono) with (h := S (h + 2)).
    + apply BUB_and_r. eapply H; eauto.
    + lia.
  - eapply (proj2 bounded_uniform_height_mono) with (h := S (h + 2)).
    + eapply BUB_forall; [exact p0|]. eapply H; eauto.
    + lia.
Qed.

(** Применение к локальному push: для любой чистой цели и любых вложенных
    конструкций перевод из контекста с фактической производной в контекст
    с исходным законом имеет высоту не более [h+2]. *)
Corollary lexical_cut_fact_reverse_bound :
  forall h n l base B (env : environment B) g,
  bounded_uniform h n l (lexical_cut_fact :: base) B env g ->
  bounded_uniform (h + 2) n l (lexical_cut_law :: base) B env g.
Proof.
  intros h n l base B env g U.
  exact ((proj1 (lexical_cut_fact_reverse_bounded_mutual base))
    h n l (lexical_cut_fact :: base) B env g U [] eq_refl).
Qed.

(** Сборка всего чистого перевода вызова после обратного разреза:
    добавляются чистый запрос и лексическая импликация. Для произвольного
    продолжения достаточно бюджета [h+4], где [h] — высота вывода с
    конкретной производной. Это количественный мост, а не утверждение,
    что исходный выбранный предок всегда имеет такой запас. *)
Corollary lexical_cut_fact_ancestor_bound :
  forall h n l base (k : RF.goal Empty_set),
  bounded_uniform h n l (lexical_cut_fact :: base) Empty_set closed_environment
    (RT.translate_goal k) ->
  bounded_uniform (h + 4) n l base Empty_set closed_environment
    (RT.translate_goal
      (RF.GRule lexical_cut_query 0 lexical_cut_query lexical_cut_conclusion k)).
Proof.
  intros h n l base k Continue.
  replace (h + 4) with (S (S (h + 2))) by lia.
  simpl. apply BU_and.
  - apply BU_and; constructor.
  - apply BU_implies.
    change (bounded_uniform (h + 2) n l (lexical_cut_law :: base)
      Empty_set closed_environment (RT.translate_goal k)).
    now apply lexical_cut_fact_reverse_bound.
Qed.
