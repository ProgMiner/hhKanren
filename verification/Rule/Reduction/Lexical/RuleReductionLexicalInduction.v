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
  Rule.Reduction.Lexical.RuleReductionLexicalDependencyGraph.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.
Module RSound := RuleTranslationContext.
Module DG := RuleReductionLexicalDependencyGraph.
Module RD := RulePreparationDerive.


(** * Применение контракта после ограничения контекста

    Эта лемма объединяет сохранение двух выбранных выводов и точной
    производной на фиксированном нормализуемом состоянии [mid] с применением
    универсального локального контракта. Аннотации не запрещают вложенных
    правил; их нулевая стоимость лишь указывает, что два выбранных чистых
    вывода не обращаются к помеченным исходным вхождениям.

    Утверждение не приписывает [mid] статус ответа поиска, не ограничивает
    высоту нового вывода и не удаляет циклические защитные вхождения. *)

(** Фактическая производная равна производной в сокращённом контексте;
    оба исходных вывода сохраняются, а контракт строит конечный вывод
    продолжения после push той же производной и остаточной подстановки. *)
Theorem lexical_guarded_contract_bridge :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching
    tagged old level bound initial target residual,
  let ctx := map snd tagged in
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RT.law n (RT.translate_goal a)
      (RT.translate_clause d); PF.closure_env := env |} in
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  scoped_instance initial -> scoped_instance theta ->
  scoped_instance target -> scoped_instance residual ->
  SI.symbolic_factor old theta initial theta ->
  SI.symbolic_factor old target theta residual ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  demand_uniform bound level
    (DG.dependency_tagged_image
      (fun c => solution_closure theta (RSound.translate_closure c)) tagged)
    B (solution_environment theta env)
    (solution_goal theta (RT.translate_goal q)) 0 ->
  demand_uniform bound level
    ((false, solution_closure target law) ::
      DG.dependency_tagged_image
        (fun c => solution_closure target (RSound.translate_closure c)) tagged)
    B (solution_environment target env)
    (solution_goal target (RT.translate_goal k)) 0 ->
  exists guard,
    length guard <= length (SG.symbolic_goal_support theta env q) /\
    RD.derive_ctx mid Smid env q a' d' vs matching ctx =
      RD.derive_ctx mid Smid env q a' d' vs matching
        (DG.dependency_unmarked tagged ++ guard) /\
    uniform bound level
      (solution_context theta (RSound.translate_context
        (DG.dependency_unmarked tagged ++ guard)))
      B (solution_environment theta env)
      (solution_goal theta (RT.translate_goal q)) /\
    uniform bound level
      (solution_context target (law :: RSound.translate_context
        (DG.dependency_unmarked tagged ++ guard)))
      B (solution_environment target env)
      (solution_goal target (RT.translate_goal k)) /\
    exists h, bounded_uniform h bound level
      (solution_context residual
        ({| PF.closure_binders := B;
            PF.closure_clause := RT.translate_clause
              (RD.derive_ctx mid Smid env q a' d' vs matching ctx);
            PF.closure_env := env |} ::
         solution_context theta (RSound.translate_context
           (DG.dependency_unmarked tagged ++ guard))))
      B (solution_environment residual (solution_environment theta env))
      (solution_goal residual (solution_goal theta (RT.translate_goal k))).
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching
    tagged old level bound initial target residual.
  cbn zeta.
  intros Inv Rule Reach W Env Goal Initial Theta Target Residual
    InitialFactor TargetFactor Prepare Query Law.
  destruct (DG.dependency_guard_preserves_two_proofs B0 root program B mid
    Smid env q n a d k a' d' vs matching tagged old level bound target
    Inv Rule Reach W Env Goal Query Law)
    as [guard [Length [Local [Same [Query' Law']]]]].
  exists guard. split; [exact Length|].
  split; [exact Same|]. split; [exact Query'|]. split; [exact Law'|].
  pose proof (Local initial vs a' d' matching Initial Prepare bound target
    (normal_substitution (store mid) Smid) residual Target Theta Residual
    InitialFactor TargetFactor Query' Law') as Continue.
  rewrite SG.symbolic_derived_derive_ctx in Continue.
  rewrite <- Same in Continue.
  exact ((proj1 uniform_has_bounded_height) _ _ _ _ _ _ Continue).
Qed.


(** Частный прогресс без защитных имён: если отмеченный класс замыканий
    непуст в исходном списке и отсутствует в непомеченных вхождениях,
    то при пустой поддержке запроса граница на guard вынуждает удалить
    все такие замыкания из сокращённого базового контекста.

    Эта строгая оценка относится только к числу отмеченных замыканий в
    базе, не к полному графу зависимостей продолжения: сама производная и
    новые вложенные выводы в неё не входят. *)
Lemma lexical_empty_support_strict_base_descent :
  forall (bad : RF.closure -> bool) tagged guard (support : list variable),
  length guard <= length support ->
  support = [] ->
  (forall c, In c (DG.dependency_unmarked tagged) -> bad c = false) ->
  (exists c, In c (map snd tagged) /\ bad c = true) ->
  length (filter bad (DG.dependency_unmarked tagged ++ guard)) <
    length (filter bad (map snd tagged)).
Proof.
  intros bad tagged guard support Bound Empty Excluded [c [Member Bad]].
  subst support. destruct guard as [|g guard]; [|simpl in Bound; lia].
  rewrite app_nil_r.
  assert (NoBad : filter bad (DG.dependency_unmarked tagged) = []).
  { destruct (filter bad (DG.dependency_unmarked tagged)) as [|x xs]
      eqn:F; [reflexivity|].
    assert (InF : In x (filter bad (DG.dependency_unmarked tagged))).
    { rewrite F. now left. }
    apply filter_In in InF. destruct InF as [InU IsBad].
    rewrite (Excluded x InU) in IsBad. discriminate. }
  rewrite NoBad. simpl.
  destruct (filter bad (map snd tagged)) as [|x xs] eqn:F; simpl; [|lia].
  assert (InF : In c (filter bad (map snd tagged))).
  { apply filter_In. auto. }
  rewrite F in InF. contradiction.
Qed.


(** * Исключение помеченных замыканий без guard

    Условие покрытия ниже сильнее простого существования конечного guard:
    все имена поддержки запроса уже представлены непомеченными
    замыканиями. Нулевые аннотации для двух выводов и покрытие являются
    отдельными предпосылками, а не следствиями инварианта.

    Отсутствие совпадающих помеченной и непомеченной копий нужно только
    для утверждения об исключении замыканий по равенству; без него можно
    утверждать лишь отсутствие помеченных исходных вхождений. *)

(** При покрытии непомеченными замыканиями можно выбрать пустой guard,
    сохранить оба вывода и точный [derive_ctx], а также построить новый
    конечный вывод в базе, исключающей помеченные замыкания. Этот вывод
    может использовать добавленную производную и её вложенные тела. *)
Theorem lexical_unmarked_avoidance_bridge :
  forall B0 (root : RF.goal B0) program B mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k a' d' vs matching
    tagged old level bound initial target residual,
  let ctx := map snd tagged in
  let kept := DG.dependency_unmarked tagged in
  let theta := normal_substitution (store mid) Smid in
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RT.law n (RT.translate_goal a)
      (RT.translate_clause d); PF.closure_env := env |} in
  symbolic_invariant root program ->
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_context_reachable root program ctx ->
  RF.context_wf old level ctx ->
  PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  scoped_instance initial -> scoped_instance theta ->
  scoped_instance target -> scoped_instance residual ->
  SI.symbolic_factor old theta initial theta ->
  SI.symbolic_factor old target theta residual ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  (forall x, In x (SG.symbolic_goal_support theta env q) ->
    (In x (SG.symbolic_context_support theta ctx) <->
     In x (SG.symbolic_context_support theta kept))) ->
  (forall c, In c kept -> ~ In (true, c) tagged) ->
  demand_uniform bound level
    (DG.dependency_tagged_image
      (fun c => solution_closure theta (RSound.translate_closure c)) tagged)
    B (solution_environment theta env)
    (solution_goal theta (RT.translate_goal q)) 0 ->
  demand_uniform bound level
    ((false, solution_closure target law) ::
      DG.dependency_tagged_image
        (fun c => solution_closure target (RSound.translate_closure c)) tagged)
    B (solution_environment target env)
    (solution_goal target (RT.translate_goal k)) 0 ->
  (forall c, In c kept -> ~ In (true, c) tagged) /\
  RD.derive_ctx mid Smid env q a' d' vs matching ctx =
    RD.derive_ctx mid Smid env q a' d' vs matching kept /\
  uniform bound level
    (solution_context theta (RSound.translate_context kept))
    B (solution_environment theta env)
    (solution_goal theta (RT.translate_goal q)) /\
  uniform bound level
    (solution_context target (law :: RSound.translate_context kept))
    B (solution_environment target env)
    (solution_goal target (RT.translate_goal k)) /\
  exists h, bounded_uniform h bound level
    (solution_context residual
      ({| PF.closure_binders := B;
          PF.closure_clause := RT.translate_clause
            (RD.derive_ctx mid Smid env q a' d' vs matching ctx);
          PF.closure_env := env |} ::
       solution_context theta (RSound.translate_context kept)))
    B (solution_environment residual (solution_environment theta env))
    (solution_goal residual (solution_goal theta (RT.translate_goal k))).
Proof.
  intros B0 root program B mid Smid env q n a d k a' d' vs matching
    tagged old level bound initial target residual.
  cbn zeta.
  intros Inv Rule Reach W Env Goal Initial Theta Target Residual
    InitialFactor TargetFactor Prepare Coverage Avoid Query Law.
  assert (Subset : forall c, In c (DG.dependency_unmarked tagged) ->
    In c (map snd tagged)).
  { intros c H. unfold DG.dependency_unmarked in H.
    apply in_map_iff in H as [item [EqItem H]].
    apply filter_In in H as [H _]. apply in_map_iff. now exists item. }
  assert (Local : local_symbolic_rule q n a d k
    (DG.dependency_unmarked tagged) env old level).
  { eapply Inv; [exact Rule| | |exact Env|exact Goal].
    - intros c H. apply Reach, Subset, H.
    - unfold RF.context_wf in *. apply Forall_forall.
      intros c H. apply Forall_forall with (x := c) in W; auto. }
  assert (Same :
    RD.derive_ctx mid Smid env q a' d' vs matching (map snd tagged) =
    RD.derive_ctx mid Smid env q a' d' vs matching
      (DG.dependency_unmarked tagged)).
  { rewrite <- !SG.symbolic_derived_derive_ctx.
    apply DG.dependency_derived_support_stable. exact Coverage. }
  assert (Query' : uniform bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RSound.translate_context (DG.dependency_unmarked tagged))) B
    (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RT.translate_goal q))).
  { unfold solution_context, RSound.translate_context. rewrite map_map.
    rewrite <- (app_nil_r (DG.dependency_unmarked tagged)).
    change (uniform bound level
      ([] ++ map (fun c => solution_closure
        (normal_substitution (store mid) Smid) (RSound.translate_closure c))
        (DG.dependency_unmarked tagged ++ [])) B
      (solution_environment (normal_substitution (store mid) Smid) env)
      (solution_goal (normal_substitution (store mid) Smid)
        (RT.translate_goal q))).
    eapply DG.dependency_tagged_image_restrict; [exact Query|].
    intros c H. inversion H. }
  assert (Law' : uniform bound level
    (solution_context target
      ({| PF.closure_binders := B;
          PF.closure_clause := RT.law n (RT.translate_goal a)
            (RT.translate_clause d);
          PF.closure_env := env |} ::
       RSound.translate_context (DG.dependency_unmarked tagged))) B
    (solution_environment target env)
    (solution_goal target (RT.translate_goal k))).
  { unfold solution_context, RSound.translate_context.
    cbn [map]. rewrite map_map.
    rewrite <- (app_nil_r (DG.dependency_unmarked tagged)).
    change (uniform bound level
      ([solution_closure target
        {| PF.closure_binders := B;
           PF.closure_clause := RT.law n (RT.translate_goal a)
             (RT.translate_clause d); PF.closure_env := env |}] ++
       map (fun c => solution_closure target (RSound.translate_closure c))
         (DG.dependency_unmarked tagged ++ [])) B
      (solution_environment target env)
      (solution_goal target (RT.translate_goal k))).
    eapply DG.dependency_tagged_image_restrict; [exact Law|].
    intros c H. inversion H. }
  split; [exact Avoid|]. split; [exact Same|].
  split; [exact Query'|]. split; [exact Law'|].
  pose proof (Local initial vs a' d' matching Initial Prepare bound target
    (normal_substitution (store mid) Smid) residual Target Theta Residual
    InitialFactor TargetFactor Query' Law') as Continue.
  rewrite SG.symbolic_derived_derive_ctx in Continue.
  rewrite <- Same in Continue.
  exact ((proj1 uniform_has_bounded_height) _ _ _ _ _ _ Continue).
Qed.


(** При корректности полного целевого контекста ослабление возвращает
    вывод в исходную базу. Вместе с ним сохраняется исходное свидетельство
    вывода на сокращённой базе: именно оно удостоверяет отсутствие доступа
    к удалённым исходным замыканиям. Из одной корректности исходного
    Rule-контекста корректность его образа после произвольных подстановок
    на той же границе не следует. *)
Lemma lexical_keep_avoidance_witness_when_weakening :
  forall bound level tagged (f : RF.closure -> PF.closure) derived B
    (env : environment B) (g : PF.goal B),
  PF.context_wf bound level (derived :: map f (map snd tagged)) ->
  uniform bound level (derived :: map f (DG.dependency_unmarked tagged))
    B env g ->
  uniform bound level (derived :: map f (DG.dependency_unmarked tagged))
    B env g /\
  uniform bound level (derived :: map f (map snd tagged)) B env g.
Proof.
  intros bound level tagged f derived B env g W U.
  split; [exact U|].
  eapply (proj1 uniform_context_weaken_mutual); [exact U|].
  split.
  - intros c [E|H]; [now left|]. right.
    apply in_map_iff in H as [origin [Eq H]].
    apply in_map_iff. exists origin. split; [exact Eq|].
    unfold DG.dependency_unmarked in H.
    apply in_map_iff in H as [item [EqItem H]].
    apply filter_In in H as [H _]. apply in_map_iff. now exists item.
  - intros c H. right. unfold PF.context_wf in W.
    apply Forall_forall with (x := c) in W; assumption.
Qed.


(** * Происхождение синтаксиса производной

    Скелет сохраняет все логические конструкторы, номера предикатов,
    телескопы и все четыре компонента вложенного [GRule], но не хранит
    термы. Он подходит для сравнения формул с различными типами связанных
    имён; равенство скелетов не является равенством формул. *)
Inductive lexical_shape : Type :=
| LS_atom : nat -> lexical_shape
| LS_eq : lexical_shape
| LS_true : lexical_shape
| LS_false : lexical_shape
| LS_and : lexical_shape -> lexical_shape -> lexical_shape
| LS_or : lexical_shape -> lexical_shape -> lexical_shape
| LS_exists : lexical_shape -> lexical_shape
| LS_forall : lexical_shape -> lexical_shape
| LS_implies : lexical_shape -> lexical_shape -> lexical_shape
| LS_rule : lexical_shape -> nat -> lexical_shape -> lexical_shape ->
    lexical_shape -> lexical_shape
| LS_fact : nat -> lexical_shape
| LS_clause_rule : lexical_shape -> nat -> lexical_shape
| LS_clause_forall : lexical_shape -> lexical_shape
| LS_clause_and : lexical_shape -> lexical_shape -> lexical_shape.

(** Взаимное стирание термов не стирает вложенные цели и программные
    формулы, включая все компоненты [GRule]. *)
Fixpoint lexical_goal_shape {B} (g : RF.goal B) : lexical_shape :=
  match g with
  | RF.GAtom p _ => LS_atom p
  | RF.GEq _ _ => LS_eq
  | RF.GTrue => LS_true
  | RF.GFalse => LS_false
  | RF.GAnd a b => LS_and (lexical_goal_shape a) (lexical_goal_shape b)
  | RF.GOr a b => LS_or (lexical_goal_shape a) (lexical_goal_shape b)
  | RF.GExists a => LS_exists (lexical_goal_shape a)
  | RF.GForall a => LS_forall (lexical_goal_shape a)
  | RF.GImplies d a => LS_implies (lexical_clause_shape d) (lexical_goal_shape a)
  | RF.GRule q n a d k => LS_rule (lexical_goal_shape q) n
      (lexical_goal_shape a) (lexical_clause_shape d) (lexical_goal_shape k)
  end
with lexical_clause_shape {B} (d : RF.clause B) : lexical_shape :=
  match d with
  | RF.DAtom p _ => LS_fact p
  | RF.DImplies g p _ => LS_clause_rule (lexical_goal_shape g) p
  | RF.DForall d => LS_clause_forall (lexical_clause_shape d)
  | RF.DAnd d e =>
      LS_clause_and (lexical_clause_shape d) (lexical_clause_shape e)
  end.

(** Частичное переименование и открытие произвольным термом сохраняют
    полный скелет, в том числе под телескопами вложенных правил. *)
Lemma lexical_rename_open_shape :
  (forall B (g : RF.goal B) C (pm : B -> option C) t,
    lexical_goal_shape (RuleInstantiation.rename_open_goal pm t g) =
      lexical_goal_shape g) /\
  (forall B (d : RF.clause B) C (pm : B -> option C) t,
    lexical_clause_shape (RuleInstantiation.rename_open_clause pm t d) =
      lexical_clause_shape d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl; try reflexivity;
    repeat match goal with
    | H : forall C (pm : _ -> option C) t, _ = _ |- _ => rewrite H
    end; reflexivity.
Qed.

(** Одновременная подстановка логических имён сохраняет тот же скелет. *)
Lemma lexical_sigma_shape :
  (forall B (g : RF.goal B) sigma,
    lexical_goal_shape (RD.sigma_subst_goal sigma g) = lexical_goal_shape g) /\
  (forall B (d : RF.clause B) sigma,
    lexical_clause_shape (RD.sigma_subst_clause sigma d) = lexical_clause_shape d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl; try reflexivity;
    repeat match goal with
    | H : forall sigma, _ = _ |- _ => rewrite H
    end; reflexivity.
Qed.

(** Захватоизбегающее закрытие одной переменной сохраняет скелет тела.
    Во вложенном [GRule] используется доказанное выше сохранение при
    перестановке слоёв телескопа. *)
Lemma lexical_close_shape :
  (forall B (g : RF.goal B) x sh ms,
    lexical_goal_shape (RD.closeGen x sh ms g) = lexical_goal_shape g) /\
  (forall B (d : RF.clause B) x sh ms,
    lexical_clause_shape (RD.closeCen x sh ms d) = lexical_clause_shape d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl; try reflexivity;
    repeat rewrite (proj1 lexical_rename_open_shape);
    repeat rewrite (proj2 lexical_rename_open_shape);
    repeat match goal with
    | H : forall x sh ms, _ = _ |- _ => rewrite H
    end; reflexivity.
Qed.

(** Внешние кванторы скелета, добавленные при обобщении. *)
Fixpoint lexical_wrap_foralls (n : nat) (s : lexical_shape) : lexical_shape :=
  match n with
  | 0 => s
  | S k => LS_clause_forall (lexical_wrap_foralls k s)
  end.

(** Закрытие списка переменных добавляет только соответствующее число
    внешних всеобщих программных кванторов. *)
Lemma lexical_close_many_shape :
  forall xs B (d : RF.clause B),
  lexical_clause_shape (RD.close_many xs d) =
    lexical_wrap_foralls (length xs) (lexical_clause_shape d).
Proof.
  induction xs as [|x xs IH]; intros B d.
  - reflexivity.
  - change (LS_clause_forall
      (lexical_clause_shape (RD.close_body x (RD.close_many xs d))) =
      LS_clause_forall
        (lexical_wrap_foralls (length xs) (lexical_clause_shape d))).
    unfold RD.close_body. rewrite (proj2 lexical_close_shape).
    f_equal. apply IH.
Qed.

(** Для любой полной формулы и любых подстановок скелет конкретной
    символической производной совпадает со скелетом открытого заключения
    под конечным числом внешних всеобщих кванторов. Списки поддержки,
    захвата и области matcher влияют только на это число. *)
Theorem lexical_symbolic_derived_shape :
  forall B theta matching (env : environment B) q a d vs ctx,
  exists count,
    lexical_clause_shape (SG.symbolic_derived theta matching env q a d vs ctx) =
      lexical_wrap_foralls count (lexical_clause_shape d).
Proof.
  intros B theta matching env q a d vs ctx.
  unfold SG.symbolic_derived.
  eexists. rewrite lexical_close_many_shape.
  rewrite !(proj2 lexical_sigma_shape). reflexivity.
Qed.

(** Раскрытие любого числа типизированных имён заключения сохраняет его
    скелет независимо от выбранных термов и их числа. *)
Lemma lexical_open_telescope_clause_shape :
  forall n B dflt ts (d : RF.clause (RF.binders n B)),
  lexical_clause_shape (RuleInstantiation.open_telescope_clause dflt ts n d) =
    lexical_clause_shape d.
Proof.
  induction n as [|n IH]; intros B dflt ts d; [reflexivity|].
  cbn [RuleInstantiation.open_telescope_clause].
  rewrite IH. unfold RuleInstantiation.open_clause.
  apply (proj2 lexical_rename_open_shape).
Qed.

(** Успешная фактическая символическая подготовка связывает открытое
    заключение с исходным телескопом; полный matcher не заменяется более
    слабым отношением и его результаты не ограничиваются. *)
Lemma lexical_prepared_conclusion_shape :
  forall B old level initial (env : environment B) q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' matching,
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  lexical_clause_shape d' = lexical_clause_shape d.
Proof.
  intros B old level initial env q n a d vs a' d' matching Prepare.
  unfold symbolic_prepare in Prepare. cbn zeta in Prepare.
  match type of Prepare with
  | context [match ?result with Some _ => _ | None => _ end] =>
      destruct result eqn:Matched
  end; try discriminate.
  inversion Prepare; subst.
  apply lexical_open_telescope_clause_shape.
Qed.

(** Итог для точной производной на любом нормализуемом [mid] при успешном
    полном matcher: кроме внешних кванторов, её скелет буквально совпадает
    со скелетом исходного, ещё не раскрытого заключения [d]. *)
Theorem lexical_actual_prepared_derived_shape :
  forall B old level initial (env : environment B) q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' matching mid (Smid : store_normalizes (store mid)) ctx,
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  exists count,
    lexical_clause_shape (RD.derive_ctx mid Smid env q a' d' vs matching ctx) =
      lexical_wrap_foralls count (lexical_clause_shape d).
Proof.
  intros B old level initial env q n a d vs a' d' matching mid Smid ctx Prep.
  rewrite <- SG.symbolic_derived_derive_ctx.
  destruct (lexical_symbolic_derived_shape B
    (normal_substitution (store mid) Smid)
    (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx) as [count H].
  exists count. rewrite H.
  now rewrite (lexical_prepared_conclusion_shape B old level initial env q n
    a d vs a' d' matching Prep).
Qed.

(** Число вложенных вызовов в скелете учитывает и запросы, и посылки,
    и заключения, и продолжения, а также тела программных правил. *)
Fixpoint lexical_shape_rule_count (s : lexical_shape) : nat :=
  match s with
  | LS_atom _ | LS_eq | LS_true | LS_false | LS_fact _ => 0
  | LS_and a b | LS_or a b | LS_implies a b | LS_clause_and a b =>
      lexical_shape_rule_count a + lexical_shape_rule_count b
  | LS_exists a | LS_forall a | LS_clause_forall a | LS_clause_rule a _ =>
      lexical_shape_rule_count a
  | LS_rule q _ a d k =>
      S (lexical_shape_rule_count q + lexical_shape_rule_count a +
        lexical_shape_rule_count d + lexical_shape_rule_count k)
  end.

(** Добавленные кванторы не меняют число вызовов. *)
Lemma lexical_wrap_rule_count :
  forall n s,
  lexical_shape_rule_count (lexical_wrap_foralls n s) =
    lexical_shape_rule_count s.
Proof. induction n; intros s; simpl; auto. Qed.

(** Точная производная имеет строго меньше синтаксических [GRule], чем
    породивший вызов. Это локальное убывание по происхождению заключения,
    а не ранг вывода: обратная цепочка вправе выбрать другую формулу из
    программы и снова перейти к большему правилу. *)
Theorem lexical_actual_derived_strict_origin :
  forall B old level initial (env : environment B) q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)) k
    vs a' d' matching mid (Smid : store_normalizes (store mid)) ctx,
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  lexical_shape_rule_count
    (lexical_clause_shape (RD.derive_ctx mid Smid env q a' d' vs matching ctx)) <
  lexical_shape_rule_count (lexical_goal_shape (RF.GRule q n a d k)).
Proof.
  intros B old level initial env q n a d k vs a' d' matching mid Smid ctx Prep.
  destruct (lexical_actual_prepared_derived_shape B old level initial env q n
    a d vs a' d' matching mid Smid ctx Prep) as [count Shape].
  rewrite Shape, lexical_wrap_rule_count. simpl. lia.
Qed.



(** * Удаление повторной секвенции из ограниченного чистого вывода

    Высота ограниченного вывода — верхняя граница; всякий непосредственный
    небазовый переход строго уменьшает её. Чтобы заменить предка потомком,
    необходимо перенести меньший вывод обратно в контекст предка без
    увеличения этой границы. Обычная лемма [uniform_context_weaken_mutual]
    не содержит такой оценки. *)

(** Ослабление контекста сохраняет ту же границу высоты одновременно для
    целей и обратных цепочек. В случае всеобщей цели корректность нового
    контекста переносится через [context_weaken_wf], а при локальной
    импликации одно и то же замыкание добавляется с обеих сторон. *)
Theorem lexical_bounded_context_weaken_mutual :
  (forall h n l ctx B (env : environment B) g,
    bounded_uniform h n l ctx B env g ->
    forall target, context_weaken n l ctx target ->
      bounded_uniform h n l target B env g) /\
  (forall h n l ctx B (env : environment B) d p t,
    bounded_uniform_back h n l ctx B env d p t ->
    forall target, context_weaken n l ctx target ->
      bounded_uniform_back h n l target B env d p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - now constructor.
  - apply BU_and; [eapply H|eapply H0]; eauto.
  - apply BU_or_l. eapply H; eauto.
  - apply BU_or_r. eapply H; eauto.
  - eapply BU_exists; [exact p|]. eapply H; eauto.
  - apply BU_forall.
    + eapply context_weaken_wf; eauto.
    + exact e0.
    + exact g0.
    + eapply H. apply (context_weaken_mono n (S n) l (S l));
        [lia|lia|assumption].
  - apply BU_implies. eapply H. apply context_weaken_cons. assumption.
  - eapply BU_atom.
    + eapply (proj1 H0); eauto.
    + eapply H; eauto.
  - now constructor.
  - apply BUB_rule; [exact e0|]. eapply H; eauto.
  - apply BUB_and_l. eapply H; eauto.
  - apply BUB_and_r. eapply H; eauto.
  - eapply BUB_forall; [exact p0|]. eapply H; eauto.
Qed.

(** Конструктивный шаг удаления повторной цели: если найден подвывод той
    же формулы на меньшей высоте и его контекст можно ослабить до контекста
    предка, он сам даёт более короткий вывод предка. Окружения сравниваются
    поточечно, без равенства функций и функциональной экстенсиональности.

    Никакого алгоритма обнаружения повтора здесь не предполагается.
    Равенства границы имён и уровня существенны; при их изменении термы
    и eigen-имена могут больше не быть допустимыми. *)
Theorem lexical_erase_repeated_pure_goal :
  forall h child_height n l child_ctx parent_ctx B
    (child_env parent_env : environment B) (g : PF.goal B),
  child_height < h ->
  context_weaken n l child_ctx parent_ctx ->
  (forall x, child_env x = parent_env x) ->
  bounded_uniform child_height n l child_ctx B child_env g ->
  exists h', h' < h /\ bounded_uniform h' n l parent_ctx B parent_env g.
Proof.
  intros h child_height n l child_ctx parent_ctx B child_env parent_env g
    Smaller Weaken Env Child.
  exists child_height. split; [exact Smaller|].
  eapply (proj1 lexical_bounded_context_weaken_mutual).
  - eapply (proj1 bounded_uniform_pointwise_mutual);
      [exact Child|apply lifting_context_rel_refl|exact Env].
  - exact Weaken.
Qed.

(** То же удаление работает для повторной сфокусированной обратной
    секвенции с теми же программной формулой, предикатом и целевым термом. *)
Theorem lexical_erase_repeated_pure_back :
  forall h child_height n l child_ctx parent_ctx B
    (child_env parent_env : environment B) (d : PF.clause B) p t,
  child_height < h ->
  context_weaken n l child_ctx parent_ctx ->
  (forall x, child_env x = parent_env x) ->
  bounded_uniform_back child_height n l child_ctx B child_env d p t ->
  exists h', h' < h /\
    bounded_uniform_back h' n l parent_ctx B parent_env d p t.
Proof.
  intros h child_height n l child_ctx parent_ctx B child_env parent_env d p t
    Smaller Weaken Env Child.
  exists child_height. split; [exact Smaller|].
  eapply (proj2 lexical_bounded_context_weaken_mutual).
  - eapply (proj2 bounded_uniform_pointwise_mutual);
      [exact Child|apply lifting_context_rel_refl|exact Env].
  - exact Weaken.
Qed.

(** В частности, кратчайшая высота чистой секвенции исключает такой
    повтор: это следствие предъявленной минимальности, а не постулат
    существования разрешимого поиска минимума. *)
Corollary lexical_minimal_pure_goal_no_repeat :
  forall h n l parent_ctx B (parent_env : environment B) (g : PF.goal B),
  (forall h', h' < h -> ~ bounded_uniform h' n l parent_ctx B parent_env g) ->
  forall child_height child_ctx (child_env : environment B),
  child_height < h ->
  context_weaken n l child_ctx parent_ctx ->
  (forall x, child_env x = parent_env x) ->
  ~ bounded_uniform child_height n l child_ctx B child_env g.
Proof.
  intros h n l parent_ctx B parent_env g Minimal child_height child_ctx
    child_env Smaller Weaken Env Child.
  destruct (lexical_erase_repeated_pure_goal h child_height n l child_ctx
    parent_ctx B child_env parent_env g Smaller Weaken Env Child)
    as [h' [Lt U]].
  exact (Minimal h' Lt U).
Qed.
