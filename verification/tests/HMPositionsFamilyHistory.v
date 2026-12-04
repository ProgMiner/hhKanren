From Stdlib Require Import List Lia Arith.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Lexical.HMLexical
  HM.Lexical.HMLexicalEnvironment HM.Lexical.HMLexicalStack
  HM.Lexical.HMLexicalTelescope
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface.

Module RF := RuleFormulas.
Module SG := RulePreparationSymbolicGeneralization.

Require Import HM.Positions.HMPositionsFamily.
Require Import tests.HMPositionsIndexedHistory.
Require Import tests.HMPositionsIndexedFixedRule.
Require Import HM.Lexical.HMLexicalSuppliedFrames.
Require Rule.Preparation.RulePreparationSymbolic.
Require Import Substitution.SubstitutionCanonical.

(** * Специализации старого семейства с фиксированным корнем *)

(** Канонический вход наследуется от любого корня, включая переходы
    с произвольными допустимыми [pi] и каноническими ответами [mu]. *)
Lemma hm_family_path_input_canonical :
    forall root, hm_family_input_canonical root ->
    forall p, guided_indexed_reachable root p -> hm_family_input_canonical p.
Proof.
  intros root Canon p Reach. induction Reach.
  - exact Canon.
  - eapply hm_family_step_input_canonical; eauto.
Qed.

(** В частности, каноничность сохраняется в корневом запросе без схем. *)
Theorem hm_family_reachable_input_canonical :
    forall e t old level alpha rho,
    symbolic_canonical_shape old alpha ->
    forall p, hm_indexed_family e t old level alpha rho p ->
      hm_family_input_canonical p.
Proof.
  intros e t old level alpha rho Canon p Reach.
  eapply hm_family_path_input_canonical; [|exact Reach]. exact Canon.
Qed.

(** Начальная программа использует только пустые окружения замыканий. *)
Lemma hm_family_program_eigen_bounded : forall old level,
    hm_family_context_eigen_bounded hm_context old level.
Proof.
  intros old level. unfold hm_family_context_eigen_bounded, hm_context.
  apply Forall_forall. intros c Member.
  apply in_map_iff in Member. destruct Member as [d [Equal Program]]. subst c.
  intros key [[[] _]|Shape]. simpl in Shape.
  unfold hm_program in Program. simpl in Program.
  repeat destruct Program as [Equal|Program]; try contradiction; subst d;
    cbn [hm_supplied_binding lookup_zero lookup_succ type_int type_bool
      type_var type_lam type_app type_pair type_let hm_binding hm_lookup
      hm_typeof] in Shape; intuition discriminate.
Qed.

(** Ограниченность eigen-ключей доказана от начальной позиции для всех
    достижимых целей и обратных фокусов, без корректности типов и оценки. *)
Theorem hm_family_reachable_eigen_bounded :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_family_position_eigen_bounded p.
Proof.
  intros e t old level alpha rho p Reach.
  unfold hm_indexed_family in Reach.
  assert (Shape : hm_family_position_control p /\
    hm_family_position_eigen_bounded p).
  { induction Reach as [|parent child Path [Control Bounded] Step].
    - split; [split; [apply hm_family_program_control|exact I]|].
      split; [apply hm_family_program_eigen_bounded|intros []].
    - split.
      + eapply hm_family_step_position_control; eauto.
      + eapply hm_family_step_eigen_bounded; eauto. }
  exact (proj2 Shape).
Qed.

(** В любой достижимой позиции новый eigen-ключ [forall] отличается от
    каждого непосредственного eigen-ключа любого старого замыкания.
    Условий на типы, [rho], [alpha] и выводимость здесь нет. *)
Corollary hm_family_reachable_forall_fresh_context :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (g : RF.goal (option B)) c b key,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GForall g)) ->
    In c ctx ->
    RF.closure_env c b = EVar key ->
    key <> (old, S level).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho g c b key Reach Member Key Equal.
  pose proof (hm_family_reachable_eigen_bounded _ _ _ _ _ _ _ Reach)
    as [Context _].
  unfold hm_family_context_eigen_bounded in Context.
  apply Forall_forall with (x := c) in Context; [|exact Member].
  destruct (Context key (or_introl (ex_intro _ b Key))) as [Bound _].
  subst key. simpl in Bound. lia.
Qed.

(** Каждый переход сохраняет контекст либо добавляет ровно один новый
    кадр в его начало. В частности, выбор произвольной целевой оценки
    при запросе [rule] не перестраивает исходный контекст. *)
Lemma hm_family_step_context_prefix :
    forall parent child, guided_indexed_step parent child ->
    exists added,
      hm_family_position_context child =
        added ++ hm_family_position_context parent.
Proof.
  intros parent child Step. destruct Step; simpl;
    first [exists []; reflexivity | eexists [_]; reflexivity].
Qed.

(** В каждой достижимой позиции неизменённая программа находится в конце
    контекста, а все локальные кадры находятся перед ней. Утверждение не
    предполагает успешной типизации, даже в обратной фазе выбора клаузы. *)
Theorem hm_family_reachable_context_prefix :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    exists locals, hm_family_position_context p = locals ++ hm_context.
Proof.
  intros e t old level alpha rho p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - exists []. reflexivity.
  - destruct IHReach as [locals Context].
    destruct (hm_family_step_context_prefix _ _ H) as [added Step].
    exists (added ++ locals).
    rewrite Step, Context, app_assoc. reflexivity.
Qed.

(** История построения контекста фиксирует фактический старый контекст
    каждого символического обобщения. Пока формы активной цели отдельно
    не классифицированы, кадр импликации и заключение правила допускают
    произвольный синтаксис: это не ограничение переходов семейства. *)
Inductive hm_family_context_history : RF.context -> Prop :=
| hm_family_history_root : hm_family_context_history hm_context
| hm_family_history_implies : forall ctx B (env : environment B) d,
    hm_family_context_history ctx ->
    hm_family_context_history
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: ctx)
| hm_family_history_derived : forall ctx B (env : environment B)
    (q a : RF.goal B) (d : RF.clause B) theta matching vs,
    hm_family_context_history ctx ->
    hm_family_context_history
      ({| RF.closure_binders := B;
          RF.closure_clause :=
            SG.symbolic_derived theta matching env q a d vs ctx;
          RF.closure_env := env |} :: ctx).

(** Каждый индексированный переход сохраняет историю контекста: только
    импликация и продолжение правила добавляют кадры. *)
Lemma hm_family_step_context_history :
    forall parent child, guided_indexed_step parent child ->
    hm_family_context_history (hm_family_position_context parent) ->
    hm_family_context_history (hm_family_position_context child).
Proof.
  intros parent child Step History.
  destruct Step; simpl in *; auto using hm_family_context_history.
Qed.

(** История фактических добавлений устанавливается от корня для всех
    достижимых позиций без предположения о существовании ответов. *)
Theorem hm_family_reachable_context_history :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_family_context_history (hm_family_position_context p).
Proof.
  intros e t old level alpha rho p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - constructor.
  - eapply hm_family_step_context_history; eauto.
Qed.

(** Достижимое тело реальной клаузы [let] порождает достижимую позицию
    правила. Типовая ячейка RHS непосредственно свежа именно во входе
    этой позиции, независимо от значения целевой оценки в этой ячейке. *)
Theorem hm_family_reachable_let_fresh_rhs :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment (option (option (option (option B)))))
      old level alpha rho,
    symbolic_canonical_shape root_old root_alpha ->
    scoped_instance rho ->
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env old level alpha rho hm_indexed_let_body) ->
    let env1 := extend_environment (EVar (old, S level)) env in
    let env2 := extend_environment (LVar (S old, S level)) env1 in
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal _ ctx env2 (S (S old)) (S level) alpha rho
        (RF.GRule (typeof v5 v3 v0) 1
          (typeof v6 v4 v0) (binding_fact v2 v0)
          (typeof v4 (hcons v1 v3) v2))) /\
    alpha (S old, S level) = LVar (S old, S level) /\
    (forall x, fst x < S old ->
      ~ In (S old) (term_ids (alpha x))).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho Canon Scope Reach. cbn zeta.
  pose proof (hm_family_reachable_input_canonical e t root_old root_level
    root_alpha root_rho Canon _ Reach) as Input.
  cbn [hm_family_input_canonical] in Input.
  destruct (hm_indexed_let_fresh_rhs B ctx env old level alpha rho Input Scope)
    as [First [Second [Fresh Old]]].
  split.
  - eapply guided_indexed_reachable_step; [|exact Second].
    eapply guided_indexed_reachable_step; eauto.
  - auto.
Qed.

(** Новый ключ достижимого [forall] свеж относительно полного сырого
    локального стека. Префикс и его грамматика не постулируют вывода
    тела и используются только для связи списка ключей с контекстом. *)
Corollary hm_family_reachable_forall_fresh_raw_stack :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (g : RF.goal (option B)) names locals,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GForall g)) ->
    ctx = locals ++ hm_context ->
    hm_family_raw_fact_stack names locals ->
    ~ In (old, S level) names.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho g names locals Reach Context Stack InNames.
  pose proof (hm_family_reachable_eigen_bounded _ _ _ _ _ _ _ Reach)
    as [Bound _].
  rewrite Context in Bound.
  unfold hm_family_context_eigen_bounded in Bound.
  apply Forall_app in Bound. destruct Bound as [Local _].
  pose proof (hm_family_raw_stack_eigen_bounded _ _ Stack old level Local)
    as Names.
  apply Forall_forall with (x := (old, S level)) in Names; auto.
  simpl in Names. lia.
Qed.

(** Ключи в грамматике происхождения попарно различны. *)
Lemma hm_family_origin_keys_unique :
    forall names locals, hm_family_origin_stack names locals -> NoDup names.
Proof.
  intros names locals Origin. induction Origin; constructor; auto.
Qed.

(** Корень и все индексированно достижимые позиции имеют форму контроля.
    В частности, каждый добавляемый импликацией кадр является фактом
    [binding], а каждая фактическая производная [rule] является деревом
    фактных связываний с внешним ключом. *)
Theorem hm_family_reachable_position_control :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_family_position_control p.
Proof.
  intros e t old level alpha rho p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - split; [apply hm_family_program_control|exact I].
  - eapply hm_family_step_position_control; eauto.
Qed.

(** В любой достижимой локальной импликации добавляется именно
    мономорфный факт, а не произвольная формула или схема с телом. *)
Corollary hm_family_reachable_implies_binding :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho d k,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GImplies d k)) ->
    exists b typ, d = binding_fact (BVar b) typ.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho d k Reach.
  pose proof (hm_family_reachable_position_control _ _ _ _ _ _ _ Reach)
    as [_ [Shape _]].
  exact Shape.
Qed.

(** Подготовка любой достижимой позиции [rule] возвращает факт с ключом
    именно из внешнего окружения; фактическая производная сохраняет это
    связанное имя независимо от ответа, matcher и полного старого контекста. *)
Corollary hm_family_reachable_rule_derived_binding :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k vs a' d' matching theta,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    exists b,
      hm_binder_fact_tree b
        (SG.symbolic_derived theta (fun x => StoreImpl.lookup x matching)
          env q a' d' vs ctx).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho q n a d k vs a' d' matching theta Reach Prepare.
  pose proof (hm_family_reachable_position_control _ _ _ _ _ _ _ Reach)
    as [_ [_ [_ [b [typ Shape]]]]].
  subst d.
  destruct (hm_prepare_open_binding B env old level alpha q n a b typ
    vs a' d' matching Prepare) as [typ' Open].
  subst d'. exists b.
  apply hm_family_raw_derived_fact.
  apply hm_binding_fact_is_binder_tree.
Qed.

(** Если внешний ключ достижимого [rule] раскрывается в eigen-имя,
    фактическая производная сохраняет его при любой последующей оценке.
    Сам факт eigen-происхождения должен устанавливаться отдельно из
    расширенной формы окружения. *)
Corollary hm_family_reachable_rule_derived_eigen :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k vs a' d' matching theta,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    exists b, forall key beta,
      env b = EVar key ->
      hm_lexical_fact_tree key (solution_environment beta env)
        (marked_solution_clause beta (marked_translate_clause
          (SG.symbolic_derived theta (fun x => StoreImpl.lookup x matching)
            env q a' d' vs ctx))).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho q n a d k vs a' d' matching theta Reach Prepare.
  destruct (hm_family_reachable_rule_derived_binding
    e t root_old root_level root_alpha root_rho B ctx env old level alpha rho
    q n a d k vs a' d' matching theta Reach Prepare) as [b Fact].
  exists b. intros key beta Key.
  apply hm_binder_fact_tree_translate_solution with (b := b); auto.
  now apply hm_environment_key_solution.
Qed.

(** Усиленная форма прямого фокуса учитывает фактическое окружение.
    При существовании допускается любое значение, а всеобщий квантор
    вводит произвольный жёсткий ключ; оба способа специализации не
    предполагают успеха поиска. *)
Fixpoint hm_family_goal_eigen {B} (env : environment B)
    (g : RF.goal B) : Prop :=
  (match g in RF.goal C return environment C -> Prop with
  | RF.GAnd a b | RF.GOr a b =>
      fun e => hm_family_goal_eigen e a /\ hm_family_goal_eigen e b
  | RF.GExists a =>
      fun e => forall w, hm_family_goal_eigen (extend_environment w e) a
  | RF.GForall a =>
      fun e => forall key, hm_family_goal_eigen
        (extend_environment (EVar key) e) a
  | RF.GImplies d k =>
      fun e =>
      (exists b typ key, d = binding_fact (BVar b) typ /\
        e b = EVar key) /\ hm_family_goal_eigen e k
  | RF.GRule q n a d k =>
      fun e => hm_family_goal_eigen e q /\ hm_family_goal_eigen e k /\
      exists b typ key,
        d = binding_fact (BVar (RuleFormulas.binders_outer n b)) typ /\
        e b = EVar key
  | _ => fun _ => True
  end) env.

(** Обратная форма контролирует окружение каждого тела и допускает
    произвольную специализацию программного квантора. *)
Fixpoint hm_family_clause_eigen {B} (env : environment B)
    (d : RF.clause B) : Prop :=
  (match d in RF.clause C return environment C -> Prop with
  | RF.DAtom _ _ => fun _ => True
  | RF.DImplies g _ _ => fun e => hm_family_goal_eigen e g
  | RF.DForall a =>
      fun e => forall w, hm_family_clause_eigen (extend_environment w e) a
  | RF.DAnd a b =>
      fun e => hm_family_clause_eigen e a /\ hm_family_clause_eigen e b
  end) env.

(** Фактное дерево не вызывает цели при обратном фокусе и удовлетворяет
    усиленному условию при любом окружении. *)
Lemma hm_family_fact_clause_eigen :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d ->
    forall env, hm_family_clause_eigen env d.
Proof.
  intros B d. induction d; intros b Fact env; simpl in *; auto.
  - contradiction.
  - intros w. apply IHd with (b := Some b). exact Fact.
  - destruct Fact. split; eauto.
Qed.

(** Совместное условие стека и активного фокуса учитывает собственное
    окружение каждого замыкания, а не окружение вызывающего атома. *)
Definition hm_family_position_eigen (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx env _ _ _ _ g =>
      Forall (fun c => hm_family_clause_eigen
        (RF.closure_env c) (RF.closure_clause c)) ctx /\
      hm_family_goal_eigen env g
  | Guided_indexed_back _ ctx env _ _ _ _ d _ _ =>
      Forall (fun c => hm_family_clause_eigen
        (RF.closure_env c) (RF.closure_clause c)) ctx /\
      hm_family_clause_eigen env d
  end.

(** Каждая статическая HM-клауза имеет усиленную форму для своего
    закрытого окружения, включая все специализации её кванторов. *)
Lemma hm_family_program_eigen :
    Forall (fun c => hm_family_clause_eigen
      (RF.closure_env c) (RF.closure_clause c)) hm_context.
Proof.
  unfold hm_context, hm_program.
  cbn [hm_family_clause_eigen hm_family_goal_eigen lookup_zero lookup_succ
    type_int type_bool type_var type_lam type_app type_pair type_let].
  repeat constructor; simpl; try exact I;
    repeat intro; repeat split; try exact I;
    repeat eexists; reflexivity.
Qed.

(** При символическом продолжении [rule] применяется результат открытия
    фактического заключения; при выборе клаузы берётся её собственное
    окружение. Ни один переход не требует производительности запроса. *)
Theorem hm_family_step_position_eigen :
    forall parent child, guided_indexed_step parent child ->
    hm_family_position_eigen parent -> hm_family_position_eigen child.
Proof.
  intros parent child Step. destruct Step; cbn [hm_family_position_eigen];
    intros [Context Focus]; simpl in *; try tauto.
  - split; [exact Context|]. apply Focus.
  - split; [exact Context|]. apply Focus.
  - destruct Focus as [[b [typ [key [Shape Key]]]] Goal]. subst d.
    split; [constructor; simpl; auto|exact Goal].
  - split; [exact Context|].
    apply Forall_forall with
      (x := {| RF.closure_binders := C; RF.closure_clause := d;
               RF.closure_env := ce |}) in Context; auto.
  - split; [exact Context|]. apply Focus.
  - destruct Focus as [Query [Continue [b [typ [key [Shape Key]]]]]].
    subst d.
    destruct (hm_prepare_open_binding B env old l alpha q n a b typ
      vs a' d' matching H0) as [typ' Prepared].
    subst d'. split; [|exact Continue].
    constructor; [|exact Context].
    simpl. apply hm_family_fact_clause_eigen with (b := b).
    apply hm_family_raw_derived_fact.
    apply hm_binding_fact_is_binder_tree.
Qed.

(** Все достижимые прямые и обратные фокусы имеют eigen-происхождение
    ключей локальной импликации и заключения [rule]. *)
Theorem hm_family_reachable_position_eigen :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_family_position_eigen p.
Proof.
  intros e t old level alpha rho p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - split; [apply hm_family_program_eigen|exact I].
  - eapply hm_family_step_position_eigen; eauto.
Qed.

(** Ключ каждой достижимой локальной импликации действительно жёсткий
    в её собственном окружении, а не просто внешнее связанное имя. *)
Corollary hm_family_reachable_implies_eigen :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho d k,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GImplies d k)) ->
    exists b typ key, d = binding_fact (BVar b) typ /\ env b = EVar key.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho d k Reach.
  pose proof (hm_family_reachable_position_eigen _ _ _ _ _ _ _ Reach)
    as [_ [Shape _]].
  exact Shape.
Qed.

(** Для каждого достижимого [rule] подготовка и фактическое обобщение
    сохраняют жёсткий ключ, существование которого выведено индукцией
    по достижимости. Оценка [beta] совершенно произвольна. *)
Corollary hm_family_reachable_rule_derived_actual_eigen :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k vs a' d' matching theta,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    RulePreparationSymbolic.symbolic_prepare old level alpha env q n a d =
      Some (vs, a', d', matching) ->
    exists key, forall beta,
      hm_lexical_fact_tree key (solution_environment beta env)
        (marked_solution_clause beta (marked_translate_clause
          (SG.symbolic_derived theta (fun x => StoreImpl.lookup x matching)
            env q a' d' vs ctx))).
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho q n a d k vs a' d' matching theta Reach Prepare.
  pose proof (hm_family_reachable_position_eigen _ _ _ _ _ _ _ Reach)
    as [_ [_ [_ [b [typ [key [Shape Key]]]]]]].
  subst d. exists key. intros beta.
  eapply hm_prepared_binding_derived_lexical; eauto.
Qed.

(** Свежесть ключа в точке вставки выводится от корня совместно с
    ограниченностью идентификаторов на всех достижимых путях. *)
Theorem hm_family_reachable_position_fresh :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_family_position_fresh p.
Proof.
  intros e t old level alpha rho p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - split; [apply hm_family_program_fresh|exact I].
  - eapply hm_family_step_position_fresh; [exact H| |exact IHReach].
    eapply hm_family_reachable_eigen_bounded. exact Reach.
Qed.

(** Ключ кадра импликации свеж относительно ключей замыканий перед
    вставкой: учитываются непосредственные значения окружений
    и буквальные головы предоставленных схем. Вложенные в произвольные
    термы вхождения ключа здесь не проверяются. *)
Corollary hm_family_reachable_implies_fresh :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho d k,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GImplies d k)) ->
    exists b typ key, d = binding_fact (BVar b) typ /\
      env b = EVar key /\ hm_family_context_key_fresh ctx key.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho d k Reach.
  pose proof (hm_family_reachable_position_fresh _ _ _ _ _ _ _ Reach)
    as [_ [Shape _]].
  exact Shape.
Qed.

(** Ключ заключения достижимого [rule] также свеж относительно ключей
    замыканий. Это свойство сырой позиции, а не утверждение об образах
    целевой подстановки запроса. *)
Corollary hm_family_reachable_rule_fresh :
    forall e t root_old root_level root_alpha root_rho
      B ctx (env : environment B) old level alpha rho
      (q : RF.goal B) n (a : RF.goal (RF.binders n B))
      (d : RF.clause (RF.binders n B)) k,
    hm_indexed_family e t root_old root_level root_alpha root_rho
      (Guided_indexed_goal B ctx env old level alpha rho (RF.GRule q n a d k)) ->
    exists b typ key,
      d = binding_fact (BVar (RuleFormulas.binders_outer n b)) typ /\
      env b = EVar key /\ hm_family_context_key_fresh ctx key.
Proof.
  intros e t root_old root_level root_alpha root_rho B ctx env old level
    alpha rho q n a d k Reach.
  pose proof (hm_family_reachable_position_fresh _ _ _ _ _ _ _ Reach)
    as [_ [_ [_ Shape]]].
  exact Shape.
Qed.

(** Позиция хранит упорядоченный префикс над статической программой:
    мономорфные λ-факты, точные производные [let] и предоставленные кадры. *)
Definition hm_family_position_origin (p : guided_indexed_position) : Prop :=
  exists names locals,
    hm_family_position_context p = locals ++ hm_context /\
    hm_family_origin_stack names locals.

(** При каждом переходе новая импликация или производная добавляется
    перед прежним стеком. Ключ свеж именно относительно всего прежнего
    контекста, а производная вычислена с этим контекстом без замены. *)
Lemma hm_family_step_position_origin :
    forall parent child, guided_indexed_step parent child ->
    hm_family_position_fresh parent ->
    hm_family_position_origin parent -> hm_family_position_origin child.
Proof.
  intros parent child Step Fresh [names [locals [Context Origin]]].
  destruct Step; cbn [hm_family_position_fresh hm_family_position_context] in *;
    try solve [exists names, locals; auto].
  - destruct Fresh as [_ [[b [typ [key [Shape [Key NotIn]]]]] _]].
    subst d.
    exists (key :: names),
      ({| RF.closure_binders := B;
          RF.closure_clause := binding_fact (BVar b) typ;
          RF.closure_env := env |} :: locals).
    split; [simpl; now rewrite Context|].
    apply hm_family_origin_lambda; auto.
    eapply hm_family_context_fresh_raw_stack; eauto using hm_family_origin_is_raw.
  - destruct Fresh as [_ [_ [_ [b [typ [key [Shape [Key NotIn]]]]]]]].
    subst d.
    destruct (hm_prepare_open_binding B env old l alpha q n a b typ
      vs a' d' matching H0) as [typ' Prepared].
    subst d'.
    exists (key :: names),
      ({| RF.closure_binders := B;
          RF.closure_clause := SG.symbolic_derived mu
            (fun x => StoreImpl.lookup x matching) env q a'
            (binding_fact (BVar b) typ') vs ctx;
          RF.closure_env := env |} :: locals).
    split; [simpl; now rewrite Context|].
    rewrite Context.
    eapply hm_family_origin_let; eauto using hm_binding_fact_is_binder_tree.
    eapply hm_family_context_fresh_raw_stack; eauto using hm_family_origin_is_raw.
Qed.

(** Все достижимые позиции имеют упорядоченный стек с точным
    происхождением каждого кадра и попарно свежими eigen-ключами. *)
Theorem hm_family_reachable_position_origin :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_family_position_origin p.
Proof.
  intros e t old level alpha rho p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - exists [], []. split; [reflexivity|constructor].
  - eapply hm_family_step_position_origin; [exact H| |exact IHReach].
    eapply hm_family_reachable_position_fresh. exact Reach.
Qed.

(** Для любой достижимой позиции и любой оценки локальная часть решённого
    контекста является лексическим стеком с попарно различными ключами.
    Статическая программа остаётся точным хвостом. *)
Corollary hm_family_reachable_solved_lexical_stack :
    forall e t old level alpha rho p beta,
    hm_indexed_family e t old level alpha rho p ->
    exists names locals,
      marked_solution_context beta
        (marked_translate_context (hm_family_position_context p)) =
        locals ++ marked_solution_context beta
          (marked_translate_context hm_context) /\
      hm_lexical_stack_incl names locals /\ NoDup names.
Proof.
  intros e t old level alpha rho p beta Reach.
  destruct (hm_family_reachable_position_origin _ _ _ _ _ _ _ Reach)
    as [names [raw [Context Origin]]].
  exists names.
  exists (marked_solution_context beta (marked_translate_context raw)).
  split.
  - rewrite Context.
    unfold marked_solution_context, marked_translate_context.
    now rewrite !map_app.
  - split.
    + now apply hm_family_origin_after_solution.
    + now apply hm_family_origin_keys_unique with (locals := raw).
Qed.
