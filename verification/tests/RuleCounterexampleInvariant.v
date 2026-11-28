From Stdlib Require Import List PeanoNat.
Import ListNotations.
Require Rule.RuleTranslationContext.
Require Import Terms Store Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformObservations
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module RSound := RuleTranslationContext.

(** * Замкнутый пример с локально вводимым законом

    Предикаты [0], [1], [2] обозначают соответственно [M], [P], [T].
    Связанное имя правила представлено [None] единственного слоя
    телескопа, а не свободной логической переменной. *)

(** Посылка [M(t) => T(0)] над произвольным типом имён. *)
Definition ci_a {B} (t : term B) : RF.goal B :=
  RF.GImplies (RF.DAtom 0 t) (RF.GAtom 2 (Cst 0)).

(** Правило [R] с одним типизированным связанным именем. *)
Definition ci_rule : RF.goal Empty_set :=
  RF.GRule (ci_a (Cst 0)) 1 (ci_a (BVar None))
    (RF.DAtom 1 (BVar None)) (RF.GAtom 2 (Cst 0)).

(** Программная формула [C]; её конечное тело содержит [R]. *)
Definition ci_clause : RF.clause Empty_set :=
  RF.DImplies
    (RF.GOr (RF.GAtom 0 (Cst 0))
      (RF.GOr (RF.GAtom 0 (Cst 1))
        (RF.GOr (RF.GAtom 1 (Cst 1)) ci_rule)))
    2 (Cst 0).

(** Начальная программа состоит из единственного замкнутого замыкания. *)
Definition ci_program : RF.context :=
  [{| RF.closure_binders := Empty_set; RF.closure_clause := ci_clause;
      RF.closure_env := closed_environment |}].

(** Факт [P] под произвольным конечным числом кванторов. *)
Inductive ci_p_spine : forall B, RF.clause B -> Prop :=
| ci_p_fact : forall B (t : term B), ci_p_spine B (RF.DAtom 1 t)
| ci_p_forall : forall B (d : RF.clause (option B)),
    ci_p_spine (option B) d -> ci_p_spine B (RF.DForall d).

(** Подстановка свободных переменных сохраняет предикат и кванторы. *)
Lemma ci_p_spine_subst : forall B (d : RF.clause B),
  ci_p_spine B d -> forall sigma,
  ci_p_spine B (RD.sigma_subst_clause sigma d).
Proof.
  intros B d H. induction H; intro sigma; simpl; constructor; auto.
Qed.

(** Все предикаты, доступные как головы чистой программной формулы. *)
Fixpoint ci_pure_heads {B} (d : PF.clause B) : list nat :=
  match d with
  | PF.DAtom p _ | PF.DImplies _ p _ => [p]
  | PF.DForall body => ci_pure_heads body
  | PF.DAnd a b => ci_pure_heads a ++ ci_pure_heads b
  end.

(** Обратный вывод может выбрать только предикат из списка голов. *)
Lemma ci_back_head : forall bound level ctx B (env : environment B)
    (d : PF.clause B) p t,
  uniform_back bound level ctx B env d p t -> In p (ci_pure_heads d).
Proof.
  intros bound level ctx B env d p t H.
  induction H; simpl; auto using in_or_app.
Qed.

(** Подстановка решения не меняет список голов чистой формулы. *)
Lemma ci_solution_heads : forall B (d : PF.clause B) rho,
  ci_pure_heads (solution_clause rho d) = ci_pure_heads d.
Proof.
  fix IH 2. intros B d rho. destruct d; simpl; try reflexivity.
  - apply IH.
  - now rewrite !IH.
Qed.

(** Факт [P] под любым числом кванторов не имеет головы [T]. *)
Lemma ci_p_spine_heads : forall B (d : RF.clause B),
  ci_p_spine B d -> ci_pure_heads (RT.translate_clause d) = [1].
Proof.
  intros B d H. induction H; simpl; auto.
Qed.

(** После произвольной подстановки факт [P] также не имеет головы [T]. *)
Lemma ci_p_spine_solution_heads : forall B (d : RF.clause B) rho,
  ci_p_spine B d ->
  ci_pure_heads (solution_clause rho (RT.translate_clause d)) = [1].
Proof.
  intros. rewrite ci_solution_heads. now apply ci_p_spine_heads.
Qed.

(** Если гипотетический запрос [A(0)] выводим, исходный контекст
    содержит замыкание с головой [T]; добавленный факт [M(0)] не подходит. *)
Lemma ci_query_requires_t_head : forall bound level ctx B
    (env : environment B),
  uniform bound level ctx B env (RT.translate_goal (ci_a (Cst 0))) ->
  exists c, In c ctx /\ In 2 (ci_pure_heads (PF.closure_clause c)).
Proof.
  intros bound level ctx B env H.
  apply uniform_implies_observation in H.
  cbn [ci_a RT.translate_goal] in H.
  apply herbrand_uniform_atomic_back in H.
  simpl in H.
  destruct H as [c [[E|Member] Back]].
  - subst c. apply ci_back_head in Back. simpl in Back. intuition discriminate.
  - exists c. split; [exact Member|].
    now apply ci_back_head in Back.
Qed.

(** Закрытие одного имени сохраняет предикат и кванторы. *)
Lemma ci_p_spine_close : forall B (d : RF.clause B),
  ci_p_spine B d -> forall x sh ms,
  ci_p_spine (option B) (RD.closeCen x sh ms d).
Proof.
  intros B d H. induction H; intros x sh ms; simpl; constructor; auto.
Qed.

(** Одновременное закрытие добавляет только кванторы над фактом [P]. *)
Lemma ci_p_spine_close_many : forall xs B (d : RF.clause B),
  ci_p_spine B d -> ci_p_spine B (RD.close_many xs d).
Proof.
  induction xs as [|x xs IH]; intros B d H.
  - exact H.
  - cbn [RD.close_many fold_right].
    constructor. unfold RD.close_body.
    apply ci_p_spine_close. now apply IH.
Qed.

(** Любая символическая производная заключения с головой [P] сохраняет
    эту форму независимо от matcher, окружения, контекста и подстановки. *)
Lemma ci_derived_p_spine : forall B theta matching (env : environment B)
    q a (d : RF.clause B) vs ctx,
  ci_p_spine B d ->
  ci_p_spine B (SG.symbolic_derived theta matching env q a d vs ctx).
Proof.
  intros B theta matching env q a d vs ctx H.
  unfold SG.symbolic_derived.
  apply ci_p_spine_close_many.
  apply ci_p_spine_subst. now apply ci_p_spine_subst.
Qed.

(** Успешная подготовка правила раскрывает заключение в факт [P];
    значение открытого терма и содержимое matcher не ограничиваются. *)
Lemma ci_prepared_conclusion : forall old level initial
    (env : environment Empty_set) vs a d matching,
  symbolic_prepare old level initial env (ci_a (Cst 0)) 1
    (ci_a (BVar None)) (RF.DAtom 1 (BVar None)) =
      Some (vs, a, d, matching) ->
  ci_p_spine Empty_set d.
Proof.
  intros old level initial env vs a d matching H.
  unfold symbolic_prepare in H. cbn zeta in H.
  match type of H with
  | context [match ?result with Some _ => _ | None => _ end] =>
      destruct result eqn:Matched
  end; try discriminate.
  inversion H; subst.
  cbn [RuleInstantiation.open_telescope_clause RuleInstantiation.open_clause
    RuleInstantiation.rename_open_clause].
  constructor.
Qed.

(** Независимо от окружения и терма назначения производная с головой [P]
    не может быть выбрана обратной цепочкой для атома [T]. *)
Lemma ci_p_spine_no_t : forall B (d : RF.clause B),
  ci_p_spine B d -> forall rho bound level ctx
    (env : environment B) t,
  ~ uniform_back bound level ctx B env
      (solution_clause rho (RT.translate_clause d)) 2 t.
Proof.
  intros B d Shape rho bound level ctx env t Back.
  apply ci_back_head in Back.
  rewrite (ci_p_spine_solution_heads B d rho Shape) in Back.
  simpl in Back. intuition discriminate.
Qed.

(** Любая успешно подготовленная символическая производная данного
    правила исключена из обратной цепочки для [T], включая произвольные
    число кванторов и последующую подстановку решения. *)
Lemma ci_prepared_derived_no_t :
  forall old level initial (env : environment Empty_set) vs a d matching
    theta ctx rho bound proof_level pure_ctx
    (pure_env : environment Empty_set) t,
  symbolic_prepare old level initial env (ci_a (Cst 0)) 1
    (ci_a (BVar None)) (RF.DAtom 1 (BVar None)) =
      Some (vs, a, d, matching) ->
  ~ uniform_back bound proof_level pure_ctx Empty_set pure_env
      (solution_clause rho
        (RT.translate_clause
          (SG.symbolic_derived theta
            (fun x => StoreImpl.lookup x matching) env (ci_a (Cst 0))
            a d vs ctx))) 2 t.
Proof.
  intros old level initial env vs a d matching theta ctx rho bound proof_level
    pure_ctx pure_env t Prepare.
  apply ci_p_spine_no_t.
  apply ci_derived_p_spine.
  eapply ci_prepared_conclusion; exact Prepare.
Qed.

(** Вычислимый признак факта [P] под всеобщими кванторами. *)
Fixpoint ci_p_spine_test {B} (d : RF.clause B) : bool :=
  match d with
  | RF.DAtom p _ => Nat.eqb p 1
  | RF.DForall body => ci_p_spine_test body
  | _ => false
  end.

(** Проверка распознаёт доказанную индуктивную форму. *)
Lemma ci_p_spine_test_sound : forall B (d : RF.clause B),
  ci_p_spine B d -> ci_p_spine_test d = true.
Proof.
  intros B d Shape. induction Shape; simpl; auto.
Qed.

(** Проверка не принимает иных формул: из неё восстанавливается
    индуктивная форма независимо от типа связанных имён. *)
Lemma ci_p_spine_test_complete : forall B (d : RF.clause B),
  ci_p_spine_test d = true -> ci_p_spine B d.
Proof.
  fix IH 2. intros B d H.
  destruct d; simpl in H; try discriminate.
  - apply Nat.eqb_eq in H. subst. constructor.
  - constructor. now apply IH.
Qed.

(** Признак на объединении категорий формул не требует равенства типов. *)
Definition ci_p_symbolic_test (f : symbolic_formula) : bool :=
  match f with
  | Symbolic_goal _ _ => false
  | Symbolic_clause _ d => ci_p_spine_test d
  end.

(** Подформула производной формы [P] имеет ту же вычислимую форму;
    случай [DForall] снимает один слой, не отождествляя типы имён. *)
Lemma ci_p_symbolic_child : forall parent child,
  symbolic_child parent child ->
  ci_p_symbolic_test parent = true -> ci_p_symbolic_test child = true.
Proof.
  intros parent child Child. destruct Child; simpl; try discriminate; auto.
Qed.

(** Производная после успешной подготовки удовлетворяет вычислимому
    признаку и потому сохраняет его для всех непосредственных подформул. *)
Lemma ci_prepared_derived_child : forall old level initial
    (env : environment Empty_set) vs a d matching theta ctx child,
  symbolic_prepare old level initial env (ci_a (Cst 0)) 1
    (ci_a (BVar None)) (RF.DAtom 1 (BVar None)) =
      Some (vs, a, d, matching) ->
  symbolic_child
    (Symbolic_clause Empty_set
      (SG.symbolic_derived theta
        (fun x => StoreImpl.lookup x matching) env (ci_a (Cst 0))
        a d vs ctx)) child ->
  ci_p_symbolic_test child = true.
Proof.
  intros old level initial env vs a d matching theta ctx child Prep Child.
  eapply ci_p_symbolic_child; [exact Child|].
  simpl. apply ci_p_spine_test_sound.
  apply ci_derived_p_spine.
  eapply ci_prepared_conclusion; exact Prep.
Qed.

(** Исходное конечное дерево подформул без добавления производных. *)
Inductive ci_source : symbolic_formula -> Prop :=
| ci_source_rule : ci_source (Symbolic_goal Empty_set ci_rule)
| ci_source_clause : ci_source (Symbolic_clause Empty_set ci_clause)
| ci_source_child : forall parent child,
    ci_source parent -> symbolic_child parent child -> ci_source child.

(** Вычисляемый список непосредственных подформул. *)
Definition ci_children (f : symbolic_formula) : list symbolic_formula :=
  match f with
  | Symbolic_goal _ g =>
      match g with
      | RF.GAnd a b | RF.GOr a b => [Symbolic_goal _ a; Symbolic_goal _ b]
      | RF.GExists a | RF.GForall a => [Symbolic_goal _ a]
      | RF.GImplies d a => [Symbolic_clause _ d; Symbolic_goal _ a]
      | RF.GRule q _ a d k =>
          [Symbolic_goal _ q; Symbolic_goal _ a; Symbolic_clause _ d;
           Symbolic_goal _ k]
      | _ => []
      end
  | Symbolic_clause _ d =>
      match d with
      | RF.DImplies g _ _ => [Symbolic_goal _ g]
      | RF.DForall a => [Symbolic_clause _ a]
      | RF.DAnd a b => [Symbolic_clause _ a; Symbolic_clause _ b]
      | _ => []
      end
  end.

(** Индуктивное отношение подформулы включено в вычисляемый список. *)
Lemma ci_child_in_children : forall parent child,
  symbolic_child parent child -> In child (ci_children parent).
Proof. intros parent child H. destruct H; simpl; auto. Qed.

(** Все элементы исходного дерева перечислены явно, включая два типа
    связанных имён у посылок. *)
Definition ci_source_nodes : list symbolic_formula :=
  [Symbolic_goal Empty_set ci_rule;
   Symbolic_clause Empty_set ci_clause;
   Symbolic_goal Empty_set (ci_a (Cst 0));
   Symbolic_goal (option Empty_set) (ci_a (BVar None));
   Symbolic_clause (option Empty_set) (RF.DAtom 1 (BVar None));
   Symbolic_goal Empty_set (RF.GAtom 2 (Cst 0));
   Symbolic_goal (option Empty_set) (RF.GAtom 2 (Cst 0));
   Symbolic_clause Empty_set (RF.DAtom 0 (Cst 0));
   Symbolic_clause (option Empty_set) (RF.DAtom 0 (BVar None));
   Symbolic_goal Empty_set
     (RF.GOr (RF.GAtom 0 (Cst 0))
       (RF.GOr (RF.GAtom 0 (Cst 1))
         (RF.GOr (RF.GAtom 1 (Cst 1)) ci_rule)));
   Symbolic_goal Empty_set
     (RF.GOr (RF.GAtom 0 (Cst 1))
       (RF.GOr (RF.GAtom 1 (Cst 1)) ci_rule));
   Symbolic_goal Empty_set (RF.GOr (RF.GAtom 1 (Cst 1)) ci_rule);
   Symbolic_goal Empty_set (RF.GAtom 0 (Cst 0));
   Symbolic_goal Empty_set (RF.GAtom 0 (Cst 1));
   Symbolic_goal Empty_set (RF.GAtom 1 (Cst 1))].

(** Явный конечный список замкнут относительно взятия подформул. *)
Lemma ci_source_nodes_closed : forall f child,
  In f ci_source_nodes -> symbolic_child f child ->
  In child ci_source_nodes.
Proof.
  intros f child Member Child.
  apply ci_child_in_children in Child.
  unfold ci_source_nodes in Member.
  repeat destruct Member as [E|Member]; try contradiction;
    subst f; cbn [ci_children ci_rule ci_clause ci_a] in Child;
    repeat destruct Child as [E|Child]; try contradiction;
    subst child; unfold ci_source_nodes, ci_rule, ci_clause, ci_a;
    simpl; auto 30.
Qed.

(** Индуктивное исходное дерево не содержит других узлов. *)
Lemma ci_source_nodes_complete : forall f,
  ci_source f -> In f ci_source_nodes.
Proof.
  intros f Source. induction Source.
  - unfold ci_source_nodes. simpl; auto.
  - unfold ci_source_nodes. simpl; auto.
  - eapply ci_source_nodes_closed; eauto.
Qed.

(** Для узла-правила утверждается равенство упакованных формул,
    без отдельного принципа единственности равенств типов. *)
Definition ci_rule_exact (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal _ (RF.GRule _ _ _ _ _) =>
      f = Symbolic_goal Empty_set ci_rule
  | _ => True
  end.

(** Единственная исходная подформула с внешним [GRule] — само [R]. *)
Lemma ci_source_rule_exact : forall f, ci_source f -> ci_rule_exact f.
Proof.
  intros f Source. apply ci_source_nodes_complete in Source.
  unfold ci_source_nodes in Source.
  repeat destruct Source as [E|Source]; try contradiction;
    subst f; reflexivity.
Qed.

(** Единственная оставляемая здесь предпосылка о конечном исходном дереве:
    заключение любой успешно подготовленной исходной rule-подформулы
    является фактом [P] под кванторами. *)
Definition ci_source_prepared_p : Prop :=
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k (env : environment B)
    old level initial vs a' d' matching,
  ci_source (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  ci_p_spine B d'.

(** Переименование и открытие имён сохраняет структуру факта [P]. *)
Lemma ci_p_spine_rename_open : forall B (d : RF.clause B),
  ci_p_spine B d -> forall C (pm : B -> option C) t,
  ci_p_spine C (RuleInstantiation.rename_open_clause pm t d).
Proof.
  intros B d Shape. induction Shape; intros C pm value; simpl; constructor; auto.
Qed.

(** Открытие произвольного телескопа сохраняет эту структуру. *)
Lemma ci_p_spine_open_telescope : forall n B
    (d : RF.clause (RF.binders n B)) dflt ts,
  ci_p_spine (RF.binders n B) d ->
  ci_p_spine B (RuleInstantiation.open_telescope_clause dflt ts n d).
Proof.
  induction n as [|n IH]; intros B d dflt ts Shape; simpl.
  - exact Shape.
  - apply IH. unfold RuleInstantiation.open_clause.
    now apply ci_p_spine_rename_open.
Qed.

(** Рекурсивная проверка: заключение каждого вложенного [GRule] имеет
    форму факта [P] под кванторами. *)
Fixpoint ci_rules_p_goal {B} (g : RF.goal B) : bool :=
  match g with
  | RF.GAnd a b | RF.GOr a b =>
      ci_rules_p_goal a && ci_rules_p_goal b
  | RF.GExists a | RF.GForall a => ci_rules_p_goal a
  | RF.GImplies d a => ci_rules_p_clause d && ci_rules_p_goal a
  | RF.GRule q _ a d k =>
      ci_p_spine_test d && ci_rules_p_goal q && ci_rules_p_goal a &&
        ci_rules_p_clause d && ci_rules_p_goal k
  | _ => true
  end
with ci_rules_p_clause {B} (d : RF.clause B) : bool :=
  match d with
  | RF.DAtom _ _ => true
  | RF.DImplies g _ _ => ci_rules_p_goal g
  | RF.DForall a => ci_rules_p_clause a
  | RF.DAnd a b => ci_rules_p_clause a && ci_rules_p_clause b
  end.

(** Проверка на объединении типов целей и программных формул. *)
Definition ci_rules_p_formula (f : symbolic_formula) : bool :=
  match f with
  | Symbolic_goal _ g => ci_rules_p_goal g
  | Symbolic_clause _ d => ci_rules_p_clause d
  end.

(** Любая непосредственная подформула сохраняет рекурсивную проверку. *)
Lemma ci_rules_p_child : forall parent child,
  symbolic_child parent child ->
  ci_rules_p_formula parent = true -> ci_rules_p_formula child = true.
Proof.
  intros parent child Child. destruct Child; simpl;
    repeat rewrite Bool.andb_true_iff; tauto.
Qed.

(** В исходном дереве заключение каждого правила имеет форму [P]. *)
Lemma ci_source_rules_p : forall f, ci_source f ->
  ci_rules_p_formula f = true.
Proof.
  intros f Source. induction Source.
  - reflexivity.
  - reflexivity.
  - eapply ci_rules_p_child; eauto.
Qed.

(** Из рекурсивной проверки и фактической подготовки следует проверка
    заключения после раскрытия произвольного числа связанных имён. *)
Lemma ci_source_prepared_p_proof : ci_source_prepared_p.
Proof.
  unfold ci_source_prepared_p.
  intros B q n a d k env old level initial vs a' d' matching Source Prepare.
  pose proof (ci_source_rules_p _ Source) as Shape.
  simpl in Shape.
  repeat rewrite Bool.andb_true_iff in Shape.
  assert (P : ci_p_spine (RF.binders n B) d).
  { apply ci_p_spine_test_complete. tauto. }
  unfold symbolic_prepare in Prepare. cbn zeta in Prepare.
  match type of Prepare with
  | context [match ?result with Some _ => _ | None => _ end] =>
      destruct result eqn:Matched
  end; try discriminate.
  inversion Prepare; subst.
  now apply ci_p_spine_open_telescope.
Qed.

(** При указанной проверке конечного дерева вся символическая достижимость
    разделяется на исходные подформулы и [P]-производные с их подформулами.
    Никакое равенство типов связующих в индукции не используется. *)
Lemma ci_reachable_source_or_p :
  ci_source_prepared_p ->
  forall f, symbolic_reachable ci_rule ci_program f ->
  ci_source f \/ ci_p_symbolic_test f = true.
Proof.
  intros Prepared f Reach.
  induction Reach.
  - left. constructor.
  - simpl in H. destruct H as [E|[]]. subst c. left. constructor.
  - destruct IHReach as [Source|P].
    + left. eapply ci_source_child; [exact Source|eassumption].
    + right. eapply ci_p_symbolic_child; eauto.
  - destruct IHReach as [Source|P].
    + right. simpl. apply ci_p_spine_test_sound.
      apply ci_derived_p_spine.
      eapply Prepared; eauto.
    + discriminate P.
Qed.

(** В символическом замыкании новое правило не возникает: каждый [GRule]
    уже содержится в исходном дереве. *)
Lemma ci_reachable_rule_source : ci_source_prepared_p ->
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k,
  symbolic_reachable ci_rule ci_program
    (Symbolic_goal B (RF.GRule q n a d k)) ->
  ci_source (Symbolic_goal B (RF.GRule q n a d k)).
Proof.
  intros Prepared B q n a d k Reach.
  destruct (ci_reachable_source_or_p Prepared _ Reach) as [Source|P].
  - exact Source.
  - discriminate P.
Qed.

(** Замыкание с головой [T] тоже обязано происходить из исходного дерева:
    производные и их подформулы имеют только голову [P]. *)
Lemma ci_reachable_t_source : ci_source_prepared_p ->
  forall B (d : RF.clause B),
  symbolic_reachable ci_rule ci_program (Symbolic_clause B d) ->
  In 2 (ci_pure_heads (RT.translate_clause d)) ->
  ci_source (Symbolic_clause B d).
Proof.
  intros Prepared B d Reach Head.
  destruct (ci_reachable_source_or_p Prepared _ Reach) as [Source|P].
  - exact Source.
  - simpl in P.
    apply ci_p_spine_test_complete in P.
    apply ci_p_spine_heads in P.
    rewrite P in Head. simpl in Head. intuition discriminate.
Qed.

(** Безусловная классификация достижимости после проверки исходного дерева. *)
Lemma ci_reachable_classification : forall f,
  symbolic_reachable ci_rule ci_program f ->
  ci_source f \/ ci_p_symbolic_test f = true.
Proof.
  apply ci_reachable_source_or_p, ci_source_prepared_p_proof.
Qed.

(** Всякое достижимое правило лежит в исходном дереве. *)
Lemma ci_all_reachable_rules_source :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k,
  symbolic_reachable ci_rule ci_program
    (Symbolic_goal B (RF.GRule q n a d k)) ->
  ci_source (Symbolic_goal B (RF.GRule q n a d k)).
Proof.
  apply ci_reachable_rule_source, ci_source_prepared_p_proof.
Qed.

(** Всякая достижимая программная формула с головой [T] лежит
    в исходном дереве. *)
Lemma ci_all_reachable_t_source : forall B (d : RF.clause B),
  symbolic_reachable ci_rule ci_program (Symbolic_clause B d) ->
  In 2 (ci_pure_heads (RT.translate_clause d)) ->
  ci_source (Symbolic_clause B d).
Proof.
  apply ci_reachable_t_source, ci_source_prepared_p_proof.
Qed.

(** Заключение любого достижимого правила имеет форму [P] ещё до
    подготовки, включая произвольный тип и длину телескопа. *)
Lemma ci_reachable_rule_conclusion_p :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k,
  symbolic_reachable ci_rule ci_program
    (Symbolic_goal B (RF.GRule q n a d k)) ->
  ci_p_spine (RF.binders n B) d.
Proof.
  intros B q n a d k Reach.
  apply ci_all_reachable_rules_source in Reach.
  apply ci_source_rules_p in Reach.
  simpl in Reach.
  repeat rewrite Bool.andb_true_iff in Reach.
  apply ci_p_spine_test_complete. tauto.
Qed.

(** Каждая успешно подготовленная производная любого достижимого правила
    имеет форму [P], независимо от matcher и символической подстановки. *)
Lemma ci_any_reachable_derived_p :
  forall B (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k (env : environment B)
    old level initial vs a' d' matching theta ctx,
  symbolic_reachable ci_rule ci_program
    (Symbolic_goal B (RF.GRule q n a d k)) ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  ci_p_spine B
    (SG.symbolic_derived theta (fun x => StoreImpl.lookup x matching)
      env q a' d' vs ctx).
Proof.
  intros B q n a d k env old level initial vs a' d' matching theta ctx
    Reach Prepare.
  apply ci_derived_p_spine.
  eapply (ci_source_prepared_p_proof B q n a d k env old level
    initial vs a' d' matching); [|exact Prepare].
  now apply ci_all_reachable_rules_source in Reach.
Qed.

(** Чистое замыкание [C] с произвольным окружением пустого типа. *)
Definition ci_pure_c (env : environment Empty_set) : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := RT.translate_clause ci_clause;
     PF.closure_env := env |}.

(** Первая ветвь тела [C] доказывает посылку [A(0)] для любого контекста,
    содержащего [C], и для произвольных границы и уровня. *)
Lemma ci_pure_query : forall bound level ctx
    (env : environment Empty_set) B (e : environment B),
  In (ci_pure_c env) ctx ->
  uniform bound level ctx B e (RT.translate_goal (ci_a (Cst 0))).
Proof.
  intros bound level ctx env B e HC.
  cbn [ci_a RT.translate_goal].
  apply U_implies.
  eapply U_atom with (c := ci_pure_c env).
  - right; exact HC.
  - cbn [ci_pure_c ci_clause RT.translate_clause RT.translate_goal ci_rule
      ci_a].
    eapply UB_rule; [reflexivity|].
    apply U_or_l.
    eapply U_atom with (c :=
      {| PF.closure_binders := B; PF.closure_clause := PF.DAtom 0 (Cst 0);
         PF.closure_env := e |}).
    + now left.
    + apply UB_fact. reflexivity.
Qed.

(** Вторая ветвь тела [C] аналогично доказывает [A(1)]. *)
Lemma ci_pure_a1 : forall bound level ctx
    (env : environment Empty_set) B (e : environment B),
  In (ci_pure_c env) ctx ->
  uniform bound level ctx B e (RT.translate_goal (ci_a (Cst 1))).
Proof.
  intros bound level ctx env B e HC.
  cbn [ci_a RT.translate_goal].
  apply U_implies.
  eapply U_atom with (c := ci_pure_c env).
  - right; exact HC.
  - cbn [ci_pure_c ci_clause RT.translate_clause RT.translate_goal ci_rule
      ci_a].
    eapply UB_rule; [reflexivity|].
    apply U_or_r. apply U_or_l.
    eapply U_atom with (c :=
      {| PF.closure_binders := B; PF.closure_clause := PF.DAtom 0 (Cst 1);
         PF.closure_env := e |}).
    + now left.
    + apply UB_fact. reflexivity.
Qed.

(** Само [C] имеет конечный чистый вывод [T(0)]. Ветка [R] сначала
    доказывает [A(0)], а затем специализирует локальный закон на [1];
    его посылка [A(1)] закрывается второй ветвью [C]. *)
Lemma ci_pure_t : forall bound level ctx
    (env : environment Empty_set) B (e : environment B),
  In (ci_pure_c env) ctx ->
  uniform bound level ctx B e (PF.GAtom 2 (Cst 0)).
Proof.
  intros bound level ctx env B e HC.
  eapply U_atom with (c := ci_pure_c env); [exact HC|].
  cbn [ci_pure_c ci_clause RT.translate_clause RT.translate_goal ci_rule ci_a].
  eapply UB_rule; [reflexivity|].
  apply U_or_r. apply U_or_r. apply U_or_r.
  apply U_and.
  - eapply ci_pure_query with (env := env). exact HC.
  - apply U_implies.
    eapply U_atom with (c := ci_pure_c env); [now right|].
    cbn [ci_pure_c ci_clause RT.translate_clause RT.translate_goal ci_rule
      ci_a].
    eapply UB_rule; [reflexivity|].
    apply U_or_r. apply U_or_r. apply U_or_l.
    eapply U_atom with (c :=
      {| PF.closure_binders := Empty_set;
         PF.closure_clause := RT.law 1
           (RT.translate_goal (ci_a (BVar None)))
           (RT.translate_clause (RF.DAtom 1 (BVar None)));
         PF.closure_env := env |}).
    + now left.
    + cbn [RT.law RT.guard_close RT.translate_goal RT.translate_clause ci_a
        RuleGuard.pure_guard].
      eapply UB_forall with (witness := Cst 1).
      * split; [intros i H; inversion H|exact I].
      * eapply UB_rule; [reflexivity|].
        apply U_implies.
        eapply U_atom with (c := ci_pure_c env); [now right; right|].
        cbn [ci_pure_c ci_clause RT.translate_clause RT.translate_goal
          ci_rule ci_a].
        eapply UB_rule; [reflexivity|].
        apply U_or_r. apply U_or_l.
        eapply U_atom; [now left|].
        apply UB_fact. reflexivity.
Qed.

(** Подстановка в замкнутое [C] меняет только хранимое окружение. *)
Lemma ci_pure_c_solution : forall rho env,
  solution_closure rho (ci_pure_c env) =
  ci_pure_c (solution_environment rho env).
Proof.
  intros rho env.
  reflexivity.
Qed.

(** Наблюдение для исходной программной формулы: при голове [T] её
    перевод с любым окружением является замыканием [C]. *)
Definition ci_source_t_clause (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_clause B d =>
      forall env : environment B,
      In 2 (ci_pure_heads (RT.translate_clause d)) ->
      exists e, RSound.translate_closure
        {| RF.closure_binders := B; RF.closure_clause := d;
           RF.closure_env := env |} = ci_pure_c e
  | _ => True
  end.

(** В конечном исходном дереве только [C] имеет голову [T]. *)
Lemma ci_source_t_clause_exact : forall f,
  ci_source f -> ci_source_t_clause f.
Proof.
  intros f Source. apply ci_source_nodes_complete in Source.
  unfold ci_source_nodes in Source.
  repeat destruct Source as [E|Source]; try contradiction; subst f;
    cbn [ci_source_t_clause ci_pure_heads RT.translate_clause];
    try exact I; intros env Head;
    try (simpl in Head; intuition discriminate).
  exists env. reflexivity.
Qed.

(** Достаточный локальный контракт: в текущем контексте каждая формула
    с головой [T] переводится именно в замыкание [C]. Это свойство пока
    не утверждается для всего символического замыкания. *)
Lemma ci_local_from_context_heads :
  forall ctx (env : environment Empty_set) old level,
  (forall c, In c ctx ->
    In 2 (ci_pure_heads (PF.closure_clause (RSound.translate_closure c))) ->
    exists e, RSound.translate_closure c = ci_pure_c e) ->
  local_symbolic_rule (ci_a (Cst 0)) 1 (ci_a (BVar None))
    (RF.DAtom 1 (BVar None)) (RF.GAtom 2 (Cst 0)) ctx env old level.
Proof.
  intros ctx env old level Class.
  unfold local_symbolic_rule.
  intros initial vs a d matching Initial Prepare bound target query residual
    Target Query Residual Factor1 Factor2 QueryProof LawProof.
  cbn zeta.
  cbn [ci_a RT.translate_goal solution_goal] in QueryProof.
  destruct (ci_query_requires_t_head bound level
    (solution_context query (RSound.translate_context ctx)) Empty_set
    (solution_environment query env) QueryProof) as [c [Member Head]].
  unfold solution_context, RSound.translate_context in Member.
  apply in_map_iff in Member as [ct [Eq Member]].
  apply in_map_iff in Member as [origin [EqOrigin Member]].
  subst c ct.
  change (In 2 (ci_pure_heads (solution_clause query
    (PF.closure_clause (RSound.translate_closure origin))))) in Head.
  rewrite ci_solution_heads in Head.
  destruct (Class origin Member Head) as [ce CE].
  rewrite CE in *.
  cbn [RT.translate_goal solution_goal].
  eapply ci_pure_t with
    (env := solution_environment residual (solution_environment query ce)).
  unfold solution_context.
  simpl. right.
  apply in_map_iff.
  exists (solution_closure query (ci_pure_c ce)).
  split.
  - now rewrite !ci_pure_c_solution.
  - unfold RSound.translate_context.
    apply in_map_iff.
    exists (RSound.translate_closure origin). split; [now rewrite CE|].
    apply in_map_iff. exists origin. now split.
Qed.

(** Любой контекст из достижимых формул удовлетворяет локальной
    классификации голов [T], требуемой предыдущей леммой. *)
Lemma ci_reachable_context_heads : forall ctx,
  (forall c, In c ctx ->
    symbolic_reachable ci_rule ci_program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  forall c, In c ctx ->
  In 2 (ci_pure_heads (PF.closure_clause (RSound.translate_closure c))) ->
  exists e, RSound.translate_closure c = ci_pure_c e.
Proof.
  intros ctx Reach [B d env] Member Head.
  cbn [RSound.translate_closure] in Head.
  pose proof (ci_all_reachable_t_source B d (Reach _ Member) Head) as Source.
  pose proof (ci_source_t_clause_exact _ Source) as Exact.
  simpl in Exact.
  exact (Exact env Head).
Qed.

(** Локальный контракт упакован зависимым наблюдением над формулой:
    перенос по равенству узлов не требует равенства доказательств равенства
    типов или функциональной экстенсиональности. *)
Definition ci_rule_obligation (f : symbolic_formula) : Prop :=
  match f with
  | Symbolic_goal B g =>
      forall ctx old level,
      (forall c, In c ctx ->
        In 2 (ci_pure_heads
          (PF.closure_clause (RSound.translate_closure c))) ->
        exists e, RSound.translate_closure c = ci_pure_c e) ->
      forall env : environment B,
      (match g in RF.goal C return environment C -> Prop with
       | RF.GRule q n a d k =>
           fun env => local_symbolic_rule q n a d k ctx env old level
       | _ => fun _ => True
       end) env
  | _ => True
  end.

(** Конкретный корневой узел удовлетворяет локальному контракту для
    всякого контекста с указанной классификацией голов. *)
Lemma ci_rule_obligation_root :
  ci_rule_obligation (Symbolic_goal Empty_set ci_rule).
Proof.
  cbn [ci_rule_obligation ci_rule].
  intros ctx old level Heads env.
  now apply ci_local_from_context_heads.
Qed.

(** Полный символический инвариант исходного примера: рассматриваются все
    достижимые правила, контексты, окружения, границы и уровни без условия
    совместной достижимости элементов контекста. *)
Theorem ci_symbolic_invariant : symbolic_invariant ci_rule ci_program.
Proof.
  unfold symbolic_invariant.
  intros B q n a d k ctx env old level Reach Context CW EW GW.
  pose proof (ci_source_rule_exact _
    (ci_all_reachable_rules_source B q n a d k Reach)) as Exact.
  cbn [ci_rule_exact] in Exact.
  pose proof ci_rule_obligation_root as Contract.
  rewrite <- Exact in Contract.
  cbn [ci_rule_obligation] in Contract.
  apply (Contract ctx old level).
  now apply ci_reachable_context_heads.
Qed.

Print Assumptions ci_pure_query.
Print Assumptions ci_pure_a1.
Print Assumptions ci_pure_t.
Print Assumptions ci_derived_p_spine.
Print Assumptions ci_prepared_conclusion.
Print Assumptions ci_query_requires_t_head.
Print Assumptions ci_local_from_context_heads.
Print Assumptions ci_prepared_derived_no_t.
Print Assumptions ci_p_symbolic_child.
Print Assumptions ci_prepared_derived_child.
Print Assumptions ci_reachable_source_or_p.
Print Assumptions ci_reachable_rule_source.
Print Assumptions ci_reachable_t_source.
Print Assumptions ci_source_prepared_p_proof.
Print Assumptions ci_reachable_classification.
Print Assumptions ci_any_reachable_derived_p.
Print Assumptions ci_source_rule_exact.
Print Assumptions ci_source_t_clause_exact.
Print Assumptions ci_symbolic_invariant.
