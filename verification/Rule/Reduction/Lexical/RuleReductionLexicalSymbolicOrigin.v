From Stdlib Require Import List Arith Lia
  Wellfounded.Lexicographic_Product Wellfounded.Inverse_Image.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Search.PureSearchLifting
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Reduction.Demand.RuleReductionDemandAnnotations
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Demand.RuleReductionDemandResidual
  Rule.Reduction.Demand.RuleReductionDemandQuantitativeCut
  Rule.Reduction.Lexical.RuleReductionLexicalInduction.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.
Module Sound := RuleSearchBridge.
Module LI := RuleReductionLexicalInduction.

(** * Лексическое происхождение и границы

    Здесь ограничивается происхождение синтаксиса. Эти границы не дают
    общего сертификата выдачи ответа. *)

(** ** Примечание о выборе ветви конъюнкции

    Общий выбор проигрышного ребёнка из произвольного проигрышного AND-узла
    влечёт слабый закон исключённого третьего. Поэтому такой выбор нельзя
    незаметно использовать как конструктивный принцип построения плохой
    цепи. Это утверждение не доказывает неразрешимости конкретных узлов. *)
Lemma plus_bad_and_selection_implies_wlem :
  (forall P Q : Prop, ~(P /\ Q) -> ~P \/ ~Q) ->
  forall P : Prop, ~P \/ ~~P.
Proof.
  intros Select P.
  apply (Select P (~P)).
  intros [Pproof NotP]. exact (NotP Pproof).
Qed.

(** ** Глобальная граница синтаксического происхождения

    Граница относится к числу вложенных конструкций в одной достижимой
    формуле. Она не ограничивает длину контекста, размер термов,
    административные кванторы или число повторных вызовов. *)

(** Число [GRule] в объединённой категории целей и программных формул. *)
Definition plus_formula_rule_count (f : symbolic_formula) : nat :=
  match f with
  | Symbolic_goal B g =>
      LI.lexical_shape_rule_count (LI.lexical_goal_shape g)
  | Symbolic_clause B d =>
      LI.lexical_shape_rule_count (LI.lexical_clause_shape d)
  end.

(** Сумма счётчиков всех исходных программных замыканий. *)
Definition plus_program_rule_count (program : RF.context) : nat :=
  fold_right (fun c n =>
    LI.lexical_shape_rule_count (LI.lexical_clause_shape (RF.closure_clause c))
      + n) 0 program.

(** Каждое программное вхождение ограничено суммой всей программы. *)
Lemma plus_program_member_rule_count :
  forall program c, In c program ->
  LI.lexical_shape_rule_count (LI.lexical_clause_shape (RF.closure_clause c))
    <= plus_program_rule_count program.
Proof.
  induction program as [|a program IH]; intros c Member; [contradiction|].
  destruct Member as [<-|Member]; unfold plus_program_rule_count in *;
    simpl in *; [lia|].
  specialize (IH c Member). lia.
Qed.

(** Непосредственный переход к любой подформуле полного синтаксиса не
    увеличивает число вложенных конструкций. *)
Lemma plus_symbolic_child_rule_count :
  forall parent child,
  symbolic_child parent child ->
  plus_formula_rule_count child <= plus_formula_rule_count parent.
Proof.
  intros parent child Child. destruct Child; simpl; lia.
Qed.

(** При успешной символической подготовке конкретная производная имеет
    строго меньше [GRule], чем породивший вызов, для любого решения запроса
    и любой частичной функции matcher. Это убывание одного ребра
    происхождения, а не ранг рекурсивного доказательства. *)
Lemma plus_symbolic_derived_rule_count_strict :
  forall B old level initial (env : environment B) q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k vs a' d' matching theta ctx,
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  plus_formula_rule_count (Symbolic_clause B
    (SG.symbolic_derived theta (fun x => StoreImpl.lookup x matching)
      env q a' d' vs ctx)) <
  plus_formula_rule_count (Symbolic_goal B (RF.GRule q n a d k)).
Proof.
  intros B old level initial env q n a d k vs a' d' matching theta ctx Prep.
  pose proof (LI.lexical_prepared_conclusion_shape
    B old level initial env q n a d vs a' d' matching Prep) as Opened.
  destruct (LI.lexical_symbolic_derived_shape B theta
    (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx)
    as [count Shape].
  change (LI.lexical_shape_rule_count
    (LI.lexical_clause_shape
      (SG.symbolic_derived theta (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx)) <
    LI.lexical_shape_rule_count (LI.lexical_goal_shape (RF.GRule q n a d k))).
  rewrite Shape, LI.lexical_wrap_rule_count, Opened. simpl. lia.
Qed.

(** Все формулы точного символического замыкания ограничены одним числом
    из полного исходного синтаксиса. Для производной используются успешный
    полный matcher и доказанная форма захватоизбегающего открытия: новые
    внешние кванторы не содержат [GRule]. Никаких предположений о
    продуктивности или конечности числа достижимых формул нет. *)
Theorem plus_reachable_rule_count_bounded :
  forall B (root : RF.goal B) program f,
  symbolic_reachable root program f ->
  plus_formula_rule_count f <=
    LI.lexical_shape_rule_count (LI.lexical_goal_shape root) +
      plus_program_rule_count program.
Proof.
  intros B root program f Reach. induction Reach.
  - simpl. lia.
  - simpl. pose proof (plus_program_member_rule_count program c H). lia.
  - eapply Nat.le_trans; [eapply plus_symbolic_child_rule_count; exact H|].
    exact IHReach.
  - eapply Nat.le_trans with
      (m := plus_formula_rule_count (Symbolic_goal _ (RF.GRule q n a d k))).
    + apply Nat.lt_le_incl. eapply plus_symbolic_derived_rule_count_strict; eauto.
    + exact IHReach.
Qed.

(** ** Лексикографический ранг цепочки происхождения

    Этот ранг применим только к переходам к подформуле и к конкретной
    символической производной. Выбор программного замыкания при обратной
    цепочке в отношение не входит; поэтому доказанная ниже доступность не
    является продуктивностью и не задаёт индукцию для всего поиска. *)

(** Число узлов скелета без учёта размеров термов и чисел телескопов. *)
Fixpoint plus_shape_size (s : LI.lexical_shape) : nat :=
  match s with
  | LI.LS_atom _ | LI.LS_eq | LI.LS_true | LI.LS_false | LI.LS_fact _ => 1
  | LI.LS_and a b | LI.LS_or a b | LI.LS_implies a b |
    LI.LS_clause_and a b => S (plus_shape_size a + plus_shape_size b)
  | LI.LS_exists a | LI.LS_forall a | LI.LS_clause_forall a |
    LI.LS_clause_rule a _ => S (plus_shape_size a)
  | LI.LS_rule q _ a d k =>
      S (plus_shape_size q + plus_shape_size a +
         plus_shape_size d + plus_shape_size k)
  end.

(** Размер скелета в объединённой категории символических формул. *)
Definition plus_formula_shape_size (f : symbolic_formula) : nat :=
  match f with
  | Symbolic_goal B g => plus_shape_size (LI.lexical_goal_shape g)
  | Symbolic_clause B d => plus_shape_size (LI.lexical_clause_shape d)
  end.

(** Любая настоящая подформула имеет строго меньший размер скелета. *)
Lemma plus_symbolic_child_shape_size :
  forall parent child,
  symbolic_child parent child ->
  plus_formula_shape_size child < plus_formula_shape_size parent.
Proof.
  intros parent child Child. destruct Child; simpl; lia.
Qed.

(** Ребро направлено от потомка к предку, как требуется [well_founded].
    Ребро производной предъявляет именно успешную полную символическую
    подготовку; никаких ответов, трасс и сертификатов оно не содержит. *)
Inductive plus_origin_edge : symbolic_formula -> symbolic_formula -> Prop :=
| Plus_origin_child : forall parent child,
    symbolic_child parent child -> plus_origin_edge child parent
| Plus_origin_derived : forall B old level initial (env : environment B) q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    k vs a' d' matching theta ctx,
    symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', matching) ->
    plus_origin_edge
      (Symbolic_clause B
        (SG.symbolic_derived theta (fun x => StoreImpl.lookup x matching)
          env q a' d' vs ctx))
      (Symbolic_goal B (RF.GRule q n a d k)).

(** На ребре производной строго уменьшается первая координата; на ребре
    подформулы она не возрастает, а вторая координата строго уменьшается. *)
Lemma plus_origin_edge_decreases :
  forall child parent, plus_origin_edge child parent ->
  plus_formula_rule_count child < plus_formula_rule_count parent \/
  (plus_formula_rule_count child = plus_formula_rule_count parent /\
   plus_formula_shape_size child < plus_formula_shape_size parent).
Proof.
  intros child parent Edge.
  destruct Edge as [parent child Child|
    B old level initial env q n a d k vs a' d' matching theta ctx Prep].
  - pose proof (plus_symbolic_child_rule_count _ _ Child) as Count.
    pose proof (plus_symbolic_child_shape_size _ _ Child) as Size.
    lia.
  - left. eapply plus_symbolic_derived_rule_count_strict. exact Prep.
Qed.

(** Все цепочки указанных рёбер конечны даже при произвольном росте
    термов и числа добавленных внешних кванторов: используется настоящий
    лексикографический порядок, а не ограниченная арифметическая упаковка.
    Рекурсивный возврат через сохранённую программу не рассматривается. *)
Theorem plus_origin_edge_well_founded : well_founded plus_origin_edge.
Proof.
  set (rank := fun f : symbolic_formula =>
    existT (fun _ : nat => nat) (plus_formula_rule_count f)
      (plus_formula_shape_size f)).
  set (lex := Relation_Operators.lexprod nat (fun _ : nat => nat) lt
    (fun _ : nat => lt)).
  assert (WF : well_founded (fun child parent => lex (rank child) (rank parent))).
  { unfold lex.
    apply wf_inverse_image. apply wf_lexprod.
    - exact lt_wf.
    - intro n. exact lt_wf. }
  intro start. induction (WF start) as [parent Below IH].
  constructor. intros child Edge. apply IH.
  destruct (plus_origin_edge_decreases _ _ Edge) as [Count|[Count Size]].
  - unfold lex, rank. apply Relation_Operators.left_lex. exact Count.
  - unfold lex, rank. rewrite Count.
    apply Relation_Operators.right_lex. exact Size.
Qed.
