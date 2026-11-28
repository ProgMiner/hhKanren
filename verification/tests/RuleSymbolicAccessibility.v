From Stdlib Require Import List Arith Wellfounded.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.Uniform.PureUniform Rule.RuleFormulas
  Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module SG := RulePreparationSymbolicGeneralization.
Module RSound := RuleTranslationContext.

(** * Доступность всех символических выборов сильнее продуктивности

    Здесь изучается не трасса Rule-поиска, а отношение возможных чистых
    символических выборов: выбранная программная формула, одна ветвь
    дизъюнкции и конкретная символическая производная. Пример содержит
    бесконечную последовательность таких выборов, хотя все её цели
    выводимы чистым [uniform], а локальный контракт [GRule] выполнен.
    Это не опровергает полноту: другая ветвь сразу успешна.

    Отношение ниже специально ориентировано от потомка к родителю, как
    требует [Acc]. Циклическая схема не повторяет буквально одно состояние:
    на каждом обороте контекст получает ещё одно замыкание. Она исключает
    индукцию по доступности *всех* выборов этого отношения, но не
    существование конечной выбранной ветви или другой меры прогресса. *)

(** Атом, который также присутствует в программе как базовый факт. *)
Definition choice_atom : RF.goal Empty_set := RF.GAtom 0 (Cst 0).

(** Продолжение всегда разрешимо по левой ветви, но правая может повторить
    исходный атом. *)
Definition choice_continuation : RF.goal Empty_set :=
  RF.GOr RF.GTrue choice_atom.

(** Правило с истинным запросом добавляет другой константный факт. *)
Definition choice_rule : RF.goal Empty_set :=
  RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0)) choice_continuation.

(** Программная альтернатива запускает правило при обратной цепочке. *)
Definition choice_recursive : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DImplies choice_rule 0 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Независимый факт делает исходный атом чисто выводимым. *)
Definition choice_base : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 0 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Конкретная производная добавляет факт другого предиката. *)
Definition choice_derived : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 1 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Контексты последовательных символических выборов. *)
Fixpoint choice_context (n : nat) : RF.context :=
  match n with
  | 0 => [choice_recursive; choice_base]
  | S k => choice_derived :: choice_context k
  end.

(** Истинное продолжение в левой ветви доказывает локальный контракт для
    любого корректного контекста и любых допустимых подстановок. *)
Lemma choice_local_contract :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0))
    choice_continuation ctx env old level.
Proof.
  intros ctx env old level.
  unfold local_symbolic_rule, choice_continuation.
  intros initial vs a' d' matching Initial Prepare bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  cbn zeta. simpl. apply U_or_l. apply U_true.
Qed.

(** Подготовка конкретного вызова проходит полный matcher: при нулевом
    числе связанных имён и истинном образце результат вычисляется напрямую. *)
Lemma choice_symbolic_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0)) =
  Some ([], RF.GTrue, RF.DAtom 1 (Cst 0), StoreImpl.empty).
Proof. reflexivity. Qed.

(** Символическая производная действительно равна добавляемому факту;
    аргументом может быть любой текущий контекст. *)
Lemma choice_symbolic_derived : forall ctx,
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
    RF.GTrue RF.GTrue (RF.DAtom 1 (Cst 0)) [] ctx = RF.DAtom 1 (Cst 0).
Proof. intros ctx. reflexivity. Qed.

(** Каждый контекст содержит обе исходные программные альтернативы. *)
Lemma choice_context_members : forall n,
  In choice_recursive (choice_context n) /\ In choice_base (choice_context n).
Proof. induction n; simpl; intuition. Qed.

(** Контексты последовательности корректны при нулевых границе и уровне:
    все свободные термы являются константами. *)
Lemma choice_context_wf : forall n, RF.context_wf 0 0 (choice_context n).
Proof.
  induction n as [|n IH].
  - unfold RF.context_wf. simpl.
    constructor.
    + unfold RF.closure_wf, choice_recursive. simpl.
      split; [intros []|]. unfold choice_rule, choice_continuation, choice_atom.
      simpl. tauto.
    + constructor.
      * unfold RF.closure_wf, choice_base. simpl. split; [intros []|exact I].
      * constructor.
  - unfold RF.context_wf in *. simpl. constructor; [|exact IH].
    unfold RF.closure_wf, choice_derived; simpl. split; [intros []|exact I].
Qed.

(** Атом чисто выводим в любом контексте последовательности. *)
Lemma choice_atom_uniform : forall n,
  uniform 0 0 (RSound.translate_context (choice_context n)) Empty_set
    closed_environment (RT.translate_goal choice_atom).
Proof.
  intro n. eapply U_atom with (c := RSound.translate_closure choice_base).
  - unfold RSound.translate_context. apply in_map.
    exact (proj2 (choice_context_members n)).
  - unfold RSound.translate_closure, choice_base. simpl.
    apply UB_fact. reflexivity.
Qed.

(** Правило и продолжение тоже имеют конечный чистый вывод в каждом
    контексте; для правила используется немедленно успешная левая ветвь. *)
Lemma choice_rule_uniform : forall n,
  uniform 0 0 (RSound.translate_context (choice_context n)) Empty_set
    closed_environment (RT.translate_goal choice_rule).
Proof.
  intro n. unfold choice_rule, choice_continuation. simpl.
  apply U_and; [constructor|]. apply U_implies. apply U_or_l. constructor.
Qed.

(** Выбранная правая ветвь не единственная выводимая альтернатива. *)
Lemma choice_continuation_uniform : forall n,
  uniform 0 0 (RSound.translate_context (choice_context n)) Empty_set
    closed_environment (RT.translate_goal choice_continuation).
Proof.
  intro n. unfold choice_continuation. simpl. apply U_or_l. constructor.
Qed.

(** Прямой символический узел хранит полный контекст и цель. *)
Definition choice_node := (RF.context * RF.goal Empty_set)%type.

(** Возможные чистые выборы ориентированы от потомка к родителю для [Acc].
    Последний конструктор включает доказанные реальную подготовку, точную
    производную и локальный символический контракт; он не упоминает
    исполнения или ответы Rule. *)
Inductive choice_edge : choice_node -> choice_node -> Prop :=
| Choice_backchain : forall ctx,
    RF.context_wf 0 0 ctx ->
    In choice_recursive ctx ->
    choice_edge (ctx, choice_rule) (ctx, choice_atom)
| Choice_rule : forall ctx,
    RF.context_wf 0 0 ctx ->
    local_symbolic_rule RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0))
      choice_continuation ctx closed_environment 0 0 ->
    symbolic_prepare 0 0 (fun x => LVar x) closed_environment
      RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0)) =
      Some ([], RF.GTrue, RF.DAtom 1 (Cst 0), StoreImpl.empty) ->
    SG.symbolic_derived (fun x => LVar x)
      (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
      RF.GTrue RF.GTrue (RF.DAtom 1 (Cst 0)) [] ctx = RF.DAtom 1 (Cst 0) ->
    choice_edge (choice_derived :: ctx, choice_continuation) (ctx, choice_rule)
| Choice_right : forall n,
    RF.context_wf 0 0 (choice_context n) ->
    uniform 0 0 (RSound.translate_context (choice_context n)) Empty_set
      closed_environment (RT.translate_goal choice_atom) ->
    choice_edge (choice_context n, choice_atom)
      (choice_context n, choice_continuation)
| Choice_left : forall ctx,
    RF.context_wf 0 0 ctx ->
    choice_edge (ctx, RF.GTrue) (ctx, choice_continuation).

(** Узел выбора программной формулы. *)
Definition choice_A (n : nat) : choice_node := (choice_context n, choice_atom).
(** Узел применения правила. *)
Definition choice_B (n : nat) : choice_node := (choice_context n, choice_rule).
(** Узел выбора альтернативы после добавления конкретной производной. *)
Definition choice_C (n : nat) : choice_node :=
  (choice_context (S n), choice_continuation).

(** Каждый из трёх видов узлов последовательности имеет конечный чистый
    равномерный вывод при его собственном корректном контексте. *)
Lemma choice_cycle_uniform : forall n,
  uniform 0 0 (RSound.translate_context (choice_context n)) Empty_set
    closed_environment (RT.translate_goal choice_atom) /\
  uniform 0 0 (RSound.translate_context (choice_context n)) Empty_set
    closed_environment (RT.translate_goal choice_rule) /\
  uniform 0 0 (RSound.translate_context (choice_context (S n))) Empty_set
    closed_environment (RT.translate_goal choice_continuation).
Proof.
  intro n. split; [apply choice_atom_uniform|].
  split; [apply choice_rule_uniform|apply choice_continuation_uniform].
Qed.

(** Все три символических перехода существуют без исполнения поиска. *)
Lemma choice_edge_cycle : forall n,
  choice_edge (choice_B n) (choice_A n) /\
  choice_edge (choice_C n) (choice_B n) /\
  choice_edge (choice_A (S n)) (choice_C n).
Proof.
  intro n. repeat split.
  - constructor; [apply choice_context_wf|].
    exact (proj1 (choice_context_members n)).
  - unfold choice_B, choice_C. simpl.
    apply Choice_rule.
    + apply choice_context_wf.
    + apply choice_local_contract.
    + apply choice_symbolic_prepare.
    + apply choice_symbolic_derived.
  - unfold choice_A, choice_C. apply Choice_right.
    + apply choice_context_wf.
    + apply choice_atom_uniform.
Qed.

(** В том же отношении явно существует конечный выбор до истины. Эта
    конструкция относится только к примеру, а не является общим способом
    извлечь продуктивное поддерево из локального инварианта. *)
Lemma choice_has_finite_selected_branch : forall n,
  exists a b,
    choice_edge a (choice_A n) /\
    choice_edge b a /\
    choice_edge (choice_context (S n), RF.GTrue) b /\
    uniform 0 0 (RSound.translate_context (choice_context (S n))) Empty_set
      closed_environment (RT.translate_goal (@RF.GTrue Empty_set)).
Proof.
  intro n. exists (choice_B n), (choice_C n).
  destruct (choice_edge_cycle n) as [AB [BC _]].
  split; [exact AB|]. split; [exact BC|]. split.
  - unfold choice_C. apply Choice_left. apply choice_context_wf.
  - simpl. constructor.
Qed.

(** Ни один из этих узлов не доступен по отношению всех возможных выборов:
    индукционная гипотеза по [Acc] применяется к следующему ребру схемы
    [A n], [B n], [C n], [A (S n)]. *)
Lemma choice_nodes_not_accessible :
  forall node, Acc choice_edge node ->
  forall n, node = choice_A n \/ node = choice_B n \/ node = choice_C n -> False.
Proof.
  intros node Accessible. induction Accessible as [node Prev IH].
  intros n [A|[B|C]]; subst node.
  - destruct (choice_edge_cycle n) as [AB _].
    eapply (IH (choice_B n) AB n). now right; left.
  - destruct (choice_edge_cycle n) as [_ [BC _]].
    eapply (IH (choice_C n) BC n). now right; right.
  - destruct (choice_edge_cycle n) as [_ [_ CA]].
    eapply (IH (choice_A (S n)) CA (S n)). now left.
Qed.

(** Поэтому индукцию по доступности всех возможных символических выборов
    нельзя вывести из одной только локальной выводимости. Необходим выбор
    продуктивного поддерева или другое обоснование; данный пример не
    утверждает, что такого выбора не существует. *)
Theorem all_symbolic_choices_not_well_founded : ~ well_founded choice_edge.
Proof.
  intro WF.
  eapply (choice_nodes_not_accessible (choice_A 0) (WF (choice_A 0)) 0).
  now left.
Qed.
