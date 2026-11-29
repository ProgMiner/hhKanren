From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.Uniform.PureUniformTransport
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  tests.RuleSymbolicAccessibility.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module Sound := RuleTranslationContext.
Module SG := RulePreparationSymbolicGeneralization.

(** * Препятствие для потенциала по конечной поддержке

    Рассматривается конкретный пример символических выборов с фактическими
    полным matcher и производной. Приведённое ниже препятствие относится
    только к мерам, требующим убывания на каждом возможном выборе. Оно не
    исключает выбора другой, продуктивной ветви и не является
    контрпримером полноте.

    Существенно, что повторное добавление одной производной не меняет
    множество программных формул и не добавляет свободных логических имён.
    При этом исходный атом во всех контекстах имеет один и тот же
    ограниченный чистый вывод, а запрос правила — вывод нулевой высоты. *)

(** Каждый контекст цикла имеет пустую логическую поддержку при любой
    подстановке, а не только при тождественной. *)
Lemma progress_choice_support_empty : forall theta n,
  SG.symbolic_context_support theta (choice_context n) = [].
Proof.
  intros theta n. induction n as [|n IH].
  - reflexivity.
  - cbn [choice_context SG.symbolic_context_support
      SG.symbolic_clause_support SG.symbolic_term_support choice_derived].
    exact IH.
Qed.

(** После первой производной следующая её копия не меняет принадлежности
    программных замыканий. Порядок и кратность не отождествляются самими
    контекстами; здесь доказывается лишь конкретная эквивалентность
    наблюдения по принадлежности. *)
Lemma progress_choice_context_membership : forall n c,
  In c (choice_context (S n)) <-> In c (choice_context (S (S n))).
Proof.
  intros n c. cbn [choice_context]. simpl. tauto.
Qed.

(** Во всех контекстах имеется один и тот же ограниченный по высоте вывод
    атома через исходный факт. Высота равна единице независимо от числа
    добавленных копий. *)
Lemma progress_choice_bounded_atom : forall n,
  bounded_uniform 1 0 0 (Sound.translate_context (choice_context n))
    Empty_set closed_environment (RT.translate_goal choice_atom).
Proof.
  intro n. eapply BU_atom with (c := Sound.translate_closure choice_base).
  - unfold Sound.translate_context. apply in_map.
    exact (proj2 (choice_context_members n)).
  - unfold Sound.translate_closure, choice_base. simpl.
    apply BUB_fact. reflexivity.
Qed.

(** Запрос конкретного правила истинно разрешается на нулевой высоте в
    любом контексте; это независимый конечный чистый вывод запроса. *)
Lemma progress_choice_bounded_query : forall n,
  bounded_uniform 0 0 0 (Sound.translate_context (choice_context n))
    Empty_set closed_environment (RT.translate_goal (@RF.GTrue Empty_set)).
Proof. intro n. constructor. Qed.

(** Вид состояния, доступный мере, которая помнит текущую цель, множество
    программных замыканий и точную поддержку, но забывает кратность копий.
    Это отношение не отождествляет контексты в семантике Rule. *)
Definition progress_same_view (x y : choice_node) : Prop :=
  snd x = snd y /\
  (forall c, In c (fst x) <-> In c (fst y)) /\
  SG.symbolic_context_support (fun v => LVar v) (fst x) =
  SG.symbolic_context_support (fun v => LVar v) (fst y).

(** Возвращение к исходному атому после трёх конкретных выборов сохраняет
    указанный вид, как только добавлена первая копия производной. *)
Lemma progress_choice_same_view : forall n,
  progress_same_view (choice_A (S n)) (choice_A (S (S n))).
Proof.
  intro n. unfold progress_same_view, choice_A. simpl.
  split; [reflexivity|]. split.
  - apply progress_choice_context_membership.
  - rewrite !progress_choice_support_empty. reflexivity.
Qed.

(** Правило цикла является подформулой исходной программной формулы. *)
Lemma progress_choice_rule_reachable :
  symbolic_reachable choice_atom (choice_context 0)
    (Symbolic_goal Empty_set choice_rule).
Proof.
  eapply Reach_child.
  - eapply Reach_program with (c := choice_recursive). simpl. auto.
  - unfold choice_recursive. simpl. apply Child_clause_body.
Qed.

(** Добавляемая формула достижима через точную символическую производную,
    а не вводится как произвольная новая программная формула. *)
Lemma progress_choice_derived_reachable :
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
  - exact progress_choice_rule_reachable.
  - intros c H. inversion H.
  - constructor.
  - intros [].
  - unfold choice_continuation, choice_atom. simpl. tauto.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x H. simpl. reflexivity.
  - exact choice_symbolic_prepare.
Qed.

(** Каждое вхождение в каждом контексте цикла находится в точном
    символическом замыкании исходной программы, включая все копии. *)
Lemma progress_choice_context_reachable : forall n,
  symbolic_context_reachable choice_atom (choice_context 0) (choice_context n).
Proof.
  induction n as [|n IH].
  - intros c H. now apply Reach_program.
  - intros c H. simpl in H. destruct H as [<-|H].
    + exact progress_choice_derived_reachable.
    + now apply IH.
Qed.

(** Нельзя построить натуральный ранг по такому виду, строго убывающий на
    всех трёх переходах конкретного цикла. В цикле использованы проверенный
    полный matcher, конкретная производная и локальный контракт; выбор
    немедленно успешной альтернативы остаётся возможным. *)
Theorem progress_no_extensional_view_rank :
  ~ exists rank : choice_node -> nat,
    (forall x y, progress_same_view x y -> rank x = rank y) /\
    (forall child parent, choice_edge child parent -> rank child < rank parent).
Proof.
  intros [rank [Stable Decrease]].
  destruct (choice_edge_cycle 1) as [AB [BC CA]].
  pose proof (Decrease _ _ AB) as H1.
  pose proof (Decrease _ _ BC) as H2.
  pose proof (Decrease _ _ CA) as H3.
  pose proof (Stable _ _ (progress_choice_same_view 0)) as Eq.
  lia.
Qed.

(** Препятствие сохраняется при ограничении обоих концов рёбер достижимыми
    контекстами. В дополнение во всех контекстах одновременно есть
    ограниченный вывод атома высоты один и вывод запроса высоты ноль.
    Локальный контракт единственного правила цикла выполняется для всех
    контекстов и уровней. Это ещё не доказательство полного
    [symbolic_invariant] для всех формул символического замыкания. *)
Theorem progress_reachable_fixed_resource_obstruction :
  (forall n, symbolic_context_reachable choice_atom (choice_context 0)
    (choice_context n)) /\
  (forall n, bounded_uniform 1 0 0
    (Sound.translate_context (choice_context n)) Empty_set closed_environment
    (RT.translate_goal choice_atom)) /\
  (forall n, bounded_uniform 0 0 0
    (Sound.translate_context (choice_context n)) Empty_set closed_environment
    (RT.translate_goal (@RF.GTrue Empty_set))) /\
  (forall ctx (env : environment Empty_set) old level,
    local_symbolic_rule RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0))
      choice_continuation ctx env old level) /\
  ~ exists rank : choice_node -> nat,
    (forall x y, progress_same_view x y -> rank x = rank y) /\
    (forall child parent, choice_edge child parent ->
      symbolic_context_reachable choice_atom (choice_context 0) (fst child) ->
      symbolic_context_reachable choice_atom (choice_context 0) (fst parent) ->
      rank child < rank parent).
Proof.
  repeat split.
  - exact progress_choice_context_reachable.
  - exact progress_choice_bounded_atom.
  - exact progress_choice_bounded_query.
  - exact choice_local_contract.
  - intros [rank [Stable Decrease]].
    destruct (choice_edge_cycle 1) as [AB [BC CA]].
    pose proof (Decrease _ _ AB
      (progress_choice_context_reachable 1)
      (progress_choice_context_reachable 1)) as H1.
    pose proof (Decrease _ _ BC
      (progress_choice_context_reachable 2)
      (progress_choice_context_reachable 1)) as H2.
    pose proof (Decrease _ _ CA
      (progress_choice_context_reachable 2)
      (progress_choice_context_reachable 2)) as H3.
    pose proof (Stable _ _ (progress_choice_same_view 0)) as Eq.
    lia.
Qed.
