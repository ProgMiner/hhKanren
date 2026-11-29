From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Pure.PureFormulas Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.RuleTranslationContext
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RT := RuleTranslation.
Module RSound := RuleTranslationContext.

(** * Число синтаксических [GRule] как кандидат меры

    Подсчитываются все конструкции полного взаимного синтаксиса. Пример
    ниже показывает, что при раскрытии программного правила его тело
    появляется в активной цели, но исходная программная формула остаётся
    в контексте. Поэтому простая сумма числа [GRule] в контексте и цели
    может возрасти уже до входа в какое-либо [GRule].

    Это не опровержение ранга конкретного чистого вывода: справедливый поиск
    может использовать и другую ветвь. Пример исключает только наивную
    меру по синтаксису секвенции без учёта используемого доказательства.
    Поэтому далее ранжируется выбранный чистый вывод: метки сохраняют
    происхождение узлов перевода [GRule] даже внутри программных формул,
    а не просто подсчитывают весь доступный контекст. *)

(** Взаимный подсчёт включает все компоненты вложенного [GRule]. *)
Fixpoint goal_rule_count {B} (g : RF.goal B) : nat :=
  match g with
  | RF.GAtom _ _ | RF.GEq _ _ | RF.GTrue | RF.GFalse => 0
  | RF.GAnd a b | RF.GOr a b => goal_rule_count a + goal_rule_count b
  | RF.GExists a | RF.GForall a => goal_rule_count a
  | RF.GImplies d a => clause_rule_count d + goal_rule_count a
  | RF.GRule q _ a d k =>
      S (goal_rule_count q + goal_rule_count a + clause_rule_count d +
        goal_rule_count k)
  end
with clause_rule_count {B} (d : RF.clause B) : nat :=
  match d with
  | RF.DAtom _ _ => 0
  | RF.DImplies g _ _ => goal_rule_count g
  | RF.DForall a => clause_rule_count a
  | RF.DAnd a b => clause_rule_count a + clause_rule_count b
  end.

(** Число конструкций в лексическом контексте и текущей цели. *)
Definition sequent_rule_count {B} (ctx : RF.context) (g : RF.goal B) : nat :=
  fold_right (fun c n => clause_rule_count (RF.closure_clause c) + n) 0 ctx +
  goal_rule_count g.

(** Вложенное правило не препятствует выполнению тела. *)
Definition rank_nested_rule : RF.goal Empty_set :=
  RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 1 (Cst 0)) RF.GTrue.

(** Рекурсивное тело сперва проверяет вложенное правило, затем вызывает
    тот же предикат. *)
Definition rank_recursive_body : RF.goal Empty_set :=
  RF.GAnd rank_nested_rule (RF.GAtom 0 (Cst 0)).

(** Программный контекст содержит и рекурсивную, и базовую ветви. *)
Definition rank_recursive_clause : RF.clause Empty_set :=
  RF.DImplies rank_recursive_body 0 (Cst 0).

(** Замыкание рекурсивной программной формулы. *)
Definition rank_recursive_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := rank_recursive_clause;
     RF.closure_env := closed_environment |}.

(** Независимый базовый факт обеспечивает конечный чистый вывод. *)
Definition rank_base_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 0 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Обе программные альтернативы лексически доступны. *)
Definition rank_recursive_program : RF.context :=
  [rank_recursive_closure; rank_base_closure].

(** Начальное состояние без связей. *)
Definition rank_recursive_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Пустое хранилище нормализуемо: в нём нет связей, требующих
    нормализации. *)
Lemma rank_recursive_empty_normal :
  store_normalizes (store rank_recursive_state).
Proof.
  intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** Совпадающие константные головы унифицируются без изменения состояния:
    оба обхода сразу возвращают константу, а равное уравнение удаляется. *)
Lemma rank_recursive_unify :
  unify [(Cst 0, Cst 0)] rank_recursive_state (Some rank_recursive_state).
Proof.
  apply (proj2 (unify_iff_unify_work _ _ _ rank_recursive_empty_normal)).
  eapply Unify_walk.
  - apply Walk_constant.
  - apply Walk_constant.
  - apply Unify_equal. apply Unify_done.
Qed.

(** Имеется конечный равномерный вывод исходного атома через базовый факт;
    рекурсивная альтернатива для этого вывода не нужна. *)
Lemma rank_recursive_source_uniform :
  uniform 0 0 (RSound.translate_context rank_recursive_program)
    Empty_set closed_environment (RT.translate_goal (RF.GAtom 0 (Cst 0))).
Proof.
  eapply U_atom with (c := RSound.translate_closure rank_base_closure).
  - unfold RSound.translate_context, rank_recursive_program.
    simpl. now right; left.
  - unfold RSound.translate_closure, rank_base_closure. simpl.
    apply UB_fact. reflexivity.
Qed.

(** При выборе рекурсивной программной альтернативы корректный конечный
    префикс планировщика делает её тело активным, сохраняя исходный контекст.
    Следовательно, на активной секвенции число [GRule] возрастает с одного
    до двух, несмотря на наличие конечного чистого вывода исходного атома. *)
Theorem rank_sequent_count_can_increase :
  exists tree,
  RS.tree_reaches
    (RS.RLeaf rank_recursive_program closed_environment 0
      (RF.GAtom 0 (Cst 0)) rank_recursive_state) tree /\
  active_subtree tree
    (RS.RLeaf rank_recursive_program closed_environment 0
      rank_recursive_body rank_recursive_state) /\
  sequent_rule_count rank_recursive_program (@RF.GAtom Empty_set 0 (Cst 0)) <
  sequent_rule_count rank_recursive_program rank_recursive_body.
Proof.
  eexists. split.
  - eapply RS.Reaches_step.
    + eapply RS.Step_atom. reflexivity.
    + eapply RS.Reaches_step.
      * unfold rank_recursive_program at 1.
        unfold rank_recursive_closure.
        apply RS.Step_select_cons.
      * eapply RS.Reaches_step.
        -- apply RS.Step_sum_more.
           unfold rank_recursive_clause.
           eapply RS.Step_back_implies_success; [reflexivity|].
           exact rank_recursive_unify.
        -- constructor.
  - split.
    + apply Active_sum_right. constructor.
    + unfold sequent_rule_count, rank_recursive_program,
        rank_recursive_closure, rank_base_closure, rank_recursive_clause,
        rank_recursive_body, rank_nested_rule.
      simpl. lia.
Qed.
