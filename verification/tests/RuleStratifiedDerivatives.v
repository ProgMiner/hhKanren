From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformObservations
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.
Module RSound := RuleTranslationContext.

(** * Символические уровни и лексическая область производной

    Ниже исследуется одна конкретная глобальная стратификация. Запрос
    доказывается чистым конечным выводом в конечном контексте предыдущего
    уровня; применяются полный matcher, точная производная и scoped
    factorization. Это не операционный сертификат.

    Определение намеренно не объявляется окончательным решением: чистый
    перевод запроса может сам содержать вложенный закон [GRule]. Кроме того,
    глобальное объединение производных забывает их лексические области. *)

(** Уровень содержит исходную программу, предыдущий уровень и производные,
    запросы которых выводимы в конечных списках предыдущего уровня.
    Контракт не утверждает, что эти списки совместно достижимы при поиске. *)
Inductive stratified {B0} (root : RF.goal B0) (program : RF.context)
    : nat -> RF.closure -> Prop :=
| Strat_program : forall c, In c program -> stratified root program 0 c
| Strat_lift : forall i c, stratified root program i c ->
    stratified root program (S i) c
| Strat_derived : forall i B (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)) k
    ctx (env : environment B) old level initial vs a' d' matching theta bound,
    symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
    (forall c, In c ctx -> stratified root program i c) ->
    RF.context_wf old level ctx ->
    PF.environment_wf old level env ->
    RF.goal_wf old level (RF.GRule q n a d k) ->
    scoped_instance initial -> scoped_instance theta ->
    SI.symbolic_factor old theta initial theta ->
    symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', matching) ->
    uniform bound level
      (solution_context theta (RSound.translate_context ctx)) B
      (solution_environment theta env)
      (solution_goal theta (RT.translate_goal q)) ->
    stratified root program (S i)
      {| RF.closure_binders := B;
         RF.closure_clause := SG.symbolic_derived theta
           (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx;
         RF.closure_env := env |}.

(** Чистый вывод уровня использует конечный список формул этого уровня.
    Он сохраняет обычные лексические операции [uniform], но не запрещает
    глобально использовать любую производную, оказавшуюся в этом списке. *)
Definition stratified_uniform {B0} (root : RF.goal B0) program i
    bound level B (env : environment B) (g : PF.goal B) : Prop :=
  exists ctx,
    (forall c, In c ctx -> stratified root program i c) /\
    uniform bound level (RSound.translate_context ctx) B env g.

(** Объединение конечных уровней с конечным чистым выводом. Это наименьшее
    объединение именно заданных выше уровней, а не утверждение о
    продуктивности Rule-поиска. *)
Definition stratified_limit {B0} (root : RF.goal B0) program
    bound level B (env : environment B) (g : PF.goal B) : Prop :=
  exists i, stratified_uniform root program i bound level B env g.

(** Факт [p] добавляется только в продолжении данного вызова. *)
Definition scoped_fact : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 0 (Cst 0);
     RF.closure_env := closed_environment |}.

(** Точное правило: запрос и продолжение истинны. *)
Definition scoped_rule : RF.goal Empty_set :=
  RF.GRule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) RF.GTrue.

(** Правая ветвь сначала завершает правило, а затем обращается к [p] уже
    вне области его продолжения. Левая ветвь гарантирует исходный вывод. *)
Definition scoped_root : RF.goal Empty_set :=
  RF.GOr RF.GTrue (RF.GAnd scoped_rule (RF.GAtom 0 (Cst 0))).

(** Подготовка использует действительный полный matcher. *)
Lemma scoped_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0)) =
  Some ([], RF.GTrue, RF.DAtom 0 (Cst 0), StoreImpl.empty).
Proof. reflexivity. Qed.

(** Вычисляется именно добавляемый локальный факт. *)
Lemma scoped_derived :
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
    RF.GTrue RF.GTrue (RF.DAtom 0 (Cst 0)) [] [] =
  RF.closure_clause scoped_fact.
Proof. reflexivity. Qed.

(** Локальный инвариант выполнен во всех контекстах и для всех совместимых
    подстановок: продолжение не использует ни закон, ни производную. *)
Lemma scoped_rule_local :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0))
    RF.GTrue ctx env old level.
Proof.
  intros ctx env old level.
  unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepare bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  cbn zeta. simpl. constructor.
Qed.

(** Правило действительно встречается в исходной формуле. *)
Lemma scoped_rule_reachable :
  symbolic_reachable scoped_root [] (Symbolic_goal Empty_set scoped_rule).
Proof.
  unfold scoped_root.
  eapply Reach_child.
  - eapply Reach_child; [apply Reach_root|apply Child_or_r].
  - apply Child_and_l.
Qed.

(** В пустой программе нулевой уровень пуст. *)
Lemma scoped_level_zero_empty : forall c, ~ stratified scoped_root [] 0 c.
Proof.
  intros c H. inversion H; subst. contradiction.
Qed.

(** На первом уровне факт появляется после чистого вывода истинного запроса
    в пустом конечном контексте. Циклической зависимости здесь нет. *)
Lemma scoped_fact_level_one : stratified scoped_root [] 1 scoped_fact.
Proof.
  replace scoped_fact with
    {| RF.closure_binders := Empty_set;
       RF.closure_clause := SG.symbolic_derived (fun x => LVar x)
         (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
         RF.GTrue RF.GTrue (RF.DAtom 0 (Cst 0)) [] [];
       RF.closure_env := closed_environment |} by reflexivity.
  eapply Strat_derived with
    (q := RF.GTrue) (n := 0) (a := RF.GTrue)
    (d := RF.DAtom 0 (Cst 0)) (k := RF.GTrue)
    (ctx := []) (env := closed_environment) (old := 0) (level := 0)
    (initial := fun x => LVar x) (vs := []) (a' := RF.GTrue)
    (d' := RF.DAtom 0 (Cst 0)) (matching := StoreImpl.empty)
    (theta := fun x => LVar x) (bound := 0).
  - exact scoped_rule_reachable.
  - intros c H. inversion H.
  - constructor.
  - intros [].
  - simpl. tauto.
  - apply scoped_identity.
  - apply scoped_identity.
  - intros x H. simpl. reflexivity.
  - exact scoped_prepare.
  - simpl. constructor.
Qed.

(** Исходная цель действительно имеет конечный чистый вывод в пустой
    программе; для него выбирается левая ветвь дизъюнкции. *)
Lemma scoped_initial_uniform :
  uniform 0 0 [] Empty_set closed_environment (RT.translate_goal scoped_root).
Proof.
  unfold scoped_root. simpl. apply U_or_l. constructor.
Qed.

(** Но атом вне продолжения не имеет вывода в исходном контексте. *)
Lemma scoped_atom_empty : forall bound level,
  ~ uniform bound level [] Empty_set closed_environment (PF.GAtom 0 (Cst 0)).
Proof.
  intros bound level U.
  apply herbrand_uniform_atomic_back in U.
  simpl in U. destruct U as [c [H _]]. inversion H.
Qed.

(** После глобального объединения первый уровень позволяет доказать атом
    вне лексической области вызова; чистый вывод конечен и использует ровно
    одну производную. *)
Lemma scoped_atom_globally_provable :
  uniform 0 0 (RSound.translate_context [scoped_fact]) Empty_set
    closed_environment (PF.GAtom 0 (Cst 0)).
Proof.
  eapply U_atom with (c := RSound.translate_closure scoped_fact).
  - simpl. auto.
  - unfold RSound.translate_closure, scoped_fact. simpl.
    apply UB_fact. reflexivity.
Qed.

(** Правая ветвь целиком выводима из глобального первого уровня. *)
Lemma scoped_right_at_limit :
  stratified_limit scoped_root [] 0 0 Empty_set closed_environment
    (RT.translate_goal (RF.GAnd scoped_rule (RF.GAtom 0 (Cst 0)))).
Proof.
  exists 1, [scoped_fact]. split.
  - intros c [E|[]]. subst c. exact scoped_fact_level_one.
  - simpl. apply U_and.
    + unfold scoped_rule. simpl. apply U_and; [constructor|].
      apply U_implies. constructor.
    + exact scoped_atom_globally_provable.
Qed.

(** Та же ветвь в исходном контексте недоказуема: область действия
    производной заканчивается до проверки второго конъюнкта. *)
Lemma scoped_right_not_initial :
  ~ uniform 0 0 [] Empty_set closed_environment
      (RT.translate_goal (RF.GAnd scoped_rule (RF.GAtom 0 (Cst 0)))).
Proof.
  intro U.
  pose proof (uniform_and_observation _ _ _ _ _ _ U) as H.
  simpl in H. exact (scoped_atom_empty 0 0 (proj2 H)).
Qed.

(** Даже на входе с исходным чистым выводом конечный стратифицированный
    уровень не является консервативной глобальной программой. Это не
    исключает другую, лексически индексированную наименьшую точку и не
    опровергает полноту для исходной цели. *)
Theorem stratification_does_not_preserve_scope :
  uniform 0 0 [] Empty_set closed_environment (RT.translate_goal scoped_root) /\
  (forall ctx (env : environment Empty_set) old level,
    local_symbolic_rule RF.GTrue 0 RF.GTrue (RF.DAtom 0 (Cst 0))
      RF.GTrue ctx env old level) /\
  stratified scoped_root [] 1 scoped_fact /\
  uniform 0 0 (RSound.translate_context [scoped_fact]) Empty_set
    closed_environment (PF.GAtom 0 (Cst 0)) /\
  ~ uniform 0 0 [] Empty_set closed_environment (PF.GAtom 0 (Cst 0)).
Proof.
  repeat split.
  - exact scoped_initial_uniform.
  - exact scoped_rule_local.
  - exact scoped_fact_level_one.
  - exact scoped_atom_globally_provable.
  - apply scoped_atom_empty.
Qed.

Print Assumptions scoped_prepare.
Print Assumptions scoped_derived.
Print Assumptions scoped_rule_local.
Print Assumptions scoped_rule_reachable.
Print Assumptions scoped_level_zero_empty.
Print Assumptions scoped_fact_level_one.
Print Assumptions scoped_initial_uniform.
Print Assumptions scoped_atom_empty.
Print Assumptions scoped_atom_globally_provable.
Print Assumptions scoped_right_at_limit.
Print Assumptions scoped_right_not_initial.
Print Assumptions stratification_does_not_preserve_scope.
