From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformTransport
  Pure.Uniform.PureUniformObservations
  Pure.Search.PureSearchPreparation Pure.Search.PureSearchLifting
  Rule.RuleFormulas
  Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.RuleTranslationContext
  Rule.Search.Scheduling.RuleSearchSchedulingFairness
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.Derived.RuleDerivedUniform
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.Search.RuleSearchSoundness Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Preparation.RulePreparationDerive.

Require Export Rule.Search.Completeness.RuleSearchCompletenessMatchingEligibility.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RS := RuleSearch.
Module RSound := RuleTranslationContext.
Module SG := RulePreparationSymbolicGeneralization.
Module SI := RulePreparationSymbolicInterface.
Module PF := PureFormulas.
Module RSI := RuleSearchInvariants.

(** * Символическая достижимость

    Символическое замыкание по формулам не является трассой поиска:
    оно не проверяет совместную достижимость формул контекста. Локальный
    перенос ниже говорит о заданном решении запроса. Для условной
    полноты нужны ещё выбор позиции при каноническом входе и связь
    с реально выданным состоянием. Эту связь подготавливают
    операционные леммы о подготовке и представляющем ответе. *)

(** ** Локальный контракт запроса [GRule] *)

(** Локальное условие для одного [GRule]. По [query_solution] здесь
    квантифицируют явно: используется именно конкретная производная,
    вычисленная по этому решению. Условие
    проверяет все допустимые решения, согласованные с целевым одной
    остаточной подстановкой; никакие ответы поиска не упоминаются. *)
Definition local_symbolic_rule {B} (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) (ctx : RF.context) (env : environment B)
    old level : Prop :=
  forall initial vs a' d' matching,
  scoped_instance initial ->
  symbolic_prepare old level initial env q n a d =
    Some (vs, a', d', matching) ->
  forall bound target query_solution residual,
  scoped_instance target -> scoped_instance query_solution ->
  scoped_instance residual ->
  SI.symbolic_factor old query_solution initial query_solution ->
  SI.symbolic_factor old target query_solution residual ->
  uniform bound level
    (solution_context query_solution (RSound.translate_context ctx)) B
    (solution_environment query_solution env)
    (solution_goal query_solution (RT.translate_goal q)) ->
  let law := {| PF.closure_binders := B;
    PF.closure_clause := RT.law n (RT.translate_goal a)
      (RT.translate_clause d);
    PF.closure_env := env |} in
  uniform bound level
    (solution_context target (law :: RSound.translate_context ctx)) B
    (solution_environment target env)
    (solution_goal target (RT.translate_goal k)) ->
  let derived := {| PF.closure_binders := B;
    PF.closure_clause := RT.translate_clause
      (SG.symbolic_derived query_solution
        (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx);
    PF.closure_env := env |} in
  uniform bound level
    (solution_context residual
      (derived :: solution_context query_solution
        (RSound.translate_context ctx))) B
    (solution_environment residual (solution_environment query_solution env))
      (solution_goal residual
        (solution_goal query_solution (RT.translate_goal k))).

(** Каноническое решение расширенного store удовлетворяет именно введённой
    символической совместимости, причём равенство верно на всех уровнях.
    Это не предполагает, что расширенное состояние является ответом. *)
Lemma canonical_query_compatible :
  forall old initial mid (Sin : store_normalizes (store initial))
    (Smid : store_normalizes (store mid)),
  lookup_extends (store initial) (store mid) ->
  SI.symbolic_factor old (normal_substitution (store mid) Smid)
    (normal_substitution (store initial) Sin)
    (normal_substitution (store mid) Smid).
Proof.
  intros old initial mid Sin Smid Ext x Below.
  eapply RuleReductionSyntacticUniformReduction.canonical_lookup_factor; exact Ext.
Qed.

(** ** Символические дочерние формулы и достижимый контекст *)

(** Объединение двух категорий формул сохраняет их типы связанных имён. *)
Inductive symbolic_formula : Type :=
| Symbolic_goal : forall B, RF.goal B -> symbolic_formula
| Symbolic_clause : forall B, RF.clause B -> symbolic_formula.

(** Непосредственные подформулы полного синтаксиса. *)
Inductive symbolic_child : symbolic_formula -> symbolic_formula -> Prop :=
| Child_and_l : forall B (a b : RF.goal B),
    symbolic_child (Symbolic_goal B (RF.GAnd a b)) (Symbolic_goal B a)
| Child_and_r : forall B (a b : RF.goal B),
    symbolic_child (Symbolic_goal B (RF.GAnd a b)) (Symbolic_goal B b)
| Child_or_l : forall B (a b : RF.goal B),
    symbolic_child (Symbolic_goal B (RF.GOr a b)) (Symbolic_goal B a)
| Child_or_r : forall B (a b : RF.goal B),
    symbolic_child (Symbolic_goal B (RF.GOr a b)) (Symbolic_goal B b)
| Child_exists : forall B (a : RF.goal (option B)),
    symbolic_child (Symbolic_goal B (RF.GExists a)) (Symbolic_goal _ a)
| Child_forall : forall B (a : RF.goal (option B)),
    symbolic_child (Symbolic_goal B (RF.GForall a)) (Symbolic_goal _ a)
| Child_implies_clause : forall B (d : RF.clause B) a,
    symbolic_child (Symbolic_goal B (RF.GImplies d a)) (Symbolic_clause B d)
| Child_implies_goal : forall B (d : RF.clause B) a,
    symbolic_child (Symbolic_goal B (RF.GImplies d a)) (Symbolic_goal B a)
| Child_rule_query : forall B q n (a : RF.goal (RF.binders n B)) d k,
    symbolic_child (Symbolic_goal B (RF.GRule q n a d k)) (Symbolic_goal B q)
| Child_rule_premise : forall B q n (a : RF.goal (RF.binders n B)) d k,
    symbolic_child (Symbolic_goal B (RF.GRule q n a d k)) (Symbolic_goal _ a)
| Child_rule_conclusion : forall B q n (a : RF.goal (RF.binders n B)) d k,
    symbolic_child (Symbolic_goal B (RF.GRule q n a d k)) (Symbolic_clause _ d)
| Child_rule_continuation : forall B q n (a : RF.goal (RF.binders n B)) d k,
    symbolic_child (Symbolic_goal B (RF.GRule q n a d k)) (Symbolic_goal B k)
| Child_clause_body : forall B (g : RF.goal B) p t,
    symbolic_child (Symbolic_clause B (RF.DImplies g p t)) (Symbolic_goal B g)
| Child_clause_forall : forall B (d : RF.clause (option B)),
    symbolic_child (Symbolic_clause B (RF.DForall d)) (Symbolic_clause _ d)
| Child_clause_and_l : forall B (a b : RF.clause B),
    symbolic_child (Symbolic_clause B (RF.DAnd a b)) (Symbolic_clause B a)
| Child_clause_and_r : forall B (a b : RF.clause B),
    symbolic_child (Symbolic_clause B (RF.DAnd a b)) (Symbolic_clause B b).

(** Наименьшее символическое замыкание исходной цели и программы:
    разрешены подформулы и конкретная символическая производная каждого
    обнаруженного вызова. Оно не использует шаги, исполнение или ответы
    Rule-поиска. Каждая формула контекста уже достижима, но их совместная
    лексическая достижимость пока не проверяется; обобщение может появиться
    в аппроксимации без соответствующего конкретного исполнения. *)
Inductive symbolic_reachable {B0} (root : RF.goal B0)
    (program : RF.context) : symbolic_formula -> Prop :=
| Reach_root : symbolic_reachable root program (Symbolic_goal B0 root)
| Reach_program : forall c, In c program ->
    symbolic_reachable root program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))
| Reach_child : forall f child,
    symbolic_reachable root program f -> symbolic_child f child ->
    symbolic_reachable root program child
| Reach_derived : forall B (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)) k
    ctx (env : environment B) old level initial vs a' d' matching theta,
    symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
    (forall c, In c ctx ->
      symbolic_reachable root program
        (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
    RF.context_wf old level ctx ->
    PF.environment_wf old level env ->
    RF.goal_wf old level (RF.GRule q n a d k) ->
    scoped_instance initial -> scoped_instance theta ->
    SI.symbolic_factor old theta initial theta ->
    symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', matching) ->
    symbolic_reachable root program (Symbolic_clause B
      (SG.symbolic_derived theta (fun x => StoreImpl.lookup x matching)
        env q a' d' vs ctx)).

(** Символическое замыкание содержит конкретную производную любой успешно
    подготовленной конструкции: предъявляется только нормализуемое
    промежуточное состояние, а не его достижимость или ответ поиска. *)
Lemma symbolic_reachable_derive_ctx :
  forall B0 (root : RF.goal B0) program B (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)) k
    ctx (env : environment B) level s (S : store_normalizes (store s))
    vs a' d' matching prepared mid (Smid : store_normalizes (store mid)),
  symbolic_reachable root program (Symbolic_goal B (RF.GRule q n a d k)) ->
  (forall c, In c ctx ->
    symbolic_reachable root program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  RF.context_wf (next_id s) level ctx ->
  PF.environment_wf (next_id s) level env ->
  RF.goal_wf (next_id s) level (RF.GRule q n a d k) ->
  scoped_instance (normal_substitution (store s) S) ->
  scoped_instance (normal_substitution (store mid) Smid) ->
  SI.symbolic_factor (next_id s) (normal_substitution (store mid) Smid)
    (normal_substitution (store s) S) (normal_substitution (store mid) Smid) ->
  RP.prepare level s S env q n a d =
    Some (vs, a', d', matching, prepared) ->
  symbolic_reachable root program
    (Symbolic_clause B (RulePreparationDerive.derive_ctx mid Smid env q a' d'
      vs matching ctx)).
Proof.
  intros B0 root program B q n a d k ctx env level s S vs a' d' matching
    prepared mid Smid Reach Context CW EW GW Initial Mid Factor Prepare.
  rewrite <- SG.symbolic_derived_derive_ctx.
  eapply Reach_derived with (q := q) (n := n) (a := a) (d := d) (k := k)
    (old := next_id s) (level := level)
    (initial := normal_substitution (store s) S); eauto.
  eapply symbolic_prepare_prepare; exact Prepare.
Qed.

(** [symbolic_invariant] требует [local_symbolic_rule] для каждого [GRule]
    символического замыкания, каждого контекста из символически достижимых
    программных формул и всяких корректных окружения и границ. Локальный
    контракт рассматривает успешную символическую подготовку, согласованные
    scoped-подстановки запроса, цели и остатка и два чистых вывода:
    запроса и продолжения с законом. Он требует вывод продолжения с именно
    той производной, которая построена по решению запроса.
    Это гипотеза, а не определение полноты или условие наличия ответа. *)
Definition symbolic_invariant {B} (root : RF.goal B) (program : RF.context) :=
  forall C (q : RF.goal C) n (a : RF.goal (RF.binders n C))
    (d : RF.clause (RF.binders n C)) k ctx (env : environment C) old level,
  symbolic_reachable root program (Symbolic_goal C (RF.GRule q n a d k)) ->
  (forall c, In c ctx ->
    symbolic_reachable root program
      (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c))) ->
  RF.context_wf old level ctx -> PF.environment_wf old level env ->
  RF.goal_wf old level (RF.GRule q n a d k) ->
  local_symbolic_rule q n a d k ctx env old level.

(** Каждый элемент текущей программы находится в символическом замыкании
    исходной задачи; окружения не отождествляются. *)
Definition symbolic_context_reachable {B} (root : RF.goal B)
    (program ctx : RF.context) : Prop :=
  forall c, In c ctx ->
  symbolic_reachable root program
    (Symbolic_clause (RF.closure_binders c) (RF.closure_clause c)).

(** ** Представляющие ответы для истины, равенства и факта *)

(** Базовый случай полной формулировки: истина немедленно выдаёт текущее
    состояние, представляющее заданную допустимую модель его хранилища.
    В общем случае кванторы расположены иначе: для каждого заданного [rho]
    может выбираться свой ответ и свой остаток представления. *)
Lemma rule_search_true_complete :
  forall B (ctx : RF.context) (env : environment B) level s rho tr,
  store_model rho (store s) ->
  scoped_instance rho ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level RF.GTrue s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level s rho tr Model Scoped Exec.
  inversion Exec; subst.
  match goal with
  | H : RS.step (RS.RLeaf _ _ _ RF.GTrue _) _ _ |- _ =>
      pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ H) as G
  end.
  cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
  inversion G; subst.
  exists s. split; [constructor|].
  now apply model_represents_itself.
Qed.

(** Полнота равенства использует общую факторизацию унификатора; формулы
    контекста и наличие вложенных [GRule] на этот случай не влияют. *)
Lemma rule_search_equality_complete :
  forall B (ctx : RF.context) (env : environment B) level a b s rho tr,
  RS.leaf_wf ctx env level (RF.GEq a b) s ->
  store_model rho (store s) -> scoped_instance rho ->
  uniform (next_id s) level
    (solution_context rho (RSound.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RT.translate_goal (RF.GEq a b))) ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level (RF.GEq a b) s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level a b s rho tr W Model Scoped U Exec.
  pose proof (uniform_equality_observation _ _ _ _ _ _ U) as Eq.
  simpl in Eq. repeat rewrite apply_bound_env_solution_term in Eq.
  destruct W as [SW [CW [EW [AW BW]]]].
  destruct (instantiate_wf a env (next_id s) level (apply_bound_env env a)
    AW EW eq_refl) as [A _].
  destruct (instantiate_wf b env (next_id s) level (apply_bound_env env b)
    BW EW eq_refl) as [B0 _].
  destruct (equation_has_representing_unifier _ _ _ _ SW A B0
    Model Scoped Eq) as [out [Unify Rep]].
  assert (Step : RS.step (RS.RLeaf ctx env level (RF.GEq a b) s)
    (RS.RAnswer out) RS.RStop).
  { eapply RS.Step_eq_success; [reflexivity|reflexivity|exact Unify]. }
  inversion Exec; subst.
  match goal with
  | H : RS.step (RS.RLeaf ctx env level (RF.GEq a b) s) _ _ |- _ =>
      destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step H)
        as [L C]; subst
  end.
  exists out; split; [constructor|exact Rep].
Qed.

(** Факт обратной цепочки также полностью сводится к общности унификации. *)
Lemma rule_backchain_fact_complete :
  forall B (ctx : RF.context) (env : environment B) level p head target s rho tr,
  RS.backchain_wf ctx env level (RF.DAtom p head) target s ->
  store_model rho (store s) -> scoped_instance rho ->
  subst_logical rho (apply_bound_env env head) = subst_logical rho target ->
  RS.executes (RS.RRunning (RS.RBackchain ctx env level
    (RF.DAtom p head) p target s)) tr ->
  exists out, in_stream (RS.RAnswer out) tr /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level p head target s rho tr W M SC Eq Ex.
  destruct W as [SW [CW [EW [HW TW]]]].
  destruct (instantiate_wf head env (next_id s) level (apply_bound_env env head)
    HW EW eq_refl) as [Head _].
  destruct (equation_has_representing_unifier _ _ _ _ SW Head (proj1 TW)
    M SC Eq) as [out [Unify Rep]].
  assert (Step : RS.step
    (RS.RBackchain ctx env level (RF.DAtom p head) p target s)
    (RS.RAnswer out) RS.RStop).
  { eapply RS.Step_back_atom_success; [reflexivity|exact Unify]. }
  inversion Ex; subst.
  match goal with
  | H : RS.step (RS.RBackchain ctx env level (RF.DAtom p head) p target s) _ _
      |- _ =>
      destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Step H)
        as [L C]; subst
  end.
  exists out; split; [constructor|exact Rep].
Qed.

(** ** Граница подготовленного запроса и факторизация ответа *)

(** Успешная подготовка не решает запрос, но создаёт корректный лист
    запроса с прежним store. Из ограниченного вывода перевода [GRule]
    извлекается вывод запроса строго меньшей высоты; граница имён
    увеличивается на количество свежих имён подготовки. *)
Lemma rule_prepared_query_bounded :
  forall h B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k s
    (S : store_normalizes (store s)) vs a' d' sigma prepared rho,
  RS.prepare_wf ctx env level q n a d k s ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared) ->
  store_model rho (store s) ->
  bounded_uniform (Datatypes.S h) (next_id s) level
    (solution_context rho (RSound.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RT.translate_goal (RF.GRule q n a d k))) ->
  RS.leaf_wf ctx env level q prepared /\
  store_model rho (store prepared) /\
  bounded_uniform h (next_id prepared) level
    (solution_context rho (RSound.translate_context ctx)) B
    (solution_environment rho env) (solution_goal rho (RT.translate_goal q)).
Proof.
  intros h B ctx env level q n a d k s S vs a' d' sigma prepared rho W P M U.
  destruct (RS.prepare_state_invariant B level s S env q n a d vs a' d'
    sigma prepared (proj1 W) P) as [SW [Next Store]].
  assert (QueryW : RS.leaf_wf ctx env level q prepared).
  { pose proof (RSI.prepare_success_structural B ctx env level q n a d k s
      (next_id s) S vs a' d' sigma prepared W (le_n _) P) as H.
    simpl in H. destruct H as [inner [_ [[Leaf _] _]]]. exact Leaf. }
  pose proof (bounded_uniform_and_observation _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct (Obs h eq_refl) as [Query _].
  split; [exact QueryW|]. split.
  - rewrite Store. exact M.
  - eapply (proj1 bounded_uniform_bound_mutual); [exact Query|lia].
Qed.

(** Один остаток представления ответа запроса одновременно факторизует
    целевое решение через его каноническую подстановку на всех старых
    идентификаторах и всех уровнях. Новых ограничений на образы нет. *)
Lemma rule_query_answer_single_factor :
  forall old prepared mid rho (Smid : store_normalizes (store mid)),
  old <= next_id prepared ->
  represents_below (next_id prepared) rho mid ->
  exists residual, scoped_instance residual /\ store_model residual (store mid) /\
    SI.symbolic_factor old rho (normal_substitution (store mid) Smid) residual.
Proof.
  intros old prepared mid rho Smid Bound [residual [Scoped [Model Rep]]].
  exists residual. split; [exact Scoped|]. split; [exact Model|].
  intros x X. symmetry.
  eapply Rep; [lia|apply normal_substitution_correct].
Qed.

(** Если остаток моделирует store, факторизация через нормальную
    подстановку совпадает с ним на старой границе. *)
Lemma rule_query_factor_same_below :
  forall old st (S : store_normalizes st) rho residual,
  store_model residual st ->
  SI.symbolic_factor old rho (normal_substitution st S) residual ->
  same_below old rho residual.
Proof.
  intros old st S rho residual Model Factor x X.
  transitivity (subst_logical residual (normal_substitution st S x)).
  - symmetry. now apply Factor.
  - symmetry. exact (normal_instance st (LVar x) (normal_substitution st S x)
      residual (normal_substitution_correct st S x) Model).
Qed.

(** Фактический ответ любого корректного запроса, включая вложенные
    [GRule], даёт чистый равномерный вывод на некоторой достаточной
    границе. Локальная forward-гипотеза снята уже доказанной теоремой
    [concrete_forward_uniform_complete]. Здесь не утверждается, что
    полученная граница не превосходит счётчика ответа. *)
Lemma rule_query_answer_uniform :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) s mid qt (Smid : store_normalizes (store mid)),
  RS.leaf_wf ctx env level q s ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level q s)) qt ->
  in_stream (RS.RAnswer mid) qt ->
  exists bound, next_id s <= bound /\
    uniform bound level
      (solution_context (normal_substitution (store mid) Smid)
        (RSound.translate_context ctx)) B
      (solution_environment (normal_substitution (store mid) Smid) env)
      (solution_goal (normal_substitution (store mid) Smid)
        (RT.translate_goal q)).
Proof.
  intros B ctx env level q s mid qt Smid W Ex In.
  destruct (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_reaches
    (RS.RLeaf ctx env level q s) mid qt Ex) In) as [u [next [R Step]]].
  eapply RuleReductionSyntacticUniformReduction.rule_answer_reaches_uniform;
    [exact RuleDerivedUniform.concrete_forward_uniform_complete
    |exact W|exact R|exact Step].
Qed.

(** ** Остаточная подстановка и выдача продолжения *)

(** Продолжение с двукратной подстановкой из символического контракта
    переносится к фактическому store ответа. Совпадение контекстов и
    окружений выражается отношением замыканий и поточечным равенством,
    без функциональной экстенсиональности. Граница вывода не уменьшается. *)
Lemma symbolic_continuation_absorb_store :
  forall B (base : PF.context) (env : environment B) (g : PF.goal B)
    derived old level bound st (S : store_normalizes st) residual,
  PF.context_wf old level base -> PF.environment_wf old level env ->
  PF.goal_wf old level g -> store_model residual st ->
  let theta := normal_substitution st S in
  uniform bound level
    (solution_context residual (derived :: solution_context theta base)) B
    (solution_environment residual (solution_environment theta env))
    (solution_goal residual (solution_goal theta g)) ->
  uniform bound level (solution_context residual (derived :: base)) B
    (solution_environment residual env) (solution_goal residual g).
Proof.
  intros B base env g derived old level bound st S residual CW EW GW Model.
  cbn zeta. intro U.
  set (theta := normal_substitution st S) in *.
  assert (Agree : RuleReductionSyntacticUniformReduction.scoped_agree old level
    (fun x => subst_logical residual (theta x)) residual).
  { intros x Id Lev. unfold theta.
    now apply model_absorbs_normal_substitution. }
  rewrite (proj1 RuleReductionSyntacticMatchTransport.solution_goal_compose_both
    B g residual theta) in U.
  rewrite (proj1 RuleReductionSyntacticUniformReduction.solution_formulas_scoped_agree
    B g old level _ _ GW Agree) in U.
  pose proof (RuleReductionSyntacticUniformReduction.composed_solution_context_rel
    old level base residual theta residual CW Agree) as [Forward Backward].
  eapply (proj1 lifting_uniform_pointwise_mutual); [exact U| |].
  - cbn [solution_context].
    split.
    + intros c [Eq|In].
      * subst c. exists (solution_closure residual derived). split; [now left|].
        destruct derived as [D dc de]. simpl. constructor. reflexivity.
      * destruct (Forward c In) as [c' [In' R]].
        exists c'. split; [now right|exact R].
    + intros c [Eq|In].
      * subst c. exists (solution_closure residual derived). split; [now left|].
        destruct derived as [D dc de]. simpl. constructor. reflexivity.
      * destruct (Backward c In) as [c' [In' R]].
        exists c'. split; [now right|exact R].
  - intro x. unfold solution_environment.
    rewrite subst_logical_compose.
    eapply RuleReductionSyntacticUniformReduction.instance_scoped_agree; eauto.
Qed.

(** Если конкретное продолжение данного ответа что-либо наблюдает,
    справедливый планировщик переносит наблюдение в исполнение исходного
    [GRule]. Здесь не утверждается, что продолжение выдаёт ответ. *)
Lemma rule_rule_continuation_fair :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) k s
    (S : store_normalizes (store s)) vs a' d' sigma prepared
    mid (Smid : store_normalizes (store mid)) qt ct tr r,
  RS.prepare_wf ctx env level q n a d k s ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared) ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level q prepared)) qt ->
  RS.executes (RS.RRunning
    (RS.resume_rule (RuleSearchScheduling.prepared_rule_continuation
      B ctx env level q a' d' vs sigma k) mid Smid)) ct ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level (RF.GRule q n a d k) s)) tr ->
  in_stream (RS.RAnswer mid) qt -> in_stream r ct -> in_stream r tr.
Proof.
  intros B ctx env level q n a d k s S vs a' d' sigma prepared mid Smid
    qt ct tr r W P QEx CEx Ex Qin Cin.
  assert (Enter : RS.step (RS.RLeaf ctx env level (RF.GRule q n a d k) s)
    RS.RTick (RS.RRunning (RS.RPrepare ctx env level q n a d k s))).
  { apply RS.Step_rule_enter. }
  assert (Prep : RS.step (RS.RPrepare ctx env level q n a d k s) RS.RTick
    (RS.RRunning (RuleSearchScheduling.prepared_rule_product
      B ctx env level q a' d' vs sigma k prepared))).
  { unfold RuleSearchScheduling.prepared_rule_product,
      RuleSearchScheduling.prepared_rule_continuation.
    eapply RS.Step_prepare_success with (S := S). exact P. }
  inversion Ex; subst.
  match goal with
  | H : RS.step (RS.RLeaf ctx env level (RF.GRule q n a d k) s) _ _ |- _ =>
      destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Enter H)
        as [E C]; subst
  end.
  match goal with
  | H : RS.executes (RS.RRunning (RS.RPrepare ctx env level q n a d k s)) _ |- _ =>
      inversion H; subst
  end.
  match goal with
  | H : RS.step (RS.RPrepare ctx env level q n a d k s) _ _ |- _ =>
      destruct (RuleSearchSchedulingStepDeterminism.step_unique _ _ _ _ _ Prep H)
        as [E C]; subst
  end.
  constructor. constructor.
  eapply RuleSearchScheduling.prepared_rule_product_executes_in;
    eassumption.
Qed.
