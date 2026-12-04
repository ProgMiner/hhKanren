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
Require Import HM.Lexical.HMLexicalSuppliedFrames.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.
Module SG := RulePreparationSymbolicGeneralization.

(** * Форма фаз и происхождение лексического стека

    Позиция [goal] хранит текущую цель; [back] — выбранную клаузу,
    предикат и уже раскрытый терм вызывающего атома. Обе фазы хранят
    контекст и окружение. Индексы [old level alpha rho] задают границу
    выделенных идентификаторов, eigen-уровень, каноническую входную
    подстановку и отдельную целевую оценку соответственно.
    [guided_indexed_reachable] описывает символический путь по этим
    позициям, а не последовательность операционных [RS.step].
    Предоставленные кадры входят в исходный префикс; новые кадры на пути
    происходят из λ или [let]. *)

(** ** Синтаксический контроль прямого и обратного фокуса *)

(** Реальная производная сохраняет форму фактного связывания. *)
Lemma hm_family_raw_derived_fact :
    forall B (q a : RF.goal B) (d : RF.clause B) b
      theta matching (env : environment B) vs ctx,
    hm_binder_fact_tree b d ->
    hm_binder_fact_tree b
      (SG.symbolic_derived theta matching env q a d vs ctx).
Proof.
  intros B q a d b theta matching env vs ctx Fact.
  unfold SG.symbolic_derived.
  apply hm_binder_fact_tree_close_many.
  apply hm_binder_fact_tree_substitution.
  now apply hm_binder_fact_tree_substitution.
Qed.

(** Синтаксическая форма прямого фокуса. Локальная импликация вводит
    мономорфный факт [binding], а заключение [rule] содержит внешний
    связанный ключ независимо от количества открываемых имён. *)
Fixpoint hm_family_goal_control {B} (g : RF.goal B) : Prop :=
  match g with
  | RF.GAnd a b | RF.GOr a b =>
      hm_family_goal_control a /\ hm_family_goal_control b
  | RF.GExists a | RF.GForall a => hm_family_goal_control a
  | RF.GImplies d k =>
      (exists b typ, d = binding_fact (BVar b) typ) /\
      hm_family_goal_control k
  | RF.GRule q n a d k =>
      hm_family_goal_control q /\ hm_family_goal_control k /\
      exists b typ, d = binding_fact (BVar (RuleFormulas.binders_outer n b)) typ
  | _ => True
  end.

(** Обратный фокус допускает произвольный выбор статической или локальной
    формулы; ограничивается только форма содержащихся в ней целей. *)
Fixpoint hm_family_clause_control {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies g _ _ => hm_family_goal_control g
  | RF.DForall d => hm_family_clause_control d
  | RF.DAnd a b => hm_family_clause_control a /\ hm_family_clause_control b
  end.

(** Фактная схема не содержит тела и потому всегда допустима в обратной
    фазе независимо от её предиката вызова. *)
Lemma hm_family_binder_fact_control :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d -> hm_family_clause_control d.
Proof.
  intros B d. induction d; intros b Fact; simpl in *; auto.
  - contradiction.
  - apply IHd with (b := Some b). exact Fact.
  - destruct Fact. split; eauto.
Qed.

(** Внешняя схема также никогда не открывает программную цель. *)
Lemma hm_family_supplied_clause_control :
    forall B (d : RF.clause B) key,
    hm_supplied_binding key d -> hm_family_clause_control d.
Proof.
  intros B d. induction d; intros key Shape; simpl in *;
    try contradiction; eauto.
Qed.

(** Инвариант совмещает форму всего контекста с формой активного прямого
    либо обратного фокуса. Значения окружений и оценок не ограничиваются. *)
Definition hm_family_position_control (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx _ _ _ _ _ g =>
      Forall (fun c => hm_family_clause_control (RF.closure_clause c)) ctx /\
      hm_family_goal_control g
  | Guided_indexed_back _ ctx _ _ _ _ _ d _ _ =>
      Forall (fun c => hm_family_clause_control (RF.closure_clause c)) ctx /\
      hm_family_clause_control d
  end.

(** Реальная HM-программа удовлетворяет форме контроля во всех девяти
    клаузах, включая статические клаузы с несовместимыми головами. *)
Lemma hm_family_program_control :
    Forall (fun c => hm_family_clause_control (RF.closure_clause c)) hm_context.
Proof.
  unfold hm_context, hm_program.
  cbn [hm_family_clause_control hm_family_goal_control lookup_zero lookup_succ
    type_int type_bool type_var type_lam type_app type_pair type_let].
  repeat constructor; simpl; try exact I;
    repeat split; try exact I; repeat eexists; reflexivity.
Qed.

(** Одноатомный внешний стек удовлетворяет контролю всего контекста. *)
Lemma hm_family_supplied_stack_control :
    forall keys local, hm_supplied_stack keys local ->
    Forall (fun c => hm_family_clause_control (RF.closure_clause c)) local.
Proof.
  intros keys local Stack. induction Stack; constructor; eauto
    using hm_family_supplied_clause_control.
Qed.

(** Каждый шаг сохраняет синтаксическую форму контекста и фокуса. *)
Theorem hm_family_step_position_control :
    forall parent child, guided_indexed_step parent child ->
    hm_family_position_control parent -> hm_family_position_control child.
Proof.
  intros parent child Step. destruct Step; cbn [hm_family_position_control];
    intros [Context Focus]; simpl in *; try tauto.
  - destruct Focus as [[b [typ Shape]] Goal]. subst d.
    split; [constructor; simpl; auto|exact Goal].
  - split; [exact Context|].
    apply Forall_forall with
      (x := {| RF.closure_binders := C; RF.closure_clause := d;
               RF.closure_env := ce |}) in Context; auto.
  - destruct Focus as [Query [Continue [b [typ Shape]]]]. subst d.
    destruct (hm_prepare_open_binding B env old l alpha q n a b typ
      vs a' d' matching H0) as [typ' Prepared].
    subst d'. split; [|exact Continue].
    constructor; [|exact Context].
    simpl. apply hm_family_binder_fact_control with (b := b).
    apply hm_family_raw_derived_fact.
    apply hm_binding_fact_is_binder_tree.
Qed.

(** * Происхождение локальных формул индексированного семейства

    Ниже контроль формы, ограниченность ключей и свежесть дают грамматику
    кадров для всех позиций семейства с пустым исходным префиксом.
    Леммы для отдельных переходов применимы и к предоставленному
    префиксу. Эта грамматика нужна для локального направляющего контракта,
    но не включает его. *)

(** ** Канонический вход и монотонность границ пути *)

(** Каноничность именно входной оценки позиции, независимо от целевой
    оценки и типа фокуса. *)
Definition hm_family_input_canonical (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ _ _ old _ alpha _ _ =>
      symbolic_canonical_shape old alpha
  | Guided_indexed_back _ _ _ old _ alpha _ _ _ _ =>
      symbolic_canonical_shape old alpha
  end.

(** Каждый символический переход сохраняет каноничность входа. В частности,
    переход к запросу не заменяет [alpha] на произвольную [pi]; при
    специализации новая граница лишь расширяется. *)
Lemma hm_family_step_input_canonical : forall parent child,
    guided_indexed_step parent child ->
    hm_family_input_canonical parent -> hm_family_input_canonical child.
Proof.
  intros parent child Step. destruct Step; simpl; intros Canon; auto.
  - unfold guided_indexed_refinement in H. tauto.
  - apply (symbolic_canonical_shape_bound_mono old (S old) alpha); [lia|exact Canon].
  - apply (symbolic_canonical_shape_bound_mono old (S old) alpha); [lia|exact Canon].
  - unfold symbolic_pair_mgu in H0. tauto.
  - apply (symbolic_canonical_shape_bound_mono old (S old) alpha); [lia|exact Canon].
  - apply (symbolic_canonical_shape_bound_mono old (old + n) alpha); [lia|exact Canon].
  - match goal with
    | R : guided_indexed_refinement _ _ _ _ _ _ |- _ =>
        unfold guided_indexed_refinement in R; tauto
    end.
Qed.

(** Монотонность границ сохраняется на произвольном конечном пути, не
    требующем успешного поиска или существования продолжения. *)
Theorem hm_family_path_bounds_mono :
    forall root p, guided_indexed_reachable root p ->
    fst (guided_indexed_position_bounds root) <=
      fst (guided_indexed_position_bounds p) /\
    snd (guided_indexed_position_bounds root) <=
      snd (guided_indexed_position_bounds p).
Proof.
  intros root p Reach. induction Reach.
  - split; lia.
  - destruct IHReach as [Old Level].
    destruct (guided_indexed_step_bounds_mono _ _ H) as [Old' Level'].
    split; lia.
Qed.

(** ** Границы жёстких ключей в окружениях и контекстах *)

(** Непосредственные жёсткие значения окружения ограничены границей и
    уровнем. Внутренность произвольных термов и образов подстановки это
    свойство не ограничивает. *)
Definition hm_family_env_eigen_bounded {B} (env : environment B)
    old level : Prop :=
  forall b key, env b = EVar key -> fst key < old /\ snd key <= level.

(** Ключ замыкания может храниться в его окружении или буквально в
    голове предоставленной схемы. *)
Definition hm_family_closure_key (c : RF.closure) (key : variable) : Prop :=
  (exists b, RF.closure_env c b = EVar key) \/
  hm_supplied_binding key (RF.closure_clause c).

(** Ограничение охватывает как динамические, так и предоставленные кадры. *)
Definition hm_family_context_eigen_bounded (ctx : RF.context)
    old level : Prop :=
  Forall (fun c => forall key, hm_family_closure_key c key ->
    fst key < old /\ snd key <= level) ctx.

(** Ключ в корректном терме окружения ограничен текущим миром. *)
Lemma hm_family_env_eigen_bounded_of_wf :
    forall B (env : environment B) old level,
    environment_wf old level env -> hm_family_env_eigen_bounded env old level.
Proof.
  intros B env old level WF b key Eq.
  pose proof (WF b) as [Bound Level].
  rewrite Eq in Bound, Level. split; [|exact Level].
  apply Bound. simpl. auto.
Qed.

(** Сырая корректность корневого контекста ограничивает оба вида ключа. *)
Lemma hm_family_context_eigen_bounded_of_wf :
    forall ctx old level, RF.context_wf old level ctx ->
    hm_family_context_eigen_bounded ctx old level.
Proof.
  intros ctx old level WF. induction WF as [|c cs [Env Clause] Tail IH];
    constructor; auto.
  intros key [[b At]|Shape].
  - eapply hm_family_env_eigen_bounded_of_wf; eauto.
  - eapply hm_supplied_binding_wf; eauto.
Qed.

(** Увеличение границы и уровня сохраняет ограниченность ключей. *)
Lemma hm_family_env_eigen_bound_mono :
    forall B (env : environment B) old level old' level',
    old <= old' -> level <= level' ->
    hm_family_env_eigen_bounded env old level ->
    hm_family_env_eigen_bounded env old' level'.
Proof.
  unfold hm_family_env_eigen_bounded.
  intros B env old level old' level' Old Level Bound b key Key.
  destruct (Bound b key Key). split; lia.
Qed.

(** Монотонность распространяется на каждое замыкание контекста. *)
Lemma hm_family_context_eigen_bound_mono :
    forall ctx old level old' level',
    old <= old' -> level <= level' ->
    hm_family_context_eigen_bounded ctx old level ->
    hm_family_context_eigen_bounded ctx old' level'.
Proof.
  intros ctx old level old' level' Old Level Bound.
  induction Bound; constructor; auto.
  intros key K. destruct (H _ K). split; lia.
Qed.

(** Совместная ограниченность контекста и окружения активной позиции. *)
Definition hm_family_position_eigen_bounded (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx env old level _ _ _ =>
      hm_family_context_eigen_bounded ctx old level /\
      hm_family_env_eigen_bounded env old level
  | Guided_indexed_back _ ctx env old level _ _ _ _ _ =>
      hm_family_context_eigen_bounded ctx old level /\
      hm_family_env_eigen_bounded env old level
  end.

(** Факт со связанной головой не имеет буквального eigen-ключа. *)
Lemma hm_family_binder_not_supplied :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d -> forall key, ~ hm_supplied_binding key d.
Proof.
  intros B d. induction d; intros b Fact key Shape;
    cbn [hm_binder_fact_tree hm_supplied_binding] in *; try contradiction.
  - destruct Fact as [_ [u U]]. destruct Shape as [_ [v V]].
    congruence.
  - eapply IHd; eauto.
Qed.

(** В динамическом кадре фактические ключи ограничены его окружением. *)
Lemma hm_family_binder_closure_key_bounded :
    forall B (env : environment B) (d : RF.clause B) key b old level,
    hm_binder_fact_tree b d ->
    hm_family_env_eigen_bounded env old level ->
    hm_family_closure_key
      {| RF.closure_binders := B; RF.closure_clause := d;
         RF.closure_env := env |} key ->
    fst key < old /\ snd key <= level.
Proof.
  intros B env d key b old level Fact Bound [[x At]|Shape].
  - eapply Bound. exact At.
  - exfalso. eapply hm_family_binder_not_supplied; eauto.
Qed.

(** Специализация логическим именем не создаёт eigen-ключей; введённое
    [forall] имя лежит ниже новой границы и на новом уровне. *)
Lemma hm_family_extend_logical_bounded :
    forall B (env : environment B) old level,
    hm_family_env_eigen_bounded env old level ->
    hm_family_env_eigen_bounded
      (extend_environment (LVar (old, level)) env) (S old) level.
Proof.
  intros B env old level Bound [b|] key Key; simpl in Key; try discriminate.
  destruct (Bound b key Key). split; lia.
Qed.

(** Eigen-специализация добавляет ровно свежую пару границы и уровня. *)
Lemma hm_family_extend_eigen_bounded :
    forall B (env : environment B) old level,
    hm_family_env_eigen_bounded env old level ->
    hm_family_env_eigen_bounded
      (extend_environment (EVar (old, S level)) env) (S old) (S level).
Proof.
  intros B env old level Bound [b|] key Key; simpl in Key.
  - destruct (Bound b key Key). split; lia.
  - inversion Key; subst. simpl. split; lia.
Qed.

(** Каждый индексированный переход сохраняет ограниченность ключей.
    При смене канонической или целевой оценки сырые окружения замыканий
    не изменяются; при выборе клаузы используется её собственное
    лексическое окружение. *)
Theorem hm_family_step_eigen_bounded :
    forall parent child, guided_indexed_step parent child ->
    hm_family_position_control parent ->
    hm_family_position_eigen_bounded parent ->
    hm_family_position_eigen_bounded child.
Proof.
  intros parent child Step.
  pose proof (guided_indexed_step_bounds_mono _ _ Step) as [Old Level].
  destruct Step; cbn [hm_family_position_eigen_bounded hm_family_position_control
    guided_indexed_position_bounds] in *;
    intros [_ Focus] [Context Env]; try solve [split;
      eauto using hm_family_env_eigen_bound_mono,
        hm_family_context_eigen_bound_mono].
  - split; [eapply hm_family_context_eigen_bound_mono; eauto|].
    now apply hm_family_extend_logical_bounded.
  - split; [eapply hm_family_context_eigen_bound_mono; eauto|].
    now apply hm_family_extend_eigen_bounded.
  - destruct Focus as [[b [typ ->]] _].
    split; [|exact Env]. constructor; [|exact Context].
    intros key K. eapply hm_family_binder_closure_key_bounded;
      [apply hm_binding_fact_is_binder_tree|exact Env|exact K].
  - split; [exact Context|].
    unfold hm_family_context_eigen_bounded in Context.
    apply Forall_forall with
      (x := {| RF.closure_binders := C; RF.closure_clause := d;
                RF.closure_env := ce |}) in Context; auto.
    intros b key At. apply Context. now left; exists b.
  - split; [eapply hm_family_context_eigen_bound_mono; eauto|].
    now apply hm_family_extend_logical_bounded.
  - split; [|eapply hm_family_env_eigen_bound_mono; eauto].
    constructor.
    + destruct Focus as [_ [_ [b [typ ->]]]].
      destruct (hm_prepare_open_binding B env old l alpha q n a b typ
        vs a' d' matching H0) as [typ' ->].
      intros key K. eapply hm_family_binder_closure_key_bounded;
        [|eapply hm_family_env_eigen_bound_mono; eauto|exact K].
      apply hm_family_raw_derived_fact.
      apply hm_binding_fact_is_binder_tree.
    + eapply hm_family_context_eigen_bound_mono; eauto.
Qed.

(** Всякое имя, введённое конкретным шагом [forall], находится строго
    ниже текущей границы и не выше текущего уровня на любом дальнейшем
    пути. Значения [rho], [pi] и [alpha] здесь не ограничиваются. *)
Theorem hm_family_forall_eigen_path_bounds :
    forall B ctx (env : environment B) old level alpha rho
      (g : RF.goal (option B)) p,
    guided_indexed_reachable
      (Guided_indexed_goal _ ctx
        (extend_environment (EVar (old, S level)) env)
        (S old) (S level) alpha rho g) p ->
    fst (old, S level) < fst (guided_indexed_position_bounds p) /\
    snd (old, S level) <= snd (guided_indexed_position_bounds p).
Proof.
  intros B ctx env old level alpha rho g p Reach.
  pose proof (hm_family_path_bounds_mono _ _ Reach) as [Bound Level].
  simpl in *. split; lia.
Qed.

(** ** Сырой фактный стек и его устойчивость к подстановкам *)

(** Контекст позиции одинаково извлекается из прямой и обратной фазы. *)
Definition hm_family_position_context (p : guided_indexed_position) :
    RF.context :=
  match p with
  | Guided_indexed_goal _ ctx _ _ _ _ _ _ => ctx
  | Guided_indexed_back _ ctx _ _ _ _ _ _ _ _ => ctx
  end.

(** Сырой стек фактных связываний не зависит от выбираемой оценки.
    Динамический кадр читает ключ из собственного окружения; внешний
    кадр содержит его в голове. В обоих случаях ключи попарно различны. *)
Inductive hm_family_raw_fact_stack : list variable -> RF.context -> Prop :=
| hm_family_raw_empty : hm_family_raw_fact_stack [] []
| hm_family_raw_push : forall names locals B (env : environment B)
    (d : RF.clause B) b key,
    hm_family_raw_fact_stack names locals ->
    ~ In key names ->
    env b = EVar key ->
    hm_binder_fact_tree b d ->
    hm_family_raw_fact_stack (key :: names)
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: locals)
| hm_family_raw_supplied : forall names locals key c,
    hm_family_raw_fact_stack names locals ->
    ~ In key names ->
    hm_supplied_binding key (RF.closure_clause c) ->
    hm_family_raw_fact_stack (key :: names) (c :: locals).

(** Ограниченность ключей замыканий влечёт ограниченность списка ключей.
    Для динамического кадра используется окружение, для предоставленного
    — буквальная голова схемы. *)
Lemma hm_family_raw_stack_eigen_bounded :
    forall names locals, hm_family_raw_fact_stack names locals ->
    forall old level,
    hm_family_context_eigen_bounded locals old level ->
    Forall (fun key => fst key < old /\ snd key <= level) names.
Proof.
  intros names locals Stack. induction Stack; intros old level Context.
  - constructor.
  - inversion Context as [|c cs Head Tail]; subst.
    constructor.
    + apply Head. now left; exists b.
    + now apply IHStack.
  - inversion Context as [|c' cs Head Tail]; subst.
    constructor.
    + apply Head. now right.
    + now apply IHStack.
Qed.

(** Буквальный ключ сохраняется в помеченной голове после любой оценки. *)
Lemma hm_family_supplied_after_solution :
    forall B (d : RF.clause B) key,
    hm_supplied_binding key d -> forall rho (env : environment B),
    hm_lexical_fact_tree key env
      (marked_solution_clause rho (marked_translate_clause d)).
Proof.
  intros B d. induction d; intros key Shape rho env;
    cbn [hm_supplied_binding] in Shape; try contradiction.
  - destruct Shape as [-> [typ ->]]. split; [reflexivity|].
    eexists. reflexivity.
  - intro w. eapply IHd; exact Shape.
Qed.

(** Любая оценка, в том числе произвольная цель запроса [rule], сохраняет
    фактную грамматику и порядок ключей такого сырого стека. Это не требует
    ни scoped-свойства оценки, ни выводимости какой-либо цели. *)
Theorem hm_family_raw_stack_after_solution :
    forall names locals, hm_family_raw_fact_stack names locals ->
    forall rho, hm_lexical_stack_incl names
      (marked_solution_context rho (marked_translate_context locals)).
Proof.
  intros names locals Stack. induction Stack; intros rho.
  - constructor.
  - change (hm_lexical_stack_incl (key :: names)
      ({| marked_binders := B;
          marked_body := marked_solution_clause rho (marked_translate_clause d);
          marked_env := solution_environment rho env |} ::
       marked_solution_context rho (marked_translate_context locals))).
    apply hm_lexical_incl_push_fact; auto.
    simpl. eapply hm_binder_fact_tree_translate_solution; eauto.
    now apply hm_environment_key_solution.
  - destruct c as [B d env]. simpl in H0 |- *.
    apply hm_lexical_incl_push_fact; auto.
    simpl. now apply hm_family_supplied_after_solution.
Qed.

(** Свежий eigen-ключ действительной производной добавляется к сырому
    стеку без переименования и без предположений о её продуктивности. *)
Lemma hm_family_raw_push_derived :
    forall names locals B (q a : RF.goal B) (d : RF.clause B)
      b key theta matching (env : environment B) vs ctx,
    hm_family_raw_fact_stack names locals ->
    ~ In key names -> env b = EVar key -> hm_binder_fact_tree b d ->
    hm_family_raw_fact_stack (key :: names)
      ({| RF.closure_binders := B;
          RF.closure_clause :=
            SG.symbolic_derived theta matching env q a d vs ctx;
          RF.closure_env := env |} :: locals).
Proof.
  intros names locals B q a d b key theta matching env vs ctx
    Stack Fresh Key Fact.
  eapply hm_family_raw_push; eauto using hm_family_raw_derived_fact.
Qed.

(** ** Происхождение кадров λ и производных [rule] *)

(** Грамматика происхождения локальных кадров. Кадр λ хранит
    мономорфную формулу, кадр [let] — буквальный результат обобщения с
    полным старым контекстом, внешний кадр — предоставленное замыкание. *)
Inductive hm_family_origin_stack : list variable -> RF.context -> Prop :=
| hm_family_origin_empty : hm_family_origin_stack [] []
| hm_family_origin_lambda : forall names locals B (env : environment B)
    b key (typ : term B),
    hm_family_origin_stack names locals ->
    ~ In key names -> env b = EVar key ->
    hm_family_origin_stack (key :: names)
      ({| RF.closure_binders := B;
          RF.closure_clause := binding_fact (BVar b) typ;
          RF.closure_env := env |} :: locals)
| hm_family_origin_let : forall names locals B (env : environment B)
    b key (q a : RF.goal B) (d : RF.clause B) theta matching vs,
    hm_family_origin_stack names locals ->
    ~ In key names -> env b = EVar key -> hm_binder_fact_tree b d ->
    hm_family_origin_stack (key :: names)
      ({| RF.closure_binders := B;
          RF.closure_clause :=
            SG.symbolic_derived theta matching env q a d vs
              (locals ++ hm_context);
           RF.closure_env := env |} :: locals)
| hm_family_origin_supplied : forall names locals key c,
    hm_family_origin_stack names locals ->
    ~ In key names ->
    hm_supplied_binding key (RF.closure_clause c) ->
    hm_family_origin_stack (key :: names) (c :: locals).

(** Грамматика происхождения влечёт сырой упорядоченный стек, поэтому
    допустима при любой последующей целевой оценке и не смешивает ключи. *)
Theorem hm_family_origin_is_raw :
    forall names locals, hm_family_origin_stack names locals ->
      hm_family_raw_fact_stack names locals.
Proof.
  intros names locals Origin. induction Origin.
  - constructor.
  - eapply hm_family_raw_push; eauto using hm_binding_fact_is_binder_tree.
  - eapply hm_family_raw_push_derived; eauto.
  - now apply hm_family_raw_supplied.
Qed.

(** Проверка грамматики происхождения не зависит от конкретной оценки,
    применённой к контексту. *)
Corollary hm_family_origin_after_solution :
    forall names locals, hm_family_origin_stack names locals ->
    forall rho, hm_lexical_stack_incl names
      (marked_solution_context rho (marked_translate_context locals)).
Proof.
  intros names locals Origin rho.
  apply hm_family_raw_stack_after_solution.
  now apply hm_family_origin_is_raw.
Qed.

(** Локальный факт, полученный при раскрытии имени из окружения, остаётся
    фактной схемой после произвольного решения. Образы решения и уровни
    не ограничиваются, поскольку eigen-ключ жёсток. *)
Lemma hm_family_lambda_fact_after_solution :
    forall B (env : environment B) b key (typ : term B) rho,
    env b = EVar key ->
    hm_lexical_fact_tree key (solution_environment rho env)
      (marked_solution_clause rho
        (marked_translate_clause (binding_fact (BVar b) typ))).
Proof.
  intros B env b key typ rho Key.
  eapply hm_binder_fact_tree_translate_solution with (b := b).
  - apply hm_binding_fact_is_binder_tree.
  - now apply hm_environment_key_solution.
Qed.

(** Переход локальной импликации λ добавляет именно этот факт к исходному
    контексту. Если исходный решённый контекст — упорядоченный стек поверх
    программы, то его лексическая часть расширяется свежим eigen-ключом.
    Переход не предполагает успешного продолжения. *)
Theorem hm_family_lambda_transition :
    forall B (env : environment B) ctx old level alpha rho b key
      (typ : term B) (k : RF.goal B) names locals,
    env b = EVar key -> ~ In key names ->
    marked_solution_context rho (marked_translate_context ctx) =
      locals ++ marked_solution_context rho (marked_translate_context hm_context) ->
    hm_lexical_stack_incl names locals ->
    guided_indexed_step
      (Guided_indexed_goal B ctx env old level alpha rho
        (RF.GImplies (binding_fact (BVar b) typ) k))
      (Guided_indexed_goal B
        ({| RF.closure_binders := B;
            RF.closure_clause := binding_fact (BVar b) typ;
            RF.closure_env := env |} :: ctx) env old level alpha rho k) /\
    exists locals',
      marked_solution_context rho
        (marked_translate_context
          ({| RF.closure_binders := B;
              RF.closure_clause := binding_fact (BVar b) typ;
              RF.closure_env := env |} :: ctx)) =
        locals' ++ marked_solution_context rho (marked_translate_context hm_context) /\
      hm_lexical_stack_incl (key :: names) locals'.
Proof.
  intros B env ctx old level alpha rho b key typ k names locals Key Fresh
    Context Stack.
  split.
  - apply GI_implies.
  - exists ({| marked_binders := B;
      marked_body := marked_solution_clause rho
        (marked_translate_clause (binding_fact (BVar b) typ));
      marked_env := solution_environment rho env |} :: locals).
    split.
    + change (({| marked_binders := B;
        marked_body := marked_solution_clause rho
          (marked_translate_clause (binding_fact (BVar b) typ));
        marked_env := solution_environment rho env |} ::
        marked_solution_context rho (marked_translate_context ctx)) =
        ({| marked_binders := B;
        marked_body := marked_solution_clause rho
          (marked_translate_clause (binding_fact (BVar b) typ));
        marked_env := solution_environment rho env |} :: locals) ++
          marked_solution_context rho (marked_translate_context hm_context)).
      now rewrite Context.
    + apply hm_lexical_incl_push_fact; [exact Stack|exact Fresh|].
      simpl. now apply hm_family_lambda_fact_after_solution.
Qed.

(** Фактная форма заключения [rule] и свежесть ключа позволяют добавить
    производную к лексическому стеку после оценки [beta]. Ограничения
    нормальности или каноничности на [theta] здесь не предполагаются.
    Старый полный контекст передаётся в вычисление [symbolic_derived]
    без какой-либо проекции. *)
Theorem hm_family_derived_stack_push :
    forall B (env : environment B) (q a : RF.goal B) (d : RF.clause B)
      matching theta beta vs ctx b key names locals,
    hm_binder_fact_tree b d -> env b = EVar key -> ~ In key names ->
    marked_solution_context beta (marked_translate_context ctx) =
      locals ++ marked_solution_context beta (marked_translate_context hm_context) ->
    hm_lexical_stack_incl names locals ->
    let derived := {| RF.closure_binders := B;
      RF.closure_clause := SG.symbolic_derived theta matching env q a d vs ctx;
      RF.closure_env := env |} in
    exists locals',
      marked_solution_context beta (marked_translate_context (derived :: ctx)) =
        locals' ++ marked_solution_context beta (marked_translate_context hm_context) /\
      hm_lexical_stack_incl (key :: names) locals'.
Proof.
  intros B env q a d matching theta beta vs ctx b key names locals
    Fact Key Fresh Context Stack. cbn zeta.
  exists ({| marked_binders := B;
    marked_body := marked_solution_clause beta
      (marked_translate_clause (SG.symbolic_derived theta matching env q a d vs ctx));
    marked_env := solution_environment beta env |} :: locals).
  split.
  - change (({| marked_binders := B;
      marked_body := marked_solution_clause beta
        (marked_translate_clause (SG.symbolic_derived theta matching env q a d vs ctx));
      marked_env := solution_environment beta env |} ::
      marked_solution_context beta (marked_translate_context ctx)) =
      ({| marked_binders := B;
      marked_body := marked_solution_clause beta
        (marked_translate_clause (SG.symbolic_derived theta matching env q a d vs ctx));
      marked_env := solution_environment beta env |} :: locals) ++
        marked_solution_context beta (marked_translate_context hm_context)).
    now rewrite Context.
  - apply hm_lexical_incl_push_fact; [exact Stack|exact Fresh|].
    simpl. eapply hm_symbolic_derived_lexical_fact; eauto.
Qed.

(** ** Свежесть ключа относительно контекста и сырого стека *)

(** Ключ отсутствует среди непосредственных eigen-значений окружений
    полного контекста и среди буквальных голов предоставленных схем. *)
Definition hm_family_context_key_fresh (ctx : RF.context) (key : variable) : Prop :=
  forall c, In c ctx -> ~ hm_family_closure_key c key.

(** Ограниченный контекст не содержит eigen-ключа следующего [forall]. *)
Lemma hm_family_bounded_context_key_fresh :
    forall ctx old level,
    hm_family_context_eigen_bounded ctx old level ->
    hm_family_context_key_fresh ctx (old, S level).
Proof.
  intros ctx old level Bound c Member K.
  unfold hm_family_context_eigen_bounded in Bound.
  apply Forall_forall with (x := c) in Bound; [|exact Member].
  destruct (Bound (old, S level) K) as [Old _].
  simpl in Old. lia.
Qed.

(** Фаза цели хранит свежесть ключа относительно текущего контекста.
    Под [forall] свидетель выбирается для любого ключа, свежего для
    замороженного контекста. Продолжения локальных добавлений проверяются
    при произвольном новом контексте: для реальных HM-клауз они атомарны. *)
Fixpoint hm_family_goal_fresh {B} (ctx : RF.context) (env : environment B)
    (g : RF.goal B) : Prop :=
  (match g in RF.goal C return environment C -> Prop with
  | RF.GAnd a b | RF.GOr a b =>
      fun e => hm_family_goal_fresh ctx e a /\ hm_family_goal_fresh ctx e b
  | RF.GExists a =>
      fun e => forall w, hm_family_goal_fresh ctx (extend_environment w e) a
  | RF.GForall a =>
      fun e => forall key, hm_family_context_key_fresh ctx key ->
        hm_family_goal_fresh ctx (extend_environment (EVar key) e) a
  | RF.GImplies d k =>
      fun e =>
      (exists b typ key, d = binding_fact (BVar b) typ /\
        e b = EVar key /\ hm_family_context_key_fresh ctx key) /\
      forall ctx', hm_family_goal_fresh ctx' e k
  | RF.GRule q n a d k =>
      fun e => hm_family_goal_fresh ctx e q /\
      (forall ctx', hm_family_goal_fresh ctx' e k) /\
      exists b typ key,
        d = binding_fact (BVar (RuleFormulas.binders_outer n b)) typ /\
        e b = EVar key /\ hm_family_context_key_fresh ctx key
  | _ => fun _ => True
  end) env.

(** Форма обратной клаузы вычисляется в её собственном окружении;
    программный квантор допускает произвольную специализацию. *)
Fixpoint hm_family_clause_fresh {B} (ctx : RF.context) (env : environment B)
    (d : RF.clause B) : Prop :=
  (match d in RF.clause C return environment C -> Prop with
  | RF.DAtom _ _ => fun _ => True
  | RF.DImplies g _ _ => fun e => hm_family_goal_fresh ctx e g
  | RF.DForall a =>
      fun e => forall w, hm_family_clause_fresh ctx (extend_environment w e) a
  | RF.DAnd a b =>
      fun e => hm_family_clause_fresh ctx e a /\ hm_family_clause_fresh ctx e b
  end) env.

(** Фактное дерево удовлетворяет условию при любом контексте и окружении. *)
Lemma hm_family_fact_clause_fresh :
    forall B (d : RF.clause B) b,
    hm_binder_fact_tree b d ->
    forall ctx env, hm_family_clause_fresh ctx env d.
Proof.
  intros B d. induction d; intros b Fact ctx env; simpl in *; auto.
  - contradiction.
  - intros w. apply IHd with (b := Some b). exact Fact.
  - destruct Fact. split; eauto.
Qed.

(** Внешний телескоп не вводит локальных ключей в обратном фокусе. *)
Lemma hm_family_supplied_clause_fresh :
    forall B (d : RF.clause B) key,
    hm_supplied_binding key d ->
    forall ctx env, hm_family_clause_fresh ctx env d.
Proof.
  intros B d. induction d; intros key Shape ctx env; simpl in *;
    try contradiction; eauto.
Qed.

(** Всякая предоставленная схема удовлетворяет проверке свежести. *)
Lemma hm_family_supplied_stack_fresh :
    forall keys local, hm_supplied_stack keys local ->
    Forall (fun c => forall ctx, hm_family_clause_fresh ctx
      (RF.closure_env c) (RF.closure_clause c)) local.
Proof.
  intros keys local Stack. induction Stack; constructor; eauto
    using hm_family_supplied_clause_fresh.
Qed.

(** Статическая клауза или локальный факт остаётся корректным при любом
    контексте вызова; фокус проверяется для текущего контекста. *)
Definition hm_family_position_fresh (p : guided_indexed_position) : Prop :=
  match p with
  | Guided_indexed_goal _ ctx env _ _ _ _ g =>
      Forall (fun c => forall ctx', hm_family_clause_fresh ctx'
        (RF.closure_env c) (RF.closure_clause c)) ctx /\
      hm_family_goal_fresh ctx env g
  | Guided_indexed_back _ ctx env _ _ _ _ d _ _ =>
      Forall (fun c => forall ctx', hm_family_clause_fresh ctx'
        (RF.closure_env c) (RF.closure_clause c)) ctx /\
      hm_family_clause_fresh ctx env d
  end.

(** Все исходные клаузы имеют форму с замороженным контекстом. *)
Lemma hm_family_program_fresh :
    Forall (fun c => forall ctx, hm_family_clause_fresh ctx
      (RF.closure_env c) (RF.closure_clause c)) hm_context.
Proof.
  unfold hm_context, hm_program.
  cbn [hm_family_clause_fresh hm_family_goal_fresh lookup_zero lookup_succ
    type_int type_bool type_var type_lam type_app type_pair type_let].
  repeat constructor; simpl; try exact I;
    repeat intro; repeat split; try exact I;
    repeat eexists; eauto.
Qed.

(** Шаг сохраняет замороженную свежесть, если его вход уже имеет
    доказанную ограниченность непосредственных ключей. *)
Lemma hm_family_step_position_fresh :
    forall parent child, guided_indexed_step parent child ->
    hm_family_position_eigen_bounded parent ->
    hm_family_position_fresh parent -> hm_family_position_fresh child.
Proof.
  intros parent child Step Bounded.
  destruct Step; cbn [hm_family_position_fresh
    hm_family_position_eigen_bounded] in *;
    intros [Context Focus]; simpl in *; try tauto.
  - split; [exact Context|]. apply Focus.
  - split; [exact Context|].
    apply Focus. apply hm_family_bounded_context_key_fresh.
    exact (proj1 Bounded).
  - destruct Focus as [[b [typ [key [Shape [Key Fresh]]]]] Goal].
    subst d. split.
    + constructor; [intros; exact I|exact Context].
    + apply Goal.
  - split; [exact Context|].
    apply Forall_forall with
      (x := {| RF.closure_binders := C; RF.closure_clause := d;
               RF.closure_env := ce |}) in Context; auto.
  - split; [exact Context|]. apply Focus.
  - destruct Focus as [Query [Continue [b [typ [key [Shape [Key Fresh]]]]]]].
    subst d.
    destruct (hm_prepare_open_binding B env old l alpha q n a b typ
      vs a' d' matching H0) as [typ' Prepared].
    subst d'. split.
    + constructor; [|exact Context].
      intros ctx'. simpl.
      apply hm_family_fact_clause_fresh with (b := b).
      apply hm_family_raw_derived_fact.
      apply hm_binding_fact_is_binder_tree.
    + apply Continue.
Qed.

(** Каждый ключ сырого стека хранится в одном из его замыканий:
    либо в окружении, либо в буквальной голове. *)
Lemma hm_family_raw_key_has_closure :
    forall names locals, hm_family_raw_fact_stack names locals ->
    forall key, In key names ->
    exists c, In c locals /\ hm_family_closure_key c key.
Proof.
  intros names locals Stack. induction Stack; intros sought Member.
  - contradiction.
  - simpl in Member. destruct Member as [Equal|Member].
    + subst sought. eexists. split; [now left|]. now left; exists b.
    + destruct (IHStack sought Member) as [c [InC Key]].
      exists c. split; [now right|exact Key].
  - simpl in Member. destruct Member as [Equal|Member].
    + subst sought. exists c. split; [now left|now right].
    + destruct (IHStack sought Member) as [c' [InC Key]].
      exists c'. split; [now right|exact Key].
Qed.

(** Свежесть относительно полного контекста влечёт свежесть относительно
    списка ключей его сырого локального префикса. *)
Lemma hm_family_context_fresh_raw_stack :
    forall names locals ctx key,
    hm_family_raw_fact_stack names locals ->
    ctx = locals ++ hm_context ->
    hm_family_context_key_fresh ctx key ->
    ~ In key names.
Proof.
  intros names locals ctx key Stack Context Fresh Member.
  destruct (hm_family_raw_key_has_closure names locals Stack key Member)
    as [c [InC Key]].
  eapply (Fresh c); [rewrite Context; apply in_or_app; now left|exact Key].
Qed.

(** ** Сохранённый список имён при унификации и уточнении входа *)

(** Страж головы переносит сохранённый список в символическую оценку
    непосредственно выбранного тела. Здесь используется равенство самого
    MGU, а не равенство лишь после целевой оценки [rho]. Произвольные
    конструкторы выражения и типа остаются без ограничений. *)
Lemma hm_family_mgu_head_saved_names :
    forall B (env : environment B) (value ns typ : term B)
      old new alpha mu target F saved T,
    symbolic_pair_mgu old new alpha
      (apply_bound_env env (args3 value ns typ)) target mu ->
    subst_logical mu target = args3 F (hm_names saved) T ->
    subst_logical mu (apply_bound_env env ns) = hm_names saved.
Proof.
  intros B env value ns typ old new alpha mu target F saved T MGU Target.
  unfold symbolic_pair_mgu in MGU.
  destruct MGU as [_ [_ [_ [Head _]]]].
  rewrite Target in Head.
  cbn [args3 apply_bound_env subst_logical] in Head.
  inversion Head. reflexivity.
Qed.

(** Условие об именах сохраняется при последующей произвольной оценке:
    список содержит только жёсткие eigen-имена и конструкторы. *)
Lemma hm_family_saved_names_after_instance :
    forall mu delta term saved,
    subst_logical mu term = hm_names saved ->
    subst_logical delta (subst_logical mu term) = hm_names saved.
Proof.
  intros mu delta term saved Names. rewrite Names.
  apply hm_names_instance.
Qed.

(** Канонический вход тождественен вне старой границы. Поэтому его
    факторизация через выход на старых идентификаторах влечёт глобальное
    поглощение, включая все уровни и неограниченные образы. *)
Lemma hm_family_canonical_self_factor_absorbs :
    forall old alpha mu,
    symbolic_canonical_shape old alpha ->
    RulePreparationSymbolicInterface.symbolic_factor old mu alpha mu ->
    Terms.instance_absorbs mu alpha.
Proof.
  intros old alpha mu [_ [_ [Fresh _]]] Factor x.
  destruct (Nat.lt_ge_cases (fst x) old) as [Old|New].
  - now apply Factor.
  - rewrite Fresh by lia. reflexivity.
Qed.

(** Уточнение индексированного интерфейса глобально поглощает
    канонический вход; это отдельный факт от факторизации целевой [rho]. *)
Lemma hm_family_refinement_absorbs_input :
    forall old new alpha rho mu sigma,
    symbolic_canonical_shape old alpha ->
    guided_indexed_refinement old new alpha rho mu sigma ->
    Terms.instance_absorbs mu alpha.
Proof.
  intros old new alpha rho mu sigma Canon Refine.
  unfold guided_indexed_refinement in Refine.
  destruct Refine as [_ [_ [Factor _]]].
  eapply hm_family_canonical_self_factor_absorbs; eauto.
Qed.

(** Вызывающий атом хранит список имён в текущем каноническом входе.
    Выражение и тип могут содержать произвольные runtime-термы. *)
Definition hm_family_saved_atom {B} (env : environment B)
    (alpha : variable -> runtime_term) (arg : term B)
    (saved : list variable) : Prop :=
  exists value typ,
    subst_logical alpha (apply_bound_env env arg) = args3 value (hm_names saved) typ.

(** Глобальное поглощение сохраняет saved-список вызывающего атома без
    ограничений на поддержку терма или результаты подстановки. *)
Lemma hm_family_saved_atom_absorption :
    forall B (env : environment B) alpha mu (arg : term B) saved,
    Terms.instance_absorbs mu alpha ->
    hm_family_saved_atom env alpha arg saved ->
    hm_family_saved_atom env mu arg saved.
Proof.
  intros B env alpha mu arg saved Abs [value [typ Saved]].
  exists (subst_logical mu value), (subst_logical mu typ).
  rewrite <- (Terms.instance_absorbs_term mu alpha Abs (apply_bound_env env arg)).
  rewrite Saved. cbn [subst_logical args3]. now rewrite hm_names_instance.
Qed.

(** В правой ветви конъюнкции и продолжении правила сохраняется как
    saved-список выхода [mu], так и его образ в остаточной оценке [sigma].
    Равенства для произвольного образа исходной цели [rho] не утверждаются. *)
Lemma hm_family_refinement_saved_atom :
    forall B (env : environment B) old new alpha rho mu sigma
      (arg : term B) saved,
    symbolic_canonical_shape old alpha ->
    guided_indexed_refinement old new alpha rho mu sigma ->
    hm_family_saved_atom env alpha arg saved ->
    hm_family_saved_atom env mu arg saved /\
    hm_family_saved_atom env sigma arg saved.
Proof.
  intros B env old new alpha rho mu sigma arg saved Canon Refine Saved.
  assert (Abs : Terms.instance_absorbs mu alpha).
  { eapply hm_family_refinement_absorbs_input; eauto. }
  pose proof (hm_family_saved_atom_absorption B env alpha mu arg saved Abs Saved)
    as MuSaved.
  split; [exact MuSaved|].
  eapply hm_family_saved_atom_absorption; [|exact MuSaved].
  unfold guided_indexed_refinement in Refine.
  destruct Refine as [_ [_ [_ [_ [_ AbsSigma]]]]].
  exact AbsSigma.
Qed.

(** То же сохранение непосредственно для терма saved-среды: применимо
    к отдельному аргументу [ns], а не только к упакованному атому. *)
Lemma hm_family_refinement_saved_names :
    forall old new alpha rho mu sigma raw saved,
    symbolic_canonical_shape old alpha ->
    guided_indexed_refinement old new alpha rho mu sigma ->
    subst_logical alpha raw = hm_names saved ->
    subst_logical mu raw = hm_names saved /\
    subst_logical sigma raw = hm_names saved.
Proof.
  intros old new alpha rho mu sigma raw saved Canon Refine Saved.
  assert (Abs : Terms.instance_absorbs mu alpha).
  { eapply hm_family_refinement_absorbs_input; eauto. }
  assert (Mu : subst_logical mu raw = hm_names saved).
  { rewrite <- (Terms.instance_absorbs_term mu alpha Abs raw).
    rewrite Saved. apply hm_names_instance. }
  split; [exact Mu|].
  assert (AbsSigma : Terms.instance_absorbs sigma mu).
  { unfold guided_indexed_refinement in Refine.
    destruct Refine as [_ [_ [_ [_ [_ AbsSigma]]]]]. exact AbsSigma. }
  rewrite <- (Terms.instance_absorbs_term sigma mu AbsSigma raw).
  rewrite Mu. apply hm_names_instance.
Qed.

(** Если вызывающий атом уже содержит сохранённые имена во входе [alpha],
    MGU переносит их в окружение головы. Результат использует точное
    поглощение [alpha] выходом MGU на всех переменных, не заменяя его
    предположением о целевой оценке или об успешном выводе тела. *)
Theorem hm_family_mgu_saved_from_input :
    forall B (env : environment B) (value ns typ : term B)
      old new alpha mu target F saved T,
    symbolic_pair_mgu old new alpha
      (apply_bound_env env (args3 value ns typ)) target mu ->
    subst_logical alpha target = args3 F (hm_names saved) T ->
    subst_logical mu (apply_bound_env env ns) = hm_names saved.
Proof.
  intros B env value ns typ old new alpha mu target F saved T MGU Input.
  assert (Abs : Terms.instance_absorbs mu alpha).
  { unfold symbolic_pair_mgu in MGU. tauto. }
  assert (Target :
    subst_logical mu target = args3 (subst_logical mu F) (hm_names saved) (subst_logical mu T)).
  { rewrite <- (Terms.instance_absorbs_term mu alpha Abs target).
    rewrite Input. cbn [subst_logical args3]. rewrite hm_names_instance.
    reflexivity. }
  eapply hm_family_mgu_head_saved_names; eauto.
Qed.

(** После обработки головы все дальнейшие оценки, включая произвольную
    целевую оценку запроса [rule], сохраняют тот же список имён. *)
Corollary hm_family_mgu_saved_from_input_stable :
    forall B (env : environment B) (value ns typ : term B)
      old new alpha mu target F saved T delta,
    symbolic_pair_mgu old new alpha
      (apply_bound_env env (args3 value ns typ)) target mu ->
    subst_logical alpha target = args3 F (hm_names saved) T ->
    subst_logical delta (subst_logical mu (apply_bound_env env ns)) = hm_names saved.
Proof.
  intros B env value ns typ old new alpha mu target F saved T delta MGU Input.
  apply hm_family_saved_names_after_instance.
  eapply hm_family_mgu_saved_from_input; eauto.
Qed.
