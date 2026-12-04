From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Substitution.Substitution Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformTransport
  Pure.Uniform.PureUniformObservations
  Substitution.SubstitutionNormal
  Rule.Preparation.RulePreparationSymbolicInterface.
Require Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariants
  Rule.RuleTranslationContext Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Rule.Preparation.RulePreparationSymbolic.

Module SI := RulePreparationSymbolicInterface.
Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.
Module RSI := RuleSearchInvariants.
Module RSound := RuleTranslationContext.
Module Sched := RuleSearchScheduling.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.
Module UR := RuleReductionSyntacticUniformReduction.
Module MT := RuleReductionSyntacticMatchTransport.

(** * Продолжение целевой подстановки за прежнюю границу

    Все определения ниже чистые: они не упоминают состояние поиска,
    исполнение или выбор ответа. Граница относится к идентификатору, а не
    к уровню. При этом образы старых имён не обязаны быть ограниченными. *)

(** Старые образы сохраняются буквально; остальные вычисляются однократной
    композицией решения запроса и остаточной подстановки. *)
Definition symbolic_extended_target (old : nat)
    (target alpha beta : variable -> runtime_term) : variable -> runtime_term :=
  fun x => if Nat.ltb (fst x) old then target x
           else subst_logical beta (alpha x).

(** Совпадение на старых идентификаторах охватывает все уровни. *)
Lemma symbolic_extended_target_old :
  forall old target alpha beta,
  same_below old (symbolic_extended_target old target alpha beta) target.
Proof.
  intros old target alpha beta x X.
  unfold symbolic_extended_target.
  assert ((fst x <? old) = true) as E by (apply Nat.ltb_lt; exact X).
  now rewrite E.
Qed.

(** На остальных идентификаторах новый образ равен композиции. *)
Lemma symbolic_extended_target_new :
  forall old target alpha beta x,
  old <= fst x ->
  symbolic_extended_target old target alpha beta x =
    subst_logical beta (alpha x).
Proof.
  intros old target alpha beta x X.
  unfold symbolic_extended_target.
  assert ((fst x <? old) = false) as E by (apply Nat.ltb_ge; exact X).
  now rewrite E.
Qed.

(** Допустимость по уровням сохраняется без каких-либо ограничений на
    идентификаторы, встречающиеся внутри образов. *)
Lemma symbolic_extended_target_scoped :
  forall old target alpha beta,
  scoped_instance target -> scoped_instance alpha -> scoped_instance beta ->
  scoped_instance (symbolic_extended_target old target alpha beta).
Proof.
  intros old target alpha beta T A B x.
  unfold symbolic_extended_target.
  destruct (Nat.ltb (fst x) old).
  - apply T.
  - apply subst_logical_scoped; auto.
Qed.

(** Одна и та же остаточная подстановка теперь факторизует новую цель
    на всей числовой области, в частности на любой новой границе. *)
Lemma symbolic_extended_target_factor :
  forall old target alpha beta,
  SI.symbolic_factor old target alpha beta ->
  forall x, subst_logical beta (alpha x) =
    symbolic_extended_target old target alpha beta x.
Proof.
  intros old target alpha beta F x.
  destruct (Nat.lt_ge_cases (fst x) old) as [Old|New].
  - rewrite symbolic_extended_target_old by exact Old.
    now apply F.
  - symmetry. now apply symbolic_extended_target_new.
Qed.

(** Следствие для произвольной границы; условие [old <= new] не нужно,
    поскольку новая цель построена и за новой границей. *)
Lemma symbolic_extended_target_factor_bound :
  forall old new target alpha beta,
  SI.symbolic_factor old target alpha beta ->
  SI.symbolic_factor new
    (symbolic_extended_target old target alpha beta) alpha beta.
Proof.
  intros old new target alpha beta F x _.
  now apply symbolic_extended_target_factor.
Qed.

(** Поточечного равенства достаточно для равенства действия на термы;
    равенство самих функций не постулируется. *)
Lemma symbolic_instance_pointwise :
  forall rho sigma,
  (forall x, rho x = sigma x) ->
  forall t, subst_logical rho t = subst_logical sigma t.
Proof.
  intros rho sigma E t.
  induction t as [x|x|x|c|a IHa b IHb]; simpl; try reflexivity.
  - apply E.
  - now rewrite IHa, IHb.
Qed.

(** Модель старого хранилища сохраняется, если его видимые ключи и значения
    ограничены старой границей. Образы самой модели ограничивать не нужно. *)
Lemma symbolic_extended_target_old_model :
  forall old target alpha beta st,
  store_below old st -> store_model target st ->
  store_model (symbolic_extended_target old target alpha beta) st.
Proof.
  intros old target alpha beta st Below Model.
  eapply store_model_transport; [exact Below| |exact Model].
  intros x X. symmetry. now apply symbolic_extended_target_old.
Qed.

(** Если [alpha] моделирует хранилище ответа запроса, продолженная цель
    моделирует его тоже: факторизация даёт поточечное равенство с
    композицией, а композиция с моделью снова является моделью.
    Ни ограниченность образов, ни экстенсиональность функций не нужны. *)
Lemma symbolic_extended_target_query_model :
  forall old target alpha beta st,
  SI.symbolic_factor old target alpha beta ->
  store_model alpha st ->
  store_model (symbolic_extended_target old target alpha beta) st.
Proof.
  intros old target alpha beta st Factor Model x t Lookup.
  rewrite <- (symbolic_extended_target_factor old target alpha beta Factor x).
  rewrite <- (symbolic_instance_pointwise
    (fun y => subst_logical beta (alpha y))
    (symbolic_extended_target old target alpha beta)
    (symbolic_extended_target_factor old target alpha beta Factor) t).
  rewrite <- subst_logical_compose.
  now rewrite <- (Model x t Lookup).
Qed.

(** Подстановка в исходную цель сохраняется буквально; ограничиваются имена
    в исходном синтаксисе, а не в образах решения. *)
Lemma symbolic_extended_target_goal :
  forall B (g : goal B) old level target alpha beta,
  goal_wf old level g ->
  solution_goal (symbolic_extended_target old target alpha beta) g =
    solution_goal target g.
Proof.
  intros. eapply (proj1 solution_formulas_same_below); eauto.
  apply symbolic_extended_target_old.
Qed.

(** Окружение сохраняется поточечно, без функциональной экстенсиональности. *)
Lemma symbolic_extended_target_environment :
  forall B (env : environment B) old level target alpha beta,
  environment_wf old level env ->
  forall x,
  solution_environment (symbolic_extended_target old target alpha beta) env x =
    solution_environment target env x.
Proof.
  intros. eapply solution_environment_same_below; eauto.
  apply symbolic_extended_target_old.
Qed.

(** Контексты сохраняют отношение замыканий, достаточное для переноса вывода;
    равенство функциональных окружений не требуется. *)
Lemma symbolic_extended_target_context :
  forall ctx old level target alpha beta,
  context_wf old level ctx ->
  lifting_context_rel
    (solution_context (symbolic_extended_target old target alpha beta) ctx)
    (solution_context target ctx).
Proof.
  intros. eapply solution_context_same_below; eauto.
  apply symbolic_extended_target_old.
Qed.

(** Перенос исходного вывода допускает произвольную границу свидетелей
    [bound], независимую от границы имён [old]. Высота вывода здесь не
    оценивается. *)
Lemma symbolic_extended_target_uniform :
  forall B (g : goal B) ctx (env : environment B)
    old level bound target alpha beta,
  context_wf old level ctx -> environment_wf old level env ->
  goal_wf old level g ->
  uniform bound level (solution_context target ctx) B
    (solution_environment target env) (solution_goal target g) ->
  uniform bound level
    (solution_context (symbolic_extended_target old target alpha beta) ctx) B
    (solution_environment (symbolic_extended_target old target alpha beta) env)
    (solution_goal (symbolic_extended_target old target alpha beta) g).
Proof.
  intros B g ctx env old level bound target alpha beta C E G U.
  rewrite (symbolic_extended_target_goal B g old level target alpha beta G).
  eapply (proj1 lifting_uniform_pointwise_mutual); [exact U| |].
  - eapply solution_context_same_below; [exact C|].
    intros x X. symmetry. apply symbolic_extended_target_old. exact X.
  - intros x. symmetry. eapply symbolic_extended_target_environment; eauto.
Qed.

(** Тот же перенос сохраняет точную оценку высоты, необходимую для
    индукции по ограниченному выводу. *)
Lemma symbolic_extended_target_bounded_uniform :
  forall h B (g : goal B) ctx (env : environment B)
    old level bound target alpha beta,
  context_wf old level ctx -> environment_wf old level env ->
  goal_wf old level g ->
  bounded_uniform h bound level (solution_context target ctx) B
    (solution_environment target env) (solution_goal target g) ->
  bounded_uniform h bound level
    (solution_context (symbolic_extended_target old target alpha beta) ctx) B
    (solution_environment (symbolic_extended_target old target alpha beta) env)
    (solution_goal (symbolic_extended_target old target alpha beta) g).
Proof.
  intros h B g ctx env old level bound target alpha beta C E G U.
  rewrite (symbolic_extended_target_goal B g old level target alpha beta G).
  eapply (proj1 bounded_uniform_pointwise_mutual); [exact U| |].
  - eapply solution_context_same_below; [exact C|].
    intros x X. symmetry. apply symbolic_extended_target_old. exact X.
  - intros x. symmetry. eapply symbolic_extended_target_environment; eauto.
Qed.

(** При канонической подстановке ответа и остатке, моделирующем его
    хранилище, новая цель поточечно совпадает с самим остатком. Это не
    равенство функций и не предположение об идемпотентности [target]. *)
Lemma symbolic_extended_target_is_residual :
  forall old target st (S : store_normalizes st) residual,
  store_model residual st ->
  SI.symbolic_factor old target (normal_substitution st S) residual ->
  forall x,
  symbolic_extended_target old target (normal_substitution st S) residual x =
    residual x.
Proof.
  intros old target st S residual Model Factor x.
  rewrite <- (symbolic_extended_target_factor old target
    (normal_substitution st S) residual Factor x).
  symmetry.
  exact (normal_instance st (LVar x) (normal_substitution st S x)
    residual (normal_substitution_correct st S x) Model).
Qed.

(** Внешний мост для конкретного ответа запроса: единственный остаток,
    извлечённый из представления ответа, задаёт продолженную цель на всех
    идентификаторах. Ответ не является предпосылкой чистого символического
    конструктора: это отдельная теорема о данных ответа. *)
Lemma symbolic_actual_answer_extension :
  forall old prepared mid target (Smid : store_normalizes (store mid)),
  old <= next_id prepared ->
  represents_below (next_id prepared) target mid ->
  exists residual,
    scoped_instance residual /\ store_model residual (store mid) /\
    let alpha := normal_substitution (store mid) Smid in
    let extended := symbolic_extended_target old target alpha residual in
    same_below old extended target /\
    SI.symbolic_factor (next_id mid) extended alpha residual /\
    scoped_instance extended /\ store_model extended (store mid) /\
    forall x, extended x = residual x.
Proof.
  intros old prepared mid target Smid Bound Rep.
  destruct (SC.rule_query_answer_single_factor old prepared mid target Smid
    Bound Rep) as [residual [Scoped [Model Factor]]].
  exists residual. split; [exact Scoped|]. split; [exact Model|].
  cbn zeta.
  assert (Pointwise : forall x,
    symbolic_extended_target old target (normal_substitution (store mid) Smid)
      residual x = residual x).
  { eapply symbolic_extended_target_is_residual; eauto. }
  repeat split.
  - apply symbolic_extended_target_old.
  - now apply symbolic_extended_target_factor_bound.
  - intros x. rewrite Pointwise. apply Scoped.
  - eapply symbolic_extended_target_query_model; [exact Factor|].
    apply normal_substitution_is_model.
  - exact Pointwise.
Qed.

(** Чистый перенос для исходного Rule-синтаксиса: контекст и окружение
    не переписываются и подставляются ровно один раз. Доказательство
    использует корректность исходной секвенции, а не ограниченность образов
    её решения. Обработка вложенного [GRule] входит в [translate_wf]. *)
Lemma symbolic_nested_bounded_transport :
  forall h B (ctx : RF.context) (env : environment B) (g : RF.goal B)
    old level bound target alpha beta,
  RF.context_wf old level ctx -> environment_wf old level env ->
  RF.goal_wf old level g ->
  bounded_uniform h bound level
    (solution_context target (RSound.translate_context ctx)) B
    (solution_environment target env)
    (solution_goal target (RT.translate_goal g)) ->
  bounded_uniform h bound level
    (solution_context (symbolic_extended_target old target alpha beta)
      (RSound.translate_context ctx)) B
    (solution_environment (symbolic_extended_target old target alpha beta) env)
    (solution_goal (symbolic_extended_target old target alpha beta)
      (RT.translate_goal g)).
Proof.
  intros h B ctx env g old level bound target alpha beta C E G U.
  eapply symbolic_extended_target_bounded_uniform; [|exact E| |exact U].
  - now apply RSound.translate_context_wf.
  - now apply (proj2 (proj1 RT.translate_wf _ _ _ _)).
Qed.

(** Чистый мост от двойной подстановки в локальном контракте к исходному
    контексту продолжения. Поглощение задаётся поточечно на всех старых
    идентификаторах и уровнях; оно не следует из одной факторизации целевого
    решения. Для реального ответа оно выводится из модели хранилища. *)
Lemma symbolic_pure_continuation_absorb :
  forall B (base : context) (env : environment B) (g : goal B)
    derived old level bound alpha beta,
  context_wf old level base -> environment_wf old level env ->
  goal_wf old level g ->
  (forall x, fst x < old -> subst_logical beta (alpha x) = beta x) ->
  uniform bound level
    (solution_context beta (derived :: solution_context alpha base)) B
    (solution_environment beta (solution_environment alpha env))
    (solution_goal beta (solution_goal alpha g)) ->
  uniform bound level (solution_context beta (derived :: base)) B
    (solution_environment beta env) (solution_goal beta g).
Proof.
  intros B base env g derived old level bound alpha beta CW EW GW Absorb U.
  assert (Agree : UR.scoped_agree old level
    (fun x => subst_logical beta (alpha x)) beta).
  { intros x Id Lev. now apply Absorb. }
  rewrite (proj1 MT.solution_goal_compose_both B g beta alpha) in U.
  rewrite (proj1 UR.solution_formulas_scoped_agree
    B g old level _ _ GW Agree) in U.
  pose proof (UR.composed_solution_context_rel old level
    base beta alpha beta CW Agree) as [Forward Backward].
  eapply (proj1 lifting_uniform_pointwise_mutual); [exact U| |].
  - cbn [solution_context].
    split.
    + intros c [Eq|In].
      * subst c. exists (solution_closure beta derived).
        split; [now left|]. destruct derived as [D dc de].
        simpl. constructor. reflexivity.
      * destruct (Forward c In) as [c' [In' R]].
        exists c'. split; [now right|exact R].
    + intros c [Eq|In].
      * subst c. exists (solution_closure beta derived).
        split; [now left|]. destruct derived as [D dc de].
        simpl. constructor. reflexivity.
      * destruct (Backward c In) as [c' [In' R]].
        exists c'. split; [now right|exact R].
  - intro x. unfold solution_environment. rewrite subst_logical_compose.
    eapply UR.instance_scoped_agree; eauto.
Qed.

(** Необходимый успех matcher для одного узла задаётся чисто синтаксически,
    отдельно от переходной системы и не является сертификатом ответа. *)
Definition symbolic_root_matchable {B} old level initial
    (env : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)) : Prop :=
  exists vs a' d' sigma,
    RulePreparationSymbolic.symbolic_prepare old level initial env q n a d =
      Some (vs, a', d', sigma).

(** Корректность состояния ответа и монотонность его счётчика получаются
    из реального конечного пути запроса, начинающегося после выделения
    имён. Их не требуется включать в чистый символический инвариант. *)
Lemma symbolic_actual_answer_support :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    s (S : store_normalizes (store s)) vs a' d' sigma prepared
    node next mid,
  RS.prepare_wf ctx env level q n a d k s ->
  RP.prepare level s S env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RS.tree_reaches (RS.RLeaf ctx env level q prepared) node ->
  RS.step node (RS.RAnswer mid) next ->
  RS.state_wf mid /\ next_id prepared <= next_id mid.
Proof.
  intros B ctx env level q n a d k s S vs a' d' sigma prepared
    node next mid W Prep Path Step.
  pose proof (RSI.prepare_success_structural B ctx env level q n a d k
    s (next_id s) S vs a' d' sigma prepared W (le_n _) Prep) as Product.
  simpl in Product.
  destruct Product as [inner [_ [[Leaf _] _]]].
  pose proof (Sched.tree_structural_reaches _ _ _
    (RSI.leaf_structural_initial _ _ _ _ _ _ Leaf) Path) as Structural.
  destruct (RSI.structural_step node (RS.RAnswer mid) next
    (next_id prepared) Structural Step) as [_ [Mid Bound]].
  now split.
Qed.

(** Успешная реальная подготовка даёт те же имена и matcher, что и чистая
    подготовка на предзапросной подстановке. После ответа производная
    вычисляется уже по канонической подстановке ответа. Корректность
    получившейся секвенции на границе ответа не постулируется: она вытекает
    из корректности подготовки, монотонности счётчика и проверенного
    обязательства корректности производной.

    Здесь не утверждается существование ответа: [mid] — явно переданное
    состояние с обычными инвариантами ответа. *)
Theorem symbolic_actual_nested_support :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    s (S : store_normalizes (store s)) vs a' d' sigma prepared
    mid (Smid : store_normalizes (store mid)),
  RS.prepare_wf ctx env level q n a d k s ->
  RP.prepare level s S env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RS.state_wf mid -> next_id prepared <= next_id mid ->
  RulePreparationSymbolic.symbolic_prepare (next_id s) level (normal_substitution (store s) S)
    env q n a d = Some (vs, a', d', sigma) /\
  let derived :=
    {| RF.closure_binders := B;
       RF.closure_clause := SG.symbolic_derived
         (normal_substitution (store mid) Smid)
         (fun x => StoreImpl.lookup x sigma) env q a' d' vs ctx;
       RF.closure_env := env |} in
  RF.context_wf (next_id mid) level (derived :: ctx) /\
  environment_wf (next_id mid) level env /\
  RF.goal_wf (next_id mid) level k.
Proof.
  intros B ctx env level q n a d k s S vs a' d' sigma prepared mid Smid
    W Prep Mid Bound.
  split.
  - eapply RulePreparationSymbolic.symbolic_prepare_prepare; exact Prep.
  - cbn zeta.
    pose proof (RSI.prepare_rule_continuation_wf B ctx env level q n a d k s
      S vs a' d' sigma prepared W Prep) as Cont.
    pose proof (RSI.rule_continuation_wf_mono _ _ _ Bound Cont) as ContMid.
    pose proof (RSI.derive_clause_wf_obligation_holds _ mid Smid Mid ContMid)
      as Derived.
    cbn in ContMid, Derived.
    destruct ContMid as [CW [EW [QW [AW [DW [KW [FW MW]]]]]]].
    split.
    + constructor.
      * simpl. split; [exact EW|].
        rewrite SG.symbolic_derived_derive_ctx. exact Derived.
      * exact CW.
    + now split.
Qed.

(** Возобновление использует точно ту же производную и сохраняет исходные
    окружение, продолжение и контекст; преобразованный контекст не
    подставляется второй раз в сам синтаксис узла. *)
Lemma symbolic_resume_exact :
  forall B (ctx : RF.context) (env : environment B) level
    (q a' : RF.goal B) (d' : RF.clause B) vs sigma (k : RF.goal B)
    mid (Smid : store_normalizes (store mid)),
  RS.resume_rule
    {| RS.rr_context := ctx; RS.rr_binders := B; RS.rr_env := env;
       RS.rr_level := level; RS.rr_query := q; RS.rr_open_premise := a';
       RS.rr_open_conclusion := d'; RS.rr_fresh := vs;
       RS.rr_match_store := sigma; RS.rr_continuation := k |} mid Smid =
  RS.RLeaf
    ({| RF.closure_binders := B;
        RF.closure_clause := SG.symbolic_derived
          (normal_substitution (store mid) Smid)
          (fun x => StoreImpl.lookup x sigma) env q a' d' vs ctx;
        RF.closure_env := env |} :: ctx) env level k mid.
Proof.
  intros. unfold RS.resume_rule. cbn.
  now rewrite SG.symbolic_derived_derive_ctx.
Qed.
