From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Streams Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformObservations
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformStructural
  Pure.Uniform.PureUniformLemmaReuse
  Substitution.Substitution Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination.
Require Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparationDerive
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge
  Rule.Derived.RuleDerivedEnvironment Rule.Derived.RuleDerivedTelescope
  Rule.Derived.RuleDerivedActualWitnesses
  Rule.RuleInstantiation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Search.Freshness.RuleSearchFreshnessSupport
  Rule.MatchingSyntax.RuleMatchingSyntaxFullInvariant
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Search.RuleSearchSoundness
  Rule.Search.RuleSearchBridge
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Search.Completeness.RuleSearchCompleteness.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RD := RulePreparationDerive.
Module Bridge := RuleReductionSyntacticBridge.
Module Sound := RuleSearchBridge.
Module SG := RulePreparationSymbolicGeneralization.
Module PF := PureFormulas.
Module RP := RulePreparation.
Module RI := RuleInstantiation.
Module DE := RuleDerivedEnvironment.
Module DT := RuleDerivedTelescope.
Module SC := RuleSearchCompleteness.
Module SI := RulePreparationSymbolicInterface.
Module RS := RuleSearch.
Module RSI := RuleSearchInvariants.
Module Sched := RuleSearchScheduling.

Require Export Rule.Preparation.RulePreparationSymbolicInstantiation.

(** * Свежий свидетель и одна остаточная подстановка

    Операционное [GExists] вводит [LVar (old, level)], а не произвольный
    вычисленный терм. Его семантическое значение задаёт остаточная
    подстановка. Для сохранения факторизации используется ограниченность
    нормальных форм старых имён в самом хранилище; образы целевого решения
    и остатка не ограничиваются. *)

(** Переопределить только свежую логическую переменную; другие уровни того
    же идентификатора и все прежние идентификаторы сохраняются. *)
Definition symbolic_assign_witness (old level : nat) (w : runtime_term)
    (residual : variable -> runtime_term) : variable -> runtime_term :=
  fun x => if variable_eq_dec x (old, level) then w else residual x.

(** Совпадение ниже границы включает все уровни имён. *)
Lemma symbolic_assign_witness_old :
  forall old level w residual,
    same_below old residual (symbolic_assign_witness old level w residual).
Proof.
  intros old level w residual x Below.
  unfold symbolic_assign_witness.
  destruct (variable_eq_dec x (old, level)); [subst; simpl in Below; lia|].
  reflexivity.
Qed.

(** Свежему имени назначается непосредственно свидетель. *)
Lemma symbolic_assign_witness_new :
  forall old level w residual,
    symbolic_assign_witness old level w residual (old, level) = w.
Proof.
  intros. unfold symbolic_assign_witness.
  destruct (variable_eq_dec (old, level) (old, level)); congruence.
Qed.

(** Переопределение сохраняет допустимость уровней, если свидетель допустим
    на уровне выделения; ограничение его идентификаторов здесь не нужно. *)
Lemma symbolic_assign_witness_scoped :
  forall old level w residual,
    scoped_instance residual -> scoped_term level w ->
    scoped_instance (symbolic_assign_witness old level w residual).
Proof.
  intros old level w residual Scoped W x.
  unfold symbolic_assign_witness.
  destruct (variable_eq_dec x (old, level)) as [E|E].
  - subst x. exact W.
  - apply Scoped.
Qed.

(** Если входное хранилище ограничено [old], его каноническая подстановка
    фиксирует всякое имя с идентификатором от [old], независимо от уровня. *)
Lemma symbolic_canonical_fixes_fresh :
  forall old st (S : store_normalizes st) x,
    store_below old st -> old <= fst x ->
    normal_substitution st S x = LVar x.
Proof.
  intros old st S x Below X.
  apply (normal_substitution_free st (normal_substitution st S)
    (normal_substitution_correct st S)).
  eapply lookup_above_bound; eauto.
Qed.

(** Нормальная форма каждого старого имени по ограниченному хранилищу
    содержит только старые идентификаторы; это свойство хранилища, а не
    ограничение произвольных образов целевого решения. *)
Lemma symbolic_canonical_old_support :
  forall old st (S : store_normalizes st) x,
    store_below old st -> fst x < old ->
    ids_below old (normal_substitution st S x).
Proof.
  intros old st S x Below X.
  eapply normal_ids_below.
  - apply normal_substitution_correct.
  - exact Below.
  - unfold ids_below. simpl. intros i [<-|[]]. exact X.
Qed.

(** Основной чистый шаг экзистенциального lifting: тот же остаток
    переопределяется на выделенном имени, сохраняет факторизацию на всех
    старых идентификаторах и представляет произвольный допустимый свидетель.
    Никаких условий на идентификаторы внутри образов [target] и [residual]
    не предполагается. *)
Theorem symbolic_fresh_witness_factor :
  forall old level st (S : store_normalizes st) target residual w,
    store_below old st ->
    SI.symbolic_factor old target (normal_substitution st S) residual ->
    scoped_instance residual -> scoped_term level w ->
    let beta := symbolic_assign_witness old level w residual in
    SI.symbolic_factor old target (normal_substitution st S) beta /\
    beta (old, level) = w /\
    instance beta (normal_substitution st S (old, level)) = w /\
    scoped_instance beta.
Proof.
  intros old level st S target residual w Below Factor Scoped Witness.
  cbn zeta. repeat split.
  - intros x X.
    rewrite <- (instance_same_below old residual
      (symbolic_assign_witness old level w residual)
      (normal_substitution st S x)).
    + now apply Factor.
    + eapply symbolic_canonical_old_support; eauto.
    + apply symbolic_assign_witness_old.
  - apply symbolic_assign_witness_new.
  - rewrite (symbolic_canonical_fixes_fresh old st S (old, level))
      by (auto; simpl; lia).
    simpl. apply symbolic_assign_witness_new.
  - now apply symbolic_assign_witness_scoped.
Qed.


(** Единая целевая оценка для тела получается композицией канонической
    начальной оценки с остатком, переназначенным на свежее имя. *)
Definition symbolic_witness_target (old level : nat) st
    (S : store_normalizes st) residual w : variable -> runtime_term :=
  fun x => instance (symbolic_assign_witness old level w residual)
    (normal_substitution st S x).

(** Новая единая оценка продолжает прежнюю на всех старых идентификаторах,
    задаёт свидетель свежему имени, остаётся допустимой и моделью прежнего
    store. Новая граница тела равна [S old], но старое равенство не
    ограничивается уровнем. *)
Theorem symbolic_witness_target_extension :
  forall old level st (S : store_normalizes st) target residual w,
    store_below old st -> scoped_store st -> store_model target st ->
    SI.symbolic_factor old target (normal_substitution st S) residual ->
    scoped_instance residual -> scoped_term level w ->
    same_below old target (symbolic_witness_target old level st S residual w) /\
    symbolic_witness_target old level st S residual w (old, level) = w /\
    scoped_instance (symbolic_witness_target old level st S residual w) /\
    store_model (symbolic_witness_target old level st S residual w) st.
Proof.
  intros old level st S target residual w Below StoreScoped Model Factor
    ResidualScoped Witness.
  pose proof (symbolic_fresh_witness_factor old level st S target residual w
    Below Factor ResidualScoped Witness) as [F [_ [Fresh Scoped]]].
  assert (Same : same_below old target
    (symbolic_witness_target old level st S residual w)).
  { intros x X. symmetry. apply F. exact X. }
  split; [exact Same|]. split.
  - exact Fresh.
  - split.
    + intros x. unfold symbolic_witness_target.
      apply instance_scoped.
      * exact Scoped.
      * apply RuleSearchSoundness.normal_substitution_scoped.
        exact StoreScoped.
    + eapply store_model_transport; eauto.
Qed.

(** После вычисления среды свежая логическая переменная даёт именно
    произвольный свидетель, а все старые значения совпадают с исходной
    целевой оценкой. Функциональное равенство сред не требуется. *)
Lemma symbolic_witness_target_environment :
  forall B old level st (S : store_normalizes st) target residual w
    (env : environment B),
    store_below old st ->
    SI.symbolic_factor old target (normal_substitution st S) residual ->
    scoped_instance residual -> scoped_term level w ->
    environment_wf old level env ->
    forall x,
      solution_environment (symbolic_witness_target old level st S residual w)
        (extend_environment (LVar (old, level)) env) x =
      extend_environment w (solution_environment target env) x.
Proof.
  intros B old level st S target residual w env Below Factor Scoped W EW x.
  pose proof (symbolic_fresh_witness_factor old level st S target residual w
    Below Factor Scoped W) as [F [_ [Fresh _]]].
  destruct x as [b|].
  - simpl. symmetry. apply instance_same_below with (n := old).
    + exact (proj1 (EW b)).
    + intros y Y. symmetry. apply F. exact Y.
  - exact Fresh.
Qed.

(** После шага [GForall] новое имя — eigen-переменная, а не логическая:
    любая подстановка решений оставляет её буквально той же. *)
Lemma symbolic_forall_eigen_stable :
  forall old level rho,
    instance rho (EVar (old, S level)) = EVar (old, S level).
Proof. reflexivity. Qed.

(** Шаги экзистенциальной цели и обратной цепочки выделяют один и тот же
    вид свежего логического имени. Этот факт отдельно от чистой алгебры
    факторизации, и он не предполагает ответа или продуктивности поиска. *)
Lemma symbolic_fresh_operational_steps :
  (forall B ctx (env : environment B) level (g : RF.goal (option B)) s,
    RS.step (RS.RLeaf ctx env level (RF.GExists g) s) RS.RTick
      (RS.RRunning (RS.RLeaf ctx
        (extend_environment (LVar (next_id s, level)) env) level g
        {| store := store s; next_id := S (next_id s) |}))) /\
  (forall B ctx (env : environment B) level (d : RF.clause (option B))
    p t s,
    RS.step (RS.RBackchain ctx env level (RF.DForall d) p t s) RS.RTick
      (RS.RRunning (RS.RBackchain ctx
        (extend_environment (LVar (next_id s, level)) env) level d p t
        {| store := store s; next_id := S (next_id s) |}))).
Proof. split; intros; [apply RS.Step_exists|apply RS.Step_back_forall]. Qed.

(** Перепараметризация тела экзистенциальной цели сохраняет точную высоту
    данного чистого вывода: произвольный свидетель в вычисленном окружении
    заменяется свежим символическим именем в исходном окружении, а единая
    целевая оценка получается из канонической оценки и одного остатка.
    Прежняя граница [old] увеличивается до [S old] без потери высоты.
    Внутренний синтаксис [g] может содержать вложенные [GRule]. *)
Theorem symbolic_fresh_witness_bounded_body :
  forall h B (ctx : RF.context) (env : environment B)
    (g : RF.goal (option B)) old level st (S : store_normalizes st)
    target residual witness,
    store_below old st ->
    SI.symbolic_factor old target (normal_substitution st S) residual ->
    scoped_instance residual -> scoped_term level witness ->
    RF.context_wf old level ctx -> environment_wf old level env ->
    RF.goal_wf old level g ->
    bounded_uniform h old level
      (solution_context target (Sound.translate_context ctx)) (option B)
      (extend_environment witness (solution_environment target env))
      (solution_goal target (RT.translate_goal g)) ->
    bounded_uniform h (Datatypes.S old) level
      (solution_context (symbolic_witness_target old level st S residual witness)
        (Sound.translate_context ctx)) (option B)
      (solution_environment (symbolic_witness_target old level st S residual witness)
        (extend_environment (LVar (old, level)) env))
      (solution_goal (symbolic_witness_target old level st S residual witness)
        (RT.translate_goal g)).
Proof.
  intros h B ctx env g old level st S target residual witness Below Factor
    Scoped W CW EW GW U.
  pose proof (symbolic_fresh_witness_factor old level st S target residual
    witness Below Factor Scoped W) as [F _].
  assert (Same : same_below old target
    (symbolic_witness_target old level st S residual witness)).
  { intros x X. symmetry. now apply F. }
  assert (G : goal_wf old level (RT.translate_goal g)).
  { apply (proj2 (proj1 RT.translate_wf _ _ _ _)). exact GW. }
  pose proof (proj1 solution_formulas_same_below _ (RT.translate_goal g)
    old level target _ G Same) as GoalEq.
  apply (proj1 bounded_uniform_bound_mutual) with (n := old); [|lia].
  rewrite <- GoalEq.
  eapply (proj1 bounded_uniform_pointwise_mutual); [exact U| |].
  - apply solution_context_same_below with (n := old) (l := level).
    + now apply Sound.translate_context_wf.
    + exact Same.
  - intros x. symmetry.
    eapply symbolic_witness_target_environment; eauto.
Qed.


(** Та же перепараметризация для программного [DForall] в обратной цепочке.
    Раскрытый аргумент атома также переносится по старой поддержке; высота
    вывода и значение свидетеля сохраняются. *)
Theorem symbolic_fresh_witness_bounded_back :
  forall h B (ctx : RF.context) (env : environment B)
    (d : RF.clause (option B)) old level st (S : store_normalizes st)
    target residual witness p t,
    store_below old st ->
    SI.symbolic_factor old target (normal_substitution st S) residual ->
    scoped_instance residual -> scoped_term level witness ->
    RF.context_wf old level ctx -> environment_wf old level env ->
    RF.clause_wf old level d -> ids_below old t ->
    bounded_uniform_back h old level
      (solution_context target (Sound.translate_context ctx)) (option B)
      (extend_environment witness (solution_environment target env))
      (solution_clause target (RT.translate_clause d)) p (instance target t) ->
    bounded_uniform_back h (Datatypes.S old) level
      (solution_context (symbolic_witness_target old level st S residual witness)
        (Sound.translate_context ctx)) (option B)
      (solution_environment (symbolic_witness_target old level st S residual witness)
        (extend_environment (LVar (old, level)) env))
      (solution_clause (symbolic_witness_target old level st S residual witness)
        (RT.translate_clause d)) p
      (instance (symbolic_witness_target old level st S residual witness) t).
Proof.
  intros h B ctx env d old level st S target residual witness p t Below Factor
    Scoped W CW EW DW TW U.
  pose proof (symbolic_fresh_witness_factor old level st S target residual
    witness Below Factor Scoped W) as [F _].
  assert (Same : same_below old target
    (symbolic_witness_target old level st S residual witness)).
  { intros x X. symmetry. now apply F. }
  assert (D : clause_wf old level (RT.translate_clause d)).
  { apply (proj2 (proj2 RT.translate_wf _ _ _ _)). exact DW. }
  pose proof (proj2 solution_formulas_same_below _ (RT.translate_clause d)
    old level target _ D Same) as ClauseEq.
  pose proof (instance_same_below old target
    (symbolic_witness_target old level st S residual witness) t TW Same) as TEq.
  apply (proj2 bounded_uniform_bound_mutual) with (n := old); [|lia].
  rewrite <- ClauseEq, <- TEq.
  eapply (proj2 bounded_uniform_pointwise_mutual); [exact U| |].
  - apply solution_context_same_below with (n := old) (l := level).
    + now apply Sound.translate_context_wf.
    + exact Same.
  - intros x. symmetry.
    eapply symbolic_witness_target_environment; eauto.
Qed.

(** Чистая версия алгебры, независимая от реализации store: в качестве
    символического инварианта предъявляются только два проверяемых свойства
    начальной оценки — поддержка старых образов и неподвижность нового имени.
    Для канонической оценки они уже доказаны выше из [store_below]. *)
Lemma symbolic_fresh_witness_factor_abstract :
  forall old level alpha target residual witness,
    (forall x, fst x < old -> ids_below old (alpha x)) ->
    alpha (old, level) = LVar (old, level) ->
    SI.symbolic_factor old target alpha residual ->
    scoped_instance residual -> scoped_term level witness ->
    let beta := symbolic_assign_witness old level witness residual in
    SI.symbolic_factor old target alpha beta /\
    instance beta (alpha (old, level)) = witness /\
    scoped_instance beta.
Proof.
  intros old level alpha target residual witness Support Fresh Factor Scope W.
  cbn zeta. split.
  - intros x X.
    rewrite <- (instance_same_below old residual
      (symbolic_assign_witness old level witness residual) (alpha x)).
    + apply Factor. exact X.
    + now apply Support.
    + apply symbolic_assign_witness_old.
  - split.
    + rewrite Fresh. simpl. apply symbolic_assign_witness_new.
    + now apply symbolic_assign_witness_scoped.
Qed.

(** Из ограниченности store непосредственно следует отсутствие нового
    имени как в ключах, так и внутри каждого видимого значения. *)
Lemma symbolic_fresh_absent_store :
  forall old level st,
    store_below old st ->
    StoreImpl.lookup (old, level) st = None /\
    forall x t, StoreImpl.lookup x st = Some t ->
      ~ occurs (old, level) t.
Proof.
  intros old level st Below. split.
  - eapply lookup_above_bound; [exact Below|simpl; lia].
  - intros x t Lookup Occ.
    pose proof (Below x t Lookup) as [_ Ids].
    pose proof (occurs_id_in_term_ids t (old, level) Occ) as InId.
    specialize (Ids old InId). lia.
Qed.

(** Корректное исходное окружение также не содержит свежего имени ни в
    одном своём значении. Это относится к исходному окружению, а не к
    произвольным образам целевой оценки. *)
Lemma symbolic_fresh_absent_environment :
  forall B old level (env : environment B),
    environment_wf old level env ->
    forall b, ~ occurs (old, level) (env b).
Proof.
  intros B old level env W b Occ.
  pose proof (proj1 (W b)) as Ids.
  pose proof (occurs_id_in_term_ids (env b) (old, level) Occ) as InId.
  specialize (Ids old InId). lia.
Qed.

(** Новая eigen-переменная остаётся неподвижной также в окружении:
    подстановка действует на прежние значения, но не переписывает её. *)
Lemma symbolic_forall_environment :
  forall B old level rho (env : environment B) x,
    solution_environment rho
      (extend_environment (EVar (old, S level)) env) x =
    extend_environment (EVar (old, S level))
      (solution_environment rho env) x.
Proof. intros B old level rho env [b|]; reflexivity. Qed.

(** По ограничению уровней новая eigen-переменная не встречается в образе
    никакого логического имени прежнего уровня. Ограничения на числовые
    идентификаторы внутри этих образов не требуется. *)
Lemma symbolic_forall_eigen_absent_scoped_images :
  forall old level rho x,
    scoped_instance rho -> snd x <= level ->
    ~ eigen_occurs_term (old, S level) (rho x).
Proof.
  intros old level rho x Scope Level Occ.
  pose proof (eigen_occurs_runtime_scoped (rho x) (snd x)
    (old, S level) (Scope x) Occ) as Bound.
  simpl in Bound. lia.
Qed.

(** Непосредственный переход системы поиска для всеобщей цели вводит
    именно жёсткое eigen-имя следующего уровня и увеличивает счётчик. *)
Lemma symbolic_forall_operational_step :
  forall B ctx (env : environment B) level (g : RF.goal (option B)) s,
    RS.step (RS.RLeaf ctx env level (RF.GForall g) s) RS.RTick
      (RS.RRunning (RS.RLeaf ctx
        (extend_environment (EVar (next_id s, S level)) env) (S level) g
        {| store := store s; next_id := S (next_id s) |})).
Proof. intros. apply RS.Step_forall. Qed.

(** * Граница для индекса результата запроса

    Каноническая оценка хранится отдельно от целевой оценки. Следующий
    предикат описывает только её наблюдаемые синтаксические свойства и не
    упоминает состояние поиска или ответ. *)

(** Допустимая оценка имеет ограниченные старые образы, фиксирует все новые
    имена на каждом уровне и идемпотентна поточечно. *)
Definition symbolic_canonical_shape (old : nat)
    (alpha : variable -> runtime_term) : Prop :=
  scoped_instance alpha /\
  (forall x, fst x < old -> ids_below old (alpha x)) /\
  (forall x, old <= fst x -> alpha x = LVar x) /\
  (forall x, instance alpha (alpha x) = alpha x).

(** Все эти свойства следуют из нормализации корректного ограниченного
    хранилища; равенство доказательств нормализуемости не используется. *)
Lemma symbolic_canonical_shape_from_store :
  forall old st (S : store_normalizes st),
    store_below old st -> scoped_store st ->
    symbolic_canonical_shape old (normal_substitution st S).
Proof.
  intros old st S Below Scope.
  unfold symbolic_canonical_shape. repeat split.
  - now apply RuleSearchSoundness.normal_substitution_scoped.
  - intros x X. eapply symbolic_canonical_old_support; eauto.
  - intros x X. eapply symbolic_canonical_fixes_fresh; eauto.
  - intros x.
    pose proof (normal_instance st (LVar x) (normal_substitution st S x)
      (normal_substitution st S) (normal_substitution_correct st S x)
      (normal_substitution_is_model st S)) as E.
    simpl in E. symmetry. exact E.
Qed.

(** Тождественная оценка удовлетворяет форме при любой границе. *)
Lemma symbolic_identity_canonical_shape :
  forall old, symbolic_canonical_shape old symbolic_identity.
Proof.
  intros old. unfold symbolic_canonical_shape.
  split; [apply symbolic_identity_scoped|]. split.
  - intros x X. unfold symbolic_identity, ids_below. simpl.
    intros i [<-|[]]. exact X.
  - split; reflexivity.
Qed.

(** Увеличение границы сохраняет каноническую форму: на новых старых именах
    исходная оценка тождественна, а прежняя поддержка расширяется монотонно. *)
Lemma symbolic_canonical_shape_bound_mono :
  forall old new alpha,
    old <= new -> symbolic_canonical_shape old alpha ->
    symbolic_canonical_shape new alpha.
Proof.
  intros old new alpha Bound [Scope [Support [Fresh Idem]]].
  unfold symbolic_canonical_shape.
  split; [exact Scope|]. split.
  - intros x X.
    destruct (Nat.lt_ge_cases (fst x) old) as [Old|New].
    + eapply ids_below_mono; [exact Bound|now apply Support].
    + rewrite Fresh by exact New.
      unfold ids_below. simpl. intros i [<-|[]]. exact X.
  - split.
    + intros x X. apply Fresh. lia.
    + exact Idem.
Qed.

(** Алгебра свежего свидетеля формулируется полностью символически:
    свойства канонической формы обеспечивают поддержку и неподвижность без
    обращения к store, а ограничений на образы целевого решения нет. *)
Lemma symbolic_canonical_witness_factor :
  forall old level alpha target residual witness,
    symbolic_canonical_shape old alpha ->
    SI.symbolic_factor old target alpha residual ->
    scoped_instance residual -> scoped_term level witness ->
    let beta := symbolic_assign_witness old level witness residual in
    SI.symbolic_factor old target alpha beta /\
    instance beta (alpha (old, level)) = witness /\
    scoped_instance beta.
Proof.
  intros old level alpha target residual witness
    [Scope [Support [Fresh Idem]]] Factor R W.
  eapply symbolic_fresh_witness_factor_abstract; eauto.
Qed.

(** Канонические оценки, совпадающие на старой границе, совпадают
    поточечно и за ней: обе тождественны на новых идентификаторах.
    Это не равенство функций. *)
Lemma symbolic_canonical_same_pointwise :
  forall old alpha gamma,
    symbolic_canonical_shape old alpha -> symbolic_canonical_shape old gamma ->
    same_below old alpha gamma -> forall x, alpha x = gamma x.
Proof.
  intros old alpha gamma [_ [_ [A _]]] [_ [_ [G _]]] Same x.
  destruct (Nat.lt_ge_cases (fst x) old) as [Before|After].
  - now apply Same.
  - rewrite A, G by exact After. reflexivity.
Qed.

(** Успешная символическая подготовка на канонической оценке конкретного
    входного store не только следует из фактической, но и определяет её
    результат. Возвращается ровно то состояние, которое вычисляет
    [allocate_fresh], и тот же matcher с тем же доменом записей. *)
Lemma symbolic_prepare_canonical_to_actual :
  forall B level s (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs a' d' matching,
    SC.symbolic_prepare (next_id s) level
      (normal_substitution (store s) S) env q n a d =
      Some (vs, a', d', matching) ->
    RP.prepare level s S env q n a d =
      Some (vs, a', d', matching, snd (RP.allocate_fresh level n s)).
Proof.
  intros B level s S env q n a d vs a' d' matching Prepared.
  unfold SC.symbolic_prepare in Prepared.
  rewrite SC.symbolic_fresh_allocate in Prepared.
  unfold RP.prepare.
  destruct (RP.allocate_fresh level n s) as [fresh allocated] eqn:A.
  simpl in Prepared |- *.
  unfold RP.match_closed_goals.
  rewrite !(proj1 Bridge.bridge_norm_sigma_subst).
  destruct (RuleMatchingSyntax.match_goal_full closed_environment RP.empty_binder_eq
    fresh
    (RD.sigma_subst_goal (normal_substitution (store s) S)
      (RP.close_goal env (RI.open_telescope_goal (Cst 0)
        (map (fun x => LVar x) fresh) n a)))
    (RD.sigma_subst_goal (normal_substitution (store s) S)
      (RP.close_goal env q)) StoreImpl.empty) eqn:M;
    try discriminate.
  inversion Prepared; subst. reflexivity.
Qed.

(** Начальная символическая и фактическая подготовки буквально совпадают
    при гипотезах полного lifting: каноничность и совпадение ниже границы
    дают поточечное совпадение начальных оценок на всех именах. Это относится
    к подготовке *до* запроса и не отождествляет более поздние ответы MGU. *)
Theorem symbolic_rule_initial_prepare_actual :
  forall B level s (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) initial vs a' d' matching,
    RS.state_wf s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) S) ->
    SC.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    RP.prepare level s S env q n a d =
      Some (vs, a', d', matching, snd (RP.allocate_fresh level n s)).
Proof.
  intros B level s S env q n a d initial vs a' d' matching SW Canon Same P.
  assert (Normal : symbolic_canonical_shape (next_id s)
    (normal_substitution (store s) S)).
  { destruct SW as [Fresh [_ Scoped]].
    apply symbolic_canonical_shape_from_store; assumption. }
  assert (Eq : forall x, initial x = normal_substitution (store s) S x).
  { eapply symbolic_canonical_same_pointwise; eauto. }
  apply symbolic_prepare_canonical_to_actual.
  rewrite <- (symbolic_prepare_initial_pointwise B (next_id s) level initial
    (normal_substitution (store s) S) env q n a d Eq).
  exact P.
Qed.

(** * Входные и выходные оценки символического вывода

    Следующая спецификация не содержит store, шагов LTS или потока ответов.
    Входная оценка описывает текущие ограничения; выходная оценка задаётся
    конструктором равенства как наиболее общее допустимое решение. *)

(** Поточечное удовлетворение уже накопленной подстановке. Оно не требует
    равенства функций и не ограничивает идентификаторы в образах [rho]. *)
Definition symbolic_satisfies (alpha rho : variable -> runtime_term) : Prop :=
  forall x, instance rho (alpha x) = rho x.

(** Декларативный ограниченный scoped MGU для пары исходных runtime-термов.
    Любое допустимое решение входной оценки и уравнения факторизуется на всех
    старых идентификаторах через один допустимый остаток, удовлетворяющий
    выходной оценке. Новые имена могут быть выделены до [new]. *)
Definition symbolic_pair_mgu (old new : nat)
    (alpha : variable -> runtime_term) (a b : runtime_term)
    (out : variable -> runtime_term) : Prop :=
  old <= new /\ symbolic_canonical_shape new out /\
  symbolic_satisfies alpha out /\ instance out a = instance out b /\
  forall rho, scoped_instance rho -> symbolic_satisfies alpha rho ->
    instance rho a = instance rho b ->
    exists beta, scoped_instance beta /\ symbolic_satisfies out beta /\
      SI.symbolic_factor old rho out beta.

(** Рефлексивное уравнение допускает входную каноническую оценку как MGU:
    любой допустимый остаток уже факторизует решение через неё. *)
Lemma symbolic_pair_mgu_reflexive :
  forall old alpha t, symbolic_canonical_shape old alpha ->
    symbolic_pair_mgu old old alpha t t alpha.
Proof.
  intros old alpha t Canon.
  destruct Canon as [Scope [Support [Fresh Idem]]].
  unfold symbolic_pair_mgu. split; [lia|]. split.
  - repeat split; assumption.
  - split; [exact Idem|]. split; [reflexivity|].
    intros rho R Abs Eq. exists rho. split; [exact R|].
    split; [exact Abs|]. intros x _. apply Abs.
Qed.

(** Факторизация через MGU переносит решённое уравнение в произвольную
    целевую оценку, если исходные термы ограничены старой границей.
    Образы цели и остатка не обязаны иметь ограниченную поддержку. *)
Lemma symbolic_pair_mgu_target_equality :
  forall old new initial a b out target beta,
    symbolic_pair_mgu old new initial a b out ->
    ids_below old a -> ids_below old b ->
    SI.symbolic_factor old target out beta ->
    instance target a = instance target b.
Proof.
  intros old new initial a b out target beta
    [_ [_ [_ [Solved _]]]] A B Factor.
  assert (Same : same_below old target (fun x => instance beta (out x))).
  { intros x X. symmetry. now apply Factor. }
  rewrite (instance_same_below old target
    (fun x => instance beta (out x)) a A Same).
  rewrite (instance_same_below old target
    (fun x => instance beta (out x)) b B Same).
  rewrite <- !instance_compose. now rewrite Solved.
Qed.

(** Поточечно равные runtime-подстановки одинаково инстанцируют термы;
    функциональная экстенсиональность не используется. *)
Lemma symbolic_runtime_instance_pointwise :
  forall rho sigma, (forall x, rho x = sigma x) ->
    forall t, instance rho t = instance sigma t.
Proof.
  intros rho sigma Eq t. induction t as [x|x|b|c|a IHa b IHb]; simpl;
    try reflexivity.
  - apply Eq.
  - now rewrite IHa, IHb.
Qed.

(** Поточечное поглощение канонической оценки означает модель исходного
    хранилища. Это обратная сторона уже доказанного в [SC] утверждения о
    поглощении любой моделью. *)
Lemma symbolic_satisfies_normal_model :
  forall st (S : store_normalizes st) rho,
    symbolic_satisfies (normal_substitution st S) rho -> store_model rho st.
Proof.
  intros st S rho Abs x t Lookup.
  pose proof (normal_substitution_is_model st S x t Lookup) as E.
  pose proof (f_equal (instance rho) E) as F.
  rewrite Abs, instance_compose in F.
  rewrite (symbolic_runtime_instance_pointwise
    (fun y => instance rho (normal_substitution st S y)) rho Abs t) in F.
  exact F.
Qed.

(** Реальная успешная унификация одной пары удовлетворяет store-free
    спецификации [symbolic_pair_mgu] на канонических входе и выходе.
    Предъявлены обычные инварианты входного и выходного состояний; эта
    лемма не входит в определение символического суждения и не утверждает
    существование ответа. *)
Theorem symbolic_pair_mgu_actual :
  forall a b s out (Sin : store_normalizes (store s))
    (Sout : store_normalizes (store out)),
    RS.state_wf s -> RS.state_wf out ->
    ids_below (next_id s) a -> ids_below (next_id s) b ->
    unify [(a, b)] s (Some out) ->
    symbolic_pair_mgu (next_id s) (next_id out)
      (normal_substitution (store s) Sin) a b
      (normal_substitution (store out) Sout).
Proof.
  intros a b s out Sin Sout [Fresh [Nin ScopeIn]]
    [FreshOut [Nout ScopeOut]] A B Unify.
  assert (Bounds : equations_below (next_id s) [(a, b)]).
  { constructor; [now split|constructor]. }
  destruct (unify_preserves_normalization [(a, b)] s out Unify Fresh Bounds)
    as [_ [Monotone _]].
  pose proof (normal_unifier_principal [(a, b)] s out Sout Unify Fresh Bounds
    ScopeOut) as [OutScope [OutModel [InModel [Equation Principal]]]].
  unfold symbolic_pair_mgu. split; [exact Monotone|]. split.
  - eapply symbolic_canonical_shape_from_store; [exact FreshOut|exact ScopeOut].
  - split.
    + unfold symbolic_satisfies.
      apply SC.model_absorbs_normal_substitution. exact InModel.
    + split.
      * inversion Equation; subst. exact H1.
      * intros rho RhoScope Abs Equal.
        assert (RhoModel : store_model rho (store s)).
        { now apply symbolic_satisfies_normal_model with (S := Sin). }
        assert (Equations : equations_model rho [(a, b)]).
        { constructor; [exact Equal|constructor]. }
        destruct (Principal rho RhoModel RhoScope Equations)
          as [beta [BetaScope [BetaModel Factor]]].
        exists beta. split; [exact BetaScope|]. split.
        -- unfold symbolic_satisfies.
           apply SC.model_absorbs_normal_substitution. exact BetaModel.
        -- intros x X. symmetry. now apply Factor.
Qed.

(** Два scoped MGU одной задачи взаимно факторизуются на всей исходной
    границе: для каждого направления предъявляется один остаток,
    удовлетворяющий соответствующей выходной оценке. Выходные границы
    и образы представителей могут различаться. *)
Lemma symbolic_pair_mgu_bifactor :
  forall old new1 new2 initial a b out1 out2,
    symbolic_pair_mgu old new1 initial a b out1 ->
    symbolic_pair_mgu old new2 initial a b out2 ->
    (exists beta12, scoped_instance beta12 /\ symbolic_satisfies out1 beta12 /\
      SI.symbolic_factor old out2 out1 beta12) /\
    (exists beta21, scoped_instance beta21 /\ symbolic_satisfies out2 beta21 /\
      SI.symbolic_factor old out1 out2 beta21).
Proof.
  intros old new1 new2 initial a b out1 out2
    [_ [C1 [A1 [E1 P1]]]] [_ [C2 [A2 [E2 P2]]]].
  split.
  - apply P1; [exact (proj1 C2)|exact A2|exact E2].
  - apply P2; [exact (proj1 C1)|exact A1|exact E1].
Qed.

(** Спецификация MGU не различает поточечно равные входные оценки. *)
Lemma symbolic_pair_mgu_initial_pointwise :
  forall old new alpha gamma a b out,
    (forall x, alpha x = gamma x) ->
    symbolic_pair_mgu old new alpha a b out ->
    symbolic_pair_mgu old new gamma a b out.
Proof.
  intros old new alpha gamma a b out Eq
    [Bound [Canon [Abs [Equal Principal]]]].
  unfold symbolic_pair_mgu. split; [exact Bound|].
  split; [exact Canon|]. split.
  - intros x. rewrite <- Eq. apply Abs.
  - split; [exact Equal|].
    intros rho Scope AbsGamma Equations.
    apply Principal; [exact Scope| |exact Equations].
    intros x. rewrite Eq. apply AbsGamma.
Qed.

(** Для одного фактического успешного шага унификации и одного
    символического MGU получаем взаимную факторизацию их канонических
    представителей. Входные оценки сравниваются лишь на старой границе,
    выходы и их свежие имена не отождествляются. Эта теорема касается пары
    уравнений, а не утверждает устойчивости matcher или производной. *)
Theorem symbolic_pair_mgu_actual_bifactor :
  forall a b s actual (Sin : store_normalizes (store s))
    (Sout : store_normalizes (store actual)) initial new symbolic_out,
    RS.state_wf s -> RS.state_wf actual ->
    ids_below (next_id s) a -> ids_below (next_id s) b ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    symbolic_pair_mgu (next_id s) new initial a b symbolic_out ->
    unify [(a, b)] s (Some actual) ->
    (exists beta_symbolic, scoped_instance beta_symbolic /\
      symbolic_satisfies symbolic_out beta_symbolic /\
      SI.symbolic_factor (next_id s)
        (normal_substitution (store actual) Sout) symbolic_out beta_symbolic) /\
    (exists beta_actual, scoped_instance beta_actual /\
      symbolic_satisfies (normal_substitution (store actual) Sout) beta_actual /\
      SI.symbolic_factor (next_id s)
        symbolic_out (normal_substitution (store actual) Sout) beta_actual).
Proof.
  intros a b s actual Sin Sout initial new symbolic_out SW AW A B Initial Same
    Symbolic Unify.
  pose proof (symbolic_pair_mgu_actual a b s actual Sin Sout SW AW A B Unify)
    as Actual.
  assert (Normal : symbolic_canonical_shape (next_id s)
    (normal_substitution (store s) Sin)).
  { destruct SW as [Fresh [_ Scoped]].
    apply symbolic_canonical_shape_from_store; assumption. }
  assert (Pointwise : forall x,
    normal_substitution (store s) Sin x = initial x).
  { intro x. symmetry.
    eapply symbolic_canonical_same_pointwise; eauto. }
  pose proof (symbolic_pair_mgu_initial_pointwise _ _ _ _ _ _ _ Pointwise Actual)
    as ActualSameInput.
  eapply symbolic_pair_mgu_bifactor; eauto.
Qed.

(** Посткомпозиция модели store произвольной подстановкой остаётся моделью:
    одновременная подстановка применяется ровно один раз. *)
Lemma symbolic_store_model_postcompose :
  forall st rho beta,
    store_model rho st ->
    store_model (fun x => instance beta (rho x)) st.
Proof.
  intros st rho beta Model x t Lookup.
  rewrite <- instance_compose.
  now rewrite <- (Model x t Lookup).
Qed.

(** Если фактический ответ запроса представляет символическую оценку
    [symbolic_answer] на границе подготовленного запроса, то остаток этого
    представления и остаток пользовательской цели можно скомпоновать.
    Получается один scoped остаток, моделирующий фактический store и
    факторизующий цель через каноническую оценку фактического ответа на
    всех старых идентификаторах и уровнях.

    Ни равенство символического и фактического ответа, ни ограниченность
    образов решений здесь не предполагаются. Доказательство ничего не
    утверждает об устойчивости вычисления производной или matcher. *)
Theorem symbolic_rule_query_residual_compose :
  forall old prepared actual target symbolic_answer beta
    (Sactual : store_normalizes (store actual)),
    old <= next_id prepared ->
    represents_below (next_id prepared) symbolic_answer actual ->
    scoped_instance beta ->
    SI.symbolic_factor old target symbolic_answer beta ->
    exists residual,
      scoped_instance residual /\ store_model residual (store actual) /\
      SI.symbolic_factor old target
        (normal_substitution (store actual) Sactual) residual /\
      same_below old target residual.
Proof.
  intros old prepared actual target symbolic_answer beta Sactual Bound Rep
    BetaScope TargetFactor.
  destruct (SC.rule_query_answer_single_factor old prepared actual
    symbolic_answer Sactual Bound Rep) as [rho [RhoScope [RhoModel Factor]]].
  exists (fun x => instance beta (rho x)).
  assert (Scope : scoped_instance (fun x => instance beta (rho x))).
  { intros x. apply instance_scoped; [exact BetaScope|apply RhoScope]. }
  assert (Model : store_model (fun x => instance beta (rho x)) (store actual)).
  { now apply symbolic_store_model_postcompose. }
  assert (ActualFactor : SI.symbolic_factor old target
    (normal_substitution (store actual) Sactual) (fun x => instance beta (rho x))).
  { intros x X. rewrite <- instance_compose.
    rewrite (Factor x X). now apply TargetFactor. }
  split; [exact Scope|]. split; [exact Model|]. split; [exact ActualFactor|].
  eapply SC.rule_query_factor_same_below; eauto.
Qed.

(** Основные фактические компоненты ветви [GRule] после применения
    индукционной гипотезы к запросу. Начальный matcher совпадает буквально;
    фактический ответ может иметь другую нормальную подстановку, но один
    scoped остаток одновременно моделирует его store и факторизует целевую
    оценку на всей старой границе. Фактическая производная записана через
    собственную каноническую оценку ответа, а не отождествляется с
    производной по [symbolic_answer].

    Оставшийся шаг полной индукции — перенос вывода продолжения между этими
    двумя конкретными производными с учётом поддержек и matcher; он не
    включён в данную теорему как предпосылка или как вывод. *)
Theorem symbolic_rule_actual_components :
  forall B level s (Sin : store_normalizes (store s)) (env : environment B)
    (ctx : RF.context) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    initial vs a' d' matching actual
    (Sactual : store_normalizes (store actual)) symbolic_answer target beta,
    RS.state_wf s ->
    symbolic_canonical_shape (next_id s) initial ->
    same_below (next_id s) initial (normal_substitution (store s) Sin) ->
    SC.symbolic_prepare (next_id s) level initial env q n a d =
      Some (vs, a', d', matching) ->
    represents_below (next_id (snd (RP.allocate_fresh level n s)))
      symbolic_answer actual ->
    scoped_instance beta ->
    SI.symbolic_factor (next_id s) target symbolic_answer beta ->
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', matching, snd (RP.allocate_fresh level n s)) /\
    SG.symbolic_derived (normal_substitution (store actual) Sactual)
      (fun x => StoreImpl.lookup x matching) env q a' d' vs ctx =
      RD.derive_ctx actual Sactual env q a' d' vs matching ctx /\
    exists residual,
      scoped_instance residual /\ store_model residual (store actual) /\
      SI.symbolic_factor (next_id s) target
        (normal_substitution (store actual) Sactual) residual /\
      same_below (next_id s) target residual.
Proof.
  intros B level s Sin env ctx q n a d initial vs a' d' matching actual Sactual
    symbolic_answer target beta SW Canon Same Prep Rep Scope Factor.
  split.
  - eapply symbolic_rule_initial_prepare_actual; eauto.
  - split.
    + apply SG.symbolic_derived_derive_ctx.
    + eapply symbolic_rule_query_residual_compose; [|exact Rep|exact Scope|exact Factor].
      rewrite RP.allocate_fresh_next. lia.
Qed.

(** Идемпотентная оценка действует идемпотентно на всём runtime-терме,
    включая произвольную вложенность пар и все уровни переменных. *)
Lemma symbolic_idempotent_instance :
  forall alpha,
    (forall x, instance alpha (alpha x) = alpha x) ->
    forall t, instance alpha (instance alpha t) = instance alpha t.
Proof.
  intros alpha Idem t.
  induction t as [x|x|x|c|a IHa b IHb]; simpl; try reflexivity.
  - apply Idem.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Поточечное поглощение оценки распространяется на любой runtime-терм. *)
Lemma symbolic_satisfies_instance :
  forall alpha beta, symbolic_satisfies alpha beta ->
    forall t, instance beta (instance alpha t) = instance beta t.
Proof.
  intros alpha beta Abs t.
  induction t as [x|x|x|c|a IHa b IHb]; simpl; try reflexivity.
  - apply Abs.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Уточнение оценок транзитивно на всех именах и уровнях: если [beta]
    поглощает [alpha], а [gamma] поглощает [beta], то [gamma] поглощает
    [alpha]. Не требуется равенство функций и ограничение образов. *)
Lemma symbolic_satisfies_trans :
  forall alpha beta gamma,
    symbolic_satisfies alpha beta -> symbolic_satisfies beta gamma ->
    symbolic_satisfies alpha gamma.
Proof.
  intros alpha beta gamma AB BC x.
  transitivity (instance gamma (instance beta (alpha x))).
  - symmetry. now apply symbolic_satisfies_instance.
  - rewrite AB. apply BC.
Qed.

(** Каждый шаг scoped MGU уточняет входную оценку на всей области, а не
    только на старой границе. *)
Lemma symbolic_pair_mgu_satisfies_initial :
  forall old new alpha a b out,
    symbolic_pair_mgu old new alpha a b out -> symbolic_satisfies alpha out.
Proof. intros old new alpha a b out [_ [_ [Abs _]]]. exact Abs. Qed.

(** Фактический MGU удовлетворяет frame-свойству для любого конечного
    списка уже выделенных имён, отсутствующих во входном store и в обеих
    сторонах уравнения: выходной store по-прежнему не содержит этих имён,
    и его каноническая оценка каждое из них фиксирует.

    В отличие от глобального требования неподвижности всех имён вне
    синтаксиса уравнения, список явно должен быть ниже входной границы,
    а store — свободен от него также внутри значений. Это свойство
    доказуемо из фактического алгоритма и не изменяет декларативное
    определение [symbolic_pair_mgu]. *)
Theorem symbolic_actual_pair_mgu_allocated_frame :
  forall vs a b s actual (Sin : store_normalizes (store s))
    (Sout : store_normalizes (store actual)),
    RS.state_wf s -> RS.state_wf actual ->
    ids_below (next_id s) a -> ids_below (next_id s) b ->
    RuleSearchFreshness.vs_below vs (next_id s) ->
    RuleSearchFreshness.rt_absent vs a ->
    RuleSearchFreshness.rt_absent vs b ->
    RuleSearchFreshness.store_absent vs (store s) ->
    unify [(a, b)] s (Some actual) ->
    symbolic_pair_mgu (next_id s) (next_id actual)
      (normal_substitution (store s) Sin) a b
      (normal_substitution (store actual) Sout) /\
    RuleSearchFreshness.store_absent vs (store actual) /\
    forall v, In v vs ->
      normal_substitution (store actual) Sout v = LVar v.
Proof.
  intros vs a b s actual Sin Sout SW AW A B Below FreshA FreshB Store U.
  assert (Absent : RuleSearchFreshness.store_absent vs (store actual)).
  { eapply RuleSearchFreshness.unify_preserves_absent;
      [exact U|exact Below| |exact Store].
    constructor; [simpl; auto|constructor]. }
  split.
  - eapply symbolic_pair_mgu_actual; eauto.
  - split; [exact Absent|]. intros v V.
    eapply normal_substitution_free.
    + intro x. apply normal_substitution_correct.
    + exact (proj1 Absent v V).
Qed.

(** Существование конкретного локального MGU из одной scoped-модели
    уравнения и исходного store. Это выбор для одного шага унификации,
    а не гипотеза об ответе запроса или успешности поиска [GRule].
    Сертифицированное завершение унификации даёт [Some] либо [None];
    второй случай исключается предъявленной моделью. Frame охраняет
    конечный список имён, отсутствующих во входном store и уравнении.

    Результат также даёт один scoped остаток для предъявленной цели на
    всей старой границе. Исходный store здесь явно присутствует как
    вспомогательное представление канонической оценки: это ещё не
    store-free выбор для произвольной символической оценки и не теорема
    [pure -> plus]. *)
Theorem symbolic_select_actual_local_mgu :
  forall vs a b s (Sin : store_normalizes (store s)) target,
    RS.state_wf s ->
    ids_below (next_id s) a -> ids_below (next_id s) b ->
    RuleSearchFreshness.vs_below vs (next_id s) ->
    RuleSearchFreshness.rt_absent vs a ->
    RuleSearchFreshness.rt_absent vs b ->
    RuleSearchFreshness.store_absent vs (store s) ->
    scoped_instance target -> store_model target (store s) ->
    instance target a = instance target b ->
    exists actual (Sout : store_normalizes (store actual)) residual,
      RS.state_wf actual /\
      unify [(a, b)] s (Some actual) /\
      symbolic_pair_mgu (next_id s) (next_id actual)
        (normal_substitution (store s) Sin) a b
        (normal_substitution (store actual) Sout) /\
      RuleSearchFreshness.store_absent vs (store actual) /\
      (forall v, In v vs ->
        normal_substitution (store actual) Sout v = LVar v) /\
      scoped_instance residual /\
      symbolic_satisfies (normal_substitution (store actual) Sout) residual /\
      SI.symbolic_factor (next_id s) target
        (normal_substitution (store actual) Sout) residual.
Proof.
  intros vs a b s Sin target SW A B Below FreshA FreshB Store Scope Model Eq.
  assert (EB : equations_below (next_id s) [(a, b)]).
  { constructor; [simpl; auto|constructor]. }
  assert (EM : equations_model target [(a, b)]).
  { constructor; [exact Eq|constructor]. }
  destruct (unify_terminates [(a, b)] s (proj1 SW) Sin EB) as [[actual|] U].
  2:{ exfalso. eapply (unify_none_excludes_scoped_solution
      [(a, b)] s target U (proj1 SW) EB Model Scope). exact EM. }
  destruct (unify_preserves_store_normalization [(a, b)] s actual U
    (proj1 SW) EB Sin) as [FreshOut [_ [Sout _]]].
  assert (ScopedOut : scoped_store (store actual)).
  { exact (unify_preserves_scoped_store [(a, b)] s actual U
      (proj1 SW) EB (proj2 (proj2 SW))). }
  assert (AW : RS.state_wf actual).
  { split; [exact FreshOut|]. split; [exact Sout|exact ScopedOut]. }
  destruct (symbolic_actual_pair_mgu_allocated_frame vs a b s actual Sin Sout
    SW AW A B Below FreshA FreshB Store U) as [MGU [Absent Fixed]].
  destruct MGU as [N [Canon [Abs [Equations Principal]]]].
  assert (TargetAbs :
    symbolic_satisfies (normal_substitution (store s) Sin) target).
  { intro x. apply SC.model_absorbs_normal_substitution. exact Model. }
  destruct (Principal target Scope TargetAbs Eq)
    as [residual [ResidualScope [ResidualAbs Factor]]].
  exists actual, Sout, residual.
  split; [exact AW|]. split; [exact U|]. split.
  - split; [exact N|]. split; [exact Canon|]. split; [exact Abs|].
    split; [exact Equations|exact Principal].
  - split; [exact Absent|]. split; [exact Fixed|].
    split; [exact ResidualScope|]. split; assumption.
Qed.

(** Кандидат чисто символической локальной спецификации для *данного*
    конечного защитного набора. Она сохраняет прежнюю спецификацию MGU и
    требует поточечной неподвижности защищённых имён; сами определения
    [symbolic_uniform_plus], [symbolic_back_plus] и matching не меняются.

    Эта спецификация намеренно не объявляется достаточной для полного
    [GRule]: ещё нужно доказать сохранение и выбор защитных наборов во
    вложенных запросах и построение локального вывода из чистого вывода. *)
Definition symbolic_framed_pair_mgu old new
    (initial : variable -> runtime_term) a b (protected : list variable)
    (out : variable -> runtime_term) : Prop :=
  symbolic_pair_mgu old new initial a b out /\
  forall v, In v protected -> out v = LVar v.

(** Конкретный выбранный выше MGU удовлетворяет предлагаемой store-free
    спецификации, сохраняя также модель фактического выходного store и
    единый остаток предъявленной цели. *)
Corollary symbolic_framed_mgu_select_from_store :
  forall vs a b s (Sin : store_normalizes (store s)) target,
    RS.state_wf s ->
    ids_below (next_id s) a -> ids_below (next_id s) b ->
    RuleSearchFreshness.vs_below vs (next_id s) ->
    RuleSearchFreshness.rt_absent vs a ->
    RuleSearchFreshness.rt_absent vs b ->
    RuleSearchFreshness.store_absent vs (store s) ->
    scoped_instance target -> store_model target (store s) ->
    instance target a = instance target b ->
    exists actual (Sout : store_normalizes (store actual)) residual,
      RS.state_wf actual /\
      symbolic_framed_pair_mgu (next_id s) (next_id actual)
        (normal_substitution (store s) Sin) a b vs
        (normal_substitution (store actual) Sout) /\
      RuleSearchFreshness.store_absent vs (store actual) /\
      scoped_instance residual /\
      symbolic_satisfies (normal_substitution (store actual) Sout) residual /\
      SI.symbolic_factor (next_id s) target
        (normal_substitution (store actual) Sout) residual.
Proof.
  intros vs a b s Sin target SW A B Below FA FB Store Scope Model Eq.
  destruct (symbolic_select_actual_local_mgu vs a b s Sin target SW A B Below
    FA FB Store Scope Model Eq)
    as [actual [Sout [residual [AW [U [MGU [Absent [Fixed
      [ResidualScope [ResidualAbs Factor]]]]]]]]]].
  exists actual, Sout, residual. split; [exact AW|].
  split; [split; assumption|].
  split; [exact Absent|]. split; [exact ResidualScope|].
  split; assumption.
Qed.

(** Для рефлексивного уравнения локальный MGU существует непосредственно
    для любой канонической оценки, включая бесконечно меняющиеся уровни:
    достаточно выбрать саму оценку, если она фиксирует охраняемые имена.
    Это не решает выбор MGU для произвольной пары уравнений. *)
Lemma symbolic_reflexive_framed_mgu_direct :
  forall old alpha t protected,
    symbolic_canonical_shape old alpha ->
    (forall v, In v protected -> alpha v = LVar v) ->
    symbolic_framed_pair_mgu old old alpha t t protected alpha.
Proof.
  intros old alpha t protected Canon Frame. split.
  - now apply symbolic_pair_mgu_reflexive.
  - exact Frame.
Qed.

(** Если результат [gamma] уже нормален относительно [alpha] на всех
    образах [alpha], а сама [gamma] идемпотентна, композиция
    [gamma ∘ alpha] тоже идемпотентна. Это условие относится к живым
    образам, а не требует, чтобы [alpha] фиксировала каждое имя мира.

    Лемма явно отделяет остающееся обязательство алгоритма унификации:
    необходимо показать эту нормальность для его конкретного результата. *)
Lemma symbolic_compose_idempotent_if_alpha_stable :
  forall alpha gamma,
    (forall x, instance gamma (gamma x) = gamma x) ->
    (forall x, instance alpha (instance gamma (alpha x)) =
      instance gamma (alpha x)) ->
    forall x,
      instance (fun y => instance gamma (alpha y))
        (instance gamma (alpha x)) = instance gamma (alpha x).
Proof.
  intros alpha gamma GammaIdem Stable x.
  rewrite <- instance_compose, Stable.
  apply symbolic_idempotent_instance. exact GammaIdem.
Qed.

(** Алгебра главности для предлагаемого store-free выбора. Пусть [gamma]
    является MGU уже оценённых [alpha]-термов, а композиция
    [gamma ∘ alpha] отдельно доказана канонической. Тогда эта композиция —
    MGU исходного уравнения относительно *полной* входной оценки [alpha],
    включая все уровни всех старых идентификаторов.

    Ни конечность поддержки [alpha], ни равенство функций, ни ограничение
    образов целевой оценки не предполагаются. Каноничность композиции
    вынесена явно: одна каноничность её компонентов пока не доказывает
    необходимую совместимость диапазонов. *)
Theorem symbolic_evaluated_mgu_compose :
  forall old new alpha gamma a b,
    symbolic_canonical_shape old alpha ->
    symbolic_pair_mgu old new symbolic_identity
      (instance alpha a) (instance alpha b) gamma ->
    symbolic_canonical_shape new (fun x => instance gamma (alpha x)) ->
    symbolic_pair_mgu old new alpha a b
      (fun x => instance gamma (alpha x)).
Proof.
  intros old new alpha gamma a b CanonAlpha MGU CanonComp.
  destruct CanonAlpha as [AlphaScope [AlphaBelow [AlphaFresh AlphaIdem]]].
  destruct MGU as [Bound [GammaCanon [GammaInitial [Solved Principal]]]].
  unfold symbolic_pair_mgu. split; [exact Bound|].
  split; [exact CanonComp|]. split.
  - intros x. rewrite <- instance_compose, AlphaIdem. reflexivity.
  - split.
    + rewrite <- !instance_compose. exact Solved.
    + intros target Scope TargetAlpha Equation.
      assert (Evaluated :
        instance target (instance alpha a) =
        instance target (instance alpha b)).
      { rewrite !(symbolic_satisfies_instance alpha target TargetAlpha).
        exact Equation. }
      assert (IdentityTarget : symbolic_satisfies symbolic_identity target).
      { intros x. reflexivity. }
      destruct (Principal target Scope IdentityTarget Evaluated)
        as [beta [BetaScope [BetaGamma Factor]]].
      assert (Same : same_below old beta target).
      { intros x X. rewrite <- (Factor x X). symmetry. apply BetaGamma. }
      assert (BetaAlpha : symbolic_satisfies alpha beta).
      { intros x.
        destruct (Nat.lt_ge_cases (fst x) old) as [X|X].
        - rewrite (instance_same_below old beta target (alpha x)
            (AlphaBelow x X) Same).
          rewrite TargetAlpha. symmetry. apply Same. exact X.
        - rewrite AlphaFresh by exact X. reflexivity. }
      exists beta. split; [exact BetaScope|]. split.
      * intros x.
        rewrite (symbolic_satisfies_instance gamma beta BetaGamma).
        apply BetaAlpha.
      * intros x X.
        rewrite (symbolic_satisfies_instance gamma beta BetaGamma).
        rewrite BetaAlpha. apply Same. exact X.
Qed.
