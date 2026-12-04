From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge Rule.Search.RuleSearchBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Search.Invariants.RuleSearchInvariantsSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.Invariants.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations Utils.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

Require Export Rule.Derived.RuleDerivedTelescope.

(** * Корректность фактических свидетелей и остаточных подстановок

    Здесь объединяются границы фактического [prepare], ответа запроса и
    продолжения. Ограниченная остаточная подстановка назначает закрытым
    логическим переменным выбранные свидетели, а остальным допустимым —
    нормальные формы конечного хранилища. Это параллельная замена, не
    композиция со свидетелями поверх всех образов. Сравнения по принадлежности
    спискам имён не отождествляют сами списки. *)

(** ** Допустимость свидетелей фактической подготовки *)

(** Нормализация конечным корректным хранилищем сохраняет допустимость
    произвольного терма ниже границы, покрывающей счётчик [out]. Это
    относится и к образам сопоставления, и к неразрешённым переменным.
    Корректность состояния переносит ограничение хранилища на [bound];
    свойства нормальной формы дают ограничения имён и области действия. *)
Lemma final_normal_instance_proof_term :
  forall out (Sout : store_normalizes (store out)) bound level t,
    RuleSearch.state_wf out -> next_id out <= bound ->
    runtime_term_wf bound level t ->
    runtime_term_wf bound level
      (subst_logical (normal_substitution (store out) Sout) t).
Proof.
  intros out Sout bound level t [Fresh [Norm Scoped]] Bound [Ids Scope].
  assert (SB : store_below bound (store out)).
  { unfold fresh_state, store_below in Fresh.
    unfold store_below. intros x u L.
    destruct (Fresh x u L) as [X U]. split; [lia|].
    eapply ids_below_mono; [exact Bound|exact U]. }
  pose proof (normal_form_correct (store out) Sout t) as N.
  rewrite (instance_normal_substitution (store out)
    (normal_substitution (store out) Sout)
    (normal_substitution_correct (store out) Sout) t
    (normal_form (store out) Sout t) N).
  split.
  - eapply normal_ids_below; eauto.
  - eapply normal_preserves_scope; eauto.
Qed.

(** После нормализации допустимого образа окончательного хранилища
    допускается произвольная ограниченная подстановка свидетелей. Сначала
    применяется предыдущая лемма, затем сохранение допустимости подстановкой. *)
Lemma final_normal_witness_proof_term :
  forall out (Sout : store_normalizes (store out)) bound level tau t,
    RuleSearch.state_wf out -> next_id out <= bound ->
    substitution_wf bound level tau -> runtime_term_wf bound level t ->
    runtime_term_wf bound level
      (subst_logical tau (subst_logical (normal_substitution (store out) Sout) t)).
Proof.
  intros out Sout bound level tau t OW Bound TW T.
  apply instance_proof_term; [|exact TW].
  eapply final_normal_instance_proof_term; eauto.
Qed.


(** Допустимость композиции «образ [sigma], нормализация [out], затем
    подстановка свидетелей». Эта лемма не утверждает, что её результат
    совпадает со свидетелем открытого закрытого имени: при связывании этого
    имени в [out] такое совпадение вообще может нарушаться. При разборе
    поиска в [sigma] используются соответственно корректность образа или
    допустимость выбранной логической переменной. *)
Lemma prepared_law_binders_witness_wf :
  forall vs sigma out (Sout : store_normalizes (store out)) bound level tau,
    RuleSearch.state_wf out -> next_id out <= bound ->
    RuleSearchInvariantsSupport.match_store_wf bound level sigma ->
    substitution_wf bound level tau ->
    (forall v, In v vs -> runtime_term_wf bound level (LVar v)) ->
    forall i, i < length vs ->
      runtime_term_wf bound level
        (subst_logical tau
          (subst_logical (normal_substitution (store out) Sout)
            (match StoreImpl.lookup (nth i vs (0, 0)) sigma with
             | Some u => u
             | None => LVar (nth i vs (0, 0))
             end))).
Proof.
  intros vs sigma out Sout bound level tau OW Bound SW TW VW i I.
  apply final_normal_witness_proof_term; auto.
  destruct (StoreImpl.lookup (nth i vs (0, 0)) sigma) as [u|] eqn:L.
  - eapply SW. exact L.
  - apply VW. apply nth_In. exact I.
Qed.


(** Фактический успешный [prepare] в корректной входной секвенции даёт
    корректность всех образов [sigma] на любой большей границе и уровне.
    Допустимость выделенных имён в эту лемму не подмешивается: она зависит
    также от границы состояния после выделения и последующего ответа.
    Утверждение следует из инварианта подготовки и монотонности границ. *)
Lemma actual_prepare_match_store_wf :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) s
    (Sin : store_normalizes (store s)) vs a' d' sigma prepared bound lev,
    RuleSearch.prepare_wf ctx env level q n a d k s ->
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', sigma, prepared) ->
    next_id s <= bound -> level <= lev ->
    RuleSearchInvariantsSupport.match_store_wf bound lev sigma.
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared bound lev
    WF Prep Bound Level.
  destruct WF as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW _].
  eapply RuleSearchInvariantsSupport.match_store_wf_mono;
    [exact Bound|exact Level|].
  eapply RuleSearchInvariantsSupport.prepare_match_store_wf_of_wf; eauto.
Qed.


(** Любое имя, выделенное фактической подготовкой, допустимо на границе
    конечного ответа запроса и на любом большем уровне. Граница берётся
    из сильного инварианта достижимой трассы и шага ответа, а уровень —
    из конкретного [prepare]. Достижимость ответа даёт оценку идентификатора,
    а спецификация подготовки фиксирует уровень выделенной переменной. *)
Lemma actual_prepare_answer_fresh_proof_term :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) s
    (Sin : store_normalizes (store s)) vs a' d' sigma prepared mid bound lev,
    RuleSearch.prepare_wf ctx env level q n a d k s ->
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', sigma, prepared) ->
    RuleReductionSyntacticTrace.emits (RuleSearch.RLeaf ctx env level q prepared) mid ->
    next_id mid <= bound -> level <= lev ->
    forall v, In v vs -> runtime_term_wf bound lev (LVar v).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid bound lev
    WF Prep Emits Bound Level v V.
  destruct WF as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW _].
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits)
    as [u [next [Reach Step]]].
  pose proof (RuleSearchFreshness.prepare_query_leaf_fresh B level s
    Sin env ctx q n a d k vs a' d' sigma prepared Prep
     (proj1 SW) QW EW CW) as Leaf.
   pose proof (RuleSearchFreshnessProof.tree_fresh_strong_reaches vs
     (RuleSearch.RLeaf ctx env level q prepared) u Leaf Reach) as Reached.
  pose proof (RuleSearchFreshnessProof.step_answer_below vs u
    (RuleSearch.RAnswer mid) next Step
    (RuleSearchFreshnessProof.strong_state_below vs u Reached)) as Below.
  pose proof (RuleSearchFreshness.prepare_vs_level B level s Sin env q n a d
    vs a' d' sigma prepared Prep v V) as VL.
  specialize (Below v V).
  unfold runtime_term_wf, ids_below. simpl.
  split; [intros j [E|[]]; subst; lia|lia].
Qed.


(** При реальной подготовке и ответе композиция, проверяемая предыдущей
    леммой, допустима на общей границе. Это только проверка корректности
    терма, а не отождествление с фактическим значением binder после
    раскрытия [close_many]. Длина списка выделенных имён равна [n]; остальные
    предпосылки предыдущей леммы дают два факта о фактической подготовке. *)
Theorem actual_prepare_answer_law_witness_wf :
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) s
    (Sin : store_normalizes (store s)) vs a' d' sigma prepared mid out
    (Sout : store_normalizes (store out)) bound lev tau,
    RuleSearch.prepare_wf ctx env level q n a d k s ->
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', sigma, prepared) ->
    RuleReductionSyntacticTrace.emits (RuleSearch.RLeaf ctx env level q prepared) mid ->
    RuleSearch.state_wf out ->
    next_id s <= bound -> next_id mid <= bound -> next_id out <= bound ->
    level <= lev -> substitution_wf bound lev tau ->
    forall i, i < n ->
      runtime_term_wf bound lev
        (subst_logical tau
          (subst_logical (normal_substitution (store out) Sout)
            (match StoreImpl.lookup (nth i vs (0, 0)) sigma with
             | Some u => u
             | None => LVar (nth i vs (0, 0))
             end))).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid out Sout
    bound lev tau WF Prep Emits OW Bs Bm Bo Level TW i I.
  destruct (RP.prepare_spec B level s Sin env q n a d vs a' d' sigma prepared
    Prep) as [Len _].
  eapply prepared_law_binders_witness_wf; eauto.
  - eapply actual_prepare_match_store_wf; eauto.
  - eapply actual_prepare_answer_fresh_proof_term; eauto.
  - lia.
Qed.












(** ** Ограниченное продолжение параллельной подстановки *)

(** Одновременная подстановка раскрытия допустима на допустимом терме:
    закрытые имена заменяются выбранными свидетелями непосредственно,
    остальные — нормальными формами [out]. Это не композиция [tau ∘ rho].
    Образы и свидетели не требуют взаимной свежести. Индукция по runtime-терму
    разбирает логическую переменную по принадлежности списку закрытия. *)
Lemma parallel_final_witness_instance_wf :
  forall out (Sout : store_normalizes (store out)) bound level xs ws t,
    RuleSearch.state_wf out -> next_id out <= bound ->
    Forall (runtime_term_wf bound level) ws -> runtime_term_wf bound level t ->
    runtime_term_wf bound level
      (subst_logical
        (fun x => if in_dec variable_eq_dec x xs
                  then quantified_witness_assignment xs ws x
                  else normal_substitution (store out) Sout x) t).
Proof.
  intros out Sout bound level xs ws t OW Bound WW.
  induction t as [x|x|b|c|a IHa b IHb]; intro T.
  - simpl. destruct (in_dec variable_eq_dec x xs).
    + apply quantified_witness_assignment_wf. exact WW.
    + change (runtime_term_wf bound level
        (subst_logical (normal_substitution (store out) Sout) (LVar x))).
      eapply final_normal_instance_proof_term; eauto.
  - exact T.
  - destruct b.
  - exact T.
  - destruct T as [Ids Scope].
    apply ids_below_pair in Ids as [IA IB].
    simpl in Scope. destruct Scope as [SA SB].
    specialize (IHa (conj IA SA)). specialize (IHb (conj IB SB)).
    cbn [subst_logical].
    split.
    + apply ids_below_pair. split; [exact (proj1 IHa)|exact (proj1 IHb)].
    + split; [exact (proj2 IHa)|exact (proj2 IHb)].
Qed.


(** Глобально допустимое продолжение параллельной подстановки: закрытые
    имена получают фактические свидетели, допустимые остальные имена —
    нормальную форму [out], вне границы используется константа. Проверка
    границы не влияет на корректные исходные термы. Приоритет принадлежности
    [xs] важен: свидетель выбирается даже для имени за пределами границы. *)
Definition bounded_parallel_residual (bound level : nat)
    (xs : list variable) (ws : list runtime_term) (out : state)
    (Sout : store_normalizes (store out)) (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x xs then quantified_witness_assignment xs ws x
  else if (Nat.ltb (fst x) bound && Nat.leb (snd x) level)%bool
       then normal_substitution (store out) Sout x
       else Cst 0.

(** Остаточная подстановка допустима на всех именах, включая имена за
    пределами текущей границы. Разбор условий выбирает допустимый свидетель,
    нормальную форму допустимой переменной либо константу. *)
Lemma bounded_parallel_residual_wf :
  forall out (Sout : store_normalizes (store out)) bound level xs ws,
    RuleSearch.state_wf out -> next_id out <= bound ->
    Forall (runtime_term_wf bound level) ws ->
    substitution_wf bound level
      (bounded_parallel_residual bound level xs ws out Sout).
Proof.
  intros out Sout bound level xs ws OW Bound WW x.
  unfold bounded_parallel_residual.
  destruct (in_dec variable_eq_dec x xs).
  - apply quantified_witness_assignment_wf. exact WW.
  - destruct (Nat.ltb (fst x) bound && Nat.leb (snd x) level)%bool eqn:E.
    + apply Bool.andb_true_iff in E as [Id Lev].
      apply Nat.ltb_lt in Id. apply Nat.leb_le in Lev.
      change (runtime_term_wf bound level
        (subst_logical (normal_substitution (store out) Sout) (LVar x))).
      eapply final_normal_instance_proof_term; eauto.
      unfold runtime_term_wf, ids_below. simpl.
      split; [intros i [<-|[]]; exact Id|exact Lev].
    + unfold runtime_term_wf, ids_below. simpl.
      split; [intros i []|exact I].
Qed.

(** На любом допустимом runtime-терме ограниченное продолжение совпадает
    с буквальной параллельной подстановкой раскрытия. В частности,
    выбранный свидетель не нормализуется и не подставляется повторно.
    Индукция по терму показывает, что проверка границ успешна для каждой
    встречающейся логической переменной вне списка закрытия. *)
Lemma bounded_parallel_residual_instance :
  forall out (Sout : store_normalizes (store out)) bound level xs ws t,
    runtime_term_wf bound level t ->
    subst_logical (bounded_parallel_residual bound level xs ws out Sout) t =
    subst_logical
      (fun x => if in_dec variable_eq_dec x xs
                then quantified_witness_assignment xs ws x
                else normal_substitution (store out) Sout x) t.
Proof.
  intros out Sout bound level xs ws t.
  induction t as [x|x|z|c|a IHa b IHb]; intros [Ids Scope]; simpl in *.
  - unfold bounded_parallel_residual.
    destruct (in_dec variable_eq_dec x xs); [reflexivity|].
    assert (Id : fst x < bound) by (apply Ids; left; reflexivity).
    rewrite (proj2 (Nat.ltb_lt _ _) Id), (proj2 (Nat.leb_le _ _) Scope).
    reflexivity.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - apply ids_below_pair in Ids as [IA IB].
    destruct Scope as [SA SB].
    now rewrite (IHa (conj IA SA)), (IHb (conj IB SB)).
Qed.

(** На корректных формулах ограниченное продолжение совпадает с буквальной
    параллельной подстановкой. Утверждение взаимное и проходит под всеми
    связками и кванторами чистого перевода. Сначала индукцией по терму
    устанавливается равенство образов, затем применяется взаимная индукция
    по целям и программным формулам. *)
Lemma bounded_parallel_residual_formulas :
  (forall B (g : goal B) out (Sout : store_normalizes (store out))
    bound level xs ws,
    goal_wf bound level g ->
    solution_goal (bounded_parallel_residual bound level xs ws out Sout) g =
    solution_goal
      (fun x => if in_dec variable_eq_dec x xs
                then quantified_witness_assignment xs ws x
                else normal_substitution (store out) Sout x) g) /\
  (forall B (d : clause B) out (Sout : store_normalizes (store out))
    bound level xs ws,
    clause_wf bound level d ->
    solution_clause (bounded_parallel_residual bound level xs ws out Sout) d =
    solution_clause
      (fun x => if in_dec variable_eq_dec x xs
                then quantified_witness_assignment xs ws x
                else normal_substitution (store out) Sout x) d).
Proof.
  assert (T : forall B (t : term B) out
    (Sout : store_normalizes (store out)) bound level xs ws,
    formula_term_wf bound level t ->
    solution_term (bounded_parallel_residual bound level xs ws out Sout) t =
    solution_term
      (fun x => if in_dec variable_eq_dec x xs
                then quantified_witness_assignment xs ws x
                else normal_substitution (store out) Sout x) t).
  { intros B t. induction t as [x|x|b|c|a IHa b IHb];
      intros out Sout bound level xs ws W; simpl in *; try reflexivity.
    - destruct W as [Id Lev]. unfold bounded_parallel_residual.
      destruct (in_dec variable_eq_dec x xs); [reflexivity|].
      now rewrite (proj2 (Nat.ltb_lt _ _) Id), (proj2 (Nat.leb_le _ _) Lev).
    - destruct W as [Wa Wb]. now rewrite IHa, IHb.
  }
  apply formula_mutual_ind; intros; simpl in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto.
Qed.


(** Любой имеющийся uniform-вывод запроса на [mid] можно инстанцировать
    корректной остаточной подстановкой: имена закрытия заменяются
    свидетелями до нормализации остальных имён конечным [out]. Контекст
    пока также инстанцирован; его отождествление с конечным контекстом
    требует отдельного уже установленного рассуждения по спискам имён.

    Само наличие вывода запроса на [mid] эта структурная лемма не
    постулирует: в совместной индукции оно должно быть получено из
    индукционного предположения о меньшей фактической субтрассе.
    Доказательство применяет теорему подстановки к данному выводу и
    установленную выше глобальную допустимость остаточной подстановки. *)
Theorem uniform_bounded_parallel_residual :
  forall bound level D B (e : environment B) (g : goal B)
    xs ws out (Sout : store_normalizes (store out)),
    RuleSearch.state_wf out -> next_id out <= bound ->
    Forall (runtime_term_wf bound level) ws ->
    uniform bound level D B e g ->
    uniform bound level
      (solution_context (bounded_parallel_residual bound level xs ws out Sout) D)
      B
      (solution_environment
        (bounded_parallel_residual bound level xs ws out Sout) e)
      (solution_goal
        (bounded_parallel_residual bound level xs ws out Sout) g).
Proof.
  intros bound level D B e g xs ws out Sout OW Bound WW U.
  eapply uniform_substitute; [exact U|].
  eapply bounded_parallel_residual_wf; eauto.
Qed.


(** ** Повышение границы вывода и согласие на поддержке *)

(** Корректная секвенция и её uniform-вывод допускают одновременное
    повышение границы и уровня. Свежие eigen-переменные вывода сдвигаются,
    а исходные формулы и окружения остаются неподвижными благодаря их
    корректности. Это следует из леммы о сдвиге и неподвижности старых имён. *)
Lemma uniform_raise_wf :
  forall n m l k D B (e : environment B) (g : goal B),
    n <= m -> l <= k ->
    context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
    uniform n l D B e g -> uniform m k D B e g.
Proof.
  intros n m l k D B e g N L CW EW GW U.
  pose proof (proj1 uniform_shift_mutual n l D B e g U
    n m l k 0 D e) as H.
  simpl in H. rewrite !Nat.add_0_r in H.
  specialize (H eq_refl eq_refl N L CW EW GW).
  assert (CW' : context_wf m k D).
  { eapply context_wf_mono; eauto. }
  specialize (H CW').
  assert (Rel : rename_context_rel (rename_shift_variable n m l k) D D).
  { intros c Ic. exists c. split; [exact Ic|].
    apply rename_shift_old_closure.
    apply Forall_forall with (x := c) in CW; assumption. }
  assert (EnvRel : rename_env_rel (rename_shift_variable n m l k) e e).
  { intros b. symmetry. apply rename_shift_old_runtime. apply EW. }
  specialize (H Rel EnvRel).
  rewrite (proj1 rename_shift_old_formulas B g n m l k GW) in H.
  exact H.
Qed.


(** Подстановки, совпадающие на списке логических имён формулы,
    дают одинаковые результаты. Требование не распространяется на имена,
    попавшие в образы подстановки: повторного прохода по ним нет. Индукция
    по термам и взаимная индукция по формулам разбивают списки имён по
    соответствующим подформулам. *)
Lemma solution_formulas_support_agree :
  (forall B (g : goal B) rho sigma,
    (forall x, In x (goal_logical_support g) -> rho x = sigma x) ->
    solution_goal rho g = solution_goal sigma g) /\
  (forall B (d : clause B) rho sigma,
    (forall x, In x (clause_logical_support d) -> rho x = sigma x) ->
    solution_clause rho d = solution_clause sigma d).
Proof.
  assert (T : forall B (t : term B) rho sigma,
    (forall x, In x (term_logical_support t) -> rho x = sigma x) ->
    solution_term rho t = solution_term sigma t).
  { intros B t. induction t as [x|x|b|c|a IHa b IHb];
      intros rho sigma Agree; simpl in *; try reflexivity.
    - now rewrite Agree by (left; reflexivity).
    - f_equal; [apply IHa|apply IHb]; intros x X;
        apply Agree; apply in_or_app; auto.
  }
  apply formula_mutual_ind; intros; simpl in *; try reflexivity.
  - f_equal. apply T. exact H.
  - f_equal; apply T; intros x X; apply H; apply in_or_app; auto.
  - f_equal; [apply H|apply H0]; intros x X;
      apply H1; apply in_or_app; auto.
  - f_equal; [apply H|apply H0]; intros x X;
      apply H1; apply in_or_app; auto.
  - f_equal. apply H. exact H0.
  - f_equal. apply H. exact H0.
  - f_equal; [apply H|apply H0]; intros x X;
      apply H1; apply in_or_app; auto.
  - f_equal. apply T. exact H.
  - f_equal.
    + apply H. intros x X. apply H0. apply in_or_app. auto.
    + apply T. intros x X. apply H0. apply in_or_app. auto.
  - f_equal. apply H. exact H0.
  - f_equal; [apply H|apply H0]; intros x X;
      apply H1; apply in_or_app; auto.
Qed.


(** Поточечное согласие на списке логических имён runtime-терма достаточно
    для равенства его экземпляров; образы не просматриваются повторно.
    Доказательство проводится индукцией по структуре терма. *)
Lemma instance_logical_support_agree :
  forall (t : runtime_term) rho sigma,
    (forall x, In x (term_logical_support t) -> rho x = sigma x) ->
    subst_logical rho t = subst_logical sigma t.
Proof.
  intros t. induction t as [x|x|b|c|a IHa b IHb];
    intros rho sigma Agree; simpl in *; try reflexivity.
  - apply Agree. left. reflexivity.
  - f_equal; [apply IHa|apply IHb]; intros x X;
      apply Agree; apply in_or_app; auto.
Qed.


(** ** Инстанцирование чистой цели и открытие телескопа *)

(** Если [inst_pure e g = Some G], инстанцирование сохраняет и отражает
    uniform-вывод при тех же [n], [l] и [D]. Эта успешность — явная
    предпосылка леммы: [inst_pure] частичен, а [prepare] сопоставляет полный
    синтаксис и сам по себе её не гарантирует. Связанные переменные
    сравниваются через вычисленные runtime-термы, без равенства окружений.
    Индукция рассматривает только конструкции, для которых [inst_pure]
    может завершиться успешно; атом и равенство обрабатываются наблюдениями
    над выводом. *)
Lemma inst_pure_uniform_iff :
  forall B (g : goal B) n l D (e : environment B) G,
    RuleReductionSyntacticMatching.inst_pure e g = Some G ->
    (uniform n l D B e g <->
     uniform n l D Empty_set closed_environment G).
Proof.
  intros B g. induction g as
    [B p t|B a b|B|B|B a IHa b IHb|B a IHa b IHb|
     B a IHa|B a IHa|B c a IHa];
    intros n l D e G Inst; simpl in Inst; try discriminate.
  - injection Inst as <-. split; intro U.
    + destruct (uniform_atomic_back n l D B e (GAtom p t) U)
        as [c [I Back]].
      eapply U_atom; [exact I|]. now rewrite RP.instantiate_closed_env.
    + destruct (uniform_atomic_back n l D Empty_set closed_environment
        (GAtom p (apply_bound_env e t)) U) as [c [I Back]].
      eapply U_atom; [exact I|].
      now rewrite RP.instantiate_closed_env in Back.
  - injection Inst as <-. split; intro U; apply U_eq.
    + pose proof (uniform_equality_observation n l D B e (GEq a b) U) as E.
      now rewrite !RP.instantiate_closed_env.
    + pose proof (uniform_equality_observation n l D Empty_set closed_environment
        (GEq (apply_bound_env e a) (apply_bound_env e b)) U) as E.
      simpl in E.
      now rewrite !RP.instantiate_closed_env in E.
  - injection Inst as <-. split; intro U; constructor.
  - injection Inst as <-. split; intro U;
      exfalso; exact (uniform_not_false _ _ _ _ _ _ U).
  - destruct (RuleReductionSyntacticMatching.inst_pure e a) as [ga|] eqn:A;
      [|discriminate].
    destruct (RuleReductionSyntacticMatching.inst_pure e b) as [gb|] eqn:C;
      [|discriminate].
    injection Inst as <-. split; intro U.
    + destruct (uniform_and_observation n l D B e (GAnd a b) U) as [Ua Ub].
      apply U_and; [apply (proj1 (IHa n l D e ga A))|
        apply (proj1 (IHb n l D e gb C))]; assumption.
    + destruct (uniform_and_observation n l D Empty_set closed_environment
        (GAnd ga gb) U) as [Ua Ub].
      apply U_and; [apply (proj2 (IHa n l D e ga A))|
        apply (proj2 (IHb n l D e gb C))]; assumption.
  - destruct (RuleReductionSyntacticMatching.inst_pure e a) as [ga|] eqn:A;
      [|discriminate].
    destruct (RuleReductionSyntacticMatching.inst_pure e b) as [gb|] eqn:C;
      [|discriminate].
    injection Inst as <-. split; intro U.
    + destruct (uniform_or_observation n l D B e (GOr a b) U) as [Ua|Ub].
      * apply U_or_l. apply (proj1 (IHa n l D e ga A)). exact Ua.
      * apply U_or_r. apply (proj1 (IHb n l D e gb C)). exact Ub.
    + destruct (uniform_or_observation n l D Empty_set closed_environment
        (GOr ga gb) U) as [Ua|Ub].
      * apply U_or_l. apply (proj2 (IHa n l D e ga A)). exact Ua.
      * apply U_or_r. apply (proj2 (IHb n l D e gb C)). exact Ub.
Qed.


(** Успешное инстанцирование [inst_pure] согласовано с применением
    произвольной runtime-подстановки к формуле и её окружению. Это
    равенство сохраняет порядок вычисления образов и не требует свежести.
    Индукция по цели использует согласование инстанцирования термов с
    подстановкой; отвергаемые конструкции исключаются успешностью. *)
Lemma inst_pure_solution :
  forall B (g : goal B) (e : environment B) G rho,
    RuleReductionSyntacticMatching.inst_pure e g = Some G ->
    RuleReductionSyntacticMatching.inst_pure (solution_environment rho e)
      (solution_goal rho g) = Some (solution_goal rho G).
Proof.
  intros B g. induction g as
    [B p t|B a b|B|B|B a IHa b IHb|B a IHa b IHb|
     B a IHa|B a IHa|B c a IHa];
    intros e G rho Inst; simpl in Inst; try discriminate.
  - injection Inst as <-. simpl.
    rewrite apply_bound_env_solution_term.
    rewrite Terms.solution_term_runtime. reflexivity.
  - injection Inst as <-. simpl.
    rewrite !apply_bound_env_solution_term.
    rewrite !Terms.solution_term_runtime. reflexivity.
  - injection Inst as <-. reflexivity.
  - injection Inst as <-. reflexivity.
  - destruct (RuleReductionSyntacticMatching.inst_pure e a) as [ga|] eqn:A;
      [|discriminate].
    destruct (RuleReductionSyntacticMatching.inst_pure e b) as [gb|] eqn:C;
      [|discriminate].
    injection Inst as <-. simpl.
    now rewrite (IHa e ga rho A), (IHb e gb rho C).
  - destruct (RuleReductionSyntacticMatching.inst_pure e a) as [ga|] eqn:A;
      [|discriminate].
    destruct (RuleReductionSyntacticMatching.inst_pure e b) as [gb|] eqn:C;
      [|discriminate].
    injection Inst as <-. simpl.
    now rewrite (IHa e ga rho A), (IHb e gb rho C).
Qed.


(** Успешное инстанцирование корректной цели в корректном окружении даёт
    корректную закрытую цель. Эта проверка используется для сравнения
    ограниченного остаточного продолжения с буквальной подстановкой.
    Индукция по цели использует корректность инстанцирования термов в
    окружении; не поддерживаемые [inst_pure] случаи невозможны. *)
Lemma inst_pure_goal_wf :
  forall B (g : goal B) (e : environment B) G bound level,
    RuleReductionSyntacticMatching.inst_pure e g = Some G ->
    environment_wf bound level e -> goal_wf bound level g ->
    goal_wf bound level G.
Proof.
  intros B g. induction g as
    [B p t|B a b|B|B|B a IHa b IHb|B a IHa b IHb|
     B a IHa|B a IHa|B c a IHa];
    intros e G bound level Inst EW GW; simpl in Inst; try discriminate.
  - injection Inst as <-. simpl.
    apply herbrand_runtime_formula_wf.
    eapply instantiate_wf; eauto.
  - injection Inst as <-. simpl in *. destruct GW as [A B0]. split.
    + apply herbrand_runtime_formula_wf.
      exact (instantiate_wf a e bound level (apply_bound_env e a) A EW eq_refl).
    + apply herbrand_runtime_formula_wf.
      exact (instantiate_wf b e bound level (apply_bound_env e b) B0 EW eq_refl).
  - injection Inst as <-. exact I.
  - injection Inst as <-. exact I.
  - destruct (RuleReductionSyntacticMatching.inst_pure e a) as [ga|] eqn:A;
      [|discriminate].
    destruct (RuleReductionSyntacticMatching.inst_pure e b) as [gb|] eqn:C;
      [|discriminate].
    injection Inst as <-. simpl in *. destruct GW as [Wa Wb].
    split; [eapply IHa|eapply IHb]; eauto.
  - destruct (RuleReductionSyntacticMatching.inst_pure e a) as [ga|] eqn:A;
      [|discriminate].
    destruct (RuleReductionSyntacticMatching.inst_pure e b) as [gb|] eqn:C;
      [|discriminate].
    injection Inst as <-. simpl in *. destruct GW as [Wa Wb].
    split; [eapply IHa|eapply IHb]; eauto.
Qed.


(** Результат [inst_pure] зависит только от значений связанных переменных,
    встречающихся в цели. Отвергаемые конструкции остаются в утверждении:
    для них обе стороны вычисляются в [None]. Индукция по цели сводит
    атомарные случаи к согласию окружений на списке имён терма. *)
Lemma inst_pure_binder_support :
  forall B (g : goal B) (e e' : environment B),
    (forall b, In b (goal_binder_support g) -> e b = e' b) ->
    RuleReductionSyntacticMatching.inst_pure e g =
    RuleReductionSyntacticMatching.inst_pure e' g.
Proof.
  intros B g. induction g as
    [B p t|B a b|B|B|B a IHa b IHb|B a IHa b IHb|
     B a IHa|B a IHa|B c a IHa]; intros e e' Agree; simpl in *;
    try reflexivity.
  - now rewrite (instantiate_binder_support_agree B t e e' Agree).
  - rewrite (instantiate_binder_support_agree B a e e'),
      (instantiate_binder_support_agree B b e e'); auto;
      intros x X; apply Agree; apply in_or_app; auto.
  - rewrite (IHa e e'), (IHb e e'); auto;
      intros x X; apply Agree; apply in_or_app; auto.
  - rewrite (IHa e e'), (IHb e e'); auto;
      intros x X; apply Agree; apply in_or_app; auto.
Qed.

(** Инстанцирование открытой цели равно инстанцированию исходной цели
    окружением, читающим частичное отображение и вставленный свидетель.
    Индукция по цели использует соответствующее равенство для термов. *)
Lemma inst_pure_open :
  forall B (g : goal B) (C : Type) (pm : B -> option C) w
    (e : environment C),
    RuleReductionSyntacticMatching.inst_pure e (pure_open_goal pm w g) =
    RuleReductionSyntacticMatching.inst_pure
      (RuleReductionSyntacticBridge.env_of_pmap pm w e) g.
Proof.
  intros B g. induction g as
    [B p t|B a b|B|B|B a IHa b IHb|B a IHa b IHb|
     B a IHa|B a IHa|B c a IHa]; intros C pm w e; simpl; try reflexivity.
  - now rewrite RuleReductionSyntacticBridge.apply_bound_env_open_term.
  - now rewrite !RuleReductionSyntacticBridge.apply_bound_env_open_term.
  - now rewrite IHa, IHb.
  - now rewrite IHa, IHb.
Qed.


(** Раскрытие телескопа посылки и чтение той же посылки в окружении
    исходных binders дают одинаковый результат [inst_pure]. Значения
    сопоставляются только на списке связанных имён формулы; порядок свидетелей совпадает
    с фактическими [hd]/[tl] в [open_telescope_goal]. Индукция по длине
    телескопа применяет лемму об одном открытии и поточечно сравнивает
    окружения на списке используемых связанных имён. *)
Lemma inst_pure_law_telescope :
  forall n B (g : RF.goal (RF.binders n B)) (e : environment B) dflt ts,
    RuleReductionSyntacticMatching.inst_pure e
      (RT.translate_goal
        (RuleInstantiation.open_telescope_goal dflt ts n g)) =
    RuleReductionSyntacticMatching.inst_pure
      (law_binders_environment n (fun i => nth i ts dflt) e)
      (RT.translate_goal g).
Proof.
  induction n as [|n IH]; intros B g e dflt ts.
  - reflexivity.
  - cbn [RuleInstantiation.open_telescope_goal RuleInstantiation.open_layers].
    rewrite IH.
    unfold RuleInstantiation.open_goal.
    rewrite (proj1 pure_open_translate).
    rewrite inst_pure_open.
    apply inst_pure_binder_support.
    intros [b|] _; cbn [RuleReductionSyntacticBridge.env_of_pmap
      law_binders_environment extend_environment].
    + apply law_binders_environment_pointwise. intros i I.
      destruct ts as [|v ts]; [destruct i|]; reflexivity.
    + destruct ts; reflexivity.
Qed.


(** В успешном [prepare] обе открытые формулы получены раскрытием ровно
    выделенного списка [vs]; значения по умолчанию не заменяют реальные
    имена. После раскрытия определения [prepare] успешные ветви вычисления
    и равенство результата непосредственно определяют обе формулы. *)
Lemma prepare_opened_telescope_exact :
  forall B level (s : state) (S : store_normalizes (store s))
    (e : environment B) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' sigma prepared,
    RP.prepare level s S e q n a d = Some (vs, a', d', sigma, prepared) ->
    a' = RuleInstantiation.open_telescope_goal (Cst 0)
      (map (fun v => LVar v) vs) n a /\
    d' = RuleInstantiation.open_telescope_clause (Cst 0)
      (map (fun v => LVar v) vs) n d.
Proof.
  intros B level s S e q n a d vs a' d' sigma prepared P.
  unfold RP.prepare in P.
  destruct (RP.allocate_fresh level n s) as [vs0 s0] eqn:A.
  destruct (RP.match_closed_goals (store s) S e vs0
    (RuleInstantiation.open_telescope_goal (Cst 0)
      (map (fun v => LVar v) vs0) n a) q) as [sig|] eqn:M;
    [|discriminate].
  injection P as Ev Ea Ed Es Ep. subst. auto.
Qed.


(** ** Поддержка логических и связанных имён при открытии *)

(** Открытие связанных имён не удаляет логические имена исходной
    формулы даже после произвольной подстановки. Вставляемый runtime-терм
    может добавить новые имена; никаких условий свежести не требуется.
    Индукция по термам и взаимная индукция по формулам доказывают лишь
    включение по принадлежности, а не равенство списков имён. *)
Lemma pure_open_solution_support :
  (forall B (g : goal B), forall (C : Type) (pm : B -> option C) w rho x,
    In x (goal_logical_support (solution_goal rho g)) ->
    In x (goal_logical_support (solution_goal rho (pure_open_goal pm w g)))) /\
  (forall B (d : clause B), forall (C : Type) (pm : B -> option C) w rho x,
    In x (clause_logical_support (solution_clause rho d)) ->
    In x (clause_logical_support (solution_clause rho (pure_open_clause pm w d)))).
Proof.
  assert (T : forall B (t : term B) (C : Type) (pm : B -> option C) w rho x,
    In x (term_logical_support (solution_term rho t)) ->
    In x (term_logical_support
      (solution_term rho (RuleInstantiation.rename_open_term pm w t)))).
  { intros B t. induction t as [y|y|b|c|a IHa b IHb];
      intros C pm w rho x I; simpl in *; try contradiction; try exact I.
    - now rewrite !Terms.lift_runtime_logical_support in *.
    - apply in_app_or in I as [I|I]; apply in_or_app.
      + left. eapply IHa; eauto.
      + right. eapply IHb; eauto.
  }
  apply formula_mutual_ind; intros; simpl in *; try contradiction.
  - eapply T; eauto.
  - apply in_app_or in H as [H|H]; apply in_or_app;
      [left|right]; eapply T; eauto.
  - apply in_app_or in H1 as [X|X]; apply in_or_app;
      [left; eapply H|right; eapply H0]; eauto.
  - apply in_app_or in H1 as [X|X]; apply in_or_app;
      [left; eapply H|right; eapply H0]; eauto.
  - eapply H; eauto.
  - eapply H; eauto.
  - apply in_app_or in H1 as [X|X]; apply in_or_app;
      [left; eapply H|right; eapply H0]; eauto.
  - eapply T; eauto.
  - apply in_app_or in H0 as [X|X]; apply in_or_app;
      [left; eapply H|right; eapply T]; eauto.
  - eapply H; eauto.
  - apply in_app_or in H1 as [X|X]; apply in_or_app;
      [left; eapply H|right; eapply H0]; eauto.
Qed.


(** Открытие сохраняет все связанные имена, для которых отображение даёт
    [Some]. Под внутренними кванторами имена поднимаются через [Some],
    поэтому захвата и потери внешних связанных имён нет. Взаимная индукция
    использует описание списка внешних связанных имён под квантором. *)
Lemma pure_open_binder_support :
  (forall B (g : goal B), forall (C : Type) (pm : B -> option C) w b c,
    In b (goal_binder_support g) -> pm b = Some c ->
    In c (goal_binder_support (pure_open_goal pm w g))) /\
  (forall B (d : clause B), forall (C : Type) (pm : B -> option C) w b c,
    In b (clause_binder_support d) -> pm b = Some c ->
    In c (clause_binder_support (pure_open_clause pm w d))).
Proof.
  assert (T : forall B (t : term B) (C : Type) (pm : B -> option C) w b c,
    In b (term_binder_support t) -> pm b = Some c ->
    In c (term_binder_support (RuleInstantiation.rename_open_term pm w t))).
  { intros B t. induction t as [y|y|z|k|a IHa b IHb];
      intros C pm w v c I E; simpl in *; try contradiction.
    - destruct I as [<-|[]]. now rewrite E; simpl; auto.
    - apply in_app_or in I as [I|I]; apply in_or_app.
      + left. eapply IHa; eauto.
      + right. eapply IHb; eauto.
  }
  apply formula_mutual_ind; intros; simpl in *; try contradiction.
  - eapply T; eauto.
  - apply in_app_or in H as [I|I]; apply in_or_app;
      [left|right]; eapply T; eauto.
  - apply in_app_or in H1 as [I|I]; apply in_or_app;
      [left; eapply H|right; eapply H0]; eauto.
  - apply in_app_or in H1 as [I|I]; apply in_or_app;
      [left; eapply H|right; eapply H0]; eauto.
  - apply outer_binder_support_iff in H0.
    apply outer_binder_support_iff.
    eapply H; [exact H0|]. simpl. now rewrite H1.
  - apply outer_binder_support_iff in H0.
    apply outer_binder_support_iff.
    eapply H; [exact H0|]. simpl. now rewrite H1.
  - apply in_app_or in H1 as [I|I]; apply in_or_app;
      [left; eapply H|right; eapply H0]; eauto.
  - eapply T; eauto.
  - apply in_app_or in H0 as [I|I]; apply in_or_app;
      [left; eapply H|right; eapply T]; eauto.
  - apply outer_binder_support_iff in H0.
    apply outer_binder_support_iff.
    eapply H; [exact H0|]. simpl. now rewrite H1.
  - apply in_app_or in H1 as [I|I]; apply in_or_app;
      [left; eapply H|right; eapply H0]; eauto.
Qed.


(** Раскрытие всего исходного телескопа не удаляет нормализованную
    логические имена посылки или заключения. Утверждение включает
    произвольные вложенные [GRule] благодаря полному [pure_open_translate].
    Индукция по длине телескопа повторяет включение для одного открытия. *)
Lemma telescope_solution_support :
  forall n,
  (forall B (g : RF.goal (RF.binders n B)) dflt ts rho x,
    In x (goal_logical_support (solution_goal rho (RT.translate_goal g))) ->
    In x (goal_logical_support
      (solution_goal rho (RT.translate_goal
        (RuleInstantiation.open_telescope_goal dflt ts n g))))) /\
  (forall B (d : RF.clause (RF.binders n B)) dflt ts rho x,
    In x (clause_logical_support (solution_clause rho (RT.translate_clause d))) ->
    In x (clause_logical_support
      (solution_clause rho (RT.translate_clause
        (RuleInstantiation.open_telescope_clause dflt ts n d))))).
Proof.
  induction n as [|n [IHg IHd]]; split; intros.
  - exact H.
  - exact H.
  - cbn [RuleInstantiation.open_telescope_goal RuleInstantiation.open_layers].
    apply IHg. unfold RuleInstantiation.open_goal.
    rewrite (proj1 pure_open_translate).
    eapply (proj1 pure_open_solution_support); eauto.
  - cbn [RuleInstantiation.open_telescope_clause
      RuleInstantiation.open_layers].
    apply IHd. unfold RuleInstantiation.open_clause.
    rewrite (proj2 pure_open_translate).
    eapply (proj2 pure_open_solution_support); eauto.
Qed.


(** Если внешнее связанное имя исходного закона используется под его
    телескопом, оно остаётся в списке имён раскрытой посылки или заключения.
    Имена собственных связанных переменных при этом не смешиваются с внешними.
    Индукция по длине телескопа применяет сохранение имён при одном открытии. *)
Lemma telescope_binder_support :
  forall n,
  (forall B (g : RF.goal (RF.binders n B)) dflt ts b,
    In (RuleReductionSyntacticBridge.tele_some n b)
      (goal_binder_support (RT.translate_goal g)) ->
    In b (goal_binder_support (RT.translate_goal
      (RuleInstantiation.open_telescope_goal dflt ts n g)))) /\
  (forall B (d : RF.clause (RF.binders n B)) dflt ts b,
    In (RuleReductionSyntacticBridge.tele_some n b)
      (clause_binder_support (RT.translate_clause d)) ->
    In b (clause_binder_support (RT.translate_clause
      (RuleInstantiation.open_telescope_clause dflt ts n d)))).
Proof.
  induction n as [|n [IHg IHd]]; split; intros.
  - exact H.
  - exact H.
  - cbn [RuleInstantiation.open_telescope_goal RuleInstantiation.open_layers].
    apply IHg. unfold RuleInstantiation.open_goal.
    rewrite (proj1 pure_open_translate).
    eapply (proj1 pure_open_binder_support); [exact H|reflexivity].
  - cbn [RuleInstantiation.open_telescope_clause
      RuleInstantiation.open_layers].
    apply IHd. unfold RuleInstantiation.open_clause.
    rewrite (proj2 pure_open_translate).
    eapply (proj2 pure_open_binder_support); [exact H|reflexivity].
Qed.
