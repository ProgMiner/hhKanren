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
Require Import Pure.Uniform.PureUniformObservations.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

Require Export Rule.Derived.RuleDerivedCut.

(** * Инстанцирование обобщаемых переменных

    [uniform_substitute] требует, чтобы образы всех переменных были
    корректны, в том числе переменных за границей секвенции. Тождественная
    подстановка этому условию не удовлетворяет. Поэтому ниже строится
    ограниченное продолжение заданного семейства образов: на выбранных именах
    используются заданные свидетели, на остальных допустимых именах —
    тождество, а на недопустимых — константа [Cst 0]. Корректность
    свидетелей требуется только на выбранном списке; значения вне него
    определяются самим продолжением. *)

(** Ограниченное продолжение семейства образов на список имён: вне списка
    допустимая логическая переменная сохраняется, а недопустимая заменяется
    константой. *)
Definition generalization_substitution (n l : nat) (xs : list variable)
    (f : variable -> runtime_term) (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x xs then f x
  else if (Nat.ltb (fst x) n && Nat.leb (snd x) l)%bool
       then LVar x else Cst 0.

(** На выбранных именах продолжение возвращает заданные образы. *)
Lemma generalization_substitution_selected : forall n l xs f x,
  In x xs -> generalization_substitution n l xs f x = f x.
Proof.
  intros n l xs f x X. unfold generalization_substitution.
  destruct (in_dec variable_eq_dec x xs); [reflexivity|contradiction].
Qed.

(** Остальные допустимые логические переменные продолжаются тождественно:
    предположение [proof_term] обеспечивает обе проверки границ. *)
Lemma generalization_substitution_other : forall n l xs f x,
  ~ In x xs -> proof_term n l (LVar x) ->
  generalization_substitution n l xs f x = LVar x.
Proof.
  intros n l xs f x N W. unfold generalization_substitution.
  destruct (in_dec variable_eq_dec x xs); [contradiction|].
  destruct W as [A B]. unfold ids_below in A. simpl in A, B.
  assert (A' : fst x < n) by (apply A; left; reflexivity).
  rewrite (proj2 (Nat.ltb_lt _ _) A'), (proj2 (Nat.leb_le _ _) B).
  reflexivity.
Qed.

(** Если заданные свидетели допустимы, то допустимо всё продолжение,
    включая значения на переменных вне исходной границы. Разбор проверки
    принадлежности и числовых границ даёт три случая определения. *)
Lemma generalization_substitution_wf : forall n l xs f,
  (forall x, In x xs -> proof_term n l (f x)) ->
  substitution_wf n l (generalization_substitution n l xs f).
Proof.
  intros n l xs f W x. unfold generalization_substitution.
  destruct (in_dec variable_eq_dec x xs) as [I|I]; [apply W; exact I|].
  destruct (Nat.ltb (fst x) n && Nat.leb (snd x) l)%bool eqn:E.
  - apply Bool.andb_true_iff in E as [A B].
    apply Nat.ltb_lt in A. apply Nat.leb_le in B.
    unfold runtime_wf, proof_term, ids_below. simpl.
    split; [intros i [<-|[]]; exact A|exact B].
  - unfold runtime_wf, proof_term, ids_below. simpl.
    split; [intros i []|constructor].
Qed.

(** Корректный терм, список логических имён которого не пересекается с
    выбранным списком, не изменяется. Связанные переменные подстановка не
    затрагивает; для составного терма применяется индукция по его строению. *)
Lemma generalization_substitution_term_fixed :
  forall n l xs f B (t : term B),
    formula_term_wf n l t ->
    (forall x, In x (term_logical_support t) -> ~ In x xs) ->
    solution_term (generalization_substitution n l xs f) t = t.
Proof.
  intros n l xs f B t; induction t as [x|x|b|c|a IH b IHb];
    intros W Free; simpl in *; try reflexivity.
  - rewrite generalization_substitution_other.
    + reflexivity.
    + apply Free. left. reflexivity.
    + unfold runtime_wf, proof_term, ids_below. simpl.
      destruct W as [A D]. split; [intros i [<-|[]]; exact A|exact D].
  - destruct W as [Wa Wb]. rewrite IH, IHb; auto;
      intros x Hx; apply Free; apply in_or_app; auto.
Qed.

(** То же для всех чистых целей и программных формул, включая результаты
    перевода вложенных [GRule]. Взаимная индукция использует корректность
    формулы и непересечение списка её логических имён с выбранным списком;
    ограничений на форму чистой формулы не требуется. *)
Lemma generalization_substitution_formulas_fixed :
  (forall B (g : goal B), forall n l xs f,
    goal_wf n l g ->
    (forall x, In x (goal_logical_support g) -> ~ In x xs) ->
    solution_goal (generalization_substitution n l xs f) g = g) /\
  (forall B (d : clause B), forall n l xs f,
    clause_wf n l d ->
    (forall x, In x (clause_logical_support d) -> ~ In x xs) ->
    solution_clause (generalization_substitution n l xs f) d = d).
Proof.
  apply formula_mutual_ind; intros; simpl in *; try reflexivity.
  - f_equal. eapply generalization_substitution_term_fixed; eauto.
  - destruct H as [Wa Wb]. f_equal;
      eapply generalization_substitution_term_fixed; eauto;
      intros x X; apply H0; apply in_or_app; auto.
  - destruct H1 as [Wa Wb]. f_equal; [apply H|apply H0]; eauto;
      intros x X; apply H2; apply in_or_app; auto.
  - destruct H1 as [Wa Wb]. f_equal; [apply H|apply H0]; eauto;
      intros x X; apply H2; apply in_or_app; auto.
  - f_equal. apply H; auto.
  - f_equal. apply H; auto.
  - destruct H1 as [Wd Wa]. f_equal; [apply H|apply H0]; eauto;
      intros x X; apply H2; apply in_or_app; auto.
  - f_equal. eapply generalization_substitution_term_fixed; eauto.
  - destruct H0 as [Wg Wt]. f_equal.
    + apply H; eauto. intros x X. apply H1. apply in_or_app; auto.
    + apply generalization_substitution_term_fixed; auto.
      intros x X. apply H1. apply in_or_app; auto.
  - f_equal. apply H; auto.
  - destruct H1 as [Wa Wb]. f_equal; [apply H|apply H0]; eauto;
      intros x X; apply H2; apply in_or_app; auto.
Qed.

(** Корректный runtime-терм, список логических имён которого не пересекается
    с выбранным списком, также остаётся неизменным. Утверждение для
    [instance] получается из соответствующего равенства для [solution_term]. *)
Lemma generalization_substitution_runtime_fixed :
  forall n l xs f (t : runtime_term),
    runtime_wf n l t ->
    (forall x, In x (term_logical_support t) -> ~ In x xs) ->
    instance (generalization_substitution n l xs f) t = t.
Proof.
  intros n l xs f t W Free.
  assert (E : solution_term (generalization_substitution n l xs f) t = t).
  { apply generalization_substitution_term_fixed.
    - apply herbrand_runtime_formula_wf. exact W.
    - exact Free. }
  pose proof (instantiate_solution_term Empty_set closed_environment
    (generalization_substitution n l xs f) t) as A.
  rewrite instantiate_runtime in A.
  rewrite E, instantiate_runtime in A. symmetry. exact A.
Qed.

(** Замыкания совпадают по формуле и по значениям только тех связанных
    имён, которые встречаются в этой формуле. *)
Inductive supported_closure_rel : closure -> closure -> Prop :=
| supported_closure_rel_intro :
    forall B (c : clause B) (e e' : environment B),
      (forall b, In b (clause_binder_support c) -> e b = e' b) ->
      supported_closure_rel
        {| closure_binders := B; closure_clause := c; closure_env := e |}
        {| closure_binders := B; closure_clause := c; closure_env := e' |}.

(** Каждый элемент каждого контекста представлен в другом контексте
    замыканием с той же формулой и согласованным окружением на её именах.
    Порядок и кратность элементов при этом не сравниваются. *)
Definition supported_context_rel (d d' : context) : Prop :=
  (forall c, In c d -> exists c', In c' d' /\ supported_closure_rel c c') /\
  (forall c', In c' d' -> exists c, In c d /\ supported_closure_rel c c').

(** Раскрытие терма зависит лишь от значений встречающихся связанных имён:
    совпадения окружений вне списка связанных имён терма не требуется. *)
Lemma instantiate_binder_support_agree :
  forall B (t : term B) (e e' : environment B),
    (forall b, In b (term_binder_support t) -> e b = e' b) ->
    instantiate e t = instantiate e' t.
Proof.
  intros B t; induction t; simpl; intros e e' A; try reflexivity.
  - apply A. left; reflexivity.
  - f_equal; [apply IHt1|apply IHt2]; intros x H;
      apply A; apply in_or_app; auto.
Qed.

(** Совместный перенос прямого и обратного вывода по спискам имён. Полная
    корректность обоих окружений сохраняется отдельно: её проверяет
    [U_forall], даже если некоторые их значения не встречаются в формуле.
    В [U_implies] локальные замыкания сопоставляются по списку связанных имён
    программной формулы; под квантором у этих имён снимается внешний [Some].
    Индукция ведётся по ограниченным по высоте выводам, а заключение
    выражено обычными отношениями равномерного вывода. *)
Lemma uniform_supported_transport_bounded :
  (forall h n l d B (e : environment B) g,
    bounded_uniform h n l d B e g ->
    context_wf n l d -> environment_wf n l e -> goal_wf n l g ->
    forall d' (e' : environment B),
      supported_context_rel d d' -> context_wf n l d' ->
      environment_wf n l e' ->
      (forall b, In b (goal_binder_support g) -> e b = e' b) ->
      uniform n l d' B e' g) /\
  (forall h n l d B (e : environment B) c p t,
    bounded_uniform_back h n l d B e c p t ->
    context_wf n l d -> environment_wf n l e -> clause_wf n l c ->
    forall d' (e' : environment B),
      supported_context_rel d d' -> context_wf n l d' ->
      environment_wf n l e' ->
      (forall b, In b (clause_binder_support c) -> e b = e' b) ->
      uniform_back n l d' B e' c p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - apply U_true.
  - apply U_eq.
    rewrite <- (instantiate_binder_support_agree B a e e').
    2: { intros x X. apply H5. simpl. apply in_or_app. auto. }
    rewrite <- (instantiate_binder_support_agree B b e e').
    + assumption.
    + intros x X. apply H5. simpl. apply in_or_app. auto.
  - apply U_and; [eapply H|eapply H0]; eauto; simpl in *; try tauto;
      intros x X; apply H7; apply in_or_app; auto.
  - apply U_or_l. eapply H; eauto; simpl in *; try tauto;
      intros x X; apply H6; apply in_or_app; auto.
  - apply U_or_r. eapply H; eauto; simpl in *; try tauto;
      intros x X; apply H6; apply in_or_app; auto.
  - eapply U_exists; [exact p|]. eapply H; eauto.
    + intros [x|]; simpl; [apply H1|exact p].
    + intros [x|]; simpl; [apply H5|exact p].
    + intros [x|] X; simpl.
      * apply H6. simpl. apply outer_binder_support_some. exact X.
      * reflexivity.
  - apply U_forall; [exact H4|exact H5|exact H2|]. eapply H; eauto.
    + eapply (context_wf_mono d n (S n) l (S l)); eauto; lia.
    + intros [x|]; simpl.
      * exact (runtime_wf_mono (e x) n (S n) l (S l)
          (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) (H1 x)).
      * unfold runtime_wf, proof_term, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + simpl in H2. exact ((proj1 formulas_wf_mono) _ g n (S n) l (S l)
        (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) H2).
    + eapply (context_wf_mono d' n (S n) l (S l)); eauto; lia.
    + intros [x|]; simpl.
      * exact (runtime_wf_mono (e' x) n (S n) l (S l)
          (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) (H5 x)).
      * unfold runtime_wf, proof_term, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + intros [x|] X; simpl.
      * apply H6. simpl. apply outer_binder_support_some. exact X.
      * reflexivity.
  - apply U_implies. eapply H; eauto.
    + constructor; [split; [exact H1|simpl in H2; tauto]|exact H0].
    + simpl in H2. tauto.
    + destruct H3 as [F R]. split; intros q [E|I].
      * subst q. eexists. split; [left; reflexivity|].
        constructor. intros x X. apply H6. simpl.
        apply in_or_app. left. exact X.
      * destruct (F q I) as [q' [J Rel]].
        exists q'. split; [right; exact J|exact Rel].
      * subst q. eexists. split; [left; reflexivity|].
        constructor. intros x X. apply H6. simpl.
        apply in_or_app. left. exact X.
      * destruct (R q I) as [q' [J Rel]].
        exists q'. split; [right; exact J|exact Rel].
    + constructor; [split; [exact H5|simpl in H2; tauto]|exact H4].
    + intros x X. apply H6. simpl. apply in_or_app. right. exact X.
  - pose proof (proj1 H3 c i) as [c' [Ic Rel]].
    assert (Wc : closure_wf n l c)
      by (apply Forall_forall with (x := c) in H0; assumption).
    assert (Wc' : closure_wf n l c')
      by (apply Forall_forall with (x := c') in H4; assumption).
    destruct Rel.
    eapply U_atom with
      (c := {| closure_binders := B0; closure_clause := c;
               closure_env := e'0 |}); [exact Ic|].
    rewrite <- (instantiate_binder_support_agree B t e e'); [|exact H6].
    eapply H; eauto; apply Wc || apply Wc'.
  - apply UB_fact. rewrite <- (instantiate_binder_support_agree B head e e');
      eauto.
  - apply UB_rule.
    + rewrite <- (instantiate_binder_support_agree B head e e'); eauto.
      intros x X. apply H6. simpl. apply in_or_app. right. exact X.
    + eapply H; eauto; simpl in *; try tauto.
      intros x X. apply H6. simpl. apply in_or_app. left. exact X.
  - apply UB_and_l. eapply H; eauto; simpl in *; try tauto;
      intros x X; apply H6; apply in_or_app; auto.
  - apply UB_and_r. eapply H; eauto; simpl in *; try tauto;
      intros x X; apply H6; apply in_or_app; auto.
  - eapply UB_forall; [exact p0|]. eapply H; eauto.
    + intros [x|]; simpl; [apply H1|exact p0].
    + intros [x|]; simpl; [apply H5|exact p0].
    + intros [x|] X; simpl.
      * apply H6. simpl. apply outer_binder_support_some. exact X.
      * reflexivity.
Qed.

(** Решённый и исходный контексты связаны отношением выше, если выбранные
    логические переменные отсутствуют в каждой программной формуле и в
    значениях её окружения для встречающихся связанных имён. Корректность контекста
    позволяет применить неподвижность формул и runtime-термов. *)
Lemma generalization_substitution_context_rel : forall n l xs f d,
  context_wf n l d ->
  (forall c, In c d ->
    (forall x, In x (clause_logical_support (closure_clause c)) ->
      ~ In x xs) /\
    (forall b, In b (clause_binder_support (closure_clause c)) ->
      forall x, In x (term_logical_support (closure_env c b)) ->
      ~ In x xs)) ->
  supported_context_rel
    (solution_context (generalization_substitution n l xs f) d) d.
Proof.
  intros n l xs f d CW Free.
  assert (R : forall c, In c d ->
      supported_closure_rel
        (solution_closure (generalization_substitution n l xs f) c) c).
  { intros [B c e] InC. specialize (Free _ InC) as [Fcl Fe].
    apply Forall_forall with
      (x := {| closure_binders := B; closure_clause := c; closure_env := e |})
      in CW; [|exact InC].
    destruct CW as [E C]. cbn in *.
    unfold solution_closure. simpl.
    rewrite (proj2 generalization_substitution_formulas_fixed B c
      n l xs f C Fcl).
    constructor. intros b Used. unfold solution_environment.
    apply generalization_substitution_runtime_fixed; [apply E|].
    apply Fe. exact Used. }
  split.
  - intros c I. unfold solution_context in I.
    apply in_map_iff in I. destruct I as [c0 [<- I]].
    exists c0. split; [exact I|apply R; exact I].
  - intros c I.
    exists (solution_closure (generalization_substitution n l xs f) c).
    split; [apply in_map; exact I|apply R; exact I].
Qed.

(** Перенос произвольного конечного равномерного вывода при инстанцировании
    обобщаемых имён: выбранные свидетели допустимы, а исходная программа
    неизменна с точностью до согласования окружений на встречающихся именах.
    Это самостоятельный транспорт, а не утверждение о [derive_ctx].
    Сначала применяется лемма подстановки к выводу, затем ограниченный
    по высоте вывод переносится между контекстами, связанными отношением выше.
    Заключение сохраняет исходную программу, но применяет подстановку к цели
    и её окружению; неподвижность самой цели не предполагается. *)
Theorem uniform_generalization_transport :
  forall n l d B (e : environment B) (g : goal B) xs f,
    uniform n l d B e g ->
    context_wf n l d ->
    environment_wf n l e -> goal_wf n l g ->
    (forall x, In x xs -> proof_term n l (f x)) ->
    (forall c, In c d ->
      (forall x, In x (clause_logical_support (closure_clause c)) ->
        ~ In x xs) /\
      (forall b, In b (clause_binder_support (closure_clause c)) ->
        forall x, In x (term_logical_support (closure_env c b)) ->
        ~ In x xs)) ->
    uniform n l d B
      (solution_environment (generalization_substitution n l xs f) e)
      (solution_goal (generalization_substitution n l xs f) g).
Proof.
  intros n l d B e g xs f U CW EW GW WF Free.
  pose proof (generalization_substitution_wf n l xs f WF) as SW.
  pose proof (uniform_substitute n l d B e g U _ SW) as US.
  destruct (proj1 uniform_has_bounded_height n l _ B _ _ US) as [h HU].
  eapply (proj1 uniform_supported_transport_bounded); [exact HU| | | | | | |].
  - apply solution_context_wf; assumption.
  - apply solution_environment_wf; assumption.
  - apply (proj1 solution_formulas_wf); assumption.
  - apply generalization_substitution_context_rel; assumption.
  - exact CW.
  - apply solution_environment_wf; assumption.
  - intros. reflexivity.
Qed.


(** Список закрываемых переменных настоящего [derive_ctx] не пересекается
    со списком имён нормализованной программы, если выделенные при [prepare]
    переменные отсутствуют в этом списке. Для обобщаемой части это следует
    непосредственно из вычитания [context_free_support]; остаточная часть
    входит в список выделенных переменных. Удаление повторов не меняет
    принадлежность элементов. Здесь свежесть предполагается
    явно; для фактического ответа она выводится ниже в
    [query_answer_quantified_pure_context_fresh]. *)
Lemma derive_quantified_context_disjoint :
  forall B (out : state) (S : store_normalizes (store out))
    (env : environment B) (q a : RF.goal B) (d : RF.clause B)
    vs sigma ctx,
  (forall x, In x vs ->
    ~ In x (RD.context_free_support (store out) S ctx)) ->
  let captured := RD.list_minus
    (RD.goal_free_norm (store out) S env a ++
     RD.clause_free_norm (store out) S env d) vs in
  let general := RD.list_minus
    (RD.list_minus (RD.goal_free_norm (store out) S env q)
      (RD.context_free_support (store out) S ctx)) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  forall x, In x quantified ->
    ~ In x (RD.context_free_support (store out) S ctx).
Proof.
  intros B out S env q a d vs sigma ctx Fresh captured general remain
    quantified x X.
  unfold quantified in X. apply nodup_In in X. apply in_app_or in X.
  destruct X as [X|X].
  - unfold general in X.
    apply RD.list_minus_spec in X as [X _].
    apply RD.list_minus_spec in X as [_ NotIn]. exact NotIn.
  - unfold remain in X. apply filter_In in X as [X _].
    apply Fresh. exact X.
Qed.


(** * Свежесть списков имён после нормализации фактического ответа

    Следующие утверждения проходят по всему синтаксису Rule, в том числе
    по четырём компонентам вложенного [GRule]. Они связывают конечный
    ответ запроса со свежестью списков имён, вычисляемых самим [derive_ctx]. *)

(** Список имён нормализованного терма не содержит выделенных логических
    переменных, если они отсутствуют в терме, окружении и хранилище.
    Для логической и связанной переменных используется сохранение
    отсутствия при нормализации, для составного терма — индукция. *)
Lemma term_free_norm_fresh :
  forall s S B (t : term B) env vs,
    RuleSearchFreshness.term_fresh vs t ->
    RuleSearchFreshness.env_fresh vs env ->
    store_absent vs s ->
    forall x, In x vs -> ~ In x (RD.term_free_norm s S env t).
Proof.
  intros s S B t; induction t as [y|y|b|c|a IHa b IHb];
    intros env vs F E A x X; simpl in *.
  - apply (proj1 (RuleSearchFreshness.rt_absent_support vs
      (normal_form s S (LVar y)))); [|exact X].
    eapply RuleSearchFreshness.normal_absent.
    + apply normal_form_correct.
    + intros z Z O. inversion O; subst.
      apply (F y Z). simpl. auto.
    + exact A.
  - tauto.
  - apply (proj1 (RuleSearchFreshness.rt_absent_support vs
      (normal_form s S (env b)))); [|exact X].
    eapply RuleSearchFreshness.normal_absent.
    + apply normal_form_correct.
    + apply E.
    + exact A.
  - tauto.
  - intros I. apply in_app_or in I. destruct I as [I|I].
    + eapply (IHa env vs); eauto.
      intros v V O. apply (F v V). apply in_or_app. auto.
    + eapply (IHb env vs); eauto.
      intros v V O. apply (F v V). apply in_or_app. auto.
Qed.

(** Расширение свежего окружения константой сохраняет свежесть. *)
Lemma fresh_environment_constant : forall vs B (env : environment B),
  RuleSearchFreshness.env_fresh vs env ->
  RuleSearchFreshness.env_fresh vs (extend_environment (Cst 0) env).
Proof.
  intros vs B env E [b|]; simpl; [apply E|].
  intros x X O. inversion O.
Qed.

(** Расширение окружения на все слои телескопа [GRule] сохраняет свежесть:
    каждый новый слой сопоставляет связанному имени константу. *)
Lemma fresh_environment_binders : forall n vs B (env : environment B),
  RuleSearchFreshness.env_fresh vs env ->
  RuleSearchFreshness.env_fresh vs (RD.env_binders n env).
Proof.
  induction n as [|n IH]; intros vs B env E; simpl; [exact E|].
  intros [b|]; simpl; [apply IH; exact E|].
  intros x X O. inversion O.
Qed.

(** Списки имён нормализованных целей и программных формул сохраняют свежесть.
    Взаимная индукция не исключает вложенные [GRule]: для компонентов
    под телескопом используется расширенное константами окружение. *)
Lemma formula_free_norm_fresh : forall vs,
  (forall B (g : RF.goal B), RuleSearchFreshness.goal_fresh vs g ->
    forall s S (env : environment B),
      RuleSearchFreshness.env_fresh vs env -> store_absent vs s ->
      forall x, In x vs -> ~ In x (RD.goal_free_norm s S env g)) /\
  (forall B (d : RF.clause B), RuleSearchFreshness.clause_fresh vs d ->
    forall s S (env : environment B),
      RuleSearchFreshness.env_fresh vs env -> store_absent vs s ->
      forall x, In x vs -> ~ In x (RD.clause_free_norm s S env d)).
Proof.
  intros vs. apply RF.formula_mutual_ind; intros; simpl in *.
  - eapply term_free_norm_fresh; eauto.
  - intros Z. apply in_app_or in Z. destruct Z as [Z|Z].
    + exact (term_free_norm_fresh s S B t env vs
        (proj1 H) H0 H1 x H2 Z).
    + exact (term_free_norm_fresh s S B t0 env vs
        (proj2 H) H0 H1 x H2 Z).
  - tauto.
  - tauto.
  - intros Z. apply in_app_or in Z. destruct Z as [Z|Z];
      destruct H1 as [F G].
    + exact (H F s S env H2 H3 x H4 Z).
    + exact (H0 G s S env H2 H3 x H4 Z).
  - intros Z. apply in_app_or in Z. destruct Z as [Z|Z];
      destruct H1 as [F G].
    + exact (H F s S env H2 H3 x H4 Z).
    + exact (H0 G s S env H2 H3 x H4 Z).
  - eapply H; eauto. apply fresh_environment_constant. exact H1.
  - eapply H; eauto. apply fresh_environment_constant. exact H1.
  - intros Z. apply in_app_or in Z. destruct Z as [Z|Z];
      destruct H1 as [F G].
    + exact (H F s S env H2 H3 x H4 Z).
    + exact (H0 G s S env H2 H3 x H4 Z).
  - intros Z. repeat rewrite in_app_iff in Z.
    destruct H3 as [Fq [Fa [Fd Fk]]].
    destruct Z as [Z|[Z|[Z|Z]]].
    + exact (H Fq s S env H4 H5 x H6 Z).
    + exact (H0 Fa s S (RD.env_binders n env)
        (fresh_environment_binders n vs B env H4) H5 x H6 Z).
    + exact (H1 Fd s S (RD.env_binders n env)
        (fresh_environment_binders n vs B env H4) H5 x H6 Z).
    + exact (H2 Fk s S env H4 H5 x H6 Z).
  - eapply term_free_norm_fresh; eauto.
  - intros Z. apply in_app_or in Z. destruct Z as [Z|Z];
      destruct H0 as [F G].
    + exact (H F s S env H1 H2 x H3 Z).
    + exact (term_free_norm_fresh s S B t env vs G H1 H2 x H3 Z).
  - eapply H; eauto. apply fresh_environment_constant. exact H1.
  - intros Z. apply in_app_or in Z. destruct Z as [Z|Z];
      destruct H1 as [F G].
    + exact (H F s S env H2 H3 x H4 Z).
    + exact (H0 G s S env H2 H3 x H4 Z).
Qed.

(** Свежесть контекста и хранилища исключает выделенные имена из
    списка имён нормализованной программы [context_free_support]. *)
Lemma context_free_norm_fresh : forall vs ctx s S,
  RuleSearchFreshness.ctx_fresh vs ctx -> store_absent vs s ->
  forall x, In x vs -> ~ In x (RD.context_free_support s S ctx).
Proof.
  intros vs ctx s S F A x X I.
  unfold RD.context_free_support in I.
  apply in_flat_map in I. destruct I as [c [Ic Is]].
  apply Forall_forall with (x := c) in F; [|exact Ic].
  destruct F as [E C].
  exact (proj2 (formula_free_norm_fresh vs) (RF.closure_binders c)
    (RF.closure_clause c) C s S (RF.closure_env c) E A x X Is).
Qed.

(** На любом фактическом конечном ответе подготовленного запроса выделенные
    имена отсутствуют в списках имён нормализованных запроса и программы.
    Отсутствие в выходном хранилище выводится из сильного инварианта поиска,
    а свежесть исходных формул и окружений — из корректности входа и
    [prepare_vs_above]. Предполагается достижимость узла поиска и переход
    из него к ответу; утверждение не гарантирует существование ответа. *)
Theorem query_answer_free_norm_fresh :
  forall B level (s : state) (S : store_normalizes (store s))
    (env : environment B) (ctx : RF.context) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) vs (a' : RF.goal B) (d' : RF.clause B)
    sigma s' u out next (Sout : store_normalizes (store out)),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  fresh_state s ->
  RF.goal_wf (next_id s) level q ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RF.context_wf (next_id s) level ctx ->
  RuleSearch.tree_reaches (RuleSearch.RLeaf ctx env level q s') u ->
  RuleSearch.step u (RuleSearch.RAnswer out) next ->
  forall x, In x vs ->
    ~ In x (RD.goal_free_norm (store out) Sout env q) /\
    ~ In x (RD.context_free_support (store out) Sout ctx).
Proof.
  intros B level s S env ctx q n a d k vs a' d' sigma s' u out next Sout
    P FS Wq We Wc R St x X.
  pose proof (RuleSearchFreshness.prepare_vs_above B level s S env q n a d
    vs a' d' sigma s' P) as Above.
  pose proof (RuleSearchFreshnessConnection.query_answer_store_absent B level
    s S env ctx q n a d k vs a' d' sigma s' u out next
    P FS Wq We Wc R St) as Absent.
  split.
  - eapply (proj1 (formula_free_norm_fresh vs) B q).
    + exact (proj1 (RuleSearchFreshness.goal_fresh_wf vs) B q
        (next_id s) level Above Wq).
    + apply (RuleSearchFreshness.env_fresh_of_wf vs B (next_id s) level);
        assumption.
    + exact Absent.
    + exact X.
  - eapply context_free_norm_fresh; [|exact Absent|exact X].
    apply (RuleSearchFreshness.ctx_fresh_of_wf vs ctx (next_id s) level);
      assumption.
Qed.


(** Для конкретного результата подготовки и конечного ответа фактический
    список закрытия [derive_ctx] не пересекается со списком имён программы
    и с областью сопоставления. Вторая часть использует ограничение области
    [sigma] выделенными именами и свежесть нормализованного запроса;
    остаточные имена отфильтрованы по отсутствию связи. Кроме того,
    [nodup] обеспечивает отсутствие повторов в списке закрытия. *)
Theorem query_answer_quantified_fresh :
  forall B level (s : state) (S : store_normalizes (store s))
    (env : environment B) (ctx : RF.context) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) vs (a' : RF.goal B) (d' : RF.clause B)
    sigma s' u out next (Sout : store_normalizes (store out)),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  fresh_state s ->
  RF.goal_wf (next_id s) level q ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RF.context_wf (next_id s) level ctx ->
  RuleSearch.tree_reaches (RuleSearch.RLeaf ctx env level q s') u ->
  RuleSearch.step u (RuleSearch.RAnswer out) next ->
  let captured := RD.list_minus
    (RD.goal_free_norm (store out) Sout env a' ++
     RD.clause_free_norm (store out) Sout env d') vs in
  let general := RD.list_minus
    (RD.list_minus (RD.goal_free_norm (store out) Sout env q)
      (RD.context_free_support (store out) Sout ctx)) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  NoDup quantified /\
  forall x, In x quantified ->
    ~ In x (RD.context_free_support (store out) Sout ctx) /\
    StoreImpl.lookup x sigma = None.
Proof.
  intros B level s S env ctx q n a d k vs a' d' sigma s' u out next Sout
    P FS Wq We Wc R St captured general remain quantified.
  pose proof (query_answer_free_norm_fresh B level s S env ctx q n a d k
    vs a' d' sigma s' u out next Sout P FS Wq We Wc R St) as Fresh.
  pose proof (RuleSearchFreshness.prepare_sigma_domain B level s S env q n
    a d vs a' d' sigma s' P) as Dom.
  split.
  - unfold quantified. apply NoDup_nodup.
  - intros x X. split.
    + eapply (derive_quantified_context_disjoint B out Sout env q a' d'
        vs sigma ctx); [|exact X].
      intros y Y. exact (proj2 (Fresh y Y)).
    + unfold quantified in X. apply nodup_In in X.
      apply in_app_or in X. destruct X as [X|X].
      * unfold general in X.
        apply RD.list_minus_spec in X as [X _].
        apply RD.list_minus_spec in X as [X _].
        destruct (StoreImpl.lookup x sigma) as [t|] eqn:L; [|reflexivity].
        exfalso. exact (proj1 (Fresh x (Dom x t L)) X).
      * unfold remain in X.
        exact (proj2 (RD.derive_remain_spec vs sigma x X)).
Qed.


(** Точная связь списка имён нормализованного терма с двумя составляющими,
    необходимыми чистому транспорту: списком логических имён подставленного
    терма и списками имён нормализованных значений окружения только на
    встречающихся связанных именах. Это равенство принадлежности, а не
    равенство списков с возможными повторениями. *)
Lemma term_norm_support_bridge :
  forall s (S : store_normalizes s) B (e : environment B) (t : term B) x,
    In x (RD.term_free_norm s S e t) <->
    In x (term_logical_support
      (solution_term (normal_substitution s S) t)) \/
    exists b, In b (term_binder_support t) /\
      In x (term_logical_support
        (instance (normal_substitution s S) (e b))).
Proof.
  intros s S B e t; induction t as [y|y|b|c|a IHa b IHb]; intros x; simpl.
  - rewrite RuleSearchFreshness.lift_runtime_logical_support.
    unfold normal_substitution. firstorder.
  - firstorder.
  - split.
    + intros H. right. exists b. split; [left; reflexivity|].
      rewrite (instance_normal_substitution s (normal_substitution s S)
        (normal_substitution_correct s S) (e b) (normal_form s S (e b))
        (normal_form_correct s S (e b))).
      exact H.
    + intros [H|[b' [[E|[]] H]]]; [contradiction|]. subst b'.
      rewrite (instance_normal_substitution s (normal_substitution s S)
        (normal_substitution_correct s S) (e b) (normal_form s S (e b))
        (normal_form_correct s S (e b))) in H.
      exact H.
  - firstorder.
  - repeat rewrite in_app_iff. rewrite IHa, IHb. split.
    + intros [[A|[z [I X]]]|[B0|[z [I X]]]].
      * left; auto.
      * right; exists z; split; [apply in_or_app; auto|exact X].
      * left; auto.
      * right; exists z; split; [apply in_or_app; auto|exact X].
    + intros [[A|B0]|[z [I X]]].
      * left; left; exact A.
      * right; left; exact B0.
      * apply in_app_or in I. destruct I; [left; right|right; right];
          exists z; auto.
Qed.


(** Переименование связанных имён не меняет список логических имён терма,
    а список связанных имён отображает заданной функцией. Здесь равны
    сами списки, включая порядок и повторения. *)
Lemma guard_rename_term_support : forall B C (f : B -> C) (t : term B),
  term_logical_support (RuleGuard.guard_rename_term f t) =
    term_logical_support t /\
  term_binder_support (RuleGuard.guard_rename_term f t) =
    map f (term_binder_support t).
Proof.
  intros B C f t; induction t; simpl; try (split; reflexivity).
  destruct IHt1, IHt2. rewrite H, H0, H1, H2, map_app. auto.
Qed.

(** Снятие кванторного слоя из списка имён коммутирует с поднятым
    переименованием: новое имя [None] исключается, а внешние имена [Some]
    отображаются заданной функцией. *)
Lemma outer_binder_support_map : forall B C (f : B -> C) xs,
  outer_binder_support (map (RuleGuard.guard_lift f) xs) =
  map f (outer_binder_support xs).
Proof.
  intros B C f xs; induction xs as [|[b|] xs IH]; simpl; auto.
  rewrite IH. reflexivity.
Qed.

(** Переименование сохраняет список логических и отображает список связанных имён
    взаимно для всех чистых целей и программных формул. *)
Lemma guard_rename_formulas_support :
  (forall B (g : goal B), forall C (f : B -> C),
    goal_logical_support (RuleGuard.guard_rename_goal f g) =
      goal_logical_support g /\
    goal_binder_support (RuleGuard.guard_rename_goal f g) =
      map f (goal_binder_support g)) /\
  (forall B (d : clause B), forall C (f : B -> C),
    clause_logical_support (RuleGuard.guard_rename_clause f d) =
      clause_logical_support d /\
    clause_binder_support (RuleGuard.guard_rename_clause f d) =
      map f (clause_binder_support d)).
Proof.
  apply formula_mutual_ind; intros; simpl.
  - apply guard_rename_term_support.
  - destruct (guard_rename_term_support B C f t) as [A D].
    destruct (guard_rename_term_support B C f t0) as [A' D'].
    rewrite A, D, A', D', map_app. auto.
  - auto.
  - auto.
  - destruct (H C f) as [A D]. destruct (H0 C f) as [A' D'].
    rewrite A, D, A', D', map_app. auto.
  - destruct (H C f) as [A D]. destruct (H0 C f) as [A' D'].
    rewrite A, D, A', D', map_app. auto.
  - destruct (H (option C) (RuleGuard.guard_lift f)) as [A D].
    rewrite A, D, outer_binder_support_map. auto.
  - destruct (H (option C) (RuleGuard.guard_lift f)) as [A D].
    rewrite A, D, outer_binder_support_map. auto.
  - destruct (H C f) as [A D]. destruct (H0 C f) as [A' D'].
    rewrite A, D, A', D', map_app. auto.
  - apply guard_rename_term_support.
  - destruct (H C f) as [A D].
    destruct (guard_rename_term_support B C f t) as [A' D'].
    rewrite A, D, A', D', map_app. auto.
  - destruct (H (option C) (RuleGuard.guard_lift f)) as [A D].
    rewrite A, D, outer_binder_support_map. auto.
  - destruct (H C f) as [A D]. destruct (H0 C f) as [A' D'].
    rewrite A, D, A', D', map_app. auto.
Qed.

(** Связанное имя входит во внешний список имён тогда и только тогда, когда
    под квантором встречается соответствующее имя [Some]. *)
Lemma outer_binder_support_iff : forall B (xs : list (option B)) b,
  In b (outer_binder_support xs) <-> In (Some b) xs.
Proof.
  intros B xs b. split; [|apply outer_binder_support_some].
  unfold outer_binder_support. intros I. apply in_flat_map in I.
  destruct I as [[c|] [X Y]]; simpl in Y; [|contradiction].
  destruct Y as [E|[]]. subst. exact X.
Qed.

(** Принадлежность списку логических имён охраняемой программной формулы
    равносильна принадлежности списку имён посылки или заключения, независимо
    от строения заключения. Это утверждение о принадлежности, а не о
    равенстве списков имён. *)
Lemma pure_guard_logical_support : forall B (d : clause B) (a : goal B) x,
  In x (clause_logical_support (RuleGuard.pure_guard a d)) <->
  In x (goal_logical_support a) \/ In x (clause_logical_support d).
Proof.
  intros B d; induction d as [B p t|B g p t|B d IH|B d IHd e IHe];
    intros a x; simpl.
  - rewrite in_app_iff. tauto.
  - repeat rewrite in_app_iff. tauto.
  - rewrite IH.
    rewrite (proj1 (proj1 guard_rename_formulas_support B a
      (option B) (@Some B))). tauto.
  - repeat rewrite in_app_iff. rewrite IHd, IHe. tauto.
Qed.

(** Аналогичная эквивалентность принадлежности для связанных имён
    охраняемой программной формулы. Под квантором переименование посылки
    и снятие внешнего слоя согласуются через [Some]. *)
Lemma pure_guard_binder_support : forall B (d : clause B) (a : goal B) b,
  In b (clause_binder_support (RuleGuard.pure_guard a d)) <->
  In b (goal_binder_support a) \/ In b (clause_binder_support d).
Proof.
  intros B d; induction d as [B p t|B g p t|B d IH|B d IHd e IHe];
    intros a x; simpl.
  - rewrite in_app_iff. tauto.
  - repeat rewrite in_app_iff. tauto.
  - repeat rewrite outer_binder_support_iff. rewrite IH.
    rewrite (proj2 (proj1 guard_rename_formulas_support B a
      (option B) (@Some B))).
    rewrite in_map_iff. split.
    + intros [[z [E I]]|I]; [injection E as <-; auto|auto].
    + intros [I|I]; [left; exists x; auto|auto].
  - repeat rewrite in_app_iff. rewrite IHd, IHe. tauto.
Qed.

(** Закрытие телескопом сохраняет принадлежность списку свободных логических
    имён: вводимые кванторы связывают имена другого рода. *)
Lemma guard_close_logical_support :
  forall n B (c : clause (RF.binders n B)) x,
    In x (clause_logical_support (RT.guard_close n c)) <->
    In x (clause_logical_support c).
Proof.
  induction n as [|n IH]; intros B c x; simpl; [tauto|apply IH].
Qed.

(** После закрытия существование логической переменной в значении окружения
    для встречающихся связанных имён равносильно такому существованию до закрытия
    в телескопном окружении. Собственные имена кванторов там дают константу
    и не вносят логических переменных. *)
Lemma guard_close_binder_support :
  forall n B (c : clause (RF.binders n B)) (e : environment B) s S x,
    (exists b, In b (clause_binder_support (RT.guard_close n c)) /\
      In x (term_logical_support (instance (normal_substitution s S) (e b)))) <->
    (exists b, In b (clause_binder_support c) /\
      In x (term_logical_support
        (instance (normal_substitution s S) (RD.env_binders n e b)))).
Proof.
  induction n as [|n IH]; intros B c e s S x; simpl.
  - tauto.
  - rewrite IH. simpl. split.
    + intros [b [I X]]. apply outer_binder_support_iff in I.
      exists (Some b). split; assumption.
    + intros [[b|] [I X]]; simpl in X; [|contradiction].
      exists b. split; [apply outer_binder_support_iff; exact I|exact X].
Qed.

(** Подстановка логических имён сохраняет список связанных листьев терма:
    её образы являются runtime-термами и не содержат связанных имён. *)
Lemma solution_term_binder_support : forall B (t : term B) f,
  term_binder_support (solution_term f t) = term_binder_support t.
Proof.
  intros B t; induction t; intros f; simpl; auto.
  - induction (f v); simpl; auto. destruct b. now rewrite IHr1, IHr2.
  - now rewrite IHt1, IHt2.
Qed.

(** Подстановка не меняет список связанных имён произвольных чистых формул. *)
Lemma solution_formulas_binder_support :
  (forall B (g : goal B) f,
    goal_binder_support (solution_goal f g) = goal_binder_support g) /\
  (forall B (c : clause B) f,
    clause_binder_support (solution_clause f c) = clause_binder_support c).
Proof.
  apply formula_mutual_ind; intros; simpl; try reflexivity;
    try now rewrite ?H, ?H0, ?solution_term_binder_support.
Qed.

(** Полная связь списков имён нормализованных Rule-формул со списками
    логических и связанных имён их чистого перевода. Случай вложенного [GRule]
    использует свойства списков имён [pure_guard] и [guard_close] при произвольном
    телескопе; никакие конструкторы не исключаются. Эквивалентность
    относится к принадлежности, а не к равенству списков. *)
Lemma formula_norm_support_bridge :
  (forall B (g : RF.goal B), forall s S (e : environment B) x,
    In x (RD.goal_free_norm s S e g) <->
    In x (goal_logical_support
      (solution_goal (normal_substitution s S) (RT.translate_goal g))) \/
    exists b, In b (goal_binder_support (RT.translate_goal g)) /\
      In x (term_logical_support
        (instance (normal_substitution s S) (e b)))) /\
  (forall B (c : RF.clause B), forall s S (e : environment B) x,
    In x (RD.clause_free_norm s S e c) <->
    In x (clause_logical_support
      (solution_clause (normal_substitution s S) (RT.translate_clause c))) \/
    exists b, In b (clause_binder_support (RT.translate_clause c)) /\
      In x (term_logical_support
        (instance (normal_substitution s S) (e b)))).
Proof.
  apply RF.formula_mutual_ind; intros; simpl in *.
  - apply term_norm_support_bridge.
  - repeat rewrite in_app_iff. rewrite !term_norm_support_bridge.
    repeat rewrite in_app_iff. firstorder.
    all: try (right; eexists; split;
      [apply in_or_app; eauto|eassumption]).
    apply in_app_or in H. destruct H; [left; right|right; right];
      eexists; eauto.
  - firstorder.
  - firstorder.
  - repeat rewrite in_app_iff. rewrite H, H0. repeat rewrite in_app_iff.
    setoid_rewrite in_app_iff. clear H H0. firstorder.
  - repeat rewrite in_app_iff. rewrite H, H0. repeat rewrite in_app_iff.
    setoid_rewrite in_app_iff. clear H H0. firstorder.
  - simpl. rewrite (H s S (extend_environment (Cst 0) e) x).
    split; intros [I|[b [I J]]]; try (left; exact I).
    + destruct b as [b|]; simpl in J; [|contradiction].
      right. exists b. split; [apply outer_binder_support_some; exact I|exact J].
    + unfold outer_binder_support in I. apply in_flat_map in I.
      destruct I as [[b'|] [K K']]; simpl in K'; [|contradiction].
      destruct K' as [E|[]]. subst b'. right. exists (Some b).
      split; [exact K|exact J].
  - simpl. rewrite (H s S (extend_environment (Cst 0) e) x).
    split; intros [I|[b [I J]]]; try (left; exact I).
    + destruct b as [b|]; simpl in J; [|contradiction].
      right. exists b. split; [apply outer_binder_support_some; exact I|exact J].
    + unfold outer_binder_support in I. apply in_flat_map in I.
      destruct I as [[b'|] [K K']]; simpl in K'; [|contradiction].
      destruct K' as [E|[]]. subst b'. right. exists (Some b).
      split; [exact K|exact J].
  - repeat rewrite in_app_iff. rewrite H, H0. repeat rewrite in_app_iff.
    setoid_rewrite in_app_iff. clear H H0. firstorder.
  - (* Вложенный GRule: учитываются охрана и весь телескоп. *)
    assert (BG :
      (exists b, In b (clause_binder_support
          (RT.law n (RT.translate_goal g) (RT.translate_clause c))) /\
        In x (term_logical_support (instance (normal_substitution s S) (e b))))
      <->
      (exists b, In b (goal_binder_support (RT.translate_goal g)) /\
        In x (term_logical_support
          (instance (normal_substitution s S) (RD.env_binders n e b)))) \/
      (exists b, In b (clause_binder_support (RT.translate_clause c)) /\
        In x (term_logical_support
          (instance (normal_substitution s S) (RD.env_binders n e b))))).
    { unfold RT.law. rewrite guard_close_binder_support.
      setoid_rewrite pure_guard_binder_support. firstorder. }
    repeat rewrite in_app_iff.
    rewrite H, H0, H1, H2.
    rewrite RuleReductionSyntacticBridge.bridge_solution_law.
    unfold RT.law at 1.
    rewrite guard_close_logical_support, pure_guard_logical_support.
    repeat setoid_rewrite in_app_iff.
    clear H H0 H1 H2.
    assert (Dist : forall (P Q R V : B -> Prop),
      (exists b, (P b \/ Q b \/ R b) /\ V b) <->
      (exists b, P b /\ V b) \/ (exists b, Q b /\ V b) \/
      (exists b, R b /\ V b)).
    { intros P Q R V. firstorder. }
    rewrite Dist, BG. tauto.
  - apply term_norm_support_bridge.
  - repeat rewrite in_app_iff. rewrite H, term_norm_support_bridge.
    repeat rewrite in_app_iff. setoid_rewrite in_app_iff.
    clear H. firstorder.
  - simpl. rewrite (H s S (extend_environment (Cst 0) e) x).
    split; intros [I|[b [I J]]]; try (left; exact I).
    + destruct b as [b|]; simpl in J; [|contradiction].
      right. exists b. split; [apply outer_binder_support_some; exact I|exact J].
    + unfold outer_binder_support in I. apply in_flat_map in I.
      destruct I as [[b'|] [K K']]; simpl in K'; [|contradiction].
      destruct K' as [E|[]]. subst b'. right. exists (Some b).
      split; [exact K|exact J].
  - repeat rewrite in_app_iff. rewrite H, H0. repeat rewrite in_app_iff.
    setoid_rewrite in_app_iff. clear H H0. firstorder.
Qed.


(** Если имя отсутствует в списке имён нормализованной Rule-программы, оно
    отсутствует в списке логических имён каждой её переведённой формулы и в
    значениях решённого окружения на используемых связанных именах.
    Это именно условие транспорта [uniform_generalization_transport], без
    требования о значениях окружения вне списка связанных имён формулы. *)
Lemma context_norm_support_bridge :
  forall s (S : store_normalizes s) (ctx : RF.context) c x,
    In c ctx -> ~ In x (RD.context_free_support s S ctx) ->
    ~ In x (clause_logical_support
      (solution_clause (normal_substitution s S)
        (RT.translate_clause (RF.closure_clause c)))) /\
    (forall b, In b (clause_binder_support
        (RT.translate_clause (RF.closure_clause c))) ->
      ~ In x (term_logical_support
        (solution_environment (normal_substitution s S)
          (RF.closure_env c) b))).
Proof.
  intros s S ctx c x Ic Fresh.
  assert (NotClause :
      ~ In x (RD.clause_free_norm s S (RF.closure_env c)
        (RF.closure_clause c))).
  { intros I. apply Fresh. unfold RD.context_free_support.
    apply in_flat_map. exists c. split; [exact Ic|exact I]. }
  pose proof (proj2 formula_norm_support_bridge (RF.closure_binders c)
    (RF.closure_clause c) s S (RF.closure_env c) x) as Bridge.
  split.
  - intros I. apply NotClause. apply Bridge. left. exact I.
  - intros b Ib I. apply NotClause. apply Bridge. right.
    exists b. split; assumption.
Qed.


(** Для фактического ответа запроса все имена закрытия [derive_ctx] свежи
    в используемом списке имён переведённой и решённой программы. Это следует
    из свежести списка имён после нормализации и моста для каждого замыкания.
    Значения окружения вне списка связанных имён формулы не ограничиваются. *)
Theorem query_answer_quantified_pure_context_fresh :
  forall B level (s : state) (S : store_normalizes (store s))
    (env : environment B) (ctx : RF.context) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) vs (a' : RF.goal B) (d' : RF.clause B)
    sigma s' u out next (Sout : store_normalizes (store out)),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  fresh_state s ->
  RF.goal_wf (next_id s) level q ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RF.context_wf (next_id s) level ctx ->
  RuleSearch.tree_reaches (RuleSearch.RLeaf ctx env level q s') u ->
  RuleSearch.step u (RuleSearch.RAnswer out) next ->
  let captured := RD.list_minus
    (RD.goal_free_norm (store out) Sout env a' ++
     RD.clause_free_norm (store out) Sout env d') vs in
  let general := RD.list_minus
    (RD.list_minus (RD.goal_free_norm (store out) Sout env q)
      (RD.context_free_support (store out) Sout ctx)) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  forall c, In c ctx -> forall x, In x quantified ->
    ~ In x (clause_logical_support
      (solution_clause (normal_substitution (store out) Sout)
        (RT.translate_clause (RF.closure_clause c)))) /\
    (forall b, In b (clause_binder_support
        (RT.translate_clause (RF.closure_clause c))) ->
      ~ In x (term_logical_support
        (solution_environment (normal_substitution (store out) Sout)
          (RF.closure_env c) b))).
Proof.
  intros B level s S env ctx q n a d k vs a' d' sigma s' u out next Sout
    P FS Wq We Wc R St captured general remain quantified c Ic x X.
  pose proof (query_answer_quantified_fresh B level s S env ctx q n a d k
    vs a' d' sigma s' u out next Sout P FS Wq We Wc R St) as [_ Fresh].
  exact (context_norm_support_bridge (store out) Sout ctx c x Ic
    (proj1 (Fresh x X))).
Qed.
