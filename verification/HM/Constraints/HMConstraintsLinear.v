From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalEnvironment HM.Lexical.HMLexicalReplay
  HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsWitness
  HM.Constraints.HMConstraintsLayout.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import Unification.Unification.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.

(** * Линейная форма реально создаваемых схем HM

    Этот слой рассматривает именно атомарное заключение [binding_fact]
    программы, а не произвольную ветвящуюся фактную грамматику. Все
    преобразования и подстановки символические; успешный поиск и готовый
    ответ [rule] не предполагаются.

    Линейность означает здесь форму программной формулы: телескоп [forall]
    над единственным атомом связывания, без конъюнкции и тела правила.
    Она не запрещает повторные вхождения переменной в выражении и не
    ограничивает число обращений к факту. Связанная переменная в голове
    раскрывается окружением в жёсткую eigen-переменную; логические
    переменные в типовом runtime-терме подлежат подстановке. *)

(** ** Одноатомные схемы при закрытии и вычислении производной *)

(** Схема с одним атомом и сохранённым связанным именем eigen-ключа.
    Конъюнкции и тела правил явно исключены. *)
Fixpoint hm_binder_linear_fact {B} (b : B) (c : RF.clause B) : Prop :=
  (match c in RF.clause C return C -> Prop with
   | RF.DAtom p head => fun k =>
       p = hm_binding /\ exists t, head = Con (BVar k) t
   | RF.DForall body => fun k => hm_binder_linear_fact (Some k) body
   | _ => fun _ => False
   end) b.

(** Одновременная подстановка логических переменных не меняет телескоп и
    связанное имя ключа единственной атомарной головы. *)
Lemma hm_binder_linear_substitution :
    forall B (c : RF.clause B) b,
    hm_binder_linear_fact b c -> forall sigma,
    hm_binder_linear_fact b (RD.sigma_subst_clause sigma c).
Proof.
  intros B c. induction c; intros b Shape sigma; simpl in *;
    try contradiction.
  - destruct Shape as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHc.
Qed.

(** Закрытие одного имени добавляет не более одного квантора на шаге
    закрытия и сохраняет связанную позицию eigen-ключа. *)
Lemma hm_binder_linear_close :
    forall B (c : RF.clause B) b,
    hm_binder_linear_fact b c -> forall x sh ms,
    hm_binder_linear_fact (sh b) (RD.closeCen x sh ms c).
Proof.
  intros B c. induction c; intros b Shape x sh ms; simpl in *;
    try contradiction.
  - destruct Shape as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - exact (IHc (Some b) Shape x (option_map sh) (RD.ms_lift ms)).
Qed.

(** Полное закрытие произвольного списка сохраняет единственный атом. *)
Lemma hm_binder_linear_close_many :
    forall qs B (c : RF.clause B) b,
    hm_binder_linear_fact b c ->
    hm_binder_linear_fact b (RD.close_many qs c).
Proof.
  induction qs as [|x xs IH]; intros B c b Shape.
  - exact Shape.
  - unfold RD.close_many in *. simpl.
    unfold RD.close_body. apply hm_binder_linear_close. now apply IH.
Qed.

(** Помеченный перевод и произвольная подстановка сохраняют линейный
    телескоп; eigen-ключ остаётся жёстким независимо от образов подстановки. *)
Lemma hm_binder_linear_translate_solution :
    forall B (c : RF.clause B) b (env : environment B) key rho,
    hm_binder_linear_fact b c -> env b = EVar key ->
    hm_layout_linear_fact key env
      (marked_solution_clause rho (marked_translate_clause c)).
Proof.
  intros B c. unfold hm_layout_linear_fact.
  induction c; intros b env key rho Shape Key; simpl in *;
    try contradiction.
  - destruct Shape as [-> [u ->]]. simpl. split; [reflexivity|].
    eexists. now rewrite Key.
  - intros w. apply IHc with (b := Some b); simpl; auto.
Qed.

(** Символическая производная любого линейного заключения остаётся
    линейной после matcher, подстановки результата, закрытия и ещё одной
    произвольной подстановки. Полный контекст передаётся в вычисление
    [symbolic_derived] без сокращения и без условий на его состав. *)
Theorem hm_symbolic_derived_linear :
    forall B (q a : RF.goal B) (d : RF.clause B) b key
      theta matching (env : environment B) vs ctx beta,
    hm_binder_linear_fact b d -> env b = EVar key ->
    hm_layout_linear_fact key (solution_environment beta env)
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived theta matching env q a d vs ctx))).
Proof.
  intros B q a d b key theta matching env vs ctx beta Shape Key.
  apply hm_binder_linear_translate_solution with (b := b).
  - unfold SG.symbolic_derived. apply hm_binder_linear_close_many.
    apply hm_binder_linear_substitution.
    now apply hm_binder_linear_substitution.
  - now apply hm_environment_key_solution.
Qed.

(** Заключение реальной программы HM — именно линейный атом. *)
Lemma hm_binding_fact_linear :
    forall B (b : B) (typ : term B),
    hm_binder_linear_fact b (binding_fact (BVar b) typ).
Proof. intros; simpl; split; [reflexivity|eauto]. Qed.

(** Конкретное заключение [binding_fact] программы HM после полной
    символической операции обобщения даёт ровно [forall*] над одним атомом
    для любых подстановок, в частности любых scoped-моделей. *)
Theorem hm_binding_symbolic_derived_linear :
    forall B (q a : RF.goal B) (b : B) (typ : term B) key
      theta matching (env : environment B) vs ctx beta,
    env b = EVar key ->
    hm_layout_linear_fact key (solution_environment beta env)
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived theta matching env q a
          (binding_fact (BVar b) typ) vs ctx))).
Proof.
  intros. eapply hm_symbolic_derived_linear; [apply hm_binding_fact_linear|eauto].
Qed.

(** Факт мономорфного параметра λ имеет ту же одноатомную линейную форму,
    без единого универсального квантора. *)
Lemma hm_lambda_binding_linear :
    forall B (env : environment B) b key (typ : term B),
    env b = EVar key ->
    hm_layout_linear_fact key env
      (MDAtom hm_binding (Con (BVar b) typ)).
Proof.
  intros B env b key typ Key. unfold hm_layout_linear_fact. simpl.
  split; [reflexivity|].
  exists (apply_bound_env env typ). now rewrite Key.
Qed.

(** ** Имена телескопа и поддержка старого контекста *)

(** Список закрываемых символических имён в точности повторяет
    вычисление [symbolic_derived], включая полный контекст и [remain]. *)
Definition hm_symbolic_quantified {B}
    (theta : variable -> runtime_term)
    (matching : variable -> option runtime_term)
    (env : environment B) (q a : RF.goal B) (d : RF.clause B)
    (vs : list variable) (ctx : RF.context) : list variable :=
  let captured := RD.list_minus
    (SG.symbolic_goal_support theta env a ++
      SG.symbolic_clause_support theta env d) vs in
  let general := RD.list_minus
    (RD.list_minus (SG.symbolic_goal_support theta env q)
      (SG.symbolic_context_support theta ctx)) captured in
  let remain := filter
    (fun x => match matching x with None => true | Some _ => false end) vs in
  nodup variable_eq_dec (general ++ remain).

(** Определённый список действительно является списком закрытия
    фактической операции, а не отдельной аппроксимацией обобщения. *)
Lemma hm_symbolic_quantified_exact :
    forall B (theta : variable -> runtime_term) matching env
      (q a : RF.goal B) (d : RF.clause B) vs ctx,
    SG.symbolic_derived theta matching env q a d vs ctx =
    RD.close_many (hm_symbolic_quantified theta matching env q a d vs ctx)
      (RD.sigma_subst_clause theta
        (RD.sigma_subst_clause
          (fun x => match matching x with None => LVar x | Some t => t end) d)).
Proof. intros; reflexivity. Qed.

(** Любая использованная в одном замыкании контекста свободная переменная
    входит в поддержку полного контекста, в том числе когда замыкание
    является локальным законом, а не программным фактом. *)
Lemma hm_symbolic_context_member_support :
    forall theta ctx c x,
    In c ctx ->
    In x (SG.symbolic_clause_support theta
      (RF.closure_env c) (RF.closure_clause c)) ->
    In x (SG.symbolic_context_support theta ctx).
Proof.
  intros theta ctx c x Member Support.
  unfold SG.symbolic_context_support. apply in_flat_map.
  exists c. auto.
Qed.

(** Контекстные имена исключаются из обобщения при явной свежести всех
    [vs] относительно полного контекста. Условие необходимо и для ветви
    [remain]: одно исключение контекста из [general] её не ограничивает. *)
Theorem hm_symbolic_quantified_excludes_context :
    forall B (theta : variable -> runtime_term) matching env
      (q a : RF.goal B) (d : RF.clause B) vs ctx,
    (forall x, In x vs -> ~ In x (SG.symbolic_context_support theta ctx)) ->
    forall x, In x (SG.symbolic_context_support theta ctx) ->
      ~ In x (hm_symbolic_quantified theta matching env q a d vs ctx).
Proof.
  intros B theta matching env q a d vs ctx Fresh x Context Quantified.
  unfold hm_symbolic_quantified in Quantified.
  apply nodup_In in Quantified. apply in_app_or in Quantified.
  destruct Quantified as [General|Remain].
  - apply RD.list_minus_spec in General as [General _].
    apply RD.list_minus_spec in General as [_ NotContext]. contradiction.
  - apply filter_In in Remain as [InVs _]. exact (Fresh x InVs Context).
Qed.

(** Ветвь [remain] безусловно включает любое имя из [vs], для которого
    matcher не хранит запись. Следовательно, отсутствие такого имени в
    образе контекста является существенной предпосылкой исключения, а не
    следует из одного только вычисления [general]. *)
Lemma hm_symbolic_quantified_remain :
    forall B (theta : variable -> runtime_term) matching env
      (q a : RF.goal B) (d : RF.clause B) vs ctx x,
    In x vs -> matching x = None ->
    In x (hm_symbolic_quantified theta matching env q a d vs ctx).
Proof.
  intros B theta matching env q a d vs ctx x Member Unmatched.
  unfold hm_symbolic_quantified. apply nodup_In. apply in_or_app. right.
  apply filter_In. split; [exact Member|]. now rewrite Unmatched.
Qed.

(** Частный для произвольного элемента полного контекста вид предыдущей
    теоремы: свободные имена локальной формулы не закрываются при
    указанной свежести выделенного телескопа. *)
Corollary hm_symbolic_quantified_excludes_local :
    forall B (theta : variable -> runtime_term) matching env
      (q a : RF.goal B) (d : RF.clause B) vs ctx c x,
    (forall y, In y vs -> ~ In y (SG.symbolic_context_support theta ctx)) ->
    In c ctx ->
    In x (SG.symbolic_clause_support theta
      (RF.closure_env c) (RF.closure_clause c)) ->
    ~ In x (hm_symbolic_quantified theta matching env q a d vs ctx).
Proof.
  intros B theta matching env q a d vs ctx c x Fresh Member Support.
  eapply hm_symbolic_quantified_excludes_context; [exact Fresh|].
  eapply hm_symbolic_context_member_support; eauto.
Qed.

(** ** Трасса свидетелей в фиксированном мире *)

(** В реальной обратной цепочке каждый свидетель специализации допустим
    на уровне мира открытия. Здесь нельзя подменить этот уровень
    максимальным уровнем конкретного терма: layout фиксируется до выбора
    конкретного чистого вывода. *)
Lemma hm_fact_back_world_trace :
    forall h r n level ctx B (env : environment B) c key typ,
    hm_marked_fact_only c ->
    ranked_uniform_back h r n level ctx B env c hm_binding
      (Con (EVar key) typ) ->
    exists ws, hm_fact_witness_trace c env key typ ws /\
      Forall (scoped_term level) ws.
Proof.
  intros h r n level ctx B env c key typ Shape Back.
  remember hm_binding as p eqn:P.
  remember (Con (EVar key) typ) as target eqn:T.
  revert key typ P T Shape.
  induction Back; intros key typ P T Shape; subst p t;
    cbn [hm_marked_fact_only] in Shape; try contradiction.
  - exists []. split; [simpl; repeat split; auto|constructor].
  - destruct Shape as [Left Right].
    destruct (IHBack key typ eq_refl eq_refl Left) as (ws & Trace & Levels).
    exists ws. split; [simpl; now left|exact Levels].
  - destruct Shape as [Left Right].
    destruct (IHBack key typ eq_refl eq_refl Right) as (ws & Trace & Levels).
    exists ws. split; [simpl; now right|exact Levels].
  - destruct (IHBack key typ eq_refl eq_refl Shape) as (ws & Trace & Levels).
    exists (witness :: ws). split.
    + simpl. exists witness, ws. auto.
    + constructor; [|exact Levels].
      match goal with W : runtime_term_wf _ _ witness |- _ => exact (proj2 W) end.
Qed.

(** Размещение конкретной трассы на заранее фиксированном уровне мира;
    каждый квантор получает отдельный последовательно выделенный ID. *)
Definition hm_world_witness_assignments (start level : nat)
    (ws : list runtime_term) : list (variable * runtime_term) :=
  combine (variable_block start level (length ws)) ws.

(** Совмещение блока имён со свидетелями воспроизводит исходный шаг
    выделения: первый свидетель получает текущий ID, хвост — следующие. *)
Local Lemma hm_world_witness_assignments_cons :
    forall start level (w : runtime_term) ws,
    hm_world_witness_assignments start level (w :: ws) =
      ((start, level), w) :: hm_world_witness_assignments (S start) level ws.
Proof.
  intros start level w ws.
  assert (Fresh :
      variable_block start level (S (length ws)) =
        (start, level) :: variable_block (S start) level (length ws)).
  { unfold variable_block. cbn [seq map].
    rewrite <- (seq_shift (length ws) 0), map_map, Nat.add_0_r.
    f_equal. apply map_ext. intro i. now rewrite Nat.add_succ_r. }
  unfold hm_world_witness_assignments. cbn [length].
  now rewrite Fresh.
Qed.

(** Список числовых ID этих назначений не зависит от содержимого
    свидетелей и в точности равен последовательному интервалу. *)
Lemma hm_world_witness_ids :
    forall ws start level,
    map (fun xt => fst (fst xt)) (hm_world_witness_assignments start level ws) =
      seq start (length ws).
Proof.
  induction ws as [|w ws IH]; intros start level; [reflexivity|].
  rewrite hm_world_witness_assignments_cons. simpl. now rewrite IH.
Qed.

(** Список переменных телескопа зависит только от числа кванторов,
    начальной границы и уровня мира, но не от конкретных свидетелей. *)
Lemma hm_world_witness_variables :
    forall ws start level,
    map fst (hm_world_witness_assignments start level ws) =
      map (fun i => (i, level)) (seq start (length ws)).
Proof.
  induction ws as [|w ws IH]; intros start level; [reflexivity|].
  rewrite hm_world_witness_assignments_cons. simpl. now rewrite IH.
Qed.

(** При допустимости свидетелей на уровне мира все назначения scoped. *)
Lemma hm_world_witness_assignments_scoped :
    forall ws start level,
    Forall (scoped_term level) ws ->
    Forall (fun xt => scoped_term (snd (fst xt)) (snd xt))
      (hm_world_witness_assignments start level ws).
Proof.
  intros ws start level Scoped. revert start.
  induction Scoped; intros start.
  - constructor.
  - rewrite hm_world_witness_assignments_cons. constructor; auto.
Qed.

(** Проекция конкретных назначений возвращает исходные значения без
    последующего применения подстановки к этим значениям. *)
Lemma hm_world_witness_values : forall ws start level,
    map snd (hm_world_witness_assignments start level ws) = ws.
Proof.
  induction ws; intros; [reflexivity|].
  rewrite hm_world_witness_assignments_cons. simpl. now rewrite IHws.
Qed.

(** Число специализаций любой конкретной трассы совпадает с числом
    слотов структурного layout той же линейной схемы. *)
Lemma hm_linear_trace_layout_length :
    forall B (c : marked_clause B) env key rho actual typ ws
      start level stop slots symbolic,
    hm_layout_linear_fact key env c ->
    hm_fact_witness_trace (marked_solution_clause rho c)
      actual key typ ws ->
    hm_layout_fact c env key start level = Some (stop, slots, symbolic) ->
    length ws = length slots.
Proof.
  intros B c. induction c; intros env key rho actual typ ws start level
    stop slots symbolic Shape Trace Run;
    cbn [hm_layout_linear_fact hm_linear_environment_keyed hm_fact_witness_trace
      marked_solution_clause hm_layout_fact] in *; try contradiction.
  - destruct Trace as [E _]. subst ws.
    destruct (Nat.eq_dec n hm_binding); [|discriminate].
    destruct (apply_bound_env env t) as [x|x|x|k|a b]; try discriminate.
    destruct a as [z|k|z|tag|u v]; try discriminate.
    destruct (variable_eq_dec k key); [|discriminate].
    inversion Run. reflexivity.
  - destruct Trace as (w & tail & -> & Trace).
    destruct (hm_layout_fact c (extend_environment (LVar (start, level)) env)
      key (S start) level) as [[[next rest] result]|] eqn:Inner;
      try discriminate.
    inversion Run; subst. simpl. f_equal.
    eapply IHc; [apply Shape|exact Trace|exact Inner].
Qed.

(** В линейной схеме фиксированная трасса значений определяет тип головы
    однозначно, независимо от доказательства её выбора. *)
Lemma hm_linear_trace_type_unique :
    forall B (c : marked_clause B) env key ws a b,
    hm_layout_linear_fact key env c ->
    hm_fact_witness_trace c env key a ws ->
    hm_fact_witness_trace c env key b ws -> a = b.
Proof.
  intros B c. induction c; intros env key ws a b Shape Left Right;
    cbn [hm_layout_linear_fact hm_linear_environment_keyed
      hm_fact_witness_trace] in *;
    try contradiction.
  - destruct Left as [_ [_ A]]. destruct Right as [_ [_ B0]].
    rewrite A in B0. now inversion B0.
  - destruct Left as (x & xs & L & Left).
    destruct Right as (y & ys & R & Right).
    rewrite L in R. inversion R; subst y ys.
    eapply IHc; [apply Shape|exact Left|exact Right].
Qed.

(** Список пар с фиксированным уровнем восстанавливается из списка ID. *)
Lemma hm_world_pairs_from_ids : forall (slots : list variable) (level : nat),
    Forall (fun x => snd x = level) slots ->
    slots = map (fun id => (id, level)) (map fst slots).
Proof.
  intros slots level Levels. induction Levels; simpl; auto.
  destruct x as [id lvl]. simpl in *. subst lvl.
  now f_equal.
Qed.

(** ** Раскладка обращения к кадру и модель уравнения *)

(** Любой настоящий обратный вывод фиксированной линейной схемы
    интерпретирует один и тот же структурный тип layout. Модель строится
    конечным расширением произвольной scoped [rho], причём слоты имеют
    уровень мира открытия, а не уровень, вычисленный из свидетелей.

    Начальная граница обязана превышать конечную поддержку исходного
    замыкания; кроме scoped-допустимости ограничивать образы [rho] по ID
    не требуется. *)
Theorem hm_linear_layout_ranked_model :
    forall h r n level ctx B (env : environment B) c key rho typ
      old_bound start stop slots symbolic,
    hm_layout_linear_fact key env c ->
    scoped_instance rho ->
    old_bound <= start ->
    (forall x, In x (hm_fact_closure_support c env) -> fst x < start) ->
    hm_layout_fact c env key start level = Some (stop, slots, symbolic) ->
    ranked_uniform_back h r n level ctx B (solution_environment rho env)
      (marked_solution_clause rho c) hm_binding (Con (EVar key) typ) ->
    exists assignments,
      map fst assignments = slots /\
      Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) assignments /\
      scoped_instance (hm_constraint_extend assignments rho) /\
      same_below old_bound (hm_constraint_extend assignments rho) rho /\
      subst_logical (hm_constraint_extend assignments rho) symbolic = typ /\
      (forall x, In x (hm_fact_closure_support c env) ->
        hm_constraint_extend assignments rho x = rho x).
Proof.
  intros h r n level ctx B env c key rho typ old_bound start stop slots symbolic
    Shape Scoped Old Bound Layout Back.
  pose proof (hm_layout_linear_is_fact B c env key Shape) as Fact.
  assert (Free : hm_marked_fact_only (marked_solution_clause rho c)).
  { apply hm_marked_fact_only_solution. eapply hm_fact_lexical_no_rules; eauto. }
  destruct (hm_fact_back_world_trace h r n level ctx B
    (solution_environment rho env) (marked_solution_clause rho c) key typ
    Free Back) as (ws & Trace & ScopedWs).
  assert (Len : length ws = length slots).
  { eapply hm_linear_trace_layout_length; eauto. }
  destruct (hm_layout_fact_slot_range B c env key start level stop slots symbolic
    Layout) as (End & IDs & Levels).
  destruct (hm_layout_fact_slots_fresh B c env key start level stop slots symbolic
    Layout) as (UniqueIDs & SlotRange).
  set (assignments := hm_world_witness_assignments start level ws).
  set (model := hm_constraint_extend assignments rho).
  assert (Vars : map fst assignments = slots).
  { unfold assignments. rewrite hm_world_witness_variables, Len, <- IDs.
    symmetry. now apply hm_world_pairs_from_ids. }
  assert (Unique : NoDup (map fst assignments)).
  { rewrite Vars. now apply (NoDup_map_inv fst slots). }
  assert (Fresh : forall x, In x (hm_fact_closure_support c env) ->
      ~ In x (map fst assignments)).
  { intros x Support Member. rewrite Vars in Member.
    pose proof (Bound x Support).
    apply Forall_forall with (x := x) in SlotRange; auto. lia. }
  assert (Above : Forall (fun xt => old_bound <= fst (fst xt)) assignments).
  { apply Forall_forall. intros [x w] Member. simpl.
    assert (InSlots : In x slots).
    { rewrite <- Vars. apply in_map_iff. exists (x, w). auto. }
    apply Forall_forall with (x := x) in SlotRange; auto. lia. }
  assert (Values : Forall2 (fun x w => model x = w) slots ws).
  { unfold model.
    pose proof (hm_fact_extend_values assignments rho Unique) as V.
    rewrite Vars in V. unfold assignments in V.
    now rewrite hm_world_witness_values in V. }
  destruct (hm_fact_extension_preserves_closure B c env key rho assignments
    Fact Fresh) as (Clause & Env).
  change (marked_solution_clause model c = marked_solution_clause rho c) in Clause.
  rewrite <- Clause in Trace.
  destruct (hm_fact_trace_symbolic_lift B c env key Fact model
    (solution_environment rho env) typ ws slots Trace Env Values)
    as (u & Choice & SymbolicTrace & Value).
  assert (E : u = symbolic).
  { eapply hm_linear_trace_type_unique; [exact Shape|exact SymbolicTrace|].
    eapply hm_layout_fact_trace. exact Layout. }
  subst u. exists assignments. split; [exact Vars|].
  split.
  - unfold assignments. now apply hm_world_witness_assignments_scoped.
  - change (scoped_instance model /\ same_below old_bound model rho /\
      subst_logical model symbolic = typ /\
      (forall x, In x (hm_fact_closure_support c env) -> model x = rho x)).
    split.
    + unfold model. apply hm_constraint_extend_scoped; [exact Scoped|].
      unfold assignments. now apply hm_world_witness_assignments_scoped.
    + split.
      * unfold model. now apply hm_constraint_extend_same_below.
      * split; [exact Value|].
        intros x Support. unfold model. apply hm_constraint_extend_outside.
        now apply Fresh.
Qed.

(** Для фиксированного символического целевого типа тот же результат
    непосредственно даёт модель уравнения узла переменной. Ограничение
    старого типа по ID необходимо для сохранения его образа. *)
Corollary hm_linear_layout_ranked_equation :
    forall h r n level ctx B (env : environment B) c key rho target
      old_bound start stop slots symbolic,
    hm_layout_linear_fact key env c ->
    scoped_instance rho ->
    old_bound <= start -> ids_below old_bound target ->
    (forall x, In x (hm_fact_closure_support c env) -> fst x < start) ->
    hm_layout_fact c env key start level = Some (stop, slots, symbolic) ->
    ranked_uniform_back h r n level ctx B (solution_environment rho env)
      (marked_solution_clause rho c) hm_binding
      (Con (EVar key) (subst_logical rho target)) ->
    exists model,
      scoped_instance model /\ same_below old_bound model rho /\
      equations_model model [(target, symbolic)] /\
      (forall x, In x (hm_fact_closure_support c env) -> model x = rho x).
Proof.
  intros h r n level ctx B env c key rho target old_bound start stop slots
    symbolic Shape Scoped Old TargetBound Bound Layout Back.
  destruct (hm_linear_layout_ranked_model h r n level ctx B env c key rho
    (subst_logical rho target) old_bound start stop slots symbolic Shape Scoped
    Old Bound Layout Back) as
    (assignments & Slots & ScopedTable & Model & Same & Value & Preserved).
  exists (hm_constraint_extend assignments rho).
  split; [exact Model|]. split; [exact Same|]. split.
  - unfold equations_model. constructor; [|constructor]. simpl.
    rewrite (subst_logical_same_below old_bound (hm_constraint_extend assignments rho)
      rho target TargetBound Same).
    now symmetry.
  - exact Preserved.
Qed.

(** В пустом стеке layout свободной переменной невозможен для любого
    индекса. Это структурная граница тотальности: ground-грамматика
    допускает несвязанные индексы, поэтому без отдельной обработки ошибки
    нельзя утверждать безусловное существование layout для всех её термов. *)
Lemma hm_empty_stack_variable_has_no_layout :
    forall i typ start level out,
    ~ hm_layout_expr [] (hvar (hm_index i)) typ start level out.
Proof.
  intros i typ start level out Layout.
  destruct Layout as [cost Layout].
  inversion Layout; subst; simpl in *; try discriminate.
  all: try match goal with
       | E : nth_error [] ?j = Some _ |- _ => destruct j; discriminate
       end.
  all: match goal with
       | E : _ ++ _ :: _ = [] |- _ =>
           destruct prefix; discriminate
       end.
Qed.
