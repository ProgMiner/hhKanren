From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsLinear HM.Constraints.HMConstraintsWitness
  HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalReplay.
Require Import Unification.Unification
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Однозначность синтаксических данных layout

    В этом файле не предполагаются существование чистого вывода,
    продуктивность поиска или главный ответ. *)

(** Кодирование индекса де Брейна инъективно. *)
Lemma hm_layout_index_injective : forall i j,
    hm_index i = hm_index j -> i = j.
Proof.
  induction i as [|i IH]; intros [|j] E;
    cbn [hm_index hzero hsucc] in E; try discriminate; auto.
  inversion E. f_equal. now apply IH.
Qed.

(** Элемент сразу после префикса выбирается по длине этого префикса. *)
Lemma hm_layout_nth_after_prefix :
    forall (A : Type) (prefix : list A) x tail,
    nth_error (prefix ++ x :: tail) (length prefix) = Some x.
Proof.
  intros A prefix. induction prefix; intros x tail; simpl; auto.
Qed.

(** Два разреза одного списка на одной позиции имеют один элемент и
    одинаковый суффикс; равенство функций или доказательств не требуется. *)
Lemma hm_layout_split_unique :
    forall (A : Type) (left right : list A) x y xs ys,
    length left = length right ->
    left ++ x :: xs = right ++ y :: ys -> x = y /\ xs = ys.
Proof.
  intros A left. induction left as [|a left IH];
    intros [|b right] x y xs ys Length Equal; simpl in *;
    try discriminate.
  - now inversion Equal.
  - injection Equal as Head Tail.
    exact (IH right x y xs ys ltac:(lia) Tail).
Qed.

(** Структурная лексическая связность не проверяет разрешимость типовых
    уравнений, подстановку или выводимость. Для фактного кадра она всё же
    требует указанную линейную форму схемы. Закон раскрывается только в
    собственном старом хвосте.
    В λ требуется связность при произвольном символическом типе параметра,
    поскольку его конкретный слот выбирается позже. *)
Inductive hm_layout_wellscoped :
    list hm_constraint_frame -> runtime_term -> Prop :=
| hm_ws_int : forall stack, hm_layout_wellscoped stack hint
| hm_ws_bool : forall stack, hm_layout_wellscoped stack hbool
| hm_ws_mono : forall stack i u,
    nth_error stack i = Some (hm_cmono u) ->
    hm_layout_wellscoped stack (hvar (hm_index i))
| hm_ws_scheme : forall stack i key c,
    nth_error stack i = Some (hm_cfact key c) ->
    hm_layout_linear_fact key (marked_env c) (marked_body c) ->
    hm_layout_wellscoped stack (hvar (hm_index i))
| hm_ws_law : forall prefix older i value,
    length prefix = i ->
    hm_layout_wellscoped older value ->
    hm_layout_wellscoped (prefix ++ hm_claw value :: older)
      (hvar (hm_index i))
| hm_ws_lambda : forall stack body,
    (forall arg, hm_layout_wellscoped (hm_cmono arg :: stack) body) ->
    hm_layout_wellscoped stack (hlam body)
| hm_ws_apply : forall stack f x,
    hm_layout_wellscoped stack f -> hm_layout_wellscoped stack x ->
    hm_layout_wellscoped stack (happ f x)
| hm_ws_pair : forall stack x y,
    hm_layout_wellscoped stack x -> hm_layout_wellscoped stack y ->
    hm_layout_wellscoped stack (hpair x y)
| hm_ws_let : forall stack value body,
    hm_layout_wellscoped stack value ->
    hm_layout_wellscoped (hm_claw value :: stack) body ->
    hm_layout_wellscoped stack (hlet value body).

(** Любое структурно связное выражение имеет layout для произвольных
    целевого FOHH-терма, начальной границы и уровня. Совместность
    полученной системы уравнений не предполагается и не утверждается. *)
Theorem hm_wellscoped_layout_exists :
    forall stack e, hm_layout_wellscoped stack e ->
    forall typ start level, exists out,
      hm_layout_expr stack e typ start level out.
Proof.
  intros stack e Scope. induction Scope; intros typ start level.
  - eexists. apply hm_layout_int.
  - eexists. apply hm_layout_bool.
  - eexists. eapply hm_layout_mono. exact H.
  - destruct (hm_layout_linear_fact_total _ _ _ _ start level H0)
      as (stop & slots & u & Run).
    eexists. eapply hm_layout_scheme; eauto.
  - destruct (IHScope typ start level) as [out Layout].
    exists out. eapply hm_layout_law; eauto.
  - destruct (H0 (LVar (start, level)) (LVar (S start, level))
      (S (S start)) (S level)) as [inner Layout].
    eexists. eapply hm_layout_lambda. exact Layout.
  - destruct (IHScope1 (tarrow (LVar (start, level)) typ) (S start) level)
      as [left Left].
    destruct (IHScope2 (LVar (start, level)) (hm_layout_stop left) level)
      as [right Right].
    eexists. eapply hm_layout_apply; eauto.
  - destruct (IHScope1 (LVar (start, level)) (S (S start)) level)
      as [left Left].
    destruct (IHScope2 (LVar (S start, level)) (hm_layout_stop left) level)
      as [right Right].
    eexists. eapply hm_layout_pair; eauto.
  - destruct (IHScope1 (LVar (start, S level)) (S start) (S level))
      as [first First].
    destruct (IHScope2 typ (hm_layout_stop first) (S level))
      as [second Second].
    eexists. eapply hm_layout_let; eauto.
Qed.

(** У одного выражения, стека, типа и границ не может быть двух разных
    структурных результатов; это не утверждает существование layout. *)
Theorem hm_layout_expr_deterministic :
    forall stack e typ start level out,
    hm_layout_expr stack e typ start level out ->
    forall out', hm_layout_expr stack e typ start level out' -> out = out'.
Proof.
  intros stack e typ start level out Layout.
  induction Layout using hm_layout_expr_ind; intros out' [cost Other];
    inversion Other; subst;
    cbn [hint hbool hvar hlam happ hpair hlet] in *;
    try discriminate; try congruence.
  all: repeat match goal with
       | E : hm_index ?i = hm_index ?j |- _ =>
           apply hm_layout_index_injective in E; subst
       end.
  all: try congruence.
  all: try match goal with
       | E : nth_error (?pre ++ ?x :: ?tail) (length ?pre) = Some ?y |- _ =>
           rewrite hm_layout_nth_after_prefix in E; discriminate
       end.
  - rewrite H in H3. inversion H3; subst.
    rewrite H1 in H6. inversion H6. reflexivity.
  - destruct (hm_layout_split_unique _ prefix0 prefix
      (hm_claw value0) (hm_claw value) older0 older H1 H0) as [E Tail].
    inversion E; subst. apply IHLayout. eexists; eassumption.
  - specialize (IHLayout _ ltac:(eexists; eassumption)). now subst.
  - specialize (IHLayout1 _ ltac:(eexists; eassumption)). subst left0.
    specialize (IHLayout2 _ ltac:(eexists; eassumption)). now subst.
  - specialize (IHLayout1 _ ltac:(eexists; eassumption)). subst left0.
    specialize (IHLayout2 _ ltac:(eexists; eassumption)). now subst.
  - specialize (IHLayout1 _ ltac:(eexists; eassumption)). subst first0.
    specialize (IHLayout2 _ ltac:(eexists; eassumption)). now subst.
Qed.

(** Структурная связность определяет единственный layout с точными
    приватными ID, а не только с точностью до переименования. *)
Corollary hm_wellscoped_layout_unique :
    forall stack e typ start level,
    hm_layout_wellscoped stack e ->
    exists! out, hm_layout_expr stack e typ start level out.
Proof.
  intros stack e typ start level Scope.
  destruct (hm_wellscoped_layout_exists stack e Scope typ start level)
    as [out Layout].
  exists out. split; [exact Layout|].
  intros other Other. symmetry. eapply hm_layout_expr_deterministic; eauto.
Qed.

(** Все слоты полного layout имеют различные числовые ID и лежат в
    полуоткрытом интервале от исходной до итоговой границы, независимо
    от уровней отдельных подвыражений и раскрытий [let]. *)
Lemma hm_layout_expr_fresh_slots :
    forall stack e typ start level out,
    hm_layout_expr stack e typ start level out ->
    NoDup (map fst (hm_layout_slots out)) /\
    Forall (fun x => start <= fst x < hm_layout_stop out)
      (hm_layout_slots out).
Proof.
  intros stack e typ start level out Layout.
  destruct (hm_layout_expr_segment _ _ _ _ _ _ Layout) as [End IDs].
  split.
  - rewrite IDs. apply seq_NoDup.
  - apply Forall_forall. intros x Member.
    assert (InIDs : In (fst x) (map fst (hm_layout_slots out))).
    { now apply in_map. }
    rewrite IDs in InIDs. apply in_seq in InIDs. lia.
Qed.

(** Все символические фактные кадры стека имеют линейную одноатомную
    форму; мономорфные и законные кадры здесь отдельно не ограничиваются. *)
Definition hm_layout_stack_linear (stack : list hm_constraint_frame) : Prop :=
  forall key c, In (hm_cfact key c) stack ->
    hm_layout_linear_fact key (marked_env c) (marked_body c).

(** Интерфейс перехода от заданного чистого рангового вывода в
    согласованном лексическом стеке к структурной связности. Здесь это
    определение высказывания; его реализация доказывается отдельно в
    [hm_clean_layout_scope_from_observation]. Ни успешность поиска, ни
    готовый ответ [rule] не входят в условие. *)
Definition hm_clean_layout_scope_contract : Prop :=
  forall h r n level rho names frames old e actual,
    scoped_instance rho ->
    hm_constraint_stack rho names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression e ->
    ranked_uniform h r n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 e (hm_names names) actual)) ->
    hm_layout_wellscoped frames e.

(** Если независимый мост от чистого вывода к структурной связности
    установлен, получаем существующий единственный layout. Сама эта
    лемма не утверждает совместности его уравнений с выводом. *)
Theorem hm_clean_proof_canonical_layout_conditional :
    hm_clean_layout_scope_contract ->
    forall h r n level rho names frames old e actual target start,
    scoped_instance rho ->
    hm_constraint_stack rho names frames old ->
    hm_lexical_stack names old ->
    hm_layout_stack_linear frames ->
    hm_ground_expression e ->
    ranked_uniform h r n level
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 e (hm_names names) actual)) ->
    exists! out, hm_layout_expr frames e target start level out.
Proof.
  intros Contract h r n level rho names frames old e actual target start
    Scoped Stack Lexical Linear Ground Derivation.
  apply hm_wellscoped_layout_unique.
  eapply Contract; eauto.
Qed.

(** Обратная цепочка по действительному мономорфному атомарному
    связыванию возвращает в точности образ сохранённого символического
    типа; дополнительных предположений об образах [rho] не требуется. *)
Lemma hm_layout_mono_back_type :
    forall h r n level ctx c key rho typ actual,
    hm_constraint_mono_closure rho key typ c ->
    ranked_uniform_back h r n level ctx (marked_binders c) (marked_env c)
      (marked_body c) hm_binding (Con (EVar key) actual) ->
    actual = instance rho typ.
Proof.
  intros h r n level ctx c key rho typ actual (head & Body & Head) Back.
  rewrite Body in Back.
  destruct (hm_fact_back_world_trace h r n level ctx (marked_binders c)
    (marked_env c) (MDAtom hm_binding head) key actual I Back)
    as (ws & Trace & Levels).
  simpl in Trace. destruct Trace as [_ [_ Eq]].
  rewrite Head in Eq. now inversion Eq.
Qed.

(** Для мономорфной переменной тот же фиксированный layout сразу
    моделируется исходной scoped-подстановкой, без новых слотов. *)
Theorem hm_layout_mono_actual_model :
    forall h r n level ctx c key rho typ target stack i start,
    scoped_instance rho -> hm_constraint_mono_closure rho key typ c ->
    nth_error stack i = Some (hm_cmono typ) ->
    ranked_uniform_back h r n level ctx (marked_binders c) (marked_env c)
      (marked_body c) hm_binding (Con (EVar key) (instance rho target)) ->
    exists out,
      hm_layout_expr stack (hvar (hm_index i)) target start level out /\
      hm_layout_work out = [(target, typ)] /\
      hm_layout_slots out = [] /\
      equations_model rho (hm_layout_work out).
Proof.
  intros h r n level ctx c key rho typ target stack i start
    Scoped Mono At Back.
  pose proof (hm_layout_mono_back_type h r n level ctx c key rho typ
    (instance rho target) Mono Back) as Eq.
  exists {| hm_layout_stop := start; hm_layout_slots := [];
            hm_layout_work := [(target, typ)] |}.
  split; [now apply hm_layout_mono|].
  simpl. repeat split; auto.
  unfold equations_model. constructor; [exact Eq|constructor].
Qed.

(** Одна фиксированная линейная схема задаёт одну и ту же систему
    переменной для всех scoped-подстановок и всех их чистых обратных
    выводов. Выделенная таблица может зависеть от вывода, но её список
    ключей — заранее вычисленные слоты layout. *)
Theorem hm_layout_scheme_all_clean_backchains :
    forall stack i target key c start level stop slots symbolic old_bound,
    nth_error stack i = Some (hm_cfact key c) ->
    hm_layout_linear_fact key (marked_env c) (marked_body c) ->
    old_bound <= start -> ids_below old_bound target ->
    (forall x, In x (hm_fact_closure_support (marked_body c) (marked_env c)) ->
      fst x < start) ->
    hm_layout_fact (marked_body c) (marked_env c) key start level =
      Some (stop, slots, symbolic) ->
    exists out,
      hm_layout_expr stack (hvar (hm_index i)) target start level out /\
      hm_layout_slots out = slots /\ hm_layout_work out = [(target, symbolic)] /\
      forall h r n ctx rho, scoped_instance rho ->
        ranked_uniform_back h r n level ctx (marked_binders c)
          (solution_environment rho (marked_env c))
          (marked_solution_clause rho (marked_body c)) hm_binding
          (Con (EVar key) (instance rho target)) ->
        exists assignments,
          map fst assignments = slots /\
          Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) assignments /\
          scoped_instance (hm_constraint_extend assignments rho) /\
          same_below old_bound (hm_constraint_extend assignments rho) rho /\
          equations_model (hm_constraint_extend assignments rho)
            (hm_layout_work out).
Proof.
  intros stack i target key c start level stop slots symbolic old_bound
    At Shape Old Below Bound Layout.
  exists {| hm_layout_stop := stop; hm_layout_slots := slots;
            hm_layout_work := [(target, symbolic)] |}.
  split; [eapply hm_layout_scheme; eauto|].
  split; [reflexivity|]. split; [reflexivity|].
  intros h r n ctx rho Scoped Back.
  destruct (hm_linear_layout_ranked_model h r n level ctx (marked_binders c)
    (marked_env c) (marked_body c) key rho (instance rho target)
    old_bound start stop slots symbolic Shape Scoped Old Bound Layout Back)
    as (assignments & Slots & Table & Model & Same & Value & Preserved).
  exists assignments. split; [exact Slots|]. split; [exact Table|].
  split; [exact Model|]. split; [exact Same|].
  unfold equations_model. simpl. constructor; [|constructor]. simpl.
  rewrite (instance_same_below old_bound (hm_constraint_extend assignments rho)
    rho target Below Same). now symmetry.
Qed.
