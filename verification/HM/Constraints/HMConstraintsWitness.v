From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction.
Require Import Unification.Unification HM.Lexical.HMLexical.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import Rule.Derived.RuleDerivedGeneralization.

(** * Конечная трасса свидетелей фактной схемы

    В этой части не предполагается, что произвольная старая подстановка
    сюръективна или идемпотентна. Для каждой использованной универсальной
    специализации отдельно выделяется новая логическая переменная.
    Трасса — список runtime-термов, выбранных на одной фактной ветви;
    связанное имя под квантором открывается очередным свидетелем, а
    eigen-ключ головы остаётся фиксированным. *)

(** Список содержит только реально выбранные свидетели: конъюнкция
    проходит по одной ветви, универсальный квантор добавляет один терм. *)
Fixpoint hm_fact_witness_trace {B} (c : marked_clause B) :
    environment B -> variable -> runtime_term -> list runtime_term -> Prop :=
  match c in marked_clause C return
      environment C -> variable -> runtime_term -> list runtime_term -> Prop with
  | MDAtom p head => fun env key typ ws =>
      ws = [] /\ p = hm_binding /\
      instantiate env head = Con (EVar key) typ
  | MDForall body => fun env key typ ws =>
      exists w tail, ws = w :: tail /\
        hm_fact_witness_trace body (extend_environment w env) key typ tail
  | MDAnd a b => fun env key typ ws =>
      hm_fact_witness_trace a env key typ ws \/
      hm_fact_witness_trace b env key typ ws
  | MDImplies _ _ _ => fun _ _ _ _ => False
  end.

(** Любой конечный выбор фактной ветви имеет конечную трассу свидетелей. *)
Lemma hm_fact_choice_witness_trace :
    forall B (env : environment B) c key typ,
    hm_constraint_fact B env c key typ ->
    exists ws, hm_fact_witness_trace c env key typ ws.
Proof.
  intros B env c key typ Choice. induction Choice; simpl.
  - exists []. auto.
  - destruct IHChoice as [ws Trace].
    exists (w :: ws), w, ws. auto.
  - destruct IHChoice as [ws Trace]. exists ws. auto.
  - destruct IHChoice as [ws Trace]. exists ws. auto.
Qed.

(** Поточечное совпадение окружений достаточно для совпадения раскрытий;
    равенство функций и функциональная экстенсиональность не нужны. *)
Lemma hm_fact_instantiate_environment :
    forall B (t : term B) (left right : environment B),
    (forall b, left b = right b) ->
    instantiate left t = instantiate right t.
Proof.
  intros B t. induction t; intros left right Equal; simpl; auto.
  now rewrite (IHt1 left right Equal), (IHt2 left right Equal).
Qed.

(** Поднятие фиксированной трассы: модель сопоставляет каждой новой
    переменной соответствующий конкретный свидетель. Результат имеет
    символическую фактную ветвь с тем же образом типа. Условие на исходное
    окружение поточечно и не предполагает равенства функций. *)
Theorem hm_fact_trace_symbolic_lift :
    forall B (c : marked_clause B) (env : environment B) key,
    hm_lexical_fact_tree key env c ->
    forall model actual typ witnesses vars,
    hm_fact_witness_trace (marked_solution_clause model c)
      actual key typ witnesses ->
    (forall b, In b (clause_binder_support (erase_clause c)) ->
      instance model (env b) = actual b) ->
    Forall2 (fun x w => model x = w) vars witnesses ->
    exists symbolic,
      hm_constraint_fact B env c key symbolic /\
      hm_fact_witness_trace c env key symbolic (map LVar vars) /\
      instance model symbolic = typ.
Proof.
  intros B c. induction c; intros env key Shape model actual typ witnesses vars
    Trace Env Vars; cbn [marked_solution_clause hm_fact_witness_trace
      hm_lexical_fact_tree] in *; try contradiction.
  - destruct Shape as [P [u Head]]. subst n.
    destruct Trace as [W [_ Solved]]. subst witnesses.
    inversion Vars; subst vars.
    assert (E : instance model (instantiate env t) =
        instantiate actual (solution_term model t)).
    { rewrite <- instantiate_solution_term.
      apply instantiate_binder_support_agree.
      intros b Member. apply Env.
      now rewrite solution_term_binder_support in Member. }
    rewrite Head in E. simpl in E. rewrite Solved in E.
    inversion E. subst. exists u. split; [now apply hm_cf_atom|].
    split; [simpl; auto|reflexivity].
  - destruct Trace as (w & tail & -> & Trace).
    inversion Vars as [|x w' xs ws Eq Rest]; subst vars w' ws.
    destruct (IHc (extend_environment (LVar x) env) key
      (Shape (LVar x)) model (extend_environment w actual) typ tail xs)
      as (u & Choice & SymbolicTrace & Value); auto.
    { intros [b|] Member; simpl; auto.
      apply Env. now apply outer_binder_support_some. }
    exists u. split; [eapply hm_cf_forall; exact Choice|].
    split; [simpl; eauto|exact Value].
  - destruct Shape as [Left Right]. destruct Trace as [Trace|Trace].
    + destruct (IHc1 env key Left model actual typ witnesses vars
        Trace ltac:(intros b I; apply Env; apply in_or_app; now left)
        Vars) as (u & Choice & SymbolicTrace & Value).
      exists u. split; [now apply hm_cf_left|]. split; [now left|exact Value].
    + destruct (IHc2 env key Right model actual typ witnesses vars
        Trace ltac:(intros b I; apply Env; apply in_or_app; now right)
        Vars) as (u & Choice & SymbolicTrace & Value).
      exists u. split; [now apply hm_cf_right|]. split; [now right|exact Value].
Qed.

(** Свободные логические переменные только фактных ветвей. Для запретной
    формы с телом правила список не используется. *)
Fixpoint hm_fact_logical_support {B} (c : marked_clause B) : list variable :=
  match c with
  | MDAtom _ head => term_logical_support head
  | MDForall body => hm_fact_logical_support body
  | MDAnd a b => hm_fact_logical_support a ++ hm_fact_logical_support b
  | MDImplies _ _ _ => []
  end.

(** Образы терма совпадают, когда модели совпадают только на реально
    встречающихся в нём логических переменных. *)
Lemma hm_fact_instance_support :
    forall t rho sigma,
    (forall x, In x (term_logical_support t) -> rho x = sigma x) ->
    instance rho t = instance sigma t.
Proof.
  induction t; intros rho sigma Agree; simpl in *; try reflexivity.
  - apply Agree. auto.
  - f_equal; [apply IHt1|apply IHt2]; intros x Member; apply Agree;
      apply in_or_app; auto.
Qed.

(** То же свойство для формульного терма, включая связанные имена. *)
Lemma hm_fact_solution_term_support :
    forall B (t : term B) rho sigma,
    (forall x, In x (term_logical_support t) -> rho x = sigma x) ->
    solution_term rho t = solution_term sigma t.
Proof.
  intros B t. induction t; intros rho sigma Agree; simpl in *; try reflexivity.
  - now rewrite (Agree v (or_introl eq_refl)).
  - f_equal; [apply IHt1|apply IHt2]; intros x Member; apply Agree;
      apply in_or_app; auto.
Qed.

(** Схема целиком сохраняется при совпадении моделей на конечной
    синтаксической поддержке её фактных ветвей. *)
Lemma hm_fact_solution_clause_support :
    forall B (c : marked_clause B) env key,
    hm_lexical_fact_tree key env c ->
    forall rho sigma,
    (forall x, In x (hm_fact_logical_support c) -> rho x = sigma x) ->
    marked_solution_clause rho c = marked_solution_clause sigma c.
Proof.
  intros B c. induction c; intros env key Shape rho sigma Agree;
    cbn [hm_lexical_fact_tree hm_fact_logical_support
      marked_solution_clause] in *; try contradiction.
  - f_equal. now apply hm_fact_solution_term_support.
  - f_equal. apply (IHc (extend_environment (Cst 0) env) key);
      [apply Shape|exact Agree].
  - destruct Shape as [Left Right]. f_equal.
    + apply (IHc1 env key Left). intros x I. apply Agree, in_or_app. now left.
    + apply (IHc2 env key Right). intros x I. apply Agree, in_or_app. now right.
Qed.

(** Конечная поддержка замыкания учитывает лишь используемые связанные
    имена. Само окружение может иметь бесконечную область и неограниченные
    значения вне этого списка. *)
Definition hm_fact_closure_support {B} (c : marked_clause B)
    (env : environment B) : list variable :=
  hm_fact_logical_support c ++
  flat_map (fun b => term_logical_support (env b))
    (clause_binder_support (erase_clause c)).

(** Свежие назначения вне конечной поддержки не меняют ни схему, ни
    применяемые к ней значения исходного окружения. *)
Lemma hm_fact_extension_preserves_closure :
    forall B (c : marked_clause B) env key rho assignments,
    hm_lexical_fact_tree key env c ->
    (forall x, In x (hm_fact_closure_support c env) ->
      ~ In x (map fst assignments)) ->
    marked_solution_clause (hm_constraint_extend assignments rho) c =
      marked_solution_clause rho c /\
    (forall b, In b (clause_binder_support (erase_clause c)) ->
      instance (hm_constraint_extend assignments rho) (env b) =
        instance rho (env b)).
Proof.
  intros B c env key rho assignments Shape Fresh. split.
  - apply (hm_fact_solution_clause_support B c env key Shape).
    intros x Member. apply hm_constraint_extend_outside, Fresh.
    unfold hm_fact_closure_support. apply in_or_app. now left.
  - intros b Member. apply hm_fact_instance_support. intros x Used.
    apply hm_constraint_extend_outside, Fresh.
    unfold hm_fact_closure_support. apply in_or_app. right.
    apply in_flat_map. exists b. auto.
Qed.

(** Верхняя оценка уровней произвольного конечного FOHH-терма. *)
Fixpoint hm_fact_term_level (t : runtime_term) : nat :=
  match t with
  | LVar x | EVar x => snd x
  | BVar x => match x with end
  | Cst _ => 0
  | Con a b => Nat.max (hm_fact_term_level a) (hm_fact_term_level b)
  end.

(** Каждый конечный терм допустим на вычисленном для него уровне. *)
Lemma hm_fact_term_level_scoped : forall t,
    scoped_term (hm_fact_term_level t) t.
Proof.
  induction t as [x|x|x|c|a IHa b IHb]; simpl; try lia; try exact I.
  - destruct x.
  - split.
    + eapply scoped_term_mono; [apply Nat.le_max_l|exact IHa].
    + eapply scoped_term_mono; [apply Nat.le_max_r|exact IHb].
Qed.

(** Для каждого конкретного свидетеля выделяется новый ID, а уровень
    выбирается достаточно большим именно для этого свидетеля. *)
Fixpoint hm_fact_allocate (start : nat) (ws : list runtime_term) :
    list (variable * runtime_term) :=
  match ws with
  | [] => []
  | w :: tail =>
      ((start, hm_fact_term_level w), w) :: hm_fact_allocate (S start) tail
  end.

(** Выделенные ID не меньше начальной границы. *)
Lemma hm_fact_allocate_above : forall ws start x w,
    In (x, w) (hm_fact_allocate start ws) -> start <= fst x.
Proof.
  induction ws as [|a ws IH]; intros start x w Member; simpl in Member.
  - contradiction.
  - destruct Member as [E|Member].
    + inversion E. simpl. lia.
    + specialize (IH (S start) x w Member). lia.
Qed.

(** Выделенные переменные попарно различны; сравниваются полные пары
    идентификатора и уровня, но различие уже следует из разных ID. *)
Lemma hm_fact_allocate_unique : forall ws start,
    NoDup (map fst (hm_fact_allocate start ws)).
Proof.
  induction ws as [|a ws IH]; intros start; simpl; constructor.
  - intro Member. apply in_map_iff in Member.
    destruct Member as [[x w] [E Member]]. simpl in E. subst x.
    pose proof (hm_fact_allocate_above ws (S start)
      (start, hm_fact_term_level a) w Member). simpl in H. lia.
  - apply IH.
Qed.

(** Уже числовые ID выделенных переменных попарно различны, независимо
    от выбранных уровней. *)
Lemma hm_fact_allocate_unique_ids : forall ws start,
    NoDup (map (fun xt => fst (fst xt)) (hm_fact_allocate start ws)).
Proof.
  induction ws as [|a ws IH]; intros start; simpl; constructor.
  - intro Member. apply in_map_iff in Member.
    destruct Member as [[x w] [E Member]]. simpl in E.
    pose proof (hm_fact_allocate_above ws (S start) x w Member).
    lia.
  - apply IH.
Qed.

(** Все конкретные свидетели допустимы на уровнях выделенных переменных. *)
Lemma hm_fact_allocate_scoped : forall ws start,
    Forall (fun xt => scoped_term (snd (fst xt)) (snd xt))
      (hm_fact_allocate start ws).
Proof.
  induction ws as [|a ws IH]; intros start; simpl; constructor; auto.
  apply hm_fact_term_level_scoped.
Qed.

(** Проекция назначенных значений возвращает исходную конечную трассу. *)
Lemma hm_fact_allocate_values : forall ws start,
    map snd (hm_fact_allocate start ws) = ws.
Proof. induction ws; intros start; simpl; [reflexivity|now rewrite IHws]. Qed.

(** Для каждой позиции трассы расширенная модель возвращает назначенный
    конкретный терм за один проход подстановки. *)
Lemma hm_fact_extend_values : forall assignments rho,
    NoDup (map fst assignments) ->
    Forall2 (fun x w => hm_constraint_extend assignments rho x = w)
      (map fst assignments) (map snd assignments).
Proof.
  intros assignments rho Unique.
  assert (All : forall x w, In (x, w) assignments ->
      hm_constraint_extend assignments rho x = w).
  { intros. now apply hm_constraint_extend_lookup. }
  assert (Part : forall selected,
      (forall p, In p selected -> In p assignments) ->
      Forall2 (fun x w => hm_constraint_extend assignments rho x = w)
        (map fst selected) (map snd selected)).
  { induction selected as [|[x w] tail IH]; intros Included;
      simpl; constructor.
    - apply All, Included. now left.
    - apply IH. intros p I. apply Included. now right. }
  apply Part. auto.
Qed.

(** Конечная граница списка старых ID, не меньшая заданной границы. *)
Definition hm_fact_support_ceiling (n : nat) (xs : list variable) : nat :=
  fold_right Nat.max n (map fst xs).

(** Исходная граница не превосходит вычисленной границы. *)
Lemma hm_fact_support_ceiling_base : forall xs n,
    n <= hm_fact_support_ceiling n xs.
Proof.
  induction xs as [|x xs IH]; intros n.
  - unfold hm_fact_support_ceiling. simpl. lia.
  - unfold hm_fact_support_ceiling in *. simpl in *.
    specialize (IH n). lia.
Qed.

(** Каждый ID из конечной поддержки не превосходит её границы. *)
Lemma hm_fact_support_ceiling_member : forall xs n x,
    In x xs -> fst x <= hm_fact_support_ceiling n xs.
Proof.
  induction xs as [|a xs IH]; intros n x Member; simpl in Member.
  - contradiction.
  - unfold hm_fact_support_ceiling in *. simpl in *.
    destruct Member as [<-|Member]; [apply Nat.le_max_l|].
    specialize (IH n x Member). lia.
Qed.

(** Любая трасса имеет конкретное конечное scoped-расширение модели:
    новые ID не пересекают конечную поддержку и лежат за старой границей. *)
Theorem hm_fact_allocate_fresh_model :
    forall rho n support witnesses,
    scoped_instance rho ->
    exists model vars,
      scoped_instance model /\ same_below n model rho /\
      Forall2 (fun x w => model x = w) vars witnesses /\
      (forall x, In x support -> model x = rho x) /\
      NoDup vars /\ NoDup (map fst vars) /\
      Forall (fun x => n <= fst x) vars /\
      (forall x y, In x vars -> In y support -> fst y < fst x).
Proof.
  intros rho n support witnesses Scoped.
  set (start := S (hm_fact_support_ceiling n support)).
  set (assignments := hm_fact_allocate start witnesses).
  set (model := hm_constraint_extend assignments rho).
  exists model, (map fst assignments).
  assert (Above : forall x w, In (x, w) assignments -> n <= fst x).
  { intros x w I. unfold assignments in I.
    pose proof (hm_fact_allocate_above witnesses start x w I).
    unfold start in *. pose proof (hm_fact_support_ceiling_base support n). lia. }
  assert (Unique : NoDup (map fst assignments)).
  { unfold assignments. apply hm_fact_allocate_unique. }
  assert (Values : Forall (fun xt => scoped_term (snd (fst xt)) (snd xt))
      assignments).
  { unfold assignments. apply hm_fact_allocate_scoped. }
  split.
  - unfold model. now apply hm_constraint_extend_scoped.
  - split.
    + unfold model. apply hm_constraint_extend_same_below.
      apply Forall_forall. intros [x w] I. simpl. now apply Above with (w := w).
    + split.
      * unfold model. rewrite <- (hm_fact_allocate_values witnesses start).
        fold assignments. now apply hm_fact_extend_values.
      * split.
        -- intros x I. unfold model. apply hm_constraint_extend_outside.
           intro Member. apply in_map_iff in Member.
           destruct Member as [[y w] [E Member]]. simpl in E. subst y.
           unfold assignments in Member.
           pose proof (hm_fact_allocate_above witnesses start x w Member).
           pose proof (hm_fact_support_ceiling_member support n x I).
           unfold start in *. lia.
        -- split; [exact Unique|]. split.
           ++ unfold assignments. rewrite map_map.
              apply hm_fact_allocate_unique_ids.
           ++ split.
              ** apply Forall_forall. intros x I. apply in_map_iff in I.
                 destruct I as [[y w] [E Member]]. simpl in E. subst y.
                 now apply Above with (w := w).
              ** intros x y I Y. apply in_map_iff in I.
                 destruct I as [[z w] [E Member]]. simpl in E. subst z.
                 unfold assignments in Member.
                 pose proof (hm_fact_allocate_above witnesses start x w Member).
                 pose proof (hm_fact_support_ceiling_member support n y Y).
                 unfold start in *. lia.
Qed.

(** Основной конструктивный шаг: любая выбранная трасса конкретных
    свидетелей поднимается в исходную фактную схему через новые переменные.
    Изменяются только значения вне конечной поддержки схемы и значимых
    частей окружения; старые ID всех уровней сохраняются. *)
Theorem hm_fact_trace_fresh_lift :
    forall B (c : marked_clause B) (env : environment B) key rho n typ ws,
    hm_lexical_fact_tree key env c ->
    scoped_instance rho ->
    hm_fact_witness_trace (marked_solution_clause rho c)
      (solution_environment rho env) key typ ws ->
    exists model (vars : list variable) symbolic,
      scoped_instance model /\ same_below n model rho /\
      NoDup vars /\ NoDup (map fst vars) /\ Forall (fun x => n <= fst x) vars /\
      (forall x y, In x vars -> In y (hm_fact_closure_support c env) ->
        fst y < fst x) /\
      Forall2 (fun x w => model x = w) vars ws /\
      hm_constraint_fact B env c key symbolic /\
      hm_fact_witness_trace c env key symbolic (map LVar vars) /\
      instance model symbolic = typ /\
      (forall x, In x (hm_fact_closure_support c env) -> model x = rho x).
Proof.
  intros B c env key rho n typ ws Shape Scoped Trace.
  destruct (hm_fact_allocate_fresh_model rho n (hm_fact_closure_support c env)
    ws Scoped) as (model & vars & Model & Same & Witnesses & Preserved &
      Unique & UniqueIDs & Above & FreshSupport).
  assert (Clause : marked_solution_clause model c = marked_solution_clause rho c).
  { apply (hm_fact_solution_clause_support B c env key Shape).
    intros x Member. apply Preserved.
    unfold hm_fact_closure_support. apply in_or_app. now left. }
  assert (Env : forall b, In b (clause_binder_support (erase_clause c)) ->
      instance model (env b) = solution_environment rho env b).
  { intros b Member. unfold solution_environment. apply hm_fact_instance_support.
    intros x Used. apply Preserved.
    unfold hm_fact_closure_support. apply in_or_app. right.
    apply in_flat_map. exists b. auto. }
  rewrite <- Clause in Trace.
  destruct (hm_fact_trace_symbolic_lift B c env key Shape model
    (solution_environment rho env) typ ws vars Trace Env Witnesses)
    as (symbolic & Choice & SymbolicTrace & Value).
  exists model, vars, symbolic. repeat split; auto.
Qed.

(** Фактное дерево не содержит тел правил; это чисто синтаксическое
    условие не ограничивает термы в головах и значения кванторов. *)
Fixpoint hm_fact_no_rules {B} (c : marked_clause B) : Prop :=
  match c with
  | MDAtom _ _ => True
  | MDImplies _ _ _ => False
  | MDForall body => hm_fact_no_rules body
  | MDAnd a b => hm_fact_no_rules a /\ hm_fact_no_rules b
  end.

(** Каждое лексическое фактное дерево не содержит тел правил. *)
Lemma hm_fact_lexical_no_rules :
    forall B (c : marked_clause B) env key,
    hm_lexical_fact_tree key env c -> hm_fact_no_rules c.
Proof.
  intros B c. induction c; intros env key Shape;
    cbn [hm_lexical_fact_tree hm_fact_no_rules] in *; auto.
  - eapply IHc. apply (Shape (Cst 0)).
  - destruct Shape. split; eauto.
Qed.

(** Одновременная подстановка не добавляет тел правил в фактное дерево. *)
Lemma hm_fact_no_rules_solution :
    forall B (c : marked_clause B) rho,
    hm_fact_no_rules c -> hm_fact_no_rules (marked_solution_clause rho c).
Proof.
  intros B c. induction c; intros rho Shape;
    cbn [hm_fact_no_rules marked_solution_clause] in *; auto.
  - destruct Shape. split; auto.
Qed.

(** Обратный вывод по дереву без правил выбирает фактную ветвь даже без
    какой-либо гипотезы о прообразах его конкретных свидетелей. *)
Lemma hm_fact_no_rules_back_choice :
    forall h r n l ctx B (env : environment B) c key typ,
    hm_fact_no_rules c ->
    ranked_uniform_back h r n l ctx B env c hm_binding
      (Con (EVar key) typ) ->
    hm_constraint_fact B env c key typ.
Proof.
  intros h r n l ctx B env c key typ Shape Back.
  remember hm_binding as p eqn:P.
  remember (Con (EVar key) typ) as target eqn:T.
  revert key typ P T Shape.
  induction Back; intros key typ P T Shape; subst p t;
    cbn [hm_fact_no_rules] in Shape; try contradiction.
  - apply hm_cf_atom. assumption.
  - destruct Shape as [Left Right].
    apply hm_cf_left. eapply IHBack; eauto.
  - destruct Shape as [Left Right].
    apply hm_cf_right. eapply IHBack; eauto.
  - eapply hm_cf_forall. eapply IHBack; eauto.
Qed.

(** Полный фактный случай извлечения из настоящей обратной цепочки.
    Конкретные свидетели не обязаны быть образами старой [rho]; новая
    scoped-модель строится конструктивно из конечной трассы. *)
Theorem hm_fact_ranked_back_fresh_lift :
    forall h r n l ctx B (env : environment B) c key rho typ,
    hm_lexical_fact_tree key env c ->
    scoped_instance rho ->
    ranked_uniform_back h r n l ctx B (solution_environment rho env)
      (marked_solution_clause rho c) hm_binding (Con (EVar key) typ) ->
    forall old_bound,
    exists model (vars : list variable) symbolic,
      scoped_instance model /\ same_below old_bound model rho /\
      NoDup vars /\ NoDup (map fst vars) /\
      Forall (fun x => old_bound <= fst x) vars /\
      (forall x y, In x vars -> In y (hm_fact_closure_support c env) ->
        fst y < fst x) /\
      hm_constraint_fact B env c key symbolic /\
      hm_fact_witness_trace c env key symbolic (map LVar vars) /\
      instance model symbolic = typ /\
      (forall x, In x (hm_fact_closure_support c env) -> model x = rho x).
Proof.
  intros h r n l ctx B env c key rho typ Shape Scoped Back old_bound.
  assert (Free : hm_fact_no_rules (marked_solution_clause rho c)).
  { apply hm_fact_no_rules_solution. eapply hm_fact_lexical_no_rules; eauto. }
  pose proof (hm_fact_no_rules_back_choice h r n l ctx B
    (solution_environment rho env) (marked_solution_clause rho c)
    key typ Free Back) as Choice.
  destruct (hm_fact_choice_witness_trace _ _ _ _ _ Choice) as [ws Trace].
  destruct (hm_fact_trace_fresh_lift B c env key rho old_bound typ ws
    Shape Scoped Trace) as
    (model & vars & symbolic & Model & Same & Unique & UniqueIDs & Above &
      FreshSupport & Values & Symbolic & SymbolicTrace & Value & Preserved).
  exists model, vars, symbolic. repeat split; auto.
Qed.

(** Случай переменной с фактной схемой: из фактической обратной цепочки
    строится узел ограничений и его scoped-модель, совпадающая со старой
    на всей указанной границе. Трасса явно перечисляет все новые
    переменные специализации. При этом действующий конструктор
    [hm_ct_fact] записывает в собственный список [fresh] пустой список;
    для глобальной композиции нескольких ветвей потребуется отдельно
    учитывать эту трассу или усилить конструктор. *)
Theorem hm_fact_variable_constraint_from_back :
    forall h r n l ctx c key rho typ old_bound stack i,
    hm_lexical_fact_tree key (marked_env c) (marked_body c) ->
    scoped_instance rho -> ids_below old_bound typ ->
    nth_error stack i = Some (hm_cfact key c) ->
    ranked_uniform_back h r n l ctx (marked_binders c)
      (solution_environment rho (marked_env c))
      (marked_solution_clause rho (marked_body c)) hm_binding
      (Con (EVar key) (instance rho typ)) ->
    exists model (vars : list variable) symbolic,
      scoped_instance model /\ same_below old_bound model rho /\
      NoDup (map fst vars) /\ Forall (fun x => old_bound <= fst x) vars /\
      (forall x y, In x vars ->
        In y (hm_fact_closure_support (marked_body c) (marked_env c)) ->
        fst y < fst x) /\
      hm_fact_witness_trace (marked_body c) (marked_env c) key symbolic
        (map LVar vars) /\
      hm_constraint_tree stack (hvar (hm_index i)) typ [(typ, symbolic)] [] /\
      equations_model model [(typ, symbolic)] /\
      (forall x, In x (hm_fact_closure_support (marked_body c) (marked_env c)) ->
        model x = rho x).
Proof.
  intros h r n l ctx c key rho typ old_bound stack i
    Shape Scoped Below At Back.
  destruct (hm_fact_ranked_back_fresh_lift h r n l ctx (marked_binders c)
    (marked_env c) (marked_body c) key rho (instance rho typ)
    Shape Scoped Back old_bound) as
    (model & vars & symbolic & Model & Same & Unique & UniqueIDs & Above &
      FreshSupport & Choice & SymbolicTrace & Value & Preserved).
  exists model, vars, symbolic. split; [exact Model|].
  split; [exact Same|]. split; [exact UniqueIDs|]. split; [exact Above|].
  split; [exact FreshSupport|].
  split; [exact SymbolicTrace|].
  split; [eapply hm_ct_fact; eauto|].
  split; [|exact Preserved].
  unfold equations_model. constructor; [|constructor]. simpl.
  rewrite (instance_same_below old_bound model rho typ Below Same).
  symmetry. exact Value.
Qed.

(** Точный внешний интерфейс переноса RHS: удаляются только поздние
    связывания со свежими относительно сохранённого стека ключами;
    высота и ранг сохраняются буквально. Это определение обязательства,
    а не утверждение о его выполнении. *)
Definition hm_constraint_rhs_replay_contract : Prop :=
  forall h r n l rho later names old value typ,
    hm_ground_expression value ->
    hm_lexical_stack names old ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n l
      (later ++ old ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) typ)) ->
    ranked_uniform h r n l
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) typ)).

(** Доказанный лексический replay удовлетворяет в точности контракту
    слоя извлечения: дополнительные гипотезы и изменение высоты или
    ранга не вводятся. *)
Theorem hm_constraint_rhs_replay_verified :
    hm_constraint_rhs_replay_contract.
Proof.
  unfold hm_constraint_rhs_replay_contract.
  intros h r n l rho later names old value typ Ground Stack Later Derivation.
  eapply hm_ranked_typing_delete_later; eauto.
Qed.

(** Условный законный шаг раскрытия: только при явно переданном контракте
    настоящая посылка выбранного закона переносится в сохранённый стек.
    Ранг и высота посылки не увеличиваются, а её исходная высота строго
    меньше высоты обратной цепочки закона. *)
Lemma hm_constraint_law_replay_step :
    hm_constraint_rhs_replay_contract ->
    forall h r n l rho later names old B (env : environment B) c key p target,
    hm_lexical_stack names old ->
    (forall d, In d later ->
      exists k, ~ In k names /\
        hm_environment_keyed_tree k (marked_env d) (marked_body d)) ->
    hm_lexical_law names key env c ->
    ranked_uniform_back h r n l
      (later ++ old ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env c p target ->
    exists value w hb, hm_ground_expression value /\ hb < h /\
      p = hm_binding /\ target = Con (EVar key) w /\
      ranked_uniform hb r n l
        (old ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names names) w)).
Proof.
  intros Replay h r n l rho later names old B env c key p target
    Stack Later Law Back.
  destruct (hm_constraint_law_observe h r n l _ B env c p target Back names key
    Law) as (value & w & hb & Ground & Less & Pred & Target & RHS).
  exists value, w, hb. repeat split; auto.
  eapply Replay; eauto.
Qed.

(** В проверенной лексической грамматике сохранённый RHS переносится
    без условной гипотезы о replay. Построение модели его ограничений
    рассматривается далее в [HMConstraintsModelInduction]:
    для заданного layout и рангового вывода требуются ground-выражение,
    scoped-модель, согласованные наблюдательный и лексический стеки,
    линейность фактных кадров и указанные там границы целевого терма
    и поддержки чтения кадров. *)
Corollary hm_constraint_law_replay_verified :
    forall h r n l rho later names old B (env : environment B) c key p target,
    hm_lexical_stack names old ->
    (forall d, In d later ->
      exists k, ~ In k names /\
        hm_environment_keyed_tree k (marked_env d) (marked_body d)) ->
    hm_lexical_law names key env c ->
    ranked_uniform_back h r n l
      (later ++ old ++
        marked_solution_context rho (marked_translate_context hm_context))
      B env c p target ->
    exists value w hb, hm_ground_expression value /\ hb < h /\
      p = hm_binding /\ target = Con (EVar key) w /\
      ranked_uniform hb r n l
        (old ++ marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names names) w)).
Proof.
  intros. eapply hm_constraint_law_replay_step;
    [exact hm_constraint_rhs_replay_verified|eauto..].
Qed.
