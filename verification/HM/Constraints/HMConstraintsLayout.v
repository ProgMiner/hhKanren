From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalEnvironment
  HM.Lexical.HMLexicalSuppliedFrames HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsWitness.
Require Import Unification.UnificationEquations.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas.

(** * Структурное расположение слотов фактной схемы

    Этот слой строит единственный результат при заданных исходной схеме,
    окружении, границе и уровне. Раскладка (layout) назначает
    символические слоты; она не выбирает термы, которыми фактический
    вывод открывает кванторы. Для выражения раскладка дополнительно
    записывает уравнения, а модель — отдельная подстановка, которая
    должна их удовлетворять. Однозначность раскладки схемы сама по себе
    не даёт ни раскладки всего выражения, ни модели, ни главности. *)

(** ** Линейные фактные схемы и интервалы их слотов *)

(** Линейная схема состоит из конечного телескопа [forall] и одного
    атома [binding]. Конъюнкция здесь не принимается: разные её ветви
    могут задавать несравнимые результаты. Это ограничение формы одной
    программной формулы, а не запрет повторных обращений к переменной
    выражения. *)
Definition hm_layout_linear_fact {B} (key : variable)
    (env : environment B) (c : marked_clause B) : Prop :=
  hm_linear_environment_keyed false key env c.

(** Перевод предоставленного телескопа даёт линейный факт для любого
    окружения: его eigen-ключ записан непосредственно в голове. *)
Lemma hm_layout_supplied_binding_translate :
    forall B (c : RuleFormulas.clause B) key (env : environment B),
    hm_supplied_binding key c ->
    hm_layout_linear_fact key env (marked_translate_clause c).
Proof.
  intros B c. induction c; intros key env Shape; simpl in *;
    try contradiction.
  - destruct Shape as [-> [typ ->]]. split; [reflexivity|].
    eexists. reflexivity.
  - intros w. now apply IHc.
Qed.

(** Вычисление телескопа резервирует по одному ID на каждый [forall],
    включая вакуумный; уровень каждого слота равен уровню мира открытия.
    Выходной тип — раскрытый символический терм полной алгебры FOHH. *)
Fixpoint hm_layout_fact {B} (c : marked_clause B) :
    environment B -> variable -> nat -> nat ->
    option (nat * list variable * runtime_term) :=
  match c in marked_clause C return
      environment C -> variable -> nat -> nat ->
      option (nat * list variable * runtime_term) with
  | MDAtom p head => fun env key start level =>
      if Nat.eq_dec p hm_binding then
        match apply_bound_env env head with
        | Con (EVar k) typ =>
            if variable_eq_dec k key then Some (start, [], typ) else None
        | _ => None
        end
      else None
  | MDForall body => fun env key start level =>
      let slot := (start, level) in
      match hm_layout_fact body (extend_environment (LVar slot) env)
          key (S start) level with
      | Some (stop, slots, typ) => Some (stop, slot :: slots, typ)
      | None => None
      end
  | _ => fun _ _ _ _ => None
  end.

(** Число внешних кванторов фактной схемы не зависит от окружения. *)
Fixpoint hm_layout_fact_depth {B} (c : marked_clause B) : nat :=
  match c with
  | MDForall body => S (hm_layout_fact_depth body)
  | _ => 0
  end.

(** Успешное раскрытие выделяет ровно по слоту на внешний квантор,
    включая вакуумные кванторы. *)
Lemma hm_layout_fact_length :
    forall B (c : marked_clause B) env key start level stop slots typ,
    hm_layout_fact c env key start level = Some (stop, slots, typ) ->
    length slots = hm_layout_fact_depth c.
Proof.
  intros B c. induction c; intros env key start level stop slots typ Run;
    cbn [hm_layout_fact hm_layout_fact_depth] in Run |- *; try discriminate.
  - destruct (Nat.eq_dec n hm_binding); [|discriminate].
    destruct (apply_bound_env env t) as [x|x|x|k|a b]; try discriminate.
    destruct a as [z|k|z|tag|u v]; try discriminate.
    destruct (variable_eq_dec k key); [|discriminate].
    inversion Run. reflexivity.
  - destruct (hm_layout_fact c (extend_environment (LVar (start, level)) env)
      key (S start) level) as [[[next tail] result]|] eqn:Inner;
      try discriminate.
    inversion Run; subst. simpl. f_equal.
    exact (IHc _ _ _ _ _ _ _ Inner).
Qed.

(** Линейная форма является частным случаем ранее использованной фактной
    грамматики, но не наоборот. *)
Lemma hm_layout_linear_is_fact :
    forall B (c : marked_clause B) env key,
    hm_layout_linear_fact key env c -> hm_lexical_fact_tree key env c.
Proof.
  intros B c. unfold hm_layout_linear_fact.
  induction c; intros env key Shape;
    cbn [hm_linear_environment_keyed hm_lexical_fact_tree] in *; auto;
    try contradiction.
Qed.

(** Успешное структурное раскрытие даёт именно фактную ветвь с трассой
    зарезервированных символических переменных. *)
Lemma hm_layout_fact_trace :
    forall B (c : marked_clause B) env key start level stop slots typ,
    hm_layout_fact c env key start level = Some (stop, slots, typ) ->
    hm_fact_witness_trace c env key typ (map LVar slots).
Proof.
  intros B c. induction c; intros env key start level stop slots typ Run;
    cbn [hm_layout_fact hm_fact_witness_trace] in *; try discriminate.
  - destruct (Nat.eq_dec n hm_binding) as [P|P]; [subst n|discriminate].
    destruct (apply_bound_env env t) as [x|x|x|k|a b] eqn:Head;
      try discriminate.
    destruct a as [z|k|z|tag|u v]; try discriminate.
    destruct (variable_eq_dec k key) as [K|K]; [subst k|discriminate].
    inversion Run; subst. simpl. repeat split; auto.
  - destruct (hm_layout_fact c (extend_environment (LVar (start, level)) env)
      key (S start) level) as [[[next tail] result]|] eqn:Inner;
      try discriminate.
    inversion Run; subst. simpl.
    exists (LVar (start, level)), (map LVar tail). split; [reflexivity|].
    eapply IHc. exact Inner.
Qed.

(** В линейной грамматике структурное раскрытие всегда успешно: даже
    вакуумный квантор получает собственный слот, а конкретная модель
    и успешность поиска здесь нигде не используются. *)
Lemma hm_layout_linear_fact_total :
    forall B (c : marked_clause B) env key start level,
    hm_layout_linear_fact key env c ->
    exists stop slots typ,
      hm_layout_fact c env key start level = Some (stop, slots, typ).
Proof.
  intros B c. unfold hm_layout_linear_fact.
  induction c; intros env key start level Shape;
    cbn [hm_linear_environment_keyed hm_layout_fact] in *; try contradiction.
  - destruct Shape as [P [typ Head]]. subst n.
    destruct (Nat.eq_dec hm_binding hm_binding); [|contradiction].
    rewrite Head. destruct (variable_eq_dec key key); [|contradiction].
    eauto.
  - destruct (IHc (extend_environment (LVar (start, level)) env) key
      (S start) level (Shape (LVar (start, level))))
      as (stop & slots & typ & Run).
    rewrite Run. eauto.
Qed.

(** Нумерация телескопа образует точный непрерывный интервал; уровень
    каждого слота фиксирован миром открытия, а не формой свидетеля. *)
Lemma hm_layout_fact_slot_range :
    forall B (c : marked_clause B) env key start level stop slots typ,
    hm_layout_fact c env key start level = Some (stop, slots, typ) ->
    stop = start + length slots /\
    map fst slots = seq start (length slots) /\
    Forall (fun x => snd x = level) slots.
Proof.
  intros B c. induction c; intros env key start level stop slots typ Run;
    cbn [hm_layout_fact] in Run; try discriminate.
  - destruct (Nat.eq_dec n hm_binding); [|discriminate].
    destruct (apply_bound_env env t) as [x|x|x|k|a b]; try discriminate.
    destruct a as [z|k|z|tag|u v]; try discriminate.
    destruct (variable_eq_dec k key); [|discriminate].
    inversion Run; subst. simpl. repeat split; auto.
  - destruct (hm_layout_fact c (extend_environment (LVar (start, level)) env)
      key (S start) level) as [[[next tail] result]|] eqn:Inner;
      try discriminate.
    inversion Run; subst.
    destruct (IHc _ _ _ _ _ _ _ Inner) as (End & IDs & Levels).
    simpl. split; [lia|]. split; [now rewrite IDs|].
    constructor; auto.
Qed.

(** Каждый выделенный ID лежит в полученном полуоткрытом интервале и
    никакой ID не выделяется дважды. *)
Lemma hm_layout_fact_slots_fresh :
    forall B (c : marked_clause B) env key start level stop slots typ,
    hm_layout_fact c env key start level = Some (stop, slots, typ) ->
    NoDup (map fst slots) /\
    Forall (fun x => start <= fst x < stop /\ snd x = level) slots.
Proof.
  intros B c env key start level stop slots typ Run.
  destruct (hm_layout_fact_slot_range B c env key start level stop slots typ Run)
    as (End & IDs & Levels).
  split.
  - rewrite IDs. apply seq_NoDup.
  - apply Forall_forall. intros x Member. split.
    + assert (I : In (fst x) (map fst slots)) by now apply in_map.
      rewrite IDs in I. apply in_seq in I. lia.
    + now apply Forall_forall with (x := x) in Levels.
Qed.

(** Фиксированные аргументы функции дают один и тот же результат при
    любом способе получения равенства вычисления. *)
Lemma hm_layout_fact_deterministic :
    forall B (c : marked_clause B) env key start level a b,
    hm_layout_fact c env key start level = Some a ->
    hm_layout_fact c env key start level = Some b -> a = b.
Proof. intros B c env key start level a b A B0. congruence. Qed.

(** ** Результаты раскладки и композиция сегментов *)

(** Результат структурного компонента layout: конечные уравнения, все
    выделенные слоты и следующая свободная граница. *)
Record hm_layout_result : Type := {
  hm_layout_stop : nat;
  hm_layout_slots : list variable;
  hm_layout_work : list equation
}.

(** Слоты компонента занимают ровно непрерывный интервал, начиная с
    переданной границы; уровни слотов могут различаться. *)
Definition hm_layout_segment (start : nat) (out : hm_layout_result) : Prop :=
  hm_layout_stop out = start + length (hm_layout_slots out) /\
  map fst (hm_layout_slots out) = seq start (length (hm_layout_slots out)).

(** Синтаксический комбинатор применения. Сначала резервируется общий
    аргументный тип, затем левая ветвь получает следующую границу, а правая
    начинается строго с границы, возвращённой левой. Колбэки являются
    структурными построителями подвыражений, а не выводами или моделями. *)
Definition hm_layout_application (result : runtime_term) (start level : nat)
    (function_part argument_part : runtime_term -> nat -> option hm_layout_result)
    : option hm_layout_result :=
  let arg := LVar (start, level) in
  match function_part (tarrow arg result) (S start) with
  | None => None
  | Some f =>
      match argument_part arg (hm_layout_stop f) with
      | None => None
      | Some x =>
          Some {| hm_layout_stop := hm_layout_stop x;
                  hm_layout_slots := (start, level) ::
                    hm_layout_slots f ++ hm_layout_slots x;
                  hm_layout_work := hm_layout_work f ++ hm_layout_work x |}
      end
  end.

(** При заданных результатах обеих ветвей комбинатор возвращает именно
    их конкатенацию с одним общим аргументным слотом. *)
Lemma hm_layout_application_compute :
    forall result start level f x lf lx,
    f (tarrow (LVar (start, level)) result) (S start) = Some lf ->
    x (LVar (start, level)) (hm_layout_stop lf) = Some lx ->
    hm_layout_application result start level f x =
      Some {| hm_layout_stop := hm_layout_stop lx;
              hm_layout_slots := (start, level) ::
                hm_layout_slots lf ++ hm_layout_slots lx;
              hm_layout_work := hm_layout_work lf ++ hm_layout_work lx |}.
Proof.
  intros result start level f x lf lx F X.
  unfold hm_layout_application. now rewrite F, X.
Qed.

(** Сегменты подвыражений с указанной синхронизацией дают единый
    непрерывный сегмент всего применения. *)
Lemma hm_layout_application_segment :
    forall start level lf lx,
    hm_layout_segment (S start) lf ->
    hm_layout_segment (hm_layout_stop lf) lx ->
    hm_layout_segment start
      {| hm_layout_stop := hm_layout_stop lx;
         hm_layout_slots := (start, level) ::
           hm_layout_slots lf ++ hm_layout_slots lx;
         hm_layout_work := hm_layout_work lf ++ hm_layout_work lx |}.
Proof.
  intros start level lf lx [FEnd FSlots] [XEnd XSlots].
  unfold hm_layout_segment. cbn [hm_layout_stop hm_layout_slots].
  cbn [length map seq]. rewrite length_app. split.
  - lia.
  - change (start :: map fst (hm_layout_slots lf ++ hm_layout_slots lx) =
      start :: seq (S start) (length (hm_layout_slots lf) +
        length (hm_layout_slots lx))).
    rewrite seq_app.
    f_equal. rewrite <- FEnd. rewrite map_app.
    now apply f_equal2.
Qed.

(** Резервирование одного слота непосредственно перед непрерывным
    сегментом сохраняет непрерывность и точную следующую границу. *)
Lemma hm_layout_segment_prepend :
    forall start level out,
    hm_layout_segment (S start) out ->
    hm_layout_segment start
      {| hm_layout_stop := hm_layout_stop out;
         hm_layout_slots := (start, level) :: hm_layout_slots out;
         hm_layout_work := hm_layout_work out |}.
Proof.
  intros start level out [End IDs].
  unfold hm_layout_segment. simpl. split; [lia|].
  now rewrite IDs.
Qed.

(** ** Раскладка выражений с точной стоимостью раскрытия *)

(** Структурный layout всех конструкторов ground-языка HM. Это отношение
    строится только по выражению и лексическим кадрам, без успешного
    поиска, модели или готового ответа [rule]. Использование закона
    раскрывает RHS в сохранённом хвосте; каждый раз строится новая копия.

    Само это определение не предполагает тотальности на несвязанных
    выражениях и ещё не обеспечивает направляющую главность. Однозначность
    и существование при структурной связности доказываются отдельно. *)
Inductive hm_layout_cost :
    list hm_constraint_frame -> runtime_term -> runtime_term ->
    nat -> nat -> hm_layout_result -> nat -> Prop :=
(** Целочисленная константа не раскрывает [rule]. *)
| hm_cost_int : forall stack typ start level,
    hm_layout_cost stack hint typ start level
      {| hm_layout_stop := start; hm_layout_slots := [];
         hm_layout_work := [(typ, tint)] |} 0
(** Булева константа не раскрывает [rule]. *)
| hm_cost_bool : forall stack typ start level,
    hm_layout_cost stack hbool typ start level
      {| hm_layout_stop := start; hm_layout_slots := [];
         hm_layout_work := [(typ, tbool)] |} 0
(** Мономорфный факт не добавляет стоимости. *)
| hm_cost_mono : forall stack i typ u start level,
    nth_error stack i = Some (hm_cmono u) ->
    hm_layout_cost stack (hvar (hm_index i)) typ start level
      {| hm_layout_stop := start; hm_layout_slots := [];
         hm_layout_work := [(typ, u)] |} 0
(** Линейный фактный телескоп не добавляет стоимости. *)
| hm_cost_scheme : forall stack i typ key c start level stop slots u,
    nth_error stack i = Some (hm_cfact key c) ->
    hm_layout_linear_fact key (marked_env c) (marked_body c) ->
    hm_layout_fact (marked_body c) (marked_env c) key start level =
      Some (stop, slots, u) ->
    hm_layout_cost stack (hvar (hm_index i)) typ start level
      {| hm_layout_stop := stop; hm_layout_slots := slots;
         hm_layout_work := [(typ, u)] |} 0
(** Обращение к закону имеет стоимость его точного сохранённого RHS. *)
| hm_cost_law : forall prefix older i value typ start level out cost,
    length prefix = i ->
    hm_layout_cost older value typ start level out cost ->
    hm_layout_cost (prefix ++ hm_claw value :: older)
      (hvar (hm_index i)) typ start level out cost
(** Абстракция наследует стоимость тела в открытом мире. *)
| hm_cost_lambda : forall stack body typ start level inner cost,
    hm_layout_cost (hm_cmono (LVar (start, level)) :: stack)
      body (LVar (S start, level)) (S (S start)) (S level) inner cost ->
    hm_layout_cost stack (hlam body) typ start level
      {| hm_layout_stop := hm_layout_stop inner;
         hm_layout_slots := (start, level) :: (S start, level) ::
           hm_layout_slots inner;
         hm_layout_work :=
           (typ, tarrow (LVar (start, level)) (LVar (S start, level))) ::
           hm_layout_work inner |} cost
(** Независимые ветви применения соединяются максимумом стоимостей. *)
| hm_cost_apply : forall stack f x typ start level left right a b,
    hm_layout_cost stack f (tarrow (LVar (start, level)) typ)
      (S start) level left a ->
    hm_layout_cost stack x (LVar (start, level))
      (hm_layout_stop left) level right b ->
    hm_layout_cost stack (happ f x) typ start level
      {| hm_layout_stop := hm_layout_stop right;
         hm_layout_slots := (start, level) ::
           hm_layout_slots left ++ hm_layout_slots right;
         hm_layout_work := hm_layout_work left ++ hm_layout_work right |}
      (Nat.max a b)
(** Для пары также берётся максимум двух ветвей. *)
| hm_cost_pair : forall stack x y typ start level left right a b,
    hm_layout_cost stack x (LVar (start, level))
      (S (S start)) level left a ->
    hm_layout_cost stack y (LVar (S start, level))
      (hm_layout_stop left) level right b ->
    hm_layout_cost stack (hpair x y) typ start level
      {| hm_layout_stop := hm_layout_stop right;
         hm_layout_slots := (start, level) :: (S start, level) ::
           hm_layout_slots left ++ hm_layout_slots right;
         hm_layout_work :=
           (typ, tpair (LVar (start, level)) (LVar (S start, level))) ::
           hm_layout_work left ++ hm_layout_work right |}
      (Nat.max a b)
(** Помеченное раскрытие [let] добавляет единицу к максимуму ветвей. *)
| hm_cost_let : forall stack value body typ start level first second a b,
    hm_layout_cost stack value (LVar (start, S level))
      (S start) (S level) first a ->
    hm_layout_cost (hm_claw value :: stack) body typ
      (hm_layout_stop first) (S level) second b ->
    hm_layout_cost stack (hlet value body) typ start level
      {| hm_layout_stop := hm_layout_stop second;
         hm_layout_slots := (start, S level) ::
           hm_layout_slots first ++ hm_layout_slots second;
         hm_layout_work := hm_layout_work first ++ hm_layout_work second |}
      (S (Nat.max a b)).


(** ** Стирание стоимости и индукция по выражению *)

(** Layout без явной стоимости — экзистенциальное стирание точного
    индекса стоимости; все остальные индексы, включая слоты, сохранены. *)
Definition hm_layout_expr stack value typ start level out : Prop :=
  exists cost, hm_layout_cost stack value typ start level out cost.

(** Целая константа порождает одно уравнение с [tint] и не выделяет слотов. *)
Lemma hm_layout_int : forall stack typ start level,
    hm_layout_expr stack hint typ start level
      {| hm_layout_stop := start; hm_layout_slots := [];
         hm_layout_work := [(typ, tint)] |}.
Proof.
  unfold hm_layout_expr in *.
  intros. repeat match goal with
  | H : exists _, _ |- _ => destruct H
  end. eauto using hm_layout_cost.
Qed.

(** Булева константа порождает одно уравнение с [tbool] без новых слотов. *)
Lemma hm_layout_bool : forall stack typ start level,
    hm_layout_expr stack hbool typ start level
      {| hm_layout_stop := start; hm_layout_slots := [];
         hm_layout_work := [(typ, tbool)] |}.
Proof.
  unfold hm_layout_expr in *.
  intros. repeat match goal with
  | H : exists _, _ |- _ => destruct H
  end. eauto using hm_layout_cost.
Qed.

(** Мономорфный кадр на позиции индекса даёт уравнение с его типом. *)
Lemma hm_layout_mono : forall stack i typ u start level,
    nth_error stack i = Some (hm_cmono u) ->
    hm_layout_expr stack (hvar (hm_index i)) typ start level
      {| hm_layout_stop := start; hm_layout_slots := [];
         hm_layout_work := [(typ, u)] |}.
Proof.
  unfold hm_layout_expr in *.
  intros. repeat match goal with
  | H : exists _, _ |- _ => destruct H
  end. eauto using hm_layout_cost.
Qed.

(** Линейная схема даёт уравнение с раскрытой головой и слоты телескопа. *)
Lemma hm_layout_scheme : forall stack i typ key c start level stop slots u,
    nth_error stack i = Some (hm_cfact key c) ->
    hm_layout_linear_fact key (marked_env c) (marked_body c) ->
    hm_layout_fact (marked_body c) (marked_env c) key start level =
      Some (stop, slots, u) ->
    hm_layout_expr stack (hvar (hm_index i)) typ start level
      {| hm_layout_stop := stop; hm_layout_slots := slots;
         hm_layout_work := [(typ, u)] |}.
Proof.
  unfold hm_layout_expr in *.
  intros. repeat match goal with
  | H : exists _, _ |- _ => destruct H
  end. eauto using hm_layout_cost.
Qed.

(** Обращение к закону использует layout его RHS в сохранённом хвосте. *)
Lemma hm_layout_law : forall prefix older i value typ start level out,
    length prefix = i ->
    hm_layout_expr older value typ start level out ->
    hm_layout_expr (prefix ++ hm_claw value :: older)
      (hvar (hm_index i)) typ start level out.
Proof.
  unfold hm_layout_expr in *.
  intros. repeat match goal with
  | H : exists _, _ |- _ => destruct H
  end. eauto using hm_layout_cost.
Qed.

(** Абстракция выделяет два слота и добавляет уравнение стрелочного типа. *)
Lemma hm_layout_lambda : forall stack body typ start level inner,
    hm_layout_expr (hm_cmono (LVar (start, level)) :: stack)
      body (LVar (S start, level)) (S (S start)) (S level) inner ->
    hm_layout_expr stack (hlam body) typ start level
      {| hm_layout_stop := hm_layout_stop inner;
         hm_layout_slots := (start, level) :: (S start, level) ::
           hm_layout_slots inner;
         hm_layout_work :=
           (typ, tarrow (LVar (start, level)) (LVar (S start, level))) ::
           hm_layout_work inner |}.
Proof.
  unfold hm_layout_expr in *.
  intros. repeat match goal with
  | H : exists _, _ |- _ => destruct H
  end. eauto using hm_layout_cost.
Qed.

(** Применение объединяет две ветви через общий слот типа аргумента. *)
Lemma hm_layout_apply : forall stack f x typ start level left right,
    hm_layout_expr stack f (tarrow (LVar (start, level)) typ)
      (S start) level left ->
    hm_layout_expr stack x (LVar (start, level))
      (hm_layout_stop left) level right ->
    hm_layout_expr stack (happ f x) typ start level
      {| hm_layout_stop := hm_layout_stop right;
         hm_layout_slots := (start, level) ::
           hm_layout_slots left ++ hm_layout_slots right;
         hm_layout_work := hm_layout_work left ++ hm_layout_work right |}.
Proof.
  unfold hm_layout_expr in *.
  intros. repeat match goal with
  | H : exists _, _ |- _ => destruct H
  end. eauto using hm_layout_cost.
Qed.

(** Пара выделяет два порта и уравнение типа пары для обеих ветвей. *)
Lemma hm_layout_pair : forall stack x y typ start level left right,
    hm_layout_expr stack x (LVar (start, level)) (S (S start)) level left ->
    hm_layout_expr stack y (LVar (S start, level))
      (hm_layout_stop left) level right ->
    hm_layout_expr stack (hpair x y) typ start level
      {| hm_layout_stop := hm_layout_stop right;
         hm_layout_slots := (start, level) :: (S start, level) ::
           hm_layout_slots left ++ hm_layout_slots right;
         hm_layout_work :=
           (typ, tpair (LVar (start, level)) (LVar (S start, level))) ::
           hm_layout_work left ++ hm_layout_work right |}.
Proof.
  unfold hm_layout_expr in *.
  intros. repeat match goal with
  | H : exists _, _ |- _ => destruct H
  end. eauto using hm_layout_cost.
Qed.

(** Для [let] layout значения строится до layout тела с новым законом. *)
Lemma hm_layout_let : forall stack value body typ start level first second,
    hm_layout_expr stack value (LVar (start, S level))
      (S start) (S level) first ->
    hm_layout_expr (hm_claw value :: stack) body typ
      (hm_layout_stop first) (S level) second ->
    hm_layout_expr stack (hlet value body) typ start level
      {| hm_layout_stop := hm_layout_stop second;
         hm_layout_slots := (start, S level) ::
           hm_layout_slots first ++ hm_layout_slots second;
         hm_layout_work := hm_layout_work first ++ hm_layout_work second |}.
Proof.
  unfold hm_layout_expr in *.
  intros. repeat match goal with
  | H : exists _, _ |- _ => destruct H
  end. eauto using hm_layout_cost.
Qed.

(** Индукция по стиранию стоимости: рекурсивные посылки предъявляются
    как прежние layout, не требуя выбора стоимости в [Type]. *)
Lemma hm_layout_expr_ind :
  forall (P : list hm_constraint_frame -> runtime_term -> runtime_term ->
      nat -> nat -> hm_layout_result -> Prop),
  (forall stack typ start level,
    P stack hint typ start level
      {| hm_layout_stop := start; hm_layout_slots := [];
         hm_layout_work := [(typ, tint)] |}) ->
  (forall stack typ start level,
    P stack hbool typ start level
      {| hm_layout_stop := start; hm_layout_slots := [];
         hm_layout_work := [(typ, tbool)] |}) ->
  (forall stack i typ u start level,
    nth_error stack i = Some (hm_cmono u) ->
    P stack (hvar (hm_index i)) typ start level
      {| hm_layout_stop := start; hm_layout_slots := [];
         hm_layout_work := [(typ, u)] |}) ->
  (forall stack i typ key c start level stop slots u,
    nth_error stack i = Some (hm_cfact key c) ->
    hm_layout_linear_fact key (marked_env c) (marked_body c) ->
    hm_layout_fact (marked_body c) (marked_env c) key start level =
      Some (stop, slots, u) ->
    P stack (hvar (hm_index i)) typ start level
      {| hm_layout_stop := stop; hm_layout_slots := slots;
         hm_layout_work := [(typ, u)] |}) ->
  (forall prefix older i value typ start level out,
    length prefix = i ->
    hm_layout_expr older value typ start level out ->
    P older value typ start level out ->
    P (prefix ++ hm_claw value :: older) (hvar (hm_index i))
      typ start level out) ->
  (forall stack body typ start level inner,
    hm_layout_expr (hm_cmono (LVar (start, level)) :: stack)
      body (LVar (S start, level)) (S (S start)) (S level) inner ->
    P (hm_cmono (LVar (start, level)) :: stack)
      body (LVar (S start, level)) (S (S start)) (S level) inner ->
    P stack (hlam body) typ start level
      {| hm_layout_stop := hm_layout_stop inner;
         hm_layout_slots := (start, level) :: (S start, level) ::
           hm_layout_slots inner;
         hm_layout_work :=
           (typ, tarrow (LVar (start, level)) (LVar (S start, level))) ::
           hm_layout_work inner |}) ->
  (forall stack f x typ start level left right,
    hm_layout_expr stack f (tarrow (LVar (start, level)) typ)
      (S start) level left ->
    P stack f (tarrow (LVar (start, level)) typ) (S start) level left ->
    hm_layout_expr stack x (LVar (start, level))
      (hm_layout_stop left) level right ->
    P stack x (LVar (start, level)) (hm_layout_stop left) level right ->
    P stack (happ f x) typ start level
      {| hm_layout_stop := hm_layout_stop right;
         hm_layout_slots := (start, level) ::
           hm_layout_slots left ++ hm_layout_slots right;
         hm_layout_work := hm_layout_work left ++ hm_layout_work right |}) ->
  (forall stack x y typ start level left right,
    hm_layout_expr stack x (LVar (start, level)) (S (S start)) level left ->
    P stack x (LVar (start, level)) (S (S start)) level left ->
    hm_layout_expr stack y (LVar (S start, level))
      (hm_layout_stop left) level right ->
    P stack y (LVar (S start, level)) (hm_layout_stop left) level right ->
    P stack (hpair x y) typ start level
      {| hm_layout_stop := hm_layout_stop right;
         hm_layout_slots := (start, level) :: (S start, level) ::
           hm_layout_slots left ++ hm_layout_slots right;
         hm_layout_work :=
           (typ, tpair (LVar (start, level)) (LVar (S start, level))) ::
           hm_layout_work left ++ hm_layout_work right |}) ->
  (forall stack value body typ start level first second,
    hm_layout_expr stack value (LVar (start, S level))
      (S start) (S level) first ->
    P stack value (LVar (start, S level)) (S start) (S level) first ->
    hm_layout_expr (hm_claw value :: stack) body typ
      (hm_layout_stop first) (S level) second ->
    P (hm_claw value :: stack) body typ
      (hm_layout_stop first) (S level) second ->
    P stack (hlet value body) typ start level
      {| hm_layout_stop := hm_layout_stop second;
         hm_layout_slots := (start, S level) ::
           hm_layout_slots first ++ hm_layout_slots second;
         hm_layout_work := hm_layout_work first ++ hm_layout_work second |}) ->
  forall stack value typ start level out,
    hm_layout_expr stack value typ start level out ->
    P stack value typ start level out.
Proof.
  intros P Cint Cbool Cmono Cscheme Claw Clambda Capply Cpair Clet
    stack value typ start level out [cost Cost].
  assert (Erase : forall stack value typ start level out cost,
    hm_layout_cost stack value typ start level out cost ->
    hm_layout_expr stack value typ start level out).
  { intros s v t n l o k H. exists k. exact H. }
  induction Cost; eauto 10.
Qed.

(** ** Фактные трассы, дерево ограничений и общий интервал слотов *)

(** Трасса выбранных специализаций порождает соответствующую фактную
    ветвь старой, стирающей слоты, системы ограничений. *)
Lemma hm_layout_trace_fact_choice :
    forall B (c : marked_clause B) env key typ witnesses,
    hm_fact_witness_trace c env key typ witnesses ->
    hm_constraint_fact B env c key typ.
Proof.
  intros B c. induction c; intros env key typ witnesses Trace;
    cbn [hm_fact_witness_trace] in Trace; try contradiction.
  - destruct Trace as [_ [P Head]]. subst n. now apply hm_cf_atom.
  - destruct Trace as (w & tail & E & Trace).
    eapply hm_cf_forall with (w := w).
    now apply IHc with (witnesses := tail).
  - destruct Trace as [Left|Right].
    + apply hm_cf_left. now apply IHc1 with (witnesses := witnesses).
    + apply hm_cf_right. now apply IHc2 with (witnesses := witnesses).
Qed.

(** Любой структурный layout после стирания точных слотов является
    деревом ранее введённой системы. Это только связь двух синтаксисов,
    не извлечение из чистого вывода и не теорема главности. *)
Theorem hm_layout_expr_erases_to_tree :
    forall stack e typ start level out,
    hm_layout_expr stack e typ start level out ->
    exists fresh,
      hm_constraint_tree stack e typ (hm_layout_work out) fresh.
Proof.
  intros stack e typ start level out Layout.
  induction Layout using hm_layout_expr_ind; cbn [hm_layout_work] in *.
  - exists []. constructor.
  - exists []. constructor.
  - exists []. now apply hm_ct_mono.
  - exists []. eapply hm_ct_fact; [exact H|].
    apply hm_layout_trace_fact_choice with (witnesses := map LVar slots).
    eapply hm_layout_fact_trace. exact H1.
  - destruct IHLayout as [fresh Tree]. exists fresh.
    eapply hm_ct_law; eauto.
  - destruct IHLayout as [fresh Tree].
    exists ((start, level) :: (S start, level) :: fresh).
    now apply hm_ct_lam.
  - destruct IHLayout1 as [fl Left]. destruct IHLayout2 as [fr Right].
    exists ((start, level) :: fl ++ fr). now apply hm_ct_app.
  - destruct IHLayout1 as [fl Left]. destruct IHLayout2 as [fr Right].
    exists ((start, level) :: (S start, level) :: fl ++ fr).
    now apply hm_ct_pair.
  - destruct IHLayout1 as [fl First]. destruct IHLayout2 as [fr Second].
    exists ((start, S level) :: fl ++ fr). now apply hm_ct_let.
Qed.

(** Все слоты любого построенного layout занимают единый непрерывный
    интервал. Уровни внутри интервала остаются теми, что заданы в
    соответствующих узлах λ, [let] и кванторного телескопа. *)
Theorem hm_layout_expr_segment :
    forall stack e typ start level out,
    hm_layout_expr stack e typ start level out ->
    hm_layout_segment start out.
Proof.
  intros stack e typ start level out Layout.
  induction Layout using hm_layout_expr_ind.
  - unfold hm_layout_segment. simpl. auto.
  - unfold hm_layout_segment. simpl. auto.
  - unfold hm_layout_segment. simpl. auto.
  - destruct (hm_layout_fact_slot_range _ _ _ _ _ _ _ _ _ H1)
      as [End [IDs Levels]].
    unfold hm_layout_segment. simpl. auto.
  - exact IHLayout.
  - pose proof (hm_layout_segment_prepend (S start) level inner IHLayout)
      as First.
    pose proof (hm_layout_segment_prepend start level _ First) as Second.
    exact Second.
  - now apply hm_layout_application_segment.
  - pose proof (hm_layout_application_segment (S start) level left right
      IHLayout1 IHLayout2) as First.
    pose proof (hm_layout_segment_prepend start level _ First) as Second.
    exact Second.
  - now apply hm_layout_application_segment.
Qed.
