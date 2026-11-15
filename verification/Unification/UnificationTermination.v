From Stdlib Require Import List Arith Lia Wellfounded Lexicographic_Product.
From Stdlib Require Import Relations.Relation_Operators.
Import ListNotations.
Require Import Terms Substitution.Substitution Substitution.SubstitutionWalk
  Unification.Unification
  Substitution.SubstitutionLower.

(** * Существование конечного поиска унификации

    Реляционное описание ещё не даёт результата для произвольного входа.
    Здесь для свежего нормализующегося состояния и ограниченного списка
    уравнений строится результат вместе с выводом спецификации. Он может быть
    как успешным состоянием, так и конечным отказом. *)
Module Type UnificationSearchAPI.
  (** При свежести, нормализации и ограниченности входа существует результат
      вместе с выводом реляционной спецификации унификации. *)
  Parameter unify_terminates : forall (work : list equation) (s : state),
    fresh_state s -> store_normalizes (store s) ->
    equations_below (next_id s) work ->
    {r : option state | unify work s r}.
  (** Извлечение вычисленного результата из пары с доказательством корректности. *)
  Definition unify_result (work : list equation) (s : state)
      (FS : fresh_state s) (SN : store_normalizes (store s))
      (B : equations_below (next_id s) work) : option state :=
    proj1_sig (unify_terminates work s FS SN B).
  (** Извлечённый результат удовлетворяет спецификации; доказательство берётся
      из сертификата, возвращаемого поиском. *)
  Parameter unify_result_correct : forall work s FS SN B,
    unify work s (unify_result work s FS SN B).
End UnificationSearchAPI.

(** Реализация ниже сначала обосновывает меру, затем использует её для
    построения сертифицированных рекурсивных вызовов. *)
Module UnificationSearchImplementation : UnificationSearchAPI.
(** Лексикографический порядок: сначала сравнивается число свободных корней,
    затем суммарный размер нормализованных оставшихся уравнений. Связывание
    уменьшает первую компоненту; удаление или разложение уменьшает вторую,
    если первая не уменьшилась. Для связывания нужно учесть выделяемые [lower]
    псевдонимы, поэтому далее строятся обратные отображения трасс выделения. *)
Definition unification_measure_lt (p q : nat * nat) : Prop :=
  slexprod nat nat lt lt p q.

(** Порядок меры вполне обоснован как лексикографическое произведение двух
    вполне обоснованных порядков на натуральных числах. *)
Lemma unification_measure_wf : well_founded unification_measure_lt.
Proof. apply wf_slexprod; apply Nat.lt_wf_0. Qed.

(** Вторая компонента считает размеры после применения одной подстановки ко
    всем сторонам оставшихся уравнений. Позже ею станет нормальная подстановка
    текущего хранилища: сырой размер не учитывал бы раскрытие записей
    логических переменных. *)
Fixpoint normalized_work_size (sigma : variable -> runtime_term)
    (work : list equation) : nat :=
  match work with
  | [] => 0
  | (a, b) :: rest =>
      term_size (instance sigma a) + term_size (instance sigma b) +
        normalized_work_size sigma rest
  end.

(** Удаление головного уравнения строго уменьшает размер: размер любого образа
    положителен. *)
Lemma normalized_work_drop : forall sigma a b todo,
    normalized_work_size sigma todo <
    normalized_work_size sigma ((a, b) :: todo).
Proof.
  intros; simpl; pose proof (term_size_positive (instance sigma a)); lia.
Qed.

(** Разложение двух пар уменьшает размер, удаляя два внешних конструктора;
    утверждение следует раскрытием размера и арифметикой. *)
Lemma normalized_work_decompose : forall sigma a b c d todo,
    normalized_work_size sigma ((a, c) :: (b, d) :: todo) <
    normalized_work_size sigma ((Con a b, Con c d) :: todo).
Proof. intros; simpl; lia. Qed.

(** Если переименованные новые корни без повторов включены в старые, но один
    старый корень отсутствует в образе, новых корней строго меньше. Добавляем
    отсутствующий корень к образу и сравниваем длины через включение. Сами
    предпосылки для [lower] и связывания доказываются позднее. *)
Lemma root_transfer_strict : forall (old new : list variable) rename x,
    NoDup (map rename new) ->
    incl (map rename new) old -> In x old ->
    ~ In x (map rename new) -> length new < length old.
Proof.
  intros old new rename x ND Sub InOld Missing.
  assert (NoDup (x :: map rename new)) as ND'.
  { constructor; assumption. }
  assert (incl (x :: map rename new) old) as Sub'.
  { intros y [E|E]; [subst; exact InOld|now apply Sub]. }
  pose proof (NoDup_incl_length ND' Sub') as Bound.
  simpl in Bound. rewrite length_map in Bound. lia.
Qed.

(** Строгое уменьшение числа корней уменьшает меру независимо от второй
    компоненты: используется первый случай лексикографического порядка. *)
Lemma unification_measure_roots_decrease : forall (old new : list variable) cost cost',
    length new < length old ->
    unification_measure_lt (length new, cost') (length old, cost).
Proof. intros; left; assumption. Qed.

(** При неизменном числе корней удаление уравнения уменьшает вторую компоненту
    меры по лемме о размере списка. *)
Lemma unification_measure_drop : forall roots sigma a b todo,
    unification_measure_lt
      (roots, normalized_work_size sigma todo)
      (roots, normalized_work_size sigma ((a, b) :: todo)).
Proof. intros; right; apply normalized_work_drop. Qed.

(** При неизменном числе корней разложение пары уменьшает вторую компоненту
    меры по лемме о размере после разложения. *)
Lemma unification_measure_decompose : forall roots sigma a b c d todo,
    unification_measure_lt
      (roots, normalized_work_size sigma ((a, c) :: (b, d) :: todo))
      (roots, normalized_work_size sigma ((Con a b, Con c d) :: todo)).
Proof. intros; right; apply normalized_work_decompose. Qed.

(** Сырой список логических переменных получается обходом дерева и может
    содержать повторы; следующее определение [term_roots] удаляет их. В общем
    терме это все логические переменные, а свободными в хранилище они становятся
    при рассмотрении нормальной формы. *)
Fixpoint term_roots_raw (t : runtime_term) : list variable :=
  match t with
  | LVar x => [x]
  | Con a b => term_roots_raw a ++ term_roots_raw b
  | _ => []
  end.

(** Корни представлены списком без повторов. Один и тот же корень в нескольких
    местах терма учитывается один раз: это существенно для общей меры задачи,
    где переменные могут разделяться между разными уравнениями. *)
Definition term_roots (t : runtime_term) : list variable :=
  nodup variable_eq_dec (term_roots_raw t).

(** Принадлежность сырому списку равносильна вхождению переменной в терм.
    Индукция по терму использует объединение списков для пары. *)
Lemma term_roots_raw_spec : forall t x,
    In x (term_roots_raw t) <-> occurs x t.
Proof.
  induction t as [y|y|z|c|a IH b IH']; intros x; simpl.
  - split.
    + intros [E|[]]; subst; constructor.
    + intro H; inversion H; subst; auto.
  - split; [contradiction|intro H; inversion H].
  - destruct z.
  - split; [contradiction|intro H; inversion H].
  - rewrite in_app_iff, IH, IH'; split.
    + intros [H|H]; [now apply Occurs_left|now apply Occurs_right].
    + intro H; inversion H; subst; auto.
Qed.

(** Удаление повторов не меняет множество вхождений; применяем спецификацию
    сырого списка и свойство [nodup]. *)
Lemma term_roots_spec : forall t x, In x (term_roots t) <-> occurs x t.
Proof. intros; unfold term_roots; rewrite nodup_In; apply term_roots_raw_spec. Qed.

(** Список корней не содержит повторов по свойству операции [nodup]. *)
Lemma term_roots_nodup : forall t, NoDup (term_roots t).
Proof. intros; apply NoDup_nodup. Qed.

(** Чтобы сравнить корни до и после выделения псевдонима, сопоставим новому
    имени исходное. Отображение ниже возвращает [old] для [fresh], остальные
    имена оставляя без изменения. *)
Definition alias_origin (old fresh v : variable) : variable :=
  if variable_eq_dec v fresh then old else v.

(** Обратное отображение отменяет переименование старого корня в свежий,
    если [v] не было свежим именем. Доказательство разбирает равенства имён. *)
Lemma alias_origin_rename : forall old fresh v,
    old <> fresh -> v <> fresh ->
    alias_origin old fresh
      (if variable_eq_dec v old then fresh else v) = v.
Proof.
  intros old fresh v Ne Fresh; unfold alias_origin.
  destruct (variable_eq_dec v old) as [E|E]; subst.
  - destruct (variable_eq_dec fresh fresh); congruence.
  - destruct (variable_eq_dec v fresh); congruence.
Qed.

(** При свежести имени происхождение каждого переименованного корня встречается
    в исходном терме. Применяем [occurs_root_rename_inv] из [Terms], затем
    отменяем переименование леммой [alias_origin_rename]. *)
Lemma alias_origin_occurs : forall t old fresh v,
    old <> fresh -> ~ occurs fresh t ->
    occurs v (instance (root_rename old fresh) t) ->
    occurs (alias_origin old fresh v) t.
Proof.
  intros t old fresh v Ne Fresh O.
  destruct (occurs_root_rename_inv t old fresh v O) as [w [W ->]].
  rewrite alias_origin_rename; auto.
  intro E; subst; contradiction.
Qed.

(** На корнях переименованного терма отображение происхождения инъективно,
    если новое имя отсутствовало; восстанавливаем оба исходных вхождения. *)
Lemma alias_origin_injective_on_renamed : forall t old fresh a b,
    old <> fresh -> ~ occurs fresh t ->
    occurs a (instance (root_rename old fresh) t) ->
    occurs b (instance (root_rename old fresh) t) ->
    alias_origin old fresh a = alias_origin old fresh b -> a = b.
Proof.
  intros t old fresh a b Ne Fresh A B E.
  destruct (occurs_root_rename_inv t old fresh a A) as [x [X ->]].
  destruct (occurs_root_rename_inv t old fresh b B) as [y [Y ->]].
  rewrite !alias_origin_rename in E; try assumption;
    try (intro Q; subst; contradiction).
  now subst y.
Qed.

(** Происхождения всех корней переименованного терма включены в исходные корни;
    это следует из соответствующей леммы о вхождениях. *)
Lemma alias_origin_roots_incl : forall t old fresh,
    old <> fresh -> ~ occurs fresh t ->
    incl (map (alias_origin old fresh)
      (term_roots (instance (root_rename old fresh) t))) (term_roots t).
Proof.
  intros t old fresh Ne Fresh v InMap.
  apply in_map_iff in InMap as [w [E W]]; subst v.
  apply term_roots_spec, alias_origin_occurs; auto.
  now apply term_roots_spec.
Qed.

(** Список происхождений переименованных корней не содержит повторов: исходный
    список без повторов, а отображение происхождения на нём инъективно. *)
Lemma alias_origin_roots_nodup : forall t old fresh,
    old <> fresh -> ~ occurs fresh t ->
    NoDup (map (alias_origin old fresh)
      (term_roots (instance (root_rename old fresh) t))).
Proof.
  intros t old fresh Ne Fresh.
  set (xs := term_roots (instance (root_rename old fresh) t)).
  assert (ND : NoDup xs) by (unfold xs; apply term_roots_nodup).
  assert (Inj : forall a b, In a xs -> In b xs ->
      alias_origin old fresh a = alias_origin old fresh b -> a = b).
  { intros a b A B E; eapply alias_origin_injective_on_renamed; eauto;
      apply term_roots_spec; unfold xs in *; assumption. }
  clearbody xs. induction ND as [|a xs NotIn ND IH].
  - constructor.
  - simpl; constructor.
    + intro H; apply in_map_iff in H as [b [E B]].
      apply NotIn; assert (a = b) by (apply Inj; simpl; auto); now subst.
    + apply IH; intros; apply Inj; simpl; auto.
Qed.

(** ** История псевдонимов и общие корни

    Само выделение свежего имени не должно уменьшать число корней. Для строгой
    оценки после связывания нужно отличить такое переименование от настоящего
    исчезновения корня. Трасса перечисляет переименования в порядке выделения;
    свежесть проверяется для всего промежуточного терма, поэтому общие корни
    остаются общими и их можно проследить обратно без смешения. *)
Inductive alias_trace : list (variable * variable) ->
    runtime_term -> runtime_term -> Prop :=
| Alias_trace_nil : forall t, alias_trace [] t t
| Alias_trace_cons : forall old fresh steps t result,
    old <> fresh -> ~ occurs fresh t ->
    alias_trace steps (instance (root_rename old fresh) t) result ->
    alias_trace ((old, fresh) :: steps) t result.

(** Происхождение конечного имени вычисляется в обратном порядке действий:
    сначала отменяется хвост трассы, затем её первый шаг. *)
Fixpoint alias_trace_origin (steps : list (variable * variable))
    (v : variable) : variable :=
  match steps with
  | [] => v
  | (old, fresh) :: rest =>
      alias_origin old fresh (alias_trace_origin rest v)
  end.

(** Происхождение каждого конечного корня встречалось в начальном терме.
    Индукция по трассе последовательно применяет обратную лемму для одного шага. *)
Lemma alias_trace_origin_occurs : forall steps t u,
    alias_trace steps t u -> forall v,
    occurs v u -> occurs (alias_trace_origin steps v) t.
Proof.
  intros steps t u Trace; induction Trace; intros v O; simpl in *.
  - exact O.
  - eapply alias_origin_occurs; eauto.
Qed.

(** Разные конечные корни имеют разные происхождения. В индукции сначала
    используется инъективность первого обратного шага на промежуточных корнях,
    затем инъективность обратного отображения хвоста. *)
Lemma alias_trace_origin_injective : forall steps t u,
    alias_trace steps t u -> forall a b,
    occurs a u -> occurs b u ->
    alias_trace_origin steps a = alias_trace_origin steps b -> a = b.
Proof.
  intros steps t u Trace; induction Trace; intros a b A B E; simpl in *.
  - exact E.
  - apply IHTrace; auto.
    eapply alias_origin_injective_on_renamed; eauto using
      alias_trace_origin_occurs.
Qed.

(** Каждый исходный корень представлен некоторым конечным корнем. Индукция
    переносит вхождение вперёд и отменяет первый шаг по условию свежести. *)
Lemma alias_trace_origin_surjective : forall steps t u,
    alias_trace steps t u -> forall v,
    occurs v t -> exists w, occurs w u /\ alias_trace_origin steps w = v.
Proof.
  intros steps t u Trace; induction Trace; intros v O; simpl in *.
  - exists v; auto.
  - destruct (IHTrace _ (occurs_root_rename _ _ _ _ O)) as [w [W E]].
    exists w; split; [exact W|]. rewrite E, alias_origin_rename; auto.
    intro Eq; subst; contradiction.
Qed.

(** Обратное отображение задаёт биекцию конечных корней с исходными: его образ
    включён в исходные корни, не имеет повторов и покрывает их. Первое и третье
    свойства следуют из переноса вхождений, второе — из инъективности. *)
Theorem alias_trace_roots : forall steps t u,
    alias_trace steps t u ->
    incl (map (alias_trace_origin steps) (term_roots u)) (term_roots t) /\
    NoDup (map (alias_trace_origin steps) (term_roots u)) /\
    incl (term_roots t) (map (alias_trace_origin steps) (term_roots u)).
Proof.
  intros steps t u Trace; repeat split.
  - intros v I. apply in_map_iff in I as [w [<- W]].
    apply term_roots_spec, (alias_trace_origin_occurs _ _ _ Trace).
    now apply term_roots_spec.
  - pose proof (term_roots_nodup u) as ND.
    remember (term_roots u) as roots eqn:Roots.
    assert (Inj : forall a b, In a roots -> In b roots ->
      alias_trace_origin steps a = alias_trace_origin steps b -> a = b).
    { intros a b A B E. eapply alias_trace_origin_injective; eauto;
        apply term_roots_spec; rewrite <- Roots; assumption. }
    clear Roots. induction ND as [|a roots NotIn ND IH]; simpl.
    + constructor.
    + constructor.
      * intro I; apply in_map_iff in I as [b [E B]].
        apply NotIn. assert (a = b) by (apply Inj; simpl; auto). now subst.
      * apply IH; intros; apply Inj; simpl; auto.
  - intros v V. apply term_roots_spec in V.
    destruct (alias_trace_origin_surjective _ _ _ Trace _ V) as [w [W E]].
    apply in_map_iff; exists w; split; [exact E|]. now apply term_roots_spec.
Qed.

(** Переименование по трассе сохраняет число различных корней. Два включения
    списков без повторов дают противоположные неравенства их длин. *)
Corollary alias_trace_roots_cardinality : forall steps t u,
    alias_trace steps t u -> length (term_roots u) = length (term_roots t).
Proof.
  intros steps t u Trace.
  destruct (alias_trace_roots _ _ _ Trace) as [Sub [ND Back]].
  pose proof (NoDup_incl_length ND Sub) as ForwardBound.
  pose proof (NoDup_incl_length (term_roots_nodup t) Back) as BackBound.
  rewrite length_map in ForwardBound, BackBound; lia.
Qed.

(** Трасса пары раскладывается на трассы её компонентов с теми же шагами и
    обратным отображением, в том числе для общих корней. Индукция использует
    свежесть в целой паре для свежести в каждом компоненте. *)
Lemma alias_trace_pair : forall steps a b u,
    alias_trace steps (Con a b) u ->
    exists a' b', u = Con a' b' /\
      alias_trace steps a a' /\ alias_trace steps b b'.
Proof.
  intros steps a b u Trace.
  remember (Con a b) as t eqn:E; revert a b E.
  induction Trace; intros a b E; subst.
  - exists a, b; repeat split; constructor.
  - simpl in IHTrace.
    destruct (IHTrace (instance (root_rename old fresh) a)
      (instance (root_rename old fresh) b) eq_refl)
      as (a' & b' & -> & A & B).
    exists a', b'; repeat split;
      eapply Alias_trace_cons; eauto;
      intro O; apply H0; [now apply Occurs_left|now apply Occurs_right].
Qed.

(** Один шаг выделения переносит корни нормальной формы обратно в исходные без
    повторов. Детерминированность нормализации отождествляет новую форму с
    переименованием старой, после чего применяются леммы об [alias_origin];
    требуется отсутствие свежего имени в старой нормальной форме. *)
Theorem normal_one_alias_roots : forall s old fresh t u v,
    old <> fresh -> StoreImpl.lookup old s = None -> StoreImpl.lookup fresh s = None ->
    normal s t u ->
    normal (StoreImpl.set old (LVar fresh) s) t v ->
    ~ occurs fresh u ->
    incl (map (alias_origin old fresh) (term_roots v)) (term_roots u) /\
    NoDup (map (alias_origin old fresh) (term_roots v)).
Proof.
  intros s old fresh t u v Ne Old Fresh N N' Absent.
  pose proof (normal_root_rename _ _ _ _ _ Ne Old Fresh N) as R.
  pose proof (normal_deterministic _ _ _ _ R N') as E.
  subst v; split; [apply alias_origin_roots_incl|apply alias_origin_roots_nodup];
    assumption.
Qed.

(** Логическая переменная с новой записью отсутствует среди корней нормальной
    формы: её вхождение требовало бы отсутствия записи, противоречащего
    [StoreImpl.set]. Для строгого уменьшения далее дополнительно нужно включение
    остальных корней. *)
Lemma bound_root_absent : forall s x u t v,
    normal (StoreImpl.set x u s) t v -> ~ In x (term_roots v).
Proof.
  intros s x u t v N InV.
  apply term_roots_spec in InV.
  pose proof (normal_result_unbound _ _ _ N x InV) as E.
  rewrite StoreImpl.lookup_set_eq in E; discriminate.
Qed.

(** После трассы и связывания число корней строго уменьшается, если новые корни
    включены в промежуточные и связываемый корень там встречается. Его образ
    отсутствует после связывания, а обратная трасса инъективно переносит остальные. *)
Theorem bind_roots_strict_after_trace : forall steps old mid s x u t v,
    alias_trace steps old mid -> occurs x mid ->
    normal (StoreImpl.set x u s) t v ->
    incl (term_roots v) (term_roots mid) ->
    length (term_roots v) < length (term_roots old).
Proof.
  intros steps old mid s x u t v Trace X N Sub.
  destruct (alias_trace_roots _ _ _ Trace) as [Transfer [_ _]].
  assert (Inj : forall a b, In a (term_roots mid) ->
    In b (term_roots mid) ->
    alias_trace_origin steps a = alias_trace_origin steps b -> a = b).
  { intros a b A B E. eapply alias_trace_origin_injective; eauto;
      now apply term_roots_spec. }
  assert (ND : NoDup (map (alias_trace_origin steps) (term_roots v))).
  { pose proof (term_roots_nodup v) as D.
    remember (term_roots v) as roots eqn:E.
    assert (S : incl roots (term_roots mid)) by exact Sub.
    clear E Sub. induction D as [|a roots NotIn D IH]; simpl.
    - constructor.
    - constructor.
      + intro I; apply in_map_iff in I as [b [Eq B]].
        apply NotIn. assert (a = b).
        { apply Inj; [apply S; simpl; auto|apply S; simpl; auto|].
          symmetry; exact Eq. }
        now subst.
      + apply IH. intros z Z; apply S; simpl; auto. }
  eapply (root_transfer_strict (term_roots old) (term_roots v)
    (alias_trace_origin steps) (alias_trace_origin steps x)).
  - exact ND.
  - intros z Z. apply Transfer. apply in_map_iff in Z as [w [E W]].
    apply in_map_iff; exists w; split; [exact E|now apply Sub].
  - apply Transfer, in_map. now apply term_roots_spec.
  - intro I. apply in_map_iff in I as [w [E W]].
    assert (x = w).
    { apply Inj; [now apply term_roots_spec|now apply Sub|symmetry; exact E]. }
    subst w. eapply bound_root_absent; eauto.
Qed.

(** Строгое уменьшение корней после трассы и связывания уменьшает всю
    лексикографическую меру независимо от стоимости оставшейся работы. *)
Corollary bind_measure_strict_after_trace : forall steps old mid s x u t v
    cost cost',
    alias_trace steps old mid -> occurs x mid ->
    normal (StoreImpl.set x u s) t v ->
    incl (term_roots v) (term_roots mid) ->
    unification_measure_lt (length (term_roots v), cost')
      (length (term_roots old), cost).
Proof.
  intros. apply unification_measure_roots_decrease.
  eapply bind_roots_strict_after_trace; eauto.
Qed.

(** Без переименований достаточно включения новых корней в старый список и
    наличия там корня с новой записью. Применяется перенос с тождественным
    отображением; корень с новой записью отсутствует в результате. *)
Theorem bind_roots_strict_with_inclusion : forall s x u t v old,
    normal (StoreImpl.set x u s) t v -> In x old ->
    incl (term_roots v) old -> length (term_roots v) < length old.
Proof.
  intros s x u t v old N InOld Sub.
  eapply (root_transfer_strict old (term_roots v) (fun z => z) x).
  - rewrite map_id; apply term_roots_nodup.
  - now rewrite map_id.
  - exact InOld.
  - rewrite map_id; eapply bound_root_absent; exact N.
Qed.

(** Предыдущее строгое неравенство длин даёт уменьшение первой компоненты меры,
    независимо от значений второй компоненты. *)
Corollary bind_measure_strict_with_inclusion : forall s x u t v old cost cost',
    normal (StoreImpl.set x u s) t v -> In x old ->
    incl (term_roots v) old ->
    unification_measure_lt (length (term_roots v), cost') (length old, cost).
Proof.
  intros; apply unification_measure_roots_decrease.
  eapply bind_roots_strict_with_inclusion; eauto.
Qed.

(** До сих пор трасса описывала преобразование одного терма. Теперь свяжем её
    с изменениями хранилища при [lower]. История записывает только действительные
    выделения псевдонимов: на каждом шаге старый и свежий корни свободны и
    различны. Одна история затем будет действовать на нормальные формы всех
    термов, а не только терма, переданного в [lower]. *)
Inductive alias_store_trace : list (variable * variable) ->
    StoreImpl.t -> StoreImpl.t -> Prop :=
| Alias_store_nil : forall s, alias_store_trace [] s s
| Alias_store_cons : forall old fresh steps s out,
    old <> fresh -> StoreImpl.lookup old s = None -> StoreImpl.lookup fresh s = None ->
    alias_store_trace steps (StoreImpl.set old (LVar fresh) s) out ->
    alias_store_trace ((old, fresh) :: steps) s out.

(** Последовательные истории хранилища склеиваются конкатенацией списков.
    Индукция по первой истории переносит начальное хранилище ко второй. *)
Lemma alias_store_trace_app : forall xs s m,
    alias_store_trace xs s m -> forall ys out,
    alias_store_trace ys m out -> alias_store_trace (xs ++ ys) s out.
Proof.
  intros xs s m H; induction H; intros ys final T; simpl; eauto using
    alias_store_trace.
Qed.

(** Инвариант истории для [lower]: при успехе и корректных границах существует
    трасса от исходного хранилища к выходному; при неудаче условий нет. *)
Definition lower_alias_history (x : variable) (t : runtime_term) (s : state)
    (result : option (runtime_term * state)) : Prop :=
  match result with
  | None => True
  | Some (_, out) =>
      fresh_state s -> fst x < next_id s -> ids_below (next_id s) t ->
      exists steps, alias_store_trace steps (store s) (store out)
  end.

(** Оба отношения [lower] и [lower_head] удовлетворяют инварианту истории.
    Взаимная индукция записывает выделение одним шагом, а истории компонентов
    пары склеивает, используя сохранение свежести и расширение границы. *)
Lemma lower_alias_history_mutual : forall x,
  (forall t s r, lower x t s r -> lower_alias_history x t s r) /\
  (forall t s r, lower_head x t s r -> walk (store s) t t ->
    lower_alias_history x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_alias_history; simpl.
  - intros t s u r W L IH. destruct r as [[v out]|]; simpl; auto.
    intros FS X T. apply IH.
    + eapply walk_head_stable; exact W.
    + exact FS.
    + exact X.
    + eapply walk_ids_below; eauto.
  - auto.
  - intros; exists []; constructor.
  - intros y s NE LT W FS X T.
    assert (Y : fst y < next_id s) by (apply T; simpl; auto).
    assert (LY : StoreImpl.lookup y (store s) = None)
      by (eapply walk_variable_free; exact W).
    assert (LF : StoreImpl.lookup (next_id s, snd x) (store s) = None).
    { eapply lookup_above_bound; [exact FS|simpl; lia]. }
    assert (N : y <> (next_id s, snd x)).
    { intro E; apply (f_equal fst) in E; simpl in E; lia. }
    exists [(y, (next_id s, snd x))].
    simpl. eapply Alias_store_cons; eauto using alias_store_trace.
  - intros; exists []; constructor.
  - auto.
  - intros; exists []; constructor.
  - auto.
  - auto.
  - intros a b s a' b' mid out LA IHA LB IHB W FS X T.
    apply ids_below_pair in T as [TA TB].
    destruct (lower_structure x a s a' mid LA FS X TA)
      as [FM [NM _]].
    destruct (IHA FS X TA) as [as_ A].
    destruct (IHB FM ltac:(lia) ltac:(eapply ids_below_mono; eauto))
      as [bs B].
    exists (as_ ++ bs). eapply alias_store_trace_app; eauto.
Qed.

(** Успешный [lower] действительно допускает историю выделений. Это первая
    компонента взаимной индукции, специализированная на успешный результат. *)
Theorem lower_alias_history_exists : forall x t s u out,
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    exists steps, alias_store_trace steps (store s) (store out).
Proof.
  intros x t s u out L.
  exact (proj1 (lower_alias_history_mutual x) t s _ L).
Qed.

(** Последовательно применяет переименования истории к терму в прямом
    хронологическом порядке; обратное отображение задаёт [alias_trace_origin]. *)
Fixpoint apply_aliases (steps : list (variable * variable))
    (t : runtime_term) : runtime_term :=
  match steps with
  | [] => t
  | (old, fresh) :: rest =>
      apply_aliases rest (instance (root_rename old fresh) t)
  end.

(** История хранилища переводит любую старую нормальную форму в её образ под
    всеми переименованиями. Индукция применяет [normal_root_rename] на шаге. *)
Theorem alias_store_trace_normal : forall steps s out,
    alias_store_trace steps s out -> forall t u,
    normal s t u -> normal out t (apply_aliases steps u).
Proof.
  intros steps s out H; induction H; intros t u N; simpl.
  - exact N.
  - apply IHalias_store_trace. eapply normal_root_rename; eauto.
Qed.

(** Одна история успешного [lower] одновременно описывает изменение нормальных
    форм всех термов. Равенство произвольной новой формы вычисленному образу
    получается из переноса по истории и детерминированности нормализации. *)
Corollary lower_all_normal_forms_alias : forall x t s u out,
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    exists steps, alias_store_trace steps (store s) (store out) /\
      forall v a b, normal (store s) v a -> normal (store out) v b ->
        b = apply_aliases steps a.
Proof.
  intros x t s u out L FS X T.
  destruct (lower_alias_history_exists _ _ _ _ _ L FS X T) as [steps H].
  exists steps; split; [exact H|]. intros v a b A B.
  symmetry. eapply normal_deterministic; [|exact B].
  eapply alias_store_trace_normal; eauto.
Qed.

(** Истории хранилища одной недостаточно для свежести имени в произвольном
    терме. Запишем также индексы выделений: они последовательно идут от
    начального счётчика до конечного, увеличиваясь на единицу на каждом шаге.
    Начальная ограниченность терма тогда исключит в нём каждый новый индекс. *)
Inductive alias_indices : list (variable * variable) -> nat -> nat -> Prop :=
| Alias_indices_nil : forall n, alias_indices [] n n
| Alias_indices_cons : forall old fresh steps n m,
    fst fresh = n -> alias_indices steps (S n) m ->
    alias_indices ((old, fresh) :: steps) n m.

(** Согласованные последовательности индексов составляются конкатенацией;
    индукция по первой последовательности сохраняет общий промежуточный индекс. *)
Lemma alias_indices_app : forall xs n m,
    alias_indices xs n m -> forall ys k,
    alias_indices ys m k -> alias_indices (xs ++ ys) n k.
Proof.
  intros xs n m H; induction H; intros ys k T; simpl; eauto using alias_indices.
Qed.

(** Усиленный инвариант успешного [lower] совмещает историю хранилища с
    точным продвижением счётчика выделений; неудача не требует истории. *)
Definition lower_indexed_history (x : variable) (t : runtime_term) (s : state)
    (result : option (runtime_term * state)) : Prop :=
  match result with
  | None => True
  | Some (_, out) =>
      fresh_state s -> fst x < next_id s -> ids_below (next_id s) t ->
      exists steps, alias_store_trace steps (store s) (store out) /\
        alias_indices steps (next_id s) (next_id out)
  end.

(** Взаимная индукция по [lower] и [lower_head] строит индексированную историю.
    Выделение добавляет текущий индекс, а обработка пары склеивает обе истории
    и использует сохранение границ промежуточным состоянием. *)
Lemma lower_indexed_history_mutual : forall x,
  (forall t s r, lower x t s r -> lower_indexed_history x t s r) /\
  (forall t s r, lower_head x t s r -> walk (store s) t t ->
    lower_indexed_history x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_indexed_history; simpl.
  - intros t s u r W L IH. destruct r as [[v out]|]; simpl; auto.
    intros FS X T. apply IH.
    + eapply walk_head_stable; exact W.
    + exact FS.
    + exact X.
    + eapply walk_ids_below; eauto.
  - auto.
  - intros; exists []; split; constructor.
  - intros y s NE LT W FS X T.
    assert (Y : fst y < next_id s) by (apply T; simpl; auto).
    assert (LY : StoreImpl.lookup y (store s) = None)
      by (eapply walk_variable_free; exact W).
    assert (LF : StoreImpl.lookup (next_id s, snd x) (store s) = None).
    { eapply lookup_above_bound; [exact FS|simpl; lia]. }
    assert (N : y <> (next_id s, snd x)).
    { intro E; apply (f_equal fst) in E; simpl in E; lia. }
    exists [(y, (next_id s, snd x))]. split.
    + simpl; eapply Alias_store_cons; eauto using alias_store_trace.
    + simpl; constructor; [reflexivity|constructor].
  - intros; exists []; split; constructor.
  - auto.
  - intros; exists []; split; constructor.
  - auto.
  - auto.
  - intros a b s a' b' mid out LA IHA LB IHB W FS X T.
    apply ids_below_pair in T as [TA TB].
    destruct (lower_structure x a s a' mid LA FS X TA)
      as [FM [NM _]].
    destruct (IHA FS X TA) as [as_ [A AI]].
    destruct (IHB FM ltac:(lia) ltac:(eapply ids_below_mono; eauto))
      as [bs [B BI]].
    exists (as_ ++ bs); split; eauto using alias_store_trace_app,
      alias_indices_app.
Qed.

(** При успехе [lower] существует история с точными начальным и конечным
    индексами; утверждение извлекается из взаимного инварианта. *)
Theorem lower_indexed_history_exists : forall x t s u out,
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    exists steps, alias_store_trace steps (store s) (store out) /\
      alias_indices steps (next_id s) (next_id out).
Proof.
  intros x t s u out L.
  exact (proj1 (lower_indexed_history_mutual x) t s _ L).
Qed.

(** Индексированная история хранилища задаёт корректную трассу на любом терме,
    ограниченном начальным счётчиком. Новый индекс не встречается в терме;
    после переименования [root_rename_ids_below] из [Terms] сохраняет увеличенную
    границу, позволяя применить индукцию к остальным шагам. *)
Theorem alias_indices_trace : forall steps s out,
    alias_store_trace steps s out -> forall n m t,
    alias_indices steps n m -> ids_below n t ->
    alias_trace steps t (apply_aliases steps t).
Proof.
  intros steps s out H; induction H; intros n m t Ind T; simpl.
  - constructor.
  - inversion Ind; subst. eapply Alias_trace_cons; [exact H| |].
    + intro O. pose proof (T _ (occurs_id_in_term_ids _ _ O)). lia.
    + eapply (IHalias_store_trace (S (fst fresh)) m); eauto.
      eapply root_rename_ids_below.
      * eapply ids_below_mono; [|exact T]. lia.
      * lia.
Qed.

(** Для успешного [lower] одна трасса связывает старую и новую нормальные формы
    любого исходно ограниченного терма. Индексы обеспечивают свежесть шагов,
    а детерминированность отождествляет новую форму с результатом трассы. *)
Theorem lower_normal_alias_trace : forall x t s u out,
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    exists steps, alias_store_trace steps (store s) (store out) /\
      forall v a b, ids_below (next_id s) v ->
        normal (store s) v a -> normal (store out) v b ->
        alias_trace steps a b.
Proof.
  intros x t s u out L FS X T.
  destruct (lower_indexed_history_exists _ _ _ _ _ L FS X T)
    as [steps [Store Ind]].
  exists steps; split; [exact Store|]. intros v a b V A B.
  assert (Bound : ids_below (next_id s) a)
    by (eapply normal_ids_below; eauto).
  assert (E : b = apply_aliases steps a).
  { symmetry. eapply normal_deterministic; [|exact B].
    eapply alias_store_trace_normal; eauto. }
  rewrite E. eapply alias_indices_trace; eauto.
Qed.

(** Сам по себе [lower] сохраняет число корней нормальной формы ограниченного
    терма: построенная трасса переименований сохраняет мощность множества. *)
Corollary lower_normal_roots_cardinality : forall x t s u out v a b,
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    ids_below (next_id s) v ->
    normal (store s) v a -> normal (store out) v b ->
    length (term_roots b) = length (term_roots a).
Proof.
  intros x t s u out v a b L FS X T V A B.
  destruct (lower_normal_alias_trace _ _ _ _ _ L FS X T) as [steps [_ H]].
  eapply alias_trace_roots_cardinality; eauto.
Qed.

(** После [lower] и связывания мера строго уменьшается, если связываемый корень
    встречается в промежуточной форме и новые корни включены в её корни.
    Трасса [lower] позволяет применить общую лемму о связывании после трассы;
    включение исключает появление корней за пределами промежуточной формы. *)
Corollary lower_bind_measure_strict : forall x t s u out v old mid result
    rhs cost cost',
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    ids_below (next_id s) v ->
    normal (store s) v old -> normal (store out) v mid ->
    occurs x mid -> normal (StoreImpl.set x rhs (store out)) v result ->
    incl (term_roots result) (term_roots mid) ->
    unification_measure_lt (length (term_roots result), cost')
      (length (term_roots old), cost).
Proof.
  intros x t s u out v old mid result rhs cost cost' L FS X T V A B O N I.
  destruct (lower_normal_alias_trace _ _ _ _ _ L FS X T) as [steps [_ H]].
  eapply bind_measure_strict_after_trace; eauto.
Qed.

(** Осталось обосновать включение корней, предполагавшееся в предыдущей оценке.
    Для этого опишем связывание как одношаговую подстановку: она отображает [x]
    в [u], а остальные переменные оставляет на месте. В отличие от
    [root_rename], образ [u] может быть произвольным термом. *)
Definition bind_root (x : variable) (u : runtime_term) (y : variable) :=
  if variable_eq_dec y x then u else LVar y.

(** Добавление связи свободного [x] заменяет в результате [walk] лишь головной
    корень [x] на [u], если [u] свободен в новом хранилище. Индукция по пути
    сохраняет прежние связи и отдельно разбирает свободный конечный корень. *)
Lemma walk_bind_root : forall s x u t h,
    StoreImpl.lookup x s = None -> unbound_term (StoreImpl.set x u s) u ->
    walk s t h ->
    walk (StoreImpl.set x u s) t
      (match h with LVar y => bind_root x u y | _ => h end).
Proof.
  intros s x u t h Free U W; induction W; simpl.
  - unfold bind_root. destruct (variable_eq_dec x0 x) as [E|E].
    + subst. eapply Walk_bound; [apply StoreImpl.lookup_set_eq|].
      destruct u as [v|v|z|c|a b].
      * apply Walk_free, U, Occurs_variable.
      * constructor.
      * destruct z.
      * constructor.
      * constructor.
    + apply Walk_free. now rewrite StoreImpl.lookup_set_neq.
  - eapply Walk_bound; [|exact IHW].
    rewrite StoreImpl.lookup_set_neq; [exact H|congruence].
  - constructor.
  - constructor.
  - constructor.
Qed.

(** Новая нормальная форма получается подстановкой [u] вместо [x] в старую.
    Индукция по нормализации использует перенос [walk] и нормальность свободного
    терма [u] относительно расширенного хранилища. *)
Lemma normal_bind_root : forall s x u t v,
    StoreImpl.lookup x s = None -> unbound_term (StoreImpl.set x u s) u ->
    normal s t v ->
    normal (StoreImpl.set x u s) t (instance (bind_root x u) v).
Proof.
  intros s x u t v Free U N; induction N; simpl.
  - pose proof (walk_bind_root _ _ _ _ _ Free U H) as W.
    simpl in W. unfold bind_root in *.
    destruct (variable_eq_dec x0 x).
    + eapply normal_prepend_walk; [exact W|].
      apply unbound_normal_self; exact U.
    + now apply Normal_variable.
  - eapply Normal_eigen. exact (walk_bind_root _ _ _ _ _ Free U H).
  - eapply Normal_constant. exact (walk_bind_root _ _ _ _ _ Free U H).
  - eapply Normal_pair.
    + exact (walk_bind_root _ _ _ _ _ Free U H).
    + exact IHN1.
    + exact IHN2.
Qed.

(** Корень результата замены либо уже встречался в терме, либо пришёл из [u]
    через вхождение [x]. Индукция по терму разбирает переменную и обе ветви пары. *)
Lemma occurs_bind_root : forall t x u y,
    occurs y (instance (bind_root x u) t) ->
    occurs y t \/ (occurs x t /\ occurs y u).
Proof.
  induction t as [v|v|z|c|a IA b IB]; intros x u y O; simpl in O.
  - unfold bind_root in O. destruct (variable_eq_dec v x) as [E|E].
    + subst; right; split; [constructor|exact O].
    + inversion O; subst; left; constructor.
  - inversion O.
  - destruct z.
  - inversion O.
  - inversion O; subst.
    + match goal with H : occurs y (instance _ a) |- _ =>
        destruct (IA _ _ _ H) as [A|[A B]] end.
      * left; now apply Occurs_left.
      * right; split; auto using Occurs_left.
    + match goal with H : occurs y (instance _ b) |- _ =>
        destruct (IB _ _ _ H) as [A|[A B]] end.
      * left; now apply Occurs_right.
      * right; split; auto using Occurs_right.
Qed.

(** Связывание не добавляет корней за пределы старой нормальной формы, если
    корни правой части уже входят в неё. Отсутствие [x] в [u] сохраняет
    свободность [u]; затем детерминированность и разбор вхождений дают включение. *)
Theorem bind_roots_inclusion : forall s x u t mid result,
    StoreImpl.lookup x s = None -> unbound_term s u -> ~ occurs x u ->
    normal s t mid -> normal (StoreImpl.set x u s) t result ->
    incl (term_roots u) (term_roots mid) ->
    incl (term_roots result) (term_roots mid).
Proof.
  intros s x u t mid result Free U NoX N N' Sub y Y.
  assert (U' : unbound_term (StoreImpl.set x u s) u).
  { intros z O. rewrite StoreImpl.lookup_set_neq; [now apply U|].
    intro E; subst; contradiction. }
  pose proof (normal_bind_root _ _ _ _ _ Free U' N) as B.
  pose proof (normal_deterministic _ _ _ _ B N') as E; subst result.
  apply term_roots_spec in Y.
  destruct (occurs_bind_root _ _ _ _ Y) as [A|[_ A]].
  - now apply term_roots_spec.
  - apply Sub, term_roots_spec; exact A.
Qed.

(** При указанных границах и нормализуемости результат успешного [lower]
    является нормальной формой входа в выходном хранилище. Нормальная
    подстановка выходного хранилища является его моделью; корректность [lower]
    и свобода его результата отождествляют результат с нормальной формой входа. *)
Theorem lower_output_normal : forall x t s u out,
    lower x t s (Some (u, out)) -> fresh_state s ->
    store_normalizes (store s) -> fst x < next_id s ->
    ids_below (next_id s) t -> normal (store out) t u.
Proof.
  intros x t s u out L FS SN X T.
  destruct (lower_structure _ _ _ _ _ L FS X T)
    as [FO [NO [BU [SU [UU [NX [LOW Preserve]]]]]]].
  assert (SO : store_normalizes (store out)).
  { intros y v Y. apply Preserve, store_normalizes_variable; exact SN. }
  pose proof (normal_substitution_correct (store out) SO) as NS.
  pose proof (normal_substitution_is_model (store out) SO) as Model.
  pose proof ((proj1 (lower_sound_mutual x)) _ _ _ L _ Model) as [_ Eq].
  rewrite (instance_unbound_normal_substitution _ _ NS _ UU) in Eq.
  destruct (Preserve t (store_normalizes_term _ SN t)) as [v V].
  rewrite (instance_normal_substitution _ _ NS _ _ V) in Eq.
  now subst v.
Qed.

(** Путь к корню [x] сохраняется при расширении хранилища, если [x] остаётся
    свободным. Индукция по старому пути переносит каждую существующую связь. *)
Lemma walk_extends_free_result : forall s out t x,
    lookup_extends s out -> StoreImpl.lookup x out = None ->
    walk s t (LVar x) -> walk out t (LVar x).
Proof.
  intros s out t x Ext Free W.
  remember (LVar x) as h eqn:E; induction W; inversion E; subst.
  - constructor; exact Free.
  - eapply Walk_bound; [eapply Ext; exact H|]. now apply IHW.
Qed.

(** Если [b] проходом сводится к входу [lower], его выход [u] нормализует и
    исходный [b]. Обе старые формы переносятся одной историей псевдонимов;
    детерминированность сопоставляет их с результатом [lower]. *)
Theorem lower_walked_rhs_normal : forall x t s u out b,
    lower x t s (Some (u, out)) -> fresh_state s ->
    store_normalizes (store s) -> fst x < next_id s ->
    ids_below (next_id s) t -> walk (store s) b t ->
    normal (store out) b u.
Proof.
  intros x t s u out b L FS SN X T W.
  destruct (lower_alias_history_exists _ _ _ _ _ L FS X T) as [steps Trace].
  destruct (store_normalizes_term _ SN t) as [v V].
  assert (B : normal (store s) b v) by (eapply normal_prepend_walk; eauto).
  pose proof (alias_store_trace_normal _ _ _ Trace _ _ V) as NV.
  pose proof (alias_store_trace_normal _ _ _ Trace _ _ B) as NB.
  pose proof (lower_output_normal _ _ _ _ _ L FS SN X T) as U.
  assert (u = apply_aliases steps v) by (eapply normal_deterministic; eauto).
  now subst u.
Qed.

(** Для кодировки всей задачи связывание после [lower] не вводит посторонних
    корней: нормальная форма правой стороны есть [u] и включена в целую пару.
    Свободность цели и свойства [lower] позволяют применить [bind_roots_inclusion]. *)
Theorem lower_bind_whole_roots_inclusion : forall x t s u out a b rest mid
    result,
    lower x t s (Some (u, out)) -> fresh_state s ->
    store_normalizes (store s) -> fst x < next_id s ->
    ids_below (next_id s) t -> walk (store s) a (LVar x) ->
    walk (store s) b t ->
    normal (store out) (Con a (Con b rest)) mid ->
    normal (StoreImpl.set x u (store out)) (Con a (Con b rest)) result ->
    incl (term_roots result) (term_roots mid).
Proof.
  intros x t s u out a b rest mid result L FS SN X T WA WB Mid Result.
  destruct (lower_structure _ _ _ _ _ L FS X T)
    as [FO [NO [BU [SU [UU [NX [LOW Preserve]]]]]]].
  assert (Free : StoreImpl.lookup x (store out) = None).
  { rewrite (lower_lookup_target _ _ _ _ _ L).
    eapply walk_variable_free; exact WA. }
  assert (B : normal (store out) b u).
  { eapply lower_walked_rhs_normal; eauto. }
  inversion Mid as [| | |q p r p' r' W A C]; subst;
    try match goal with W0 : walk _ (Con _ _) _ |- _ => inversion W0; subst end.
  inversion C as [| | |q' p0 r0 p1 r1 W' D E]; subst;
    try match goal with W0 : walk _ (Con _ _) _ |- _ => inversion W0; subst end.
  assert (p1 = u) by (eapply normal_deterministic; eauto); subst p1.
  eapply bind_roots_inclusion; eauto.
  intros y Y. apply term_roots_spec, Occurs_right, Occurs_left.
  now apply term_roots_spec.
Qed.

(** В полной задаче связывание левого корня строго уменьшает меру. Корень
    встречается слева, а все корни результата [lower] уже есть справа;
    поэтому применима строгая оценка после трассы с доказанным включением.
    [rest] кодирует оставшиеся уравнения; общие корни между сторонами и хвостом
    допускаются. *)
Theorem lower_bind_whole_problem_strict : forall x t s u out a b rest old mid
    result cost cost',
    lower x t s (Some (u, out)) -> fresh_state s ->
    store_normalizes (store s) -> fst x < next_id s ->
    ids_below (next_id s) t ->
    ids_below (next_id s) (Con a (Con b rest)) ->
    walk (store s) a (LVar x) -> walk (store s) b t ->
    normal (store s) (Con a (Con b rest)) old ->
    normal (store out) (Con a (Con b rest)) mid ->
    normal (StoreImpl.set x u (store out)) (Con a (Con b rest)) result ->
    unification_measure_lt (length (term_roots result), cost')
      (length (term_roots old), cost).
Proof.
  intros x t s u out a b rest old mid result cost cost' L FS SN X T V
    WA WB Old Mid Result.
  destruct (lower_structure _ _ _ _ _ L FS X T)
    as [FO [NO [BU [SU [UU [NX [LOW Preserve]]]]]]].
  assert (Free : StoreImpl.lookup x (store out) = None).
  { rewrite (lower_lookup_target _ _ _ _ _ L).
    eapply walk_variable_free; exact WA. }
  assert (A : normal (store out) a (LVar x)).
  { apply Normal_variable. eapply walk_extends_free_result; eauto using
      lower_lookup_extends. }
  assert (B : normal (store out) b u).
  { eapply lower_walked_rhs_normal; eauto. }
  inversion Mid as [| | |q p r p' r' W M1 M2]; subst.
  all: try match goal with W0 : walk _ (Con _ _) _ |- _ => inversion W0; subst end.
  inversion M2 as [| | |q' p0 r0 p1 r1 W' M3 M4]; subst.
  all: try match goal with W0 : walk _ (Con _ _) _ |- _ => inversion W0; subst end.
  assert (p' = LVar x) by (eapply normal_deterministic; eauto).
  assert (p1 = u) by (eapply normal_deterministic; eauto).
  subst p' p1.
  eapply lower_bind_measure_strict; eauto.
  - apply Occurs_left, Occurs_variable.
  - eapply bind_roots_inclusion; eauto.
    intros y Y. apply term_roots_spec, Occurs_right, Occurs_left.
    now apply term_roots_spec.
Qed.

(** После удаления обработанного уравнения мера хвоста также строго меньше
    исходной. Корни нормального хвоста включены в корни всей новой задачи,
    а предыдущая теорема уже установила строгое уменьшение последних. *)
Corollary lower_bind_recursive_problem_strict : forall x t s u out a b rest
    old mid whole tail cost cost',
    lower x t s (Some (u, out)) -> fresh_state s ->
    store_normalizes (store s) -> fst x < next_id s ->
    ids_below (next_id s) t ->
    ids_below (next_id s) (Con a (Con b rest)) ->
    walk (store s) a (LVar x) -> walk (store s) b t ->
    normal (store s) (Con a (Con b rest)) old ->
    normal (store out) (Con a (Con b rest)) mid ->
    normal (StoreImpl.set x u (store out)) (Con a (Con b rest)) whole ->
    normal (StoreImpl.set x u (store out)) rest tail ->
    unification_measure_lt (length (term_roots tail), cost')
      (length (term_roots old), cost).
Proof.
  intros x t s u out a b rest old mid whole tail cost cost' L FS SN X T V
    WA WB Old Mid Whole Tail.
  assert (Sub : incl (term_roots tail) (term_roots whole)).
  { inversion Whole as [| | |q p r p' r' W A B]; subst;
      try match goal with W0 : walk _ (Con _ _) _ |- _ => inversion W0; subst end.
    inversion B as [| | |q' p0 r0 p1 r1 W' C D]; subst;
      try match goal with W0 : walk _ (Con _ _) _ |- _ => inversion W0; subst end.
    assert (r1 = tail) by (eapply normal_deterministic; eauto); subst r1.
    intros y Y. apply term_roots_spec, Occurs_right, Occurs_right.
    now apply term_roots_spec. }
  pose proof (NoDup_incl_length (term_roots_nodup tail) Sub) as Bound.
  pose proof (lower_bind_whole_problem_strict _ _ _ _ _ _ _ _ _ _ _
    0 0 L FS SN X T V WA WB Old Mid Whole) as Strict.
  inversion Strict; subst.
  - apply unification_measure_roots_decrease; lia.
  - lia.
Qed.

(** Перестановка сторон головного уравнения сохраняет число корней полной
    нормальной задачи. Детерминированность отождествляет компоненты, а взаимное
    включение списков корней без повторов даёт равенство длин. *)
Lemma roots_problem_swap : forall s a b rest v w,
    normal s (Con a (Con b rest)) v ->
    normal s (Con b (Con a rest)) w ->
    length (term_roots v) = length (term_roots w).
Proof.
  intros s a b rest v w V W.
  destruct (normal_con_inv _ _ _ _ V) as (a' & q & -> & A & Q).
  destruct (normal_con_inv _ _ _ _ Q) as (b' & r & -> & B & R).
  destruct (normal_con_inv _ _ _ _ W) as (b'' & q & -> & B' & Q2).
  destruct (normal_con_inv _ _ _ _ Q2) as (a'' & r' & -> & A' & R').
  assert (a' = a'') by (eapply normal_deterministic; eauto).
  assert (b' = b'') by (eapply normal_deterministic; eauto).
  assert (r = r') by (eapply normal_deterministic; eauto).
  subst a'' b'' r'.
  assert (I : forall x, In x (term_roots (Con a' (Con b' r))) <->
      In x (term_roots (Con b' (Con a' r)))).
  { intro x; unfold term_roots; rewrite !nodup_In; simpl.
    repeat rewrite in_app_iff; tauto. }
  pose proof (NoDup_incl_length (term_roots_nodup (Con a' (Con b' r)))
    (fun x H => proj1 (I x) H)).
  pose proof (NoDup_incl_length (term_roots_nodup (Con b' (Con a' r)))
    (fun x H => proj2 (I x) H)).
  lia.
Qed.

(** Нормализуемость кодировки задачи сохраняется при перестановке её сторон.
    Разложив данную нормальную форму пары, собираем компоненты в обратном порядке. *)
Lemma normal_problem_swap : forall s a b rest v,
    normal s (Con a (Con b rest)) v ->
    exists w, normal s (Con b (Con a rest)) w.
Proof.
  intros s a b rest v N.
  destruct (normal_con_inv _ _ _ _ N) as (a' & q & E & A & Q).
  destruct (normal_con_inv _ _ _ _ Q) as (b' & r & F & B & R).
  exists (Con b' (Con a' r)).
  eapply Normal_pair; [constructor|exact B|].
  eapply Normal_pair; [constructor|exact A|exact R].
Qed.

(** Симметричный случай связывания правого корня сводится к левому: меняем
    стороны местами, переносим ограниченность и возвращаем исходное число корней. *)
Corollary lower_bind_right_recursive_problem_strict :
  forall x t s u out a b rest old mid whole tail cost cost',
    lower x t s (Some (u, out)) -> fresh_state s ->
    store_normalizes (store s) -> fst x < next_id s ->
    ids_below (next_id s) t ->
    ids_below (next_id s) (Con a (Con b rest)) ->
    walk (store s) a t -> walk (store s) b (LVar x) ->
    normal (store s) (Con a (Con b rest)) old ->
    normal (store out) (Con a (Con b rest)) mid ->
    normal (StoreImpl.set x u (store out)) (Con a (Con b rest)) whole ->
    normal (StoreImpl.set x u (store out)) rest tail ->
    unification_measure_lt (length (term_roots tail), cost')
      (length (term_roots old), cost).
Proof.
  intros x t s u out a b rest old mid whole tail cost cost' L FS SN X T V
    WA WB Old Mid Whole Tail.
  destruct (normal_problem_swap _ _ _ _ _ Old) as [old' Old'].
  destruct (normal_problem_swap _ _ _ _ _ Mid) as [mid' Mid'].
  destruct (normal_problem_swap _ _ _ _ _ Whole) as [whole' Whole'].
  assert (V' : ids_below (next_id s) (Con b (Con a rest))).
  { apply ids_below_pair in V as [A V].
    apply ids_below_pair in V as [B R].
    repeat rewrite ids_below_pair; auto. }
  pose proof (lower_bind_recursive_problem_strict _ _ _ _ _ _ _ _ _ _ _ _
    cost cost' L FS SN X T V' WB WA Old' Mid' Whole' Tail) as Strict.
  rewrite <- (roots_problem_swap _ _ _ _ _ _ Old Old') in Strict.
  exact Strict.
Qed.

(** Кодировка всего списка уравнений одним термом сохраняет общие корни сторон
    и хвоста: пустой список представлен константой, каждое уравнение — парой пар. *)
Fixpoint worklist_term (work : list equation) : runtime_term :=
  match work with
  | [] => Cst 0
  | (a, b) :: todo => Con a (Con b (worklist_term todo))
  end.

(** Ограниченность всех уравнений влечёт ограниченность их общей кодировки.
    Индукция по списку разбивает ограниченность пары на её компоненты. *)
Lemma worklist_term_below : forall work n,
    equations_below n work -> ids_below n (worklist_term work).
Proof.
  induction work as [|[a b] todo IH]; intros n B; simpl.
  - unfold ids_below; simpl; intros i H; contradiction.
  - inversion B as [|ab rest [A B'] BT]; subst; simpl in *.
    repeat rewrite ids_below_pair; auto.
Qed.

(** ** Мера и сертифицированные рекурсивные вызовы

    Задача поиска содержит список и состояние вместе со свидетельствами свежести,
    нормализуемости и ограниченности. Свидетельство нормализуемости позволяет
    вычислять нормальную форму и тем самым определить меру как всюду заданную
    функцию на задачах, исключив ненормализующиеся хранилища. *)
Record unification_task : Type := {
  (** Оставшиеся уравнения и текущее состояние поиска. *)
  task_work : list equation;
  task_state : state;
  (** Свежесть состояния, нормализуемость и граница оставшихся уравнений. *)
  task_fresh : fresh_state task_state;
  task_normalizes : store_normalizes (store task_state);
  task_below : equations_below (next_id task_state) task_work
}.

(** Мера задачи состоит из числа различных корней нормальной формы всей
    кодировки и суммы размеров нормализованных сторон всех уравнений. Первая
    компонента учитывает разделяемые корни один раз, вторая служит для разложения. *)
Definition unification_task_measure (task : unification_task) : nat * nat :=
  (length (term_roots
    (normal_form (store (task_state task)) (task_normalizes task)
      (worklist_term (task_work task)))),
   normalized_work_size
     (normal_substitution (store (task_state task)) (task_normalizes task))
     (task_work task)).

(** Порядок задач переносит лексикографический порядок пар по функции меры;
    именно им ограничиваются рекурсивные вызовы вычислителя. *)
Definition unification_task_lt (p q : unification_task) : Prop :=
  unification_measure_lt (unification_task_measure p)
    (unification_task_measure q).

(** Порядок задач вполне обоснован как обратный образ вполне обоснованного
    порядка числовых мер. *)
Theorem unification_task_lt_wf : well_founded unification_task_lt.
Proof.
  unfold unification_task_lt.
  apply wf_inverse_image, unification_measure_wf.
Qed.

(** Размер нормализованного списка не зависит от свидетельства нормализуемости.
    Индукция по списку использует независимость образов обеих сторон уравнения. *)
Lemma normalized_work_size_independent : forall s S S' work,
    normalized_work_size (normal_substitution s S) work =
    normalized_work_size (normal_substitution s S') work.
Proof.
  intros s S S' work; induction work as [|[a b] todo IH]; simpl; auto.
  now rewrite (normal_substitution_instance_independent s S S' a),
    (normal_substitution_instance_independent s S S' b), IH.
Qed.

(** Удаление головного уравнения при неизменном состоянии уменьшает меру задачи.
    Корни хвоста включены в корни целого; если их число не уменьшилось, строго
    уменьшается размер работы, независимо от выбранных свидетельств нормализации. *)
Lemma unification_task_drop_decreases : forall current next a b todo,
    task_work current = (a, b) :: todo -> task_work next = todo ->
    task_state next = task_state current -> unification_task_lt next current.
Proof.
  intros [work s FS SN Bounds] [work' s' FS' SN' Bounds']
    a b todo E E' State; simpl in *.
  subst work work' s'.
  pose proof (normal_form_correct (store s) SN
    (worklist_term ((a, b) :: todo))) as Whole.
  pose proof (normal_form_correct (store s) SN'
    (worklist_term todo)) as Tail.
  simpl in Whole.
  destruct (normal_con_inv _ _ _ _ Whole) as (a' & q & Eq & A & Q).
  destruct (normal_con_inv _ _ _ _ Q) as (b' & r & Eq' & B & R).
  assert (r = normal_form (store s) SN' (worklist_term todo))
    by (eapply normal_deterministic; eauto).
  subst r q.
  unfold unification_task_lt, unification_task_measure; simpl in *.
  rewrite Eq.
  assert (Sub : incl
    (term_roots (normal_form (store s) SN' (worklist_term todo)))
    (term_roots (Con a' (Con b'
      (normal_form (store s) SN' (worklist_term todo)))))).
  { intros x X. apply term_roots_spec, Occurs_right, Occurs_right.
    now apply term_roots_spec. }
  pose proof (NoDup_incl_length (term_roots_nodup _) Sub) as LE.
  destruct (Nat.lt_ge_cases
    (length (term_roots (normal_form (store s) SN' (worklist_term todo))))
    (length (term_roots (Con a' (Con b'
      (normal_form (store s) SN' (worklist_term todo))))))) as [LT|GE].
  - apply unification_measure_roots_decrease; exact LT.
  - assert (EQ : length (term_roots
        (normal_form (store s) SN' (worklist_term todo))) =
      length (term_roots (Con a' (Con b'
        (normal_form (store s) SN' (worklist_term todo)))))) by lia.
    rewrite EQ, (normalized_work_size_independent _ SN' SN todo).
    apply unification_measure_drop.
Qed.

(** Успешное связывание любой стороны уменьшает меру задачи с полным списком.
    Нормализуемость промежуточного состояния следует из [lower]; затем для каждой
    ориентации применяется соответствующая строгая оценка рекурсивного хвоста. *)
Lemma unification_task_bind_decreases :
  forall current next a b todo x t u mid,
    task_work current = (a, b) :: todo -> task_work next = todo ->
    task_state next = put x u mid ->
    lower x t (task_state current) (Some (u, mid)) ->
    fst x < next_id (task_state current) ->
    ids_below (next_id (task_state current)) t ->
    ((walk (store (task_state current)) a (LVar x) /\
      walk (store (task_state current)) b t) \/
     (walk (store (task_state current)) a t /\
      walk (store (task_state current)) b (LVar x))) ->
    unification_task_lt next current.
Proof.
  intros [work s FS SN Bounds] [work' s' FS' SN' Bounds']
    a b todo x t u mid E E' S L X T W; simpl in *.
  subst work work' s'.
  assert (SM : store_normalizes (store mid)).
  { destruct (lower_structure x t s u mid L FS X T)
      as [_ [_ [_ [_ [_ [_ [_ P]]]]]]].
    intros y v H. apply P, store_normalizes_variable; exact SN. }
  pose proof (worklist_term_below _ _ Bounds) as B.
  pose proof (normal_form_correct (store s) SN
    (worklist_term ((a, b) :: todo))) as Old.
  pose proof (normal_form_correct (store mid) SM
    (worklist_term ((a, b) :: todo))) as Mid.
  pose proof (normal_form_correct (store (put x u mid)) SN'
    (worklist_term ((a, b) :: todo))) as Whole.
  pose proof (normal_form_correct (store (put x u mid)) SN'
    (worklist_term todo)) as Tail.
  unfold unification_task_lt, unification_task_measure; simpl in *.
  destruct W as [[WA WB] | [WA WB]].
  - eapply lower_bind_recursive_problem_strict; eauto.
  - eapply lower_bind_right_recursive_problem_strict; eauto.
Qed.

(** Разложение пройденных голов-пар уменьшает меру при неизменном состоянии.
    Детерминированность связывает нормальные формы голов с исходными сторонами;
    множества корней совпадают, а удаление двух конструкторов уменьшает размер.
    Пройденные головы могут отличаться от исходных сторон синтаксически. *)
Lemma unification_task_decompose_decreases :
  forall current next a b a1 a2 b1 b2 todo,
    task_work current = (a, b) :: todo ->
    task_work next = (a1, b1) :: (a2, b2) :: todo ->
    task_state next = task_state current ->
    walk (store (task_state current)) a (Con a1 a2) ->
    walk (store (task_state current)) b (Con b1 b2) ->
    unification_task_lt next current.
Proof.
  intros [work s FS SN Bounds] [work' s' FS' SN' Bounds']
    a b a1 a2 b1 b2 todo E E' State WA WB; simpl in *.
  subst work work' s'.
  set (sigma := normal_substitution (store s) SN).
  assert (NA : normal (store s) a
      (instance sigma (Con a1 a2))).
  { eapply normal_prepend_walk; [exact WA|].
    rewrite (instance_normal_substitution (store s) sigma
      (normal_substitution_correct (store s) SN) _ _
      (normal_form_correct (store s) SN _));
      apply normal_form_correct. }
  assert (NB : normal (store s) b
      (instance sigma (Con b1 b2))).
  { eapply normal_prepend_walk; [exact WB|].
    rewrite (instance_normal_substitution (store s) sigma
      (normal_substitution_correct (store s) SN) _ _
      (normal_form_correct (store s) SN _));
      apply normal_form_correct. }
  pose proof (normal_form_correct (store s) SN
    (worklist_term ((a, b) :: todo))) as Old.
  pose proof (normal_form_correct (store s) SN'
    (worklist_term ((a1, b1) :: (a2, b2) :: todo))) as New.
  simpl in Old, New.
  destruct (normal_con_inv _ _ _ _ Old) as (aa & q & EO & A & Q).
  destruct (normal_con_inv _ _ _ _ Q) as (bb & r & EQ & B & R).
  destruct (normal_con_inv _ _ _ _ New) as (aa1 & q1 & EN & A1 & Q1).
  destruct (normal_con_inv _ _ _ _ Q1) as (bb1 & q2 & EQ1 & B1 & Q2).
  destruct (normal_con_inv _ _ _ _ Q2) as (aa2 & q3 & EQ2 & A2 & Q3).
  destruct (normal_con_inv _ _ _ _ Q3) as (bb2 & r' & EQ3 & B2 & R').
  assert (EA : aa = instance sigma (Con a1 a2))
    by (eapply normal_deterministic; eauto).
  assert (EB : bb = instance sigma (Con b1 b2))
    by (eapply normal_deterministic; eauto).
  assert (E1 : aa1 = instance sigma a1).
  { eapply normal_deterministic; [exact A1|].
    rewrite (instance_normal_substitution (store s) sigma
      (normal_substitution_correct (store s) SN) _ _
      (normal_form_correct (store s) SN _)); apply normal_form_correct. }
  assert (E2 : aa2 = instance sigma a2).
  { eapply normal_deterministic; [exact A2|].
    rewrite (instance_normal_substitution (store s) sigma
      (normal_substitution_correct (store s) SN) _ _
      (normal_form_correct (store s) SN _)); apply normal_form_correct. }
  assert (E3 : bb1 = instance sigma b1).
  { eapply normal_deterministic; [exact B1|].
    rewrite (instance_normal_substitution (store s) sigma
      (normal_substitution_correct (store s) SN) _ _
      (normal_form_correct (store s) SN _)); apply normal_form_correct. }
  assert (E4 : bb2 = instance sigma b2).
  { eapply normal_deterministic; [exact B2|].
    rewrite (instance_normal_substitution (store s) sigma
      (normal_substitution_correct (store s) SN) _ _
      (normal_form_correct (store s) SN _)); apply normal_form_correct. }
  assert (ER : r = r') by (eapply normal_deterministic; eauto).
  subst q q1 q2 q3 aa bb aa1 aa2 bb1 bb2 r'.
  simpl in EO.
  assert (I : forall x,
    In x (term_roots (Con (instance sigma a1)
      (Con (instance sigma b1) (Con (instance sigma a2)
        (Con (instance sigma b2) r))))) <->
    In x (term_roots (Con (Con (instance sigma a1) (instance sigma a2))
      (Con (Con (instance sigma b1) (instance sigma b2)) r)))).
  { intro x; unfold term_roots; rewrite !nodup_In; simpl.
    repeat rewrite in_app_iff; tauto. }
  pose proof (NoDup_incl_length (term_roots_nodup _)
    (fun x H => proj1 (I x) H)) as LE.
  pose proof (NoDup_incl_length (term_roots_nodup _)
    (fun x H => proj2 (I x) H)) as GE.
  unfold unification_task_lt, unification_task_measure; simpl in *.
  rewrite EO, EN. assert (Roots :
    length (term_roots (Con (instance sigma a1)
      (Con (instance sigma b1) (Con (instance sigma a2)
        (Con (instance sigma b2) r))))) =
    length (term_roots (Con (Con (instance sigma a1) (instance sigma a2))
      (Con (Con (instance sigma b1) (instance sigma b2)) r)))) by lia.
  rewrite Roots, (normalized_work_size_independent _ SN' SN).
  rewrite (normal_substitution_instance_independent _ SN' SN a1),
    (normal_substitution_instance_independent _ SN' SN a2),
    (normal_substitution_instance_independent _ SN' SN b1),
    (normal_substitution_instance_independent _ SN' SN b2).
  fold sigma.
  rewrite (instance_normal_substitution _ sigma
    (normal_substitution_correct (store s) SN) _ _ NA),
    (instance_normal_substitution _ sigma
    (normal_substitution_correct (store s) SN) _ _ NB).
  right; simpl; lia.
Qed.

(** Перейдём от оценок меры к построению рекурсивных аргументов. Переход
    удаления сохраняет состояние; ограниченность хвоста наследуется от списка.
    Вместе с новой задачей возвращается доказательство строгого убывания,
    необходимое для вызова по вполне обоснованному порядку. *)
Definition unification_task_drop (current : unification_task)
    (a b : runtime_term) (todo : list equation)
    (E : task_work current = (a, b) :: todo) :
    {next : unification_task |
      task_work next = todo /\ task_state next = task_state current /\
      unification_task_lt next current}.
Proof.
  assert (Bounds : equations_below (next_id (task_state current)) todo).
  { pose proof (task_below current) as B. rewrite E in B.
    inversion B; assumption. }
  refine (exist _ {| task_work := todo; task_state := task_state current;
    task_fresh := task_fresh current; task_normalizes := task_normalizes current;
    task_below := Bounds |} _).
  simpl. repeat split; auto.
  eapply unification_task_drop_decreases; simpl; eauto.
Defined.

(** Сертифицированный переход связывания строит задачу для хвоста с состоянием
    после [put]. Границы извлекаются из проходов, инварианты сохраняются через
    [lower], а отдельная лемма доказывает строгое уменьшение в обеих ориентациях. *)
Definition unification_task_bind (current : unification_task)
    (a b : runtime_term) (todo : list equation) (x : variable)
    (t u : runtime_term) (mid : state)
    (E : task_work current = (a, b) :: todo)
    (W : (walk (store (task_state current)) a (LVar x) /\
          walk (store (task_state current)) b t) \/
         (walk (store (task_state current)) a t /\
          walk (store (task_state current)) b (LVar x)))
    (L : lower x t (task_state current) (Some (u, mid))) :
    {next : unification_task |
      task_work next = todo /\ task_state next = put x u mid /\
      unification_task_lt next current}.
Proof.
  assert (B : equations_below (next_id (task_state current))
      ((a, b) :: todo)) by (rewrite <- E; apply task_below).
  assert (Inv : fresh_state (put x u mid) /\
      store_normalizes (store (put x u mid)) /\
      equations_below (next_id (put x u mid)) todo).
  { destruct W as [[WA WB] | [WA WB]].
    - eapply walked_bind_preserves_search_invariants with
        (a' := LVar x) (b' := t); eauto using task_fresh, task_normalizes.
    - eapply walked_bind_preserves_search_invariants with
        (a' := t) (b' := LVar x); eauto using task_fresh, task_normalizes. }
  assert (X : fst x < next_id (task_state current) /\
      ids_below (next_id (task_state current)) t).
  { destruct W as [[WA WB] | [WA WB]].
    - destruct (walked_equation_search_bounds _ _ _ _ _ _
        (task_fresh current) B WA WB) as [A [B' BT]].
      split; [apply A; simpl; auto|exact B'].
    - destruct (walked_equation_search_bounds _ _ _ _ _ _
        (task_fresh current) B WA WB) as [A [B' BT]].
      split; [apply B'; simpl; auto|exact A]. }
  refine (exist _ {| task_work := todo; task_state := put x u mid;
    task_fresh := proj1 Inv; task_normalizes := proj1 (proj2 Inv);
    task_below := proj2 (proj2 Inv) |} _).
  simpl. repeat split; auto.
  eapply unification_task_bind_decreases; simpl; eauto;
    [exact (proj1 X)|exact (proj2 X)].
Defined.

(** Сертифицированный переход разложения сохраняет состояние и строит два новых
    ограниченных уравнения из компонентов пройденных пар. Доказательство меры
    позволяет передать полученную задачу рекурсивному вызову. *)
Definition unification_task_decompose (current : unification_task)
    (a b a1 a2 b1 b2 : runtime_term) (todo : list equation)
    (E : task_work current = (a, b) :: todo)
    (WA : walk (store (task_state current)) a (Con a1 a2))
    (WB : walk (store (task_state current)) b (Con b1 b2)) :
    {next : unification_task |
      task_work next = (a1, b1) :: (a2, b2) :: todo /\
      task_state next = task_state current /\
      unification_task_lt next current}.
Proof.
  assert (B : equations_below (next_id (task_state current))
      ((a, b) :: todo)) by (rewrite <- E; apply task_below).
  destruct (walked_equation_search_bounds _ _ _ _ _ _
    (task_fresh current) B WA WB) as [A [B' Tail]].
  apply ids_below_pair in A as [A1 A2].
  apply ids_below_pair in B' as [B1 B2].
  assert (Bounds : equations_below (next_id (task_state current))
      ((a1, b1) :: (a2, b2) :: todo)).
  { constructor; [split; assumption|].
    constructor; [split; assumption|exact Tail]. }
  refine (exist _ {| task_work := (a1, b1) :: (a2, b2) :: todo;
    task_state := task_state current; task_fresh := task_fresh current;
    task_normalizes := task_normalizes current; task_below := Bounds |} _).
  simpl. repeat split; auto.
  eapply unification_task_decompose_decreases; simpl; eauto.
Defined.

(** Шаг с переменной слева запускает конечный поиск [lower]: при неудаче
    возвращает [None] с выводом неудачи, при успехе вызывает продолжение на
    сертифицированной меньшей задаче и собирает вывод унификации. Продолжение
    предоставляет индукция по вполне обоснованному порядку. *)
Definition unification_task_left (current : unification_task)
    (a b : runtime_term) (todo : list equation) (x : variable)
    (t : runtime_term) (E : task_work current = (a, b) :: todo)
    (WA : walk (store (task_state current)) a (LVar x))
    (WB : walk (store (task_state current)) b t) (NE : LVar x <> t)
    (IH : forall next, unification_task_lt next current ->
      {r : option state | unify_work (task_work next) (task_state next) r}) :
    {r : option state | unify_work (task_work current) (task_state current) r}.
Proof.
  pose proof (task_below current) as B. rewrite E in B.
  destruct (walked_equation_search_bounds _ _ _ _ _ _
    (task_fresh current) B WA WB) as [BX [BT Tail]].
  assert (X : fst x < next_id (task_state current))
    by (apply BX; simpl; auto).
  destruct (search_lower x t (task_state current)
    (lower_terminates x t (task_state current) (task_fresh current)
      (task_normalizes current) X BT)) as [[[u mid]|] L].
  - destruct (unification_task_bind current a b todo x t u mid E
      (or_introl (conj WA WB)) L) as [next [NW [NS LT]]].
    destruct (IH next LT) as [r R]. exists r. rewrite E.
    eapply Unify_walk; [exact WA|exact WB|].
    eapply Unify_left_success; [exact NE|exact L|].
    now rewrite <- NW, <- NS.
  - exists None. rewrite E. eapply Unify_walk; [exact WA|exact WB|].
    eapply Unify_left_failure; eauto.
Defined.

(** Симметричный шаг с переменной справа и непеременной слева аналогично
    разбирает результат [lower], используя тот же меньший переход связывания и
    соответствующие правила правой стороны. *)
Definition unification_task_right (current : unification_task)
    (a b : runtime_term) (todo : list equation) (x : variable)
    (t : runtime_term) (E : task_work current = (a, b) :: todo)
    (WA : walk (store (task_state current)) a t)
    (WB : walk (store (task_state current)) b (LVar x))
    (NV : non_variable t)
    (IH : forall next, unification_task_lt next current ->
      {r : option state | unify_work (task_work next) (task_state next) r}) :
    {r : option state | unify_work (task_work current) (task_state current) r}.
Proof.
  pose proof (task_below current) as B. rewrite E in B.
  destruct (walked_equation_search_bounds _ _ _ _ _ _
    (task_fresh current) B WA WB) as [BT [BX Tail]].
  assert (X : fst x < next_id (task_state current))
    by (apply BX; simpl; auto).
  destruct (search_lower x t (task_state current)
    (lower_terminates x t (task_state current) (task_fresh current)
      (task_normalizes current) X BT)) as [[[u mid]|] L].
  - destruct (unification_task_bind current a b todo x t u mid E
      (or_intror (conj WA WB)) L) as [next [NW [NS LT]]].
    destruct (IH next LT) as [r R]. exists r. rewrite E.
    eapply Unify_walk; [exact WA|exact WB|].
    eapply Unify_right_success; [exact NV|exact L|].
    now rewrite <- NW, <- NS.
  - exists None. rewrite E. eapply Unify_walk; [exact WA|exact WB|].
    eapply Unify_right_failure; eauto.
Defined.

(** ** Конечный сертифицированный поиск

    Вычислитель поиска строится вполне обоснованной индукцией по мере задачи.
    Пустой список завершается успешно; для голов проходы существуют благодаря
    нормализуемости. Равные головы удаляются, переменные связываются, конфликт
    даёт неудачу, а пары разлагаются; каждый рекурсивный вызов сертифицирован.
    Индукционное предположение возвращает вычислимый результат с выводом,
    а не только доказательство существования в [Prop]. *)
Definition unify_task_search (current : unification_task) :
    {r : option state | unify_work (task_work current) (task_state current) r}.
Proof.
  induction current as [current IH] using
    (well_founded_induction_type unification_task_lt_wf).
  destruct (task_work current) as [|[a b] todo] eqn:E.
  - exists (Some (task_state current)). constructor.
  - pose proof (task_below current) as B. rewrite E in B.
    assert (A : walkable (store (task_state current)) a).
    { now apply store_normalizes_walkable, task_normalizes. }
    assert (C : walkable (store (task_state current)) b).
    { now apply store_normalizes_walkable, task_normalizes. }
    destruct (walk_certificate _ _ A) as [ha WA].
    destruct (walk_certificate _ _ C) as [hb WB].
    destruct (walked_equation_search_bounds _ _ _ _ _ _
      (task_fresh current) B WA WB) as [BA [BB BT]].
    destruct (runtime_term_eq_dec ha hb) as [Equal|Different].
    + subst hb.
      destruct (unification_task_drop current a b todo E)
        as [next [NW [NS LT]]].
      destruct (IH next LT) as [r R].
      exists r. eapply Unify_walk; [exact WA|exact WB|].
      apply Unify_equal. now rewrite <- NW, <- NS.
    + destruct ha as [x|x|z|c|a1 a2];
        destruct hb as [y|y|z'|d|b1 b2];
        try destruct z; try destruct z'.
      all: try match goal with
      | WA : walk _ ?aa (LVar ?v), WB : walk _ ?bb ?t |- _ =>
          destruct (unification_task_left current aa bb todo v t E WA WB
            Different IH) as [r R]; exists r; now rewrite E in R
      end.
      all: try match goal with
      | WA : walk _ ?aa ?t, WB : walk _ ?bb (LVar ?v) |- _ =>
          let NV := fresh in assert (NV : non_variable t) by exact I;
          destruct (unification_task_right current aa bb todo v t E WA WB
            NV IH) as [r R]; exists r; now rewrite E in R
      end.
      all: try solve [exists None; eapply Unify_walk; [exact WA|exact WB|];
        apply Unify_clash; constructor; congruence].
      destruct (unification_task_decompose current a b a1 a2 b1 b2 todo
        E WA WB) as [next [NW [NS LT]]].
      destruct (IH next LT) as [r R]. exists r.
      eapply Unify_walk; [exact WA|exact WB|].
      eapply Unify_pair; [exact Different|].
      rewrite NW, NS in R. exact R.
Defined.

(** Упаковывает корректные входы в задачу и запускает вычислитель, возвращая
    результат с выводом внутреннего отношения [unify_work]. *)
Definition unify_work_terminates (work : list equation) (s : state)
    (FS : fresh_state s) (SN : store_normalizes (store s))
    (B : equations_below (next_id s) work) :
    {r : option state | unify_work work s r} :=
  unify_task_search {| task_work := work; task_state := s; task_fresh := FS;
    task_normalizes := SN; task_below := B |}.

(** Завершение публичной унификации следует из завершения [unify_work]:
    нормализуемость хранилища обеспечивает предварительное условие [unify]. *)
Definition unify_terminates (work : list equation) (s : state)
    (FS : fresh_state s) (SN : store_normalizes (store s))
    (B : equations_below (next_id s) work) :
    {r : option state | unify work s r}.
Proof.
  destruct (unify_work_terminates work s FS SN B) as [r R].
  exists r. constructor; [now apply store_normalizes_normal_work|exact R].
Defined.

(** Извлекает вычисленный необязательный результат из сертифицированного поиска,
    отбрасывая вторую компоненту зависимой пары. *)
Definition unify_result (work : list equation) (s : state)
    (FS : fresh_state s) (SN : store_normalizes (store s))
    (B : equations_below (next_id s) work) : option state :=
  proj1_sig (unify_terminates work s FS SN B).

(** Извлечённый результат удовлетворяет [unify]: доказательство является
    второй компонентой той же пары, из которой взят результат. *)
Theorem unify_result_correct : forall work s FS SN B,
    unify work s (unify_result work s FS SN B).
Proof. intros; exact (proj2_sig (unify_terminates work s FS SN B)). Qed.

End UnificationSearchImplementation.
Export UnificationSearchImplementation.

(** Реляционная спецификация в точности характеризует вычисленный результат.
    Вперёд применяется детерминированность [unify] вместе с корректностью
    вычислителя, назад — подстановка равного результата в эту корректность. *)
Theorem unify_iff_unify_result : forall work s FS SN B r,
    unify work s r <-> unify_result work s FS SN B = r.
Proof.
  intros work s FS SN B r; split.
  - intro H. eapply unify_deterministic; [apply unify_result_correct|exact H].
  - intro E. rewrite <- E. apply unify_result_correct.
Qed.
