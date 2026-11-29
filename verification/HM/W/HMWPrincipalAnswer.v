From Stdlib Require Import List Arith Lia.
From Stdlib Require Arith.Cantor.
Import ListNotations.
Require Import Terms Store Streams TermBinders Substitution.SubstitutionNormal
  Rule.Search.RuleSearch
  Rule.Search.Invariants.RuleSearchInvariants
  HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalSuppliedFrames
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeTypeCodec
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeContextRepresentation
  HM.Declarative.HMDeclarativeEquivalence
  HM.Declarative.Completeness.HMDeclarativeCompletenessCommon
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  HM.Program.HMProgramAnswerMultiplicity
  HM.W.HMWExecution HM.W.HMWSearch.

Module RF := RuleFormulas.
Module RS := RuleSearch.

(** * Главный тип из состояния ответа

    В корне синтаксически заданы выражение и список ключей, а типовой
    порт оставлен логической переменной. Стартовое хранилище пусто,
    лексический стек состоит из предоставленных фактных кадров,
    представляющих одно Γ при любой подстановке. В этих условиях можно
    совместить бюджет одной выдачи с полнотой для отдельных экземпляров.
    Сначала получим представление экземпляров, затем прочитаем главный
    тип из нормальной формы порта в самом выданном состоянии. *)

(** Состояние корня резервирует все идентификаторы ниже данной границы,
    не добавляя ни одного уравнения для результата. *)
Definition hm_w_query_initial (bound : nat) : state :=
  {| store := StoreImpl.empty; next_id := bound |}.

(** Корневой лист для вывода одного типа. *)
Definition hm_w_type_root local keys E level bound q : RS.search_tree :=
  RS.RLeaf (local ++ hm_context) closed_environment level
    (typeof (encode_expr E) (hm_names keys) (LVar q))
    (hm_w_query_initial bound).

(** Начальная конфигурация этого листа. *)
Local Definition hm_w_type_query local keys E level bound q :
    RS.configuration :=
  RS.RRunning (hm_w_type_root local keys E level bound q).

(** Модель только результирующей позиции. Остальные логические
    переменные при такой интерпретации не меняются. *)
Definition hm_w_query_model := instance_single.

(** Значение выделенной позиции — заданный код результата. *)
Lemma hm_w_query_model_at : forall q u, hm_w_query_model q u q = u.
Proof. exact instance_single_at. Qed.

(** Достаточно проверить область видимости в выделенной позиции. *)
Lemma hm_w_query_model_scoped : forall q u,
  scoped_term (snd q) u -> scoped_instance (hm_w_query_model q u).
Proof. exact instance_single_scoped. Qed.

(** Корректность корня, форма стека и его неподвижное декларативное
    представление. В частности, все интерпретации, использованные при
    сравнении ответов, оставляют представление одного и того же Γ. *)
Definition hm_w_fixed_query local keys gamma E level bound q : Prop :=
  fst q < bound /\
  RS.leaf_wf (local ++ hm_context) closed_environment level
    (typeof (encode_expr E) (hm_names keys) (LVar q))
    (hm_w_query_initial bound) /\
  hm_supplied_frames keys local /\
  forall rho, hm_open_context_representation rho (hm_names keys)
    local gamma keys.

(** При фиксированном стеке с границей [n] порт получает следующее
    число [n], а счётчик становится [S n]. Ни одно старое имя стека
    или списка его ключей не совпадает с ID результата. *)
Theorem hm_w_fixed_query_fresh_port : forall local keys gamma E level n,
  RF.context_wf n level (local ++ hm_context) ->
  runtime_wf n level (hm_names keys) ->
  hm_supplied_frames keys local ->
  (forall rho, hm_open_context_representation rho (hm_names keys)
    local gamma keys) ->
  hm_w_fixed_query local keys gamma E level (S n) (n, level).
Proof.
  intros local keys gamma E level n Ctx Names Stack Rep.
  split; [simpl; lia|]. split; [|now split].
  unfold RS.leaf_wf. simpl next_id.
  split.
  - unfold search_state_wf, hm_w_query_initial. simpl.
    split; [|split; [apply empty_store_normalizes|]];
      intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate.
  - split.
    + eapply RuleSearchInvariants.context_wf_mono; [| |exact Ctx]; lia.
    + split; [intros []|]. unfold typeof, args3. simpl.
      split; [apply encode_expr_wf|]. split.
      * apply proof_term_to_formula_term_wf.
        eapply runtime_wf_mono; [| |exact Names]; lia.
      * lia.
Qed.

(** Уровень свежего порта можно вычислить при предоставлении стека.
    Повышение уровня не меняет кадры, выражение либо идентификаторы.
    Требуется, чтобы свободные параметры Γ уже имели eigen-коды;
    в частности, повышением уровня нельзя заморозить логический лист. *)
Corollary hm_w_fixed_query_rigid_fresh_port :
  forall local keys gamma E level n,
  RF.context_wf n level (local ++ hm_context) ->
  runtime_wf n level (hm_names keys) ->
  hm_supplied_frames keys local ->
  (forall rho, hm_open_context_representation rho (hm_names keys)
    local gamma keys) ->
  (forall x, In x (env_fv gamma) ->
    exists v, hm_open_eigen_leaf (Cantor.of_nat x) = Terms.EVar v) ->
  let l := Nat.max level (hm_w_parameter_level gamma) in
  hm_w_fixed_query local keys gamma E l (S n) (n, l) /\
  hm_w_rigid_query_env gamma l.
Proof.
  intros local keys gamma E level n Ctx Names Stack Rep Rigid l.
  split.
  - apply hm_w_fixed_query_fresh_port; [| |exact Stack|exact Rep].
    + eapply RuleSearchInvariants.context_wf_mono;
        [apply Nat.le_refl|apply Nat.le_max_l|exact Ctx].
    + eapply runtime_wf_mono;
        [apply Nat.le_refl|apply Nat.le_max_l|exact Names].
  - apply hm_w_rigid_query_env_at_level; [apply Nat.le_max_r|exact Rigid].
Qed.

(** Бюджет одной выдачи и однозначность переходов дают равенство
    состояний ответа даже из разных трасс одного корня. Это не
    утверждение о завершении поиска. *)
Lemma hm_w_fixed_query_at_most_one : forall local keys gamma E level bound q,
  hm_w_fixed_query local keys gamma E level bound q ->
  at_most_one_answer (hm_w_type_root local keys E level bound q).
Proof.
  intros local keys gamma E level bound q (_ & Root & Stack & _).
  intros out other A B.
  exact (hm_canonical_typeof_unique_answer local keys level E (LVar q)
    (hm_w_query_initial bound) out other Stack Root A B).
Qed.

(** Ограничение одной трассы: заданный код типа встречается как
    представленный экземпляр тогда и только тогда, когда его принимает W.
    Для существования применяется полнота; для обратного направления
    достаточно уже имеющегося фактического ответа. *)
Local Lemma hm_w_fixed_query_instance_trace_iff :
  forall local keys gamma E level bound q tr T,
  hm_w_fixed_query local keys gamma E level bound q ->
  RS.executes (hm_w_type_query local keys E level bound q) tr ->
  scoped_term (snd q) (hm_open_eigen_encode_type T) ->
  (hm_w_accepts gamma E T <->
    exists out, in_stream (RS.RAnswer out) tr /\
      represents_below bound
        (hm_w_query_model q (hm_open_eigen_encode_type T)) out).
Proof.
  intros local keys gamma E level bound q tr T
    (Old & Root & Stack & Rep) Run Scope.
  set (rho := hm_w_query_model q (hm_open_eigen_encode_type T)).
  assert (Expr : Terms.instance rho (encode_expr E) = encode_expr E)
    by (apply hm_ground_expression_instance, encode_expr_ground).
  assert (TypeEq : Terms.instance rho (LVar q) =
    hm_open_eigen_encode_type T) by apply hm_w_query_model_at.
  split.
  - intro Accepted.
    apply (proj1 (hm_w_iff_fohh_answer local (hm_names keys) (encode_expr E)
      (LVar q) gamma E T keys level (hm_w_query_initial bound)
      empty_store_normalizes rho Stack (Rep rho) Expr TypeEq Root
      ltac:(intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate)
      (hm_w_query_model_scoped _ _ Scope)) Accepted tr Run).
  - intros [out [Answer Represents]]. apply hm_w_accepts_iff_typing.
    destruct (hm_open_context_represented_answer_declarative
      local (hm_names keys) (encode_expr E) (LVar q) gamma T keys level
      (hm_w_query_initial bound) rho out tr (Rep rho) TypeEq Root Run
      Answer Represents) as [E' [Expr' Typed]].
    rewrite Expr in Expr'. apply encode_expr_injective in Expr'.
    now subst E'.
Qed.

(** Если буквальный код [T] допустим на уровне порта, W принимает [T]
    в точности тогда, когда некоторое наблюдаемое состояние представляет
    модель с этим кодом. Для прямого направления выбираем существующее
    исполнение корректного корня; трасса не является параметром теоремы. *)
Theorem hm_w_fixed_query_instance_iff :
  forall local keys gamma E level bound q T,
  hm_w_fixed_query local keys gamma E level bound q ->
  scoped_term (snd q) (hm_open_eigen_encode_type T) ->
  (hm_w_accepts gamma E T <->
    exists out, search_answer (hm_w_type_root local keys E level bound q)
      out /\ represents_below bound
        (hm_w_query_model q (hm_open_eigen_encode_type T)) out).
Proof.
  intros local keys gamma E level bound q T Fixed Scope. split.
  - intro Typed. pose proof Fixed as (_ & Root & _).
    pose proof (RuleSearchInvariants.leaf_future_ready _ _ _ _ _ _ Root)
      as Ready.
    change (RS.future_ready (hm_w_type_root local keys E level bound q))
      in Ready.
    set (tr := RS.ready_trace (hm_w_type_query local keys E level bound q)
      Ready).
    assert (Run : RS.executes (hm_w_type_query local keys E level bound q) tr)
      by apply RS.ready_trace_executes.
    destruct (proj1 (hm_w_fixed_query_instance_trace_iff local keys gamma E
      level bound q tr T Fixed Run Scope) Typed) as [out [Answer Represents]].
    exists out. split; [now exists tr|exact Represents].
  - intros [out [[tr [Run Answer]] Represents]].
    apply (proj2 (hm_w_fixed_query_instance_trace_iff local keys gamma E
      level bound q tr T Fixed Run Scope)). now exists out.
Qed.

(** Если буквальный код главного монотипа [p] допустим на уровне порта,
    полнота даёт ответ, представляющий этот код. При бюджете одного
    ответа то же состояние представляет буквальный код любого
    экземпляра [Gen gamma p], допустимого на уровне порта, и только
    такие типы среди допустимых. Остаточная модель может зависеть
    от экземпляра, но состояние ответа фиксируется до его выбора. *)
Theorem hm_w_fixed_query_one_answer_covers :
  forall local keys gamma E level bound q p,
  hm_w_fixed_query local keys gamma E level bound q ->
  at_most_one_answer (hm_w_type_root local keys E level bound q) ->
  hm_w_infer gamma E = Some p ->
  scoped_term (snd q) (hm_open_eigen_encode_type p) ->
  exists out, search_answer (hm_w_type_root local keys E level bound q)
    out /\
    represents_below bound (hm_w_query_model q (hm_open_eigen_encode_type p))
      out /\
    forall T, scoped_term (snd q) (hm_open_eigen_encode_type T) ->
      (HMDeclarativeSyntax.instance (Gen gamma p) T <->
        represents_below bound
          (hm_w_query_model q (hm_open_eigen_encode_type T)) out).
Proof.
  intros local keys gamma E level bound q p Root Unique W Scope.
  assert (Accepted : hm_w_accepts gamma E p)
    by (apply hm_w_accepts_iff_typing; now apply hm_w_infer_sound).
  destruct (proj1 (hm_w_fixed_query_instance_iff local keys gamma E level
    bound q p Root Scope) Accepted) as [out [Answer Principal]].
  exists out. split; [exact Answer|]. split; [exact Principal|].
  intros T TScope.
  pose proof (hm_w_fixed_query_instance_iff local keys gamma E level bound
    q T Root TScope) as Spec.
  unfold hm_w_accepts in Spec. rewrite W in Spec.
  split.
  - intro Inst. destruct (proj1 Spec Inst) as [other [Event Represented]].
    now rewrite (Unique out other Answer Event).
  - intro Represents. apply (proj2 Spec). now exists out.
Qed.

(** Представление на начальной границе, в частности, факторизует
    значение порта через его фактическую нормальную форму. *)
Lemma hm_w_query_result_factors : forall bound q out u
    (N : store_normalizes (store out)),
  fst q < bound ->
  represents_below bound (hm_w_query_model q u) out ->
  exists delta, scoped_instance delta /\ store_model delta (store out) /\
    Terms.instance delta (normal_substitution (store out) N q) = u.
Proof.
  intros bound q out u N Old Represented.
  rewrite <- (hm_w_query_model_at q u).
  exact (represents_below_normal_result bound q out
    (hm_w_query_model q u) N Old Represented).
Qed.

(** Для фактического ответа нормальное чтение порта допустимо по уровню.
    Ремонт сохраняет распознанные конструкторы типов и логические
    и eigen-листья в типовых позициях, заменяя нетиповые подтермы
    на [tint]. Семантическая корректность и отражение дают типизацию
    этого исправленного чтения; сырой сорт ещё не установлен. *)
Local Lemma hm_w_fixed_query_repaired_answer :
  forall local keys gamma E level bound q out,
  hm_w_fixed_query local keys gamma E level bound q ->
  search_answer (hm_w_type_root local keys E level bound q) out ->
  exists N : store_normalizes (store out),
    forall N' : store_normalizes (store out),
    scoped_term (snd q) (normal_substitution (store out) N' q) /\
    exists A, open_context_repair_type
      (normal_substitution (store out) N' q) = hm_open_eigen_encode_type A /\
      hm_has_type gamma E A.
Proof.
  intros local keys gamma E level bound q out
    (_ & Root & _ & Rep) [tr [Run Answer]].
  destruct (hm_open_context_actual_answer_repaired local E (LVar q) gamma keys level
    (hm_w_query_initial bound) out tr (fun rho _ => Rep rho) Root Run Answer)
    as [N Read].
  exists N. intro N'. destruct (Read N') as [Scoped Typed].
  exact (conj (Scoped q) Typed).
Qed.

(** Исправленный код допустим на уровне порта, поэтому полнота даёт
    состояние, представляющее этот код. Единственность отождествляет
    его с фактическим [out]. Факторизация даёт остаток, который переводит
    сырое нормальное чтение порта в его же исправление. По
    [open_context_repair_reflect] сырое чтение уже сортировано, поэтому
    [open_context_repair_fixed] показывает, что ремонт ничего не меняет. *)
Local Lemma hm_w_fixed_query_readback_from_repair :
  forall local keys gamma E level bound q out
    (N : store_normalizes (store out)),
  hm_w_fixed_query local keys gamma E level bound q ->
  at_most_one_answer (hm_w_type_root local keys E level bound q) ->
  search_answer (hm_w_type_root local keys E level bound q) out ->
  scoped_term (snd q) (normal_substitution (store out) N q) ->
  (exists A, open_context_repair_type
    (normal_substitution (store out) N q) = hm_open_eigen_encode_type A /\
    hm_has_type gamma E A) ->
  exists A, normal_substitution (store out) N q =
    hm_open_eigen_encode_type A /\ hm_has_type gamma E A.
Proof.
  intros local keys gamma E level bound q out N Fixed Unique Answer
    Scoped [A [Code Typed]].
  pose proof Fixed as (Old & _).
  assert (RepairScoped : scoped_term (snd q) (hm_open_eigen_encode_type A)).
  { rewrite <- Code. now apply hm_w_repair_scoped. }
  assert (Accepted : hm_w_accepts gamma E A)
    by (now apply hm_w_accepts_iff_typing).
  destruct (proj1 (hm_w_fixed_query_instance_iff local keys gamma E level
    bound q A Fixed RepairScoped)
    Accepted) as [other [Event Represents]].
  rewrite <- (Unique out other Answer Event) in Represents.
  destruct (hm_w_query_result_factors _ _ _ _ N Old Represents)
    as [delta [_ [_ Factor]]].
  assert (Sorted : hm_type_code (fun _ => True)
    (normal_substitution (store out) N q)).
  { eapply open_context_repair_reflect. rewrite Code. exact Factor. }
  rewrite open_context_repair_fixed in Code by exact Sorted.
  now exists A.
Qed.

(** Читается сырая нормальная проекция порта: она сама кодирует тип,
    а не только после исправления в доказательстве. *)
Theorem hm_w_fixed_query_readback :
  forall local keys gamma E level bound q out
    (N : store_normalizes (store out)),
  hm_w_fixed_query local keys gamma E level bound q ->
  at_most_one_answer (hm_w_type_root local keys E level bound q) ->
  search_answer (hm_w_type_root local keys E level bound q) out ->
  exists A, normal_substitution (store out) N q =
    hm_open_eigen_encode_type A /\ hm_has_type gamma E A.
Proof.
  intros local keys gamma E level bound q out N Fixed Unique Answer.
  destruct (hm_w_fixed_query_repaired_answer local keys gamma E level bound
    q out Fixed Answer) as [_ Read].
  destruct (Read N) as [Scoped Typed].
  eapply hm_w_fixed_query_readback_from_repair; eassumption.
Qed.

(** Для фиксированного запроса с бюджетом одного ответа и свободными
    именами Γ, закреплёнными допустимыми eigen-кодами, успех W даёт
    единственное состояние ответа. Нормальное чтение порта уже без
    ремонта кодирует главный тип; схема этого типа совпадает со схемой
    W по всем декларативным экземплярам. Представление проверяется
    не для буквального входного кода [T], а после переиндексации:
    гибкие имена получают ID не ниже [bound] на уровне ноль, свободные
    имена Γ сохраняются. Обратная подстановка возвращает исходный тип. *)
Theorem hm_w_fixed_query_principal_answer :
  forall local keys gamma E level bound q p,
  hm_w_fixed_query local keys gamma E level bound q ->
  hm_w_rigid_query_env gamma (snd q) ->
  at_most_one_answer (hm_w_type_root local keys E level bound q) ->
  hm_w_infer gamma E = Some p ->
  exists out (N : store_normalizes (store out)) A,
    (forall other,
      search_answer (hm_w_type_root local keys E level bound q) other
      <-> other = out) /\
    normal_substitution (store out) N q = hm_open_eigen_encode_type A /\
    hm_decl_principal_type gamma E A /\
    forall T,
      (HMDeclarativeSyntax.instance (Gen gamma p) T <->
        HMDeclarativeSyntax.instance (Gen gamma A) T) /\
      (HMDeclarativeSyntax.instance (Gen gamma p) T <->
        represents_below bound
          (hm_w_query_model q (hm_open_eigen_encode_type
            (hm_w_compact_type gamma bound T))) out).
Proof.
  intros local keys gamma E level bound q p Fixed Rigid Unique W.
  assert (Accepted : hm_w_accepts gamma E (hm_w_compact_type gamma bound p)).
  { unfold hm_w_accepts. rewrite W. apply hm_w_compact_instance. }
  destruct (proj1 (hm_w_fixed_query_instance_iff local keys gamma E level
    bound q (hm_w_compact_type gamma bound p) Fixed
    (hm_w_compact_type_scoped _ _ _ _ Rigid)) Accepted) as [out [Answer _]].
   pose proof Fixed as (Old & _).
   destruct (hm_w_fixed_query_repaired_answer local keys gamma E level bound
     q out Fixed Answer) as [N Read].
   destruct (Read N) as [Scoped Typed].
   destruct (hm_w_fixed_query_readback_from_repair local keys gamma E level
     bound q out N Fixed Unique Answer Scoped Typed) as [A [Code TypedA]].
  assert (Cover : forall T, hm_has_type gamma E T <->
    represents_below bound (hm_w_query_model q (hm_open_eigen_encode_type
      (hm_w_compact_type gamma bound T))) out).
  { intros T.
    pose proof (hm_w_fixed_query_instance_iff local keys gamma E level
      bound q (hm_w_compact_type gamma bound T) Fixed
      (hm_w_compact_type_scoped _ _ _ _ Rigid)) as Eq.
    rewrite hm_w_accepts_iff_typing in Eq. split.
    - intro TypedT.
      assert (TypedC :
        hm_has_type gamma E (hm_w_compact_type gamma bound T)).
      { eapply hm_decl_gen_instance_typable; [exact TypedT|].
        apply hm_w_compact_instance. }
      destruct (proj1 Eq TypedC) as [other [Event Represents]].
      now rewrite (Unique out other Answer Event).
    - intro Represents.
      eapply hm_decl_gen_instance_typable.
      + apply (proj2 Eq). now exists out.
      + eapply hm_w_compact_instance_back; exact Rigid. }
  assert (PrincipalA : hm_decl_principal_type gamma E A).
  { split; [exact TypedA|]. intros T Typ.
    destruct (hm_w_query_result_factors _ _ _ _ N Old
      (proj1 (Cover T) Typ)) as [delta [_ [_ Factor]]].
    rewrite Code in Factor.
    eapply hm_decl_gen_instance_transitive
      with (b := hm_w_compact_type gamma bound T).
    - eapply hm_w_runtime_factor_is_instance; [exact Rigid|exact Factor].
    - eapply hm_w_compact_instance_back; exact Rigid. }
  exists out, N, A. split.
  { intro other. split; [intro Event; exact (Unique other out Event Answer)|].
    intros ->. exact Answer. }
  split; [exact Code|].
  split; [exact PrincipalA|]. intros T.
  assert (WType : HMDeclarativeSyntax.instance (Gen gamma p) T <->
    hm_has_type gamma E T).
  { pose proof (hm_w_accepts_iff_typing gamma E T) as Spec.
    unfold hm_w_accepts in Spec. now rewrite W in Spec. }
  split.
  - rewrite WType. split; [apply (proj2 PrincipalA)|].
    eapply hm_decl_gen_instance_typable; exact TypedA.
  - now rewrite WType, Cover.
Qed.

(** При отказе W множество состояний ответа пусто. В частности, из
    множества не отбрасываются ответы с несортированным результатом. *)
Corollary hm_w_fixed_query_no_answer :
  forall local keys gamma E level bound q,
  hm_w_fixed_query local keys gamma E level bound q ->
  hm_w_infer gamma E = None ->
  forall out,
    ~ search_answer (hm_w_type_root local keys E level bound q) out.
Proof.
  intros local keys gamma E level bound q (_ & Root & _ & Rep)
    W out [tr [Run Answer]].
  apply (hm_w_failure_no_fohh_answer local E (LVar q)
    gamma keys level (hm_w_query_initial bound) (fun rho _ => Rep rho) Root W).
  now exists out, tr.
Qed.

(** ** Пустое либо одноэлементное множество состояний ответа

    Теорема о множестве состояний, наблюдаемых в исполнениях одного
    фиксированного запроса. При [None] множество пусто, и дополнительной
    жёсткости кодов Γ не требуется.
    При [Some p] свободные имена Γ должны иметь eigen-коды на уровне
    порта или ниже. Сырая нормальная проекция единственного ответа
    не зависит от свидетельства нормализуемости и кодирует главный тип.
    Прочитанный тип и [p] связаны переименованиями, взаимно обратными
    на поддержках типов; оба фиксируют все свободные имена Γ.
    Для представления экземпляров используется компактный код:
    гибкие имена переиндексируются за исходной границей на уровне ноль.
    Это кодирование модели экземпляра, а не изменение запроса.
    Поэтому не требуется допустимость произвольного буквального кода
    экземпляра на уровне порта. Ни пустота множества, ни единственность
    состояния не утверждают завершения потока. *)
Theorem hm_w_fixed_query_answer_set :
  forall local keys gamma E level bound q,
  hm_w_fixed_query local keys gamma E level bound q ->
  let root := hm_w_type_root local keys E level bound q in
  match hm_w_infer gamma E with
  | None => forall out, ~ search_answer root out
  | Some p =>
      hm_w_rigid_query_env gamma (snd q) ->
      exists out A,
        (forall other, search_answer root other <-> other = out) /\
        store_normalizes (store out) /\
        (forall N : store_normalizes (store out),
          normal_substitution (store out) N q = hm_open_eigen_encode_type A /\
          hm_type_code (fun _ => True) (normal_substitution (store out) N q)) /\
        hm_decl_principal_type gamma E A /\
        hm_w_same_type_up_to_names gamma p A /\
        forall T,
          (HMDeclarativeSyntax.instance (Gen gamma p) T <->
            represents_below bound
              (hm_w_query_model q (hm_open_eigen_encode_type
                (hm_w_compact_type gamma bound T))) out)
  end.
Proof.
  intros local keys gamma E level bound q Fixed root.
  destruct (hm_w_infer gamma E) as [p|] eqn:W.
  - intro Rigid.
    destruct (hm_w_fixed_query_principal_answer local keys gamma E level
      bound q p Fixed Rigid
      (hm_w_fixed_query_at_most_one _ _ _ _ _ _ _ Fixed) W)
      as (out & N & A & Singleton & Code & Principal & Instances).
    exists out, A. split; [exact Singleton|]. split; [exact N|].
    split.
    + intro Other.
      assert (Eq : normal_substitution (store out) Other q =
        normal_substitution (store out) N q).
      { eapply normal_deterministic; apply normal_substitution_correct. }
      rewrite Eq, Code. split; [reflexivity|apply hm_open_eigen_encode_sorted].
    + split; [exact Principal|]. split.
      * apply hm_w_mutual_instance_renaming.
        -- apply (proj2 (hm_w_infer_principal _ _ _ W)), (proj1 Principal).
        -- apply (proj2 Principal). now apply hm_w_infer_sound.
      * intros T. exact (proj2 (Instances T)).
  - exact (hm_w_fixed_query_no_answer _ _ _ _ _ _ _ Fixed W).
Qed.
