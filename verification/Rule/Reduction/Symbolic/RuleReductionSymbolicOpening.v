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
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.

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
Module SC := RuleSearchCompletenessSymbolic.
Module SI := RulePreparationSymbolicInterface.
Module RS := RuleSearch.
Module RSI := RuleSearchInvariants.
Module Sched := RuleSearchScheduling.

Require Export Rule.Reduction.Symbolic.RuleReductionSymbolicSupport.

(** * Как открыть обобщённые имена свежими параметрами?

    Поддержка показывает, что должно остаться неизменным. Для выбранных
    имён строятся различные eigen-свидетели с общей конечной границей. *)

(** Если оценка фиксирует все логические имена терма, она фиксирует и
    весь терм; eigen-имена, константы и вложенные пары обрабатываются
    структурно, без расширения равенства функций. *)
Lemma symbolic_term_fixed_by_live_names :
  forall alpha t,
    (forall v, In v (term_logical_support t) -> alpha v = LVar v) ->
    instance alpha t = t.
Proof.
  intros alpha t. induction t as [x|x|x|c|a IHa b IHb]; intro Fixed;
    simpl in *; try reflexivity.
  - apply Fixed. now left.
  - destruct x.
  - f_equal.
    + apply IHa. intros v V. apply Fixed. apply in_or_app. now left.
    + apply IHb. intros v V. apply Fixed. apply in_or_app. now right.
Qed.

(** Обратный индекс имени в конечном списке символических кванторов:
    позиция головы равна длине хвоста. Это позволяет использовать
    последовательные свежие eigen-ID независимо от порядка списка. *)
Fixpoint symbolic_eigen_index (ys : list variable) (v : variable) : option nat :=
  match ys with
  | [] => None
  | y :: rest =>
      if variable_eq_dec v y then Some (length rest)
      else symbolic_eigen_index rest v
  end.

(** Индекс существует в точности для имени списка и строго меньше его
    длины. Повторы здесь не запрещаются. *)
Lemma symbolic_eigen_index_spec :
  forall ys v, In v ys <-> exists i, symbolic_eigen_index ys v = Some i.
Proof.
  induction ys as [|y ys IH]; intros v; simpl.
  - split; [contradiction|intros [i H]; discriminate].
  - destruct (variable_eq_dec v y) as [E|E].
    + split; [intros _; eauto|intros _; now left].
    + rewrite IH. split.
      * intros [H|H]; [congruence|exact H].
      * intros H. now right.
Qed.

(** Найденный индекс всегда ограничен длиной конечного списка. *)
Lemma symbolic_eigen_index_bound :
  forall ys v i, symbolic_eigen_index ys v = Some i -> i < length ys.
Proof.
  induction ys as [|y ys IH]; intros v i H; simpl in *; [discriminate|].
  destruct (variable_eq_dec v y).
  - inversion H; subst. lia.
  - specialize (IH v i H). lia.
Qed.

(** Попарно различные имена получают разные eigen-ID; доказательство
    конструктивно и не зависит от выбора представления кванторов. *)
Lemma symbolic_eigen_index_injective :
  forall ys, NoDup ys -> forall x y i,
    symbolic_eigen_index ys x = Some i ->
    symbolic_eigen_index ys y = Some i -> x = y.
Proof.
  induction ys as [|z ys IH]; intros ND x y i X Y; simpl in *;
    [discriminate|].
  destruct (variable_eq_dec x z) as [XZ|XZ];
    destruct (variable_eq_dec y z) as [YZ|YZ].
  - congruence.
  - inversion X; subst i. pose proof (symbolic_eigen_index_bound ys y _ Y). lia.
  - inversion Y; subst i. pose proof (symbolic_eigen_index_bound ys x _ X). lia.
  - inversion ND as [|? ? _ Tail]; subst.
    eapply IH; eauto.
Qed.

(** Подстановка одновременно заменяет выбранные логические имена на
    eigen-переменные заданного уровня; остальные имена остаются прежними. *)
Definition symbolic_open_eigen_assignment
    (ys : list variable) (base level : nat) (v : variable) : runtime_term :=
  match symbolic_eigen_index ys v with
  | Some i => EVar (base + i, level)
  | None => LVar v
  end.

(** Вне списка обобщаемых имён eigen-открытие оставляет имя буквально
    неподвижным. *)
Lemma symbolic_open_eigen_outside :
  forall ys base level x,
    ~ In x ys -> symbolic_open_eigen_assignment ys base level x = LVar x.
Proof.
  intros ys base level x NotIn. unfold symbolic_open_eigen_assignment.
  destruct (symbolic_eigen_index ys x) as [i|] eqn:E; [|reflexivity].
  exfalso. apply NotIn. apply symbolic_eigen_index_spec. now exists i.
Qed.

(** Если term не содержит открываемых имён, eigen-открытие не меняет его.
    Это применимо к контекстным и захваченным образам, когда их
    непересечение с символическим списком кванторов доказано отдельно. *)
Lemma symbolic_open_eigen_avoiding :
  forall ys base level t,
    (forall x, In x ys -> ~ In x (term_logical_support t)) ->
    instance (symbolic_open_eigen_assignment ys base level) t = t.
Proof.
  intros ys base level t Avoid.
  apply symbolic_term_fixed_by_live_names. intros x X.
  apply symbolic_open_eigen_outside. intro Y. exact (Avoid x Y X).
Qed.

(** При построении списка свидетелей как [map f xs] их чтение по имени
    возвращает именно [f x]. Повторное имя не создаёт неоднозначности,
    поскольку на всех его позициях используется одна и та же функция. *)
Lemma symbolic_quantified_assignment_map :
  forall xs (f : variable -> runtime_term) x,
    In x xs ->
    RuleDerivedWitnesses.quantified_witness_assignment xs (map f xs) x = f x.
Proof.
  induction xs as [|y ys IH]; intros f x InX; simpl in *; [contradiction|].
  destruct (variable_eq_dec x y) as [E|E].
  - now subst x.
  - destruct InX as [H|H]; [congruence|]. now apply IH.
Qed.

(** Подстановка, допустимая на данном уровне для всех встречающихся
    логических имён, сохраняет допустимость runtime-терма на этом уровне.
    В отличие от [scoped_instance], она допускает замену старого имени
    eigen-переменной более высокого текущего уровня. *)
Lemma symbolic_instance_scoped_at_level :
  forall t rho level,
    scoped_term level t ->
    (forall x, snd x <= level -> scoped_term level (rho x)) ->
    scoped_term level (instance rho t).
Proof.
  intros t. induction t as [x|x|x|c|a IHa b IHb];
    intros rho level Scoped Images; simpl in *; try exact I; try assumption.
  - now apply Images.
  - destruct x.
  - destruct Scoped. split; [eapply IHa|eapply IHb]; eauto.
Qed.

(** Одновременное eigen-открытие сохраняет допустимость терма на текущем
    уровне, если исходный терм на нём допустим. *)
Lemma symbolic_open_eigen_scoped :
  forall ys base level t,
    scoped_term level t ->
    scoped_term level (instance (symbolic_open_eigen_assignment ys base level) t).
Proof.
  intros ys base level t Scoped.
  eapply symbolic_instance_scoped_at_level; [exact Scoped|].
  intros x X. unfold symbolic_open_eigen_assignment.
  destruct (symbolic_eigen_index ys x); simpl; lia.
Qed.

(** Для произвольного конечного списка натуральных ID конструктивно
    выбирается общая строгая граница. *)
Lemma symbolic_finite_nats_bound :
  forall xs : list nat, exists bound, forall x, In x xs -> x < bound.
Proof.
  induction xs as [|x xs [n IH]].
  - exists 0. intros y [].
  - exists (S (Nat.max x n)). intros y [E|I]; [subst y|specialize (IH y I)]; lia.
Qed.

(** Список конкретных runtime-термов всегда имеет общую конечную границу
    ID, даже если построившая его оценка в целом бесконечна. *)
Lemma symbolic_finite_terms_ids_bound :
  forall ts : list runtime_term, exists bound, Forall (ids_below bound) ts.
Proof.
  intros ts.
  destruct (symbolic_finite_nats_bound (flat_map term_ids ts)) as [bound B].
  exists bound. apply Forall_forall. intros t T i I. apply B.
  apply in_flat_map. exists t. auto.
Qed.

(** Для конечного списка фактически обобщаемых имён строятся свидетели
    одновременно: каждый [rho x] открывается подстановкой свежих eigen
    для имён [ys]. Можно выбрать одну достаточно большую границу для всех
    свидетелей и для всего диапазона eigen-ID; глобальная ограниченность
    образов [rho] не требуется.

    Предпосылка о пределах уровней исходных имён указана явно. Её нужно
    вывести из корректности конкретного фактического обобщения; одна
    [scoped_instance rho] не ограничивает уровень произвольного [x].
    Эта теорема ещё не доказывает совпадение открытых тел и контекстов. *)
Theorem symbolic_quantified_eigen_witnesses_bounded :
  forall xs ys rho base level minimum,
    scoped_instance rho ->
    Forall (fun x => snd x <= level) xs ->
    exists bound ws,
      minimum <= bound /\ base + length ys <= bound /\
      ws = map (fun x =>
        instance (symbolic_open_eigen_assignment ys base level) (rho x)) xs /\
      length ws = length xs /\ Forall (proof_term bound level) ws /\
      forall x, In x xs ->
        RuleDerivedWitnesses.quantified_witness_assignment xs ws x =
        instance (symbolic_open_eigen_assignment ys base level) (rho x).
Proof.
  intros xs ys rho base level minimum Scope Levels.
  set (ws := map (fun x =>
    instance (symbolic_open_eigen_assignment ys base level) (rho x)) xs).
  destruct (symbolic_finite_terms_ids_bound ws) as [n IDs].
  exists (Nat.max minimum (Nat.max (base + length ys) n)), ws.
  split; [lia|]. split; [lia|]. split; [reflexivity|]. split.
  - unfold ws. apply length_map.
  - split.
    + apply Forall_forall. intros t T. split.
      * apply (ids_below_mono n _ t); [lia|].
        apply Forall_forall with (x := t) in IDs; assumption.
      * unfold ws in T. apply in_map_iff in T.
        destruct T as [x [E X]]. subst t.
        apply symbolic_open_eigen_scoped.
        apply scoped_term_mono with (k := snd x).
        -- apply Forall_forall with (x := x) in Levels; assumption.
        -- apply Scope.
    + intros x X. unfold ws. now apply symbolic_quantified_assignment_map.
Qed.

(** Eigen-ID можно выбрать свежими относительно любого конечного списка
    уже имеющихся термов, а затем выбрать одну границу и для них, и для
    всех построенных свидетелей. Равенство и допустимость свидетелей
    сохраняются независимо от порядка исходного списка имён. *)
Corollary symbolic_quantified_eigen_witnesses_fresh :
  forall xs ys rho level minimum (avoid : list runtime_term),
    scoped_instance rho ->
    Forall (fun x => snd x <= level) xs ->
    exists base bound ws,
      minimum <= base /\ Forall (ids_below base) avoid /\
      base + length ys <= bound /\
      ws = map (fun x =>
        instance (symbolic_open_eigen_assignment ys base level) (rho x)) xs /\
      length ws = length xs /\ Forall (proof_term bound level) ws /\
      forall x, In x xs ->
        RuleDerivedWitnesses.quantified_witness_assignment xs ws x =
        instance (symbolic_open_eigen_assignment ys base level) (rho x).
Proof.
  intros xs ys rho level minimum avoid Scope Levels.
  destruct (symbolic_finite_terms_ids_bound avoid) as [old Avoid].
  set (base := Nat.max minimum old).
  destruct (symbolic_quantified_eigen_witnesses_bounded xs ys rho base level
    base Scope Levels) as [bound [ws [B1 [B2 [Eq [Len [WF Assign]]]]]]].
  exists base, bound, ws. split; [unfold base; lia|].
  split.
  - eapply Forall_impl; [|exact Avoid].
    intros t T. apply (ids_below_mono old base t); [unfold base; lia|exact T].
  - split; [exact B2|]. split; [exact Eq|].
    split; [exact Len|]. split; assumption.
Qed.
