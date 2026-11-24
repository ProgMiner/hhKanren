From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Constraints.HMConstraintsLocalPrincipal
  HM.Cover.HMCoverGeneralization
  Pure.Uniform.PureUniformStructural
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicGeneralization.

Module RF := RuleFormulas.
Module SG := RulePreparationSymbolicGeneralization.

(** * Допустимые свидетели конкретного использования производной *)

(** Равенства типов ещё недостаточно для обратного вывода: каждый свидетель
    квантора должен быть допустим при текущих границе и уровне. Сначала
    фиксируется препятствие для глобальной подстановки в старый слот, затем
    для конечного вектора индивидуально scoped-свидетелей выбирается общая
    граница. Полученная обратная цепочка требует также точного равенства
    раскрытой головы. *)

(** Нельзя моделировать локальную подстановку молодого eigen-имени в
    старый свободный логический слот глобальной scoped-подстановкой.
    Утверждение касается произвольного терма, содержащего такое имя,
    а не только атомарного случая. *)
Theorem hm_cover_old_slot_young_eigen_obstruction :
    forall slot young (t : runtime_term) assignment,
    snd slot < snd young -> eigen_occurs_term young t ->
    assignment slot = t -> ~ scoped_instance assignment.
Proof.
  intros slot young t assignment Levels Occurs Equal Scoped.
  pose proof (Scoped slot) as Allowed. rewrite Equal in Allowed.
  pose proof (eigen_occurs_runtime_scoped t (snd slot) young Allowed Occurs).
  lia.
Qed.

(** Тот же eigen-терм допустим как индивидуальный свидетель внешнего
    квантора на достаточно позднем уровне при конечной границе ID.
    Поэтому ограничение старого слота нельзя переносить на локальные
    значения универсального экземпляра. *)
Lemma hm_cover_later_eigen_witness :
    forall young bound current,
    fst young < bound -> snd young <= current ->
    proof_term bound current (EVar young).
Proof.
  intros young bound current Bound Level. split.
  - unfold ids_below. simpl. intros i [Equal|[]]. subst. exact Bound.
  - exact Level.
Qed.

(** Конечному списку scoped-свидетелей можно выбрать общую границу ID,
    не ограничивая заранее идентификаторы в их образах. Уровень не
    увеличивается: его допустимость требуется для каждого свидетеля явно. *)
Lemma hm_cover_witness_vector_bound :
    forall xs (witness : variable -> runtime_term) level base,
    (forall x, In x xs -> scoped_term level (witness x)) ->
    exists bound, base <= bound /\
      Forall (proof_term bound level) (map witness xs).
Proof.
  induction xs as [|x xs IH]; intros witness level base Scoped.
  - exists base. split; [lia|constructor].
  - destruct (hm_local_runtime_has_bound (witness x)) as [limit Below].
    destruct (IH witness level (Nat.max base limit))
      as [bound [Bound Tail]].
    { intros y InTail. apply Scoped. now right. }
    exists bound. split; [lia|]. simpl. constructor; [|exact Tail].
    split.
    + eapply (ids_below_mono limit bound); [lia|exact Below].
    + apply Scoped. now left.
Qed.

(** Для точного списка обобщения фактической производной индивидуально
    выбранные scoped-свидетели имеют общую конечную границу; список
    кванторов при этом не содержит повторов. *)
Theorem hm_cover_actual_quantifier_vector_bound :
    forall B mu matching (env : environment B) q a d vs ctx
      witness level base,
    (forall x, In x (hm_cover_quantified mu matching env q a d vs ctx) ->
      scoped_term level (witness x)) ->
    exists bound, base <= bound /\
      NoDup (hm_cover_quantified mu matching env q a d vs ctx) /\
      Forall (proof_term bound level)
        (map witness (hm_cover_quantified mu matching env q a d vs ctx)).
Proof.
  intros B mu matching env q a d vs ctx witness level base Scoped.
  destruct (hm_cover_witness_vector_bound
    (hm_cover_quantified mu matching env q a d vs ctx) witness level base Scoped)
    as [bound [Base All]].
  exists bound. split; [exact Base|]. split; [apply hm_cover_quantified_nodup|exact All].
Qed.

(** Явная синтаксическая инстанциация фактной схемы: каждый выбранный
    свидетель снимает один внешний [forall], а в конце сравнивается
    раскрытая атомная голова. Это не предположение о существовании
    обратного вывода. *)
Fixpoint hm_cover_fact_vector (n level : nat) (p : nat)
    (target : runtime_term) (ws : list runtime_term) {B}
    (env : environment B) (d : marked_clause B) : Prop :=
  match ws with
  | [] =>
      (match d in marked_clause C return environment C -> Prop with
      | MDAtom pred head => fun e => pred = p /\ instantiate e head = target
      | _ => fun _ => False
      end) env
  | w :: tail =>
      proof_term n level w /\
      (match d in marked_clause C return environment C -> Prop with
      | MDForall body => fun e =>
          hm_cover_fact_vector n level p target tail (extend_environment w e) body
      | _ => fun _ => False
      end) env
  end.

(** Любой вектор с указанным конечным сравнением головы строит настоящую
    ранговую обратную цепочку: ранг равен нулю, высота равна числу
    использованных кванторов. *)
Theorem hm_cover_fact_vector_back :
    forall ws n level ctx p target B (env : environment B) d,
    hm_cover_fact_vector n level p target ws env d ->
    ranked_uniform_back (length ws) 0 n level ctx B env d p target.
Proof.
  induction ws as [|w ws IH]; intros n level ctx p target B env d Vector.
  - destruct d; cbn [hm_cover_fact_vector] in Vector; try contradiction.
    destruct Vector as [Pred Head]. subst n0. now apply RUB_fact.
  - destruct d; cbn [hm_cover_fact_vector] in Vector; try tauto.
    destruct Vector as [Witness Tail]. simpl.
    eapply RUB_forall; [exact Witness|].
    eapply IH. exact Tail.
Qed.

(** Частный случай предыдущей теоремы для буквальной
    [symbolic_derived] с её полным старым контекстом и matcher.
    Гипотеза [hm_cover_fact_vector] содержит только индивидуальные
    допустимые свидетели и равенство головы; она не постулирует
    исходный локальный guided-контракт или вывод продолжения. *)
Theorem hm_cover_actual_derived_vector_back :
    forall B (q a : RF.goal B) (d : RF.clause B)
      mu matching (env : environment B) vs ctx beta
      ws n level mctx p target,
    hm_cover_fact_vector n level p target ws (solution_environment beta env)
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived mu matching env q a d vs ctx))) ->
    ranked_uniform_back (length ws) 0 n level mctx B
      (solution_environment beta env)
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived mu matching env q a d vs ctx))) p target.
Proof. intros. now apply hm_cover_fact_vector_back. Qed.
