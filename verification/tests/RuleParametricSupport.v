From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Rule.Preparation.RulePreparationSymbolicInterface
  tests.RuleFiniteSupportStrategy.

(** * Параметры не дают компактности алгебры термов

    Ограничение ниже является конечной первопорядочной формулой с одной
    свободной переменной: терм начинается с заданного числа одинаковых
    конструкторов. Вся бесконечная система таких ограничений конечно
    выполнима, но не выполнима в стандартной алгебре конечных термов.
    Это не утверждение о компактности логики первого порядка вообще:
    нестандартные модели здесь не рассматриваются.

    Контрпример исключает только рассуждение от поточечной конечности к
    равномерной конечности посредством компактности пространства термов.
    Он не опровергает существование конечного параметрического сертификата
    для конкретного контракта [local_symbolic_rule]. В частности, для него
    ещё нужны транспорт выводов и конкретной производной при подстановках,
    включая изменение поддержки контекста. *)

(** Конечный шаблон с одним параметром-хвостом. *)
Fixpoint parametric_prefix (n : nat) (tail : runtime_term) : runtime_term :=
  match n with
  | 0 => tail
  | S k => Con (Cst 0) (parametric_prefix k tail)
  end.

(** Первопорядочное ограничение: существует подходящий хвост шаблона. *)
Definition prefix_constraint (n : nat) (t : runtime_term) : Prop :=
  exists tail, t = parametric_prefix n tail.

(** Шаблон увеличивает наблюдаемую глубину ровно на свою длину. *)
Lemma parametric_prefix_spine : forall n tail,
  support_spine (parametric_prefix n tail) = n + support_spine tail.
Proof. induction n; intros; simpl; auto. Qed.

(** Удовлетворение ограничению требует достаточной глубины терма. *)
Lemma prefix_constraint_depth : forall n t,
  prefix_constraint n t -> n <= support_spine t.
Proof.
  intros n t [tail ->].
  rewrite parametric_prefix_spine. lia.
Qed.

(** Образ с заданной глубиной удовлетворяет каждому меньшему ограничению. *)
Lemma support_image_prefix : forall n extra fresh,
  support_image (n + extra) fresh =
  parametric_prefix n (support_image extra fresh).
Proof. induction n; intros; simpl; f_equal; auto. Qed.

(** Максимум конечного семейства ограничений. *)
Definition prefix_max (ns : list nat) : nat := fold_right Nat.max 0 ns.

(** Каждый индекс конечного семейства ограничен его максимумом. *)
Lemma prefix_member_bound : forall ns n, In n ns -> n <= prefix_max ns.
Proof.
  induction ns as [|a ns IH]; intros n H; simpl in *; [contradiction|].
  destruct H as [<-|H]; [apply Nat.le_max_l|].
  eapply Nat.le_trans; [apply IH; exact H|apply Nat.le_max_r].
Qed.

(** Один параметрический представитель, тождественная подстановка,
    факторизует любую допустимую целевую подстановку на всех старых именах
    и уровнях. Это свойство термов само по себе не переносит вывод и не
    определяет производную, поэтому не является сертификатом полноты. *)
Lemma identity_parameter_covers_scoped : forall old target,
  scoped_instance target ->
  scoped_instance (fun x => LVar x) /\
  RulePreparationSymbolicInterface.symbolic_factor old target (fun x => LVar x) target.
Proof.
  intros old target Scoped. split.
  - apply scoped_identity.
  - intros x Old. reflexivity.
Qed.

(** Любое конечное семейство одновременно выполнимо даже образом одного
    старого имени допустимой подстановки; факторизация справедлива на всех
    старых именах и уровнях. Свежий идентификатор произволен. *)
Theorem finite_prefix_constraints_scoped : forall ns fresh old,
  exists sigma,
    scoped_instance sigma /\
    RulePreparationSymbolicInterface.symbolic_factor old sigma (fun x => LVar x) sigma /\
    sigma (0, 0) = support_image (prefix_max ns) fresh /\
    forall n, In n ns -> prefix_constraint n (sigma (0, 0)).
Proof.
  intros ns fresh old.
  exists (support_solution (prefix_max ns) fresh).
  split; [apply support_solution_scoped|].
  split; [intros x H; reflexivity|].
  split.
  - unfold support_solution.
    destruct (variable_eq_dec (0, 0) (0, 0)); congruence.
  -
  intros n H. unfold support_solution.
  destruct (variable_eq_dec (0, 0) (0, 0)); [|contradiction].
  pose proof (prefix_member_bound ns n H) as Bound.
  exists (support_image (prefix_max ns - n) fresh).
  replace (prefix_max ns) with (n + (prefix_max ns - n)) at 1 by lia.
  apply support_image_prefix.
Qed.

(** Ни один конечный терм не удовлетворяет всей бесконечной системе. *)
Theorem all_prefix_constraints_impossible :
  ~ exists t, forall n, prefix_constraint n t.
Proof.
  intros [t All].
  pose proof (prefix_constraint_depth _ _ (All (S (support_spine t)))).
  lia.
Qed.

(** Каждый терм принадлежит одному из дополнений ограничений, но никакое
    конечное семейство этих дополнений не покрывает все термы. Индексы
    случаев здесь не являются кодами выводов FOHH: заключение демонстрирует
    только несостоятельность общего компактностного шага. *)
Theorem prefix_open_cover_not_finite :
  (forall t, exists n, ~ prefix_constraint n t) /\
  (forall ns : list nat,
    exists t, forall n, In n ns -> prefix_constraint n t).
Proof.
  split.
  - intro t. exists (S (support_spine t)).
    intro H. apply prefix_constraint_depth in H. lia.
  - intro ns. exists (support_image (prefix_max ns) 0).
    intros n H. pose proof (prefix_member_bound ns n H) as Bound.
    exists (support_image (prefix_max ns - n) 0).
    replace (prefix_max ns) with (n + (prefix_max ns - n)) at 1 by lia.
    apply support_image_prefix.
Qed.

Print Assumptions finite_prefix_constraints_scoped.
Print Assumptions all_prefix_constraints_impossible.
Print Assumptions prefix_open_cover_not_finite.
Print Assumptions identity_parameter_covers_scoped.
