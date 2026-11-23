From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Rule.Preparation.RulePreparationSymbolicInterface.

(** * Предел конечного перечисления образов

    Конечная поддержка исходного вывода не означает конечности точных
    образов даже одного старого имени. Ниже фиксированное имя заменяется
    термами произвольной глубины с произвольным новым идентификатором.
    Контракт факторизации сохраняется на всех старых именах и уровнях.

    Это опровергает лишь конечное перечисление точных представителей, а не
    конечное символическое представление с параметрами или саму полноту. *)

(** Термы одной сигнатуры с возрастающей глубиной и заданным свободным
    идентификатором на нулевом уровне. *)
Fixpoint support_image (depth fresh : nat) : runtime_term :=
  match depth with
  | 0 => LVar (fresh, 0)
  | S k => Con (Cst 0) (support_image k fresh)
  end.

(** Число правых вложений, видимое без анализа имён переменных. *)
Fixpoint support_spine (t : runtime_term) : nat :=
  match t with
  | Con _ b => S (support_spine b)
  | _ => 0
  end.

(** Глубина различает все построенные образы независимо от идентификатора. *)
Lemma support_image_spine : forall depth fresh,
  support_spine (support_image depth fresh) = depth.
Proof. induction depth; simpl; auto. Qed.

(** Подстановка меняет только одно старое имя. *)
Definition support_solution depth fresh (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then support_image depth fresh else LVar x.

(** Никакой идентификатор в образе не ограничивается исходной границей;
    все уровни образа тем не менее допустимы. *)
Lemma support_solution_scoped : forall depth fresh,
  scoped_instance (support_solution depth fresh).
Proof.
  intros depth fresh x. unfold support_solution.
  destruct (variable_eq_dec x (0, 0)) as [E|E].
  - subst x. induction depth; simpl; auto.
  - simpl. lia.
Qed.

(** Максимальная наблюдаемая глубина конечного списка представителей. *)
Definition support_max (ts : list runtime_term) : nat :=
  fold_right Nat.max 0 (map support_spine ts).

(** Любой представитель из списка имеет глубину не больше максимума. *)
Lemma support_member_bounded : forall ts t,
  In t ts -> support_spine t <= support_max ts.
Proof.
  induction ts as [|a ts IH]; intros t H; simpl in *; [contradiction|].
  destruct H as [<-|H]; [apply Nat.le_max_l|].
  eapply Nat.le_trans; [apply IH; exact H|apply Nat.le_max_r].
Qed.

(** Для любого конечного списка найдётся допустимая целевая подстановка,
    факторизующаяся через тождественный запрос на всех старых именах, но
    отличающаяся от каждого представителя уже на имени [(0,0)].
    Свежий идентификатор в её образе выбирается произвольно.

    Следовательно, конечный фактор, сохраняющий точные образы, невозможен;
    возможный символический фактор обязан сохранять параметры термов и
    доказывать совместимость операций построения производной с ними. *)
Theorem finite_exact_images_impossible : forall representatives fresh old,
  0 < old ->
  exists target,
    scoped_instance target /\
    RulePreparationSymbolicInterface.symbolic_factor old target
      (fun x => LVar x) target /\
    target (0, 0) = support_image (S (support_max representatives)) fresh /\
    forall t, In t representatives -> target (0, 0) <> t.
Proof.
  intros representatives fresh old Old.
  exists (support_solution (S (support_max representatives)) fresh).
  split; [apply support_solution_scoped|].
  split.
  - intros x Below. reflexivity.
  - split.
    + unfold support_solution.
      destruct (variable_eq_dec (0, 0) (0, 0)); congruence.
    + intros t Member Eq.
    pose proof (support_member_bounded representatives t Member) as Bound.
    unfold support_solution in Eq.
    destruct (variable_eq_dec (0, 0) (0, 0)); [|contradiction].
    apply (f_equal support_spine) in Eq.
    rewrite support_image_spine in Eq. lia.
Qed.

Print Assumptions support_solution_scoped.
Print Assumptions finite_exact_images_impossible.
