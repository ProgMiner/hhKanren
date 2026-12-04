Require Import Terms.
Require Export TermGroundCoding.

(** * Носитель модели Эрбрана

    После устранения логических переменных в качестве значений используем
    свободно построенные термы. Это специальный носитель одной модели, а не
    ограничение на произвольные модели в определении общезначимости.

    Свободная алгебра констант, eigen-переменных и бинарного конструктора;
    логических и связанных переменных в её элементах нет. *)
Inductive herbrand_term : Type :=
| HConst : nat -> herbrand_term
| HParam : variable -> herbrand_term
| HPair : herbrand_term -> herbrand_term -> herbrand_term.

(** Вложение свободной алгебры в runtime-термы отображает параметр в
    eigen-переменную и сохраняет константы и бинарный конструктор. *)
Fixpoint herbrand_runtime (t : herbrand_term) : runtime_term :=
  match t with
  | HConst c => Cst c
  | HParam x => EVar x
  | HPair a b => Con (herbrand_runtime a) (herbrand_runtime b)
  end.

(** Вложение терма Эрбрана не содержит связанных переменных и не меняется
    при раскрытии пустого окружения. *)
Lemma herbrand_runtime_instantiate : forall t e,
    apply_bound_env e (herbrand_runtime t) = herbrand_runtime t.
Proof.
  induction t; intros e; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Вложение свободной алгебры в синтаксические runtime-термы инъективно:
    разные конструкторы и разные eigen-переменные не отождествляются. *)
Lemma herbrand_runtime_injective : forall a b,
    herbrand_runtime a = herbrand_runtime b -> a = b.
Proof.
  induction a as [c|x|a IH b IH']; intros t E;
    destruct t; simpl in E; try discriminate; inversion E; subst;
    try reflexivity.
  f_equal; eauto.
Qed.

(** Вложение терма Эрбрана не содержит логических имён. *)
Lemma herbrand_runtime_no_logical : forall t,
    herbrand_no_logical (herbrand_runtime t).
Proof. induction t; simpl; auto. Qed.

(** Каждый runtime-терм без логических имён представим термом Эрбрана.
    Выбор представителя конструктивен и не требует разрешимости равенства. *)
Lemma herbrand_no_logical_representable : forall t : runtime_term,
    herbrand_no_logical t -> exists h, herbrand_runtime h = t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; simpl; intros H.
  - contradiction.
  - exists (HParam x); reflexivity.
  - destruct x.
  - exists (HConst c); reflexivity.
  - destruct H as [A B]. destruct (IH A) as [ha Ha].
    destruct (IH' B) as [hb Hb].
    exists (HPair ha hb); simpl; now rewrite Ha, Hb.
Qed.
