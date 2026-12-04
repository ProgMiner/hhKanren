From Stdlib Require Import Arith Lia.
Require Import Terms HM.Program.HMProgram.

(** * Проверка принципиальности отдельного ограничения тождества *)

(** Подстановка решения уравнения [result = arg -> arg]. *)
Definition hm_identity_constraint_mgu (result arg : variable)
    (x : variable) : runtime_term :=
  if variable_eq_dec x result then tarrow (LVar arg) (LVar arg) else LVar x.

(** Если аргумент не моложе результата, построенная подстановка допустима
    по уровням для всех переменных, а не только для двух упомянутых. *)
Lemma hm_identity_constraint_scoped : forall result arg,
    snd arg <= snd result ->
    scoped_instance (hm_identity_constraint_mgu result arg).
Proof.
  intros result arg Scope x. unfold hm_identity_constraint_mgu.
  destruct (variable_eq_dec x result) as [->|N]; simpl; auto.
Qed.

(** Построенная подстановка унифицирует уравнение при различии его имён:
    это условие исключает циклическое уравнение с occurs check. *)
Lemma hm_identity_constraint_unifies : forall result arg,
    result <> arg ->
    hm_identity_constraint_mgu result arg result =
      tarrow (hm_identity_constraint_mgu result arg arg)
             (hm_identity_constraint_mgu result arg arg).
Proof.
  intros result arg N. unfold hm_identity_constraint_mgu.
  destruct (variable_eq_dec result result); [|contradiction].
  destruct (variable_eq_dec arg result); congruence.
Qed.

(** Любое решение уравнения факторизуется через построенную подстановку
    одним и тем же остатком на всех идентификаторах и уровнях. Образы
    [rho] могут быть произвольными термами полной алгебры FOHH. *)
Lemma hm_identity_constraint_principal : forall result arg rho,
    rho result = tarrow (rho arg) (rho arg) ->
    forall x, subst_logical rho (hm_identity_constraint_mgu result arg x) = rho x.
Proof.
  intros result arg rho Equation x.
  unfold hm_identity_constraint_mgu.
  destruct (variable_eq_dec x result) as [->|N].
  - simpl. symmetry. exact Equation.
  - reflexivity.
Qed.

(** Не-HM-терм также допустим как образ аргумента при факторизации;
    терм-алгебра не ограничена стрелками и базовыми типами. *)
Example hm_identity_constraint_arbitrary_term :
    forall result arg rho,
    rho result = tarrow (Con (Cst 77) (EVar (100, 3)))
                        (Con (Cst 77) (EVar (100, 3))) ->
    rho arg = Con (Cst 77) (EVar (100, 3)) ->
    forall x, subst_logical rho (hm_identity_constraint_mgu result arg x) = rho x.
Proof.
  intros result arg rho R A x.
  apply hm_identity_constraint_principal. now rewrite A.
Qed.

Print Assumptions hm_identity_constraint_scoped.
Print Assumptions hm_identity_constraint_unifies.
Print Assumptions hm_identity_constraint_principal.
Print Assumptions hm_identity_constraint_arbitrary_term.
