From Stdlib Require Import List.
Import ListNotations.
Require Import HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeSubstitution.

(** * Интерфейс решателя алгоритма W

    От сравнения декларативной типизации с ответами вернёмся к вопросу
    вычисления главного типа. Сначала определим контракт унификации
    пары монотипов. Он отделяет доказательство свойств W от конкретного
    решателя, который будет построен на унификации термов. *)

(** Отношение связывает список жёстких имён, два монотипа и подстановку.
    Оно не вычисляет подстановку. *)
Definition hm_w_solver := list nat -> hm_type -> hm_type -> hm_subst -> Prop.

(** Решатель уравнивает типы, фиксирует жёсткие имена и не вводит новых.
    Модель здесь — унифицирующая подстановка, фиксирующая жёсткие имена.
    Её существование обеспечивает успешный шаг; каждая такая модель
    факторизуется через его результат с остатком, фиксирующим эти имена.
    Результат однозначен как таблица. *)
Record hm_w_solver_laws (solve : hm_w_solver) : Prop := {
  hm_w_solve_sound : forall r a b s, solve r a b s ->
    type_subst s a = type_subst s b;
  hm_w_solve_fixed : forall r a b s, solve r a b s -> hm_subst_fixes r s;
  hm_w_solve_support : forall r a b s, solve r a b s ->
    forall x y, In y (type_fv (type_subst s (TVar x))) ->
      y = x \/ In y (type_fv a ++ type_fv b);
  hm_w_solve_outside : forall r a b s, solve r a b s ->
    forall x, ~ In x (type_fv a ++ type_fv b) ->
      type_subst s (TVar x) = TVar x;
  hm_w_solve_factor : forall r a b s, solve r a b s ->
    forall theta, hm_subst_fixes r theta ->
      type_subst theta a = type_subst theta b ->
      exists delta, hm_subst_fixes r delta /\
        forall x, type_subst theta (TVar x) =
          type_subst delta (type_subst s (TVar x));
  hm_w_solve_complete : forall r a b theta, hm_subst_fixes r theta ->
    type_subst theta a = type_subst theta b -> exists s, solve r a b s;
  hm_w_solve_deterministic : forall r a b s d,
    solve r a b s -> solve r a b d -> s = d
}.
