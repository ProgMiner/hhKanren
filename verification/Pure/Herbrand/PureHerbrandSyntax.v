Require Import Terms.
Require Export Pure.Herbrand.PureHerbrandGrounding.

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
