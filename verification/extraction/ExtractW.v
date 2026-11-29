From Stdlib Require Import Extraction ExtrOcamlBasic.
Require Import HM.Program.HMProgram HM.W.HMWExecution.

(** * Вычислитель W без поиска Rule

    Экспортируется сама функция, а не замкнутая проверка одного примера.
    Типы HM и натуральные числа сохраняются как данные. *)
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "hhkernel.ml" hm_w_infer tint tbool tarrow tpair.
