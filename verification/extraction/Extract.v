From Stdlib Require Import Extraction ExtrOcamlBasic.
Require Import Rule.Search.RuleSearchExecution HM.Program.HMProgram
  HM.Program.HMProgramExecution HM.W.HMWExecution.

(** * Внешние точки входа

    Натуральные числа остаются натуральными числами Пеано; область
    машинного [int] не становится предпосылкой вычисления ядра. *)
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "hhkernel.ml"
  run_rule_prefix hm_program_run hm_w_infer tint tbool tarrow tpair.
