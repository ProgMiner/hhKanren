From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Cover.HMCover HM.Cover.HMCoverGeneralization
  HM.Cover.HMCoverCaptured HM.Cover.HMCoverOpening
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Derived.RuleDerivedWitnesses
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.
Module SI := RulePreparationSymbolicInterface.

(** * Инстанцирование локального закона [let] *)

(** Любые допустимые индивидуальные свидетели открывают закрытую голову
    в произвольном позднем мире; остальные имена получают одну [beta].
    Это синтаксическое инстанцирование, не вывод произвольного RHS. *)
Theorem hm_declarative_let_instantiate :
  forall xs ws n level ctx B (env : environment B)
    (head : term B) pred beta,
  NoDup xs -> length ws = length xs ->
  Forall (proof_term n level) ws ->
  ranked_uniform_back (length ws) 0 n level ctx B env
    (marked_solution_clause beta
      (marked_translate_clause (RD.close_many xs (RF.DAtom pred head))))
    pred
    (instantiate env
      (solution_term
        (fun x => if in_dec variable_eq_dec x xs
          then quantified_witness_assignment xs ws x else beta x) head)).
Proof. exact hm_cover_close_many_atomic_back. Qed.
