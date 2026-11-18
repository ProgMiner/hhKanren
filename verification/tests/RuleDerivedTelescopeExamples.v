From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.RuleSearchFreshness Rule.Search.RuleSearchFreshnessConnection
  Rule.Reduction.RuleReductionSyntacticBridge Rule.Search.RuleSearchSoundness
  Rule.Reduction.RuleReductionSyntacticMatching Rule.Reduction.RuleReductionSyntacticMatchTransport
  Rule.Reduction.RuleReductionSyntacticTrace Rule.Search.RuleSearchInvariantsSupport
  Rule.Search.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

Require Export Rule.Derived.RuleDerivedOpening.

Require Import Rule.Derived.RuleDerivedTelescope.

(** Проверка порядка: оба свидетеля содержат имена закрываемых переменных,
    а образ незакрытого имени также содержит закрытое имя. Ни одно из этих
    вхождений не заменяется повторно. *)
Example close_many_witnesses_are_simultaneous :
  pure_open_many [LVar (1, 0); LVar (0, 0)]
    (solution_clause (fun _ => LVar (0, 0))
      (RT.translate_clause
        (RD.close_many [(0, 0); (1, 0)]
          (RF.DAtom 0
            (Con (LVar (0, 0)) (Con (LVar (1, 0)) (LVar (2, 0))))
          : RF.clause Empty_set)))) =
  Some (DAtom 0
    (Con (LVar (1, 0)) (Con (LVar (0, 0)) (LVar (0, 0))))).
Proof. reflexivity. Qed.

(** Внутренний квантор сохраняет собственное имя [None], а закрытая снаружи
    переменная заменяется свидетелем без захвата. *)
Example close_many_preserves_nested_binder :
  pure_open_many [LVar (1, 0)]
    (solution_clause (fun x => LVar x)
      (RT.translate_clause
        (RD.close_many [(0, 0)]
          (RF.DForall
            (RF.DAtom 0 (Con (BVar None) (LVar (0, 0))))
          : RF.clause Empty_set)))) =
  Some (DForall (DAtom 0 (Con (BVar None) (LVar (1, 0))))).
Proof. reflexivity. Qed.

(** Повторять закрываемое имя нельзя: внутренний квантор связывает его
    раньше внешнего, поэтому получается второй свидетель, тогда как чтение
    по первому совпадению в списке даёт первый. *)
Example close_many_duplicate_names_counterexample :
  pure_open_many [Cst 10; Cst 20]
    (solution_clause (fun x => LVar x)
      (RT.translate_clause
        (RD.close_many [(0, 0); (0, 0)]
          (RF.DAtom 0 (LVar (0, 0)) : RF.clause Empty_set)))) =
    Some (DAtom 0 (Cst 20)) /\
  quantified_witness_assignment [(0, 0); (0, 0)]
    [Cst 10; Cst 20] (0, 0) = Cst 10.
Proof. split; reflexivity. Qed.
