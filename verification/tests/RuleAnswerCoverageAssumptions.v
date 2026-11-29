From Stdlib Require Import List Arith Lia.
Require Import Terms Streams Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearchInvariants Pure.Search.PureSearchCompleteness
  Pure.Search.PureSearchFairness Pure.Search.PureSearchLifting
  Pure.Search.PureSearchFactorization.
Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerCoverage.
Require Import tests.RuleOpenAnswerCoverage.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions SubstitutionNormal.answer_coverage_below.
Print Assumptions open_answer_coverage.
Print Assumptions uniform_answer_coverage.
