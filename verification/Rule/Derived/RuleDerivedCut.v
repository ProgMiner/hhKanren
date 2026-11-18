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
Require Export Pure.Uniform.PureUniformBoundedCut.

(** * Разрез производной программной формулы

    Общие леммы ограниченного разреза экспортируются из чистого фрагмента.
    Конкретные примеры границ их применимости находятся в [tests]. *)
