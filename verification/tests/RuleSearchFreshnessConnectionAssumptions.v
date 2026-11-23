From Stdlib Require Import List Arith Lia.
Require Import Terms Store Kripke
  Substitution.Substitution Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Matching.Matching Matching.MatchingSoundness Unification.Unification
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Rule.Preparation.RulePreparationMatchingSemantics
  Rule.Search.Invariants.RuleSearchInvariantsStore.
Require Import Rule.Search.Freshness.RuleSearchFreshnessConnection.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions RuleSearchFreshness.prepare_query_leaf_fresh.
Print Assumptions query_answer_store_absent.
Print Assumptions query_answer_matching_link.
Print Assumptions query_answer_reassign_absent.
Print Assumptions query_answer_full_link.
