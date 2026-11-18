From Stdlib Require Import List.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Rule.RuleFormulas Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch.
Require Import tests.RulePaperCorrespondence.

(** Проверка аксиоматических зависимостей результатов модуля. *)
Print Assumptions prepare_rejects_existential_query.
Print Assumptions prepare_rejects_forall_premise.
Print Assumptions prepare_rejects_implication_premise.
Print Assumptions prepare_rejects_nested_rule_query.
Print Assumptions prepare_reject_step_for_existential_query.
Print Assumptions prepare_rule_rejects_existential_query.
