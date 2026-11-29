Require Import tests.RuleOrdinarySearchBridge.

(** Проверка предпосылок симуляции и условного семантического покрытия. *)
Print Assumptions translate_step.
Print Assumptions translate_reaches.
Print Assumptions translate_answer_step.
Print Assumptions rule_ordinary_answer_denotation.
Print Assumptions rule_embedded_answer_denotation.
Print Assumptions rule_ordinary_answer_coverage.
Print Assumptions rule_ordinary_answer_coverage_exists.
Print Assumptions rule_embedded_answer_coverage.
