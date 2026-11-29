(** * Проверка предположений для открытого декларативного контекста *)

Require Import HM.Declarative.HMDeclarativeKripke
  HM.Declarative.HMDeclarativeEquivalence
  tests.HMDeclarativeClosedEquivalence
  tests.HMDeclarativeOpenSpecializations.
Require Import
  tests.HMDeclarativeCanonicalContext
  tests.HMDeclarativeNormalAnswer.

Print Assumptions hm_open_context_provided_representation.
Print Assumptions hm_open_context_kripke_equivalence.
Print Assumptions hm_open_context_kripke_iff_declarative_instance.

Print Assumptions hm_open_context_represented_answer_declarative.
Print Assumptions hm_open_context_sorted_answer_declarative.
Print Assumptions hm_open_context_declarative_iff_answer.
Print Assumptions hm_open_context_instance_iff_answer.
Print Assumptions hm_open_context_normal_answer_declarative.

(** Специализация для кодированного запроса в пустом окружении. *)
Print Assumptions hm_closed_kripke_ranked_fixed.
Print Assumptions hm_declarative_closed_kripke_sound.
Print Assumptions hm_declarative_closed_represented_answer.
Print Assumptions hm_declarative_closed_kripke_answer_equivalence.
