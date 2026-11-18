From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Rule.RuleFormulas Rule.MatchingSyntax.RuleMatchingSyntax Rule.MatchingSyntax.RuleMatchingSyntaxProjections
  Rule.MatchingSyntax.RuleMatchingSyntaxProjectionProof.

Module RF := RuleFormulas.
Module S := RuleMatchingSyntax.

(** *_client: полная проверка независимого доказательства

    Клиентский модуль предъявляет независимое утверждение как готовый
    результат и запрашивает отчёт об аксиомах;[])
    [Closed] означает отсутствие использованных аксиом. *)
Check RuleMatchingSyntaxProjectionProof.build_projects_conj_independent.

(** Отчёт об аксиомах: доказательство не должно зависеть от классических или
    зависимых аксиом. *)
Print Assumptions RuleMatchingSyntaxProjectionProof.build_projects_conj_independent.
