From Stdlib Require Import List.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Lexical.HMLexical.

(** * Проверки лексического инварианта, независимые от полноты поиска *)

(** Сдвинутый индекс выбирает старое имя после добавления нового. *)
Example hm_guided_lookup_example :
    hm_lookup_syntax (hm_index 1)
      (hm_names [(7, 42); (3, 0)]) (EVar (3, 0)).
Proof. constructor. constructor. Qed.

(** Добавление двух разных имён допустимо и при различных уровнях. *)
Example hm_guided_fresh_example :
    hm_fresh_stack
      [hm_mono (7, 42) (LVar (10, 1));
       hm_mono (3, 0) (LVar (11, 100))].
Proof. repeat constructor; simpl; intuition discriminate. Qed.

Print Assumptions hm_lookup_encoded_iff.
Print Assumptions hm_lookup_encoded_unique.
Print Assumptions hm_lookup_push.
Print Assumptions hm_names_ids.
Print Assumptions hm_names_instance.
Print Assumptions hm_names_fresh_id.
Print Assumptions hm_under_binder_support.
Print Assumptions hm_names_logical_support.
Print Assumptions hm_let_premise_support.
Print Assumptions hm_let_law_exact.
Print Assumptions hm_fresh_stack_push.
Print Assumptions hm_fresh_stack_key_unique.
Print Assumptions hm_fresh_push_old_key.
