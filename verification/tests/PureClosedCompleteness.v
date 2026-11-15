From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Streams Pure.PureFormulas Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchProgress Pure.Search.PureSearchSoundness
  Pure.Herbrand.PureHerbrandCompleteness
  Pure.Search.PureSearchCompleteness.

(** Общая теорема применима к истине без предположения о наличии ответа. *)
Example closed_true_search_answer :
    exists out, in_stream (Answer out)
      (leaf_trace [] closed_environment 0 GTrue pure_initial_state
        (closed_initial_leaf_wf GTrue I)).
Proof. apply pure_closed_search_completeness, valid_closed_true. Qed.

(** Полнота и корректность проверяются как независимые утверждения. *)
Print Assumptions pure_logical_completeness.
Print Assumptions uniform_search_lifting.
Print Assumptions uniform_back_search_lifting.
Print Assumptions leaf_trace_executes.
Print Assumptions pure_closed_search_completeness.
Print Assumptions executes_answer_sound.
