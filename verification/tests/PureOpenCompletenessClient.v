From Stdlib Require Import List.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Streams Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchCompleteness.

(** Безусловный контракт доступен без исследовательских альтернатив. *)
Check (@pure_search_completeness : forall B d
  (e : environment B) level (g : goal B) s rho tr,
  leaf_wf d e level g s -> store_model rho (store s) ->
  scoped_instance rho -> open_solution_valid d e g rho ->
  executes (Running (Leaf d e level g s)) tr ->
  exists out, in_stream (Answer out) tr /\
    represents_below (next_id s) rho out).

Fail Check open_semantic_generalization_property_false.
Fail Check open_exists_equal_no_uniform.
Fail Check pure_closed_search_completeness.
Fail Check pure_raised_search_completeness.
Print Assumptions pure_search_completeness.
Print Assumptions open_semantic_uniform_bridge.
