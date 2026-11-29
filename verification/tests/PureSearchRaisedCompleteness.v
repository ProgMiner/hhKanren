From Stdlib Require Import Arith.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Streams Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Search.PureSearchInvariants Pure.Search.PureSearchCompleteness.

(** * Полнота поиска с поднятым счётчиком *)

(** Прямое применение lifting к любому исполнению с увеличенным счётчиком:
    выход представляет исходное неограниченное решение на старой границе. *)
Theorem pure_raised_search_completeness : forall B d
    (e : environment B) level (g : goal B) s rho tr,
    leaf_wf d e level g s -> store_model rho (store s) ->
    scoped_instance rho -> open_solution_valid d e g rho ->
    executes (Running (Leaf d e level g
      (open_raise_state s (open_rectangle_bound (next_id s) level rho)))) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d e level g s rho tr W M SC V Ex.
  set (n := open_rectangle_bound (next_id s) level rho).
  assert (N : next_id s <= n).
  { unfold n, open_rectangle_bound. apply Nat.le_max_l. }
  assert (W' : leaf_wf d e level g (open_raise_state s n)).
  { apply open_raise_leaf_wf; assumption. }
  assert (U : uniform n level (solution_context rho d) B
      (solution_environment rho e) (solution_goal rho g)).
  { unfold n. now apply open_semantic_uniform_bridge with (s := s). }
  destruct (uniform_search_lifting B d e level g (open_raise_state s n)
    rho tr W' M SC U Ex) as [out [I R]].
  exists out; split; [exact I|].
  eapply represents_below_mono; [exact N|exact R].
Qed.

Print Assumptions pure_raised_search_completeness.
