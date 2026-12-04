From Stdlib Require Import Lia.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Фокусирование клаузы пары *)

(** Разбор вывода пары сохраняет двух свидетелей, обе высоты
    конъюнкций, их ранги и равенство типа. Голова и среда произвольны;
    наличие обратной цепочки выбранной программной клаузы предполагается. *)
Lemma hm_ranked_pair_focus_observe :
    forall h r n level ctx source target,
    ranked_uniform_back h r n level ctx Empty_set
      (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_pair))
      hm_typeof target ->
    exists x y names typ w1 w2 h3 h4 re rp rl rr,
      target = args3 (hpair x y) names typ /\
      h3 < h /\ h3 = S h4 /\
      r = conjunction_rank false re rp /\
      rp = conjunction_rank false rl rr /\
      runtime_term_wf n level w1 /\ runtime_term_wf n level w2 /\
      typ = tpair w1 w2 /\
      ranked_uniform h4 rl n level ctx Empty_set closed_environment
        (MGAtom hm_typeof (args3 x names w1)) /\
      ranked_uniform h4 rr n level ctx Empty_set closed_environment
        (MGAtom hm_typeof (args3 y names w2)).
Proof.
  intros h r n level ctx source target Back.
  destruct (hm_guarded_spine_body_observe h r n level ctx
    Empty_set (solution_environment source closed_environment)
    (marked_solution_clause source (marked_translate_clause type_pair))
    hm_typeof target Back
    (fun B env g p head => hm_pair_rule_shape g p head)
    (hm_type_pair_guarded_spine source
      (solution_environment source closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body).
  destruct Shape as (lhs & rhs & ns & result & Predicate & Goal & HeadShape).
  subst g head. unfold hm_open_pair_body in Body.
  pose proof (hm_ranked_exists_view_valid k r n level ctx B env _ Body) as Ex1.
  simpl in Ex1. destruct Ex1 as (h1 & w1 & H1 & W1 & Body1).
  pose proof (hm_ranked_exists_view_valid h1 r n level ctx (option B)
    (extend_environment w1 env) _ Body1) as Ex2.
  simpl in Ex2. destruct Ex2 as (h2 & w2 & H2 & W2 & Body2).
  pose proof (hm_ranked_and_view_valid h2 r n level ctx (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Body2) as Outer.
  simpl in Outer. destruct Outer as (h3 & re & rp & H3 & Rank3 & Eq & Both).
  pose proof (ranked_eq_view_valid h3 re n level ctx (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Eq) as EqView.
  simpl in EqView.
  pose proof (hm_ranked_and_view_valid h3 rp n level ctx (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Both) as Inner.
  simpl in Inner. destruct Inner as (h4 & rl & rr & H4 & Rank4 & Left & Right).
  exists (env lhs), (env rhs), (env ns), (env result), w1, w2,
    h3, h4, re, rp, rl, rr.
  split; [symmetry; exact Head|]. split; [lia|].
  split; [exact H4|]. split; [exact Rank3|]. split; [exact Rank4|].
  split; [exact W1|]. split; [exact W2|]. split; [exact EqView|]. split.
  - eapply hm_ranked_atom_instantiate_transport; [|exact Left].
    rewrite apply_bound_env_runtime. reflexivity.
  - eapply hm_ranked_atom_instantiate_transport; [|exact Right].
    rewrite apply_bound_env_runtime. reflexivity.
Qed.
