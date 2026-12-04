From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Фокусирование клаузы λ *)

(** Разбор λ-клаузы сохраняет зависимое окружение её параметров,
    оба допустимых свидетеля, точные высоты и ранг, исходное правило
    [forall], корректность контекста и окружения, а также тело под фактом
    связывания для eigen-переменной [(n, S level)]. Связанные переменные
    клаузы раскрываются через [env]; свидетели [w1] и [w2] — допустимые
    runtime-термы. Ground не предполагается, обратная цепочка задана. *)
Lemma hm_ranked_lambda_focus_observe :
    forall h r n level ctx source target,
    ranked_uniform_back h r n level ctx Empty_set
      (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_lam))
      hm_typeof target ->
    exists B (env : environment B) (body ns result : B)
      w1 w2 h3 h4 h5 re rf,
      apply_bound_env env (args3 (hlam (BVar body)) (BVar ns) (BVar result)) =
        target /\
      h3 < h /\ h3 = S h4 /\ h4 = S h5 /\
      r = conjunction_rank false re rf /\
      runtime_term_wf n level w1 /\ runtime_term_wf n level w2 /\
      env result = tarrow w1 w2 /\
      context_wf n level (erase_context ctx) /\
      environment_wf n level
        (extend_environment w2 (extend_environment w1 env)) /\
      ranked_uniform h3 rf n level ctx (option (option B))
        (extend_environment w2 (extend_environment w1 env))
        (MGForall (MGImplies
          (MDAtom hm_binding (Con (BVar None) (BVar (Some (Some None)))))
          (MGAtom hm_typeof
            (args3 (BVar (Some (Some (Some body))))
              (hcons (BVar None) (BVar (Some (Some (Some ns)))))
              (BVar (Some None)))))) /\
      let ee := extend_environment (EVar (n, S level))
        (extend_environment w2 (extend_environment w1 env)) in
      ranked_uniform h5 rf (S n) (S level)
        ({| marked_binders := option (option (option B));
            marked_body := MDAtom hm_binding
              (Con (BVar None) (BVar (Some (Some None))));
            marked_env := ee |} :: ctx)
        (option (option (option B))) ee
        (MGAtom hm_typeof
          (args3 (BVar (Some (Some (Some body))))
            (hcons (BVar None) (BVar (Some (Some (Some ns)))))
            (BVar (Some None)))).
Proof.
  intros h r n level ctx source target Back.
  destruct (hm_guarded_spine_body_observe h r n level ctx
    Empty_set (solution_environment source closed_environment)
    (marked_solution_clause source (marked_translate_clause type_lam))
    hm_typeof target Back
    (fun B env g p head => hm_lambda_rule_shape g p head)
    (hm_type_lam_guarded_spine source
      (solution_environment source closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body).
  destruct Shape as (body & ns & result & Predicate & Goal & HeadShape).
  subst g head. unfold hm_open_lambda_body in Body.
  pose proof (hm_ranked_exists_view_valid k r n level ctx B env _ Body) as Ex1.
  simpl in Ex1. destruct Ex1 as (h1 & w1 & H1 & W1 & Body1).
  pose proof (hm_ranked_exists_view_valid h1 r n level ctx (option B)
    (extend_environment w1 env) _ Body1) as Ex2.
  simpl in Ex2. destruct Ex2 as (h2 & w2 & H2 & W2 & Body2).
  pose proof (hm_ranked_and_view_valid h2 r n level ctx (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Body2) as Both.
  simpl in Both. destruct Both as (h3 & re & rf & H3 & Rank & Eq & Forall).
  pose proof (ranked_eq_view_valid h3 re n level ctx (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Eq) as EqView.
  simpl in EqView.
  pose proof (hm_ranked_forall_view_valid h3 rf n level ctx (option (option B))
    (extend_environment w2 (extend_environment w1 env)) _ Forall) as View.
  cbn [hm_ranked_forall_view] in View.
  destruct View as (ContextWF & EnvWF & GoalWF & h4 & H4 & Implies).
  pose proof (ranked_implies_view_valid h4 rf (S n) (S level) ctx
    (option (option (option B)))
    (extend_environment (EVar (n, S level))
      (extend_environment w2 (extend_environment w1 env))) _ Implies) as IV.
  cbn [ranked_implies_view] in IV. destruct IV as (h5 & H5 & TypeProof).
  exists B, env, body, ns, result, w1, w2, h3, h4, h5, re, rf.
  split; [exact Head|]. split; [lia|]. split; [exact H4|].
  split; [exact H5|]. split; [exact Rank|]. split; [exact W1|].
  split; [exact W2|]. split; [exact EqView|]. split; [exact ContextWF|].
  split; [exact EnvWF|]. split; [exact Forall|exact TypeProof].
Qed.
