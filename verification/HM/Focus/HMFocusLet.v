From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Фокусирование клаузы [let] *)

(** Разбор заданного вывода [let] сохраняет полное исходное правило [forall],
    его зависимое окружение, eigen-имя и свидетель типа RHS. Продолжение
    использует чистый помеченный закон [marked_law] с исходным захваченным
    окружением, а не операционно построенную производную; ранг правила равен
    [S (max rq rk)]. Это разбор заданной обратной цепочки, не построение
    вывода и не самостоятельное доказательство обобщения HM. *)
Lemma hm_ranked_let_focus_observe :
    forall h r n level ctx source target,
    ranked_uniform_back h r n level ctx Empty_set
      (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_let))
      hm_typeof target ->
    exists B (env : environment B) (value body ns result : B)
      k h1 h2 hc rq rk w,
      apply_bound_env env
        (args3 (hlet (BVar value) (BVar body)) (BVar ns) (BVar result)) =
        target /\
      k < h /\ k = S h1 /\ h1 = S h2 /\ h2 = S (S hc) /\
      r = S (Nat.max rq rk) /\ rq < r /\ rk < r /\
      context_wf n level (erase_context ctx) /\ environment_wf n level env /\
      ranked_uniform k r n level ctx B env
        (hm_open_let_body value body ns result) /\
      runtime_term_wf (S n) (S level) w /\
      let e2 := extend_environment w
        (extend_environment (EVar (n, S level)) env) in
      ranked_uniform (S hc) rq (S n) (S level) ctx (option (option B)) e2
        (MGAtom hm_typeof
          (args3 (BVar (Some (Some value))) (BVar (Some (Some ns)))
            (BVar None))) /\
      ranked_uniform hc rk (S n) (S level)
        ({| marked_binders := option (option B);
            marked_body := marked_law 1
              (MGAtom hm_typeof
                (args3 (BVar (Some (Some (Some value))))
                  (BVar (Some (Some (Some ns)))) (BVar None)))
              (MDAtom hm_binding
                (Con (BVar (Some (Some None))) (BVar None)));
            marked_env := e2 |} :: ctx) (option (option B)) e2
        (MGAtom hm_typeof
          (args3 (BVar (Some (Some body)))
            (hcons (BVar (Some None)) (BVar (Some (Some ns))))
            (BVar (Some (Some result))))).
Proof.
  intros h r n level ctx source target Back.
  destruct (hm_guarded_spine_body_observe h r n level ctx
    Empty_set (solution_environment source closed_environment)
    (marked_solution_clause source (marked_translate_clause type_let))
    hm_typeof target Back
    (fun B env g p head => hm_let_rule_shape g p head)
    (hm_type_let_guarded_spine source
      (solution_environment source closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body).
  destruct Shape as (value & body & ns & result & Predicate & Goal & HeadShape).
  subst g head.
  pose proof (hm_ranked_forall_view_valid k r n level ctx B env _ Body) as FV.
  unfold hm_open_let_body in FV. cbn [hm_ranked_forall_view] in FV.
  destruct FV as (ContextWF & EnvWF & GoalWF & h1 & H1 & Exists).
  pose proof (hm_ranked_exists_view_valid h1 r (S n) (S level) ctx (option B)
    (extend_environment (EVar (n, S level)) env) _ Exists) as EV.
  simpl in EV. destruct EV as (h2 & w & H2 & Witness & Both).
  pose proof (ranked_rule_observation h2 r (S n) (S level) ctx
    (option (option B))
    (extend_environment w (extend_environment (EVar (n, S level)) env))
    _ _ _ Both) as RV.
  destruct RV as (hc & rq & rk & HeightRule & Rank & LessQ & LessK & Query & Cont).
  exists B, env, value, body, ns, result, k, h1, h2, hc, rq, rk, w.
  split; [exact Head|]. split; [exact Less|]. split; [exact H1|].
  split; [exact H2|]. split; [exact HeightRule|]. split; [exact Rank|].
  split; [exact LessQ|]. split; [exact LessK|]. split; [exact ContextWF|].
  split; [exact EnvWF|]. split; [exact Body|]. split; [exact Witness|].
  split; assumption.
Qed.
