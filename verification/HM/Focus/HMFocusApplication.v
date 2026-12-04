From Stdlib Require Import Lia.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Фокусирование клаузы применения *)

(** Заданная цепочка приложения раскрывает голову и оба подвывода.
    Свидетель типа аргумента, общая высота и ранги конъюнкции сохраняются
    буквально; никаких ограничений ground на голову или окружение нет.
    Предпосылка — уже выбранная обратная цепочка программной клаузы, а не
    произвольная секвенция и не существование вывода приложения. *)
Lemma hm_ranked_application_focus_observe :
    forall h r n level ctx source target,
    ranked_uniform_back h r n level ctx Empty_set
      (solution_environment source closed_environment)
      (marked_solution_clause source (marked_translate_clause type_app))
      hm_typeof target ->
    exists f x names typ w k rl rr,
      target = args3 (happ f x) names typ /\
      k < h /\ r = conjunction_rank false rl rr /\
      runtime_term_wf n level w /\
      ranked_uniform k rl n level ctx Empty_set closed_environment
        (MGAtom hm_typeof (args3 f names (tarrow w typ))) /\
      ranked_uniform k rr n level ctx Empty_set closed_environment
        (MGAtom hm_typeof (args3 x names w)).
Proof.
  intros h r n level ctx source target Back.
  destruct (hm_guarded_spine_body_observe h r n level ctx
    Empty_set (solution_environment source closed_environment)
    (marked_solution_clause source (marked_translate_clause type_app))
    hm_typeof target Back
    (fun B env g p head => hm_application_rule_shape g p head)
    (hm_type_app_guarded_spine source
      (solution_environment source closed_environment)))
    as (k & B & env & g & head & Less & Shape & Head & Body).
  destruct Shape as (fn & arg & ns & result & Predicate & Goal & HeadShape).
  subst g head. unfold hm_open_application_body in Body.
  pose proof (hm_ranked_exists_view_valid k r n level ctx B env _ Body) as Ex.
  simpl in Ex. destruct Ex as (he & w & HE & Witness & Both).
  pose proof (hm_ranked_and_view_valid he r n level ctx
    (option B) (extend_environment w env) _ Both) as And.
  simpl in And. destruct And as (hc & rl & rr & HA & Rank & Left & Right).
  exists (env fn), (env arg), (env ns), (env result), w, hc, rl, rr.
  split.
  - symmetry. exact Head.
  - split; [lia|]. split; [exact Rank|]. split; [exact Witness|]. split.
    + eapply hm_ranked_atom_instantiate_transport; [|exact Left].
      rewrite apply_bound_env_runtime. reflexivity.
    + eapply hm_ranked_atom_instantiate_transport; [|exact Right].
      rewrite apply_bound_env_runtime. reflexivity.
Qed.
