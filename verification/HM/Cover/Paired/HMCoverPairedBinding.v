From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.Uniform.PureUniformStructural HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Cover.HMCoverPrefix HM.Cover.Paired.HMCoverPairedLaw
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Случай связывания в парной индукции *)

(** При переходе от отдельного фокуса к целому выводу необходимо различать
    заменяемый закон и сохранённые замыкания. Для последних рекурсивно
    переносятся выводы типизации их правых частей, в том числе в захваченных
    подсредах; для выбранного закона используется отдельная предпосылка
    замены. Это шаг индукции, а не самостоятельное утверждение о любом
    контексте. *)

(** Из фактического атомного вывода извлекается выбранное замыкание.
    Сохранённые кадры обрабатываются по грамматике полного исходного стека,
    включая захваченные подсреды; исходный заменяемый закон обрабатывается
    отдельным локальным шагом. Этот шаг не предполагает вывода продолжения
    и предназначен для инстанцирования [hm_cover_real_use_at_source_bound].
    Статическая программа не содержит выводимых голов [binding]. *)
Theorem hm_cover_paired_binding_step :
    forall names keys prefix old law derived key value rho h r n l arg,
    hm_cover_lexical_prefix (key :: names) keys prefix ->
    hm_lexical_stack names old -> ~ In key names ->
    hm_lexical_law_at names key value (marked_env law) (marked_body law) ->
    (forall hb t,
      ranked_uniform_back hb r n l
        (prefix ++ law :: old ++
          marked_solution_context rho (marked_translate_context hm_context))
        (marked_binders law) (marked_env law) (marked_body law) hm_binding t ->
      exists hb',
        ranked_uniform_back hb' 0 n l
          (prefix ++ derived :: old ++
            marked_solution_context rho (marked_translate_context hm_context))
          (marked_binders derived) (marked_env derived) (marked_body derived)
          hm_binding t) ->
    (forall captured, incl captured (keys ++ key :: names) ->
      forall F, hm_ground_expression F -> forall w k rank, k < h ->
      ranked_uniform k rank n l
        (prefix ++ law :: old ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 F (hm_names captured) w)) ->
      exists k' rank', rank' <= rank /\
        ranked_uniform k' rank' n l
          (prefix ++ derived :: old ++
            marked_solution_context rho (marked_translate_context hm_context))
          Empty_set closed_environment
          (MGAtom hm_typeof (args3 F (hm_names captured) w))) ->
    ranked_uniform h r n l
      (prefix ++ law :: old ++
        marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment (MGAtom hm_binding arg) ->
    exists h' r', r' <= r /\
      ranked_uniform h' r' n l
        (prefix ++ derived :: old ++
          marked_solution_context rho (marked_translate_context hm_context))
        Empty_set closed_environment (MGAtom hm_binding arg).
Proof.
  intros names keys prefix old law derived key value rho h r n l arg
    Prefix Old Fresh Law Replace IH D.
  pose proof (hm_cover_prefix_source_lexical names keys prefix old law key value
    Prefix Old Fresh Law) as Stack.
  pose proof (hm_ranked_atomic_focus h r n l
    (prefix ++ law :: old ++
      marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment (MGAtom hm_binding arg) D) as Focus.
  simpl in Focus.
  destruct Focus as (hb & selected & Height & Member & Back).
  apply in_app_or in Member. destruct Member as [InPrefix|Rest].
  - assert (Retained : In selected (prefix ++ law :: old)).
    { apply in_or_app. now left. }
    destruct (hm_cover_paired_incl_member_back hb r n l
      (prefix ++ law :: old ++
        marked_solution_context rho (marked_translate_context hm_context))
      (prefix ++ derived :: old ++
        marked_solution_context rho (marked_translate_context hm_context))
      (keys ++ key :: names) (prefix ++ law :: old) selected hm_binding
      (apply_bound_env closed_environment arg) Stack Retained Back)
      as (height & rank & Bound & Back').
    + intros captured Included F Ground w k Less Body.
      eapply IH; [exact Included|exact Ground| |exact Body]. lia.
    + exists (S height), rank. split; [exact Bound|].
      eapply RU_atom with (c := selected); [|exact Back'].
      apply in_or_app. now left.
  - simpl in Rest. destruct Rest as [Equal|Rest].
    + subst selected.
      destruct (Replace hb (apply_bound_env closed_environment arg) Back)
        as [height Back'].
      exists (S height), 0. split; [lia|].
      eapply RU_atom with (c := derived); [|exact Back'].
      apply in_or_app. right. now left.
    + apply in_app_or in Rest. destruct Rest as [InOld|Static].
      * assert (Retained : In selected (prefix ++ law :: old)).
        { apply in_or_app. right. now right. }
        destruct (hm_cover_paired_incl_member_back hb r n l
          (prefix ++ law :: old ++
            marked_solution_context rho (marked_translate_context hm_context))
          (prefix ++ derived :: old ++
            marked_solution_context rho (marked_translate_context hm_context))
          (keys ++ key :: names) (prefix ++ law :: old) selected hm_binding
          (apply_bound_env closed_environment arg) Stack Retained Back)
          as (height & rank & Bound & Back').
        -- intros captured Included F Ground w k Less Body.
           eapply IH; [exact Included|exact Ground| |exact Body]. lia.
        -- exists (S height), rank. split; [exact Bound|].
           eapply RU_atom with (c := selected); [|exact Back'].
           apply in_or_app. right. simpl. right.
           apply in_or_app. now left.
      * exfalso.
        eapply (hm_static_no_binding_back rho selected hb r n l _ _ Static).
        exact Back.
Qed.
