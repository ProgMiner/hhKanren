From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack Pure.Uniform.PureUniformStructural
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Рекурсивное сохранение более позднего закона *)

(** Префикс может содержать не только факты, но и сохранённые законы.
    Обратный фокус такого закона переносится через рекурсивную типизацию
    его правой части в захваченной среде. Ниже этот перенос явно задан
    гипотезой для меньшей высоты; он не следует из формы закона одного. *)

(** Перенос открытой посылки допускает увеличение высоты и уменьшение
    ранга. Гипотеза относится именно к типизации сохранённого RHS, а не к
    уже перенесённому выводу целого закона. *)
Lemma hm_cover_paired_law_query :
    forall B (g : marked_goal B) env older value w h r n l source target,
    hm_lexical_law_query older value w env g ->
    (ranked_uniform h r n l source Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      exists h' r', r' <= r /\
        ranked_uniform h' r' n l target Empty_set closed_environment
          (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    ranked_uniform h r n l source B env g ->
    exists h' r', r' <= r /\ ranked_uniform h' r' n l target B env g.
Proof.
  intros B g. destruct g; intros env older value w h r bound level source target
    Shape IH Derivation; cbn [hm_lexical_law_query] in Shape;
    try contradiction.
  destruct Shape as [Pred Head]. subst.
  assert (Eq : apply_bound_env env t =
      apply_bound_env closed_environment (args3 value (hm_names older) w)).
  { rewrite apply_bound_env_runtime. exact Head. }
  assert (Source : ranked_uniform h r bound level source Empty_set closed_environment
    (MGAtom hm_typeof (args3 value (hm_names older) w))).
  { eapply hm_ranked_atom_instantiate_transport; eauto. }
  destruct (IH Source) as (height & rank & Rank & Result).
  exists height, rank. split; [exact Rank|].
  eapply hm_ranked_atom_instantiate_transport; [symmetry; exact Eq|exact Result].
Qed.

(** В открытом экземпляре guarded-закона единственная рекурсия вызывается
    для посылки на меньшей исходной высоте; голова и текущая граница
    сохраняются. *)
Lemma hm_cover_paired_law_instance_back :
    forall h r n l source B (env : environment B) c p t older key value w,
    ranked_uniform_back h r n l source B env c p t ->
    hm_lexical_law_instance older key value w env c ->
    forall target,
    (forall k, k < h ->
      ranked_uniform k r n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      exists k' r', r' <= r /\
        ranked_uniform k' r' n l target Empty_set closed_environment
          (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    exists h' r', r' <= r /\
      ranked_uniform_back h' r' n l target B env c p t.
Proof.
  intros h r n l source B env c p t older key value w Back.
  induction Back; intros Shape target IH;
    cbn [hm_lexical_law_instance] in Shape; try contradiction.
  destruct Shape as [Query [Pred Head]].
  destruct (hm_cover_paired_law_query B g e older value w h r n l d target
    Query (IH h ltac:(lia)) H0) as (height & rank & Rank & Body).
  exists (S height), rank. split; [exact Rank|].
  apply RUB_rule; assumption.
Qed.

(** Настоящий более поздний закон сохраняет исходный универсальный
    свидетель и прежнюю голову. Его RHS переносится индукционной гипотезой
    в парный целевой контекст с меньшей высотой и не большим рангом. *)
Theorem hm_cover_paired_back_later_law :
    forall h r n l source B (env : environment B) c p t older key,
    ranked_uniform_back h r n l source B env c p t ->
    hm_lexical_law older key env c ->
    forall target,
    (forall value, hm_ground_expression value -> forall w k, k < h ->
      ranked_uniform k r n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)) ->
      exists k' r', r' <= r /\
        ranked_uniform k' r' n l target Empty_set closed_environment
          (MGAtom hm_typeof (args3 value (hm_names older) w))) ->
    exists h' r', r' <= r /\
      ranked_uniform_back h' r' n l target B env c p t.
Proof.
  intros h r n l source B env c p t older key Back.
  induction Back; intros Shape target IH;
    cbn [hm_lexical_law] in Shape; try contradiction.
  destruct Shape as [value [Ground All]].
  destruct (hm_cover_paired_law_instance_back h r n l d (option B)
    (extend_environment witness e) c p t older key value witness Back
    (All witness) target) as (height & rank & Rank & Result).
  - intros k Less Body. eapply IH; [exact Ground| |exact Body]. lia.
  - exists (S height), rank. split; [exact Rank|].
    eapply RUB_forall; eauto.
Qed.

(** Фокус произвольного сохранённого кадра лексического стека переносится
    по двум случаям его действительного происхождения. Фактный кадр не
    обращается к контексту; guarded-закон передаёт именно свою захваченную
    подсреду рекурсивной гипотезе, допуская уменьшение ранга. *)
Theorem hm_cover_paired_incl_member_back :
    forall h r n l source target names stack selected p t,
    hm_lexical_stack_incl names stack -> In selected stack ->
    ranked_uniform_back h r n l source (marked_binders selected)
      (marked_env selected) (marked_body selected) p t ->
    (forall captured, incl captured names ->
      forall value, hm_ground_expression value -> forall w k, k < h ->
      ranked_uniform k r n l source Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names captured) w)) ->
      exists k' r', r' <= r /\
        ranked_uniform k' r' n l target Empty_set closed_environment
          (MGAtom hm_typeof (args3 value (hm_names captured) w))) ->
    exists h' r', r' <= r /\
      ranked_uniform_back h' r' n l target (marked_binders selected)
        (marked_env selected) (marked_body selected) p t.
Proof.
  intros h r n l source target names stack selected p t Stack Member Back IH.
  destruct (hm_lexical_incl_stack_member_origin names stack Stack selected Member)
    as [key [InNames [Fact|[captured [Included Law]]]]].
  - exists h, r. split; [lia|].
    eapply hm_lexical_fact_tree_back_replay; eauto.
  - eapply hm_cover_paired_back_later_law; [exact Back|exact Law|].
    intros value Ground w k Less Body.
    eapply IH; eauto.
Qed.
