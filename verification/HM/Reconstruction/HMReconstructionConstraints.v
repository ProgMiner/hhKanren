From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  Pure.Herbrand.PureHerbrandOpenCompleteness
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsCanonical
  HM.Reconstruction.HMReconstructionBounds
  Unification.Unification Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicInterface.

Module RF := RuleFormulas.
Module SI := RulePreparationSymbolicInterface.

(** * Реконструкция рангового запроса по единому layout

    Сырые корректности и факторизация указаны явно: ни произвольное
    бесконечное окружение, ни разные ground-формы у двух решений не
    допускаются без доказательства соответствующих свойств.

    Реконструкция идёт в обратную сторону относительно наблюдения:
    фиксированные кадры и уравнения layout помогают построить ранговый
    вывод при новой модели. Список имён задаёт позиции лексического стека,
    а не опору формулы. Условия на модель, свидетелей, контекст и исходную
    секвенцию проверяются в конкретных утверждениях отдельно. *)

(** Конечному списку слотов соответствует общая граница ID их образов.
    При scoped-модели условие, что уровень слота не выше данного мира,
    достаточно для допустимости его образа как свидетеля в этом мире.
    Одна ограниченность ID не обеспечивает такую допустимость. *)
Lemma hm_reconstruction_slot_witnesses :
    forall slots pi minimum world,
    scoped_instance pi ->
    exists bound, minimum <= bound /\
      forall x, In x slots -> snd x <= world -> proof_term bound world (pi x).
Proof.
  intros slots pi minimum world Scoped.
  exists (Nat.max minimum (open_solution_bound slots pi)). split.
  - apply Nat.le_max_l.
  - intros x Member Level. split.
    + eapply ids_below_mono; [apply Nat.le_max_r|].
      now apply open_solution_bound_correct.
    + eapply scoped_term_mono; [exact Level|apply Scoped].
Qed.

(** Если позиция имён и кадров указывает на мономорфный параметр,
    фактический локальный контекст содержит атомарное замыкание с точно
    тем же eigen-ключом и образом типа под моделью. *)
Lemma hm_reconstruction_mono_position :
    forall pi names frames local,
    hm_constraint_stack pi names frames local ->
    forall i key typ,
    nth_error names i = Some key ->
    nth_error frames i = Some (hm_cmono typ) ->
    exists c, In c local /\ hm_constraint_mono_closure pi key typ c.
Proof.
  intros pi names frames local Stack.
  induction Stack; intros [|i] selected ty Name Frame; simpl in *;
    try discriminate.
  - destruct (IHStack i selected ty Name Frame) as (c' & Member & Mono).
    exists c'. auto.
  - inversion Name; inversion Frame; subst.
    exists c. split; [now left|assumption].
  - destruct (IHStack i selected ty Name Frame) as (c' & Member & Mono).
    exists c'. auto.
  - destruct (IHStack i selected ty Name Frame) as (c' & Member & Mono).
    exists c'. auto.
Qed.

(** Мономорфное замыкание непосредственно даёт обратную цепочку ранга
    ноль; никаких свидетельств кванторов или ограничений на полноту
    окружающего контекста для этой атомарной цепочки не требуется. *)
Lemma hm_reconstruction_mono_back :
    forall pi key typ c ctx bound level,
    hm_constraint_mono_closure pi key typ c ->
    ranked_uniform_back 0 0 bound level ctx
      (marked_binders c) (marked_env c) (marked_body c)
      hm_binding (Con (EVar key) (instance pi typ)).
Proof.
  intros pi key typ c ctx bound level [head [Body Head]].
  rewrite Body. apply RUB_fact. exact Head.
Qed.

(** Наличие кадра на позиции автоматически даёт имя на той же позиции:
    длины согласованных стеков не предполагаются отдельно. *)
Lemma hm_reconstruction_frame_name :
    forall pi names frames local,
    hm_constraint_stack pi names frames local ->
    forall i frame, nth_error frames i = Some frame ->
      exists key, nth_error names i = Some key.
Proof.
  intros pi names frames local Stack.
  induction Stack; intros [|i] frame At; simpl in *; try discriminate;
    eauto.
Qed.

(** Синхронный мономорфный кадр даёт полный атом [binding] в контексте,
    содержащем локальный стек. Высота равна единице, ранг — нулю. *)
Lemma hm_reconstruction_mono_binding :
    forall pi names frames local i typ bound level extra,
    hm_constraint_stack pi names frames local ->
    nth_error frames i = Some (hm_cmono typ) ->
    exists key,
      nth_error names i = Some key /\
      ranked_uniform 1 0 bound level (local ++ extra)
        Empty_set closed_environment
        (MGAtom hm_binding (Con (EVar key) (instance pi typ))).
Proof.
  intros pi names frames local i typ bound level extra Stack Frame.
  destruct (hm_reconstruction_frame_name pi names frames local Stack i
    (hm_cmono typ) Frame) as [key Name].
  destruct (hm_reconstruction_mono_position pi names frames local Stack
    i key typ Name Frame) as [c [Member Mono]].
  exists key. split; [exact Name|].
  eapply RU_atom with (c := c).
  - apply in_or_app. now left.
  - rewrite PureUniformStructural.instantiate_runtime.
    now apply hm_reconstruction_mono_back.
Qed.

(** Статический факт целой константы строит вывод нулевого ранга.
    Полный код сохранённых имён передаётся как свидетель квантора и
    обязан быть корректен именно в текущем мире. *)
Lemma hm_reconstruction_int_fact :
    forall B (env : environment B) (arg : term B) pi local
      names bound level,
    proof_term bound level (hm_names names) ->
    instantiate env arg = args3 hint (hm_names names) tint ->
    ranked_uniform 2 0 bound level
      (local ++ marked_solution_context pi (marked_translate_context hm_context))
      B env (MGAtom hm_typeof arg).
Proof.
  intros B env arg pi local names bound level Witness Head.
  eapply RU_atom with (c := hm_static_solved_closure pi type_int).
  - apply in_or_app. right. apply hm_static_solved_closure_member.
    unfold hm_program. simpl. auto.
  - cbn [hm_static_solved_closure type_int marked_translate_closure
      marked_solution_closure marked_translate_clause marked_solution_clause].
    eapply RUB_forall with (witness := hm_names names).
    + exact Witness.
    + apply RUB_fact. rewrite Head.
      cbn [instantiate extend_environment args3 v0 hint tint].
      reflexivity.
Qed.

(** Аналогичный статический факт булевой константы также имеет ранг ноль. *)
Lemma hm_reconstruction_bool_fact :
    forall B (env : environment B) (arg : term B) pi local
      names bound level,
    proof_term bound level (hm_names names) ->
    instantiate env arg = args3 hbool (hm_names names) tbool ->
    ranked_uniform 2 0 bound level
      (local ++ marked_solution_context pi (marked_translate_context hm_context))
      B env (MGAtom hm_typeof arg).
Proof.
  intros B env arg pi local names bound level Witness Head.
  eapply RU_atom with (c := hm_static_solved_closure pi type_bool).
  - apply in_or_app. right. apply hm_static_solved_closure_member.
    unfold hm_program. simpl. auto.
  - cbn [hm_static_solved_closure type_bool marked_translate_closure
      marked_solution_closure marked_translate_clause marked_solution_clause].
    eapply RUB_forall with (witness := hm_names names).
    + exact Witness.
    + apply RUB_fact. rewrite Head.
      cbn [instantiate extend_environment args3 v0 hbool tbool].
      reflexivity.
Qed.
