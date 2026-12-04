From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformCut
  tests.RuleReductionDemandAnnotations.

(** * Внутреннее обращение к отмеченному вхождению

    Отмечено ровно одно вхождение, а не все равные ему замыкания.
    Лексические импликации добавляют непомеченные замыкания в префикс.
    Утверждение относится к фиксированному конечному чистому выводу и не
    предполагает существования сертификата Rule-поиска. Положительная
    потребность позволяет выделить внутреннее обращение, но сама по себе не
    воспроизводит весь вывод с другой производной и не доказывает убывание
    ранга. Условная глобальная ранговая полнота использует отдельный контракт. *)

(** Разметка, в которой каждое вхождение непомечено. *)
Definition innermost_unmarked (ctx : context) : demand_context :=
  map (fun c => (false, c)) ctx.

(** Выбранное обращение к отмеченной формуле имеет обратную цепочку без
    дальнейших обращений к ней. Все параметры цепочки, включая границы,
    окружение, аргумент и лексический префикс, сохраняются явно. *)
Definition innermost_selected (derived : closure) (base : context) : Prop :=
  exists prefix n l p target,
    demand_back n l
      (innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target 0.

(** Единственная истинная метка указывает именно на выбранное вхождение,
    даже если равное замыкание присутствует среди непомеченных. *)
Lemma innermost_marked_member : forall prefix base derived c,
  In (true, c)
    (innermost_unmarked prefix ++
      (true, derived) :: innermost_unmarked base) ->
  c = derived.
Proof.
  intros prefix base derived c H.
  apply in_app_or in H as [H|[H|H]].
  - unfold innermost_unmarked in H.
    apply in_map_iff in H as [x [E _]]. discriminate.
  - now inversion H.
  - unfold innermost_unmarked in H.
    apply in_map_iff in H as [x [E _]]. discriminate.
Qed.

(** Положительный счётчик фиксированного прямого или обратного вывода
    конструктивно содержит внутреннее отмеченное обращение. При переходе
    через импликацию новое непомеченное замыкание добавляется в префикс.
    Кванторы и программные тела не ограничиваются по синтаксису. Индукция
    следует в подвывод с положительным счётчиком, пока не встретит
    отмеченный атом с нулевым счётчиком его обратной цепочки. *)
Theorem innermost_selected_mutual :
  forall derived base,
  (forall n l ctx B e g count,
    demand_uniform n l ctx B e g count ->
    forall prefix,
      ctx = innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base ->
      0 < count -> innermost_selected derived base) /\
  (forall n l ctx B e d p t count,
    demand_back n l ctx B e d p t count ->
    forall prefix,
      ctx = innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base ->
      0 < count -> innermost_selected derived base).
Proof.
  intros derived base.
  apply demand_mutind; intros; try lia; eauto.
  - destruct (Nat.eq_dec da 0) as [Z|NZ].
    + eapply H0; eauto; lia.
    + eapply H; eauto; lia.
  - eapply H with (prefix := {| closure_binders := B;
        closure_clause := c; closure_env := e |} :: prefix); eauto.
    simpl. now rewrite H0.
  - destruct mark.
    + destruct count as [|count].
      * assert (c = derived).
        { eapply innermost_marked_member. now rewrite <- H0. }
        subst c. exists prefix, n, l, p, (apply_bound_env e t).
        now rewrite <- H0.
      * eapply H; eauto; lia.
    + eapply H; eauto; lia.
Qed.

(** Фильтрация полностью непомеченного контекста и стирание меток возвращают
    его без изменения порядка и кратности. *)
Lemma innermost_unmarked_erase : forall ctx,
  demand_unmarked (innermost_unmarked ctx) = ctx.
Proof.
  intro ctx. unfold demand_unmarked, innermost_unmarked.
  induction ctx as [|c ctx IH]; simpl; [reflexivity|].
  now rewrite IH.
Qed.

(** Во внутреннем обращении отмеченное вхождение можно удалить из контекста
    обратной цепочки, сохранив все непомеченные копии и префикс. Нулевое
    устранение даёт чистую цепочку, после чего ей назначается конечная высота. *)
Theorem innermost_selected_unmarked :
  forall derived base,
  innermost_selected derived base ->
  exists prefix n l p target h,
    demand_back n l
      (innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target 0 /\
    bounded_uniform_back h n l (prefix ++ base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target.
Proof.
  intros derived base [prefix [n [l [p [target Back]]]]].
  pose proof (proj2 demand_zero_elimination_mutual _ _ _ _ _ _ _ _ _
    Back eq_refl) as U.
  assert (E : demand_unmarked
    (innermost_unmarked prefix ++
      (true, derived) :: innermost_unmarked base) = prefix ++ base).
  { unfold demand_unmarked at 1. rewrite filter_app, map_app. simpl.
    change (demand_unmarked (innermost_unmarked prefix) ++
      demand_unmarked (innermost_unmarked base) = prefix ++ base).
    now rewrite !innermost_unmarked_erase. }
  rewrite E in U.
  destruct (proj2 uniform_has_bounded_height _ _ _ _ _ _ _ _ U) as [h H].
  exists prefix, n, l, p, target, h. now split.
Qed.

(** В частности, положительный вывод продолжения с единственной меткой
    предъявляет одно и то же внутреннее обращение в размеченном контексте
    и ограниченную по высоте обратную цепочку без отмеченного вхождения. *)
Corollary innermost_positive_continuation :
  forall n l derived base B (env : environment B) g count,
  demand_uniform n l
    ((true, derived) :: innermost_unmarked base) B env g count ->
  0 < count ->
  exists prefix n' l' p target h,
    demand_back n' l'
      (innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target 0 /\
    bounded_uniform_back h n' l' (prefix ++ base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target.
Proof.
  intros n l derived base B env g count D Positive.
  apply innermost_selected_unmarked.
  eapply (proj1 (innermost_selected_mutual derived base)
    n l _ B env g count D []); [reflexivity|exact Positive].
Qed.

(** Внутреннее обращение с корректным полным чистым контекстом, корректной
    производной и допустимым целевым runtime-термом. Границы не меньше
    начальных; префикс может содержать законы переводов вложенных правил. *)
Definition innermost_selected_wf
    (derived : closure) (base : context) (old level : nat) : Prop :=
  exists prefix n l p target,
    old <= n /\ level <= l /\
    context_wf n l (prefix ++ derived :: base) /\
    closure_wf n l derived /\ runtime_term_wf n l target /\
    demand_back n l
      (innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target 0.

(** Положительный прямой или обратный вывод корректной секвенции содержит
    корректное внутреннее обращение. Для локальной импликации замыкание
    помещается в префикс; под всеобщей целью границы и уровень повышаются,
    а новое eigen-имя и прежние значения окружения остаются корректны. *)
Theorem innermost_selected_wf_mutual :
  forall derived base old level,
  (forall n l ctx B e g count,
    demand_uniform n l ctx B e g count ->
    old <= n -> level <= l ->
    context_wf n l (demand_erase ctx) ->
    environment_wf n l e -> goal_wf n l g ->
    forall prefix,
      ctx = innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base ->
      0 < count -> innermost_selected_wf derived base old level) /\
  (forall n l ctx B e d p t count,
    demand_back n l ctx B e d p t count ->
    old <= n -> level <= l ->
    context_wf n l (demand_erase ctx) ->
    environment_wf n l e -> clause_wf n l d ->
    forall prefix,
      ctx = innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base ->
      0 < count -> innermost_selected_wf derived base old level).
Proof.
  intros derived base old level.
  apply demand_mutind; intros; try lia.
  - destruct (Nat.eq_dec da 0) as [Z|NZ].
    + eapply H0; eauto; simpl in *; try tauto; lia.
    + eapply H; eauto; simpl in *; try tauto; lia.
  - eapply H; eauto; simpl in *; tauto.
  - eapply H; eauto; simpl in *; tauto.
  - eapply H; eauto.
    intros [x|]; simpl; [apply H3|assumption].
  - eapply H; eauto; try lia.
    + eapply (context_wf_mono (demand_erase ctx) n (S n) l (S l));
        [lia|lia|exact H2].
    + intros [x|]; simpl.
      * eapply (runtime_wf_mono (e x) n (S n) l (S l));
          [lia|lia|apply H3].
      * unfold runtime_term_wf, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + simpl in H4.
      eapply (proj1 formulas_wf_mono _ g n (S n) l (S l));
        [lia|lia|exact H4].
  - eapply H with (prefix := {| closure_binders := B;
        closure_clause := c; closure_env := e |} :: prefix); eauto.
    + simpl. constructor; [split; [exact H3|simpl in H4; tauto]|exact H2].
    + simpl in H4. tauto.
    + simpl. now rewrite H5.
  - assert (WC : closure_wf n l c).
    { unfold context_wf in H2. rewrite Forall_forall in H2. apply H2.
      unfold demand_erase. apply in_map_iff.
      exists (mark, c). now split. }
    destruct mark.
    + destruct count as [|count].
      * assert (c = derived).
        { eapply innermost_marked_member. now rewrite <- H5. }
        subst c. exists prefix, n, l, p, (apply_bound_env e t).
        split; [assumption|]. split; [assumption|].
        split.
        -- unfold demand_erase in H2. rewrite H5 in H2.
           unfold innermost_unmarked in H2.
           rewrite map_app in H2. simpl in H2.
           repeat rewrite map_map in H2.
           simpl in H2.
           repeat rewrite map_id in H2. exact H2.
        -- split; [exact WC|]. split.
           ++ eapply instantiate_wf; eauto.
           ++ now rewrite <- H5.
      * eapply H; eauto; try lia; apply WC.
    + eapply H; eauto; try lia; apply WC.
  - eapply H; eauto; simpl in *; tauto.
  - eapply H; eauto; simpl in *; tauto.
  - eapply H; eauto; simpl in *; tauto.
  - eapply H; eauto.
    intros [x|]; simpl; [apply H3|assumption].
Qed.

(** Корректное внутреннее обращение сохраняет корректность после удаления
    только отмеченного вхождения; та же цепочка имеет конечную высоту. *)
Lemma innermost_selected_wf_bounded :
  forall derived base old level,
  innermost_selected_wf derived base old level ->
  exists prefix n l p target h,
    old <= n /\ level <= l /\
    context_wf n l (prefix ++ derived :: base) /\
    context_wf n l (prefix ++ base) /\
    closure_wf n l derived /\ runtime_term_wf n l target /\
    demand_back n l
      (innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target 0 /\
    bounded_uniform_back h n l (prefix ++ base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target.
Proof.
  intros derived base old level
    [prefix [n [l [p [target [N [L [CW [DW [TW Back]]]]]]]]]].
  pose proof (proj2 demand_zero_elimination_mutual _ _ _ _ _ _ _ _ _
    Back eq_refl) as U.
  assert (E : demand_unmarked
    (innermost_unmarked prefix ++
      (true, derived) :: innermost_unmarked base) = prefix ++ base).
  { unfold demand_unmarked at 1. rewrite filter_app, map_app. simpl.
    change (demand_unmarked (innermost_unmarked prefix) ++
      demand_unmarked (innermost_unmarked base) = prefix ++ base).
    now rewrite !innermost_unmarked_erase. }
  rewrite E in U.
  destruct (proj2 uniform_has_bounded_height _ _ _ _ _ _ _ _ U) as [h H].
  exists prefix, n, l, p, target, h.
  split; [exact N|]. split; [exact L|]. split; [exact CW|].
  split; [eapply context_wf_of_keep; exact CW|].
  split; [exact DW|]. split; [exact TW|]. now split.
Qed.

(** Положительный вывод корректного продолжения конструктивно предъявляет
    корректное внутреннее обращение и его ограниченную обратную цепочку:
    применяется взаимная лемма с пустым префиксом, затем устраняется метка.
    Это не свидетельство существования сертификата продолжения. *)
Corollary innermost_positive_continuation_wf :
  forall n l derived base B (env : environment B) g count,
  context_wf n l (derived :: base) ->
  environment_wf n l env -> goal_wf n l g ->
  demand_uniform n l
    ((true, derived) :: innermost_unmarked base) B env g count ->
  0 < count ->
  exists prefix n' l' p target h,
    n <= n' /\ l <= l' /\
    context_wf n' l' (prefix ++ derived :: base) /\
    context_wf n' l' (prefix ++ base) /\
    closure_wf n' l' derived /\ runtime_term_wf n' l' target /\
    demand_back n' l'
      (innermost_unmarked prefix ++
        (true, derived) :: innermost_unmarked base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target 0 /\
    bounded_uniform_back h n' l' (prefix ++ base)
      (closure_binders derived) (closure_env derived)
      (closure_clause derived) p target.
Proof.
  intros n l derived base B env g count CW EW GW D Positive.
  apply innermost_selected_wf_bounded.
  assert (Erased : context_wf n l
    (demand_erase ((true, derived) :: innermost_unmarked base))).
  { unfold demand_erase, innermost_unmarked. simpl.
    rewrite map_map. simpl. now rewrite map_id. }
  eapply (proj1 (innermost_selected_wf_mutual derived base n l)
    n l _ B env g count D (le_n n) (le_n l) Erased EW GW []).
  - reflexivity.
  - exact Positive.
Qed.
