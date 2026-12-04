From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms TermWorldBounds Store Substitution.Substitution Pure.PureFormulas
  Pure.PureSolution Pure.PureFormulaBounds Pure.Uniform.PureUniformStructural.
Require Import Substitution.SubstitutionWorldBounds.

(** * Перенос чистого равномерного вывода к старой границе

    При корректности исходной секвенции вывод на произвольной границе
    переносится к сжатой модели того же хранилища на старой границе.
    Под всеобщей целью новые eigen-переменные отображаются по глубине,
    а не заменяются константой. *)

(** ** Корректность секвенции и граница исходного вывода *)

(** Для произвольной корректной чистой секвенции и модели старого
    хранилища существует малая scoped-модель, сохраняющая модель хранилища
    и корректность всей преобразованной секвенции на исходной границе.
    Выводимость преобразованной цели этим утверждением не устанавливается. *)
Theorem small_world_structural_data : forall old level st rho ctx B
    (env : environment B) (g : goal B),
  store_below old st -> store_model rho st -> scoped_instance rho ->
  context_wf old level ctx -> environment_wf old level env ->
  goal_wf old level g ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 st /\
    (forall x, ids_below old (rho0 x)) /\
    context_wf old level (solution_context rho0 ctx) /\
    environment_wf old level (solution_environment rho0 env) /\
    goal_wf old level (solution_goal rho0 g).
Proof.
  intros old level st rho ctx B env g Bound Model Scoped C E G.
  exists (small_world_solution old rho).
  destruct (small_world_solution_wf old rho Scoped) as [S I].
  split; [exact S|]. split.
  - eapply small_world_store_model; eauto.
  - split; [exact I|]. split.
    + eapply small_world_solution_context_wf; eauto.
    + split.
      * eapply small_world_solution_environment_wf; eauto.
      * eapply (proj1 small_world_solution_formulas_wf); eauto.
Qed.

(** Если исходное решение имеет неограниченные образы, границу данного
    вывода можно увеличить до вычисляемого максимума, на котором вся
    преобразованная секвенция корректна. Само решение не заменяется.
    Это подготовка к переносу под всеобщими кванторами, а не уменьшение
    границы вывода. *)
Lemma small_world_source_raise_wf : forall old bound level rho ctx B
    (env : environment B) (g : goal B),
  scoped_instance rho -> context_wf old level ctx ->
  environment_wf old level env -> goal_wf old level g ->
  uniform bound level (solution_context rho ctx) B
    (solution_environment rho env) (solution_goal rho g) ->
  exists source, old <= source /\ bound <= source /\
    context_wf source level (solution_context rho ctx) /\
    environment_wf source level (solution_environment rho env) /\
    goal_wf source level (solution_goal rho g) /\
    uniform source level (solution_context rho ctx) B
      (solution_environment rho env) (solution_goal rho g).
Proof.
  intros old bound level rho ctx B env g Scoped C E G U.
  set (rectangle :=
    Terms.open_rectangle_bound old level rho).
  exists (Nat.max bound rectangle).
  assert (Old : old <= rectangle).
  { unfold rectangle, Terms.open_rectangle_bound.
    apply Nat.le_max_l. }
  assert (Rect : rectangle <= Nat.max bound rectangle) by apply Nat.le_max_r.
  split; [lia|]. split; [apply Nat.le_max_l|]. split.
  - eapply context_wf_mono; [exact Rect|apply le_n|].
    unfold rectangle. now apply
      PureSolution.open_rectangle_solution_context_wf.
  - split.
    + intros x. eapply runtime_wf_mono; [exact Rect|apply le_n|].
      unfold rectangle. eapply
        PureFormulas.open_rectangle_solution_environment_wf;
        eauto.
    + split.
      * eapply (proj1 formulas_wf_mono); [exact Rect|apply le_n|].
        unfold rectangle. now apply
          (proj1
            PureSolution.open_rectangle_solution_formulas_wf).
      * eapply (proj1 lifting_uniform_bound_mutual); [exact U|].
        apply Nat.le_max_l.
Qed.

(** ** Послойный перенос вывода в сжатую сигнатуру *)

(** Взаимный перенос равномерного и обратного выводов по отображению малого
    мира. Корректность исходной секвенции передаётся на каждом шаге;
    свидетели отображаются гомоморфно, а под [forall] новая пара
    eigen-переменных обрабатывается увеличением глубины. Стабильность старых
    данных и поточечное соответствие окружений согласуют соседние глубины. *)
Theorem small_world_uniform_mutual :
  (forall n l d B (e : environment B) g,
    uniform n l d B e g ->
    forall old source depth, n = source + depth -> old <= source ->
      context_wf n l d -> environment_wf n l e -> goal_wf n l g ->
      uniform (old + depth) l (small_world_depth_context old source depth d) B
        (small_world_depth_environment old source depth e)
        (small_world_depth_goal old source depth g)) /\
  (forall n l d B (e : environment B) c p t,
    uniform_back n l d B e c p t ->
    forall old source depth, n = source + depth -> old <= source ->
      context_wf n l d -> environment_wf n l e -> clause_wf n l c ->
      uniform_back (old + depth) l (small_world_depth_context old source depth d) B
        (small_world_depth_environment old source depth e)
        (small_world_depth_clause old source depth c) p
        (small_world_depth_term old source depth t)).
Proof.
  apply lifting_uniform_mutind; intros; subst n; simpl in *.
  - constructor.
  - apply U_eq. rewrite !small_world_depth_instantiate, e0. reflexivity.
  - apply U_and; [eapply H|eapply H0]; eauto; tauto.
  - apply U_or_l. eapply H; eauto; tauto.
  - apply U_or_r. eapply H; eauto; tauto.
  - eapply U_exists with (t := small_world_depth_term old source depth t).
    + now apply small_world_depth_proof_term.
    + eapply (proj1 lifting_uniform_pointwise_mutual).
      * eapply H; eauto. intros [x|]; simpl; auto.
      * apply lifting_context_rel_refl.
      * intros [x|]; reflexivity.
  - apply U_forall.
    + now apply small_world_depth_context_wf with (n := source + depth).
    + now apply small_world_depth_environment_wf with
        (n := source + depth).
    + now apply (proj1 small_world_depth_formulas_wf) with
        (n := source + depth).
    + replace (S (old + depth)) with (old + S depth) by lia.
      rewrite <- (proj1 small_world_depth_formulas_stable _ g old source
        depth l H4).
      eapply (proj1 lifting_uniform_pointwise_mutual).
      * eapply (H old source (S depth)); try reflexivity; try lia; eauto.
        -- eapply (context_wf_mono d (source + depth) _
             l); [lia|lia|exact H2].
        -- intros [x|]; simpl.
           ++ eapply (runtime_wf_mono _ (source + depth) _ l);
                [lia|lia|apply H3].
           ++ split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
        -- eapply (proj1 formulas_wf_mono _ g (source + depth) _ l);
             [lia|lia|exact H4].
      * now apply small_world_depth_context_stable with (level := l).
      * now apply small_world_depth_forall_environment.
  - apply U_implies. eapply H; eauto.
    + constructor; [split; tauto|exact H2].
    + tauto.
  - eapply U_atom with (c := small_world_depth_closure old source depth c).
    + now apply small_world_depth_context_member.
    + simpl. rewrite small_world_depth_instantiate.
      eapply H; eauto.
      all: pose proof H2 as W;
        apply Forall_forall with (x := c) in W;
        [unfold closure_wf in W; tauto|exact i].
  - apply UB_fact. rewrite small_world_depth_instantiate, e0. reflexivity.
  - apply UB_rule.
    + rewrite small_world_depth_instantiate, e0. reflexivity.
    + eapply H; eauto; tauto.
  - apply UB_and_l. eapply H; eauto; tauto.
  - apply UB_and_r. eapply H; eauto; tauto.
  - eapply UB_forall with
      (witness := small_world_depth_term old source depth witness).
    + now apply small_world_depth_proof_term.
    + eapply (proj2 lifting_uniform_pointwise_mutual).
      * eapply H; eauto. intros [x|]; simpl; auto.
      * apply lifting_context_rel_refl.
      * intros [x|]; reflexivity.
Qed.

(** Равномерный вывод под произвольной scoped-моделью ограниченного
    хранилища допускает малую scoped-модель того же хранилища и вывод на
    исходной границе при корректности исходной секвенции. Сначала граница
    источника увеличивается до достаточной, затем вывод переносится по
    глубинам и сопоставляется с подстановкой сжатой модели. Факторизация
    исходного решения через сжатую модель не утверждается. *)
Theorem small_world_uniform_at_old : forall old bound level st rho ctx B
    (env : environment B) (g : goal B),
  store_below old st -> store_model rho st -> scoped_instance rho ->
  context_wf old level ctx -> environment_wf old level env ->
  goal_wf old level g ->
  uniform bound level (solution_context rho ctx) B
    (solution_environment rho env) (solution_goal rho g) ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 st /\
    uniform old level (solution_context rho0 ctx) B
      (solution_environment rho0 env) (solution_goal rho0 g).
Proof.
  intros old bound level st rho ctx B env g Store Model Scoped C E G U.
  destruct (small_world_source_raise_wf old bound level rho ctx B env g
    Scoped C E G U) as [source [Old [Bound [CW [EW [GW Raised]]]]]].
  pose proof (proj1 small_world_uniform_mutual source level
    (solution_context rho ctx) B (solution_environment rho env)
    (solution_goal rho g) Raised old source 0) as Transport.
  rewrite !Nat.add_0_r in Transport.
  specialize (Transport eq_refl Old CW EW GW).
  rewrite (proj1 small_world_solution_formulas_zero B g old source level rho G)
    in Transport.
  exists (small_world_solution old rho). split.
  - exact (proj1 (small_world_solution_wf old rho Scoped)).
  - split; [now apply small_world_store_model with (rho := rho)|].
    eapply (proj1 lifting_uniform_pointwise_mutual); [exact Transport| |].
    + now apply small_world_solution_context_zero with (level := level).
    + now apply small_world_solution_environment_zero with (level := level).
Qed.
