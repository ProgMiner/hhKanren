From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics
  Pure.PureSemanticsSupport
  Pure.Herbrand.PureHerbrandReflection.
Require Import TermWorldBounds Store Substitution.Substitution
  Substitution.SubstitutionWorldBounds Pure.PureFormulaBounds.
Require Export Pure.PureGroundCoding Pure.PureSolution
  Pure.Uniform.PureUniformTransport.

(** * Логическая полнота открытых секвенций

    После синтаксического кодирования секвенции в [PureGroundCoding]
    доказываем сохранение общезначимости во всех моделях. Затем отражаем
    кодированную секвенцию в мире Эрбрана и декодируем равномерный вывод.
    Это логическая полнота, а не утверждение о завершении поиска.
    Отдельное следствие применяет полноту к сжатому экземпляру при
    условии, что общезначимость именно этого экземпляра уже установлена. *)

(** ** Сохранение общезначимости при кодировании *)

(** Переоценка исходных свободных имён значениями соответствующих ground-имён;
    значения связанных имён при этом не меняются. *)
Definition open_decode_valuation (M : kripke_model) {B} fl fe
    (v : valuation M B) : valuation M B :=
  {| logical_value := fun x => eigen_value M v (fl x);
     eigen_value := fun x => eigen_value M v (fe x);
     bound_value := bound_value M v |}.

(** Допустимость оценки сохраняется переоценкой и для бесконечных типов имён. *)
Lemma open_decode_valuation_in : forall M B fl fe w (v : valuation M B),
    valuation_in M w v -> valuation_in M w (open_decode_valuation M fl fe v).
Proof. intros M B fl fe w v [L [E V]]; repeat split; simpl; auto. Qed.

(** Вычисление кодированного терма совпадает с вычислением исходного терма
    в переоценке; коллизии не влияют на это семантическое равенство. *)
Lemma open_encode_eval : forall M B (t : term B) fl fe (v : valuation M B),
    eval M v (open_encode_term fl fe t) =
    eval M (open_decode_valuation M fl fe v) t.
Proof.
  unfold open_encode_term.
  intros M B t; induction t; intros; simpl; try reflexivity.
  now rewrite IHt1, IHt2.
Qed.

(** Переоценка коммутирует с введением связанной переменной определительно,
    что позволяет переносить семантику под оба вида кванторов. *)
Lemma open_decode_valuation_extend : forall M B fl fe (v : valuation M B) x,
    open_decode_valuation M fl fe (extend M x v) =
    extend M x (open_decode_valuation M fl fe v).
Proof. reflexivity. Qed.

(** Истинность кодированных целей и программных формул равносильна истинности
    исходных формул при переоценке во всех мирах, в том числе под импликациями. *)
Lemma open_encode_forcing : forall M,
  (forall B (g : goal B) w (v : valuation M B) fl fe,
    forces_goal M w v (open_encode_goal fl fe g) <->
    forces_goal M w (open_decode_valuation M fl fe v) g) /\
  (forall B (c : clause B) w (v : valuation M B) fl fe,
    forces_clause M w v (open_encode_clause fl fe c) <->
    forces_clause M w (open_decode_valuation M fl fe v) c).
Proof.
  intro M. apply formula_mutual_ind;
    cbn [open_encode_goal open_encode_clause forces_goal forces_clause];
    intros; try rewrite ?open_encode_eval; try tauto.
  - rewrite H, H0. reflexivity.
  - rewrite H, H0. reflexivity.
  - split; intros [x [D A]]; exists x; split; [exact D| |exact D|].
    + exact (proj1 (H w (extend M x v) fl fe) A).
    + exact (proj2 (H w (extend M x v) fl fe) A).
  - split; intros A u x R D.
    + exact (proj1 (H u (extend M x v) fl fe) (A u x R D)).
    + exact (proj2 (H u (extend M x v) fl fe) (A u x R D)).
  - split; intros A u R C.
    + apply H0, A; auto. apply H; exact C.
    + apply H0, A; auto. apply H; exact C.
  - split; intros A u R G; apply A; auto; apply H; exact G.
  - split; intros A u x R D.
    + exact (proj1 (H u (extend M x v) fl fe) (A u x R D)).
    + exact (proj2 (H u (extend M x v) fl fe) (A u x R D)).
  - rewrite H, H0. reflexivity.
Qed.

(** То же семантическое равенство для runtime-терма; тип связанных имён
    исходной оценки значения не имеет. *)
Lemma open_encode_eval_runtime : forall M B (v : valuation M B) fl fe t,
    eval_runtime M v (open_encode_term fl fe t) =
    eval_runtime M (open_decode_valuation M fl fe v) t.
Proof.
  intros. unfold eval_runtime.
  exact (open_encode_eval M Empty_set t fl fe (runtime_valuation M v)).
Qed.

(** Кодирование лексического окружения согласуется с переоценкой цели. *)
Lemma open_encode_goal_environment : forall M B (g : goal B) w
    (v : valuation M Empty_set) (e : environment B) fl fe,
    forces_goal M w (environment_valuation M v (open_encode_environment fl fe e))
      (open_encode_goal fl fe g) <->
    forces_goal M w (environment_valuation M (open_decode_valuation M fl fe v) e) g.
Proof.
  intros M B g w v e fl fe. rewrite (proj1 (open_encode_forcing M)).
  apply (proj1 (forcing_pointwise M)); intros; try reflexivity.
  apply open_encode_eval_runtime.
Qed.

(** То же согласование для замыкания программной формулы и её окружения. *)
Lemma open_encode_closure_forcing : forall M w (v : valuation M Empty_set)
    fl fe c,
    forces_closure M w v (open_encode_closure fl fe c) <->
    forces_closure M w (open_decode_valuation M fl fe v) c.
Proof.
  intros M w v fl fe [B p e]. unfold forces_closure, closure_valuation,
    open_encode_closure; simpl.
  rewrite (proj2 (open_encode_forcing M)).
  apply (proj2 (forcing_pointwise M)); intros; try reflexivity.
  apply open_encode_eval_runtime.
Qed.

(** Кодирование переносит общезначимость всей секвенции в любой модели,
    совместно для цели и каждого замыкания контекста. *)
Theorem open_encode_sequent_valid : forall B d (e : environment B)
    (g : goal B) fl fe,
    sequent_valid d e g ->
    sequent_valid (open_encode_context fl fe d)
      (open_encode_environment fl fe e) (open_encode_goal fl fe g).
Proof.
  intros B d e g fl fe Valid M w v V C.
  apply (proj2 (open_encode_goal_environment M B g w v e fl fe)).
  apply Valid.
  - now apply open_decode_valuation_in.
  - unfold open_encode_context, forces_context in *.
    apply Forall_forall. intros c I.
    apply Forall_forall with (x := open_encode_closure fl fe c) in C;
      [|apply in_map; exact I].
    now apply (proj1 (open_encode_closure_forcing M w v fl fe c)).
Qed.

(** ** Отражение кодированной секвенции в корневом мире *)

(** Корневая оценка буквально восстанавливает любой доступный ground-терм;
    это относится также к значениям лексических окружений. *)
Lemma open_herbrand_root_ground_eval : forall w t,
    no_logical_vars t -> runtime_term_wf (hw_bound w) (hw_level w) t ->
    herbrand_runtime
      (eval_runtime herbrand_model (herbrand_root_valuation w) t) = t.
Proof.
  intros w t G W.
  destruct (herbrand_no_logical_representable t G) as [h H].
  rewrite <- H in *. rewrite herbrand_root_eval_runtime; auto.
Qed.

(** Интерпретация ground-окружения в корневой оценке допустима в мире и
    согласована с этим окружением поточечно, без равенства функций. *)
Lemma open_herbrand_root_environment : forall B w (e : environment B),
    environment_wf (hw_bound w) (hw_level w) e ->
    herbrand_ground_environment e ->
    valuation_in herbrand_model w
      (environment_valuation herbrand_model (herbrand_root_valuation w) e) /\
    herbrand_valuation_matches w e
      (environment_valuation herbrand_model (herbrand_root_valuation w) e).
Proof.
  intros B w e W G. pose proof (herbrand_root_valuation_in w) as V.
  split.
  - destruct V as [L [E _]]. split; [exact L|]. split; [exact E|].
    intro b. change (domain herbrand_model w
      (eval_runtime herbrand_model (herbrand_root_valuation w) (e b))).
    apply eval_runtime_in_domain. exact (herbrand_root_valuation_in w).
  - split.
    + intros x X Y. apply herbrand_root_eigen_identity; assumption.
    + intro b. simpl. apply open_herbrand_root_ground_eval.
      * exact (G b).
      * exact (W b).
Qed.

(** Отражение общезначимой ground-секвенции с произвольным конечным
    контекстом: его замыкания истинны в каноническом мире, поскольку
    доступны для обратного вывода. *)
Theorem open_ground_sequent_reflection : forall B d (e : environment B)
    (g : goal B) n level,
    context_wf n level d -> herbrand_ground_context d ->
    environment_wf n level e -> herbrand_ground_environment e ->
    goal_wf n level g -> herbrand_ground_goal g = g ->
    sequent_valid d e g -> uniform n level d B e g.
Proof.
  intros B d e g n level DW DG EW EG GW GG Valid.
  set (w := {| hw_bound := n; hw_level := level; hw_context := d;
    hw_context_wf := DW; hw_context_ground := DG |}).
  set (r := herbrand_root_valuation w).
  assert (C : forces_context herbrand_model w r d).
  { apply Forall_forall. intros [C c env] InD.
    pose proof DW as W. apply Forall_forall with
      (x := {| closure_binders := C; closure_clause := c;
              closure_env := env |}) in W; [|exact InD].
    destruct W as [WE WC].
    destruct (DG _ InD) as [GC GE].
    destruct (open_herbrand_root_environment C w env WE GE) as [VI VM].
    unfold forces_closure, closure_valuation; simpl.
    eapply (proj2 herbrand_reflection_availability); eauto.
    eapply herbrand_member_available; exact InD. }
  destruct (open_herbrand_root_environment B w e EW EG) as [VI VM].
  change (uniform (hw_bound w) (hw_level w) (hw_context w) B e g).
  eapply (proj1 herbrand_reflection_availability B g w e
    (environment_valuation herbrand_model r e)); eauto.
  apply (Valid herbrand_model w r); auto using herbrand_root_valuation_in.
Qed.

(** Семантически общезначимая корректная секвенция имеет равномерный вывод
    после разделяющего ground-кодирования; это конкретное применение модели
    Эрбрана к произвольному контексту, без предположения ground на исходную
    секвенцию. *)
Theorem open_encoded_uniform : forall B d (e : environment B) (g : goal B)
    n level,
    context_wf n level d -> environment_wf n level e -> goal_wf n level g ->
    sequent_valid d e g ->
    uniform (2 * n) level (open_encode_context open_code_logical open_code_eigen d)
      B (open_encode_environment open_code_logical open_code_eigen e)
      (open_encode_goal open_code_logical open_code_eigen g).
Proof.
  intros B d e g n level D E G V. apply open_ground_sequent_reflection.
  - now apply open_encode_context_wf.
  - apply open_encode_context_ground.
  - now apply open_encode_environment_wf.
  - apply open_encode_environment_ground.
  - now apply (proj1 open_encode_formulas_wf).
  - apply (proj1 open_encode_formulas_ground).
  - now apply open_encode_sequent_valid.
Qed.

(** ** Декодирование выводов и полнота открытых секвенций *)

(** Синтаксическая обратимость всей последовательности замыканий выражается
    поточечным соответствием контекстов, без функциональной экстенсиональности. *)
Lemma open_decode_encode_context : forall d n level bound,
    context_wf bound level d ->
    lifting_context_rel
      (open_decode_context n level
        (open_encode_context open_code_logical open_code_eigen d)) d.
Proof.
  intros d n level bound W.
  assert (R : forall c, In c d -> lifting_closure_rel
    (open_decode_closure n level
      (open_encode_closure open_code_logical open_code_eigen c)) c).
  { intros [B p e] C. pose proof W as WC.
    apply Forall_forall with (x :=
      {| closure_binders := B; closure_clause := p; closure_env := e |}) in WC;
      [|exact C].
    destruct WC as [E P]. unfold open_decode_closure, open_encode_closure; simpl.
    rewrite (proj2 open_decode_encode_formulas B p n level bound P).
    constructor. intro b. apply open_decode_encode_environment with (bound := bound).
    exact E. }
  unfold lifting_context_rel, open_decode_context, open_encode_context.
  split; intros c C.
  - apply in_map_iff in C. destruct C as [ec [<- C]].
    apply in_map_iff in C. destruct C as [original [<- C]].
    exists original; split; [exact C|now apply R].
  - exists (open_decode_closure n level
      (open_encode_closure open_code_logical open_code_eigen c)).
    split; [apply in_map; apply in_map; exact C|now apply R].
Qed.

(** Взаимный перенос равномерного и сфокусированного выводов; текущие
    границы имеют вид [2*n+depth] и [n+depth], уровень — [level+depth].
    Индукция по выводу применяет декодирование к свидетелям и контексту;
    при всеобщности лемма о свежей eigen-переменной согласует две границы. *)
Lemma open_decode_uniform_mutual :
  (forall m k d B (e : environment B) g, uniform m k d B e g ->
    forall n level depth d' (e' : environment B),
      m = 2 * n + depth -> k = level + depth ->
      context_wf m k d -> environment_wf m k e -> goal_wf m k g ->
      context_wf (n + depth) (level + depth) d' ->
      open_decode_context_rel n level d d' -> open_decode_env_rel n level e e' ->
      uniform (n + depth) (level + depth) d' B e' (open_decode_goal n level g)) /\
  (forall m k d B (e : environment B) c p t,
    uniform_back m k d B e c p t ->
    forall n level depth d' (e' : environment B),
      m = 2 * n + depth -> k = level + depth ->
      context_wf m k d -> environment_wf m k e -> clause_wf m k c ->
      context_wf (n + depth) (level + depth) d' ->
      open_decode_context_rel n level d d' -> open_decode_env_rel n level e e' ->
      uniform_back (n + depth) (level + depth) d' B e'
        (open_decode_clause n level c) p (open_decode_term n level t)).
Proof.
  apply lifting_uniform_mutind; intros; subst; simpl in *.
  - constructor.
  - apply U_eq. rewrite (open_decode_instantiate_rel B a e e' n0 level H6).
    rewrite (open_decode_instantiate_rel B b e e' n0 level H6). now rewrite e0.
  - apply U_and; [eapply H|eapply H0]; eauto; tauto.
  - apply U_or_l. eapply H; eauto; tauto.
  - apply U_or_r. eapply H; eauto; tauto.
  - eapply U_exists with (t := open_decode_term n0 level t).
    + now apply open_decode_proof_term.
    + eapply H; eauto.
      * intros [x|]; simpl; auto.
      * intros [x|]; simpl; auto.
  - apply U_forall.
    + exact H5.
    + intros x. rewrite H7. apply open_decode_proof_term, H3.
    + eapply (proj1 open_decode_formulas_wf); exact H4.
    + replace (S (n0 + depth)) with (n0 + S depth) by lia.
      replace (S (level + depth)) with (level + S depth) by lia.
      eapply (H n0 level (S depth)); try reflexivity; try lia; eauto.
      * eapply (context_wf_mono d (2 * n0 + depth) _ (level + depth));
          [lia|lia|exact H2].
      * intros [x|]; simpl.
        -- eapply (runtime_wf_mono (e x) (2 * n0 + depth) _
             (level + depth)); [lia|lia|apply H3].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ g (2 * n0 + depth) _
          (level + depth)); [lia|lia|exact H4].
      * eapply (context_wf_mono d' (n0 + depth) _ (level + depth));
          [lia|lia|exact H5].
      * intros [x|]; [apply H7|].
        replace (level + S depth) with (S (level + depth)) by lia.
        change (@EVar Empty_set (n0 + depth, S (level + depth)) =
          lift_runtime (open_decode_eigen n0 level
            (2 * n0 + depth, S (level + depth)))).
        now rewrite open_decode_fresh_eigen.
  - apply U_implies. eapply H; eauto.
    + constructor; [split; tauto|exact H2].
    + tauto.
    + constructor; [|exact H5]. unfold closure_wf; simpl. split.
      * intros x. rewrite H7. now apply open_decode_proof_term, H3.
      * eapply (proj2 open_decode_formulas_wf); tauto.
    + intros c0 [<-|InD].
      * eexists; split; [left; reflexivity|constructor; exact H7].
      * destruct (H6 c0 InD) as [c' [I R]].
        exists c'; split; [right; exact I|exact R].
  - destruct (H6 c i) as [c' [Ic R]].
    pose proof H2 as W. apply Forall_forall with (x := c) in W; auto.
    destruct R.
    eapply U_atom with (c :=
      {| closure_binders := B0; closure_clause := open_decode_clause n0 level c;
         closure_env := e'0 |}); simpl; [exact Ic|].
    rewrite (open_decode_instantiate_rel B t e e' n0 level H7).
    unfold closure_wf in W; simpl in W; destruct W as [WE WC].
    eapply H; eauto.
  - apply UB_fact. now rewrite (open_decode_instantiate_rel B h e e' n0 level H6).
  - apply UB_rule.
    + now rewrite (open_decode_instantiate_rel B h e e' n0 level H7).
    + eapply H; eauto; tauto.
  - apply UB_and_l. eapply H; eauto; tauto.
  - apply UB_and_r. eapply H; eauto; tauto.
  - eapply UB_forall with (witness := open_decode_term n0 level witness).
    + now apply open_decode_proof_term.
    + eapply H; eauto.
      * intros [x|]; simpl; auto.
      * intros [x|]; simpl; auto.
Qed.

(** Общезначимая корректная открытая секвенция имеет равномерный вывод на той
    же границе: сначала применяется ground-кодирование и отражение Эрбрана,
    затем доказанный взаимный перенос и обратимость кодирования. *)
Theorem pure_logical_completeness : forall B d (e : environment B)
    (g : goal B) n level,
    context_wf n level d -> environment_wf n level e -> goal_wf n level g ->
    sequent_valid d e g -> uniform n level d B e g.
Proof.
  intros B d e g n level D E G V.
  pose proof (open_encoded_uniform B d e g n level D E G V) as U.
  pose proof (proj1 open_decode_uniform_mutual
    (2 * n) level (open_encode_context open_code_logical open_code_eigen d) B
    (open_encode_environment open_code_logical open_code_eigen e)
    (open_encode_goal open_code_logical open_code_eigen g) U
    n level 0 d e) as T.
  assert (DC : context_wf (2 * n) level
    (open_encode_context open_code_logical open_code_eigen d))
      by (now apply open_encode_context_wf).
  assert (EC : environment_wf (2 * n) level
    (open_encode_environment open_code_logical open_code_eigen e))
      by (now apply open_encode_environment_wf).
  assert (GC : goal_wf (2 * n) level
    (open_encode_goal open_code_logical open_code_eigen g))
      by (now apply (proj1 open_encode_formulas_wf)).
  assert (CR : open_decode_context_rel n level
    (open_encode_context open_code_logical open_code_eigen d) d)
      by (eapply open_decode_encoded_context_rel; exact D).
  assert (ER : open_decode_env_rel n level
    (open_encode_environment open_code_logical open_code_eigen e) e)
      by (eapply open_decode_encoded_env_rel; exact E).
  specialize (T ltac:(lia) ltac:(lia) DC EC GC
    ltac:(replace (n + 0) with n by lia;
          replace (level + 0) with level by lia; exact D) CR ER).
  replace (n + 0) with n in T by lia.
  replace (level + 0) with level in T by lia.
  rewrite (proj1 open_decode_encode_formulas B g n level n G) in T.
  exact T.
Qed.

(** Вывод из общезначимости сжатого экземпляра. Подстановка может
    измениться: получаем допустимую модель того же хранилища и
    равномерный вывод на старой границе. Общезначимость после сжатия
    дана в посылке: эта теорема не выводит её из общезначимости
    исходного экземпляра. *)
Theorem small_world_from_small_validity : forall old level st rho ctx B
    (env : environment B) (g : goal B),
  store_below old st -> store_model rho st -> scoped_instance rho ->
  context_wf old level ctx -> environment_wf old level env ->
  goal_wf old level g ->
  PureSemanticsContext.sequent_valid
    (solution_context (small_world_solution old rho) ctx)
    (solution_environment (small_world_solution old rho) env)
    (solution_goal (small_world_solution old rho) g) ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 st /\
    uniform old level (solution_context rho0 ctx) B
      (solution_environment rho0 env) (solution_goal rho0 g).
Proof.
  intros old level st rho ctx B env g Bound Model Scoped C E G Valid.
  exists (small_world_solution old rho). split.
  - exact (proj1 (small_world_solution_wf old rho Scoped)).
  - split.
    + eapply small_world_store_model; eauto.
    + eapply pure_logical_completeness.
      * eapply small_world_solution_context_wf; eauto.
      * eapply small_world_solution_environment_wf; eauto.
      * eapply (proj1 small_world_solution_formulas_wf); eauto.
      * exact Valid.
Qed.
