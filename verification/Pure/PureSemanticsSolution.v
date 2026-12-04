Require Import Terms Kripke Pure.PureSolution Pure.PureSemanticsContext.

(** * Семантика решений и открытая общезначимость

    Подстановка решения во всей секвенции соответствует переоценке
    её свободных логических имён. Согласие оценок формулируется
    поточечно; экстенсиональность не требуется. *)

(** Общезначимость экземпляра открытой секвенции: одно и то же решение
    применяется к контексту, окружению и цели. Общезначимость проверяется
    во всех моделях, мирах и допустимых оценках; допустимость самого
    решения и реализация хранилища в это определение не входят. *)
Definition open_solution_valid {B} (d : context) (e : environment B)
    (g : goal B) (rho : variable -> runtime_term) : Prop :=
  sequent_valid (solution_context rho d) (solution_environment rho e)
    (solution_goal rho g).

(** ** Переоценка и подстановка в формулах и контекстах *)

Section SubstitutionForcing.
  Context (M : kripke_model).

  (** Поточечное согласие всех трёх компонентов семантических оценок. *)
  Definition valuation_agrees {B} (v q : valuation M B) : Prop :=
    (forall x, logical_value M v x = logical_value M q x) /\
    (forall x, eigen_value M v x = eigen_value M q x) /\
    (forall b, bound_value M v b = bound_value M q b).

  (** Поточечное согласие сохраняет истинность цели. *)
  Lemma forcing_goal_agrees : forall B (g : goal B) w (v q : valuation M B),
      valuation_agrees v q ->
      (forces_goal M w v g <-> forces_goal M w q g).
  Proof.
    intros B g w v q [L [E V]].
    exact (proj1 (forcing_pointwise M) B g w v q L E V).
  Qed.

  (** Поточечное согласие сохраняет истинность программной формулы. *)
  Lemma forcing_clause_agrees : forall B (c : clause B) w
      (v q : valuation M B), valuation_agrees v q ->
      (forces_clause M w v c <-> forces_clause M w q c).
  Proof.
    intros B c w v q [L [E V]].
    exact (proj2 (forcing_pointwise M) B c w v q L E V).
  Qed.

  (** Переоценка коммутирует с расширением связанного окружения поточечно. *)
  Lemma substituted_valuation_extend_agrees : forall B (v : valuation M B) sigma x,
      valuation_agrees
        (substituted_valuation M (extend M x v) sigma)
        (extend M x (substituted_valuation M v sigma)).
  Proof.
    intros B v sigma x; split; [|split].
    - intro y. simpl. rewrite eval_runtime_extend. reflexivity.
    - intro y. reflexivity.
    - intros [b|]; reflexivity.
  Qed.

  (** Подстановка свободных логических имён коммутирует с истинностью
      целей и программных формул во всех мирах. *)
  Lemma solution_forcing :
    (forall B (g : goal B) w (v : valuation M B) sigma,
      forces_goal M w v (solution_goal sigma g) <->
      forces_goal M w (substituted_valuation M v sigma) g) /\
    (forall B (c : clause B) w (v : valuation M B) sigma,
      forces_clause M w v (solution_clause sigma c) <->
      forces_clause M w (substituted_valuation M v sigma) c).
  Proof.
    apply (PureFormulas.formula_mutual_ind
      (fun B (g : goal B) => forall w (v : valuation M B) sigma,
        forces_goal M w v (solution_goal sigma g) <->
        forces_goal M w (substituted_valuation M v sigma) g)
      (fun B (c : clause B) => forall w (v : valuation M B) sigma,
        forces_clause M w v (solution_clause sigma c) <->
        forces_clause M w (substituted_valuation M v sigma) c)).
    - intros B p t w v sigma. simpl. rewrite solution_term_eval. tauto.
    - intros B a b w v sigma. simpl. rewrite !solution_term_eval. tauto.
    - intros B w v sigma. simpl. tauto.
    - intros B w v sigma. simpl. tauto.
    - intros B a IA b IB w v sigma. simpl.
      rewrite IA, IB. tauto.
    - intros B a IA b IB w v sigma. simpl.
      rewrite IA, IB. tauto.
    - intros B a IH w v sigma. simpl. split.
      + intros [x [D H]]. exists x. split; [exact D|].
        apply (proj1 (forcing_goal_agrees (option B) a w _ _
          (substituted_valuation_extend_agrees B v sigma x))).
        exact (proj1 (IH w (extend M x v) sigma) H).
      + intros [x [D H]]. exists x. split; [exact D|].
        apply (proj2 (IH w (extend M x v) sigma)).
        apply (proj2 (forcing_goal_agrees (option B) a w _ _
          (substituted_valuation_extend_agrees B v sigma x)) H).
    - intros B a IH w v sigma. simpl. split; intros H u x R D.
      + apply (proj1 (forcing_goal_agrees (option B) a u _ _
          (substituted_valuation_extend_agrees B v sigma x))).
        exact (proj1 (IH u (extend M x v) sigma) (H u x R D)).
      + apply (proj2 (IH u (extend M x v) sigma)).
        apply (proj2 (forcing_goal_agrees (option B) a u _ _
          (substituted_valuation_extend_agrees B v sigma x)) (H u x R D)).
    - intros B d ID a IA w v sigma. simpl. split; intros H u R C.
      + apply (proj1 (IA u v sigma)), H; [exact R|].
        exact (proj2 (ID u v sigma) C).
      + apply (proj2 (IA u v sigma)), H; [exact R|].
        exact (proj1 (ID u v sigma) C).
    - intros B p t w v sigma. simpl. rewrite solution_term_eval. tauto.
    - intros B a IA p t w v sigma. simpl. split; intros H u R G.
      + rewrite <- solution_term_eval. apply H; [exact R|].
        exact (proj2 (IA u v sigma) G).
      + rewrite solution_term_eval. apply H; [exact R|].
        exact (proj1 (IA u v sigma) G).
    - intros B a IH w v sigma. simpl. split; intros H u x R D.
      + apply (proj1 (forcing_clause_agrees (option B) a u _ _
          (substituted_valuation_extend_agrees B v sigma x))).
        exact (proj1 (IH u (extend M x v) sigma) (H u x R D)).
      + apply (proj2 (IH u (extend M x v) sigma)).
        apply (proj2 (forcing_clause_agrees (option B) a u _ _
          (substituted_valuation_extend_agrees B v sigma x)) (H u x R D)).
    - intros B a IA b IB w v sigma. simpl.
      rewrite IA, IB. tauto.
  Qed.

  (** Раскрытие сохранённого окружения коммутирует с переоценкой решения. *)
  Lemma environment_solution_agrees : forall B
      (rho : valuation M Empty_set) (e : environment B) sigma,
      valuation_agrees
        (substituted_valuation M
          (environment_valuation M rho (solution_environment sigma e)) sigma)
        (environment_valuation M (substituted_valuation M rho sigma) e).
  Proof.
    intros B rho e sigma; split; [|split].
    - intro x. simpl. apply eval_runtime_logical_agrees; reflexivity.
    - intro x. reflexivity.
    - intro b. simpl. apply eval_runtime_instance.
  Qed.

  (** Истинность решённого контекста равносильна истинности исходного
      контекста в переоценке; все ячейки окружений учитываются. *)
  Lemma solution_context_forcing : forall w
      (rho : valuation M Empty_set) (d : context) sigma,
      forces_context M w rho (solution_context sigma d) <->
      forces_context M w (substituted_valuation M rho sigma) d.
  Proof.
    intros w rho d; induction d as [|c rest IH]; intro sigma.
    - simpl. split; constructor.
    - destruct c as [B cl e]. simpl.
      split; intro H; inversion H as [|? ? Hc Hr]; constructor.
      + unfold forces_closure in *. simpl in *.
        apply (proj1 (forcing_clause_agrees B cl w _ _
          (environment_solution_agrees B rho e sigma))).
        exact (proj1 (proj2 solution_forcing B cl w _ sigma) Hc).
      + exact (proj1 (IH sigma) Hr).
      + unfold forces_closure in *. simpl in *.
        apply (proj2 (proj2 solution_forcing B cl w _ sigma)).
        exact (proj2 (forcing_clause_agrees B cl w _ _
          (environment_solution_agrees B rho e sigma)) Hc).
      + exact (proj2 (IH sigma) Hr).
  Qed.
End SubstitutionForcing.

(** ** От общезначимого экземпляра к исходной цели *)

(** Общезначимый экземпляр секвенции обосновывает исходную цель в любой
    допустимой оценке, значения которой решение сохраняет. Это относится
    и к термам в сохранённых окружениях цели и замыканий контекста. *)
Lemma open_solution_valid_fixed : forall B d (env : environment B) g sigma,
    open_solution_valid d env g sigma ->
    forall M w (rho : valuation M Empty_set),
    valuation_in M w rho ->
    (forall x, logical_value M (substituted_valuation M rho sigma) x =
               logical_value M rho x) ->
    forces_context M w rho d ->
    forces_goal M w (environment_valuation M rho env) g.
Proof.
  intros B d env g sigma Valid M w rho V Fixed C.
  assert (Solved : forces_context M w rho (solution_context sigma d)).
  { apply (proj2 (solution_context_forcing M w rho d sigma)).
    apply (forces_context_components M w rho _ d); [|reflexivity|exact C].
    intro x. symmetry. apply Fixed. }
  pose proof (Valid M w rho V Solved) as Goal.
  apply (proj1 (proj1 (solution_forcing M) B g w _ sigma)) in Goal.
  apply (proj1 (forcing_goal_agrees M B g w _ _
    (environment_solution_agrees M B rho env sigma))) in Goal.
  refine (proj1 (forcing_goal_agrees M B g w _ _ _) Goal).
  split; [exact Fixed|split; [reflexivity|]].
  intro b. simpl. apply eval_runtime_logical_agrees; [exact Fixed|reflexivity].
Qed.
