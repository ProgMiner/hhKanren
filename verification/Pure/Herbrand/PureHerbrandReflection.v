From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics
  Pure.Uniform.PureUniform.
Require Export Pure.Herbrand.PureHerbrandValuations.

(** * Отражение истинности в модели Эрбрана

    Монотонность атомарного предиката доказана переносом равномерного вывода.
    Теперь взаимной индукцией связываются два направления: истинная цель
    имеет равномерный вывод, а доступная программная формула истинна.
    Для импликации добавляем замыкание в будущий мир; для всеобщей цели
    расширяем сигнатуру свежей eigen-переменной и канонизируем оценку.
    Эти выводы требуют перечисленных ниже условий ground и корректности. *)

(** ** Доступность программных формул *)

(** Доступность программной формулы означает, что в каждом будущем
    мире всякая обратная цепочка по этой формуле даёт истинный
    целевой атом в том же мире. *)
Definition herbrand_available {B} (w : herbrand_world)
    (e : environment B) (c : clause B) : Prop :=
  forall v, herbrand_future w v -> forall p t,
    uniform_back (hw_bound v) (hw_level v) (hw_context v) B e c p
      (herbrand_runtime t) -> herbrand_predicate p t v.

(** Буквально присутствующее в контексте замыкание доступно: при переходе
    в будущее его принадлежность сохраняется, после чего применяется выбор
    атома и данная обратная цепочка. *)
Lemma herbrand_member_available : forall w B (e : environment B) c,
    In {| closure_binders := B; closure_clause := c; closure_env := e |}
      (hw_context w) -> herbrand_available w e c.
Proof.
  intros w B e c InW v [_ [_ Inc]] p t Back.
  unfold herbrand_predicate.
  eapply U_atom with (c :=
    {| closure_binders := B; closure_clause := c; closure_env := e |}).
  - apply Inc, InW.
  - simpl. rewrite herbrand_runtime_instantiate. exact Back.
Qed.

(** ** Взаимное отражение целей и интерпретация программы *)

(** Отражение для целей и истинность доступных программных формул.
    При указанных условиях отсутствия логических имён, корректности
    формулы и окружения и согласованности допустимой оценки истинная
    цель имеет конечный равномерный вывод, а доступная программная
    формула истинна. Эти направления доказываются вместе, поскольку
    гипотетическая цель обращается к программной формуле, а правило
    с телом — к цели. *)
Lemma herbrand_reflection_availability :
  (forall B (g : goal B) w (e : environment B)
      (rho : valuation herbrand_model B),
    herbrand_ground_context (hw_context w) ->
    herbrand_ground_goal g = g -> herbrand_ground_environment e ->
    goal_wf (hw_bound w) (hw_level w) g ->
    environment_wf (hw_bound w) (hw_level w) e ->
    valuation_in herbrand_model w rho -> herbrand_valuation_matches w e rho ->
    forces_goal herbrand_model w rho g ->
    uniform (hw_bound w) (hw_level w) (hw_context w) B e g) /\
  (forall B (c : clause B) w (e : environment B)
      (rho : valuation herbrand_model B),
    herbrand_ground_context (hw_context w) ->
    herbrand_ground_clause c = c -> herbrand_ground_environment e ->
    clause_wf (hw_bound w) (hw_level w) c ->
    environment_wf (hw_bound w) (hw_level w) e ->
    valuation_in herbrand_model w rho -> herbrand_valuation_matches w e rho ->
    herbrand_available w e c -> forces_clause herbrand_model w rho c).
Proof.
  apply formula_mutual_ind;
    cbn [herbrand_ground_goal herbrand_ground_clause goal_wf clause_wf
      forces_goal forces_clause]; intros;
    try solve [intuition eauto using uniform].
  - assert (T : no_logical_vars t).
    { change (match GAtom n t with
              | GAtom _ a => no_logical_vars a | _ => True end).
      rewrite <- H0. apply logical_vars_to_zero_no_logical. }
    pose proof (herbrand_eval_ground_matches B t w e rho H2 T H5) as E.
    change (herbrand_predicate n (eval herbrand_model rho t) w) in H6.
    unfold herbrand_predicate in H6.
    pose proof (uniform_atomic_back _ _ _ _ _ _ H6) as A.
    simpl in A. destruct A as [c [C A]].
    rewrite herbrand_runtime_instantiate in A.
    eapply U_atom; [exact C|]. now rewrite <- E.
  - assert (T : no_logical_vars t /\ no_logical_vars t0).
    { change (match GEq t t0 with
              | GEq a b => no_logical_vars a /\ no_logical_vars b
              | _ => True end).
      rewrite <- H0. split; apply logical_vars_to_zero_no_logical. }
    destruct T as [T T0], H2 as [W W0].
    pose proof (herbrand_eval_ground_matches B t w e rho W T H5) as E.
    pose proof (herbrand_eval_ground_matches B t0 w e rho W0 T0 H5) as E0.
    apply U_eq. rewrite <- E, <- E0, H6. reflexivity.
  - pose proof (f_equal (fun q : goal B =>
      match q in goal C return goal C with
      | GAnd a _ => a | _ => GTrue end) H2) as A.
    pose proof (f_equal (fun q : goal B =>
      match q in goal C return goal C with
      | GAnd _ b => b | _ => GTrue end) H2) as D.
    simpl in A, D. apply U_and; [eapply H|eapply H0]; intuition eauto.
  - pose proof (f_equal (fun q : goal B =>
      match q in goal C return goal C with
      | GOr a _ => a | _ => GTrue end) H2) as A.
    pose proof (f_equal (fun q : goal B =>
      match q in goal C return goal C with
      | GOr _ b => b | _ => GTrue end) H2) as D.
    simpl in A, D. destruct H8; [apply U_or_l; eapply H|
      apply U_or_r; eapply H0]; intuition eauto.
  - pose proof (f_equal (fun q : goal B =>
      match q in goal C return goal (option C) with
      | GExists a => a | _ => GTrue end) H1) as A.
    simpl in A. destruct H7 as [x [X F]].
    eapply U_exists with (t := herbrand_runtime x); [exact X|].
    eapply H; eauto.
    + intros [b|]; simpl; auto using herbrand_runtime_no_logical.
    + intros [b|]; simpl; auto.
    + apply valuation_in_extend; assumption.
    + destruct H6 as [E V]. split; simpl; auto.
      intros [b|]; simpl; auto.
  - pose proof (f_equal (fun q : goal B =>
      match q in goal C return goal (option C) with
      | GForall a => a | _ => GTrue end) H1) as A.
    simpl in A.
    destruct (herbrand_fresh_signature w) as [v [F [N [L [C X]]]]].
    set (sigma := herbrand_canonical_valuation v rho).
    destruct (herbrand_canonical_valuation_properties B w v e rho F H5 H6)
      as [VI VM].
    assert (GW : goal_wf (hw_bound v) (hw_level v) g).
    { eapply (proj1 formulas_wf_mono _ g (hw_bound w) _ (hw_level w));
        [exact (proj1 F)|exact (proj1 (proj2 F))|exact H3]. }
    assert (EW : environment_wf (hw_bound v) (hw_level v) e).
    { intros b. eapply (runtime_wf_mono _ (hw_bound w) _ (hw_level w));
        [exact (proj1 F)|exact (proj1 (proj2 F))|apply H4]. }
    assert (FV : forces_goal herbrand_model v sigma (GForall g)).
    { apply (proj1 (proj1 herbrand_canonical_forcing B (GForall g) w v e
        rho F H6 H3)).
      eapply (proj1 (forcing_persistence herbrand_model)); eauto. }
    set (x := HParam (hw_bound w, S (hw_level w))).
    assert (DX : domain herbrand_model v x) by exact X.
    assert (FG : forces_goal herbrand_model v (extend herbrand_model x sigma) g).
    { apply forces_forall_goal_elim; assumption. }
    assert (U : uniform (hw_bound v) (hw_level v) (hw_context v) (option B)
      (extend_environment (herbrand_runtime x) e) g).
    { eapply (H v (extend_environment (herbrand_runtime x) e)
        (extend herbrand_model x sigma)); try eassumption;
        try apply hw_context_ground.
      - intros [b|]; simpl; auto using herbrand_runtime_no_logical.
      - intros [b|]; simpl; auto.
      - apply valuation_in_extend; assumption.
      - destruct VM as [E V]. split; simpl; auto.
        intros [b|]; simpl; auto. apply (proj2 H6). }
    apply U_forall; try assumption; try apply hw_context_wf.
    now rewrite N, L, C in U.
  - pose proof (f_equal (fun q : goal B =>
      match q in goal C return clause C with
      | GImplies d _ => d | _ => DAtom 0 (Cst 0) end) H2) as A.
    pose proof (f_equal (fun q : goal B =>
      match q in goal C return goal C with
      | GImplies _ a => a | _ => GTrue end) H2) as D.
    simpl in A, D.
    set (cl := {| closure_binders := B; closure_clause := c;
                  closure_env := e |}).
    assert (CW : closure_wf (hw_bound w) (hw_level w) cl).
    { unfold cl, closure_wf; simpl; tauto. }
    destruct (herbrand_extend_ground_world w cl CW A H3)
      as [v [F [N [L C]]]].
    assert (VM : herbrand_valuation_matches v e rho).
    { unfold herbrand_valuation_matches in *. now rewrite N, L. }
    assert (EV : environment_wf (hw_bound v) (hw_level v) e).
    { now rewrite N, L. }
    assert (PV : clause_wf (hw_bound v) (hw_level v) c).
    { rewrite N, L; tauto. }
    assert (GV : goal_wf (hw_bound v) (hw_level v) g).
    { rewrite N, L; tauto. }
    assert (VI : valuation_in herbrand_model v rho).
    { eapply valuation_in_future; eauto. }
    assert (PC : forces_clause herbrand_model v rho c).
    { eapply H; eauto using hw_context_ground.
      apply herbrand_member_available. rewrite C; left; reflexivity. }
    apply U_implies.
    pose proof (H0 v e rho (hw_context_ground v) D H3 GV EV VI VM
      (H8 v F PC)) as R.
    rewrite N, L, C in R. exact R.
  - assert (T : no_logical_vars t).
    { change (match DAtom n t with
              | DAtom _ a => no_logical_vars a | _ => True end).
      rewrite <- H0. apply logical_vars_to_zero_no_logical. }
    pose proof (herbrand_eval_ground_matches B t w e rho H2 T H5) as E.
    change (herbrand_predicate n (eval herbrand_model rho t) w).
    apply (H6 w (herbrand_future_refl w)).
    apply UB_fact. symmetry; exact E.
  - pose proof (f_equal (fun q : clause B =>
      match q in clause C return goal C with
      | DImplies a _ _ => a | _ => GTrue end) H1) as A.
    simpl in A.
    assert (T : no_logical_vars t).
    { change (match DImplies g n t with
              | DImplies _ _ h => no_logical_vars h | _ => True end).
      rewrite <- H1. apply logical_vars_to_zero_no_logical. }
    pose proof (herbrand_eval_ground_matches B t w e rho (proj2 H3) T H6)
      as ET.
    set (sigma := herbrand_canonical_valuation v rho).
    destruct (herbrand_canonical_valuation_properties B w v e rho H8 H5 H6)
      as [VI VM].
    assert (GW : goal_wf (hw_bound v) (hw_level v) g).
    { eapply (proj1 formulas_wf_mono _ g (hw_bound w) _ (hw_level w));
        [exact (proj1 H8)|exact (proj1 (proj2 H8))|exact (proj1 H3)]. }
    assert (EW : environment_wf (hw_bound v) (hw_level v) e).
    { intros b. eapply (runtime_wf_mono _ (hw_bound w) _ (hw_level w));
        [exact (proj1 H8)|exact (proj1 (proj2 H8))|apply H4]. }
    assert (FG : forces_goal herbrand_model v sigma g).
    { apply (proj1 (proj1 herbrand_canonical_forcing B g w v e rho H8 H6
        (proj1 H3))); exact H9. }
    pose proof (H v e sigma (hw_context_ground v) A H2 GW EW VI VM FG) as U.
    change (herbrand_predicate n (eval herbrand_model rho t) v).
    apply (H7 v H8 n (eval herbrand_model rho t)).
    apply UB_rule; [symmetry; exact ET|exact U].
  - pose proof (f_equal (fun q : clause B =>
      match q in clause C return clause (option C) with
      | DForall d => d | _ => DAtom 0 (Cst 0) end) H1) as A.
    simpl in A.
    set (sigma := herbrand_canonical_valuation v rho).
    destruct (herbrand_canonical_valuation_properties B w v e rho H8 H5 H6)
      as [VI VM].
    assert (CW : clause_wf (hw_bound v) (hw_level v) c).
    { eapply (proj2 formulas_wf_mono _ c (hw_bound w) _ (hw_level w));
        [exact (proj1 H8)|exact (proj1 (proj2 H8))|exact H3]. }
    assert (EW : environment_wf (hw_bound v) (hw_level v) e).
    { intros b. eapply (runtime_wf_mono _ (hw_bound w) _ (hw_level w));
        [exact (proj1 H8)|exact (proj1 (proj2 H8))|apply H4]. }
    assert (AV : herbrand_available v
      (extend_environment (herbrand_runtime x) e) c).
    { intros u F p t Back. apply (H7 u (herbrand_future_trans w v u H8 F) p t).
      eapply UB_forall with (witness := herbrand_runtime x).
      - eapply herbrand_domain_future; eauto.
      - exact Back. }
    assert (FC : forces_clause herbrand_model v
      (extend herbrand_model x sigma) c).
    { eapply (H v (extend_environment (herbrand_runtime x) e)
        (extend herbrand_model x sigma)); try eassumption;
        try apply hw_context_ground.
      - intros [b|]; simpl; auto using herbrand_runtime_no_logical.
      - intros [b|]; simpl; auto.
      - apply valuation_in_extend; assumption.
      - destruct VM as [E V]. split; simpl; auto.
        intros [b|]; simpl; auto. apply (proj2 H6). }
    assert (FA : clause_free_agrees herbrand_model
      (extend herbrand_model x rho) (extend herbrand_model x sigma) c).
    { apply (proj2 (formula_free_agrees_extend herbrand_model)).
      exact (proj2 herbrand_canonical_formulas_agree B (DForall c) B
        w v e rho H8 H6 H3). }
    assert (BA : forall b, In b (clause_binder_support c) ->
      bound_value herbrand_model (extend herbrand_model x rho) b =
      bound_value herbrand_model (extend herbrand_model x sigma) b).
    { intros [b|] _; reflexivity. }
    exact (proj2 (proj2 (binder_support_semantics herbrand_model)
      (option B) c v (extend herbrand_model x rho)
      (extend herbrand_model x sigma) FA BA) FC).
  - pose proof (f_equal (fun q : clause B =>
      match q in clause C return clause C with
      | DAnd a _ => a | _ => DAtom 0 (Cst 0) end) H2) as A.
    pose proof (f_equal (fun q : clause B =>
      match q in clause C return clause C with
      | DAnd _ b => b | _ => DAtom 0 (Cst 0) end) H2) as D.
    simpl in A, D. split; [eapply H|eapply H0]; try eassumption;
      try tauto; intros v F p t Back; eapply H8; eauto using uniform_back.
Qed.
