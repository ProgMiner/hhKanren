Require Import Terms Kripke Pure.PureFormulas Pure.PureSemanticsCore
  Rule.RuleGuard.

(** * Семантика охраны

    Переименование при согласованных оценках сохраняет истинность.
    Это позволяет прочитать охрану как импликацию во всех будущих мирах. *)

(** Переименование связанных имён не меняет истинности цели и программной
    формулы при согласованных оценках. Доказательство — взаимная индукция;
    под каждым квантором согласованность восстанавливается для поднятого
    отображения и расширенных оценок. *)
Lemma guard_rename_formulas_semantics (M : kripke_model) :
  (forall B (g : goal B) C (f : B -> C) (rho : valuation M B)
      (sigma : valuation M C),
      binder_renaming_agrees M f rho sigma ->
      forall w, forces_goal M w sigma (rename_binders_goal f g) <->
                forces_goal M w rho g) /\
  (forall B (d : clause B) C (f : B -> C) (rho : valuation M B)
      (sigma : valuation M C),
      binder_renaming_agrees M f rho sigma ->
      forall w, forces_clause M w sigma (rename_binders_clause f d) <->
                forces_clause M w rho d).
Proof.
  apply formula_mutual_ind;
    cbn [rename_binders_goal rename_binders_clause forces_goal forces_clause].
  - intros B p t C f rho sigma AG w.
    rewrite (rename_binders_term_eval M B C f t rho sigma AG); reflexivity.
  - intros B t u C f rho sigma AG w.
    rewrite !(rename_binders_term_eval M B C f _ rho sigma AG); reflexivity.
  - reflexivity.
  - reflexivity.
  - intros B g H g0 H0 C f rho sigma AG w; split.
    + intros [G1 G2]; split.
      * exact (proj1 (H C f rho sigma AG w) G1).
      * exact (proj1 (H0 C f rho sigma AG w) G2).
    + intros [G1 G2]; split.
      * exact (proj2 (H C f rho sigma AG w) G1).
      * exact (proj2 (H0 C f rho sigma AG w) G2).
  - intros B g H g0 H0 C f rho sigma AG w; split.
    + intros [G1|G2]; [left|right].
      * exact (proj1 (H C f rho sigma AG w) G1).
      * exact (proj1 (H0 C f rho sigma AG w) G2).
    + intros [G1|G2]; [left|right].
      * exact (proj2 (H C f rho sigma AG w) G1).
      * exact (proj2 (H0 C f rho sigma AG w) G2).
  - intros B g H C f rho sigma AG w; split.
    + intros [x [Dx G]]; exists x; split; [exact Dx|].
      exact (proj1 (H (option C) (option_map f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        w) G).
    + intros [x [Dx G]]; exists x; split; [exact Dx|].
      exact (proj2 (H (option C) (option_map f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        w) G).
  - intros B g H C f rho sigma AG w; split.
    + intros H' v x R Dx.
      exact (proj1 (H (option C) (option_map f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        v) (H' v x R Dx)).
    + intros H' v x R Dx.
      exact (proj2 (H (option C) (option_map f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        v) (H' v x R Dx)).
  - intros B c H g H0 C f rho sigma AG w; split; intros H' v R D.
    + exact (proj1 (H0 C f rho sigma AG v)
        (H' v R (proj2 (H C f rho sigma AG v) D))).
    + exact (proj2 (H0 C f rho sigma AG v)
        (H' v R (proj1 (H C f rho sigma AG v) D))).
  - intros B p t C f rho sigma AG w.
    rewrite (rename_binders_term_eval M B C f t rho sigma AG); reflexivity.
  - intros B g H p t C f rho sigma AG w.
    rewrite (rename_binders_term_eval M B C f t rho sigma AG); split;
      intros H' v R G.
    + exact (H' v R (proj2 (H C f rho sigma AG v) G)).
    + exact (H' v R (proj1 (H C f rho sigma AG v) G)).
  - intros B d H C f rho sigma AG w; split.
    + intros H' v x R Dx.
      exact (proj1 (H (option C) (option_map f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        v) (H' v x R Dx)).
    + intros H' v x R Dx.
      exact (proj2 (H (option C) (option_map f) (extend M x rho)
        (extend M x sigma) (guard_rename_agree_extend M B C f x rho sigma AG)
        v) (H' v x R Dx)).
  - intros B d H d0 H0 C f rho sigma AG w; split.
    + intros [D1 D2]; split.
      * exact (proj1 (H C f rho sigma AG w) D1).
      * exact (proj1 (H0 C f rho sigma AG w) D2).
    + intros [D1 D2]; split.
      * exact (proj2 (H C f rho sigma AG w) D1).
      * exact (proj2 (H0 C f rho sigma AG w) D2).
Qed.

(** Частный случай для поднятия [Some]: истинность переименованной цели
    при расширенной оценке совпадает с истинностью исходной цели. *)
Lemma guard_rename_goal_some_semantics : forall (M : kripke_model) B
    (a : goal B) (x : individual M) (rho : valuation M B) w,
    forces_goal M w (extend M x rho) (rename_binders_goal Some a) <->
    forces_goal M w rho a.
Proof.
  intros M B a x rho w.
  apply (proj1 (guard_rename_formulas_semantics M) B a (option B) (@Some B)
    rho (extend M x rho)).
  apply binder_renaming_agrees_some.
Qed.

(** Семантика результата совпадает с интуиционистской импликацией из условия
    в исходную программную формулу во всех будущих мирах, для произвольной
    оценки. Индукция по формуле использует устойчивость истинности и рост
    областей в кванторном случае. Это закон охраны, а не теорема о поиске. *)
Theorem pure_guard_semantics : forall (M : kripke_model) B (d : clause B)
    (a : goal B) w (rho : valuation M B),
    forces_clause M w rho (pure_guard a d) <->
    (forall v, future M w v -> forces_goal M v rho a ->
       forces_clause M v rho d).
Proof.
  intros M B d; induction d; intros a w rho; cbn [pure_guard forces_clause].
  - tauto.
  - split.
    + intros H v R A u S G. apply (H u); auto.
      * eapply future_trans; eauto.
      * split; auto. eapply (proj1 (forcing_persistence M)); eauto.
    + intros H v R [A G]. apply (H v R A v); auto using future_refl.
  - (* [DForall]: внутреннее охраняющее условие читается через поднятие
       [Some]; внешний квантор слева инстанцируется миром [u] из цели,
       посылка переносится в [u] монотонностью истинности, а принадлежность
       области — монотонностью растущих доменов. *)
    split.
    + intros H v R A u x S Dx.
      apply (proj1 (IHd (rename_binders_goal Some a) u (extend M x rho))
              (H u x (future_trans M w v u R S) Dx) u (future_refl M u)).
      exact (proj2 (guard_rename_goal_some_semantics M B a x rho u)
              (proj1 (forcing_persistence M) B a v rho u S A)).
    + intros H v x R Dx.
      apply (proj2 (IHd (rename_binders_goal Some a) v (extend M x rho))).
      intros u0 S0 A0.
      apply (H u0 (future_trans M w v u0 R S0)).
      * exact (proj1 (guard_rename_goal_some_semantics M B a x rho u0) A0).
      * exact (future_refl M u0).
      * exact (domain_future M v u0 x S0 Dx).
  - rewrite IHd1, IHd2. split.
    + intros [H K] v R A; split; auto.
    + intros H; split; intros v R A; specialize (H v R A); tauto.
Qed.
