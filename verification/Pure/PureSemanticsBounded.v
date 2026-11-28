From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemanticsContext.

(** * Согласие оценок ниже границы идентификаторов

    Фиксируем произвольную модель Крипке. Корректность цели, программной
    формулы и окружений ограничивает логические имена, от которых зависит
    их интерпретация. Достаточно согласия оценок на логических именах ниже
    границы, но значения всех eigen-переменных сравниваются без ограничения.
    Для связанных имён нужны равные значения: в окружении они получаются
    оценкой соответствующих runtime-термов.

    Эти результаты переносят истинность, а не равенство оценок целиком.
    Они используются для исходной секвенции на старой границе, даже если
    поиск позднее выделил новые имена. Согласие на support — списках
    встречающихся имён — даёт семантическое обоснование такого переноса. *)

Section BoundedAgreement.
  Context (M : kripke_model).

  (** Корректный терм обращается лишь к логическим именам ниже границы
      и eigen-именам не выше текущего уровня. *)
  Local Lemma bounded_term_free_agrees_low : forall B (t : term B) C
      (rho sigma : valuation M C) n level,
      formula_term_wf n level t ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, snd x <= level ->
        eigen_value M rho x = eigen_value M sigma x) ->
      term_free_agrees M rho sigma t.
  Proof.
    intros B t; induction t; simpl; intros; try exact I.
    - apply H0; tauto.
    - apply H1; tauto.
    - destruct H; split; eauto.
  Qed.

  (** В частности достаточно согласия на всех eigen-именах. *)
  Lemma bounded_term_free_agrees : forall B (t : term B) C
      (rho sigma : valuation M C) n level,
      formula_term_wf n level t ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      term_free_agrees M rho sigma t.
  Proof. intros; eapply bounded_term_free_agrees_low; eauto. Qed.

  (** То же ограничение одновременно для целей и программных формул. *)
  Local Lemma bounded_formula_free_agrees_low :
    (forall B (g : goal B) C (rho sigma : valuation M C) n level,
      goal_wf n level g ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, snd x <= level ->
        eigen_value M rho x = eigen_value M sigma x) ->
      goal_free_agrees M rho sigma g) /\
    (forall B (d : clause B) C (rho sigma : valuation M C) n level,
      clause_wf n level d ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, snd x <= level ->
        eigen_value M rho x = eigen_value M sigma x) ->
      clause_free_agrees M rho sigma d).
  Proof.
    apply formula_mutual_ind; simpl; intros;
      intuition eauto using bounded_term_free_agrees_low.
  Qed.

  (** Согласие на всех eigen-именах также даёт согласие на формулах. *)
  Lemma bounded_formula_free_agrees :
    (forall B (g : goal B) C (rho sigma : valuation M C) n level,
      goal_wf n level g ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      goal_free_agrees M rho sigma g) /\
    (forall B (d : clause B) C (rho sigma : valuation M C) n level,
      clause_wf n level d ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      clause_free_agrees M rho sigma d).
  Proof.
    split; intros.
    - eapply (proj1 bounded_formula_free_agrees_low); eauto.
    - eapply (proj2 bounded_formula_free_agrees_low); eauto.
  Qed.

  (** При согласии связанных значений корректные цель и программная формула
      имеют одинаковую истинность для произвольных оценок. Сначала ограничение
      имён даёт согласие на свободных переменных, затем применяется теорема
      о зависимости истинности от support. *)
  Theorem bounded_formula_semantics :
    (forall B (g : goal B) w (rho sigma : valuation M B) n level,
      goal_wf n level g ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      (forall b, bound_value M rho b = bound_value M sigma b) ->
      (forces_goal M w rho g <-> forces_goal M w sigma g)) /\
    (forall B (d : clause B) w (rho sigma : valuation M B) n level,
      clause_wf n level d ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      (forall b, bound_value M rho b = bound_value M sigma b) ->
      (forces_clause M w rho d <-> forces_clause M w sigma d)).
  Proof.
    split; intros; [apply (proj1 (free_support_semantics M)) |
      apply (proj2 (free_support_semantics M))]; auto.
    - eapply (proj1 bounded_formula_free_agrees); eauto.
    - eapply (proj2 bounded_formula_free_agrees); eauto.
  Qed.

  (** Корректное окружение вычисляет одинаковые значения связанных имён. *)
  Lemma bounded_environment_values : forall B (env : environment B)
      (rho sigma : valuation M Empty_set) n level,
      environment_wf n level env ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      forall b, eval_runtime M rho (env b) = eval_runtime M sigma (env b).
  Proof.
    intros B env rho sigma n level W L E b.
    apply (bounded_runtime_eval M) with (n := n); auto.
    exact (proj1 (W b)).
  Qed.

  (** Истинность корректной цели в корректном окружении не зависит от
      логических имён вне границы. *)
  Theorem bounded_goal_semantics : forall B (g : goal B) env w
      (rho sigma : valuation M Empty_set) n level,
      goal_wf n level g -> environment_wf n level env ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      (forces_goal M w (environment_valuation M rho env) g <->
       forces_goal M w (environment_valuation M sigma env) g).
  Proof.
    intros B g env w rho sigma n level G W L E.
    apply (proj1 (free_support_semantics M)).
    - eapply (proj1 bounded_formula_free_agrees); simpl; eauto.
    - simpl; eapply bounded_environment_values; eauto.
  Qed.

  (** Для переноса истинности контекста достаточно согласия на допустимых
      свободных именах и на значениях корректных runtime-термов окружений. *)
  Local Lemma bounded_context_transport : forall d w
      (rho sigma : valuation M Empty_set) n level,
      context_wf n level d ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, snd x <= level ->
        eigen_value M rho x = eigen_value M sigma x) ->
      (forall t, runtime_wf n level t ->
        eval_runtime M rho t = eval_runtime M sigma t) ->
      forces_context M w rho d -> forces_context M w sigma d.
  Proof.
    intros d w rho sigma n level W L E Eval F.
    induction W as [|c d [Env Cl] W IH]; inversion F; subst; constructor.
    - unfold forces_closure in *.
      assert (A : clause_free_agrees M (closure_valuation M rho c)
        (closure_valuation M sigma c) (closure_clause c)).
      { eapply (proj2 bounded_formula_free_agrees_low); simpl; eauto. }
      assert (Bnd : forall x, bound_value M (closure_valuation M rho c) x =
        bound_value M (closure_valuation M sigma c) x).
      { intro x; simpl; apply Eval, Env. }
      apply (proj1 (proj2 (free_support_semantics M) _ _ _ _ _ A Bnd)).
      assumption.
    - now apply IH.
  Qed.

  (** Истинность корректного контекста сохраняется в обе стороны, включая
      вычисление окружений его замыканий. *)
  Theorem bounded_context_semantics : forall d w
      (rho sigma : valuation M Empty_set) n level,
      context_wf n level d ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      (forces_context M w rho d <-> forces_context M w sigma d).
  Proof.
    intros d w rho sigma n level W L E.
    assert (Eval : forall t, runtime_wf n level t ->
        eval_runtime M rho t = eval_runtime M sigma t).
    { intros t [Ids _]. eapply bounded_runtime_eval; eauto. }
    split; eapply bounded_context_transport; try eassumption;
      intros; try symmetry; auto.
  Qed.
End BoundedAgreement.

(** Eigen-переменная следующего уровня получает произвольное значение из
    домена будущего мира. Свежесть обеспечивает уровень, поэтому её ID
    [i] может отличаться от границы [n] старой секвенции. *)
Lemma sequent_valid_forall_at : forall B d (env : environment B) g n level i,
  context_wf n level d ->
  environment_wf n level env ->
  goal_wf n level g ->
  sequent_valid d (extend_environment (EVar (i, S level)) env) g ->
  sequent_valid d env (GForall g).
Proof.
  intros B d env g n level i CW EW GW IH M w rho V C v a F D.
  set (r := update_eigen M rho (i, S level) a).
  assert (RV : valuation_in M v r).
  { unfold r; eapply update_eigen_admissible; eauto. }
  assert (E : forall x, snd x <= level ->
      eigen_value M rho x = eigen_value M r x).
  { intros x X. unfold r; simpl.
    destruct (variable_eq_dec x (i, S level)); [subst; simpl in X; lia|auto]. }
  assert (Eval : forall t, runtime_wf n level t ->
      eval_runtime M rho t = eval_runtime M r t).
  { intros t [_ Scope]. symmetry. unfold r.
    eapply scoped_eigen_update; [exact Scope|simpl; lia]. }
  assert (RC : forces_context M v r d).
  { eapply bounded_context_transport with (rho := rho)
      (n := n) (level := level);
      [exact CW|reflexivity|exact E|exact Eval|].
    eapply forces_context_future; eauto. }
  pose proof (proj1 (environment_cons_goal M B v r env
    (EVar (i, S level)) g) (IH M v r RV RC)) as Body.
  assert (EV : eigen_value M r (i, S level) = a).
  { unfold r; apply update_eigen_at. }
  change (forces_goal M v (extend M (eigen_value M r (i, S level))
    (environment_valuation M r env)) g) in Body.
  rewrite EV in Body.
  refine (proj2 (proj1 (free_support_semantics M) _ g v
    (extend M a (environment_valuation M rho env))
    (extend M a (environment_valuation M r env)) _ _) Body).
  - apply (proj1 (formula_free_agrees_extend M)).
    eapply (proj1 (bounded_formula_free_agrees_low M));
      [exact GW|reflexivity|exact E].
  - intros [x|]; [apply Eval, EW|reflexivity].
Qed.

(** Частный случай: eigen-переменная получает текущий ID счётчика. *)
Lemma sequent_valid_forall : forall B d (env : environment B) g n level,
  context_wf n level d ->
  environment_wf n level env ->
  goal_wf n level g ->
  sequent_valid d (extend_environment (EVar (n, S level)) env) g ->
  sequent_valid d env (GForall g).
Proof. intros B d env g n level. exact (sequent_valid_forall_at
  B d env g n level n). Qed.
