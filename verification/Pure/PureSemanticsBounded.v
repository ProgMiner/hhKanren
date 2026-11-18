From Stdlib Require Import List.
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

  (** Корректный терм обращается лишь к логическим именам ниже границы. *)
  Lemma bounded_term_free_agrees : forall B (t : term B) C
      (rho sigma : valuation M C) n level,
      formula_term_wf n level t ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      term_free_agrees M rho sigma t.
  Proof.
    intros B t; induction t; simpl; intros; try exact I; try apply H1.
    - apply H0; tauto.
    - destruct H; split; eauto.
  Qed.

  (** То же ограничение одновременно для целей и программных формул. *)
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
    apply formula_mutual_ind; simpl; intros;
      intuition eauto using bounded_term_free_agrees.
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

  (** Значение runtime-терма не меняется, если его идентификаторы ограничены
      и оценки согласованы на логических и всех eigen-именах. *)
  Lemma bounded_runtime_eval : forall (t : runtime_term)
      (rho sigma : valuation M Empty_set) n,
      ids_below n t ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      eval_runtime M rho t = eval_runtime M sigma t.
  Proof.
    intros t; induction t as [x|x|b|c|a IHa b IHb];
      intros rho sigma n I L E; simpl in *.
    - apply L, I; simpl; auto.
    - apply E.
    - destruct b.
    - reflexivity.
    - apply ids_below_pair in I as [A B].
      change (pair M (eval_runtime M rho a) (eval_runtime M rho b) =
        pair M (eval_runtime M sigma a) (eval_runtime M sigma b)).
      now rewrite (IHa rho sigma n A L E), (IHb rho sigma n B L E).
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
    apply bounded_runtime_eval with (n := n); auto.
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
    assert (C : forall a b : valuation M Empty_set,
      (forall x, fst x < n -> logical_value M a x = logical_value M b x) ->
      (forall x, eigen_value M a x = eigen_value M b x) ->
      forces_context M w a d -> forces_context M w b d).
    { intros a b La Ea F.
      induction W as [|c d [Env Cl] W IH]; inversion F; subst; constructor.
      - unfold forces_closure in *.
        assert (A : clause_free_agrees M (closure_valuation M a c)
          (closure_valuation M b c) (closure_clause c)).
        { eapply (proj2 bounded_formula_free_agrees); simpl; eauto. }
        assert (Bnd : forall x, bound_value M (closure_valuation M a c) x =
          bound_value M (closure_valuation M b c) x).
        { simpl; eapply bounded_environment_values; eauto. }
        apply (proj1 (proj2 (free_support_semantics M) _ _ _ _ _ A Bnd)).
        assumption.
      - apply IH; assumption. }
    split; apply C; auto; intros; symmetry; auto.
  Qed.
End BoundedAgreement.
