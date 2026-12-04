From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Substitution.SubstitutionProjection.
Require Import Terms Kripke Substitution.SubstitutionSemantics Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSemantics.

(** * Оценки хранилища и лексические контексты

    Как изменить оценку, сохранив реализацию хранилища? Раскрытие
    лексического окружения не меняет значений свободных имён.
    При изменении значения eigen-переменной, напротив, нужно заново
    согласовать значения логических имён со связями хранилища;
    здесь для этого используется его нормальная подстановка. *)
Section StoreContextSemantics.
  Context (M : kripke_model).
  Local Notation realizes := (SubstitutionSemantics.realizes M).
  Local Notation normal_realizes := (SubstitutionSemantics.normal_realizes M).
  Local Notation update_eigen := (Kripke.update_eigen M).
  Local Notation update_eigen_at := (Kripke.update_eigen_at M).
  Local Notation update_eigen_admissible :=
    (Kripke.update_eigen_admissible M).
  Local Notation scoped_eigen_update := (Kripke.scoped_eigen_update M).
  Local Notation environment_valuation := (Kripke.environment_valuation M).
  Local Notation closure_valuation := (PureSemanticsContext.closure_valuation M).
  Local Notation forces_closure := (PureSemanticsContext.forces_closure M).
  Local Notation forces_context := (PureSemanticsContext.forces_context M).
  Local Notation forces_context_future := (PureSemanticsContext.forces_context_future M).
  Local Notation formula_free_agrees_components :=
    (PureSemanticsSupport.formula_free_agrees_components M).
  Local Notation term_support_agrees := (PureSemanticsSupport.term_support_agrees M).
  Local Notation erase_bounds := (runtime_valuation M).
  Local Notation forces_context_components :=
    (PureSemanticsContext.forces_context_components M).

  (** ** Реализация хранилища и наблюдаемые имена *)

  (** Лексическая оценка сохраняет реализацию хранилища. *)
  Lemma realizes_environment_valuation : forall B rho (env : environment B) s,
      realizes (environment_valuation rho env) s <-> realizes rho s.
  Proof.
    intros B rho env s; split; intros R x t L;
      specialize (R x t L); simpl in *;
      rewrite (eval_runtime_logical_agrees M _ _
        (environment_valuation rho env) rho t
        (fun _ => eq_refl) (fun _ => eq_refl)) in *; exact R.
  Qed.

  (** Реализация переносится между оценками, согласными на списке логических
      имён хранилища и на всех eigen-переменных. *)
  Lemma supported_store_realizes : forall B (rho sigma : valuation M B)
      s observed,
      List.incl (store_logical_support s) observed ->
      (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
      (forall z, eigen_value M rho z = eigen_value M sigma z) ->
      realizes sigma s -> realizes rho s.
  Proof.
    intros B rho sigma s observed S L E R x t Lookup.
    assert (Key : In x (StoreImpl.keys s)).
    { apply StoreImpl.keys_spec; eauto. }
    assert (X : In x observed).
    { apply S; unfold store_logical_support; apply in_or_app; auto. }
    assert (T : List.incl (term_logical_support t) observed).
    { intros y Y; apply S; unfold store_logical_support; apply in_or_app; right.
      apply in_flat_map; exists x; split; [exact Key|]. now rewrite Lookup. }
    assert (Eval : eval_runtime M rho t = eval_runtime M sigma t).
    { unfold eval_runtime; apply eval_free_agrees; [|intros []].
      eapply term_support_agrees; simpl; eauto. }
    rewrite (L x X), (R x t Lookup); symmetry; exact Eval.
  Qed.

  (** ** Поднятие оценки и устойчивость нижних уровней *)

  (** Сначала меняется значение eigen-переменной, затем значения
      логических имён вычисляются по нормальной подстановке хранилища
      уже в обновлённой оценке. Само хранилище не меняется. *)
  Definition lifted_valuation {B} (rho : valuation M B) s
      (N : store_normalizes s) z a : valuation M B :=
    substituted_valuation M (update_eigen rho z a) (normal_substitution s N).

  (** Поднятая оценка реализует нормализуемое хранилище. *)
  Lemma lifted_valuation_realizes : forall B (rho : valuation M B) s
      (N : store_normalizes s) z a,
      realizes (lifted_valuation rho s N z a) s.
  Proof.
    intros B rho s N z a x t L.
    pose proof (normal_substitution_is_model s N x t L) as E.
    unfold lifted_valuation; simpl.
    rewrite <- eval_runtime_instance, E; reflexivity.
  Qed.

  (** Поднятая оценка допустима в будущем при допустимом новом значении. *)
  Lemma lifted_valuation_in : forall B w v (rho : valuation M B) s
      (N : store_normalizes s) z a,
      future M w v -> valuation_in M w rho -> domain M v a ->
      valuation_in M v (lifted_valuation rho s N z a).
  Proof.
    intros B w v rho s N z a F V D.
    pose proof (update_eigen_admissible B w v rho z a F V D) as U.
    destruct U as [L [E T]].
    repeat split; simpl; auto.
    intro x; apply eval_runtime_in_domain; repeat split; assumption.
  Qed.

  (** Поднятие сохраняет значения логических переменных нижнего уровня. *)
  Lemma lifted_valuation_low : forall B (rho : valuation M B) s
      (N : store_normalizes s) k z a,
      realizes rho s -> scoped_store s -> k < snd z ->
      forall x, snd x <= k ->
      logical_value M (lifted_valuation rho s N z a) x =
      logical_value M rho x.
  Proof.
    intros B rho s N k z a R S K x X.
    unfold lifted_valuation; simpl.
    rewrite (scoped_eigen_update B rho (normal_substitution s N x) k z a).
    - symmetry; change (eval_runtime M rho (LVar x) =
        eval_runtime M rho (normal_substitution s N x)).
      eapply normal_realizes; [apply normal_substitution_correct|exact R].
    - eapply normal_preserves_scope; [apply normal_substitution_correct|exact S|].
      simpl; exact X.
    - exact K.
  Qed.

  (** Поднятие сохраняет значения runtime-термов нижнего уровня. *)
  Lemma lifted_runtime_low : forall B (rho : valuation M B) s
      (N : store_normalizes s) k z a t,
      realizes rho s -> scoped_store s -> k < snd z -> scoped_term k t ->
      eval_runtime M (lifted_valuation rho s N z a) t = eval_runtime M rho t.
  Proof.
    intros B rho s N k z a t; induction t as [x|x|x|c|p IH q IH'];
      intros R S K T; simpl in *; try reflexivity.
    - eapply lifted_valuation_low; eauto.
    - change ((if variable_eq_dec x z then a else eigen_value M rho x) =
        eigen_value M rho x).
      destruct (variable_eq_dec x z); [subst; lia|reflexivity].
    - destruct T.
      change (pair M (eval_runtime M (lifted_valuation rho s N z a) p)
        (eval_runtime M (lifted_valuation rho s N z a) q) =
        pair M (eval_runtime M rho p) (eval_runtime M rho q)).
      now rewrite IH, IH' by assumption.
  Qed.

  (** ** Перенос согласия на формулы и контекст *)

  (** Корректное окружение остаётся согласованным после поднятия. *)
  Lemma lifted_environment_agrees : forall B (rho : valuation M B)
      (env : environment B) s (N : store_normalizes s) n k z a,
      realizes rho s -> scoped_store s -> k < snd z ->
      environment_wf n k env -> environment_agrees M rho env ->
      environment_agrees M (lifted_valuation rho s N z a) env.
  Proof.
    intros B rho env s N n k z a R S K W E x.
    simpl; rewrite (lifted_runtime_low B rho s N k z a (env x));
      auto; exact (proj2 (W x)).
  Qed.

  (** Поднятие сохраняет свободные компоненты корректного терма. *)
  Lemma lifted_term_agrees : forall B C (t : term B) (rho : valuation M C)
      s (N : store_normalizes s) n k z a,
      realizes rho s -> scoped_store s -> k < snd z ->
      formula_term_wf n k t ->
      term_free_agrees M rho (lifted_valuation rho s N z a) t.
  Proof.
    intros B C t; induction t as [x|x|x|c|p IH q IH'];
      intros rho s N n k z a R S K T; simpl in *; try exact I.
    - symmetry; eapply lifted_valuation_low; eauto; tauto.
    - destruct T as [_ T].
      destruct (variable_eq_dec x z); [subst; lia|reflexivity].
    - destruct T; split; eauto.
  Qed.

  (** Согласие при поднятии распространяется на цели и программные формулы. *)
  Lemma lifted_formula_agrees :
    (forall B (g : goal B) C (rho : valuation M C) s
       (N : store_normalizes s) n k z a,
       realizes rho s -> scoped_store s -> k < snd z -> goal_wf n k g ->
       goal_free_agrees M rho (lifted_valuation rho s N z a) g) /\
    (forall B (d : clause B) C (rho : valuation M C) s
       (N : store_normalizes s) n k z a,
       realizes rho s -> scoped_store s -> k < snd z -> clause_wf n k d ->
       clause_free_agrees M rho (lifted_valuation rho s N z a) d).
  Proof.
    apply formula_mutual_ind; simpl; intros;
      intuition eauto using lifted_term_agrees.
  Qed.

  (** Истинность корректного контекста сохраняется при поднятии в будущем. *)
  Lemma lifted_context : forall w v (rho : valuation M Empty_set) d s
      (N : store_normalizes s) n k z a,
      future M w v -> realizes rho s -> scoped_store s -> k < snd z ->
      context_wf n k d -> forces_context w rho d ->
      forces_context v (lifted_valuation rho s N z a) d.
  Proof.
    intros w v rho d s N n k z a F R S K W C.
    pose proof (forces_context_future w v rho d F C) as CV.
    induction W as [|c d [Env Prog] W IH]; inversion CV; subst; constructor.
    - unfold forces_closure in *.
      assert (A : clause_free_agrees M (closure_valuation rho c)
        (closure_valuation (lifted_valuation rho s N z a) c)
        (closure_clause c)).
      { eapply (proj2 formula_free_agrees_components) with
          (rho := closure_valuation rho c)
          (sigma := lifted_valuation (closure_valuation rho c) s N z a);
          try solve [intro; reflexivity];
          try solve [intro; simpl; apply eval_runtime_logical_agrees;
            reflexivity].
        eapply (proj2 lifted_formula_agrees) with (n := n) (k := k);
          eauto. }
      assert (Bnd : forall x, bound_value M (closure_valuation rho c) x =
        bound_value M (closure_valuation (lifted_valuation rho s N z a) c) x).
      { intro x; simpl; symmetry; apply lifted_runtime_low with (k := k);
          auto; exact (proj2 (Env x)). }
      apply (proj1 (proj2 (free_support_semantics M) _ (closure_clause c) v
        (closure_valuation rho c)
        (closure_valuation (lifted_valuation rho s N z a) c) A Bnd));
        assumption.
    - apply IH; [inversion C; assumption|assumption].
  Qed.
  (** ** Обобщение по свежей eigen-переменной *)

  (** Типизированное обобщение по свежей eigen-переменной использует поднятую
      оценку, сохраняющую хранилище и контекст во всех будущих мирах. *)
  Theorem scoped_fresh_eigen_generalization_typed :
    forall B w (rho : valuation M B) d (g : goal (option B))
      out (N : store_normalizes out) n k,
      valuation_in M w rho -> realizes rho out -> scoped_store out ->
      context_wf n k d -> goal_wf n k g ->
      forces_context w (erase_bounds rho) d ->
      (forall v (r : valuation M B), valuation_in M v r ->
        realizes r out -> forces_context v (erase_bounds r) d ->
        forces_goal M v (extend M (eigen_value M r (n, S k)) r) g) ->
      forces_goal M w rho (GForall g).
  Proof.
    intros B w rho d g out N n k V R SS CW GW C IH v a F D.
    set (r := lifted_valuation rho out N (n, S k) a).
    assert (RV : valuation_in M v r).
    { unfold r; eapply lifted_valuation_in; eauto. }
    assert (RR : realizes r out) by (unfold r; apply lifted_valuation_realizes).
    assert (RC : forces_context v (erase_bounds r) d).
    { eapply forces_context_components with
        (rho := lifted_valuation (erase_bounds rho) out N (n, S k) a).
      - intro x; simpl; apply eval_runtime_logical_agrees; reflexivity.
      - intro x; reflexivity.
      - eapply lifted_context with (n := n) (k := k); eauto; simpl; try lia. }
    specialize (IH v r RV RR RC).
    assert (EV : eigen_value M r (n, S k) = a).
    { unfold r, lifted_valuation, substituted_valuation; simpl.
      apply update_eigen_at. }
    rewrite EV in IH.
    assert (A : goal_free_agrees M (extend M a rho) (extend M a r) g).
    { apply (proj1 (formula_free_agrees_extend M)); unfold r.
      eapply (proj1 lifted_formula_agrees) with (n := n) (k := k);
        eauto; simpl; lia. }
    assert (Bnd : forall x, bound_value M (extend M a rho) x =
      bound_value M (extend M a r) x).
    { intros [x|]; reflexivity. }
    apply (proj2 (proj1 (free_support_semantics M) _ g v
      (extend M a rho) (extend M a r) A Bnd)); exact IH.
  Qed.

  (** Обобщение для оценки без внешних связанных имён. *)
  Theorem scoped_fresh_eigen_generalization :
    forall w (rho : valuation M Empty_set) d (g : goal (option Empty_set))
      out (N : store_normalizes out) n k,
      valuation_in M w rho -> realizes rho out -> scoped_store out ->
      context_wf n k d -> goal_wf n k g -> forces_context w rho d ->
      (forall v (r : valuation M Empty_set), valuation_in M v r ->
        realizes r out -> forces_context v r d ->
        forces_goal M v (extend M (eigen_value M r (n, S k)) r) g) ->
      forces_goal M w rho (GForall g).
  Proof.
    intros w rho d g out N n k V R SS CW GW C IH v a F D.
    set (r := lifted_valuation rho out N (n, S k) a).
    assert (RV : valuation_in M v r).
    { unfold r; eapply lifted_valuation_in; eauto. }
    assert (RR : realizes r out) by (unfold r; apply lifted_valuation_realizes).
    assert (RC : forces_context v r d).
    { unfold r; eapply lifted_context with (n := n) (k := k); eauto; simpl; lia. }
    specialize (IH v r RV RR RC).
    assert (EV : eigen_value M r (n, S k) = a).
    { unfold r, lifted_valuation, substituted_valuation; simpl.
      apply update_eigen_at. }
    rewrite EV in IH.
    assert (A : goal_free_agrees M (extend M a rho) (extend M a r) g).
    { apply (proj1 (formula_free_agrees_extend M)); unfold r.
      eapply (proj1 lifted_formula_agrees) with (n := n) (k := k);
        eauto; simpl; lia. }
    assert (Bnd : forall x, bound_value M (extend M a rho) x =
      bound_value M (extend M a r) x).
    { intros [x|]; [destruct x|reflexivity]. }
    apply (proj2 (proj1 (free_support_semantics M) _ g v
      (extend M a rho) (extend M a r) A Bnd)); exact IH.
  Qed.

  (** Простое обновление сохраняет реализацию, если все ключи ниже параметра. *)
  Lemma realizes_eigen_update_below : forall B (rho : valuation M B) s k z a,
      realizes rho s -> scoped_store s -> k < snd z ->
      (forall x t, StoreImpl.lookup x s = Some t -> snd x <= k) ->
      realizes (update_eigen rho z a) s.
  Proof.
    intros B rho s k z a R S K Low x t L; simpl.
    rewrite (scoped_eigen_update B rho t (snd x) z a (S x t L)) by
      (specialize (Low x t L); lia).
    now apply R.
  Qed.

  (** Абстрактное обобщение предполагает устойчивость реализации, контекста
      и свободных переменных тела при обновлении eigen-переменной. *)
  Lemma fresh_eigen_generalization : forall B w (rho : valuation M B)
      d g out z,
      valuation_in M w rho ->
      realizes rho out -> forces_context w
        {| logical_value := logical_value M rho;
           eigen_value := eigen_value M rho;
           bound_value := fun x : Empty_set => match x with end |} d ->
      (forall v a, future M w v -> domain M v a ->
        realizes (update_eigen rho z a) out) ->
      (forall a, goal_free_agrees M rho (update_eigen rho z a) g) ->
      (forall v a, future M w v -> domain M v a ->
        forces_context v
          {| logical_value := logical_value M (update_eigen rho z a);
             eigen_value := eigen_value M (update_eigen rho z a);
             bound_value := fun x : Empty_set => match x with end |} d) ->
      (forall v (r : valuation M B), valuation_in M v r ->
        realizes r out ->
        forces_context v
          {| logical_value := logical_value M r;
             eigen_value := eigen_value M r;
             bound_value := fun x : Empty_set => match x with end |} d ->
        forces_goal M v (extend M (eigen_value M r z) r) g) ->
      forces_goal M w rho (GForall g).
  Proof.
    intros B w rho d g out z V R C Stable Fresh Context IH v a F D.
    specialize (IH v (update_eigen rho z a)
      (update_eigen_admissible B w v rho z a F V D)
      (Stable v a F D) (Context v a F D)).
    rewrite update_eigen_at in IH.
    assert (A : goal_free_agrees M (extend M a rho)
      (extend M a (update_eigen rho z a)) g).
    { apply (proj1 (formula_free_agrees_extend M)); apply Fresh. }
    assert (Bnd : forall x, bound_value M (extend M a rho) x =
      bound_value M (extend M a (update_eigen rho z a)) x).
    { intros [x|]; reflexivity. }
    apply (proj2 (proj1 (free_support_semantics M) _ g v
      (extend M a rho) (extend M a (update_eigen rho z a)) A Bnd)); exact IH.
  Qed.
End StoreContextSemantics.
