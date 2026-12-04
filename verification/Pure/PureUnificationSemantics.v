From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Substitution.SubstitutionSemantics Pure.PureFormulas Pure.PureSemantics
  Unification.Unification
  Unification.UnificationSoundness.

(** * Семантическая корректность унификации

    Успешная унификация переносит синтаксические уравнения в произвольную
    модель, не предполагая свободы её носителя или завершимости унификатора. *)
Section UnificationSemantics.
  Context (M : kripke_model).
  Local Notation realizes := (SubstitutionSemantics.realizes M).
  Local Notation normalized_valuation_agrees :=
    (SubstitutionSemantics.normalized_valuation_agrees M).

  (** Оценка, реализующая нормализуемое выходное хранилище успешной
      унификации, реализует входное и выполняет все исходные уравнения.
      Нормальная подстановка является моделью хранилища; её синтаксическую
      корректность переносим в произвольную модель вычислением термов. *)
  Theorem unify_realizes : forall B (rho : valuation M B) work s out,
      unify work s (Some out) -> store_normalizes (store out) ->
      realizes rho (store out) ->
      realizes rho (store s) /\
      Forall (fun ab => eval_runtime M rho (fst ab) =
                        eval_runtime M rho (snd ab)) work.
  Proof.
    intros B rho work s out U N R.
    set (sigma := normal_substitution (store out) N).
    assert (SM : store_model sigma (store out)).
    { apply normal_substitution_is_model. }
    destruct (unify_model_sound work s out sigma U SM) as [Old Eq].
    assert (A : forall t, eval_runtime M rho (subst_logical sigma t) =
                          eval_runtime M rho t).
    { intro t; rewrite eval_runtime_instance.
      apply eval_runtime_logical_agrees; [|reflexivity].
      intros x; apply normalized_valuation_agrees; exact R. }
    split.
    - intros x t L. specialize (Old x t L).
      pose proof (f_equal (eval_runtime M rho) Old) as E.
      rewrite A in E.
      change (logical_value M (substituted_valuation M rho sigma) x =
        eval_runtime M rho t) in E.
      unfold sigma in E.
      rewrite (normalized_valuation_agrees B rho (store out) N R x) in E.
      exact E.
    - eapply Forall_impl; [|exact Eq].
      intros [a b] H; simpl in *.
      pose proof (f_equal (eval_runtime M rho) H) as E.
      now repeat rewrite A in E.
  Qed.

  (** Унификация экземпляров доказывает равенство при согласованном окружении. *)
  Lemma equality_answer_sound : forall B w (rho : valuation M B)
      (env : environment B) a b s out,
      environment_agrees M rho env ->
      unify [(apply_bound_env env a, apply_bound_env env b)] s (Some out) ->
      store_normalizes (store out) -> realizes rho (store out) ->
      realizes rho (store s) /\ forces_goal M w rho (GEq a b).
  Proof.
    intros B w rho env a b s out E U N R.
    destruct (unify_realizes B rho _ _ _ U N R) as [Old Eq].
    inversion Eq as [|ab rest Head Tail]; subst; simpl in Head.
    split; [exact Old|]. simpl.
    now rewrite (instantiate_semantics M B a env rho E),
      (instantiate_semantics M B b env rho E).
  Qed.

  (** Унификация головы факта с целью переносит истинность предиката. *)
  Lemma backchain_fact_answer_sound : forall B w (rho : valuation M B)
      (env : environment B) p head target s out,
      environment_agrees M rho env ->
      unify [(apply_bound_env env head, target)] s (Some out) ->
      store_normalizes (store out) -> realizes rho (store out) ->
      forces_clause M w rho (DAtom p head) ->
      realizes rho (store s) /\ predicate M p (eval_runtime M rho target) w.
  Proof.
    intros B w rho env p head target s out E U N R Fact.
    destruct (unify_realizes B rho _ _ _ U N R) as [Old Eq].
    inversion Eq as [|ab rest Head Tail]; subst; simpl in Head.
    split; [exact Old|]. simpl in Fact.
    rewrite (instantiate_semantics M B head env rho E) in Fact.
    now rewrite <- Head.
  Qed.
End UnificationSemantics.
