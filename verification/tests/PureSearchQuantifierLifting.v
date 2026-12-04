From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination
  Pure.PureFormulas Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness Pure.Search.PureSearchProgress
  Pure.Search.PureSearchFairness Pure.Uniform.PureUniform
  Pure.Search.PureSearchPreparation.

Require Import tests.PureSearchUnboundedLifting.

(** * Отдельные шаги lifting для кванторов без ограничения высоты *)

(** Экзистенциальный свидетель присваивается свежей логической переменной.
    Старые образы и модель хранилища сохраняются; перенос окружения
    поточечен, поэтому равенство функций не используется. *)
Lemma lifting_exists : forall B (a : goal (option B)),
    lifting_property a -> lifting_property (GExists a).
Proof.
  intros B a IH d env level s rho tr W M SC U Ex.
  pose proof (uniform_exists_observation _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct Obs as [w [Witness Body]].
  set (q := fun x => if variable_eq_dec x (next_id s, level) then w else rho x).
  assert (Same : same_below (next_id s) rho q).
  { intros x X. unfold q. destruct (variable_eq_dec x (next_id s, level));
      [subst; simpl in X; lia|reflexivity]. }
  assert (QW : q (next_id s, level) = w).
  { unfold q. destruct (variable_eq_dec (next_id s, level)
      (next_id s, level)); congruence. }
  assert (QS : scoped_instance q).
  { intros x. unfold q. destruct (variable_eq_dec x (next_id s, level));
      [subst x; exact (proj2 Witness)|apply SC]. }
  assert (QM : store_model q (store s)).
  { eapply store_model_transport; [exact (proj1 (proj1 W))|exact Same|exact M]. }
  destruct W as [SW [DW [EW AW]]].
  assert (BQ : uniform (next_id s) level (solution_context q d) (option B)
      (solution_environment q (extend_environment
        (fst (fresh level s)) env)) (solution_goal q a)).
  { rewrite <- (proj1 solution_formulas_same_below _ a (next_id s) level
      rho q AW Same).
    eapply (proj1 lifting_uniform_pointwise_mutual); [exact Body| |].
    - eapply solution_context_same_below; eauto.
    - intros [x|]; simpl.
      + eapply subst_logical_same_below; [exact (proj1 (EW x))|exact Same].
      + symmetry. exact QW. }
  assert (WExists : leaf_wf d env level (GExists a) s).
  { unfold leaf_wf; simpl; auto. }
  clear QW.
  inversion Ex; subst.
  match goal with
  | H : step (Leaf d env level (GExists a) s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H (Step_exists B d env level a s))
        as [L C]; subst
  end.
  destruct (IH d (extend_environment (fst (fresh level s)) env) level
    (snd (fresh level s)) q rest) as [out [In Rep]].
  - now apply exists_leaf_wf.
  - exact QM.
  - exact QS.
  - simpl. eapply (proj1 lifting_uniform_bound_mutual); [exact BQ|lia].
  - exact H1.
  - exists out; split; [now constructor|].
    eapply (represents_below_same_trans (next_id s) (S (next_id s)));
      [lia|exact Same|exact Rep].
Qed.

(** Eigen-переменная всеобщной цели одинакова в выводе и в шаге поиска;
    остаточное представление ограничивается исходной границей. *)
Lemma lifting_forall : forall B (a : goal (option B)),
    lifting_property a -> lifting_property (GForall a).
Proof.
  intros B a IH d env level s rho tr W M SC U Ex.
  pose proof (uniform_forall_observation _ _ _ _ _ _ U) as Body.
  simpl in Body.
  inversion Ex; subst.
  match goal with
  | H : step (Leaf d env level (GForall a) s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H (Step_forall B d env level a s))
        as [E C]; subst
  end.
  destruct (IH d (extend_environment (EVar (next_id s, S level)) env)
    (S level) {| store := store s; next_id := S (next_id s) |} rho rest)
    as [out [In Rep]].
  - now apply forall_leaf_wf.
  - exact M.
  - exact SC.
  - simpl. eapply (proj1 lifting_uniform_pointwise_mutual); [exact Body| |].
    + split; intros c I; exists c; split; [exact I| |exact I|];
        destruct c as [C c e]; constructor; reflexivity.
    + intros [x|]; reflexivity.
  - exact H1.
  - exists out; split; [now constructor|].
    destruct Rep as [q [Q [Model R]]].
    simpl in R.
    exists q; repeat split; try assumption.
    intros x u Bound N. apply R; [|exact N].
    lia.
Qed.
