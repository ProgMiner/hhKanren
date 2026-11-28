From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Renaming Streams Substitution.Substitution Substitution.SubstitutionNormal
  Unification.Unification Pure.PureFormulas Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness
  Pure.Uniform.PureUniform Pure.Uniform.PureUniformRenaming
  Pure.Search.PureSearchFairness Pure.Search.PureSearchPreparation.
Require Export Pure.Search.PureSearchRenaming.

Require Import Pure.Search.PureSearchFactorization.
(** Пример показывает, почему переименование eigen-переменной нельзя
    компенсировать остаточной логической подстановкой. Уровень старого ключа
    здесь равен нулю, а различие возникает уже на одном видимом связывании. *)
Lemma search_rigid_model_back_counterexample :
    exists s s' q,
      scoped_instance q /\ store_model q (store s') /\
      search_store_rel (search_rename_var 1 2) (store s) (store s') /\
      ~ (exists q', store_model q' (store s) /\ same_below 1 q q').
Proof.
  set (x := ((0, 0) : variable)).
  set (q := fun y => if variable_eq_dec y x
                     then (EVar (2, 0) : runtime_term) else LVar y).
  exists {| store := StoreImpl.set x (EVar (1, 0)) StoreImpl.empty; next_id := 2 |}.
  exists {| store := StoreImpl.set x (EVar (2, 0)) StoreImpl.empty; next_id := 3 |}.
  exists q. simpl. repeat split.
  - intros y. unfold q. destruct (variable_eq_dec y x) as [->|N]; simpl; lia.
  - intros y t H. destruct (variable_eq_dec y x) as [->|N].
    + rewrite StoreImpl.lookup_set_eq in H. inversion H; subst. unfold q.
      destruct (variable_eq_dec x x); [reflexivity|contradiction].
    + rewrite StoreImpl.lookup_set_neq in H by exact N. rewrite StoreImpl.lookup_empty in H.
      discriminate.
  - intros y. destruct (variable_eq_dec y x) as [->|N].
    + assert (E : search_rename_var 1 2 x = x).
      { apply search_rename_var_old. unfold x; simpl; lia. }
      rewrite E, !StoreImpl.lookup_set_eq. reflexivity.
    + assert (N' : search_rename_var 1 2 y <> x).
      { intro E. apply N. apply (search_rename_var_injective 1 2); [lia|].
        rewrite E, search_rename_var_old; [reflexivity|unfold x; simpl; lia]. }
      rewrite !StoreImpl.lookup_set_neq by assumption. now rewrite !StoreImpl.lookup_empty.
  - intros y t H. destruct (variable_eq_dec y x) as [->|N].
    + exists x. symmetry. apply search_rename_var_old. unfold x; simpl; lia.
    + rewrite StoreImpl.lookup_set_neq in H by exact N. rewrite StoreImpl.lookup_empty in H.
      discriminate.
  - intros [q' [M Same]].
    assert (A : q' x = EVar (1, 0)).
    { exact (M x (EVar (1, 0)) (StoreImpl.lookup_set_eq x (EVar (1, 0)) StoreImpl.empty)). }
    assert (B : q x = q' x) by (apply Same; unfold x; simpl; lia).
    unfold q in B. destruct (variable_eq_dec x x); [|contradiction].
    rewrite A in B. discriminate.
Qed.

(** Одного расширения хранилища недостаточно для сохранения локального
    инварианта: произвольная запись старого ключа в новую eigen-переменную его
    нарушает. Следовательно, необходимо использовать происхождение записи
    из корректного поиска и барьер уровней, а не только монотонность lookup. *)
Lemma search_old_dependencies_not_store_monotone :
    search_old_normal_eigens 1 StoreImpl.empty /\
    ~ search_old_normal_eigens 1
      (StoreImpl.set (0, 0) (EVar (1, 0)) StoreImpl.empty).
Proof.
  split.
  - apply search_old_normal_eigens_free. intros; apply StoreImpl.lookup_empty.
  - intro Old.
    assert (N : normal (StoreImpl.set (0, 0) (EVar (1, 0)) StoreImpl.empty)
      (LVar (0, 0)) (EVar (1, 0))).
    { eapply Normal_eigen.
      eapply Walk_bound; [apply StoreImpl.lookup_set_eq|constructor]. }
    specialize (Old (0, 0) (EVar (1, 0)) ltac:(simpl; lia) N).
    simpl in Old; lia.
Qed.

(** Локальный инвариант строго слабее глобального и при непустой старой
    границе: независимая новая связь может содержать новую eigen-переменную. *)
Lemma search_old_dependencies_strictly_weaker :
    search_old_normal_eigens 1
      (StoreImpl.set (1, 1) (EVar (1, 1)) StoreImpl.empty) /\
    ~ search_store_old_eigens 1
      (StoreImpl.set (1, 1) (EVar (1, 1)) StoreImpl.empty).
Proof.
  split.
  - apply search_old_normal_eigens_free. intros x X.
    rewrite StoreImpl.lookup_set_neq; [apply StoreImpl.lookup_empty|].
    intro E; subst x; simpl in X; lia.
  - intro Old.
    specialize (Old (1, 1) (EVar (1, 1)) (StoreImpl.lookup_set_eq _ _ _)).
    simpl in Old; lia.
Qed.

(** Замкнутая цель порождает свежую eigen-переменную и связывает с ней свежую
    логическую переменную на том же уровне. *)
Definition search_fresh_eigen_goal : goal Empty_set :=
  GForall (GExists (GEq (BVar None) (BVar (Some None)))).

(** После двух шагов выделения остаётся указанное равенство. *)
Lemma search_fresh_eigen_reaches :
    exists e : environment (option (option Empty_set)),
      tree_reaches (Leaf [] closed_environment 0 search_fresh_eigen_goal
        pure_initial_state)
        (Leaf [] e 1 (GEq (BVar None) (BVar (Some None)))
          {| store := StoreImpl.empty; next_id := 2 |}) /\
      e None = LVar (1, 1) /\ e (Some None) = EVar (0, 1).
Proof.
  eexists; split.
  - eapply Reaches_step; [apply Step_forall|].
    eapply Reaches_step; [apply Step_exists|]. constructor.
  - split; reflexivity.
Qed.

(** Унификация указанных переменных действительно создаёт видимую связь с
    новой eigen-переменной; это конечный успех, а не отсутствие вывода. *)
Lemma search_fresh_eigen_unify :
    unify [(LVar (1, 1), EVar (0, 1))]
      {| store := StoreImpl.empty; next_id := 2 |}
      (Some {| store := StoreImpl.set (1, 1) (EVar (0, 1)) StoreImpl.empty;
               next_id := 2 |}).
Proof.
  split.
  - constructor; [|constructor]. simpl. split; eexists.
    + apply Normal_variable, Walk_free, StoreImpl.lookup_empty.
    + apply Normal_eigen, Walk_eigen.
  - eapply Unify_walk.
    + apply Walk_free, StoreImpl.lookup_empty.
    + apply Walk_eigen.
    + eapply Unify_left_success with (u := EVar (0, 1))
        (s' := {| store := StoreImpl.empty; next_id := 2 |}).
      * discriminate.
      * apply Lower_walk with (u := EVar (0, 1)); [constructor|].
        apply Lower_eigen; simpl; lia.
      * apply Unify_done.
Qed.

(** Поэтому сильное условие старых eigen-переменных нарушается уже в достижимом
    ответе замкнутого корректного начального листа. Это не контрпример к
    обратному переносу на старых ID: при границе ноль наблюдаемых ID нет. *)
Lemma search_old_eigens_not_invariant :
    leaf_wf [] closed_environment 0 search_fresh_eigen_goal pure_initial_state /\
    exists t (e : environment (option (option Empty_set))) (out : state),
      tree_reaches (Leaf [] closed_environment 0 search_fresh_eigen_goal
        pure_initial_state) t /\
      t = Leaf [] e 1 (GEq (BVar None) (BVar (Some None)))
        {| store := StoreImpl.empty; next_id := 2 |} /\
      step t (Answer out) Stop /\ ~ search_store_old_eigens 0 (store out).
Proof.
  split.
  - apply closed_initial_leaf_wf. unfold closed_goal, search_fresh_eigen_goal.
    simpl; auto.
  - destruct search_fresh_eigen_reaches as [e [Reach [A B]]].
    exists (Leaf [] e 1 (GEq (BVar None) (BVar (Some None)))
      {| store := StoreImpl.empty; next_id := 2 |}), e,
      {| store := StoreImpl.set (1, 1) (EVar (0, 1)) StoreImpl.empty;
         next_id := 2 |}.
    split; [exact Reach|]. split; [reflexivity|]. split.
    + eapply Step_eq_success; [exact A|exact B|exact search_fresh_eigen_unify].
    + intros H.
      specialize (H (1, 1) (EVar (0, 1)) (StoreImpl.lookup_set_eq _ _ _)).
      simpl in H; lia.
Qed.
