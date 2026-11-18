From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Substitution.Substitution Substitution.SubstitutionNormal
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

