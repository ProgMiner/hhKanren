From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Rule.RuleFormulas
  Rule.MatchingSyntax.RuleMatchingSyntax.

Module RF := RuleFormulas.
Module S := RuleMatchingSyntax.

(** * Примеры зависимого syntax matching

    Проверка работы на кванторах, импликации и вложенном [rule]. *)
Definition empty_env : environment Empty_set := closed_environment.

Definition succeed (r : option StoreImpl.t) : Prop :=
  exists out, r = Some out.

Example ex_forall :
  succeed (S.match_goal_full empty_env (fun x : Empty_set => match x with end) []
    (RF.GForall (RF.GTrue : RF.goal (option Empty_set)))
    (RF.GForall (RF.GTrue : RF.goal (option Empty_set)))
    StoreImpl.empty).
Proof.
  unfold succeed. cbn [S.match_goal_full S.build_gpair S.match_gpair
    S.env_opening]. exists StoreImpl.empty. reflexivity.
Qed.

Example ex_true :
  succeed (S.match_goal_full empty_env (fun x : Empty_set => match x with end) []
    (RF.GTrue : RF.goal Empty_set) RF.GTrue StoreImpl.empty).
Proof.
  unfold succeed. cbn [S.match_goal_full S.build_gpair S.match_gpair
    S.env_opening]. exists StoreImpl.empty. reflexivity.
Qed.

Example ex_mismatch :
  S.match_goal_full empty_env (fun x : Empty_set => match x with end) []
    (RF.GTrue : RF.goal Empty_set) RF.GFalse StoreImpl.empty = None.
Proof. reflexivity. Qed.

Example ex_atom : forall x : variable,
  succeed (S.match_goal_full empty_env (fun x : Empty_set => match x with end) [x]
    (RF.GAtom 1 (LVar x) : RF.goal Empty_set)
    (RF.GAtom 1 (Cst 5) : RF.goal Empty_set)
    StoreImpl.empty).
Proof.
  intros x. unfold succeed.
  unfold S.match_goal_full. cbn [S.build_gpair S.match_gpair S.env_opening
       S.match_term_full S.reveal_term]. simpl.
  destruct (variable_eq_dec x x) as [X|NX]; [|exfalso; apply NX; reflexivity].
  simpl.
  destruct (StoreImpl.lookup x StoreImpl.empty) as [v|] eqn:L;
    [rewrite StoreImpl.lookup_empty in L; discriminate L|].
  exists (StoreImpl.set x (Cst 5) StoreImpl.empty). reflexivity.
Qed.

Example ex_nested_rule :
  succeed (S.match_goal_full empty_env (fun x : Empty_set => match x with end) []
    (RF.GRule RF.GTrue 0
      (RF.GTrue : RF.goal (RF.binders 0 Empty_set))
      (RF.DAtom 0 (Cst 1) : RF.clause (RF.binders 0 Empty_set))
      RF.GTrue : RF.goal Empty_set)
    (RF.GRule RF.GTrue 0
      (RF.GTrue : RF.goal (RF.binders 0 Empty_set))
      (RF.DAtom 0 (Cst 1) : RF.clause (RF.binders 0 Empty_set))
      RF.GTrue : RF.goal Empty_set)
    StoreImpl.empty).
Proof.
  unfold succeed. exists StoreImpl.empty.
  cbn [S.match_goal_full S.build_gpair S.match_gpair S.build_cpair
    S.match_cpair S.env_opening]. reflexivity.
Qed.
