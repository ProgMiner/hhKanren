Require Import Streams.

Section Test.

  CoFixpoint nats (n : nat) : stream := Cons n (nats (S n)).

  Definition true_false : stream := Cons true (Cons false Nil).

  Lemma true_false_fin : finite true_false.
  Proof.
    repeat constructor.
  Qed.

  Lemma nats_not_fin
        (n : nat) :
        ~ finite (nats n).
  Proof.
    intro C. remember (nats n).
    revert Heqs. revert n.
    induction C.
    { intros. rewrite helper_eq in Heqs. simpl in Heqs. inversion Heqs. }
    { intros. apply IHC with (S n). rewrite helper_eq in Heqs. simpl in Heqs.
      inversion Heqs. reflexivity. }
  Qed.

  Lemma nats_contain_all_nats
        (n : nat) :
        in_stream n (nats 0).
  Proof.
    induction n.
    { rewrite helper_eq. constructor. }
    { remember (nats 0). remember 0. clear Heqn0.
      revert Heqs. revert n0. induction IHn.
      { intros. rewrite helper_eq in Heqs. inversion Heqs.
        constructor. rewrite helper_eq. constructor. }
      { intros. constructor. rewrite helper_eq in Heqs.
        inversion Heqs; subst. eapply IHIHn. reflexivity. } }
  Qed.

End Test.
