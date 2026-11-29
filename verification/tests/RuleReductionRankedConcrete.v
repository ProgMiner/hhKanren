From Stdlib Require Import Arith Lia.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformTransport
  Pure.Search.PureSearchLifting.

(** * Высота обратного вывода факта под административными кванторами *)

(** Чистый вариант того же факта под неиспользуемыми кванторами. *)
Fixpoint pure_fact {B} (n : nat) : PureFormulas.clause B :=
  match n with
  | 0 => PureFormulas.DAtom 1 (Cst 0)
  | S k => PureFormulas.DForall (pure_fact k)
  end.

(** Для произвольного числа неиспользуемых кванторов обратный вывод факта
    существует с соответствующим ограничением высоты: каждый административный
    [DForall] специализируется константой. Это не мера общего Rule-вывода. *)
Lemma administrative_fact_back_height :
  forall n B bound level ctx (env : environment B),
  bounded_uniform_back n bound level ctx B env (pure_fact n) 1 (Cst 0).
Proof.
  induction n as [|n IH]; intros B bound level ctx env.
  - simpl. apply BUB_fact. reflexivity.
  - simpl. eapply BUB_forall with (witness := Cst 0).
    + split; [intros i []|exact I].
    + apply IH.
Qed.

(** В этой системе обычная высота не может быть меньше числа таких
    кванторов: наблюдение [DForall] строго уменьшает её на каждом шаге.
    Следовательно, стоимость административных кванторов может расти
    произвольно, даже когда семантическое содержание факта неизменно. *)
Lemma administrative_fact_back_lower_bound :
  forall n h B bound level ctx (env : environment B),
  h < n ->
  ~ bounded_uniform_back h bound level ctx B env (pure_fact n) 1 (Cst 0).
Proof.
  induction n as [|n IH]; intros h B bound level ctx env Lt Back; [lia|].
  destruct h as [|h].
  - pose proof (bounded_uniform_back_zero_observation
      _ _ _ _ _ _ _ _ _ Back eq_refl) as Impossible.
    exact Impossible.
  - pose proof (bounded_uniform_back_forall_observation
      _ _ _ _ _ _ _ _ _ Back) as Obs.
    simpl in Obs. destruct (Obs h eq_refl) as [w [_ Body]].
    eapply (IH h (option B) bound level ctx (extend_environment w env));
      [lia|exact Body].
Qed.
