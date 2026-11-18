From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Matching.Matching Rule.MatchingSyntax.RuleMatchingSyntax Rule.MatchingSyntax.RuleMatchingSyntaxSoundness.

Module S := RuleMatchingSyntax.

(** * Взаимное расширение хранилища для зависимых пар

    Успешное сопоставление пары целей или программных формул сохраняет
    каждую видимую запись входного хранилища. Взаимная индукция по парам
    обобщает тип связанных имён; в последовательных случаях расширения
    отдельных шагов соединяются транзитивностью. Это утверждение не требует
    ни свежести имён, ни допустимости уровней хранилища. *)
Lemma gpair_cpair_extends_conj :
  (forall B (p : S.gpair B),
     forall (op : S.opening B) (beq : S.eq_dec B)
       (bindable : list variable) s out,
       S.match_gpair op beq bindable p s = Some out ->
       lookup_extends s out) /\
  (forall B (p : S.cpair B),
     forall (op : S.opening B) (beq : S.eq_dec B)
       (bindable : list variable) s out,
       S.match_cpair op beq bindable p s = Some out ->
       lookup_extends s out).
Proof.
  pose proof (S.gpair_cpair_mutual_ind
    (fun B p => forall (op : S.opening B) (beq : S.eq_dec B)
       (bindable : list variable) s out,
       S.match_gpair op beq bindable p s = Some out -> lookup_extends s out)
    (fun B c => forall (op : S.opening B) (beq : S.eq_dec B)
       (bindable : list variable) s out,
       S.match_cpair op beq bindable c s = Some out -> lookup_extends s out)) as H.
  refine (conj _ _).
  - intros B p op beq bindable s out X.
    refine (proj1 (H _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) p op beq bindable s out X).
    (* 1 gpAtom *) intros B0 n t t0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (Nat.eq_dec n n) as [E|E]; [|contradiction]. exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 t) (S.reveal_term op0 t0) s0 out0 H0).
    (* 2 gpEq *) intros B0 a b c d op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_term_full beq0 bl (S.reveal_term op0 a) (S.reveal_term op0 c) s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0). exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 a) (S.reveal_term op0 c) s0 mid M1). exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 b) (S.reveal_term op0 d) mid out0 H0).
    (* 3 gpTrue *) intros B0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. injection H0 as <-. unfold lookup_extends; auto.
    (* 4 gpFalse *) intros B0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. injection H0 as <-. unfold lookup_extends; auto.
    (* 5 gpAnd *) intros B0 g IHg g0 IHg0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_gpair op0 beq0 bl g s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHg op0 beq0 bl s0 mid M1)). apply (IHg0 op0 beq0 bl mid out0 H0).
    (* 6 gpOr *) intros B0 g IHg g0 IHg0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_gpair op0 beq0 bl g s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHg op0 beq0 bl s0 mid M1)). apply (IHg0 op0 beq0 bl mid out0 H0).
    (* 7 gpExists *) intros B0 g IH op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. exact (IH (S.option_opening op0) (S.option_eq_dec beq0) bl s0 out0 H0).
    (* 8 gpForall *) intros B0 g IH op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. exact (IH (S.option_opening op0) (S.option_eq_dec beq0) bl s0 out0 H0).
    (* 9 gpImplies *) intros B0 c IHc g IHg op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_cpair op0 beq0 bl c s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHc op0 beq0 bl s0 mid M1)). apply (IHg op0 beq0 bl mid out0 H0).
    (* 10 gpRule *) intros B0 n g IHg g0 IHg0 c IHc g1 IHg1 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_gpair op0 beq0 bl g s0) as [s1|] eqn:M1; [|discriminate]. destruct (S.match_gpair (S.binders_opening op0 n) (S.binders_eq_dec beq0 n) bl g0 s1) as [s2|] eqn:M2; [|discriminate]. destruct (S.match_cpair (S.binders_opening op0 n) (S.binders_eq_dec beq0 n) bl c s2) as [s3|] eqn:M3; [|discriminate]. apply (lookup_extends_trans s0 s1 out0 (IHg op0 beq0 bl s0 s1 M1)). apply (lookup_extends_trans s1 s2 out0 (IHg0 (S.binders_opening op0 n) (S.binders_eq_dec beq0 n) bl s1 s2 M2)). apply (lookup_extends_trans s2 s3 out0 (IHc (S.binders_opening op0 n) (S.binders_eq_dec beq0 n) bl s2 s3 M3)). apply (IHg1 op0 beq0 bl s3 out0 H0).
    (* 11 cpAtom *) intros B0 n t t0 op0 beq0 bl s0 out0 H0. cbn [S.match_cpair] in H0. destruct (Nat.eq_dec n n) as [E|E]; [|contradiction]. exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 t) (S.reveal_term op0 t0) s0 out0 H0).
    (* 12 cpImplies *) intros B0 g IHg n t n0 t0 op0 beq0 bl s0 out0 H0. cbn [S.match_cpair] in H0. destruct (Nat.eq_dec n n0) as [E|E]; [|discriminate]. destruct (S.match_gpair op0 beq0 bl g s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHg op0 beq0 bl s0 mid M1)). exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 t) (S.reveal_term op0 t0) mid out0 H0).
    (* 13 cpForall *) intros B0 c IHc op0 beq0 bl s0 out0 H0. cbn [S.match_cpair] in H0. exact (IHc (S.option_opening op0) (S.option_eq_dec beq0) bl s0 out0 H0).
    (* 14 cpAnd *) intros B0 c IHc c0 IHc0 op0 beq0 bl s0 out0 H0. cbn [S.match_cpair] in H0. destruct (S.match_cpair op0 beq0 bl c s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHc op0 beq0 bl s0 mid M1)). apply (IHc0 op0 beq0 bl mid out0 H0).
  - intros B p op beq bindable s out X.
    refine (proj2 (H _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) p op beq bindable s out X).
    (* 1 gpAtom *) intros B0 n t t0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (Nat.eq_dec n n) as [E|E]; [|contradiction]. exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 t) (S.reveal_term op0 t0) s0 out0 H0).
    (* 2 gpEq *) intros B0 a b c d op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_term_full beq0 bl (S.reveal_term op0 a) (S.reveal_term op0 c) s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0). exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 a) (S.reveal_term op0 c) s0 mid M1). exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 b) (S.reveal_term op0 d) mid out0 H0).
    (* 3 gpTrue *) intros B0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. injection H0 as <-. unfold lookup_extends; auto.
    (* 4 gpFalse *) intros B0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. injection H0 as <-. unfold lookup_extends; auto.
    (* 5 gpAnd *) intros B0 g IHg g0 IHg0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_gpair op0 beq0 bl g s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHg op0 beq0 bl s0 mid M1)). apply (IHg0 op0 beq0 bl mid out0 H0).
    (* 6 gpOr *) intros B0 g IHg g0 IHg0 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_gpair op0 beq0 bl g s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHg op0 beq0 bl s0 mid M1)). apply (IHg0 op0 beq0 bl mid out0 H0).
    (* 7 gpExists *) intros B0 g IH op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. exact (IH (S.option_opening op0) (S.option_eq_dec beq0) bl s0 out0 H0).
    (* 8 gpForall *) intros B0 g IH op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. exact (IH (S.option_opening op0) (S.option_eq_dec beq0) bl s0 out0 H0).
    (* 9 gpImplies *) intros B0 c IHc g IHg op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_cpair op0 beq0 bl c s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHc op0 beq0 bl s0 mid M1)). apply (IHg op0 beq0 bl mid out0 H0).
    (* 10 gpRule *) intros B0 n g IHg g0 IHg0 c IHc g1 IHg1 op0 beq0 bl s0 out0 H0. cbn [S.match_gpair] in H0. destruct (S.match_gpair op0 beq0 bl g s0) as [s1|] eqn:M1; [|discriminate]. destruct (S.match_gpair (S.binders_opening op0 n) (S.binders_eq_dec beq0 n) bl g0 s1) as [s2|] eqn:M2; [|discriminate]. destruct (S.match_cpair (S.binders_opening op0 n) (S.binders_eq_dec beq0 n) bl c s2) as [s3|] eqn:M3; [|discriminate]. apply (lookup_extends_trans s0 s1 out0 (IHg op0 beq0 bl s0 s1 M1)). apply (lookup_extends_trans s1 s2 out0 (IHg0 (S.binders_opening op0 n) (S.binders_eq_dec beq0 n) bl s1 s2 M2)). apply (lookup_extends_trans s2 s3 out0 (IHc (S.binders_opening op0 n) (S.binders_eq_dec beq0 n) bl s2 s3 M3)). apply (IHg1 op0 beq0 bl s3 out0 H0).
    (* 11 cpAtom *) intros B0 n t t0 op0 beq0 bl s0 out0 H0. cbn [S.match_cpair] in H0. destruct (Nat.eq_dec n n) as [E|E]; [|contradiction]. exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 t) (S.reveal_term op0 t0) s0 out0 H0).
    (* 12 cpImplies *) intros B0 g IHg n t n0 t0 op0 beq0 bl s0 out0 H0. cbn [S.match_cpair] in H0. destruct (Nat.eq_dec n n0) as [E|E]; [|discriminate]. destruct (S.match_gpair op0 beq0 bl g s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHg op0 beq0 bl s0 mid M1)). exact (@RuleMatchingSyntaxSoundness.match_term_full_extends B0 bl beq0 (S.reveal_term op0 t) (S.reveal_term op0 t0) mid out0 H0).
    (* 13 cpForall *) intros B0 c IHc op0 beq0 bl s0 out0 H0. cbn [S.match_cpair] in H0. exact (IHc (S.option_opening op0) (S.option_eq_dec beq0) bl s0 out0 H0).
    (* 14 cpAnd *) intros B0 c IHc c0 IHc0 op0 beq0 bl s0 out0 H0. cbn [S.match_cpair] in H0. destruct (S.match_cpair op0 beq0 bl c s0) as [mid|] eqn:M1; [|discriminate]. apply (lookup_extends_trans s0 mid out0 (IHc op0 beq0 bl s0 mid M1)). apply (IHc0 op0 beq0 bl mid out0 H0).
Qed.
