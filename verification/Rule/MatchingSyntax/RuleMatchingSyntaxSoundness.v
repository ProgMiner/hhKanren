From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Matching.Matching Matching.MatchingSoundness Matching.MatchingCompleteness
  Rule.MatchingSyntax.RuleMatchingSyntax.

Module MS := MatchingSoundness.
Module MC := MatchingCompleteness.
Module M := Matching.
Module S := RuleMatchingSyntax.

(** * Свойства синтаксического сопоставления термов

    Сначала уточним, как считывается подстановка из результата: выделенный
    ключ с видимой записью даёт её значение, а невыделенный остаётся
    тождественным. *)
Lemma match_image_lookup_syn : forall bindable s x v,
  In x bindable -> StoreImpl.lookup x s = Some v ->
  M.match_image bindable s x = v.
Proof.
  intros bindable s x v IN L. unfold M.match_image.
  destruct (in_dec variable_eq_dec x bindable) as [X|X];
    [rewrite L|exfalso; apply X; exact IN]. reflexivity.
Qed.

(** После записи по выделенному ключу считывается именно новое значение. *)
Lemma match_image_set_syn : forall bindable s x v,
  In x bindable -> M.match_image bindable (StoreImpl.set x v s) x = v.
Proof.
  intros bindable s x v IN. apply match_image_lookup_syn.
  - exact IN. - apply StoreImpl.lookup_set_eq.
Qed.

(** Для жёсткого ключа значение хранилища не влияет на считывание. *)
Lemma match_image_rigid_syn : forall bindable s x,
  ~ In x bindable -> M.match_image bindable s x = LVar x.
Proof.
  intros bindable s x NI. unfold M.match_image.
  destruct (in_dec variable_eq_dec x bindable) as [X|X];
    [exfalso; apply NI; exact X|reflexivity].
Qed.

(** ** Связь с сопоставлением runtime-термов

    При сопоставлении формул внешние имена раскрываются в runtime-термы;
    внутренние остаются жёсткими. На термах без [BVar] функция
    [match_term_full] совпадает с [M.match_term], что позволяет перенести
    её результаты. Ниже отдельно доказана корректность и для термов с
    [BVar]; общая формульная полнота из этих фактов не следует. *)

(** ** Вспомогательные леммы о [term_to_runtime]

    Если терм не содержит связанных переменных, его runtime-образ однозначно
    восстанавливает исходный терм. *)
Lemma term_to_runtime_roundtrip : forall B (a : term B) ra,
  S.term_to_runtime a = Some ra -> (lift_runtime ra : term B) = a.
Proof.
  intros B a; induction a as [x|x|n|c|a1 IH1 a2 IH2]; intros ra H;
    cbn [S.term_to_runtime] in H.
  - injection H as Hra; rewrite <- Hra; reflexivity.
  - injection H as Hra; rewrite <- Hra; reflexivity.
  - discriminate H.
  - injection H as Hra; rewrite <- Hra; reflexivity.
  - destruct (S.term_to_runtime a1) as [r1|] eqn:A1; [|discriminate H].
    destruct (S.term_to_runtime a2) as [r2|] eqn:A2; [|discriminate H].
    injection H as Hr. rewrite <- Hr. cbn [lift_runtime]. f_equal; auto.
Qed.

(** ** Мосты между разрешимыми сравнениями lifted-листьев

    Сравнение жёстких листьев в [M.match_term] идёт через
    [runtime_term_eq_dec], а в [match_term_full] — через [variable_eq_dec]
    и [Nat.eq_dec]. Ниже леммы связывают результаты этих решений без
    сравнения самих proof-термов: оба решения разбираются по отдельности,
    в противоречивых ветках используется [inversion]. *)

Lemma term_to_runtime_lift : forall B (r : runtime_term),
  S.term_to_runtime (lift_runtime r : term B) = Some r.
Proof.
  intros B r; induction r as [x|x|z|c|a IHa b IHb]; cbn [lift_runtime S.term_to_runtime].
  - reflexivity. - reflexivity. - destruct z. - reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.


Lemma lvar_rt_eq : forall (x y : variable) (s : StoreImpl.t),
  (if runtime_term_eq_dec (LVar x) (LVar y) then Some s else None) =
  (if variable_eq_dec x y then Some s else None).
Proof.
  intros x y s.
  destruct (runtime_term_eq_dec (LVar x) (LVar y)) as [E|NE].
  - inversion E; subst. destruct (variable_eq_dec y y) as [_|F].
    + reflexivity. + exfalso. apply F. reflexivity.
  - destruct (variable_eq_dec x y) as [E'|NE'].
    + subst y. exfalso. apply NE. reflexivity.
    + reflexivity.
Qed.


Lemma evar_rt_eq : forall (x y : variable) (s : StoreImpl.t),
  (if runtime_term_eq_dec (EVar x) (EVar y) then Some s else None) =
  (if variable_eq_dec x y then Some s else None).
Proof.
  intros x y s.
  destruct (runtime_term_eq_dec (EVar x) (EVar y)) as [E|NE].
  - inversion E; subst. destruct (variable_eq_dec y y) as [_|F].
    + reflexivity. + exfalso. apply F. reflexivity.
  - destruct (variable_eq_dec x y) as [E'|NE'].
    + subst y. exfalso. apply NE. reflexivity.
    + reflexivity.
Qed.


Lemma cst_rt_eq : forall (c d : nat) (s : StoreImpl.t),
  (if runtime_term_eq_dec (Cst c) (Cst d) then Some s else None) =
  (if Nat.eq_dec c d then Some s else None).
Proof.
  intros c d s.
  destruct (runtime_term_eq_dec (Cst c) (Cst d)) as [E|NE].
  - inversion E; subst. destruct (Nat.eq_dec d d) as [_|F].
    + reflexivity. + exfalso. apply F. reflexivity.
  - destruct (Nat.eq_dec c d) as [E'|NE'].
    + subst d. exfalso. apply NE. reflexivity.
    + reflexivity.
Qed.


Lemma match_term_full_lift : forall B bindable (beq : S.eq_dec B) ra rb s,
  S.match_term_full beq bindable (lift_runtime ra : term B)
    (lift_runtime rb : term B) s = M.match_term bindable ra rb s.
Proof.
  intros B bindable beq ra; induction ra as [x|x|n|c|a1 IH1 a2 IH2];
    intros rb s; destruct rb as [y|y|m|d|b1 b2];
    cbn [lift_runtime S.match_term_full M.match_term].
  (* ra = LVar x *)
  - destruct (in_dec variable_eq_dec x bindable) as [IN|NI].
    + destruct (StoreImpl.lookup x s); reflexivity.
    + symmetry; apply lvar_rt_eq.
  - destruct (in_dec variable_eq_dec x bindable).
    + cbn. destruct (runtime_term_eq_dec (LVar x) (EVar y)) as [E|E]; [inversion E|reflexivity].
    + cbn. destruct (runtime_term_eq_dec (LVar x) (EVar y)) as [E|E]; [inversion E|reflexivity].
  - destruct m.
  - destruct (in_dec variable_eq_dec x bindable).
    + cbn. destruct (runtime_term_eq_dec (LVar x) (Cst d)) as [E|E]; [inversion E|reflexivity].
    + cbn. destruct (runtime_term_eq_dec (LVar x) (Cst d)) as [E|E]; [inversion E|reflexivity].
  - cbn [S.match_term_full M.match_term S.term_to_runtime].
    rewrite term_to_runtime_lift, term_to_runtime_lift.
    destruct (in_dec variable_eq_dec x bindable) as [IN|NI].
    + destruct (StoreImpl.lookup x s); reflexivity.
    + reflexivity.
  (* ra = EVar x *)
  - cbn. destruct (runtime_term_eq_dec (EVar x) (LVar y)); [inversion e|reflexivity].
  - symmetry; apply evar_rt_eq.
  - destruct m.
  - cbn. destruct (runtime_term_eq_dec (EVar x) (Cst d)); [inversion e|reflexivity].
  - cbn. destruct (runtime_term_eq_dec (EVar x) (Con b1 b2)); [inversion e|reflexivity].
  (* ra = BVar n : Empty_set *)
  - destruct n.
  - destruct n.
  - destruct n.
  - destruct n.
  - destruct n.
  (* ra = Cst c *)
  - cbn. destruct (runtime_term_eq_dec (Cst c) (LVar y)); [inversion e|reflexivity].
  - cbn. destruct (runtime_term_eq_dec (Cst c) (EVar y)); [inversion e|reflexivity].
  - destruct m.
  - symmetry; apply cst_rt_eq.
  - cbn. destruct (runtime_term_eq_dec (Cst c) (Con b1 b2)); [inversion e|reflexivity].
  (* ra = Con a1 a2 *)
  - reflexivity. - reflexivity. - destruct m. - reflexivity.
  - cbn [S.match_term_full M.match_term].
    destruct (S.match_term_full beq bindable (lift_runtime a1 : term B)
                (lift_runtime b1 : term B) s) as [s'|] eqn:M1.
    + rewrite (IH1 b1 s) in M1. rewrite M1. cbn.
      rewrite (IH2 b2 s'). reflexivity.
    + rewrite (IH1 b1 s) in M1. destruct (M.match_term bindable a1 b1 s); [discriminate M1|reflexivity].
Qed.

(** ** Сведение [match_term_full] к [M.match_term]

    Если оба терма не содержат связанных переменных, сопоставление совпадает
    с [M.match_term] на runtime-образах. *)
Lemma match_term_full_eq_match_term : forall B bindable (beq : S.eq_dec B)
  a b s out ra rb,
  S.term_to_runtime a = Some ra ->
  S.term_to_runtime b = Some rb ->
  (S.match_term_full beq bindable a b s = Some out <->
   M.match_term bindable ra rb s = Some out).
Proof.
  intros B bindable beq a b s out ra rb Ha Hb.
  pose proof (term_to_runtime_roundtrip B a ra Ha) as Haeq.
  pose proof (term_to_runtime_roundtrip B b rb Hb) as Hbeq.
  rewrite <- Haeq, <- Hbeq.
  rewrite match_term_full_lift. reflexivity.
Qed.

(** ** Сохранение хранилища: термы *)
Lemma match_term_full_extends : forall B bindable (beq : S.eq_dec B) a b s out,
  S.match_term_full beq bindable a b s = Some out ->
  lookup_extends s out.
Proof.
  intros B bindable beq a; induction a as [x|x|n|c|a1 IH1 a2 IH2];
    intros b s out H; cbn [S.match_term_full] in H.
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [v|] eqn:L.
      * destruct (S.term_to_runtime b) as [r|] eqn:R; [|discriminate].
        destruct (runtime_term_eq_dec v r) as [E|E]; [|discriminate].
        injection H as <-. unfold lookup_extends; auto.
      * destruct (S.term_to_runtime b) as [r|] eqn:R; [|discriminate].
        injection H as <-. apply lookup_extends_cons; exact L.
    + destruct b as [y|y|m|d|u v]; simpl in H; try discriminate.
      destruct (variable_eq_dec x y) as [E|E]; [|discriminate].
      injection H as <-. unfold lookup_extends; auto.
  - destruct b as [y|y|m|d|u v]; simpl in H; try discriminate.
    destruct (variable_eq_dec x y) as [E|E]; [|discriminate].
    injection H as <-. unfold lookup_extends; auto.
  - destruct b as [y|y|m|d|u v]; simpl in H; try discriminate.
    destruct (beq n m) as [E|E]; [|discriminate].
    injection H as <-. unfold lookup_extends; auto.
  - destruct b as [y|y|m|d|u v]; simpl in H; try discriminate.
    destruct (Nat.eq_dec c d) as [E|E]; [|discriminate].
    injection H as <-. unfold lookup_extends; auto.
  - destruct b as [y|y|m|d|b1 b2]; simpl in H; try discriminate.
    destruct (S.match_term_full beq bindable a1 b1 s) as [mid|] eqn:M1;
      [|discriminate].
    eapply lookup_extends_trans; [apply (IH1 b1 s mid M1)|].
    apply (IH2 b2 mid out H).
Qed.

(** Новые видимые ключи успешного результата принадлежат [bindable]. *)
Lemma match_term_full_domain : forall B bindable (beq : S.eq_dec B) a b s out,
  S.match_term_full beq bindable a b s = Some out ->
  forall x t, StoreImpl.lookup x s = None ->
    StoreImpl.lookup x out = Some t -> In x bindable.
Proof.
  intros B bindable beq a; induction a as [x|x|n|c|a1 IH1 a2 IH2];
    intros b s out H v u LS LO; cbn [S.match_term_full] in H.
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [w|] eqn:L.
      * destruct (S.term_to_runtime b) as [r|] eqn:R; [|discriminate].
        destruct (runtime_term_eq_dec w r) as [E|E]; [|discriminate].
        injection H as <-. rewrite LS in LO; discriminate LO.
      * destruct (S.term_to_runtime b) as [r|] eqn:R; [|discriminate].
        injection H as <-. destruct (variable_eq_dec v x) as [->|NE]; [exact X|].
        rewrite StoreImpl.lookup_set_neq in LO by exact NE.
        rewrite LS in LO; discriminate LO.
    + destruct b as [y|y|m|d|u' v']; simpl in H; try discriminate.
      destruct (variable_eq_dec x y) as [E|E]; [|discriminate].
      injection H as <-. rewrite LS in LO; discriminate LO.
  - destruct b as [y|y|m|d|u' v']; simpl in H; try discriminate.
    destruct (variable_eq_dec x y) as [E|E]; [|discriminate].
    injection H as <-. rewrite LS in LO; discriminate LO.
  - destruct b as [y|y|m|d|u' v']; simpl in H; try discriminate.
    destruct (beq n m) as [E|E]; [|discriminate].
    injection H as <-. rewrite LS in LO; discriminate LO.
  - destruct b as [y|y|m|d|u' v']; simpl in H; try discriminate.
    destruct (Nat.eq_dec c d) as [E|E]; [|discriminate].
    injection H as <-. rewrite LS in LO; discriminate LO.
  - destruct b as [y|y|m|d|b1 b2]; simpl in H; try discriminate.
    destruct (S.match_term_full beq bindable a1 b1 s) as [mid|] eqn:M1;
      [|discriminate].
    destruct (StoreImpl.lookup v mid) as [w|] eqn:LM.
    + exact (IH1 b1 s mid M1 v w LS LM).
    + exact (IH2 b2 mid out H v u LM LO).
Qed.

(** Если оба терма переводятся в runtime-термы, успех даёт буквальное
    равенство образа левой стороны и правой стороны. *)
Lemma match_term_full_sound : forall B bindable (beq : S.eq_dec B) a b s out ra rb,
  S.term_to_runtime a = Some ra ->
  S.term_to_runtime b = Some rb ->
  S.match_term_full beq bindable a b s = Some out ->
  subst_logical (M.match_image bindable out) ra = rb.
Proof.
  intros B bindable beq a b s out ra rb Ha Hb H.
  apply (proj1 (match_term_full_eq_match_term B bindable beq a b s out ra rb Ha Hb)) in H.
  exact (MS.match_term_sound bindable ra rb s out H).
Qed.

(** ** Полнота для термов без связанных имён

    Предполагаются перевод обеих сторон в runtime-термы, тождественность
    [rho] вне [bindable], согласие входного хранилища с [rho] на выделенных
    ключах и равенство правой стороны образу левой. Тогда сопоставление
    успешно и сохраняет это согласие. *)
Lemma match_term_full_complete : forall B bindable (beq : S.eq_dec B) a b s rho ra rb,
  S.term_to_runtime a = Some ra ->
  S.term_to_runtime b = Some rb ->
  MC.rigid_fix rho bindable ->
  MC.store_agrees bindable rho s ->
  rb = subst_logical rho ra ->
  exists out, S.match_term_full beq bindable a b s = Some out /\    MC.store_agrees bindable rho out.
Proof.
  intros B bindable beq a b s rho ra rb Ha Hb FR AGR E.
  destruct (MC.match_term_complete bindable ra rb s rho FR AGR E)
    as [out [Ho AGRo]].
  exists (out : StoreImpl.t). split.
  - apply (proj2 (match_term_full_eq_match_term B bindable beq a b s out ra rb Ha Hb)).
    exact Ho.
  - exact AGRo.
Qed.

(** ** Обобщённая звуковость термов (включая связанные переменные)

    При успехе считывающая подстановка переводит образец ровно в цель.
    В отличие от [match_term_full_sound], здесь не требуется отсутствие
    связанных переменных: жёсткие [BVar] сохраняются [solution_term] и
    сравниваются через [beq]. *)
(** ** Вхождения логических переменных в терм со связанными переменными *)
Fixpoint occurs_syntax (x : variable) {B} (t : term B) : Prop :=
  match t with
  | LVar y => x = y
  | Con a b => occurs_syntax x a \/ occurs_syntax x b
  | _ => False
  end.

(** Все связываемые вхождения образца связаны в успешном результате. *)
Lemma match_term_full_occurs_bound : forall B bindable (beq : S.eq_dec B)
  a b s out,
  S.match_term_full beq bindable a b s = Some out ->
  forall x, In x bindable -> occurs_syntax x a ->
  exists c, StoreImpl.lookup x out = Some c.
Proof.
  intros B bindable beq a; induction a as [x|x|n|c|a1 IH1 a2 IH2];
    intros b s out H v IN O; cbn [S.match_term_full] in H; cbn in O.
  - subst v. destruct (in_dec variable_eq_dec x bindable) as [_|NI];
      [|exfalso; apply NI; exact IN].
    destruct (StoreImpl.lookup x s) as [w|] eqn:L.
    + destruct (S.term_to_runtime b) as [r|] eqn:R; [|discriminate].
      destruct (runtime_term_eq_dec w r) as [E|E]; [|discriminate].
      injection H as <-. exists w; exact L.
    + destruct (S.term_to_runtime b) as [r|] eqn:R; [|discriminate].
      injection H as <-. exists r; apply StoreImpl.lookup_set_eq.
  - contradiction. - contradiction. - contradiction.
  - destruct b as [y|y|m|d|b1 b2]; simpl in H; try discriminate.
    destruct (S.match_term_full beq bindable a1 b1 s) as [mid|] eqn:M1;
      [|discriminate].
    destruct O as [O|O].
    + destruct (IH1 b1 s mid M1 v IN O) as [w Lw].
      exists w. eapply (@match_term_full_extends B bindable beq a2 b2 mid out H).
      exact Lw.
    + exact (IH2 b2 mid out H v IN O).
Qed.

(** Согласованность [solution_term] для считывающих подстановок: на терме
    все связываемые вхождения имеют связь в обоих хранилищах. *)
Lemma solution_term_image_agree : forall B bindable (t : term B) mid out,
  lookup_extends mid out ->
  (forall x, occurs_syntax x t -> In x bindable ->
    exists c, StoreImpl.lookup x mid = Some c) ->
  solution_term (M.match_image bindable out) t =
  solution_term (M.match_image bindable mid) t.
Proof.
  intros B bindable t; induction t as [x|x|b|c|a IHa b' IHb];
    intros mid out EXT BOUND; cbn [solution_term].
  - unfold M.match_image.
    destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (BOUND x eq_refl X) as [v Lv].
      rewrite (EXT x v Lv), Lv. reflexivity.
    + destruct (in_dec variable_eq_dec x bindable) as [X'|X'];
        [contradiction|reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - f_equal.
    + apply IHa. exact EXT.
      intros z Oz Z. apply (BOUND z (or_introl Oz) Z).
    + apply IHb. exact EXT.
      intros z Oz Z. apply (BOUND z (or_intror Oz) Z).
Qed.

(** Успех произвольного синтаксического термового сопоставления превращает
    левый терм в правый посредством [match_image]. Индукция по левому терму
    использует сохранение связей между последовательными компонентами. *)
Lemma match_term_full_sound_general : forall B bindable (beq : S.eq_dec B)
  a b s out,
  S.match_term_full beq bindable a b s = Some out ->
  solution_term (M.match_image bindable out) a = b.
Proof.
  intros B bindable beq a; induction a as [x|x|n|c|a1 IH1 a2 IH2];
    intros b s out H; cbn [S.match_term_full] in H.
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [v|] eqn:L.
      * destruct (S.term_to_runtime b) as [r|] eqn:R; [|discriminate].
        destruct (runtime_term_eq_dec v r) as [E|E]; [|discriminate].
        injection H as <-. cbn [solution_term].
        rewrite (match_image_lookup_syn bindable s x v X L).
        rewrite E. rewrite <- (term_to_runtime_roundtrip B b r R).
        reflexivity.
      * destruct (S.term_to_runtime b) as [r|] eqn:R; [|discriminate].
        injection H as <-. cbn [solution_term].
        rewrite (match_image_set_syn bindable s x r X).
        cbn. rewrite <- (term_to_runtime_roundtrip B b r R). reflexivity.
    + destruct b as [y|y|m|d|u v]; simpl in H; try discriminate.
      destruct (variable_eq_dec x y) as [E|E]; [|discriminate].
      injection H as <-. cbn [solution_term].
      rewrite (match_image_rigid_syn bindable s x X).
      rewrite E. reflexivity.
  - destruct b as [y|y|m|d|u v]; simpl in H; try discriminate.
    destruct (variable_eq_dec x y) as [E|E]; [|discriminate].
    injection H as <-. cbn [solution_term]. rewrite E. reflexivity.
  - destruct b as [y|y|m|d|u v]; simpl in H; try discriminate.
    destruct (beq n m) as [E|E]; [|discriminate].
    injection H as <-. cbn [solution_term]. rewrite E. reflexivity.
  - destruct b as [y|y|m|d|u v]; simpl in H; try discriminate.
    destruct (Nat.eq_dec c d) as [E|E]; [|discriminate].
    injection H as <-. cbn [solution_term]. rewrite E. reflexivity.
  - destruct b as [y|y|m|d|b1 b2]; simpl in H; try discriminate.
    destruct (S.match_term_full beq bindable a1 b1 s) as [mid|] eqn:M1;
      [|discriminate].
    cbn [solution_term]. f_equal.
    + assert (AG : solution_term (M.match_image bindable out) a1 =
                  solution_term (M.match_image bindable mid) a1).
      { apply (@solution_term_image_agree B bindable a1 mid out).
        - apply (@match_term_full_extends B bindable beq a2 b2 mid out H).
        - intros z Oz Z. exact (@match_term_full_occurs_bound B bindable beq a1 b1 s mid M1 z Z Oz). }
      rewrite AG. apply (IH1 b1 s mid M1).
    + apply (IH2 b2 mid out H).
Qed.
