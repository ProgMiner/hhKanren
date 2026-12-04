From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformStructural
  Pure.Uniform.PureUniformCut Pure.Uniform.PureUniformBoundedCut.

(** Вариант взаимного разреза, не требующий переноса при меньших границах.
    В случае [U_forall] обе границы растут, поэтому индукция использует
    предпосылку только на допустимых границах. При [U_implies] новое
    замыкание добавляется к префиксу; при выборе удаляемого [c] обратная
    цепочка сначала переносится в сокращённый контекст, а затем применяется
    атомарная предпосылка. Для другого замыкания повторяется [U_atom].
    Обратная часть индукции необходима для переноса тел правил.
    Это структурная лемма, а не доказательство реализуемости произвольного
    результата [derive_ctx]. *)
Lemma uniform_cut_above_bounded :
  forall (c : closure) (d0 : context) (n0 l0 : nat),
    (forall n l, n0 <= n -> l0 <= l ->
      forall (d1 : context) B (e : environment B) p (t : term B),
        uniform_back n l (d1 ++ d0) (closure_binders c) (closure_env c)
          (closure_clause c) p (apply_bound_env e t) ->
        uniform n l (d1 ++ d0) B e (GAtom p t)) ->
    (forall h n l (d : context) B (e : environment B) g,
      bounded_uniform h n l d B e g ->
      n0 <= n -> l0 <= l -> forall d1, d = d1 ++ c :: d0 ->
      uniform n l (d1 ++ d0) B e g) /\
    (forall h n l (d : context) B (e : environment B) (cl : clause B) p t,
      bounded_uniform_back h n l d B e cl p t ->
      n0 <= n -> l0 <= l -> forall d1, d = d1 ++ c :: d0 ->
      uniform_back n l (d1 ++ d0) B e cl p t).
Proof.
  intros c d0 n0 l0 Real.
  apply bounded_uniform_mutind; intros.
  - apply U_true.
  - apply U_eq; assumption.
  - apply U_and; [eapply H|eapply H0]; eauto.
  - apply U_or_l. eapply H; eauto.
  - apply U_or_r. eapply H; eauto.
  - eapply U_exists; [exact p|]. eapply H; eauto.
  - apply U_forall.
    + apply context_wf_of_keep with (d1 := d1) (c := c) (d2 := d0).
      match goal with E : d = d1 ++ c :: d0 |- _ => rewrite <- E end.
      assumption.
    + assumption.
    + assumption.
    + eapply H; eauto; lia.
  - apply U_implies.
    eapply H with (d1 := {| closure_binders := B; closure_clause := c0;
                            closure_env := e |} :: d1); eauto.
    match goal with E : d = d1 ++ c :: d0 |- _ => rewrite E end.
    reflexivity.
  - match goal with
    | I : In c0 d, E : d = d1 ++ c :: d0 |- _ =>
      rewrite E in I; apply in_append_cons_remove in I
    end.
    match goal with
    | I : c0 = c \/ In c0 (d1 ++ d0) |- _ => destruct I as [Ec|InB]
    end.
    + subst c0. apply (Real n l); try assumption. eapply H; eauto.
    + eapply U_atom with (c := c0); [exact InB|]. eapply H; eauto.
  - apply UB_fact. assumption.
  - apply UB_rule; [assumption|]. eapply H; eauto.
  - apply UB_and_l. eapply H; eauto.
  - apply UB_and_r. eapply H; eauto.
  - eapply UB_forall; [exact p0|]. eapply H; eauto.
Qed.

(** Разрез для произвольного конечного вывода при исходных границах:
    в отличие от [uniform_context_cut_below], здесь не нужна реализуемость
    на меньших границах. *)
Theorem uniform_cut_above :
  forall (c : closure) (d0 : context) n l,
    (forall n' l', n <= n' -> l <= l' ->
      forall (d1 : context) B (e : environment B) p (t : term B),
        uniform_back n' l' (d1 ++ d0) (closure_binders c) (closure_env c)
          (closure_clause c) p (apply_bound_env e t) ->
        uniform n' l' (d1 ++ d0) B e (GAtom p t)) ->
    forall d1 B (e : environment B) g,
      uniform n l (d1 ++ c :: d0) B e g ->
      uniform n l (d1 ++ d0) B e g.
Proof.
  intros c d0 n l Real d1 B e g U.
  destruct (proj1 uniform_has_bounded_height n l (d1 ++ c :: d0) B e g U)
    as [h H].
  eapply (proj1 (uniform_cut_above_bounded c d0 n l Real)); eauto.
Qed.

(** Замена производной программной формулы законом на исходных границах: корректный
    закон добавляется ослаблением, затем применяется ограниченный снизу
    разрез. Это соответствующий [uniform_context_replace_realizable]
    вариант без требования реализуемости на меньших границах, которая в
    общем случае может не выполняться. *)
Theorem uniform_replace_above :
  forall n l (derived law : closure) (C : context),
    closure_wf n l law ->
    (forall n' l', n <= n' -> l <= l' ->
      forall (d1 : context) B (e : environment B) p (t : term B),
        uniform_back n' l' (d1 ++ law :: C)
          (closure_binders derived) (closure_env derived)
          (closure_clause derived) p (apply_bound_env e t) ->
        uniform n' l' (d1 ++ law :: C) B e (GAtom p t)) ->
    forall B (e : environment B) g,
      uniform n l (derived :: C) B e g ->
      uniform n l (law :: C) B e g.
Proof.
  intros n l derived law C W Real B e g U.
  apply (uniform_cut_above derived (law :: C) n l Real []).
  eapply (proj1 uniform_context_weaken_mutual); [exact U|].
  apply context_weaken_cons, context_weaken_head; exact W.
Qed.

(** Проверка оснований ограниченного сечения и замены. *)
Print Assumptions uniform_cut_wf_bounded.
Print Assumptions uniform_cut_wf.
Print Assumptions uniform_replace_wf.
