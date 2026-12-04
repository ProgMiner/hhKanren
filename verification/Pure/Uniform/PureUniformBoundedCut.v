From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Pure.Uniform.PureUniformLemmaReuse.
Require Import Pure.Uniform.PureUniformObservations.

(** * Условное сечение корректной секвенции

    Когда из контекста можно убрать замыкание [c], не обязательно имеющее
    копию? Фиксируем суффикс [d0]. В сокращённом контексте [d1 ++ d0]
    обратная цепочка по формуле [c] должна давать прямой вывод того же
    атома в этом контексте. Произвольный префикс [d1] учитывает локальные
    замыкания, добавляемые гипотетическими целями. Эту атомарную
    предпосылку требуется проверять только для корректных сокращённых
    контекстов и только при границах не ниже исходных. Она не требует
    отдельно проверять окружение и терм атомарной цели. *)

(** ** Сечение прямого и обратного выводов

    Во взаимной индукции корректность исходной секвенции передаётся явно:
    в прямой части проверяется цель, в обратной — программная формула,
    в обеих — контекст и окружение. Правило [U_implies] добавляет
    корректное замыкание; [U_forall] повышает границу идентификаторов
    и уровень. В атомарном случае сначала переносится обратная цепочка,
    затем, если выбрано удаляемое замыкание, применяется атомарная
    предпосылка. Число [h] ограничивает высоту только исходного вывода:
    для результата той же оценки высоты не заявляется. *)
Lemma uniform_cut_wf_bounded :
  forall (c : closure) (d0 : context) (n0 l0 : nat),
    (forall n l, n0 <= n -> l0 <= l ->
      forall (d1 : context), context_wf n l (d1 ++ d0) ->
      forall B (e : environment B) p (t : term B),
        uniform_back n l (d1 ++ d0) (closure_binders c) (closure_env c)
          (closure_clause c) p (apply_bound_env e t) ->
        uniform n l (d1 ++ d0) B e (GAtom p t)) ->
    (forall h n l (d : context) B (e : environment B) g,
      bounded_uniform h n l d B e g ->
      n0 <= n -> l0 <= l -> context_wf n l d ->
      environment_wf n l e -> goal_wf n l g ->
      forall d1, d = d1 ++ c :: d0 ->
        uniform n l (d1 ++ d0) B e g) /\
    (forall h n l (d : context) B (e : environment B) (cl : clause B) p t,
      bounded_uniform_back h n l d B e cl p t ->
      n0 <= n -> l0 <= l -> context_wf n l d ->
      environment_wf n l e -> clause_wf n l cl ->
      forall d1, d = d1 ++ c :: d0 ->
        uniform_back n l (d1 ++ d0) B e cl p t).
Proof.
  intros c d0 n0 l0 Real. apply bounded_uniform_mutind; intros.
  - apply U_true.
  - apply U_eq; assumption.
  - apply U_and; [eapply H|eapply H0]; eauto; simpl in *; tauto.
  - apply U_or_l. eapply H; eauto; simpl in *; tauto.
  - apply U_or_r. eapply H; eauto; simpl in *; tauto.
  - eapply U_exists; [exact p|]. eapply H; eauto.
    intros [x|]; simpl; [apply H3|exact p].
  - apply U_forall.
    + apply context_wf_of_keep with (d1 := d1) (c := c) (d2 := d0).
      rewrite <- H5. assumption.
    + assumption.
    + assumption.
    + eapply H; eauto; try lia.
      * eapply (context_wf_mono d n (S n) l (S l)); eauto; lia.
      * intros [x|]; simpl.
        -- exact (runtime_wf_mono (e x) n (S n) l (S l)
             (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) (H3 x)).
         -- unfold runtime_term_wf, ids_below. simpl.
           split; [intros i [<-|[]]; lia|lia].
      * simpl in *.
        exact ((proj1 formulas_wf_mono) _ g n (S n) l (S l)
          (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) H4).
  - apply U_implies.
    eapply H with (d1 := {| closure_binders := B; closure_clause := c0;
                            closure_env := e |} :: d1); eauto.
    + constructor; [split; [exact H3|simpl in H4; tauto]|exact H2].
    + simpl in H4. tauto.
    + rewrite H5. reflexivity.
  - match goal with
    | I : In c0 d, E : d = d1 ++ c :: d0 |- _ =>
      rewrite E in I; apply in_append_cons_remove in I
    end.
    assert (CW : context_wf n l (d1 ++ d0)).
    { apply context_wf_of_keep with (c := c). rewrite <- H5. exact H2. }
    assert (WC0 : closure_wf n l c0).
    { apply Forall_forall with (x := c0) in H2; [exact H2|].
      rewrite H5. apply in_or_app.
      destruct i as [->|I]; [right; left; reflexivity|].
      apply in_app_or in I. destruct I.
      - left. assumption.
      - right. right. assumption. }
    destruct i as [Ec|InB].
    + subst c0. eapply Real; eauto. eapply H; eauto; apply WC0.
    + eapply U_atom with (c := c0); [exact InB|].
      eapply H; eauto; apply WC0.
  - apply UB_fact. assumption.
  - apply UB_rule; [assumption|]. eapply H; eauto. simpl in H4. tauto.
  - apply UB_and_l. eapply H; eauto. simpl in H4. tauto.
  - apply UB_and_r. eapply H; eauto. simpl in H4. tauto.
  - eapply UB_forall; [exact p0|]. eapply H; eauto.
    intros [x|]; simpl; [apply H3|exact p0].
Qed.

(** Сечение конечного прямого вывода. Числовая граница высоты существует
    для всякого такого вывода и больше не нужна в посылках. Корректность
    исходной секвенции и атомарный перенос при допустимых расширениях
    и границах остаются обязательными. *)
Theorem uniform_cut_wf :
  forall (c : closure) (d0 : context) n l,
    (forall n' l', n <= n' -> l <= l' ->
      forall (d1 : context), context_wf n' l' (d1 ++ d0) ->
      forall B (e : environment B) p (t : term B),
        uniform_back n' l' (d1 ++ d0) (closure_binders c) (closure_env c)
          (closure_clause c) p (apply_bound_env e t) ->
        uniform n' l' (d1 ++ d0) B e (GAtom p t)) ->
    forall d1 B (e : environment B) g,
      context_wf n l (d1 ++ c :: d0) ->
      environment_wf n l e -> goal_wf n l g ->
      uniform n l (d1 ++ c :: d0) B e g ->
      uniform n l (d1 ++ d0) B e g.
Proof.
  intros c d0 n l Real d1 B e g CW EW GW U.
  destruct (proj1 uniform_has_bounded_height n l (d1 ++ c :: d0) B e g U)
    as [h H].
  eapply (proj1 (uniform_cut_wf_bounded c d0 n l Real)); eauto.
Qed.

(** ** Замена производного замыкания законом

    В корректном продолжении закон сначала добавляется допустимым
    ослаблением, после чего производная формула устраняется предыдущим
    разрезом. Корректность закона обеспечивает и ослабление, и корректность
    контекста, к которому применяется разрез; корректность исходного
    продолжения, окружения и цели требуется отдельно. Атомарный перенос
    производного замыкания в контексте закона остаётся явной предпосылкой:
    для фактического шага [derive_ctx] её обосновывает [RuleDerivedUniform]. *)
Theorem uniform_replace_wf :
  forall n l (derived law : closure) (C : context),
    closure_wf n l law ->
    (forall n' l', n <= n' -> l <= l' ->
      forall (d1 : context), context_wf n' l' (d1 ++ law :: C) ->
      forall B (e : environment B) p (t : term B),
        uniform_back n' l' (d1 ++ law :: C)
          (closure_binders derived) (closure_env derived)
          (closure_clause derived) p (apply_bound_env e t) ->
        uniform n' l' (d1 ++ law :: C) B e (GAtom p t)) ->
    forall B (e : environment B) g,
      context_wf n l (derived :: C) ->
      environment_wf n l e -> goal_wf n l g ->
      uniform n l (derived :: C) B e g ->
      uniform n l (law :: C) B e g.
Proof.
  intros n l derived law C W Real B e g CW EW GW U.
  apply (uniform_cut_wf derived (law :: C) n l Real [] B e g).
  - inversion CW; subst. constructor; [assumption|].
    constructor; assumption.
  - exact EW.
  - exact GW.
  - eapply (proj1 uniform_context_weaken_mutual); [exact U|].
    apply context_weaken_cons, context_weaken_head; exact W.
Qed.
