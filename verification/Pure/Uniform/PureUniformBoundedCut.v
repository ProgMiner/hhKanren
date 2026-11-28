From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Pure.Uniform.PureUniformLemmaReuse.
Require Import Pure.Uniform.PureUniformObservations.

(** * Разрез при достижимых границах и корректном контексте

    Чистый разрез применяется к продолжению Rule после добавления закона.
    Нижние границы исключают недопустимых свидетелей на меньших границах;
    корректность целевого контекста нужна для вложенного [U_forall].
    Эти ограничения нельзя просто опустить при применении разреза.
    Леммы этого файла не устанавливают атомарный перенос для [derive_ctx]:
    он доказывается для фактического шага в [RuleDerivedUniform].

    Слово «ограниченный» ниже используется в двух разных смыслах. Индекс
    [h] ограничивает высоту исходного вывода и позволяет провести взаимную
    индукцию; результат при этом не снабжён оценкой высоты. Числа [n0, l0]
    ограничивают снизу допустимые границу идентификаторов и уровень:
    предпосылку атомарного переноса не требуется проверять ниже них. *)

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
          (closure_clause c) p (instantiate e t) ->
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
          (closure_clause c) p (instantiate e t) ->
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
          (closure_clause derived) p (instantiate e t) ->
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

(** * Разрез с корректностью всей секвенции

    Следующая вспомогательная теорема не доказывает forward-свойство
    [derive_ctx]. Она исправляет интерфейс разреза: возможность обслуживания
    выбранной программной формулы нужна только в корректном контексте. Инвариант индукции
    хранит корректность контекста, окружения и формулы отдельно для прямого
    и обратного выводов. В частности, [U_implies] добавляет корректное
    замыкание, а [U_forall] повышает обе границы и расширяет окружение свежей
    eigen-переменной. При атомарном шаге корректность сокращённого контекста
    получается удалением элемента из корректного исходного списка; корректность
    выбранного замыкания даёт условия для индукции по обратной цепочке.
    Атомарная предпосылка требует корректности только сокращённого контекста,
    но не окружения и терма атомарной цели. *)
Lemma uniform_cut_wf_bounded :
  forall (c : closure) (d0 : context) (n0 l0 : nat),
    (forall n l, n0 <= n -> l0 <= l ->
      forall (d1 : context), context_wf n l (d1 ++ d0) ->
      forall B (e : environment B) p (t : term B),
        uniform_back n l (d1 ++ d0) (closure_binders c) (closure_env c)
          (closure_clause c) p (instantiate e t) ->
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
        -- unfold runtime_wf, proof_term, ids_below. simpl.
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

(** Неограниченный по высоте разрез для корректной секвенции.
    Требование на атомарный перенос относится лишь к корректным расширениям
    исходного контекста и к границам не меньше начальных. *)
Theorem uniform_cut_wf :
  forall (c : closure) (d0 : context) n l,
    (forall n' l', n <= n' -> l <= l' ->
      forall (d1 : context), context_wf n' l' (d1 ++ d0) ->
      forall B (e : environment B) p (t : term B),
        uniform_back n' l' (d1 ++ d0) (closure_binders c) (closure_env c)
          (closure_clause c) p (instantiate e t) ->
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

(** Замена в корректном продолжении: закон сначала добавляется допустимым
    ослаблением, после чего производная формула устраняется предыдущим
    разрезом. Корректность закона обеспечивает и ослабление, и корректность
    контекста, к которому применяется разрез; корректность исходного
    продолжения, окружения и цели требуется отдельно. Атомарный перенос
    производного замыкания в контексте закона остаётся явной предпосылкой:
    эта структурная лемма не устанавливает его для конкретного [derive_ctx]. *)
Theorem uniform_replace_wf :
  forall n l (derived law : closure) (C : context),
    closure_wf n l law ->
    (forall n' l', n <= n' -> l <= l' ->
      forall (d1 : context), context_wf n' l' (d1 ++ law :: C) ->
      forall B (e : environment B) p (t : term B),
        uniform_back n' l' (d1 ++ law :: C)
          (closure_binders derived) (closure_env derived)
          (closure_clause derived) p (instantiate e t) ->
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
