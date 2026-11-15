From Stdlib Require Import List Lia.
Import ListNotations.
Require Export Pure.PureRenaming Pure.Uniform.PureUniform.

(** * Перенос равномерных выводов при переименовании

    Чтобы сравнивать выводы в мирах с разными сигнатурами, переносим их по
    сдвигу границ. Для свежей eigen-переменной сдвигается и её выбор в правиле
    всеобщности; прежние корректные формулы и замыкания остаются неподвижны.
    Ключевой инвариант доказывается одновременно для цели и обратного вывода. *)

(** Наличие вывода само по себе не гарантирует корректность всей цели:
    невыбранная правая альтернатива может содержать недопустимую eigen-переменную.
    Поэтому корректность исходной формулы необходимо передавать отдельно,
    а не извлекать из произвольного вывода [uniform]. *)
Lemma uniform_not_implies_goal_wf :
    exists g : goal Empty_set,
      uniform 0 0 [] Empty_set closed_environment g /\
      ~ goal_wf 0 0 g.
Proof.
  exists (GOr GTrue (GAtom 0 (EVar (0, 0)))).
  split.
  - apply U_or_l. apply U_true.
  - simpl. intros [_ [H _]]. lia.
Qed.

(** Обратный вывод корректной программной формулы может завершиться только на
    runtime-терме, допустимом при текущих границе и уровне: голова раскрывается
    корректным окружением, а допустимый свидетель сохраняет его корректность. *)
Lemma uniform_back_target_wf : forall n l d B (e : environment B)
    c p t,
    uniform_back n l d B e c p t -> environment_wf n l e ->
    clause_wf n l c -> proof_term n l t.
Proof.
  intros n l d B e c p t H; induction H; intros E W; simpl in W.
  - eapply instantiate_wf; eauto.
  - destruct W as [_ W]. eapply instantiate_wf; eauto.
  - apply IHuniform_back; tauto.
  - apply IHuniform_back; tauto.
  - apply IHuniform_back; [|exact W].
    intros [x|]; simpl; auto.
Qed.

(** Корректный контекст не выводит атом с недопустимым раскрытым аргументом;
    для других форм целей утверждение не налагает ограничений. *)
Lemma uniform_atomic_target_wf : forall n l d B (e : environment B) g,
    uniform n l d B e g -> context_wf n l d ->
    (match g in goal B' return environment B' -> Prop with
    | GAtom _ t => fun e' => proof_term n l (instantiate e' t)
    | _ => fun _ => True
    end) e.
Proof.
  intros n l d B e g H; destruct H; simpl; intros W; try exact I.
  apply Forall_forall with (x := c) in W; [|assumption].
  destruct W as [E C]. eapply uniform_back_target_wf; eauto.
Qed.
(** Взаимная схема индукции учитывает переходы между правым и обратным выводом. *)
Scheme uniform_renaming_ind := Induction for uniform Sort Prop
with uniform_back_renaming_ind := Induction for uniform_back Sort Prop.
(** Объединённая схема одновременно устанавливает оба свойства. *)
Combined Scheme uniform_renaming_mutind from
  uniform_renaming_ind, uniform_back_renaming_ind.

(** Взаимный инвариант переноса: на глубине [r] обе границы растут на [r],
    окружения и замыкания связаны поточечно, а корректность передаётся явно. *)
Lemma uniform_shift_mutual :
  (forall n l d B (e : environment B) g,
    uniform n l d B e g ->
    forall n0 m0 l0 k0 r d' (e' : environment B),
      n = n0 + r -> l = l0 + r -> n0 <= m0 -> l0 <= k0 ->
      context_wf n l d -> environment_wf n l e -> goal_wf n l g ->
      context_wf (m0 + r) (k0 + r) d' ->
      rename_context_rel (rename_shift_variable n0 m0 l0 k0) d d' ->
      rename_env_rel (rename_shift_variable n0 m0 l0 k0) e e' ->
      uniform (m0 + r) (k0 + r) d' B e'
        (rename_full_goal (rename_shift_variable n0 m0 l0 k0) g)) /\
  (forall n l d B (e : environment B) c p t,
    uniform_back n l d B e c p t ->
    forall n0 m0 l0 k0 r d' (e' : environment B),
      n = n0 + r -> l = l0 + r -> n0 <= m0 -> l0 <= k0 ->
      context_wf n l d -> environment_wf n l e -> clause_wf n l c ->
      context_wf (m0 + r) (k0 + r) d' ->
      rename_context_rel (rename_shift_variable n0 m0 l0 k0) d d' ->
      rename_env_rel (rename_shift_variable n0 m0 l0 k0) e e' ->
      uniform_back (m0 + r) (k0 + r) d' B e'
        (rename_full_clause (rename_shift_variable n0 m0 l0 k0) c)
        p (rename_full_term (rename_shift_variable n0 m0 l0 k0) t)).
Proof.
  apply uniform_renaming_mutind; intros; subst n; subst l; simpl in *.
  - constructor.
  - apply U_eq.
    rewrite (rename_instantiate_rel B a e e' _ H8).
    rewrite (rename_instantiate_rel B b e e' _ H8). now rewrite e0.
  - apply U_and; [eapply H | eapply H0]; eauto; tauto.
  - apply U_or_l. eapply H; eauto; tauto.
  - apply U_or_r. eapply H; eauto; tauto.
  - eapply U_exists with
      (t := rename_full_term (rename_shift_variable n0 m0 l0 k0) t).
    + exact (rename_shift_proof_term t n0 m0 l0 k0 r H2 H3 p).
    + eapply (H n0 m0 l0 k0 r); eauto using rename_env_rel_extend.
      intros [x|]; simpl; auto.
  - apply U_forall.
    + exact H7.
    + intros x. rewrite (H9 x).
      exact (rename_shift_proof_term (e x) n0 m0 l0 k0 r H2 H3 (H5 x)).
    + exact (proj1 rename_shift_formulas_wf _ g n0 m0 l0 k0 r H2 H3 H6).
    + replace (S (m0 + r)) with (m0 + S r) by lia.
      replace (S (k0 + r)) with (k0 + S r) by lia.
      eapply (H n0 m0 l0 k0 (S r)); try reflexivity; try lia; eauto.
      * eapply (context_wf_mono d (n0 + r) _ (l0 + r)); [lia|lia|exact H4].
      * intros [x|]; simpl.
        -- eapply (runtime_wf_mono _ (n0 + r) _ (l0 + r));
             [lia|lia|apply H5].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ g (n0 + r) _ (l0 + r));
          [lia|lia|exact H6].
      * eapply (context_wf_mono d' (m0 + r) _ (k0 + r));
          [lia|lia|exact H7].
      * intros [x|]; simpl; [apply H9|].
        rewrite (rename_shift_variable_fresh_depth n0 m0 l0 k0 r H2 H3).
        f_equal; f_equal; lia.
  - apply U_implies. eapply (H n0 m0 l0 k0 r); eauto.
    + constructor; [split; tauto|exact H4].
    + tauto.
    + constructor; [|exact H7]. unfold closure_wf; simpl. split.
      * intros x. rewrite (H9 x).
        exact (rename_shift_proof_term (e x) n0 m0 l0 k0 r H2 H3 (H5 x)).
      * exact (proj2 rename_shift_formulas_wf _ c n0 m0 l0 k0 r H2 H3
          (proj1 H6)).
    + intros c0 [<-|InD].
      * eexists; split; [left; reflexivity|constructor; exact H9].
      * destruct (H8 c0 InD) as [c' [InD' R]].
        exists c'; split; [right; exact InD'|exact R].
  - destruct (H8 c i) as [c' [Ic R]].
    pose proof H4 as W. apply Forall_forall with (x := c) in W; auto.
    destruct R.
    eapply U_atom with (c :=
      {| closure_binders := B0;
         closure_clause := rename_full_clause
           (rename_shift_variable n0 m0 l0 k0) c;
         closure_env := e'0 |}); simpl; [exact Ic|].
    rewrite (rename_instantiate_rel B t e e' _ H9).
    unfold closure_wf in W; simpl in W; destruct W as [WE WC].
    eapply (H n0 m0 l0 k0 r); eauto.
  - apply UB_fact. rewrite (rename_instantiate_rel B h e e' _ H8).
    now rewrite e0.
  - apply UB_rule.
    + rewrite (rename_instantiate_rel B h e e' _ H9). now rewrite e0.
    + eapply (H n0 m0 l0 k0 r); eauto; tauto.
  - apply UB_and_l. eapply H; eauto; tauto.
  - apply UB_and_r. eapply H; eauto; tauto.
  - eapply UB_forall with
      (witness := rename_full_term
        (rename_shift_variable n0 m0 l0 k0) witness).
    + exact (rename_shift_proof_term witness n0 m0 l0 k0 r H2 H3 p0).
    + eapply (H n0 m0 l0 k0 r); eauto using rename_env_rel_extend.
      intros [x|]; simpl; auto.
Qed.
