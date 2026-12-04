From Stdlib Require Import List Lia.
Import ListNotations.
Require Export Pure.PureRenaming Pure.Uniform.PureUniform.
Require Pure.Uniform.PureUniformTransport.

(** * Перенос равномерных выводов при переименовании

    Чтобы сравнивать выводы в мирах с разными сигнатурами, переносим их по
    сдвигу границ. Для свежей eigen-переменной сдвигается и её выбор в правиле
    всеобщности. Перед переносом уточним, какие проверки следуют из формы
    вывода, а какие остаются отдельными предпосылками. *)

(** ** Границы формул и атомарного аргумента *)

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
    clause_wf n l c -> runtime_term_wf n l t.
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
    | GAtom _ t => fun e' => runtime_term_wf n l (apply_bound_env e' t)
    | _ => fun _ => True
    end) e.
Proof.
  intros n l d B e g H; destruct H; simpl; intros W; try exact I.
  apply Forall_forall with (x := c) in W; [|assumption].
  destruct W as [E C]. eapply uniform_back_target_wf; eauto.
Qed.
(** ** Совместный сдвиг прямого и обратного выводов *)

(** Взаимная схема индукции учитывает переходы между правым и обратным выводом. *)
Scheme uniform_renaming_ind := Induction for uniform Sort Prop
with uniform_back_renaming_ind := Induction for uniform_back Sort Prop.
(** Объединённая схема одновременно устанавливает оба свойства. *)
Combined Scheme uniform_renaming_mutind from
  uniform_renaming_ind, uniform_back_renaming_ind.

(** Сдвиг прямого и обратного выводов без аннотации высоты. На глубине
    [r] к начальным границам прибавляется [r]; исходные данные и целевой
    контекст корректны на соответствующих границах, а окружения и
    замыкания связаны переименованием. Доказательство выбирает числовую
    границу высоты, применяет [bounded_uniform_shift_mutual] и забывает
    аннотацию. *)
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
        p (rename_eigen_term (rename_shift_variable n0 m0 l0 k0) t)).
Proof.
  split.
  - intros n l d B e g U n0 m0 l0 k0 r d' e' N L NM LK D E G D' R S.
    destruct (proj1 PureUniformTransport.uniform_has_bounded_height
      n l d B e g U) as [h H].
    apply (proj1 PureUniformTransport.bounded_uniform_forget h).
    exact (proj1 PureUniformTransport.bounded_uniform_shift_mutual
      h n l d B e g H n0 m0 l0 k0 r d' e' N L NM LK D E G D' R S).
  - intros n l d B e c p t U n0 m0 l0 k0 r d' e' N L NM LK D E C D' R S.
    destruct (proj2 PureUniformTransport.uniform_has_bounded_height
      n l d B e c p t U) as [h H].
    apply (proj2 PureUniformTransport.bounded_uniform_forget h).
    exact (proj2 PureUniformTransport.bounded_uniform_shift_mutual
      h n l d B e c p t H n0 m0 l0 k0 r d' e' N L NM LK D E C D' R S).
Qed.
