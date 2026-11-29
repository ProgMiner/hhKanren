From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Substitution.SubstitutionNormal
  Substitution.SubstitutionProjection.

(** * Интерпретация хранилища и наблюдаемых ответов

    Связи хранилища теперь читаются как равенства элементов носителя,
    а не как синтаксические равенства термов. Синтаксическую модель можно
    интерпретировать в любой модели Крипке; обратный переход не требуется.
    Для нормализуемого хранилища проекция точно описывает, какие значения
    наблюдаемых логических имён совместимы со всеми связями. *)

Section ModelInterpretation.
  Context (M : kripke_model).

  (** Оценка реализует хранилище, если значение каждого видимого ключа
      равно значению записанного за ним терма. Принадлежность области
      мира задаётся отдельно предикатом [valuation_in]. *)
  Definition realizes {B} (rho : valuation M B) (s : StoreImpl.t) : Prop :=
    forall x t, StoreImpl.lookup x s = Some t ->
      logical_value M rho x = eval_runtime M rho t.

  (** Согласие оценок на свободных компонентах переносит реализацию
      хранилища: [realizes] зависит только от логических значений и
      [eval_runtime]. *)
  Lemma realizes_agree : forall B C (rho : valuation M B)
      (sigma : valuation M C) s,
    (forall x, logical_value M sigma x = logical_value M rho x) ->
    (forall x, eigen_value M sigma x = eigen_value M rho x) ->
    realizes rho s ->
    realizes sigma s.
  Proof.
    intros B C rho sigma s L E R y t Lu.
    rewrite (eval_runtime_logical_agrees M C B sigma rho t L E).
    rewrite (L y).
    exact (R y t Lu).
  Qed.

  (** Расширение оценки новым связанным значением не меняет реализацию
      хранилища. *)
  Lemma realizes_extend : forall B (rho : valuation M B) s x,
    realizes rho s ->
    realizes (extend M x rho) s.
  Proof.
    intros B rho s x R.
    apply (realizes_agree B (option B) rho (extend M x rho) s).
    - intros y; reflexivity.
    - intros y; reflexivity.
    - exact R.
  Qed.

  (** Синтаксическая модель хранилища задаёт реализующую его оценку Крипке:
      уравнения подстановки интерпретируются вычислением runtime-термов. *)
  Lemma store_model_realizes : forall B
      (rho : valuation M B) sigma s,
    store_model sigma s -> realizes (substituted_valuation M rho sigma) s.
  Proof.
    intros B rho sigma s H x t L.
    change (eval_runtime M rho (sigma x) =
      eval_runtime M (substituted_valuation M rho sigma) t).
    rewrite <- eval_runtime_instance, (H x t L). reflexivity.
  Qed.


  (** Разыменование сохраняет значение при реализации хранилища: индукция по
      выводу заменяет логическую переменную значением её найденной записи. *)
  Lemma walk_realizes : forall B (rho : valuation M B) s t u,
      walk s t u -> realizes rho s ->
      eval_runtime M rho t = eval_runtime M rho u.
  Proof.
    intros B rho s t u W; induction W; intros R; simpl; try reflexivity.
    change (logical_value M rho x = eval_runtime M rho u).
    rewrite (R x t H); auto.
  Qed.

  (** Нормализация сохраняет значение при реализации хранилища: сначала
      переносим значение к голове через [walk_realizes], затем в случае пары
      применяем индукционные предположения к обеим компонентам. *)
  Lemma normal_realizes : forall B (rho : valuation M B) s t u,
      normal s t u -> realizes rho s ->
      eval_runtime M rho t = eval_runtime M rho u.
  Proof.
    intros B rho s t u N; induction N; intros R.
    - eapply walk_realizes; eauto.
    - eapply walk_realizes; eauto.
    - eapply walk_realizes; eauto.
    - rewrite (walk_realizes B rho s t (Con a b) H R); simpl.
      change (pair M (eval_runtime M rho a) (eval_runtime M rho b) =
        pair M (eval_runtime M rho a') (eval_runtime M rho b')).
      now rewrite IHN1, IHN2 by assumption.
  Qed.

  (** Нормальная подстановка сохраняет значения реализующей оценки. *)
  Lemma normalized_valuation_agrees : forall B (rho : valuation M B) s
      (N : store_normalizes s), realizes rho s -> forall x,
      logical_value M (substituted_valuation M rho (normal_substitution s N)) x =
      logical_value M rho x.
  Proof.
    intros B rho s N R x; simpl.
    symmetry. change (eval_runtime M rho (LVar x) =
      eval_runtime M rho (normal_substitution s N x)).
    eapply normal_realizes; [apply normal_substitution_correct|exact R].
  Qed.

  (** Нормальная подстановка строит реализацию из произвольной оценки. *)
  Lemma normalized_realizes : forall B (rho : valuation M B) s
      (N : store_normalizes s),
      realizes (substituted_valuation M rho (normal_substitution s N)) s.
  Proof.
    intros B rho s N.
    apply store_model_realizes, normal_substitution_is_model.
  Qed.

  (** Нормальная подстановка сохраняет допустимость оценки. *)
  Lemma normalized_admissible : forall B w (rho : valuation M B) s
      (N : store_normalizes s), valuation_in M w rho ->
      valuation_in M w (substituted_valuation M rho (normal_substitution s N)).
  Proof.
    intros B w rho s N V. now apply substituted_valuation_admissible.
  Qed.

  (** Нормализуемое хранилище имеет допустимую реализацию в любом мире.
      Начальная оценка всюду выбирает константу из области, после чего
      нормальная подстановка сохраняет допустимость и обеспечивает реализацию. *)
  Theorem normalizing_store_has_admissible_realization : forall B w s,
      store_normalizes s ->
      exists rho : valuation M B, valuation_in M w rho /\ realizes rho s.
  Proof.
    intros B w s N.
    set (base := {| logical_value := fun _ => constant M 0;
                    eigen_value := fun _ => constant M 0;
                    bound_value := fun _ : B => constant M 0 |}).
    exists (substituted_valuation M base (normal_substitution s N)).
    split; [apply normalized_admissible|apply normalized_realizes].
    repeat split; intros; apply constant_in_domain.
  Qed.

  (** Проекция выполняется, если одна оценка со значениями в области [w]
      интерпретирует все компоненты. Она сохраняет значения eigen-имён
      исходной оценки и воспроизводит её наблюдаемые логические значения
      вычислением соответствующих термов проекции. *)
  Definition projection_holds {B} w (rho : valuation M B) observed terms :=
    exists witness : valuation M B,
      valuation_in M w witness /\
      (forall z, eigen_value M rho z = eigen_value M witness z) /\
      Forall2 (fun x t => logical_value M rho x = eval_runtime M witness t)
        observed terms.

  (** При нормализуемости хранилища его проекция точно описывает ограничения
      на наблюдаемые логические переменные при фиксированных значениях всех
      eigen-переменных. Из оценки-свидетеля строим реализацию нормальной
      подстановкой; обратно используем сохранение значения нормализацией.
      Значения связанных переменных исходной оценки совпадать не обязаны. *)
  Theorem projection_represents_store : forall B w (rho : valuation M B)
      s (N : store_normalizes s) observed terms,
      projected_answer s observed terms ->
      (projection_holds w rho observed terms <->
       exists r : valuation M B, valuation_in M w r /\ realizes r s /\
         (forall z, eigen_value M rho z = eigen_value M r z) /\
         (forall x, In x observed ->
           logical_value M rho x = logical_value M r x)).
  Proof.
    intros B w rho s N observed terms P; split.
    - intros [witness [V [E Values]]].
      exists (substituted_valuation M witness (normal_substitution s N)).
      split; [now apply normalized_admissible|].
      split; [apply normalized_realizes|]. split; [exact E|].
      intros x In. revert terms P Values In.
      induction observed as [|y ys IH]; intros terms P Values In.
      + contradiction.
      + inversion P; subst. inversion Values; subst.
        destruct In as [Eq|In']; subst.
        * simpl. match goal with
          | V0 : logical_value M rho _ = eval_runtime M witness ?t,
            N0 : normal s (LVar _) ?t |- _ =>
              rewrite V0; f_equal;
              eapply normal_deterministic;
              [exact N0|apply normal_substitution_correct]
          end.
        * eapply IH; eauto.
    - intros [r [V [R [E A]]]]. exists r; split; [exact V|].
      split; [exact E|].
      induction P; constructor; auto.
      + rewrite A by (simpl; auto).
        change (eval_runtime M r (LVar x) = eval_runtime M r y).
        eapply normal_realizes; eauto.
      + apply IHP. intros; apply A; simpl; auto.
  Qed.
End ModelInterpretation.
