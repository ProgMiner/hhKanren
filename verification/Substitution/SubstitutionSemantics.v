From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Kripke Substitution.SubstitutionNormal.

(** * Интерпретация хранилища и наблюдаемых ответов

    Хранилище остаётся синтаксическим объектом; его связи накладывают
    уравнения на оценки произвольной модели Крипке. *)

(** Проекция связывает каждую наблюдаемую переменную с её нормальной формой.
    Остаточные переменные являются совместными параметрами ответа. *)
Definition projected_answer (s : StoreImpl.t) (observed : list variable)
    (terms : list runtime_term) : Prop :=
  Forall2 (fun x t => normal s (LVar x) t) observed terms.

(** Вычислимая проекция использует один нормализатор для всех компонент. *)
Definition project (s : StoreImpl.t) (N : store_normalizes s)
    (observed : list variable) : list runtime_term :=
  map (fun x => NormalFormImplementation.normal_form s N (LVar x)) observed.

(** При нормализуемости хранилища реляционная проекция единственна и равна
    вычисленной. Индукция по списку использует единственность нормальной формы
    для каждого наблюдаемого имени и корректность нормализатора. *)
Lemma projected_answer_project : forall s N observed terms,
    projected_answer s observed terms <-> terms = project s N observed.
Proof.
  intros s N observed terms; split.
  - intro P; induction P; simpl; [reflexivity|].
    unfold project in *; simpl in *; f_equal; auto.
    eapply normal_deterministic; [eassumption|].
    apply NormalFormImplementation.normal_form_correct.
  - intro E; subst terms; unfold project.
    induction observed; simpl; constructor; auto.
    apply NormalFormImplementation.normal_form_correct.
Qed.

(** Нормализуемое хранилище допускает проекцию на любой конечный список. *)
Lemma projected_answer_exists : forall s,
    store_normalizes s -> forall observed, exists terms,
      projected_answer s observed terms.
Proof.
  intros s N observed; induction observed as [|x xs [ts IH]].
  - exists []; constructor.
  - exists (normal_substitution s N x :: ts); constructor; auto.
    apply normal_substitution_correct.
Qed.

(** При [scoped_store] каждая компонента проекции допустима на уровне своей
    переменной: применяем сохранение уровней нормализацией к каждой паре списка. *)
Lemma projected_answer_scoped : forall s observed terms,
    scoped_store s -> projected_answer s observed terms ->
    Forall2 (fun x t => scoped_term (snd x) t) observed terms.
Proof.
  intros s observed terms S P; induction P; constructor; auto.
  eapply normal_preserves_scope; [eassumption|exact S|simpl; lia].
Qed.

(** Список содержит ключи и логические переменные, встречающиеся в видимых
    значениях хранилища; переменные могут повторяться. *)
Definition store_logical_support (s : StoreImpl.t) : list variable :=
  StoreImpl.keys s ++
  flat_map (fun x => match StoreImpl.lookup x s with
                     | Some t => term_logical_support t
                     | None => []
                     end) (StoreImpl.keys s).

Section ModelInterpretation.
  Context (M : kripke_model).

  (** Реализация отождествляет значения ключей и видимых значений. *)
  Definition realizes {B} (rho : valuation M B) (s : StoreImpl.t) : Prop :=
    forall x t, StoreImpl.lookup x s = Some t ->
      logical_value M rho x = eval_runtime M rho t.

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
    intros B rho s N x t L.
    pose proof (normal_substitution_is_model s N x t L) as E.
    simpl. rewrite <- eval_runtime_instance, E; reflexivity.
  Qed.

  (** Нормальная подстановка сохраняет допустимость оценки. *)
  Lemma normalized_admissible : forall B w (rho : valuation M B) s
      (N : store_normalizes s), valuation_in M w rho ->
      valuation_in M w (substituted_valuation M rho (normal_substitution s N)).
  Proof.
    intros B w rho s N V. destruct V as [L [E T]].
    repeat split; simpl; auto.
    intro x; apply eval_runtime_in_domain; repeat split; assumption.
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

  (** Одна допустимая оценка совместно интерпретирует компоненты проекции. *)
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
