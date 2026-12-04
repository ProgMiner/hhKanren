From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics
  Pure.Herbrand.PureHerbrandReflection.
Require Export Pure.Uniform.PureUniform.

(** * Логическая полнота и равномерные выводы

    Следуя Miller et al. (1991), § 4, сначала описываем конечные выводы с
    явными термами-свидетелями, независимо от унификации и планировщика.
    В отличие от статьи, здесь есть встроенное равенство и произвольные
    интерпретации констант и пары: соответствующее расширение теоремы требует
    собственного доказательства. Контекст состоит из лексических замыканий.
    Предпосылка общезначимости квантифицирует по всем моделям Крипке, а не
    только по построенной модели Эрбрана. Последняя используется в
    доказательстве как одна выбранная модель, в которой работает отражение. *)

(** Общезначимость замкнутой цели влечёт конечный равномерный вывод:
    достаточно применить отражение в пустом мире модели Эрбрана. *)
Theorem pure_closed_logical_completeness : forall g,
    closed_goal g -> binder_closed_goal_valid g ->
    uniform 0 0 [] Empty_set closed_environment g.
Proof.
  intros g Closed Valid.
  destruct (herbrand_empty_world 0 0) as [w [Bound [Level Context]]].
  pose (rho := herbrand_root_valuation w).
  assert (R : uniform (hw_bound w) (hw_level w) (hw_context w)
      Empty_set closed_environment g).
  { eapply (proj1 herbrand_reflection_availability); try apply hw_context_ground.
    - apply (proj1 herbrand_ground_closed_formulas Empty_set g 0 Closed).
    - intros [].
    - now rewrite Bound, Level.
    - intros [].
    - apply herbrand_root_valuation_in.
    - split; [apply herbrand_root_eigen_identity|intros []].
    - apply Valid, herbrand_root_valuation_in. }
  now rewrite Bound, Level, Context in R.
Qed.

(** Истина общезначима независимо от структуры модели. *)
Lemma valid_closed_true : binder_closed_goal_valid GTrue.
Proof. intros M w rho V; exact I. Qed.

(** Рефлексивное равенство общезначимо даже в несвободной алгебре. *)
Lemma valid_closed_refl : forall t : runtime_term,
    binder_closed_goal_valid (GEq t t).
Proof. intros t M w rho V; reflexivity. Qed.

(** Конструкторы равномерного вывода непосредственно дают выводы для истины
    и рефлексивного равенства; терм равенства не обязан быть закрытым. *)
Lemma uniform_closed_true : uniform 0 0 [] Empty_set closed_environment GTrue.
Proof. constructor. Qed.

(** Рефлексивное равенство не требует вызова унификатора. *)
Lemma uniform_closed_refl : forall t : runtime_term,
    uniform 0 0 [] Empty_set closed_environment (GEq t t).
Proof. intros; constructor; reflexivity. Qed.
