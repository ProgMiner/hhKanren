From Stdlib Require Import List.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Unification.UnificationSoundness Unification.UnificationCompleteness
  Unification.UnificationTermination.

(** * Наиболее общее решение конечной системы

    Теперь объединим завершение поиска, исключение отказа при наличии
    решения и общность нормальной подстановки успешного результата.
    Вместе они дают наиболее общее решение совместной конечной системы
    относительно исходного запаса имён, до выделения псевдонимов. *)

(** Пусть счётчик свеж, идентификаторы в уравнениях лежат ниже него,
    а входное хранилище нормализуемо и допустимо по уровням. Если
    уравнения и связи имеют совместное допустимое решение, унификация
    успешна и даёт допустимую подстановку [sigma], удовлетворяющую
    уравнениям и обоим хранилищам. Каждое допустимое исходное решение
    факторизуется через [sigma] на всех именах с идентификатором ниже
    входного счётчика независимо от их уровня. Для каждого решения
    выбирается один допустимый остаток, моделирующий выходное хранилище.
    Граница ограничивает имена, на которых требуется факторизация,
    а не термы в образах сравниваемых решений. *)
Theorem hm_finite_constraints_scoped_principal :
    forall work s,
    fresh_state s -> equations_below (next_id s) work ->
    scoped_store (store s) -> store_normalizes (store s) ->
    (exists rho, scoped_instance rho /\ store_model rho (store s) /\
      equations_model rho work) ->
    exists out sigma,
      unify work s (Some out) /\
      scoped_instance sigma /\ store_model sigma (store out) /\
      store_model sigma (store s) /\ equations_model sigma work /\
      forall rho, store_model rho (store s) -> scoped_instance rho ->
        equations_model rho work ->
        exists residual, scoped_instance residual /\
          store_model residual (store out) /\
          forall x, fst x < next_id s ->
            rho x = subst_logical residual (sigma x).
Proof.
  intros work s Fresh Below Scope Normal [rho [Scoped [Model Equations]]].
  destruct (unify_terminates work s Fresh Normal Below) as [[out|] Run].
  - destruct (unify_scoped_mgu work s out Run Fresh Below Scope Normal)
      as [sigma Principal].
    exists out, sigma. now split.
  - exfalso.
    eapply (unify_none_excludes_scoped_solution work s rho Run Fresh Below
      Model Scoped); exact Equations.
Qed.
