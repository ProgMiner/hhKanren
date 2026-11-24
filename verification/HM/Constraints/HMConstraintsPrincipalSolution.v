From Stdlib Require Import List.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Unification.UnificationSoundness Unification.UnificationCompleteness
  Unification.UnificationTermination.

(** * Принципиальность конечных ограничений над полной алгеброй термов

    Этот слой не утверждает, что ограничения уже извлечены из произвольного
    HM-вывода. Он даёт необходимый для такого извлечения общий результат:
    конечная совместная система ограничений и входное хранилище имеют
    принципиальное scoped-решение на всей старой области идентификаторов.
    Данные здесь — конечный список уравнений runtime-термов и состояние;
    свежесть состояния, ограниченность уравнений, scoped-корректность и
    нормализуемость хранилища, а также совместная scoped-модель являются
    гипотезами. Факторизация ограничена старой областью ID и использует
    один остаток для всех уровней. *)

(** Если конечная система уравнений и исходное хранилище имеют совместную
    scoped-модель, сертифицированная унификация успешно строит подстановку,
    через которую факторизуется любая такая модель. Единый остаток работает
    для всех старых идентификаторов и всех их уровней, в том числе для
    переменных окружения. Для уравнений требуется указанная граница ID,
    но образы scoped-моделей не обязаны удовлетворять этой границе и
    могут быть термами полной алгебры FOHH. *)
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
            rho x = instance residual (sigma x).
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
