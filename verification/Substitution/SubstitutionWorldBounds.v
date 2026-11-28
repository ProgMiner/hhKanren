Require Import Terms TermWorldBounds Store Substitution.Substitution.

(** * Сжатие модели ограниченного хранилища *)

(** Любая модель хранилища, ограниченного старой границей, после сжатия
    остаётся его моделью. Равенство требуется только поточечно на связях. *)
Theorem small_world_store_model : forall old st rho,
  store_below old st -> store_model rho st ->
  store_model (small_world_solution old rho) st.
Proof.
  intros old st rho Bound Model x t Lookup.
  unfold small_world_solution.
  rewrite (Model x t Lookup).
  rewrite (small_world_instance_old old rho t (proj2 (Bound x t Lookup))).
  reflexivity.
Qed.

(** Исходное ограниченное хранилище и scoped-модель всегда допускают малую
    scoped-модель. Утверждение не требует совпадения с исходной моделью и
    не заявляет факторизацию её значений. *)
Corollary small_world_store_has_model : forall old st rho,
  store_below old st -> store_model rho st -> scoped_instance rho ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 st /\
    forall x, ids_below old (rho0 x).
Proof.
  intros old st rho Bound Model Scoped.
  exists (small_world_solution old rho).
  destruct (small_world_solution_wf old rho Scoped) as [S I].
  split; [exact S|]. split.
  - now apply small_world_store_model with (rho := rho).
  - exact I.
Qed.
