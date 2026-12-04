From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Matching.Matching Matching.MatchingCompleteness.

(** * Пустое хранилище и границы контракта сопоставления *)

(** Частный случай полноты для пустого хранилища: никакой согласованности
    связывать не нужно, поскольку пустое хранилище видимых связей не имеет.
    Как и в [matchingF_complete] референса, сопоставление здесь стартует
    с пустой средой; точное утверждение задаётся его предпосылками ниже. *)
Corollary match_term_model_complete_empty : forall bindable a b rho,
    rigid_fix rho bindable ->
    instance_absorbs rho rho ->
    b = subst_logical rho a ->
    exists out, match_term bindable a b StoreImpl.empty = Some out /\
      store_model rho out.
Proof.
  intros bindable a b rho FR ID E.
  apply match_term_model_complete; auto.
  - intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate L.
  - intros x X c L; rewrite StoreImpl.lookup_empty in L; discriminate L.
Qed.

(** Конечный отказ сопоставления совместим с существованием модели: жёсткая
    переменная образца [LVar (0,0)] не совпадает с константой синтаксически,
    поэтому односторонний сопоставитель отказывает, хотя подстановка
    [(0,0) ↦ Cst 1] унифицирует ту же пару и моделирует её. Отказ здесь —
    синтаксический вердикт matching, а не семантическое опровержение. *)
Lemma match_term_none_not_refutation :
  exists bindable a b s,
    match_term bindable a b s = None /\
    exists rho, store_model rho s /\ subst_logical rho a = subst_logical rho b.
Proof.
  exists ([] : list variable), (LVar (0, 0)), (Cst 1), StoreImpl.empty.
  split.
  - cbn [match_term].
    destruct (runtime_term_eq_dec (LVar (0, 0)) (Cst 1)) as [E|E].
    + discriminate E.
    + reflexivity.
  - exists (fun _ => Cst 1); split.
    + intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate L.
    + reflexivity.
Qed.
