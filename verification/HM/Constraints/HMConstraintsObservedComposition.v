From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Unification.Unification
  HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsComposition
  HM.Constraints.HMConstraintsObservation.

(** * Последовательная композиция наблюдательных моделей

    Фактический стек не меняется. Значения назначений являются готовыми
    runtime-термами и не подвергаются повторному применению модели. *)

(** Две таблицы детей дают явно указанную общую таблицу: правая ветвь
    строится над моделью левой. Свежесть правых ID относительно сырых
    уравнений левой ветви сохраняет её решение; граница старых ID
    защищает наблюдательный стек и произвольные общие порты. *)
Theorem hm_observed_compose_sequential :
    forall model bound names frames old a b left right ports,
    scoped_instance model ->
    hm_observed_stack model names frames old ->
    NoDup (hm_assign_ids a) -> NoDup (hm_assign_ids b) ->
    (forall id, In id (hm_assign_ids b) -> ~ In id (hm_assign_ids a)) ->
    Forall (fun xt => bound <= fst (fst xt)) (b ++ a) ->
    Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) (b ++ a) ->
    (forall x, In x (hm_equations_support left) ->
      ~ In (fst x) (hm_assign_ids b)) ->
    (forall x, In x (hm_observed_frames_support frames) -> fst x < bound) ->
    (forall x, In x ports -> fst x < bound) ->
    equations_model (hm_constraint_extend a model) left ->
    equations_model
      (hm_constraint_extend b (hm_constraint_extend a model)) right ->
    scoped_instance (hm_constraint_extend (b ++ a) model) /\
    same_below bound (hm_constraint_extend (b ++ a) model) model /\
    hm_observed_stack (hm_constraint_extend (b ++ a) model) names frames old /\
    equations_model (hm_constraint_extend (b ++ a) model) (left ++ right) /\
    NoDup (hm_assign_ids (b ++ a)) /\
    (forall x, In x ports -> hm_constraint_extend (b ++ a) model x = model x) /\
    (forall x, hm_constraint_extend (b ++ a) model x =
      hm_constraint_extend b (hm_constraint_extend a model) x).
Proof.
  intros model bound names frames old a b left right ports Scoped Stack
    UniqueA UniqueB Disjoint Above Values Fresh FrameBound PortBound Left Right.
  assert (Same : same_below bound (hm_constraint_extend (b ++ a) model) model).
  { now apply hm_constraint_extend_same_below. }
  split.
  - now apply hm_constraint_extend_scoped.
  - split; [exact Same|]. split.
    + eapply hm_observed_stack_change_model; [exact Stack|].
      intros x Member. symmetry. apply Same, FrameBound, Member.
    + split.
      * unfold equations_model in *. apply Forall_app. split.
        -- eapply hm_equations_append_right; eauto.
        -- eapply hm_equations_model_support; [|exact Right].
           intros x Member. symmetry. apply hm_extend_append.
      * split.
        -- now apply hm_assign_ids_append_nodup.
        -- split.
           ++ intros x Member. apply Same, PortBound, Member.
           ++ intros x. apply hm_extend_append.
Qed.
