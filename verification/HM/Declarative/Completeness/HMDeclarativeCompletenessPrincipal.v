From Stdlib Require Import List.
Import ListNotations.
Require Import HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeTyping
  HM.Declarative.Completeness.HMDeclarativeCompletenessCommon
  HM.W.HMWExecution.

(** * Принципиальные декларативные типы

    Полнота и принципиальность [hm_w_infer] дают декларативную обёртку
    для [HMDeclarativeCompletenessCertificate]. Она покрывает одной схемой
    непустое семейство уже типизированных использований RHS [let]. *)

(** Любое типизируемое выражение имеет декларативный принципиальный тип;
    полнота W даёт результат, а принципиальность W — его свойство. *)
Theorem hm_decl_typable_has_principal :
  forall e g, (exists t, hm_has_type g e t) ->
  exists principal, hm_decl_principal_type g e principal.
Proof.
  intros e g [t Typed].
  destruct (hm_w_infer_complete g e t Typed) as [principal Infer].
  exists principal. now apply hm_w_infer_principal.
Qed.

(** Один принципиальный вывод покрывает любое непустое конечное семейство
    декларативных результатов того же выражения. *)
Theorem hm_decl_finite_common_generalization :
  forall g e types,
  types <> [] ->
  Forall (hm_has_type g e) types ->
  hm_decl_common_types g e types.
Proof.
  intros g e types Nonempty All.
  destruct types as [|first rest]; [contradiction|].
  assert (First : hm_has_type g e first) by (inversion All; assumption).
  destruct (hm_decl_typable_has_principal e g ltac:(exists first; exact First))
    as [principal [Typed Covers]].
  exists principal. split; [exact Typed|].
  intros t Member. apply Covers.
  now apply Forall_forall with (x := t) in All.
Qed.
