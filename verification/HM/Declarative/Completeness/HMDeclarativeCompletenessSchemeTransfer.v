From Stdlib Require Import List.
Import ListNotations.
Require Import HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeTyping HM.Declarative.HMDeclarativeSubstitution.

(** * Перенос продолжения при усилении доступной схемы

    Этот переход позволяет заменить схему одного использования [let]
    общей принципиальной схемой правой части. *)

(** Если новая схема допускает все экземпляры старой, декларативный вывод
    продолжения переносится на неё без изменения выражения, результата или
    остальных кадров. Свободные переменные схем могут различаться:
    корректность вложенных [let] обеспечивается общей теоремой переноса,
    а не предположением об одинаковых множествах свободных имён. *)
Theorem hm_decl_body_more_general_scheme :
  forall g body result old_scheme new_scheme,
  (forall t, instance old_scheme t -> instance new_scheme t) ->
  hm_has_type (old_scheme :: g) body result ->
  hm_has_type (new_scheme :: g) body result.
Proof.
  intros g body result old_scheme new_scheme More Derivation.
  assert (Head : scheme_transfer [] old_scheme new_scheme).
  { intros theta. rewrite transfer_type_empty. apply More.
    exists theta. reflexivity. }
  assert (Tail : typing_transfer_env (fun x => x) [] g g).
  { intros x s Lookup. exists s. split; [exact Lookup|].
    apply scheme_transfer_refl. }
  assert (Full : typing_transfer_env (fun x => x) []
    (old_scheme :: g) (new_scheme :: g)).
  { intros [|x] s Lookup.
    - simpl in Lookup. inversion Lookup; subst. exists new_scheme. auto.
    - simpl in Lookup. destruct (Tail x s Lookup) as [v [V Transfer]].
      exists v. simpl. auto. }
  pose proof (hm_typing_transfer (old_scheme :: g) body result Derivation
    (new_scheme :: g) (fun x => x) [] Full)
    as Transfer.
  rewrite expr_rename_identity, type_subst_empty in Transfer. exact Transfer.
Qed.
