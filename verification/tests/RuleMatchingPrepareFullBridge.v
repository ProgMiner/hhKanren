From Stdlib Require Import List.
Require Import Terms Store Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationFullSpec.

Module RF := RuleFormulas.
Module RP := RulePreparation.

(** Полнота фактической подготовки применяется и к вложенному [rule] с
    квантификаторами и связанными именами; это не ограничение дерева. *)
Example prepare_complete_nested :
  forall level (s : state) (N : store_normalizes (store s))
    (d : RF.clause Empty_set),
  exists vs a' d' sigma s',
    RP.prepare level s N closed_environment
      (RF.GRule RF.GTrue 1 (RF.GAtom 0 (BVar None))
        (RF.DForall (RF.DAtom 1 (BVar None))) RF.GFalse)
      0
      (RF.GRule RF.GTrue 1 (RF.GAtom 0 (BVar None))
        (RF.DForall (RF.DAtom 1 (BVar None))) RF.GFalse)
      d = Some (vs, a', d', sigma, s').
Proof.
  intros level s N d.
  destruct (prepare_full_complete Empty_set level s N closed_environment
    (RF.GRule RF.GTrue 1 (RF.GAtom 0 (BVar None))
      (RF.DForall (RF.DAtom 1 (BVar None))) RF.GFalse)
    0
    (RF.GRule RF.GTrue 1 (RF.GAtom 0 (BVar None))
      (RF.DForall (RF.DAtom 1 (BVar None))) RF.GFalse)
    d (fun x => LVar x)) as [vs [a' [d' [sigma [s' [H _]]]]]].
  - unfold prepare_solution, prepare_pattern, prepare_target.
    split; [intros; reflexivity|reflexivity].
  - exists vs, a', d', sigma, s'. exact H.
Qed.

(** Проверка зависимостей: доказанные мосты не вводят скрытых аксиом. *)
Print Assumptions prepare_wf_normalized_query.
Print Assumptions prepare_allocated_fresh.
Print Assumptions prepare_allocated_fresh_store_values.
Print Assumptions prepare_full_complete.
Print Assumptions prepare_full_minimal.
Print Assumptions prepare_complete_nested.
