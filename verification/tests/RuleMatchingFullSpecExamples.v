From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Rule.RuleFormulas
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.MatchingSyntax.RuleMatchingSyntaxFormulas
  Rule.MatchingSyntax.RuleMatchingSyntaxFullSpec.

Module RF := RuleFormulas.
Module S := RuleMatchingSyntax.
Module F := RuleMatchingSyntaxFormulas.
Module Spec := RuleMatchingSyntaxFullSpec.

(** * Проверки границ полной спецификации *)

(** Равенство имён в пустом внешнем контексте. *)
Definition empty_beq : S.eq_dec Empty_set := fun x => match x with end.

(** Имя, на котором проверяется тождественная запись. *)
Definition x : variable := (0, 0).

(** Алгоритм записывает даже тождественный образ. *)
Example identity_creates_binding :
  S.match_goal_full closed_environment empty_beq [x]
    (RF.GAtom 0 (LVar x)) (RF.GAtom 0 (LVar x)) StoreImpl.empty =
  Some (StoreImpl.set x (LVar x) StoreImpl.empty).
Proof.
  unfold S.match_goal_full, S.build_gpair, S.match_gpair, S.env_opening.
  cbn. rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** При этом тождественная подстановка уже решает задачу с пустым носителем:
    минимальность числа записей хранилища в обычном семантическом смысле
    для произвольных входов matcher неверна. Этот пример не описывает
    свежую аллокацию [prepare], поскольку [x] встречается в запросе. *)
Example identity_is_solution :
  Spec.goal_solution closed_environment [x] StoreImpl.empty
    (RF.GAtom 0 (LVar x)) (RF.GAtom 0 (LVar x)) (fun y => LVar y).
Proof.
  split.
  - split; intros; try reflexivity. rewrite StoreImpl.lookup_empty in H0.
    discriminate.
  - reflexivity.
Qed.

(** Захват запрещён: свободное [x] под квантором нельзя сопоставить с его
    локальной связанной переменной. *)
Example bound_variable_cannot_be_image :
  S.match_goal_full closed_environment empty_beq [x]
    (RF.GForall (RF.GAtom 0 (LVar x)))
    (RF.GForall (RF.GAtom 0 (BVar None))) StoreImpl.empty = None.
Proof.
  unfold S.match_goal_full, S.build_gpair, S.match_gpair, S.env_opening.
  cbn. rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** Одинаковые позиции связанного имени под квантором совпадают независимо
    от исходных печатных имён, отсутствующих в этом представлении. *)
Example bound_position_matches :
  S.match_goal_full closed_environment empty_beq []
    (RF.GExists (RF.GAtom 0 (BVar None)))
    (RF.GExists (RF.GAtom 0 (BVar None))) StoreImpl.empty =
  Some StoreImpl.empty.
Proof. reflexivity. Qed.

(** Различные глубины вложенных связующих не отождествляются. *)
Example different_bound_positions_fail :
  S.match_goal_full closed_environment empty_beq []
    (RF.GForall (RF.GExists (RF.GAtom 0 (BVar None))))
    (RF.GForall (RF.GExists (RF.GAtom 0 (BVar (Some None)))))
    StoreImpl.empty = None.
Proof. reflexivity. Qed.

(** Совпадают вложенный [rule], импликация, квантор и истинная цель. *)
Example nested_rule_and_implication :
  S.match_goal_full closed_environment empty_beq []
    (RF.GRule
      (RF.GImplies (RF.DAtom 0 (Cst 1)) RF.GTrue) 1
      (RF.GForall (RF.GAtom 1 (BVar (Some None))))
      (RF.DForall (RF.DAtom 2 (BVar (Some None))))
      RF.GFalse)
    (RF.GRule
      (RF.GImplies (RF.DAtom 0 (Cst 1)) RF.GTrue) 1
      (RF.GForall (RF.GAtom 1 (BVar (Some None))))
      (RF.DForall (RF.DAtom 2 (BVar (Some None))))
      RF.GFalse) StoreImpl.empty = Some StoreImpl.empty.
Proof. reflexivity. Qed.

(** Общая теорема полноты применяется к вложенному [rule] с квантором,
    импликацией, связанной переменной и ложным продолжением. *)
Example nested_rule_complete_from_solution :
  exists out, S.match_goal_full closed_environment empty_beq []
    (RF.GRule
      (RF.GImplies (RF.DAtom 0 (Cst 1)) RF.GTrue) 1
      (RF.GForall (RF.GAtom 1 (BVar (Some None))))
      (RF.DForall (RF.DAtom 2 (BVar (Some None))))
      RF.GFalse)
    (RF.GRule
      (RF.GImplies (RF.DAtom 0 (Cst 1)) RF.GTrue) 1
      (RF.GForall (RF.GAtom 1 (BVar (Some None))))
      (RF.DForall (RF.DAtom 2 (BVar (Some None))))
      RF.GFalse) StoreImpl.empty = Some out.
Proof.
  eapply (proj1 Spec.matching_full_complete _ _ _ _ _ _
    _ (fun y => LVar y)).
  split.
  - split; intros; [reflexivity|].
    rewrite StoreImpl.lookup_empty in H0. discriminate.
  - reflexivity.
Qed.

(** Проверка отсутствия скрытых предположений у основных результатов. *)
Print Assumptions Spec.goal_match_extends.
Print Assumptions Spec.clause_match_extends.
Print Assumptions identity_creates_binding.
Print Assumptions identity_is_solution.
Print Assumptions bound_variable_cannot_be_image.
Print Assumptions Spec.unchanged_formula_occurs.
Print Assumptions Spec.fresh_goal_solution_necessary.
Print Assumptions Spec.allocated_ids_fresh_goal.
Print Assumptions Spec.match_term_full_absent.
Print Assumptions Spec.match_term_full_complete_with_binders.
Print Assumptions Spec.match_term_full_exact_new_domain.
Print Assumptions Spec.pair_domain.
Print Assumptions Spec.pair_sound_after_extension.
Print Assumptions Spec.nat_path_unique.
Print Assumptions Spec.nat_index_pair_inj.
Print Assumptions Spec.shape_transforms.
Print Assumptions Spec.build_shape_complete.
Print Assumptions Spec.solutions_build_pairs.
Print Assumptions Spec.pair_complete.
Print Assumptions Spec.matching_full_sound.
Print Assumptions Spec.matching_full_complete.
Print Assumptions Spec.matching_full_exact_new_domain.
Print Assumptions Spec.fresh_goal_match_domain_lower_bound.
Print Assumptions Spec.fresh_goal_match_no_identity.
Print Assumptions Spec.fresh_goal_match_support.
Print Assumptions Spec.fresh_goal_match_minimal.
Print Assumptions nested_rule_complete_from_solution.
