From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Unification.Unification HM.Program.HMProgram
  HM.Constraints.HMConstraintsComposition
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  Rule.Search.Freshness.RuleSearchFreshness.

(** * Сортировка уравнений и неподвижность типового кода

    Оба результата проверяют только те образы модели, которые видны
    в конечных уравнениях или целевом типе. Они не требуют сортировки
    всей подстановки. *)

(** Сортировка образов только на конечной поддержке системы достаточна для
    сортировки обеих сторон всех её инстанцированных уравнений. *)
Lemma hm_decl_normalization_work_images_sorted : forall work pi,
  hm_decl_layout_work_sorted work ->
  (forall x, In x (hm_equations_support work) ->
    hm_type_code (fun _ => False) (pi x)) ->
  Forall (fun ab =>
    hm_type_code (fun _ => False) (Terms.subst_logical pi (fst ab)) /\
    hm_type_code (fun _ => False) (Terms.subst_logical pi (snd ab))) work.
Proof.
  intros work pi Work Support.
  apply Forall_forall. intros [a b] Member.
  assert (Sorted : hm_type_code (fun _ => False) a /\
                   hm_type_code (fun _ => False) b).
  { apply Forall_forall with (x := (a, b)) in Work; [exact Work|exact Member]. }
  destruct Sorted as [A B]. split.
  - eapply hm_type_code_instance; [exact A|]. intros x Occ. apply Support.
    unfold hm_equations_support. apply in_flat_map. exists (a, b).
    split; [exact Member|]. simpl. apply in_or_app. left.
    now apply Terms.runtime_support_occurs.
  - eapply hm_type_code_instance; [exact B|]. intros x Occ. apply Support.
    unfold hm_equations_support. apply in_flat_map. exists (a, b).
    split; [exact Member|]. simpl. apply in_or_app. right.
    now apply Terms.runtime_support_occurs.
Qed.

(** Если коды всех свободных имён типа неподвижны, неподвижен весь код
    типа; другие образы модели остаются произвольными. *)
Lemma hm_decl_normalization_type_fixed : forall names target pi,
  (forall x, In x (type_fv target) -> pi (names x) = LVar (names x)) ->
  Terms.subst_logical pi (encode_type names target) = encode_type names target.
Proof.
  intros names target pi Fixed.
  rewrite (encode_type_instance_agree names target [] [] pi).
  - apply f_equal. apply instantiate_type_empty.
  - intros x X. simpl. now apply Fixed.
Qed.
