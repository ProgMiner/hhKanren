From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Unification.Unification HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecode
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRelative.

(** * Экземпляры принципиальной схемы и общая оценка окружения

    Декодирование используемых образов даёт конечную подстановку HM.
    Фиксация свободных имён отличает экземпляр одной схемы от
    одновременного изменения всего окружения. *)

(** Конечному списку имён с декодируемыми образами можно конструктивно
    сопоставить конечную HM-подстановку. Вне списка поиск пуст;
    повторения имён не требуют единственности декодирующего свидетеля. *)
Lemma hm_decl_finite_decoded_substitution :
  forall (code : hm_type -> runtime_term) image xs,
  (forall x, In x xs -> exists t, code t = image x) ->
  exists theta,
    (forall x, In x xs ->
      exists t, subst_lookup x theta = Some t /\
        code t = image x) /\
    (forall x, ~ In x xs -> subst_lookup x theta = None).
Proof.
  intros code image xs. induction xs as [|a xs IH]; intros Decode.
  - exists []. simpl. split; [intros x []|auto].
  - destruct (Decode a ltac:(now left)) as [t T].
    destruct (IH ltac:(intros x X; apply Decode; now right))
      as [theta [Present Absent]].
    exists ((a, t) :: theta). split.
    + intros x [E|X].
      * subst x. simpl. rewrite Nat.eqb_refl. exists t. auto.
      * simpl. destruct (Nat.eqb x a) eqn:Equal.
        -- apply Nat.eqb_eq in Equal. subst x. exists t. auto.
        -- now apply Present.
    + intros x Out. simpl.
      assert (Ne : Nat.eqb x a = false).
      { apply Nat.eqb_neq. intro E. apply Out. now left. }
      rewrite Ne. apply Absent. intro X. apply Out. now right.
Qed.

(** Поточечное соответствие образов на свободных именах переносится на весь
    тип, без условий на прочие имена подстановки FOHH. *)
Lemma hm_decl_type_subst_encoded_agree : forall names t theta rho,
  (forall x, In x (type_fv t) ->
    rho (names x) = encode_type names (type_subst theta (TVar x))) ->
  Terms.instance rho (encode_type names t) =
    encode_type names (type_subst theta t).
Proof.
  intros names t. induction t; intros theta rho Agree; simpl in *.
  - apply Agree. now left.
  - reflexivity.
  - reflexivity.
  - unfold tarrow. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
  - unfold tpair. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
Qed.
