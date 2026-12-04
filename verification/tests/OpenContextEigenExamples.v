From Stdlib Require Import List.
From Stdlib Require Arith.Cantor.
Import ListNotations.
Require Import Pure.PureSemanticsSolution.
Require Import Terms
  Rule.RuleTranslation Rule.RuleTranslationContext
  HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeTypeCodec
  HM.Declarative.HMDeclarativeKripke.
Require Import
  tests.HMDeclarativeCanonicalContext.

(** Типовой жёсткий лист и ключ окружения имеют одинаковое runtime-имя. *)
Local Definition collision_rigid := TVar (Cantor.to_nat (1, 0)).

(** Логический лист с тем же runtime-именем — другая переменная HM. *)
Local Definition collision_logical := TVar (Cantor.to_nat (0, 0)).

(** В схеме представлен жёсткий свободный лист и связанный логический
    параметр; вторым кадром предоставляется одноимённый свободный лист. *)
Local Definition collision_gamma : hm_env :=
  [Gen [mono collision_rigid] (TArrow collision_logical collision_rigid);
   mono collision_logical].

(** Полиморфная функция принимает [int], а тип второй компоненты берётся
    из собственного мономорфного кадра. *)
Local Definition collision_expr :=
  EPair (EApp (HMDeclarativeSyntax.EVar 0) EInt) (HMDeclarativeSyntax.EVar 1).

(** Ключ, жёсткий результат схемы и независимый логический лист могут
    иметь одинаковую пару числа и уровня. Обе стороны эквивалентности
    используют именно этот контекст, без предварительного переименования. *)
Example hm_open_context_key_type_collision :
  let keys := [(0, 0); (1, 0)] in
  let local := hm_open_context_canonical collision_gamma keys in
  let rho := fun x : variable => @LVar Empty_set x in
  let typ := tpair (Terms.EVar (0, 0)) (LVar (0, 0)) in
  open_solution_valid (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment (RuleTranslation.translate_goal
      (typeof (encode_expr collision_expr) (hm_names keys) typ)) rho /\
  (open_solution_valid (RuleTranslationContext.translate_context (local ++ hm_context))
    closed_environment (RuleTranslation.translate_goal
      (typeof (encode_expr collision_expr) (hm_names keys) typ)) rho ->
   hm_has_type collision_gamma collision_expr
     (TPair collision_rigid collision_logical)).
Proof.
  intros keys local rho typ.
  assert (Rep : hm_open_context_representation rho (hm_names keys)
    local collision_gamma keys).
  { apply hm_open_context_provided_representation.
    - unfold keys. repeat constructor; simpl; intuition discriminate.
    - reflexivity.
    - unfold rho. apply subst_logical_identity.
    - intros x _. unfold rho. apply subst_logical_identity. }
  assert (Eq : Terms.subst_logical rho typ =
    hm_open_eigen_encode_type (TPair collision_rigid collision_logical)).
  { reflexivity. }
  pose proof (hm_open_context_kripke_equivalence local (hm_names keys)
    (encode_expr collision_expr) typ rho collision_gamma
    (TPair collision_rigid collision_logical) keys Rep Eq) as [Left Right].
  split.
  - apply Right. exists collision_expr. split;
      [unfold rho; apply subst_logical_identity|].
    unfold collision_expr. apply HT_Pair.
    + eapply HT_App with (a := TInt); [|constructor].
      eapply HT_Var; [reflexivity|].
      exists [(0, TInt)]. reflexivity.
    + eapply HT_Var; [reflexivity|].
      apply instance_mono. reflexivity.
  - intros Valid. destruct (Left Valid) as [E [Expr Typed]].
    unfold rho in Expr. rewrite subst_logical_identity in Expr.
    apply encode_expr_injective in Expr. now subst E.
Qed.

Print Assumptions hm_open_context_key_type_collision.

(** Нулевой индекс открывает только первую схему декларативного
    окружения. *)
Local Lemma collision_first_instance : forall s rest t,
  hm_has_type (s :: rest) (HMDeclarativeSyntax.EVar 0) t ->
  HMDeclarativeSyntax.instance s t.
Proof.
  intros s rest t Typing. inversion Typing; subst. simpl in *. congruence.
Qed.

(** [let] не может обобщить жёсткий параметр, свободный в Γ, даже когда
    этот параметр совпадает с ключом предоставленного кадра. *)
Example hm_open_context_collision_not_generalized :
  let gamma := [mono collision_rigid] in
  let keys := [(0, 0)] in
  let local := hm_open_context_canonical gamma keys in
  let rho := fun x : variable => @LVar Empty_set x in
  let e := ELet (HMDeclarativeSyntax.EVar 0) (HMDeclarativeSyntax.EVar 0) in
  ~ open_solution_valid
      (RuleTranslationContext.translate_context (local ++ hm_context))
      closed_environment (RuleTranslation.translate_goal
        (typeof (encode_expr e) (hm_names keys) tint)) rho.
Proof.
  intros gamma keys local rho e Valid.
  assert (Rep : hm_open_context_representation rho (hm_names keys)
    local gamma keys).
  { apply hm_open_context_provided_representation.
    - constructor; [intros []|constructor].
    - reflexivity.
    - unfold rho. apply subst_logical_identity.
    - intros x _. unfold rho. apply subst_logical_identity. }
  apply (proj1 (hm_open_context_kripke_equivalence local (hm_names keys)
    (encode_expr e) tint rho gamma TInt keys Rep eq_refl)) in Valid.
  destruct Valid as [E [Expr Typing]].
  unfold rho in Expr. rewrite subst_logical_identity in Expr.
  apply encode_expr_injective in Expr. subst E.
  unfold e, gamma in Typing.
  inversion Typing as [| | | | | |g rhs body a b Rhs Body]; subst.
  apply collision_first_instance, instance_mono in Rhs. subst a.
  apply collision_first_instance in Body. destruct Body as [theta Absurd].
  discriminate Absurd.
Qed.

Print Assumptions hm_open_context_collision_not_generalized.
