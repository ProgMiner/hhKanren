Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Positions.HMPositionsFresh
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.

(** * Непосредственный переход существования к [rule]

    Леммы относятся к индексированному интерфейсу с отдельными входом
    [alpha] и целевой оценкой [rho]. При [forall] вводится жёсткое eigen-имя,
    при [exists] — логическая переменная; свежесть последней формулируется
    относительно канонического входа, а не произвольной целевой оценки.
    Успешный вывод запроса не предполагается. *)

(** В частности, переход всегда существует при scoped целевой оценке:
    можно оставить цель неизменной; это не является ответом запроса. *)
Lemma hm_indexed_exists_direct_rule_identity_target :
    forall B ctx (env : environment B) old level alpha rho
      (q : RF.goal (option B)) n (a : RF.goal (RF.binders n (option B)))
      (d : RF.clause (RF.binders n (option B))) k,
    symbolic_canonical_shape old alpha -> scoped_instance rho ->
    guided_indexed_step
      (Guided_indexed_goal B ctx env old level alpha rho
        (RF.GExists (RF.GRule q n a d k)))
      (Guided_indexed_goal (option B) ctx
        (extend_environment (LVar (old, level)) env) (S old) level
        alpha rho (RF.GRule q n a d k)).
Proof.
  intros. apply GI_exists; auto.
  unfold same_below. auto.
Qed.

(** Любое замкнутое индексированное семейство, содержащее исходную позицию,
    содержит и непосредственный узел [rule] с тем же свежим входом. *)
Lemma hm_indexed_family_exists_direct_rule :
    forall A B ctx (env : environment B) old level alpha rho
      (q : RF.goal (option B)) n (a : RF.goal (RF.binders n (option B)))
      (d : RF.clause (RF.binders n (option B))) k,
    guided_indexed_closed A -> symbolic_canonical_shape old alpha ->
    scoped_instance rho ->
    A (Guided_indexed_goal B ctx env old level alpha rho
      (RF.GExists (RF.GRule q n a d k))) ->
    A (Guided_indexed_goal (option B) ctx
      (extend_environment (LVar (old, level)) env) (S old) level
      alpha rho (RF.GRule q n a d k)) /\
    alpha (old, level) = LVar (old, level).
Proof.
  intros A B ctx env old level alpha rho q n a d k Closed C S Root.
  split.
  - eapply Closed; [exact Root|].
    now apply hm_indexed_exists_direct_rule_identity_target.
  - exact (proj1 (hm_canonical_exists_fresh old level alpha C)).
Qed.

(** Тело настоящей программной клаузы [type_let] после четырёх [DForall].
    Все индексы де Брэйна взяты непосредственно из [HMProgram.v]. *)
Definition hm_indexed_let_body {B} :
    RF.goal (option (option (option (option B)))) :=
  RF.GForall (RF.GExists
    (RF.GRule (typeof v5 v3 v0) 1
      (typeof v6 v4 v0) (binding_fact v2 v0)
      (typeof v4 (hcons v1 v3) v2))).

(** Тело не является новой программой: это буквально подформула исходного
    [type_let], включая типы всех связующих. *)
Lemma hm_indexed_let_body_exact :
    type_let =
    RF.DForall (RF.DForall (RF.DForall (RF.DForall
      (RF.DImplies hm_indexed_let_body hm_typeof
        (args3 (hlet v3 v2) v1 v0))))).
Proof. reflexivity. Qed.
