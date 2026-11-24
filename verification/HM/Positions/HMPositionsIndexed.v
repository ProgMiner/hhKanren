From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram
  HM.Positions.HMPositionsFresh
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Непосредственный переход существования к [rule]

    Леммы относятся к индексированному интерфейсу с отдельными входом
    [alpha] и целевой оценкой [rho]. Семейство ниже — замыкание корневой
    позиции относительно допустимых символических шагов, а не множество
    успешных ответов. При [forall] вводится жёсткое eigen-имя, при
    [exists] — логическая переменная; свежесть последней формулируется
    относительно канонического входа, а не произвольной целевой оценки.
    Успешный вывод запроса не предполагается. *)

(** Любое допустимое уточнение цели порождает переход [exists] к
    непосредственно вложенному [rule], причём вход [alpha] не изменяется.
    Новая переменная свежа относительно старых образов на всех уровнях. *)
Theorem hm_indexed_exists_direct_rule :
    forall B ctx (env : environment B) old level alpha rho rho'
      (q : RF.goal (option B)) n (a : RF.goal (RF.binders n (option B)))
      (d : RF.clause (RF.binders n (option B))) k,
    symbolic_canonical_shape old alpha ->
    scoped_instance rho' -> same_below old rho rho' ->
    (forall x, x <> (old, level) -> rho' x = rho x) ->
    guided_indexed_step
      (Guided_indexed_goal B ctx env old level alpha rho
        (RF.GExists (RF.GRule q n a d k)))
      (Guided_indexed_goal (option B) ctx
        (extend_environment (LVar (old, level)) env) (S old) level
        alpha rho' (RF.GRule q n a d k)) /\
    symbolic_canonical_shape (S old) alpha /\
    alpha (old, level) = LVar (old, level) /\
    (forall x, fst x < old -> ~ In old (term_ids (alpha x))).
Proof.
  intros B ctx env old level alpha rho rho' q n a d k C S Same Frame.
  split.
  - now apply GI_exists.
  - destruct (hm_canonical_exists_fresh old level alpha C) as [Fresh [Old _]].
    destruct (hm_canonical_exists_environment B env old level alpha C)
      as [Canonical _].
    auto.
Qed.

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

(** Наименьшее семейство символических потомков фиксированного запроса HM.
    Оно задаётся переходами, а не успешными выводами или их сертификатами. *)
Inductive hm_indexed_reachable (root : guided_indexed_position) :
    guided_indexed_position -> Prop :=
| hm_indexed_root : hm_indexed_reachable root root
| hm_indexed_step : forall parent child,
    hm_indexed_reachable root parent -> guided_indexed_step parent child ->
    hm_indexed_reachable root child.

(** Исходная секвенция HM служит корнем минимального семейства. *)
Definition hm_indexed_family (e t : runtime_term) old level alpha rho :
    guided_indexed_family :=
  hm_indexed_reachable
    (Guided_indexed_goal Empty_set hm_context closed_environment old level
      alpha rho (hm_query e t)).

(** Корень принадлежит семейству без предположений о выводимости. *)
Lemma hm_indexed_family_root : forall e t old level alpha rho,
    guided_indexed_root (hm_indexed_family e t old level alpha rho)
      Empty_set hm_context closed_environment old level alpha rho (hm_query e t).
Proof. intros. constructor. Qed.

(** Минимальное семейство замкнуто относительно всех индексированных
    символических переходов, включая возможные ответы и уточнения. *)
Lemma hm_indexed_family_closed : forall e t old level alpha rho,
    guided_indexed_closed (hm_indexed_family e t old level alpha rho).
Proof. unfold guided_indexed_closed. intros. eapply hm_indexed_step; eauto. Qed.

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

(** После eigen-квантора и непосредственно следующего существования
    настоящий узел [let] использует для типа RHS свежую логическую
    переменную. Эти два административных перехода не изменяют [alpha]. *)
Theorem hm_indexed_let_fresh_rhs :
    forall B ctx
      (env : environment (option (option (option (option B)))))
      old level alpha rho,
    symbolic_canonical_shape old alpha -> scoped_instance rho ->
    let env1 := extend_environment (EVar (old, S level)) env in
    let env2 := extend_environment (LVar (S old, S level)) env1 in
    guided_indexed_step
      (Guided_indexed_goal _ ctx env old level alpha rho hm_indexed_let_body)
      (Guided_indexed_goal _ ctx env1 (S old) (S level) alpha rho
        (RF.GExists
          (RF.GRule (typeof v5 v3 v0) 1
            (typeof v6 v4 v0) (binding_fact v2 v0)
            (typeof v4 (hcons v1 v3) v2)))) /\
    guided_indexed_step
      (Guided_indexed_goal _ ctx env1 (S old) (S level) alpha rho
        (RF.GExists
          (RF.GRule (typeof v5 v3 v0) 1
            (typeof v6 v4 v0) (binding_fact v2 v0)
            (typeof v4 (hcons v1 v3) v2))))
      (Guided_indexed_goal _ ctx env2 (S (S old)) (S level) alpha rho
        (RF.GRule (typeof v5 v3 v0) 1
          (typeof v6 v4 v0) (binding_fact v2 v0)
          (typeof v4 (hcons v1 v3) v2))) /\
    alpha (S old, S level) = LVar (S old, S level) /\
    (forall x, fst x < S old ->
      ~ In (S old) (term_ids (alpha x))).
Proof.
  intros B ctx env old level alpha rho Canon Scope. cbn zeta.
  assert (Canon1 : symbolic_canonical_shape (S old) alpha).
  { apply (symbolic_canonical_shape_bound_mono old (S old) alpha); auto. }
  split.
  - apply GI_forall.
  - split.
    + now apply hm_indexed_exists_direct_rule_identity_target.
    + destruct (hm_canonical_exists_fresh (S old) (S level) alpha Canon1)
        as [Fresh [Old _]].
      auto.
Qed.
