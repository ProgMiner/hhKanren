From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms HM.Program.HMProgram
  HM.Lexical.HMLexicalHeads.
Require Import HM.Lexical.HMLexicalDerived
  HM.Positions.HMPositionsFrame.
Require Import HM.Lexical.HMLexicalEnvironment.
Require Import Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant
  tests.RuleSearchCompletenessNonIndexedInvariant.
Require Import Rule.Search.Completeness.RuleSearchCompletenessSymbolic
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU.
Require Rule.RuleFormulas.
Require Import Substitution.SubstitutionCanonical.

Module RF := RuleFormulas.

(** * Минимальное семейство лексических переходов для HM *)

(** Подлинное минимальное символическое семейство для фиксированного
    HM-запроса: оно определено через синтаксические переходы, а не через
    существование успешного вывода или ответа. *)
Definition hm_guided_family (e t : runtime_term) old level rho :
    guided_family :=
  guided_lexical_reachable
    (Guided_goal Empty_set hm_context closed_environment old level rho
      (hm_query e t)).

(** Исходный запрос принадлежит этому семейству. *)
Lemma hm_guided_family_root : forall e t old level rho,
    hm_guided_family e t old level rho
      (Guided_goal Empty_set hm_context closed_environment old level rho
        (hm_query e t)).
Proof. intros. constructor. Qed.

(** Семейство замкнуто относительно всех текущих общих переходов. *)
Lemma hm_guided_family_closed : forall e t old level rho,
    guided_family_closed (hm_guided_family e t old level rho).
Proof. intros. apply guided_lexical_reachable_closed. Qed.

(** * Проверки жёстких голов и точной свежести направляющего контракта *)

(** Выбор клаузы не проверяет голову, но переход к телу проверяет её
    совместимость с сохранённым целевым атомом. *)

(** Замыкание исходной клаузы [let] в точности как в [hm_context]. *)
Definition hm_guided_let_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := type_let;
     RF.closure_env := closed_environment |}.

(** Клауза действительно присутствует в неизменённой программе. *)
Lemma hm_guided_let_member : In hm_guided_let_closure hm_context.
Proof. unfold hm_guided_let_closure, hm_context, hm_program. simpl. auto 12. Qed.

(** Лексический переход может выбрать клаузу [let] для атома типизации
    целочисленной константы, сохраняя атом в обратном фокусе. *)
Lemma hm_guided_select_unrelated_let : forall old level rho,
    guided_lexical_step
      (Guided_goal Empty_set hm_context closed_environment old level rho
        (typeof hint hnil tint))
      (Guided_back Empty_set hm_context closed_environment old level rho
        type_let hm_typeof (args3 hint hnil tint)).
Proof.
  intros. apply Guided_select. exact hm_guided_let_member.
Qed.

(** Несовместимость соответствующих раскрытых голов не зависит от
    аргументов [let], окружения или результирующего типа. *)
Lemma hm_guided_int_let_head_mismatch :
    forall (value body env1 env2 ty1 ty2 : runtime_term),
    args3 hint env1 ty1 <> args3 (hlet value body) env2 ty2.
Proof. intros value body env1 env2 ty1 ty2 E. discriminate E. Qed.

(** Замкнутое семейство содержит выбранный фокус вместе с исходной целью;
    для перехода к телу необходимо отдельное равенство голов. *)
Lemma hm_guided_family_requires_unrelated_focus : forall A old level rho,
    guided_family_closed A ->
    A (Guided_goal Empty_set hm_context closed_environment old level rho
      (typeof hint hnil tint)) ->
    A (Guided_back Empty_set hm_context closed_environment old level rho
      type_let hm_typeof (args3 hint hnil tint)).
Proof.
  intros A old level rho Closed Root.
  eapply Closed; [exact Root|apply hm_guided_select_unrelated_let].
Qed.

(** Даже минимальное семейство запроса [int] содержит выбранный фокус
    с целевым атомом; это не утверждает доступность его тела. *)
Lemma hm_guided_int_family_unrelated_focus : forall old level rho,
    hm_guided_family hint tint old level rho
      (Guided_back Empty_set hm_context closed_environment old level rho
        type_let hm_typeof (args3 hint hnil tint)).
Proof.
  intros. eapply Guided_reachable_step.
  - apply Guided_reachable_root.
  - apply hm_guided_select_unrelated_let.
Qed.

(** Каноническая scoped-подстановка, которая использует тот же
    идентификатор на другом уровне, не меняя свежий ключ [(1,0)]. *)
Definition hm_guided_other_level (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 1) then LVar (1, 1) else LVar x.

(** Подстановка допустима и канонична относительно границы [2]. *)
Example hm_guided_other_level_canonical :
    symbolic_canonical_shape 2 hm_guided_other_level.
Proof.
  unfold symbolic_canonical_shape, hm_guided_other_level, scoped_instance.
  repeat split.
  - intros x. destruct (variable_eq_dec x (0, 1)) as [->|N]; simpl; lia.
  - intros x X. destruct (variable_eq_dec x (0, 1)) as [->|N];
      unfold ids_below; simpl; intros i [<-|[]]; simpl in *; lia.
  - intros x X. destruct (variable_eq_dec x (0, 1)) as [E|N].
    + subst x. simpl in X. lia.
    + reflexivity.
  - intros x. destruct (variable_eq_dec x (0, 1)) as [->|N]; simpl.
    + destruct (variable_eq_dec (1, 1) (0, 1)); congruence.
    + destruct (variable_eq_dec x (0, 1)); congruence.
Qed.

(** Свежая пара [(1,0)] отсутствует в старых образах, хотя пара [(1,1)]
    там встречается. Актуальная рамка это корректно допускает. *)
Example hm_guided_other_level_frame :
    (forall x, In x (symbolic_fresh 1 0 1) ->
      hm_guided_other_level x = LVar x) /\
    guided_fresh_frame 1 1 0 hm_guided_other_level.
Proof.
  split.
  - intros x H. simpl in H. destruct H as [<-|[]].
    unfold hm_guided_other_level.
    destruct (variable_eq_dec (1, 0) (0, 1)); congruence.
  - split.
    + intros x H. simpl in H. destruct H as [<-|[]].
      unfold hm_guided_other_level.
      destruct (variable_eq_dec (1, 0) (0, 1)); congruence.
    + intros [id lev] v X V. simpl in X, V.
      destruct V as [<-|[]].
      unfold hm_guided_other_level.
      destruct (variable_eq_dec (id, lev) (0, 1)) as [E|N].
      * simpl. intro H. inversion H.
      * simpl. intro H. inversion H. subst. simpl in X. lia.
Qed.

Print Assumptions hm_marked_keyed_solution.
Print Assumptions hm_marked_back_head.
Print Assumptions hm_marked_heads_solution.
Print Assumptions hm_program_marked_heads.
Print Assumptions hm_program_no_binding_back.
Print Assumptions hm_program_solution_no_binding_back.
Print Assumptions hm_local_marked_keyed.
Print Assumptions hm_let_law_marked_keyed.
Print Assumptions hm_marked_keyed_back.
Print Assumptions hm_marked_keyed_back_other.
Print Assumptions hm_local_solution_no_lookup_or_typeof.
Print Assumptions hm_fresh_key_excludes_old_lookup.
Print Assumptions hm_later_context_cannot_bind_old.
Print Assumptions hm_rule_keyed_substitution.
Print Assumptions hm_rule_keyed_close.
Print Assumptions hm_rule_keyed_close_many.
Print Assumptions hm_rule_keyed_translate.
Print Assumptions hm_symbolic_derived_keyed.
Print Assumptions hm_rule_binder_keyed_substitution.
Print Assumptions hm_rule_binder_keyed_close.
Print Assumptions hm_rule_binder_keyed_close_many.
Print Assumptions hm_rule_binder_keyed_translate.
Print Assumptions hm_rule_binder_keyed_translate_solution.
Print Assumptions hm_symbolic_derived_binder_keyed.
Print Assumptions hm_symbolic_derived_binder_keyed_solution.
Print Assumptions hm_derived_cannot_bind_saved_name.
Print Assumptions hm_symbolic_fresh_shape.
Print Assumptions hm_guided_frame_iff.
Print Assumptions hm_guided_frame_from_old_canonical.
Print Assumptions hm_environment_keyed_back.
Print Assumptions hm_environment_mono_keyed.
Print Assumptions hm_environment_let_law_keyed.
Print Assumptions hm_environment_key_solution.
Print Assumptions hm_environment_let_solution_keyed.
Print Assumptions hm_environment_later_excludes_old.
Print Assumptions guided_actual_query_fresh_frame.
Print Assumptions hm_guided_let_member.
Print Assumptions hm_guided_select_unrelated_let.
Print Assumptions hm_guided_int_let_head_mismatch.
Print Assumptions hm_guided_family_requires_unrelated_focus.
Print Assumptions hm_guided_family_root.
Print Assumptions hm_guided_family_closed.
Print Assumptions hm_guided_int_family_unrelated_focus.
Print Assumptions hm_guided_other_level_canonical.
Print Assumptions hm_guided_other_level_frame.
