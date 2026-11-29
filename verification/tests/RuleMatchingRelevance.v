From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparation Rule.Search.RuleSearch
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RP := RulePreparation.

(** * Нерелевантный диагностический отказ

    Этот пример показывает остающуюся избыточность
    [matching_well_formed]: альтернативная ветвь имеет чистое решение, но
    не нужна для ответа, найденного по первой ветви. Диагностика другой
    ветви не препятствует этому ответу. *)

(** Пустое состояние и его сертификат нормализации. *)
Definition relevance_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** В пустом store нет связей, требующих нормализации. *)
Lemma relevance_empty_normal : store_normalizes (store relevance_state).
Proof.
  intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** Запрос [GTrue] не совпадает с образцом [GFalse]. *)
Definition relevance_bad_rule : RF.goal Empty_set :=
  RF.GRule RF.GTrue 0 RF.GFalse (RF.DAtom 0 (Cst 0)) RF.GTrue.

(** Успешная левая альтернатива делает правую необязательной. *)
Definition relevance_root : RF.goal Empty_set :=
  RF.GOr RF.GTrue relevance_bad_rule.

(** В конкретном исполнении ответ выдан до диагностического отказа. *)
Lemma relevance_answer_before_reject :
  exists tr,
  RS.executes (RS.RRunning
    (RS.RLeaf [] closed_environment 0 relevance_root relevance_state)) tr /\
  in_stream (RS.RAnswer relevance_state) tr.
Proof.
  exists (Cons RS.RTick (Cons (RS.RAnswer relevance_state)
    (Cons RS.RTick (Cons RS.RPrepareReject Nil)))).
  split.
  - eapply RS.Executes_step; [apply RS.Step_or|].
    eapply RS.Executes_step.
    + apply RS.Step_sum_stop. apply RS.Step_true.
    + eapply RS.Executes_step; [apply RS.Step_rule_enter|].
      eapply RS.Executes_step.
      * eapply RS.Step_prepare_reject with (S := relevance_empty_normal).
        reflexivity.
      * apply RS.Executes_stop.
  - constructor. constructor.
Qed.

(** При этом даже ослабленная глобальная проверка отвергает исходное
    дерево: чистый перевод необязательного вызова выводится, но его
    фактический matcher возвращает [None]. Это не контрпример полноте при
    согласованном локальном инварианте, а контрпример точности проверки
    релевантности. *)
Lemma relevance_global_condition_too_strong :
  ~ matching_well_formed
    (RS.RLeaf [] closed_environment 0 relevance_root relevance_state).
Proof.
  intro Good.
  set (u := RS.RPrepare [] closed_environment 0 RF.GTrue 0 RF.GFalse
    (RF.DAtom 0 (Cst 0)) RF.GTrue relevance_state).
  assert (Reach : RS.tree_reaches
    (RS.RLeaf [] closed_environment 0 relevance_root relevance_state) u).
  { unfold relevance_root, u.
    eapply RS.Reaches_step; [apply RS.Step_or|].
    eapply RS.Reaches_step.
    - apply RS.Step_sum_stop. apply RS.Step_true.
    - eapply RS.Reaches_step; [apply RS.Step_rule_enter|constructor]. }
  destruct (Good u Empty_set [] closed_environment 0 RF.GTrue 0 RF.GFalse
    (RF.DAtom 0 (Cst 0)) RF.GTrue relevance_state relevance_empty_normal
    Reach (Active_here u) (fun x => LVar x)) as
      [vs [a [d [sigma [prepared H]]]]].
  - apply scoped_identity.
  - intros x t L. rewrite StoreImpl.lookup_empty in L. discriminate.
  - simpl. apply U_and; [constructor|]. apply U_implies. constructor.
  - discriminate H.
Qed.
