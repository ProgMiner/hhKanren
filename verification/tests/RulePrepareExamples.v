From Stdlib Require Import List Arith Lia Setoid.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleInstantiation.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module M := Matching.
Module MS := MatchingSoundness.

Require Import Rule.Preparation.RulePreparation.
Require Import tests.RulePrepareTreeHistorical.

(** Эти два регрессионных примера используют прежний обход дерева.
    Примеры действующей подготовки идут отдельным блоком ниже. *)
Section CorrespondenceCounterexamples.

  (** Постоянное окружение для двух вычислительных контрпримеров. *)
  Definition const_env : environment nat := fun _ => Cst 7.

  (** Отличие первого рода от промежуточной формализации: различные
      связанные имена [BVar 0] и [BVar 1] при постоянном окружении
      [env = const_env] дают одинаковые runtime-образы, и
      выделенная переменная [LVar (3, 0)] сопоставляется с общим образом.
      Жёсткий синтаксический разбор листьев [B 0] против [B 1] из
      verification-var2 отклонил бы пару; первичная дисциплина сравнивает
      значения: окружения с инъективными значениями не создают таких
      коллизий, а для формул без собственных связанных имён
      ([inst_tree_binder_free]) окружение вообще не участвует. *)
  Example intermediate_formalization_env_collision :
    inst_tree (B := nat) const_env (RF.GAtom 5 (BVar 0)) =
      Some (GTAtom 5 (Cst 7)) /\
    inst_tree (B := nat) const_env (RF.GAtom 5 (BVar 1)) =
      Some (GTAtom 5 (Cst 7)) /\
    match_tree [(3, 0)] (GTAtom 5 (LVar (3, 0))) (GTAtom 5 (Cst 7))
      StoreImpl.empty = Some (StoreImpl.set (3, 0) (Cst 7) StoreImpl.empty).
  Proof.
    split; [reflexivity|]. split; [reflexivity|].
    cbn [match_tree].
    destruct (Nat.eq_dec 5 5) as [E|E]; [|congruence].
    cbn [M.match_term].
    rewrite StoreImpl.lookup_empty.
    reflexivity.
  Qed.

  (** Отличие второго рода: цель, произошедшая из связанного имени,
      сопоставляется с образцом-выделенной переменной. Лексическая версия
      связывает переменную с корректным runtime-термом [env 0 = Cst 7] и
      успешна — именно так ведёт себя и Python-ориентир ([_match] связывает
      выделенную переменную с образом цели). Проверка
      [runtime_environment] промежуточной формализации отклонила бы такой
      образ, оставляя лист [B]; первичное описание не требует сохранения
      листьев [B] в образах, поскольку сравниваются образы при текущей
      подстановке. *)
  Example intermediate_formalization_flexible_capture :
    inst_tree (B := nat) const_env (RF.GAtom 5 (BVar 0)) =
      Some (GTAtom 5 (Cst 7)) /\
    match_tree [(3, 0)] (GTAtom 5 (LVar (3, 0))) (GTAtom 5 (Cst 7))
      StoreImpl.empty = Some (StoreImpl.set (3, 0) (Cst 7) StoreImpl.empty).
  Proof.
    split; [reflexivity|].
    cbn [match_tree].
    destruct (Nat.eq_dec 5 5) as [E|E]; [|congruence].
    cbn [M.match_term].
    rewrite StoreImpl.lookup_empty.
    reflexivity.
  Qed.

End CorrespondenceCounterexamples.

(** Совпадающие логические константы проходят действительную подготовку
    без добавления связей в подстановку. *)
Example prepare_true_matches : forall B level s
    (S : store_normalizes (store s)) (env : environment B)
    (d : RF.clause B),
  prepare level s S env RF.GTrue 0 RF.GTrue d =
    Some ([], RF.GTrue, d, StoreImpl.empty, s).
Proof. reflexivity. Qed.

(** Ложь сопоставляется синтаксически, хотя дальнейший поиск цели ложен. *)
Example prepare_false_matches : forall B level s
    (S : store_normalizes (store s)) (env : environment B)
    (d : RF.clause B),
  prepare level s S env RF.GFalse 0 RF.GFalse d =
    Some ([], RF.GFalse, d, StoreImpl.empty, s).
Proof. reflexivity. Qed.

(** Различные логические константы не сопоставляются. *)
Example prepare_true_false_mismatch : forall B level s
    (S : store_normalizes (store s)) (env : environment B)
    (d : RF.clause B),
  prepare level s S env RF.GTrue 0 RF.GFalse d = None.
Proof. reflexivity. Qed.

(** Внешнее имя раскрывается, а имя внутреннего квантора сохраняется;
    разрешимое равенство типа внешних имён не требуется. *)
Example close_goal_forall : forall B (env : environment B) (b : B),
  close_goal env
    (RF.GForall (RF.GEq (BVar None) (BVar (Some b)))) =
  RF.GForall (RF.GEq (BVar None) (lift_runtime (env b))).
Proof.
  intros B env b. cbn [close_goal subst_binders_goal Terms.term_fold
    TermBinders.subst_binders_term lift_term_env].
  assert (H : forall t : runtime_term,
      TermBinders.rename_binders_term (@Some Empty_set) t = lift_runtime t).
  { unfold TermBinders.rename_binders_term.
    intros t; induction t as [x|x|x|c|a IHa d IHd]; simpl;
      try reflexivity.
    - destruct x.
    - now rewrite IHa, IHd. }
  now rewrite H.
Qed.

(** Полный вспомогательный сопоставитель проходит под квантором и не
    связывает соответствующее ему имя. *)
Example match_closed_forall : forall B (env : environment B) s
    (S : store_normalizes s),
  match_closed_goals s S env []
    (RF.GForall (RF.GAtom 0 (BVar None)))
    (RF.GForall (RF.GAtom 0 (BVar None))) = Some StoreImpl.empty.
Proof. intros; reflexivity. Qed.

(** Вложенное правило сопоставляется вместе с собственным телескопом
    и программной формулой под квантором. *)
Example match_closed_nested_rule : forall B (env : environment B) s
    (S : store_normalizes s),
  match_closed_goals s S env []
    (RF.GRule RF.GTrue 1 (RF.GAtom 0 (BVar None))
      (RF.DForall (RF.DAtom 1 (BVar None))) RF.GFalse)
    (RF.GRule RF.GTrue 1 (RF.GAtom 0 (BVar None))
      (RF.DForall (RF.DAtom 1 (BVar None))) RF.GFalse) =
  Some StoreImpl.empty.
Proof. intros; reflexivity. Qed.

(** Настоящая подготовка проходит под квантором без выделения связей. *)
Example prepare_forall_matches : forall B level s
    (S : store_normalizes (store s)) (env : environment B)
    (d : RF.clause B),
  prepare level s S env (RF.GForall (RF.GAtom 0 (BVar None))) 0
    (RF.GForall (RF.GAtom 0 (BVar None))) d =
  Some ([], RF.GForall (RF.GAtom 0 (BVar None)), d, StoreImpl.empty, s).
Proof. reflexivity. Qed.

(** Вложенное правило и программная импликация обрабатываются подготовкой. *)
Example prepare_nested_rule_matches : forall B level s
    (S : store_normalizes (store s)) (env : environment B)
    (d : RF.clause B),
  let g := RF.GRule RF.GTrue 1 (RF.GAtom 0 (BVar None))
    (RF.DForall (RF.DImplies RF.GTrue 1 (BVar None))) RF.GFalse in
  prepare level s S env g 0 g d = Some ([], g, d, StoreImpl.empty, s).
Proof. reflexivity. Qed.

(** Сопоставление импликации проходит по программной формуле и цели,
    включая кванторы обеих категорий. *)
Example prepare_implication_matches : forall B level s
    (S : store_normalizes (store s)) (env : environment B)
    (d : RF.clause B),
  let g := RF.GImplies (RF.DForall (RF.DAtom 1 (BVar None)))
    (RF.GExists (RF.GEq (BVar None) (BVar None))) in
  prepare level s S env g 0 g d = Some ([], g, d, StoreImpl.empty, s).
Proof. reflexivity. Qed.

(** Разные связанные позиции не считаются α-эквивалентными. *)
Example prepare_binder_mismatch : forall B level s
    (S : store_normalizes (store s)) (env : environment B)
    (d : RF.clause B),
  prepare level s S env
    (RF.GForall (RF.GForall (RF.GAtom 0 (BVar None)))) 0
    (RF.GForall (RF.GForall (RF.GAtom 0 (BVar (Some None))))) d = None.
Proof. reflexivity. Qed.
