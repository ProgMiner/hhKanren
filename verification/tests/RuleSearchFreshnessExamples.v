From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness
  Rule.Search.Freshness.RuleSearchFreshnessSupport.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.
Module RSF := RuleSearchFreshness.

Require Import Rule.Search.Freshness.RuleSearchFreshnessProof.
(** ** Контрпример: [step_fresh_obligation] ложно

    Берём [vs = [(0,0)]], пустой контекст, пустое окружение над
    [Empty_set] и свежее состояние [next_id = 1]. Левый лист [GTrue] даёт
    ответ немедленно; продолжение произведения при этом содержит цель
    [GAtom 0 (LVar (0,0))] с именем из [vs]. Исходное дерево
    [tree_fresh]-корректно (произведение продолжение не проверяет), шаг
    произведения по ответу легален, а возобновлённый лист уже не свеж. *)

Section Counterexample.
  Definition cx_vs : list variable := ((0, 0) :: nil)%list.
  Definition cx_env : environment Empty_set :=
    fun e : Empty_set => match e with end.
  Definition cx_state : state :=
    {| store := StoreImpl.empty; next_id := 1 |}.
  Definition cx_left : RS.search_tree :=
    RS.RLeaf nil cx_env 0 RF.GTrue cx_state.
  Definition cx_k : RS.continuation :=
    {| RS.rcont_context := nil;
       RS.rcont_binders := Empty_set;
       RS.rcont_env := cx_env;
       RS.rcont_level := 0;
       RS.rcont_goal := RF.GAtom 0 (LVar (0, 0)) |}.
  Definition cx_tree : RS.search_tree := RS.RProduct cx_left cx_k.

  (** Левый лист свеж: [vs] ниже границы, хранилище пусто, контекст и
      окружение пусты, [GTrue] свеж. *)
  Lemma cx_left_fresh : tree_fresh cx_vs cx_left.
  Proof.
    split; [|split; [|split; [|split]]].
    - intros v I. cbn in I. destruct I as [<-|[]]. cbn. lia.
    - apply store_absent_empty.
    - constructor.
    - intro b. destruct b.
    - exact I.
  Qed.

  Lemma cx_step1 : RS.step cx_left (RS.RAnswer cx_state) RS.RStop.
  Proof. apply RS.Step_true. Qed.

  Lemma cx_step2 :
    RS.step cx_tree RTick (RS.RRunning (RS.resume cx_k cx_state)).
  Proof. apply (RS.Step_product_answer_stop cx_left cx_k cx_state cx_step1). Qed.

  (** Итог: обязательство в прежней формулировке невыполнимо. *)
  Theorem step_fresh_obligation_false : ~ step_fresh_obligation.
  Proof.
    intro Obl.
    destruct (Obl cx_vs cx_tree RTick
       (RS.RRunning (RS.resume cx_k cx_state)) cx_left_fresh cx_step2)
      as [_ Run].
    destruct Run as [B1 [B2 [B3 [B4 B5]]]].
    exact (B5 (0, 0) (or_introl eq_refl) (or_introl eq_refl)).
  Qed.
End Counterexample.

