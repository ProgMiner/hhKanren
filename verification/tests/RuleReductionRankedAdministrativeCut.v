From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformCut Pure.Uniform.PureUniformBoundedCut
  Pure.Search.PureSearchLifting Rule.RuleTranslation
  Rule.Preparation.RulePreparationSymbolicGeneralization
  tests.RuleReductionRankedConcrete.
Require tests.PureUniformBoundedCutAssumptions.

(** * Устранение неиспользуемых кванторов чистым разрезом

    Эта лемма исследует административные кванторы из конкретного примера,
    но действует для произвольного чистого продолжения и контекста. Она
    показывает перенос выводимости без сохранения высоты; конструкцию
    well-founded сертификата для произвольного [GRule] она не даёт.

    Ключевой частный факт — полная характеристика обратной цепочки для
    [pure_fact count]: она распознаёт только атом [1] с аргументом [Cst 0].
    Контекстный разрез затем заменяет одно такое замыкание другим даже при
    вложенных чистых продолжениях. Это не устранение произвольных
    кванторов произвольной производной. *)

(** Замыкание константного факта под произвольным числом кванторов. *)
Definition administrative_closure (count : nat) : closure :=
  {| closure_binders := Empty_set;
     closure_clause := pure_fact count;
     closure_env := closed_environment |}.

(** Такой факт корректен на любой границе и любом уровне. *)
Lemma administrative_fact_wf :
  forall count B bound level, clause_wf bound level (@pure_fact B count).
Proof.
  induction count as [|count IH]; intros B bound level; simpl.
  - exact I.
  - apply IH.
Qed.

(** Административное замыкание корректно на любой границе. *)
Lemma administrative_closure_wf :
  forall count bound level, closure_wf bound level (administrative_closure count).
Proof.
  intros. split; [intros []|]. apply administrative_fact_wf.
Qed.

(** Независимо от окружения и числа кванторов обратная цепочка выводит
    ровно предикат [1] с аргументом [Cst 0]. *)
Lemma administrative_back_characterization :
  forall count B bound level ctx (env : environment B) p target,
  uniform_back bound level ctx B env (pure_fact count) p target <->
    p = 1 /\ target = Cst 0.
Proof.
  induction count as [|count IH]; intros B bound level ctx env p target; simpl.
  - split.
    + intro U.
      pose proof (PureSearchLifting.uniform_back_fact_observation
        _ _ _ _ _ _ _ _ U) as Obs.
      simpl in Obs. destruct Obs as [P Eq]. split; congruence.
    + intros [-> ->]. apply UB_fact. reflexivity.
  - split.
    + intro U.
      destruct (uniform_back_forall_elim _ _ _ _ _ _ _ _ U) as [w [_ Body]].
      exact (proj1 (IH (option B) bound level ctx
        (extend_environment w env) p target) Body).
    + intro H. eapply UB_forall with (witness := Cst 0).
      * split; [intros i []|exact I].
      * apply (proj2 (IH (option B) bound level ctx
          (extend_environment (Cst 0) env) p target)). exact H.
Qed.

(** Один ряд неиспользуемых кванторов можно заменить другим в любом
    чистом продолжении. Перенос действует на
    любом уровне и не требует совпадения или ограничения высот выводов.
    Контекстный разрез сводит замену к обратной цепочке: по предыдущей
    характеристике обе формулы дают один и тот же атом. *)
Theorem administrative_uniform_replace :
  forall count count' bound level base B (env : environment B) goal,
  uniform bound level (administrative_closure count :: base) B env goal ->
  uniform bound level (administrative_closure count' :: base) B env goal.
Proof.
  intros count count' bound level base B env goal U.
  eapply (PureUniformBoundedCutAssumptions.uniform_replace_above
    bound level (administrative_closure count)
    (administrative_closure count') base).
  - apply administrative_closure_wf.
  - intros bound' level' _ _ prefix C e p t Back.
    cbn [administrative_closure] in Back.
    apply administrative_back_characterization in Back.
    destruct Back as [P Eq]. subst p.
    eapply U_atom with (c := administrative_closure count').
    + apply in_or_app. right. now left.
    + cbn [administrative_closure].
      apply administrative_back_characterization. split; [reflexivity|exact Eq].
  - exact U.
Qed.

(** В частности, любую последовательность таких кванторов можно удалить
    и восстановить, изменяя только соответствующее замыкание в контексте.
    Это эквивалентность выводимости, а не оценка высоты. *)
Corollary administrative_uniform_equiv :
  forall count bound level base B (env : environment B) goal,
  uniform bound level (administrative_closure count :: base) B env goal <->
  uniform bound level (administrative_closure 0 :: base) B env goal.
Proof.
  intros. split; apply administrative_uniform_replace.
Qed.
