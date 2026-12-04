From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Substitution.SubstitutionProjection.
Require Import Terms Kripke Streams Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearchInvariants Unification.Unification.
Require Export Pure.Search.PureSearchSoundness.
Require Import Substitution.SubstitutionSemantics
  Pure.PureUnificationSemantics Pure.PureStoreSemantics.

(** * Корректность проекции ответов поиска

    Что можно сказать об ответе, если наблюдаются не все ключи хранилища?
    Корректность полного ответа предполагает реализацию всего выхода.
    Проекция берёт нормальные формы наблюдаемых имён. Они могут содержать
    общие скрытые имена, поэтому одна оценка интерпретирует их совместно,
    а не отдельно для каждого компонента. Из такой оценки строится
    реализация полного выхода. Чтобы перенести истинность цели обратно
    к исходной оценке, понадобится покрытие имён исходной секвенции. *)

Section RelationalSemantics.
  Context (M : kripke_model).

  Local Notation update_eigen_at := (Kripke.update_eigen_at M).
  Local Notation environment_valuation := (Kripke.environment_valuation M).
  Local Notation closure_valuation := (PureSemanticsContext.closure_valuation M).
  Local Notation forces_closure := (PureSemanticsContext.forces_closure M).
  Local Notation forces_context := (PureSemanticsContext.forces_context M).
  Local Notation environment_valuation_agrees :=
    (Kripke.environment_valuation_agrees M).
  Local Notation forces_context_future := (PureSemanticsContext.forces_context_future M).
  Local Notation formula_support_agrees := (PureSemanticsSupport.formula_support_agrees M).
  Local Notation formula_free_agrees_components :=
    (PureSemanticsSupport.formula_free_agrees_components M).
  Local Notation realizes := (SubstitutionSemantics.realizes M).
  Local Notation projection_holds := (SubstitutionSemantics.projection_holds M).
  Local Notation projection_represents_store :=
    (SubstitutionSemantics.projection_represents_store M).
  Local Notation unify_realizes := (PureUnificationSemantics.unify_realizes M).
  Local Notation equality_answer_sound :=
    (PureUnificationSemantics.equality_answer_sound M).
  Local Notation environment_cons_goal := (PureSemanticsContext.environment_cons_goal M).
  Local Notation environment_cons_clause :=
    (PureSemanticsContext.environment_cons_clause M).
  Local Notation supported_environment_values :=
    (PureSemanticsContext.supported_environment_values M).
  Local Notation supported_context_agrees :=
    (PureSemanticsContext.supported_context_agrees M).
  Local Notation realizes_environment_valuation :=
    (PureStoreSemantics.realizes_environment_valuation M).
  Local Notation supported_store_realizes :=
    (PureStoreSemantics.supported_store_realizes M).
  Local Notation lifted_valuation := (PureStoreSemantics.lifted_valuation M).
  Local Notation lifted_valuation_realizes :=
    (PureStoreSemantics.lifted_valuation_realizes M).
  Local Notation lifted_valuation_in := (PureStoreSemantics.lifted_valuation_in M).
  Local Notation lifted_runtime_low := (PureStoreSemantics.lifted_runtime_low M).
  Local Notation lifted_formula_agrees :=
    (PureStoreSemantics.lifted_formula_agrees M).
  Local Notation lifted_context := (PureStoreSemantics.lifted_context M).

  (** ** От проекции к реализации выходного хранилища *)

  (** Теорема о проекции. Если проекция выхода истинна при исходной
      оценке, существует одна допустимая оценка, реализующая весь выход
      и согласная с исходной на всех eigen-переменных и наблюдаемых
      логических переменных. В этой оценке истинность контекста влечёт
      реализацию входа и истинность цели. Отдельно устанавливаются
      корректность выхода и допустимость каждого терма проекции
      на уровне соответствующей наблюдаемой переменной. *)
  Theorem executes_projected_answer_sound :
    forall B d (env : environment B) level g s trace out w
      (rho : valuation M Empty_set) observed terms,
      leaf_wf d env level g s ->
      executes (Running (Leaf d env level g s)) trace ->
      in_stream (Answer out) trace ->
      projected_answer (store out) observed terms ->
      projection_holds w rho observed terms ->
      state_wf out /\
      Forall2 (fun x t => scoped_term (snd x) t) observed terms /\
      exists r : valuation M Empty_set,
        valuation_in M w r /\ realizes r (store out) /\
        (forall z, eigen_value M rho z = eigen_value M r z) /\
        (forall x, In x observed ->
          logical_value M rho x = logical_value M r x) /\
        (forces_context w r d -> realizes r (store s) /\
          forces_goal M w (environment_valuation r env) g).
  Proof.
    intros B d env level g s trace out w rho observed terms W Ex In P H.
    destruct (executes_answer_reaches trace out In _ Ex)
      as [u [next [Reach Step]]].
    destruct (leaf_answer_sound M B d env level g s u out next W Reach Step)
      as [Out Den].
    destruct Out as [Fresh [N Scope]].
    split; [exact (conj Fresh (conj N Scope))|].
    split; [eapply projected_answer_scoped; eauto|].
    destruct (proj1 (projection_represents_store Empty_set w rho
      (store out) N observed terms P) H) as [r [V [R [E A]]]].
    exists r; split; [exact V|]. split; [exact R|].
    split; [exact E|]. split; [exact A|].
    intro C. destruct (Den w r V R) as [Old Goal]; auto.
  Qed.

  (** ** Перенос корректности на исходную оценку *)

  (** Истинность цели в исходной оценке. Наблюдаемые имена должны
      покрывать логические имена цели, использованных ею значений
      окружения и контекста. Допустимость исходной оценки и истинность
      контекста проверяются явно; реализовывать выход этой оценке
      по-прежнему не нужно. *)
  Corollary executes_projected_answer_sound_at_input :
    forall B d (env : environment B) level g s trace out w
      (rho : valuation M Empty_set) observed terms,
      leaf_wf d env level g s ->
      executes (Running (Leaf d env level g s)) trace ->
      in_stream (Answer out) trace ->
      projected_answer (store out) observed terms ->
      projection_holds w rho observed terms -> valuation_in M w rho ->
      List.incl (goal_logical_support g) observed ->
      environment_support_in env (goal_binder_support g) observed ->
      context_support_in d observed ->
      forces_context w rho d ->
      state_wf out /\
      Forall2 (fun x t => scoped_term (snd x) t) observed terms /\
      forces_goal M w (environment_valuation rho env) g.
  Proof.
    intros B d env level g s trace out w rho observed terms W Ex In P H V
      GS ES CS C.
    destruct (executes_projected_answer_sound B d env level g s trace out w
      rho observed terms W Ex In P H) as [Out [Scope [r [RV [R [E [A Den]]]]]]].
    split; [exact Out|]. split; [exact Scope|].
    assert (C' : forces_context w r d).
    { eapply supported_context_agrees; eauto. }
    destruct (Den C') as [_ Goal].
    assert (Agree : goal_free_agrees M (environment_valuation rho env)
      (environment_valuation r env) g).
    { eapply (proj1 formula_support_agrees) with (observed := observed);
        simpl; eauto. }
    assert (Bnd : forall b, List.In b (goal_binder_support g) ->
      bound_value M (environment_valuation rho env) b =
      bound_value M (environment_valuation r env) b).
    { simpl; eapply supported_environment_values; eauto. }
    apply (proj2 (proj1 (binder_support_semantics M) _ g w
      (environment_valuation rho env) (environment_valuation r env)
      Agree Bnd)); exact Goal.
  Qed.

  (** Если дополнительно наблюдаются логические имена входного хранилища,
      к истинности цели в исходной оценке добавляется и реализация входа.
      Оба свойства переносятся из общей реализации-свидетеля по спискам имён. *)
  Corollary executes_projected_answer_sound_with_input_store :
    forall B d (env : environment B) level g s trace out w
      (rho : valuation M Empty_set) observed terms,
      leaf_wf d env level g s ->
      executes (Running (Leaf d env level g s)) trace ->
      in_stream (Answer out) trace ->
      projected_answer (store out) observed terms ->
      projection_holds w rho observed terms -> valuation_in M w rho ->
      List.incl (store_logical_support (store s)) observed ->
      List.incl (goal_logical_support g) observed ->
      environment_support_in env (goal_binder_support g) observed ->
      context_support_in d observed -> forces_context w rho d ->
      state_wf out /\
      Forall2 (fun x t => scoped_term (snd x) t) observed terms /\
      realizes rho (store s) /\
      forces_goal M w (environment_valuation rho env) g.
  Proof.
    intros B d env level g s trace out w rho observed terms W Ex In P H V
      SS GS ES CS C.
    destruct (executes_projected_answer_sound B d env level g s trace out w
      rho observed terms W Ex In P H) as [Out [Scope [r [RV [R [E [A Den]]]]]]].
    assert (C' : forces_context w r d).
    { eapply supported_context_agrees; eauto. }
    destruct (Den C') as [Old Goal].
    split; [exact Out|]. split; [exact Scope|]. split.
    - eapply supported_store_realizes; eauto.
    - assert (Agree : goal_free_agrees M (environment_valuation rho env)
        (environment_valuation r env) g).
      { eapply (proj1 formula_support_agrees) with (observed := observed);
          simpl; eauto. }
      assert (Bnd : forall b, List.In b (goal_binder_support g) ->
        bound_value M (environment_valuation rho env) b =
        bound_value M (environment_valuation r env) b).
      { simpl; eapply supported_environment_values; eauto. }
      apply (proj2 (proj1 (binder_support_semantics M) _ g w
        (environment_valuation rho env) (environment_valuation r env)
        Agree Bnd)); exact Goal.
  Qed.
End RelationalSemantics.
