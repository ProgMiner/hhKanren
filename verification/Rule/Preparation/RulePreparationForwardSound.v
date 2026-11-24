From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureSemantics
  Matching.Matching Rule.RuleFormulas Rule.RuleTranslation Rule.RuleGuard
  Rule.RuleInstantiation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RG := RuleGuard.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.

(** * Семантические свойства для локального forward-шага

    Нормализация и подстановка сохраняют истинность, а телескопический
    закон применяется к одной и той же инстанциации посылки и заключения.
    Опровергнутые условия и недоказанный кандидат вынесены в тесты. *)

Section Semantics.
  Context (M : kripke_model).

  (** Оценка, изменённая подстановкой [σX]: свободные логические значения
      заменяются значениями образов, eigen- и связанные значения
      сохраняются. Это семантический двойник [sigma_subst_goal]. *)
  Definition sigma_valuation {B} (rho : valuation M B)
      (sigma : variable -> runtime_term) : valuation M B :=
    {| logical_value := fun x => eval_runtime M rho (sigma x);
       eigen_value := eigen_value M rho;
       bound_value := bound_value M rho |}.

  (** Согласие оценок на свободных компонентах переносит реализацию
      хранилища: [realizes] зависит только от логических значений и
      [eval_runtime]. *)
  Lemma realizes_agree : forall B C (rho : valuation M B)
      (sigma : valuation M C) s,
    (forall x, logical_value M sigma x = logical_value M rho x) ->
    (forall x, eigen_value M sigma x = eigen_value M rho x) ->
    SubstitutionSemantics.realizes M rho s ->
    SubstitutionSemantics.realizes M sigma s.
  Proof.
    intros B C rho sigma s L E R y t Lu.
    rewrite (eval_runtime_logical_agrees M C B sigma rho t L E).
    rewrite (L y).
    exact (R y t Lu).
  Qed.

  (** Расширение оценки новым связанным значением не меняет реализацию
      хранилища. *)
  Lemma realizes_extend : forall B (rho : valuation M B) s x,
    SubstitutionSemantics.realizes M rho s ->
    SubstitutionSemantics.realizes M (extend M x rho) s.
  Proof.
    intros B rho s x R.
    apply (realizes_agree B (option B) rho (extend M x rho) s).
    - intros y; reflexivity.
    - intros y; reflexivity.
    - exact R.
  Qed.

  (** Свободные компоненты [binders_valuation] не меняются. *)
  Lemma binders_valuation_logical : forall B n (f : nat -> individual M)
      (rho : valuation M B) x,
    logical_value M (RT.binders_valuation M n f rho) x = logical_value M rho x.
  Proof.
    intros B n; induction n as [|n IHn]; intros f rho x;
      cbn [RT.binders_valuation]; [reflexivity|].
    simpl. apply IHn.
  Qed.

  (** Eigen-компонента [binders_valuation] не меняется. *)
  Lemma binders_valuation_eigen : forall B n (f : nat -> individual M)
      (rho : valuation M B) x,
    eigen_value M (RT.binders_valuation M n f rho) x = eigen_value M rho x.
  Proof.
    intros B n; induction n as [|n IHn]; intros f rho x;
      cbn [RT.binders_valuation]; [reflexivity|].
    simpl. apply IHn.
  Qed.

  (** Реализация хранилища сохраняется при переходе к [binders_valuation]. *)
  Lemma realizes_binders : forall B n (f : nat -> individual M)
      (rho : valuation M B) s,
    SubstitutionSemantics.realizes M rho s ->
    SubstitutionSemantics.realizes M (RT.binders_valuation M n f rho) s.
  Proof.
    intros B n f rho s R.
    apply (realizes_agree B (RT.RF.binders n B)
      rho (RT.binders_valuation M n f rho) s).
    - apply binders_valuation_logical.
    - apply binders_valuation_eigen.
    - exact R.
  Qed.

  (** Нормализация терма сохраняет его значение в любой модели хранилища:
      числитель — [normal_realizes], знаменатель — индукция по терму. *)
  Lemma norm_term_eval : forall s (S : store_normalizes s) B (t : term B)
      (rho : valuation M B),
    SubstitutionSemantics.realizes M rho s ->
    eval M rho (RP.norm_term s S t) = eval M rho t.
  Proof.
    intros s S B t. induction t as [x|x|b|c|a IHa b IHb];
      intros rho R; cbn [RP.norm_term]; try reflexivity.
    - rewrite RI.eval_lift_runtime. unfold RP.norm_var.
      exact (eq_sym (normal_realizes M B rho s (LVar x)
        (normal_form s S (LVar x)) (normal_form_correct s S (LVar x)) R)).
    - cbn [eval]. rewrite (IHa rho R), (IHb rho R). reflexivity.
  Qed.

  (** Нормализация целей и программных формул сохраняет истинность при
      любой реализации хранилища. Доказательство — взаимная индукция;
      кванторы и телескоп [GRule] используют сохранение реализации
      расширениями оценок и [binders_valuation]. *)
  Theorem norm_rule_forces :
    (forall B (g : RF.goal B) s (S : store_normalizes s) w
        (rho : valuation M B),
      SubstitutionSemantics.realizes M rho s ->
      (RT.rule_forces_goal M w rho (RP.norm_goal s S g) <->
       RT.rule_forces_goal M w rho g)) /\
    (forall B (d : RF.clause B) s (S : store_normalizes s) w
        (rho : valuation M B),
      SubstitutionSemantics.realizes M rho s ->
      (RT.rule_forces_clause M w rho (RP.norm_clause s S d) <->
       RT.rule_forces_clause M w rho d)).
  Proof.
    apply RF.formula_mutual_ind.
    - intros B p u s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal].
      now rewrite (norm_term_eval s S B u rho R).
    - intros B a b s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal].
      now rewrite !(norm_term_eval s S B _ rho R).
    - intros B s S w rho R. cbn [RP.norm_goal RT.rule_forces_goal]. tauto.
    - intros B s S w rho R. cbn [RP.norm_goal RT.rule_forces_goal]. tauto.
    - intros B a IHa b IHb s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal]. split.
      + intros [H1 H2]. split.
        * exact (proj1 (IHa s S w rho R) H1).
        * exact (proj1 (IHb s S w rho R) H2).
      + intros [H1 H2]. split.
        * exact (proj2 (IHa s S w rho R) H1).
        * exact (proj2 (IHb s S w rho R) H2).
    - intros B a IHa b IHb s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal]. split.
      + intros [H1|H2].
        * left. exact (proj1 (IHa s S w rho R) H1).
        * right. exact (proj1 (IHb s S w rho R) H2).
      + intros [H1|H2].
        * left. exact (proj2 (IHa s S w rho R) H1).
        * right. exact (proj2 (IHb s S w rho R) H2).
    - intros B a IHa s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal]. split.
      + intros [x [Dx G]]. exists x; split; [exact Dx|].
        exact (proj1 (IHa s S w (extend M x rho) (realizes_extend B rho s x R)) G).
      + intros [x [Dx G]]. exists x; split; [exact Dx|].
        exact (proj2 (IHa s S w (extend M x rho) (realizes_extend B rho s x R)) G).
    - intros B a IHa s S w rho R.
      cbn [RP.norm_goal RT.rule_forces_goal]. split;
        intros H v x F D.
      + exact (proj1 (IHa s S v (extend M x rho) (realizes_extend B rho s x R))
          (H v x F D)).
      + exact (proj2 (IHa s S v (extend M x rho) (realizes_extend B rho s x R))
          (H v x F D)).
    - intros B d IHd a IHa s S w rho R.
      cbn [RP.norm_goal RP.norm_clause RT.rule_forces_goal
        RT.rule_forces_clause]. split; intros H v F D.
      + exact (proj1 (IHa s S v rho R)
          (H v F (proj2 (IHd s S v rho R) D))).
      + exact (proj2 (IHa s S v rho R)
          (H v F (proj1 (IHd s S v rho R) D))).
    - intros B q IHq n a IHa d IHd k IHk s S w rho R.
      cbn [RP.norm_goal RP.norm_clause RT.rule_forces_goal
        RT.rule_forces_clause]. split.
      + intros [Q H]. split.
        * exact (proj1 (IHq s S w rho R) Q).
        * intros v F L. apply (proj1 (IHk s S v rho R)). apply H;
            [exact F|].
          intros u f Fu Du A.
          exact (proj2 (IHd s S u (RT.binders_valuation M n f rho)
            (realizes_binders B n f rho s R))
            (L u f Fu Du (proj1 (IHa s S u
              (RT.binders_valuation M n f rho)
              (realizes_binders B n f rho s R)) A))).
      + intros [Q H]. split.
        * exact (proj2 (IHq s S w rho R) Q).
        * intros v F L. apply (proj2 (IHk s S v rho R)). apply H;
            [exact F|].
          intros u f Fu Du A.
          exact (proj1 (IHd s S u (RT.binders_valuation M n f rho)
            (realizes_binders B n f rho s R))
            (L u f Fu Du (proj2 (IHa s S u
              (RT.binders_valuation M n f rho)
              (realizes_binders B n f rho s R)) A))).
    - intros B p u s S w rho R.
      cbn [RP.norm_clause RT.rule_forces_clause].
      now rewrite (norm_term_eval s S B u rho R).
    - intros B g IHg p u s S w rho R.
      cbn [RP.norm_clause RT.rule_forces_clause].
      rewrite (norm_term_eval s S B u rho R). split; intros H v F G.
      + exact (H v F (proj2 (IHg s S v rho R) G)).
      + exact (H v F (proj1 (IHg s S v rho R) G)).
    - intros B d IHd s S w rho R.
      cbn [RP.norm_clause RT.rule_forces_clause]. split;
        intros H v x F D.
      + exact (proj1 (IHd s S v (extend M x rho) (realizes_extend B rho s x R))
          (H v x F D)).
      + exact (proj2 (IHd s S v (extend M x rho) (realizes_extend B rho s x R))
          (H v x F D)).
    - intros B d IHd e IHe s S w rho R.
      cbn [RP.norm_clause RT.rule_forces_clause]. split;
        intros [H1 H2]; split.
      + exact (proj1 (IHd s S w rho R) H1).
      + exact (proj1 (IHe s S w rho R) H2).
      + exact (proj2 (IHd s S w rho R) H1).
      + exact (proj2 (IHe s S w rho R) H2).
  Qed.

  (** ** Семантика подстановки [σX]

      Подстановка [sigma_subst_goal] заменяет логические листья их образами
      и не трогает связанные имена; её семантический двойник —
      [sigma_valuation]. *)

  (** Значение подставленного терма равно значению исходного терма при
      оценке, изменённой подстановкой. *)
  Lemma solution_term_eval : forall B (t : term B)
      (sigma : variable -> runtime_term) (rho : valuation M B),
    eval M rho (solution_term sigma t) =
    eval M (sigma_valuation rho sigma) t.
  Proof.
    intros B t; induction t as [x|x|b|c|a IHa b IHb];
      intros sigma rho; cbn [solution_term eval sigma_valuation].
    - apply eval_lift_runtime.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - rewrite IHa, IHb. reflexivity.
  Qed.

  (** Расширение оценки новым связанным значением коммутирует с
      [sigma_valuation] (подстановка не меняет связанных имён). *)
  Lemma sigma_valuation_extend : forall B (rho : valuation M B)
      (sigma : variable -> runtime_term) x,
    sigma_valuation (extend M x rho) sigma =
    extend M x (sigma_valuation rho sigma).
  Proof. reflexivity. Qed.

  (** [binders_valuation] коммутирует с [sigma_valuation]. *)
  Lemma sigma_valuation_binders : forall B n (f : nat -> individual M)
      (rho : valuation M B) (sigma : variable -> runtime_term),
    RT.binders_valuation M n f (sigma_valuation rho sigma) =
    sigma_valuation (RT.binders_valuation M n f rho) sigma.
  Proof.
    intros B n; induction n as [|n IHn]; intros f rho sigma.
    - reflexivity.
    - cbn [RT.binders_valuation]. rewrite IHn.
      symmetry. apply sigma_valuation_extend.
  Qed.

  (** Подстановка [σX] сохраняет истинность цели с точностью до перехода к
      [sigma_valuation]. Доказательство — взаимная индукция; кванторы
      используют коммутацию [sigma_valuation] с расширением оценки, а
      телескоп [GRule] — коммутацию с [binders_valuation]. *)
  Theorem sigma_subst_rule_forces :
    (forall B (g : RF.goal B) (sigma : variable -> runtime_term) w
        (rho : valuation M B),
      (RT.rule_forces_goal M w rho (RD.sigma_subst_goal sigma g) <->
       RT.rule_forces_goal M w (sigma_valuation rho sigma) g)) /\
    (forall B (d : RF.clause B) (sigma : variable -> runtime_term) w
        (rho : valuation M B),
      (RT.rule_forces_clause M w rho (RD.sigma_subst_clause sigma d) <->
       RT.rule_forces_clause M w (sigma_valuation rho sigma) d)).
  Proof.
    apply RF.formula_mutual_ind.
    - intros B p u sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal].
      now rewrite (solution_term_eval B u sigma rho).
    - intros B a b sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal].
      now rewrite !(solution_term_eval B _ sigma rho).
    - intros B sigma w rho. cbn [RD.sigma_subst_goal RT.rule_forces_goal]. tauto.
    - intros B sigma w rho. cbn [RD.sigma_subst_goal RT.rule_forces_goal]. tauto.
    - intros B a IHa b IHb sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal]. split.
      + intros [H1 H2]. split.
        * exact (proj1 (IHa sigma w rho) H1).
        * exact (proj1 (IHb sigma w rho) H2).
      + intros [H1 H2]. split.
        * exact (proj2 (IHa sigma w rho) H1).
        * exact (proj2 (IHb sigma w rho) H2).
    - intros B a IHa b IHb sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal]. split.
      + intros [H1|H2].
        * left. exact (proj1 (IHa sigma w rho) H1).
        * right. exact (proj1 (IHb sigma w rho) H2).
      + intros [H1|H2].
        * left. exact (proj2 (IHa sigma w rho) H1).
        * right. exact (proj2 (IHb sigma w rho) H2).
    - intros B a IHa sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal]. split.
      + intros [x [Dx G]]. exists x; split; [exact Dx|].
        exact (proj1 (IHa sigma w (extend M x rho)) G).
      + intros [x [Dx G]]. exists x; split; [exact Dx|].
        exact (proj2 (IHa sigma w (extend M x rho)) G).
    - intros B a IHa sigma w rho.
      cbn [RD.sigma_subst_goal RT.rule_forces_goal]. split;
        intros H v x F D.
      + exact (proj1 (IHa sigma v (extend M x rho)) (H v x F D)).
      + exact (proj2 (IHa sigma v (extend M x rho)) (H v x F D)).
    - intros B c IHc a IHa sigma w rho.
      cbn [RD.sigma_subst_goal RD.sigma_subst_clause
        RT.rule_forces_goal RT.rule_forces_clause]. split;
        intros H v F D.
      + exact (proj1 (IHa sigma v rho)
          (H v F (proj2 (IHc sigma v rho) D))).
      + exact (proj2 (IHa sigma v rho)
          (H v F (proj1 (IHc sigma v rho) D))).
    - intros B q IHq n a IHa d IHd k IHk sigma w rho.
      cbn [RD.sigma_subst_goal RD.sigma_subst_clause
        RT.rule_forces_goal RT.rule_forces_clause]. split.
      + intros [Q H]. split.
        * exact (proj1 (IHq sigma w rho) Q).
        * intros v F L. apply (proj1 (IHk sigma v rho)). apply H;
            [exact F|].
          intros u f Fu Du A.
          apply (proj2 (IHd sigma u (RT.binders_valuation M n f rho))).
          rewrite <- sigma_valuation_binders.
          apply (L u f Fu Du).
          rewrite sigma_valuation_binders.
          exact (proj1 (IHa sigma u (RT.binders_valuation M n f rho)) A).
      + intros [Q H]. split.
        * exact (proj2 (IHq sigma w rho) Q).
        * intros v F L. apply (proj2 (IHk sigma v rho)). apply H;
            [exact F|].
          intros u f Fu Du A.
          rewrite sigma_valuation_binders in A.
          rewrite sigma_valuation_binders.
          exact (proj1 (IHd sigma u (RT.binders_valuation M n f rho))
            (L u f Fu Du
              (proj2 (IHa sigma u (RT.binders_valuation M n f rho)) A))).
    - intros B p u sigma w rho.
      cbn [RD.sigma_subst_clause RT.rule_forces_clause].
      now rewrite (solution_term_eval B u sigma rho).
    - intros B g IHg n t sigma w rho.
      cbn [RD.sigma_subst_clause RT.rule_forces_clause].
      rewrite (solution_term_eval B t sigma rho). split; intros H v F G.
      + exact (H v F (proj2 (IHg sigma v rho) G)).
      + exact (H v F (proj1 (IHg sigma v rho) G)).
    - intros B c IHc sigma w rho.
      cbn [RD.sigma_subst_clause RT.rule_forces_clause]. split;
        intros H v x F D.
      + exact (proj1 (IHc sigma v (extend M x rho)) (H v x F D)).
      + exact (proj2 (IHc sigma v (extend M x rho)) (H v x F D)).
    - intros B c IHc c0 IHc0 sigma w rho.
      cbn [RD.sigma_subst_clause RT.rule_forces_clause]. split;
        intros [H1 H2]; split.
      + exact (proj1 (IHc sigma w rho) H1).
      + exact (proj1 (IHc0 sigma w rho) H2).
      + exact (proj2 (IHc sigma w rho) H1).
      + exact (proj2 (IHc0 sigma w rho) H2).
  Qed.

  (** ** Телескоп и forward-шаг закона

      [telescope_valuation] обозначает ровно те значения связанных имён,
      которые дают вставленные телескопом термы. Это позволяет применить
      закон к ТОЙ ЖЕ инстанциации, в которой истинна посылка. *)

  (** Равенство расширений оценок по значению и по старой оценке. *)
  Lemma extend_eq : forall B (a b : individual M) (X Y : valuation M B),
    a = b -> X = Y -> extend M a X = extend M b Y.
  Proof. intros B a b X Y E F. subst. reflexivity. Qed.

  (** [nth] на пустом списке всегда даёт значение по умолчанию. *)
  Lemma nth_nil_runtime : forall n (d : runtime_term), nth n [] d = d.
  Proof. intros n d. destruct n; reflexivity. Qed.

  (** [binders_valuation] не различает поточечно равные потоки значений. *)
  Lemma binders_valuation_ext : forall B n
      (f g : nat -> individual M) (rho : valuation M B),
    (forall i, f i = g i) ->
    RT.binders_valuation M n f rho = RT.binders_valuation M n g rho.
  Proof.
    intros B n; induction n as [|n IHn]; intros f g rho E;
      cbn [RT.binders_valuation].
    - reflexivity.
    - rewrite (E 0). f_equal. apply IHn. intros i. apply E.
  Qed.

  (** Семантическая оценка телескопа равна [binders_valuation] от значений
      элементов списка: [i]-й слой получает значение [nth i ts dflt]. *)
  Lemma telescope_valuation_binders : forall B n (ts : list runtime_term)
      (dflt : runtime_term) (rho : valuation M B),
    RI.telescope_valuation M dflt ts n rho =
    RT.binders_valuation M n (fun i => eval_runtime M rho (nth i ts dflt)) rho.
  Proof.
    intros B n; induction n as [|n IHn]; intros ts dflt rho.
    - reflexivity.
    - destruct ts as [|t0 ts'].
      + cbn [RI.telescope_valuation RT.binders_valuation hd tl].
        rewrite (IHn [] dflt rho). apply extend_eq.
        * reflexivity.
        * apply (binders_valuation_ext B n
            (fun i => eval_runtime M rho (nth i [] dflt))
            (fun i => eval_runtime M rho (nth (S i) [] dflt)) rho).
          intros i. destruct i; reflexivity.
      + cbn [RI.telescope_valuation RT.binders_valuation hd tl].
        rewrite (IHn ts' dflt rho). apply extend_eq.
        * reflexivity.
        * apply (binders_valuation_ext B n
            (fun i => eval_runtime M rho (nth i ts' dflt))
            (fun i => eval_runtime M rho (nth (S i) (t0 :: ts') dflt)) rho).
          intros i. reflexivity.
  Qed.

  (** Телескопическое открытие переведённой цели: истинность открытой цели
      равносильна истинности исходной при оценке телескопа. *)
  Corollary open_telescope_translate_goal : forall B n
      (a : RF.goal (RF.binders n B)) (dflt : runtime_term)
      (ts : list runtime_term) w (rho : valuation M B),
    (forces_goal M w rho
       (RT.translate_goal (RI.open_telescope_goal dflt ts n a)) <->
     forces_goal M w (RI.telescope_valuation M dflt ts n rho)
       (RT.translate_goal a)).
  Proof.
    intros B n a dflt ts w rho. split; intro H.
    - apply (proj2 (proj1 (RT.translate_semantics M)
        (RF.binders n B) a w (RI.telescope_valuation M dflt ts n rho))).
      apply (proj1 (RI.open_telescope_goal_semantics M B dflt ts n a rho w)).
      apply (proj1 (proj1 (RT.translate_semantics M) B
        (RI.open_telescope_goal dflt ts n a) w rho)).
      exact H.
    - apply (proj2 (proj1 (RT.translate_semantics M) B
        (RI.open_telescope_goal dflt ts n a) w rho)).
      apply (proj2 (RI.open_telescope_goal_semantics M B dflt ts n a rho w)).
      apply (proj1 (proj1 (RT.translate_semantics M)
        (RF.binders n B) a w (RI.telescope_valuation M dflt ts n rho))).
      exact H.
  Qed.

  (** Аналогичное утверждение для программных формул. *)
  Corollary open_telescope_translate_clause : forall B n
      (d : RF.clause (RF.binders n B)) (dflt : runtime_term)
      (ts : list runtime_term) w (rho : valuation M B),
    (forces_clause M w rho
       (RT.translate_clause (RI.open_telescope_clause dflt ts n d)) <->
     forces_clause M w (RI.telescope_valuation M dflt ts n rho)
       (RT.translate_clause d)).
  Proof.
    intros B n d dflt ts w rho. split; intro H.
    - apply (proj2 (proj2 (RT.translate_semantics M)
        (RF.binders n B) d w (RI.telescope_valuation M dflt ts n rho))).
      apply (proj1 (RI.open_telescope_clause_semantics M B dflt ts n d rho w)).
      apply (proj1 (proj2 (RT.translate_semantics M) B
        (RI.open_telescope_clause dflt ts n d) w rho)).
      exact H.
    - apply (proj2 (proj2 (RT.translate_semantics M) B
        (RI.open_telescope_clause dflt ts n d) w rho)).
      apply (proj2 (RI.open_telescope_clause_semantics M B dflt ts n d rho w)).
      apply (proj1 (proj2 (RT.translate_semantics M)
        (RF.binders n B) d w (RI.telescope_valuation M dflt ts n rho))).
      exact H.
  Qed.

  (** ** Сам forward-шаг закона

      Если закон [∀X. GX ⇒ DX] истинен при оценке [rho], а открытая
      посылка [open_telescope a] истинна при той же оценке, то открытое
      заключение [open_telescope d] истинно при той же оценке. Это точная
      локальная семантика forward-chaining: посылка и заключение берутся
      в ОДНОЙ И ТОЙ ЖЕ телескопной инстанциации [ts]. Именно этой
      формулировки требует правило [rule]; исходное обязательство
      подменяет её инстанциацией [σX], полученной из запроса, и потому
      ложно (см. контрпример в [tests.RuleForwardSoundExamples]). *)
  Theorem law_forward_telescope : forall B n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      (dflt : runtime_term) (ts : list runtime_term) w
      (rho : valuation M B),
    valuation_in M w rho ->
    forces_clause M w rho
      (RT.law n (RT.translate_goal a) (RT.translate_clause d)) ->
    forces_goal M w rho
      (RT.translate_goal (RI.open_telescope_goal dflt ts n a)) ->
    forces_clause M w rho
      (RT.translate_clause (RI.open_telescope_clause dflt ts n d)).
  Proof.
    intros B n a d dflt ts w rho V Law Prem.
    rewrite (RT.law_semantics M B n (RT.translate_goal a)
      (RT.translate_clause d) w rho) in Law.
    assert (Ha : forces_goal M w
      (RI.telescope_valuation M dflt ts n rho) (RT.translate_goal a)).
    { apply (proj1 (open_telescope_translate_goal B n a dflt ts w rho)).
      exact Prem. }
    assert (Hdom : forall i, i < n ->
      domain M w (eval_runtime M rho (nth i ts dflt))).
    { intros i Hi. apply (eval_runtime_in_domain M B w rho
        (nth i ts dflt) V). }
    rewrite (telescope_valuation_binders B n ts dflt rho) in Ha.
    assert (Hd := Law w (fun i => eval_runtime M rho (nth i ts dflt))
      (future_refl M w) Hdom Ha).
    apply (proj2 (open_telescope_translate_clause B n d dflt ts w rho)).
    rewrite (telescope_valuation_binders B n ts dflt rho).
    exact Hd.
  Qed.

End Semantics.
