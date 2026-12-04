From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Utils.
Require Export Pure.PureSemanticsCore.

(** * Используемые имена формулы и изменение оценки

    Истинность определена для полных оценок переменных, хотя формула обращается лишь к
    части их значений. Уточним эту зависимость: согласие на встречающихся
    свободных переменных и внешних связанных переменных достаточно для
    сохранения истинности. Это позволит ниже менять оценку при введении
    свежей eigen-переменной и интерпретации лексического окружения.

    Взаимное расширение согласованности на все термы цели и программы;
    связанные переменные рассматриваются отдельно. *)
Fixpoint goal_free_agrees (M : kripke_model) {B C} (rho sigma : valuation M C)
    (g : goal B) : Prop :=
  match g with
  | GAtom _ t => term_free_agrees M rho sigma t
  | GEq t u => term_free_agrees M rho sigma t /\ term_free_agrees M rho sigma u
  | GTrue | GFalse => True
  | GAnd g h | GOr g h => goal_free_agrees M rho sigma g /\
                           goal_free_agrees M rho sigma h
  | GExists g | GForall g => goal_free_agrees M rho sigma g
  | GImplies d g => clause_free_agrees M rho sigma d /\
                    goal_free_agrees M rho sigma g
  end
(** Согласованность свободных переменных программной формулы. *)
with clause_free_agrees (M : kripke_model) {B C} (rho sigma : valuation M C)
    (d : clause B) : Prop :=
  match d with
  | DAtom _ t => term_free_agrees M rho sigma t
  | DImplies g _ t => goal_free_agrees M rho sigma g /\
                      term_free_agrees M rho sigma t
  | DForall d => clause_free_agrees M rho sigma d
  | DAnd d e => clause_free_agrees M rho sigma d /\
                clause_free_agrees M rho sigma e
  end.

(** ** Истинность при согласии на используемых именах *)

Section SupportSemantics.
  Context (M : kripke_model).

  (** Расширение оценки связанным именем не меняет ни одной свободной
      компоненты. Закон [term_free_agrees_extend] переносит это
      наблюдение с термов на цели и программные формулы. *)
  Lemma formula_free_agrees_extend :
    (forall B (g : goal B) C (rho sigma : valuation M C) x,
       goal_free_agrees M rho sigma g ->
       goal_free_agrees M (extend M x rho) (extend M x sigma) g) /\
    (forall B (d : clause B) C (rho sigma : valuation M C) x,
       clause_free_agrees M rho sigma d ->
       clause_free_agrees M (extend M x rho) (extend M x sigma) d).
  Proof.
    apply formula_mutual_ind; simpl; intros;
      intuition eauto using term_free_agrees_extend.
  Qed.

  (** Согласие на всех связанных именах сохраняется при добавлении одинакового
      значения: для [None] оно очевидно, для [Some] применяется предпосылка. *)
  Lemma bound_agrees_extend : forall B (rho sigma : valuation M B) x,
      (forall n, bound_value M rho n = bound_value M sigma n) ->
      forall n, bound_value M (extend M x rho) n =
                bound_value M (extend M x sigma) n.
  Proof. intros B rho sigma x H [n|]; simpl; auto. Qed.

  (** Согласие на внешнем списке имён переносится под квантор при одинаковом новом
      значении. Случай [Some] использует принадлежность внешнему списку. *)
  Lemma bound_support_agrees_extend : forall B (xs : list (option B))
      (rho sigma : valuation M B) x,
      (forall b, In b (outer_binder_support xs) ->
        bound_value M rho b = bound_value M sigma b) ->
      forall b, In b xs ->
        bound_value M (extend M x rho) b =
        bound_value M (extend M x sigma) b.
  Proof.
    intros B xs rho sigma x H [b|] I; simpl; auto using outer_binder_support_some.
  Qed.

  (** Истинность не меняется при согласии на свободных переменных и внешних
      связанных именах формулы. Взаимная индукция применяет леммы о списках имён
      термов и расширении оценок; для импликации учитываются оба направления. *)
  Theorem binder_support_semantics :
    (forall B (g : goal B) w (rho sigma : valuation M B),
       goal_free_agrees M rho sigma g ->
       (forall b, In b (goal_binder_support g) ->
          bound_value M rho b = bound_value M sigma b) ->
       (forces_goal M w rho g <-> forces_goal M w sigma g)) /\
    (forall B (d : clause B) w (rho sigma : valuation M B),
       clause_free_agrees M rho sigma d ->
       (forall b, In b (clause_binder_support d) ->
          bound_value M rho b = bound_value M sigma b) ->
       (forces_clause M w rho d <-> forces_clause M w sigma d)).
  Proof.
    apply formula_mutual_ind; cbn [forces_goal forces_clause
      goal_free_agrees clause_free_agrees goal_binder_support
      clause_binder_support]; intros; try rename B into Ty.
    - now rewrite (eval_binder_support_agrees M _ _ _ _ H H0).
    - destruct H as [A B].
      rewrite (eval_binder_support_agrees M _ _ _ _ A),
        (eval_binder_support_agrees M _ _ _ _ B); try reflexivity;
        intros; apply H0, in_or_app; auto.
    - tauto.
    - tauto.
    - destruct H1 as [A B]. rewrite (H w rho sigma A), (H0 w rho sigma B);
        try reflexivity; intros; apply H2, in_or_app; auto.
    - destruct H1 as [A B]. rewrite (H w rho sigma A), (H0 w rho sigma B);
        try reflexivity; intros; apply H2, in_or_app; auto.
    - split; intros [x [D G]]; exists x; split; [exact D| |exact D|];
        specialize (H w (extend M x rho) (extend M x sigma)
          (proj1 formula_free_agrees_extend _ g _ rho sigma x H0)
          (bound_support_agrees_extend _ _ rho sigma x H1)); tauto.
    - split; intros K v x R D;
        specialize (H v (extend M x rho) (extend M x sigma)
          (proj1 formula_free_agrees_extend _ g _ rho sigma x H0)
          (bound_support_agrees_extend _ _ rho sigma x H1));
        [apply (proj1 H)|apply (proj2 H)]; auto.
    - destruct H1 as [A B].
      match goal with d : clause _ |- _ => rename d into p end.
      assert (DA : forall b, In b (clause_binder_support p) ->
        bound_value M rho b = bound_value M sigma b)
        by (intros; apply H2, in_or_app; auto).
      assert (GA : forall b, In b (goal_binder_support g) ->
        bound_value M rho b = bound_value M sigma b)
        by (intros; apply H2, in_or_app; auto).
      split; intros K v R D.
      + apply (proj1 (H0 v rho sigma B GA)), K; auto.
        apply (proj2 (H v rho sigma A DA)); exact D.
      + apply (proj2 (H0 v rho sigma B GA)), K; auto.
        apply (proj1 (H v rho sigma A DA)); exact D.
    - now rewrite (eval_binder_support_agrees M _ _ _ _ H H0).
    - destruct H0 as [A B].
      assert (GA : forall b, In b (goal_binder_support g) ->
        bound_value M rho b = bound_value M sigma b)
        by (intros; apply H1, in_or_app; auto).
      assert (TA : forall b, In b (term_binder_support t) ->
        bound_value M rho b = bound_value M sigma b)
        by (intros; apply H1, in_or_app; auto).
      rewrite <- (eval_binder_support_agrees M _ _ _ _ B TA).
      split; intros K v R G; apply K; auto.
      + apply (proj2 (H v rho sigma A GA)); exact G.
      + apply (proj1 (H v rho sigma A GA)); exact G.
    - split; intros K v x R D;
        specialize (H v (extend M x rho) (extend M x sigma)
          (proj2 formula_free_agrees_extend _ _ _ rho sigma x H0)
          (bound_support_agrees_extend _ _ rho sigma x H1));
        [apply (proj1 H)|apply (proj2 H)]; auto.
    - destruct H1 as [A B]. rewrite (H w rho sigma A), (H0 w rho sigma B);
        try reflexivity; intros; apply H2, in_or_app; auto.
  Qed.

  (** Если оценки согласованы на свободных переменных формулы и всех внешних
      связанных именах, её истинность одинакова; допустимость не требуется.
      Взаимная индукция использует сохранение согласия под кванторами. *)
  Theorem free_support_semantics :
    (forall B (g : goal B) w (rho sigma : valuation M B),
       goal_free_agrees M rho sigma g ->
       (forall n, bound_value M rho n = bound_value M sigma n) ->
       (forces_goal M w rho g <-> forces_goal M w sigma g)) /\
    (forall B (d : clause B) w (rho sigma : valuation M B),
       clause_free_agrees M rho sigma d ->
       (forall n, bound_value M rho n = bound_value M sigma n) ->
       (forces_clause M w rho d <-> forces_clause M w sigma d)).
  Proof.
    apply formula_mutual_ind; cbn [forces_goal forces_clause
      goal_free_agrees clause_free_agrees]; intros; try rename B into Ty.
    - now rewrite (eval_free_agrees M _ _ _ _ H H0).
    - destruct H as [A B].
      now rewrite (eval_free_agrees M _ _ _ _ A H0),
        (eval_free_agrees M _ _ _ _ B H0).
    - tauto.
    - tauto.
    - destruct H1 as [A B]. rewrite (H w rho sigma A H2),
        (H0 w rho sigma B H2). reflexivity.
    - destruct H1 as [A B]. rewrite (H w rho sigma A H2),
        (H0 w rho sigma B H2). reflexivity.
    - split; intros [x [D G]]; exists x; split; [exact D| |exact D|];
        specialize (H w (extend M x rho) (extend M x sigma)
          (proj1 formula_free_agrees_extend _ g _ rho sigma x H0)
          (bound_agrees_extend _ rho sigma x H1)); tauto.
    - split; intros K v x R D;
        specialize (H v (extend M x rho) (extend M x sigma)
          (proj1 formula_free_agrees_extend _ g _ rho sigma x H0)
          (bound_agrees_extend _ rho sigma x H1));
        [apply (proj1 H)|apply (proj2 H)]; auto.
    - destruct H1 as [A B]. split; intros K v R D.
      + apply (proj1 (H0 v rho sigma B H2)), K; auto.
        apply (proj2 (H v rho sigma A H2)); exact D.
      + apply (proj2 (H0 v rho sigma B H2)), K; auto.
        apply (proj1 (H v rho sigma A H2)); exact D.
    - now rewrite (eval_free_agrees M _ _ _ _ H H0).
    - destruct H0 as [A B].
      rewrite <- (eval_free_agrees M _ _ _ _ B H1).
      split; intros K v R G; apply K; auto.
      + apply (proj2 (H v rho sigma A H1)); exact G.
      + apply (proj1 (H v rho sigma A H1)); exact G.
    - split; intros K v x R D;
        specialize (H v (extend M x rho) (extend M x sigma)
          (proj2 formula_free_agrees_extend _ _ _ rho sigma x H0)
          (bound_agrees_extend _ rho sigma x H1));
        [apply (proj1 H)|apply (proj2 H)]; auto.
    - destruct H1 as [A B]. rewrite (H w rho sigma A H2),
        (H0 w rho sigma B H2). reflexivity.
  Qed.
End SupportSemantics.

(** ** Кванторы и значения runtime-термов *)

Section InstantiationSemantics.
  Context (M : kripke_model).

  (** Допустимая оценка позволяет специализировать всеобщую цель значением
      runtime-терма: оно принадлежит области по [eval_runtime_in_domain]. *)
  Lemma forces_forall_goal_runtime : forall B w (rho : valuation M B) g t,
      valuation_in M w rho -> forces_goal M w rho (GForall g) ->
      forces_goal M w (extend M (eval_runtime M rho t) rho) g.
  Proof.
    intros B w rho g t V H; apply forces_forall_goal_elim; auto using
      eval_runtime_in_domain.
  Qed.

  (** Таким же значением при допустимой оценке специализируется всеобщая
      программная формула; применяем правило исключения и принадлежность области. *)
  Lemma forces_forall_clause_runtime : forall B w (rho : valuation M B) d t,
      valuation_in M w rho -> forces_clause M w rho (DForall d) ->
      forces_clause M w (extend M (eval_runtime M rho t) rho) d.
  Proof.
    intros B w rho d t V H; apply forces_forall_clause_elim; auto using
      eval_runtime_in_domain.
  Qed.

  (** Значение runtime-терма при допустимой оценке можно взять свидетелем
      существования, если тело истинно с этим значением. *)
  Lemma forces_exists_runtime : forall B w (rho : valuation M B) g t,
      valuation_in M w rho ->
      forces_goal M w (extend M (eval_runtime M rho t) rho) g ->
      forces_goal M w rho (GExists g).
  Proof.
    intros B w rho g t V H; simpl; exists (eval_runtime M rho t); split;
      auto using eval_runtime_in_domain.
  Qed.

End InstantiationSemantics.

(** ** Согласие на свободных компонентах оценки *)

Section FreeSupportProperties.
  Context (M : kripke_model).

  (** Согласие на наблюдаемых логических и всех eigen-переменных влечёт
      согласие на свободных именах терма при покрытии списка его логических переменных. *)
  Lemma term_support_agrees : forall B (t : term B) C
      (rho sigma : valuation M C) observed,
      List.incl (term_logical_support t) observed ->
      (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      term_free_agrees M rho sigma t.
  Proof.
    intros B t; induction t; simpl; intros C rho sigma observed S L E;
      try exact I; try apply E.
    - apply L, S; simpl; auto.
    - split; [apply IHt1 with (observed := observed)|
              apply IHt2 with (observed := observed)]; auto;
        intros x X; apply S, in_or_app; auto.
  Qed.

  (** Аналогичное свойство целей и программных формул следует взаимной индукцией. *)
  Lemma formula_support_agrees :
    (forall B (g : goal B) C (rho sigma : valuation M C) observed,
       List.incl (goal_logical_support g) observed ->
       (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
       (forall x, eigen_value M rho x = eigen_value M sigma x) ->
       goal_free_agrees M rho sigma g) /\
    (forall B (d : clause B) C (rho sigma : valuation M C) observed,
       List.incl (clause_logical_support d) observed ->
       (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
       (forall x, eigen_value M rho x = eigen_value M sigma x) ->
       clause_free_agrees M rho sigma d).
  Proof.
    apply formula_mutual_ind; simpl; intros;
      unfold List.incl in *;
      intuition eauto using term_support_agrees, in_or_app.
    all: try (eapply term_support_agrees; eauto).
    all: unfold List.incl; intros; eauto using in_or_app.
  Qed.

  (** Согласие на свободных именах не зависит от связанных компонент оценок. *)
  Lemma term_free_agrees_components : forall B C (t : term B)
      (rho sigma rho' sigma' : valuation M C),
      (forall x, logical_value M rho x = logical_value M rho' x) ->
      (forall x, eigen_value M rho x = eigen_value M rho' x) ->
      (forall x, logical_value M sigma x = logical_value M sigma' x) ->
      (forall x, eigen_value M sigma x = eigen_value M sigma' x) ->
      term_free_agrees M rho sigma t -> term_free_agrees M rho' sigma' t.
  Proof.
    intros B C t; induction t; simpl; intros; try tauto; try congruence.
    destruct H3; split; eauto.
  Qed.

  (** Независимость от связанных компонент для целей и программных формул. *)
  Lemma formula_free_agrees_components :
    (forall B (g : goal B) C (rho sigma rho' sigma' : valuation M C),
       (forall x, logical_value M rho x = logical_value M rho' x) ->
       (forall x, eigen_value M rho x = eigen_value M rho' x) ->
       (forall x, logical_value M sigma x = logical_value M sigma' x) ->
       (forall x, eigen_value M sigma x = eigen_value M sigma' x) ->
       goal_free_agrees M rho sigma g -> goal_free_agrees M rho' sigma' g) /\
    (forall B (d : clause B) C (rho sigma rho' sigma' : valuation M C),
       (forall x, logical_value M rho x = logical_value M rho' x) ->
       (forall x, eigen_value M rho x = eigen_value M rho' x) ->
       (forall x, logical_value M sigma x = logical_value M sigma' x) ->
       (forall x, eigen_value M sigma x = eigen_value M sigma' x) ->
       clause_free_agrees M rho sigma d -> clause_free_agrees M rho' sigma' d).
  Proof.
    apply formula_mutual_ind; simpl; intros;
      intuition eauto using term_free_agrees_components.
  Qed.

  (** Всякая оценка согласована сама с собой на свободных именах формулы. *)
  Lemma formula_free_agrees_refl :
    (forall B (g : goal B) C (rho : valuation M C),
      goal_free_agrees M rho rho g) /\
    (forall B (d : clause B) C (rho : valuation M C),
      clause_free_agrees M rho rho d).
  Proof.
    assert (T : forall B (t : term B) C (rho : valuation M C),
      term_free_agrees M rho rho t).
    { intros B t; induction t; simpl; intros; auto. }
    apply formula_mutual_ind; simpl; intros; intuition eauto.
  Qed.
End FreeSupportProperties.

(** Поточечно равные оценки дают одинаковую истинность обеих разновидностей
    формул, без аксиомы функциональной экстенсиональности. *)
Lemma forcing_pointwise : forall M,
  (forall B (g : goal B) w (v q : valuation M B),
    (forall x, logical_value M v x = logical_value M q x) ->
    (forall x, eigen_value M v x = eigen_value M q x) ->
    (forall b, bound_value M v b = bound_value M q b) ->
    (forces_goal M w v g <-> forces_goal M w q g)) /\
  (forall B (c : clause B) w (v q : valuation M B),
    (forall x, logical_value M v x = logical_value M q x) ->
    (forall x, eigen_value M v x = eigen_value M q x) ->
    (forall b, bound_value M v b = bound_value M q b) ->
    (forces_clause M w v c <-> forces_clause M w q c)).
Proof.
  intro M; split; intros B f w v q L E V.
  - apply (proj1 (free_support_semantics M)); [|exact V].
    eapply (proj1 (formula_free_agrees_components M))
      with (rho := v) (sigma := v); try reflexivity; try assumption.
    apply (proj1 (formula_free_agrees_refl M)).
  - apply (proj2 (free_support_semantics M)); [|exact V].
    eapply (proj2 (formula_free_agrees_components M))
      with (rho := v) (sigma := v); try reflexivity; try assumption.
    apply (proj2 (formula_free_agrees_refl M)).
Qed.
