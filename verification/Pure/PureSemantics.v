From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas.

(** * Семантика Крипке формул

    Интерпретируем синтаксис [PureFormulas] в модели Крипке. Домен мира
    содержит допустимые значения; не следует путать его с синтаксической
    областью видимости переменных, которую уровни ограничивают при поиске.
    Синтаксические опоры связанных имён определены в [Terms] и
    [PureFormulas]; ниже они используются для сравнения оценок, а в
    [PureSoundness] — для сопоставления оценок с лексическими окружениями. *)

Section Semantics.
  Context (M : kripke_model).

  (** Теперь определим истинность формул. Вынуждение цели и программы следует
      их взаимному синтаксису: импликация и всеобщность проверяются во всех
      будущих мирах, свидетель существования берётся из текущей области,
      а равенство означает тождество элементов общего носителя. *)
  Fixpoint forces_goal {B} (w : world M) (rho : valuation M B)
      (g : goal B) : Prop :=
    (match g in goal B return valuation M B -> Prop with
    | GAtom p t => fun rho => predicate M p (eval M rho t) w
    | GEq t u => fun rho => eval M rho t = eval M rho u
    | GTrue => fun rho => True
    | GFalse => fun rho => False
    | GAnd g h => fun rho => forces_goal w rho g /\ forces_goal w rho h
    | GOr g h => fun rho => forces_goal w rho g \/ forces_goal w rho h
    | GExists g => fun rho => exists x,
        domain M w x /\ forces_goal w (extend M x rho) g
    | GForall g => fun rho => forall v x, future M w v -> domain M v x ->
                              forces_goal v (extend M x rho) g
    | GImplies d g => fun rho => forall v, future M w v ->
        forces_program v rho d -> forces_goal v rho g
    end) rho
  (** Программные формулы интерпретируются вместе с целями: тело правила
      вынуждается как цель, а голова — как атом предиката. *)
  with forces_program {B} (w : world M) (rho : valuation M B)
      (d : clause B) : Prop :=
    (match d in clause B return valuation M B -> Prop with
    | DAtom p t => fun rho => predicate M p (eval M rho t) w
    | DImplies g p t => fun rho => forall v, future M w v ->
        forces_goal v rho g -> predicate M p (eval M rho t) v
    | DForall d => fun rho => forall v x, future M w v -> domain M v x ->
                              forces_program v (extend M x rho) d
    | DAnd d e => fun rho => forces_program w rho d /\ forces_program w rho e
    end) rho.
End Semantics.

Section Properties.
  Context (M : kripke_model).

  (** Вынуждение сохраняется в будущем для любых оценок, даже вне текущей
      области. Взаимная индукция использует монотонность предикатов и областей
      и транзитивность отношения будущего. *)
  Theorem forcing_persistence :
    (forall B (g : goal B) w (rho : valuation M B) v,
       future M w v ->
       forces_goal M w rho g -> forces_goal M v rho g) /\
    (forall B (d : clause B) w (rho : valuation M B) v,
       future M w v ->
       forces_program M w rho d -> forces_program M v rho d).
  Proof.
    apply formula_mutual_ind; cbn [forces_goal forces_program].
    - intros; eapply predicate_future; eauto.
    - auto.
    - auto.
    - auto.
    - intros B g Ig h Ih w rho v R [G H]; split; eauto.
    - intros B g Ig h Ih w rho v R [G|H]; [left|right]; eauto.
    - intros B g Ig w rho v R [x [D G]]. exists x; split.
      + eapply domain_future; eauto.
      + eapply Ig; eauto.
    - intros B g Ig w rho v R H u x S D. eapply H;
        [eapply future_trans; eauto|exact D].
    - intros B d Id g Ig w rho v R H u S D. eapply H;
        [eapply future_trans; eauto|exact D].
    - intros; eapply predicate_future; eauto.
    - intros B g Ig p t w rho v R H u S G. eapply H;
        [eapply future_trans; eauto|exact G].
    - intros B d Id w rho v R H u x S D. eapply H;
        [eapply future_trans; eauto|exact D].
    - intros B d Id e Ie w rho v R [D E]; split; eauto.
  Qed.

  (** Импликацию цели можно применить в текущем мире: он является собственным
      будущим благодаря рефлексивности. *)
  Lemma forces_implies_elim : forall B w (rho : valuation M B) d g,
      forces_goal M w rho (GImplies d g) ->
      forces_program M w rho d -> forces_goal M w rho g.
  Proof. intros B w rho d g H D; apply H; auto using future_refl. Qed.

  (** Программное правило и его тело дают головной атом в текущем мире;
      достаточно применить правило к рефлексивному будущему. *)
  Lemma forces_clause_elim : forall B w (rho : valuation M B) g p t,
      forces_program M w rho (DImplies g p t) ->
      forces_goal M w rho g -> forces_goal M w rho (GAtom p t).
  Proof. intros B w rho g p t H G; apply H; auto using future_refl. Qed.

  (** Всеобщую цель можно специализировать элементом текущей области,
      выбрав текущий мир как будущее. *)
  Lemma forces_forall_goal_elim : forall B w (rho : valuation M B) g x,
      forces_goal M w rho (GForall g) -> domain M w x ->
      forces_goal M w (extend M x rho) g.
  Proof. intros B w rho g x H D; apply H; auto using future_refl. Qed.

  (** Аналогичная специализация применима к всеобщей программе; используется
      рефлексивность будущего и принадлежность элемента области. *)
  Lemma forces_forall_program_elim : forall B w (rho : valuation M B) d x,
      forces_program M w rho (DForall d) -> domain M w x ->
      forces_program M w (extend M x rho) d.
  Proof. intros B w rho d x H D; apply H; auto using future_refl. Qed.

  (** При допустимой оценке значение терма лежит в текущей области, поэтому
      им можно специализировать всеобщую программную формулу. *)
  Lemma forces_forall_program_term : forall B w (rho : valuation M B) d t,
      valuation_in M w rho -> forces_program M w rho (DForall d) ->
      forces_program M w (extend M (eval M rho t) rho) d.
  Proof.
    intros B w rho d t V H; apply forces_forall_program_elim;
      auto using eval_in_domain.
  Qed.

  (** При допустимой оценке значение терма служит свидетелем существования;
      его принадлежность области следует из допустимости оценки. *)
  Lemma forces_exists_term : forall B w (rho : valuation M B) g t,
      valuation_in M w rho ->
      forces_goal M w (extend M (eval M rho t) rho) g ->
      forces_goal M w rho (GExists g).
  Proof.
    intros B w rho g t V H; simpl; exists (eval M rho t); split;
      auto using eval_in_domain.
  Qed.
End Properties.

(** Взаимное расширение согласованности на все термы цели и программы;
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
  | GImplies d g => program_free_agrees M rho sigma d /\
                    goal_free_agrees M rho sigma g
  end
(** Согласованность свободных переменных программной формулы. *)
with program_free_agrees (M : kripke_model) {B C} (rho sigma : valuation M C)
    (d : clause B) : Prop :=
  match d with
  | DAtom _ t => term_free_agrees M rho sigma t
  | DImplies g _ t => goal_free_agrees M rho sigma g /\
                      term_free_agrees M rho sigma t
  | DForall d => program_free_agrees M rho sigma d
  | DAnd d e => program_free_agrees M rho sigma d /\
                program_free_agrees M rho sigma e
  end.

Section SupportSemantics.
  Context (M : kripke_model).

  (** Та же устойчивость справедлива для целей и программ; взаимная индукция
      сводит атомы и головы правил к предыдущей лемме о термах. *)
  Lemma formula_free_agrees_extend :
    (forall B (g : goal B) C (rho sigma : valuation M C) x,
       goal_free_agrees M rho sigma g ->
       goal_free_agrees M (extend M x rho) (extend M x sigma) g) /\
    (forall B (d : clause B) C (rho sigma : valuation M C) x,
       program_free_agrees M rho sigma d ->
       program_free_agrees M (extend M x rho) (extend M x sigma) d).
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

  (** Согласие на внешней опоре переносится под квантор при одинаковом новом
      значении. Случай [Some] использует включение во внешнюю опору. *)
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

  (** Вынуждение не меняется при согласии на свободных переменных и внешних
      связанных именах формулы. Взаимная индукция применяет леммы об опоре
      термов и расширении оценок; для импликации учитываются оба направления. *)
  Theorem binder_support_semantics :
    (forall B (g : goal B) w (rho sigma : valuation M B),
       goal_free_agrees M rho sigma g ->
       (forall b, In b (goal_binder_support g) ->
          bound_value M rho b = bound_value M sigma b) ->
       (forces_goal M w rho g <-> forces_goal M w sigma g)) /\
    (forall B (d : clause B) w (rho sigma : valuation M B),
       program_free_agrees M rho sigma d ->
       (forall b, In b (program_binder_support d) ->
          bound_value M rho b = bound_value M sigma b) ->
       (forces_program M w rho d <-> forces_program M w sigma d)).
  Proof.
    apply formula_mutual_ind; cbn [forces_goal forces_program
      goal_free_agrees program_free_agrees goal_binder_support
      program_binder_support]; intros; try rename B into Ty.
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
      assert (DA : forall b, In b (program_binder_support p) ->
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
      связанных именах, её вынуждение одинаково; допустимость не требуется.
      Взаимная индукция использует сохранение согласия под кванторами. *)
  Theorem free_support_semantics :
    (forall B (g : goal B) w (rho sigma : valuation M B),
       goal_free_agrees M rho sigma g ->
       (forall n, bound_value M rho n = bound_value M sigma n) ->
       (forces_goal M w rho g <-> forces_goal M w sigma g)) /\
    (forall B (d : clause B) w (rho sigma : valuation M B),
       program_free_agrees M rho sigma d ->
       (forall n, bound_value M rho n = bound_value M sigma n) ->
       (forces_program M w rho d <-> forces_program M w sigma d)).
  Proof.
    apply formula_mutual_ind; cbn [forces_goal forces_program
      goal_free_agrees program_free_agrees]; intros; try rename B into Ty.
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

Section InstantiationSemantics.
  Context (M : kripke_model).

  (** Допустимая оценка позволяет специализировать всеобщую цель значением
      runtime-терма: оно принадлежит области по предыдущей лемме. *)
  Lemma forces_forall_goal_runtime : forall B w (rho : valuation M B) g t,
      valuation_in M w rho -> forces_goal M w rho (GForall g) ->
      forces_goal M w (extend M (eval_runtime M rho t) rho) g.
  Proof.
    intros B w rho g t V H; apply forces_forall_goal_elim; auto using
      eval_runtime_in_domain.
  Qed.

  (** Таким же значением при допустимой оценке специализируется всеобщая
      программа; применяем правило исключения и принадлежность области. *)
  Lemma forces_forall_program_runtime : forall B w (rho : valuation M B) d t,
      valuation_in M w rho -> forces_program M w rho (DForall d) ->
      forces_program M w (extend M (eval_runtime M rho t) rho) d.
  Proof.
    intros B w rho d t V H; apply forces_forall_program_elim; auto using
      eval_runtime_in_domain.
  Qed.

  (** Значение runtime-терма при допустимой оценке можно взять свидетелем
      существования, если тело вынуждается с этим значением. *)
  Lemma forces_exists_runtime : forall B w (rho : valuation M B) g t,
      valuation_in M w rho ->
      forces_goal M w (extend M (eval_runtime M rho t) rho) g ->
      forces_goal M w rho (GExists g).
  Proof.
    intros B w rho g t V H; simpl; exists (eval_runtime M rho t); split;
      auto using eval_runtime_in_domain.
  Qed.

End InstantiationSemantics.
