From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Search.PureSearchInvariants Pure.Uniform.PureUniform.
Require Import Pure.Uniform.PureUniformRenaming Pure.PureGroundCoding.

(** * Вспомогательное исчисление с ground-свидетелями

    Это ограниченное исчисление сохраняется отдельно от модели Эрбрана и
    доказательства основной полноты. *)

(** Равномерный вывод с явным требованием отсутствия логических имён во всех
    свидетелях существования и специализации программного квантора. *)
Inductive herbrand_ground_uniform : nat -> nat -> context -> forall B,
    environment B -> goal B -> Prop :=
| HGU_true : forall n l d B (e : environment B),
    herbrand_ground_uniform n l d B e GTrue
| HGU_eq : forall n l d B (e : environment B) a b,
    apply_bound_env e a = apply_bound_env e b ->
    herbrand_ground_uniform n l d B e (GEq a b)
| HGU_and : forall n l d B (e : environment B) a b,
    herbrand_ground_uniform n l d B e a ->
    herbrand_ground_uniform n l d B e b ->
    herbrand_ground_uniform n l d B e (GAnd a b)
| HGU_or_l : forall n l d B (e : environment B) a b,
    herbrand_ground_uniform n l d B e a ->
    herbrand_ground_uniform n l d B e (GOr a b)
| HGU_or_r : forall n l d B (e : environment B) a b,
    herbrand_ground_uniform n l d B e b ->
    herbrand_ground_uniform n l d B e (GOr a b)
| HGU_exists : forall n l d B (e : environment B) g t,
    runtime_term_wf n l t -> no_logical_vars t ->
    herbrand_ground_uniform n l d (option B) (extend_environment t e) g ->
    herbrand_ground_uniform n l d B e (GExists g)
| HGU_forall : forall n l d B (e : environment B) g,
    context_wf n l d -> environment_wf n l e -> goal_wf n l (GForall g) ->
    herbrand_ground_uniform (S n) (S l) d (option B)
      (extend_environment (EVar (n, S l)) e) g ->
    herbrand_ground_uniform n l d B e (GForall g)
| HGU_implies : forall n l d B (e : environment B) c g,
    herbrand_ground_uniform n l
      ({| closure_binders := B; closure_clause := c; closure_env := e |} :: d)
      B e g ->
    herbrand_ground_uniform n l d B e (GImplies c g)
| HGU_atom : forall n l d B (e : environment B) p t c,
    In c d -> herbrand_ground_back n l d (closure_binders c) (closure_env c)
      (closure_clause c) p (apply_bound_env e t) ->
    herbrand_ground_uniform n l d B e (GAtom p t)
(** Обратная фаза накладывает то же ограничение на свидетелей специализации. *)
with herbrand_ground_back : nat -> nat -> context -> forall B,
    environment B -> clause B -> nat -> runtime_term -> Prop :=
| HGB_fact : forall n l d B (e : environment B) p h t,
    apply_bound_env e h = t -> herbrand_ground_back n l d B e (DAtom p h) p t
| HGB_rule : forall n l d B (e : environment B) g p h t,
    apply_bound_env e h = t -> herbrand_ground_uniform n l d B e g ->
    herbrand_ground_back n l d B e (DImplies g p h) p t
| HGB_and_l : forall n l d B (e : environment B) a b p t,
    herbrand_ground_back n l d B e a p t ->
    herbrand_ground_back n l d B e (DAnd a b) p t
| HGB_and_r : forall n l d B (e : environment B) a b p t,
    herbrand_ground_back n l d B e b p t ->
    herbrand_ground_back n l d B e (DAnd a b) p t
| HGB_forall : forall n l d B (e : environment B) c p t witness,
    runtime_term_wf n l witness -> no_logical_vars witness ->
    herbrand_ground_back n l d (option B) (extend_environment witness e)
      c p t ->
    herbrand_ground_back n l d B e (DForall c) p t.

(** Требуемый взаимный инвариант нормализации не предполагает выводимости
    целевой формулы: исходный вывод преобразуется вместе со всеми внутренними
    свидетелями. Корректность секвента передаётся явно, поскольку произвольный
    [uniform] не гарантирует корректность невыбранной альтернативы. *)
Lemma herbrand_ground_uniform_mutual :
  (forall n l d B (e : environment B) g,
    uniform n l d B e g ->
    forall d' (e' : environment B),
      context_wf n l d -> environment_wf n l e -> goal_wf n l g ->
      context_wf n l d' -> herbrand_ground_context_rel d d' ->
      herbrand_ground_env_rel e e' ->
      herbrand_ground_uniform n l d' B e' (herbrand_ground_goal g)) /\
  (forall n l d B (e : environment B) c p t,
    uniform_back n l d B e c p t ->
    forall d' (e' : environment B),
      context_wf n l d -> environment_wf n l e -> clause_wf n l c ->
      context_wf n l d' -> herbrand_ground_context_rel d d' ->
      herbrand_ground_env_rel e e' ->
      herbrand_ground_back n l d' B e' (herbrand_ground_clause c) p
        (logical_vars_to_zero t)).
Proof.
  apply uniform_renaming_mutind; intros; simpl in *.
  - constructor.
  - apply HGU_eq.
    rewrite (herbrand_ground_instantiate_rel B a e e' H4).
    rewrite (herbrand_ground_instantiate_rel B b e e' H4). now rewrite e0.
  - apply HGU_and; [eapply H | eapply H0]; eauto; tauto.
  - apply HGU_or_l. eapply H; eauto; tauto.
  - apply HGU_or_r. eapply H; eauto; tauto.
  - eapply HGU_exists with (t := logical_vars_to_zero t).
    + now apply logical_vars_to_zero_wf.
    + apply logical_vars_to_zero_no_logical.
    + eapply H; eauto; intros [x|]; simpl; auto.
  - apply HGU_forall.
    + exact H3.
    + intros x. rewrite (H5 x). apply logical_vars_to_zero_wf, H1.
    + now apply (proj1 herbrand_ground_formulas_wf).
    + eapply H; eauto.
      * eapply (context_wf_mono d n _ l); [lia|lia|exact H0].
      * intros [x|]; simpl.
        -- eapply (runtime_wf_mono _ n _ l); [lia|lia|apply H1].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ g n _ l); [lia|lia|exact H2].
      * eapply (context_wf_mono d' n _ l); [lia|lia|exact H3].
      * intros [x|]; simpl; auto.
  - apply HGU_implies. eapply H; eauto.
    + constructor; [split; tauto|exact H0].
    + tauto.
    + constructor; [|exact H3]. unfold closure_wf; simpl. split.
      * intros x. rewrite (H5 x). apply logical_vars_to_zero_wf, H1.
      * apply (proj2 herbrand_ground_formulas_wf); tauto.
    + intros c0 [<-|InD].
      * eexists; split; [left; reflexivity|constructor; exact H5].
      * destruct (H4 c0 InD) as [c' [InD' R]].
        exists c'; split; [right; exact InD'|exact R].
  - destruct (H4 c i) as [c' [Ic R]].
    pose proof H0 as W. apply Forall_forall with (x := c) in W; auto.
    destruct R.
    eapply HGU_atom with (c :=
      {| closure_binders := B0; closure_clause := herbrand_ground_clause c;
         closure_env := e'0 |}); simpl; [exact Ic|].
    rewrite (herbrand_ground_instantiate_rel B t e e' H5).
    unfold closure_wf in W; simpl in W; destruct W as [WE WC].
    eapply H; eauto.
  - apply HGB_fact. rewrite (herbrand_ground_instantiate_rel B h e e' H4).
    now rewrite e0.
  - apply HGB_rule.
    + rewrite (herbrand_ground_instantiate_rel B h e e' H5). now rewrite e0.
    + eapply H; eauto; tauto.
  - apply HGB_and_l. eapply H; eauto; tauto.
  - apply HGB_and_r. eapply H; eauto; tauto.
  - eapply HGB_forall with (witness := logical_vars_to_zero witness).
    + now apply logical_vars_to_zero_wf.
    + apply logical_vars_to_zero_no_logical.
    + eapply H; eauto; intros [x|]; simpl; auto.
Qed.

(** Специализация инварианта к закрытому запросу и пустому контексту:
    наблюдаемая цель не изменяется, а все внутренние свидетели ограничены
    конструкторами Эрбрана; используется взаимная лемма нормализации выше. *)
Lemma herbrand_ground_closed_uniform : forall g : goal Empty_set,
    closed_goal g -> uniform 0 0 [] Empty_set closed_environment g ->
    herbrand_ground_uniform 0 0 [] Empty_set closed_environment g.
Proof.
  intros g W D.
  pose proof (proj1 herbrand_ground_uniform_mutual 0 0 [] Empty_set
    closed_environment g D [] closed_environment) as H.
  assert (C : context_wf 0 0 []) by constructor.
  assert (E : environment_wf 0 0 closed_environment) by (intros []).
  specialize (H C E W C ltac:(intros c []) ltac:(intros [])).
  now rewrite (proj1 herbrand_ground_closed_formulas Empty_set g 0 W) in H.
Qed.

(** Ограничение на ground-свидетелей можно забыть: оба вида ground-выводов
    непосредственно отображаются в обычные равномерные выводы. *)
Scheme herbrand_ground_uniform_ind' :=
  Induction for herbrand_ground_uniform Sort Prop
with herbrand_ground_back_ind' :=
  Induction for herbrand_ground_back Sort Prop.
(** Объединённая схема позволяет одновременно забыть оба ограничения. *)
Combined Scheme herbrand_ground_derivation_ind from
  herbrand_ground_uniform_ind', herbrand_ground_back_ind'.

(** Каждый ground-вывод является обычным выводом того же секвента. *)
Lemma herbrand_ground_forget_mutual :
  (forall n l d B (e : environment B) g,
    herbrand_ground_uniform n l d B e g -> uniform n l d B e g) /\
  (forall n l d B (e : environment B) c p t,
    herbrand_ground_back n l d B e c p t ->
    uniform_back n l d B e c p t).
Proof.
  apply herbrand_ground_derivation_ind; intros; eauto using uniform,
    uniform_back.
Qed.
