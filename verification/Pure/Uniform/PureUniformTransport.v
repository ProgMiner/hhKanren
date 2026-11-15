From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Pure.PureSolution Pure.Uniform.PureUniformRenaming.

(** * Перенос ограниченных равномерных выводов

    Кроме переименования нам понадобится сравнивать выводы после применения
    разных решений и увеличивать границу имён. Для этого сначала снабдим
    вывод верхней границей высоты и покажем, что всякий конечный вывод имеет
    такую границу. Поточечное соответствие окружений сохраняет вывод без
    обращения к функциональной экстенсиональности. *)

(** Поточечное равенство окружений сохраняет раскрытие терма. *)
Lemma instantiate_environment_pointwise : forall B (t : term B) e e',
    (forall x, e x = e' x) -> instantiate e t = instantiate e' t.
Proof.
  intros B t; induction t; intros e e' E; simpl; try reflexivity.
  - apply E.
  - now rewrite (IHt1 e e' E), (IHt2 e e' E).
Qed.

(** Замыкания с одной формулой соответствуют при поточечном равенстве
    окружений, не требующем равенства функций. *)
Inductive lifting_closure_rel : closure -> closure -> Prop :=
| lifting_closure_rel_intro : forall B (c : clause B) (e e' : environment B),
    (forall x, e x = e' x) ->
    lifting_closure_rel
      {| closure_binders := B; closure_clause := c; closure_env := e |}
      {| closure_binders := B; closure_clause := c; closure_env := e' |}.

(** Каждое замыкание каждого из двух контекстов представлено в другом. *)
Definition lifting_context_rel (d d' : context) : Prop :=
  (forall c, In c d -> exists c', In c' d' /\ lifting_closure_rel c c') /\
  (forall c', In c' d' -> exists c, In c d /\ lifting_closure_rel c c').

(** Корректность соответствующего контекста сохраняется поточечно. *)
Lemma lifting_context_rel_wf : forall n l d d',
    lifting_context_rel d d' -> context_wf n l d -> context_wf n l d'.
Proof.
  intros n l d d' [_ Back] W. apply Forall_forall. intros c' I.
  destruct (Back c' I) as [c [J R]].
  apply Forall_forall with (x := c) in W; [|exact J].
  destruct R. unfold closure_wf in *; simpl in *.
  destruct W as [E C]. split; [|exact C].
  intros x. rewrite <- H. apply E.
Qed.

(** Совместная индукция по прямому и обратному равномерным выводам. *)
Scheme lifting_uniform_ind := Induction for uniform Sort Prop
with lifting_uniform_back_ind := Induction for uniform_back Sort Prop.
(** Схема объединяет оба взаимозависимых случая. *)
Combined Scheme lifting_uniform_mutind from
  lifting_uniform_ind, lifting_uniform_back_ind.

(** Прямой и обратный равномерные выводы с числовой верхней границей высоты.
    У каждого непосредственного подвывода граница строго меньше; базовые
    правила допустимы на любой границе. Для бинарного правила обе ветви
    ограничиваются одним числом. *)
Inductive bounded_uniform : nat -> nat -> nat -> context -> forall B,
    environment B -> goal B -> Prop :=
| BU_true : forall h n l d B (e : environment B),
    bounded_uniform h n l d B e GTrue
| BU_eq : forall h n l d B (e : environment B) a b,
    instantiate e a = instantiate e b -> bounded_uniform h n l d B e (GEq a b)
| BU_and : forall h n l d B (e : environment B) a b,
    bounded_uniform h n l d B e a -> bounded_uniform h n l d B e b ->
    bounded_uniform (S h) n l d B e (GAnd a b)
| BU_or_l : forall h n l d B (e : environment B) a b,
    bounded_uniform h n l d B e a -> bounded_uniform (S h) n l d B e (GOr a b)
| BU_or_r : forall h n l d B (e : environment B) a b,
    bounded_uniform h n l d B e b -> bounded_uniform (S h) n l d B e (GOr a b)
| BU_exists : forall h n l d B (e : environment B) g t,
    proof_term n l t ->
    bounded_uniform h n l d (option B) (extend_environment t e) g ->
    bounded_uniform (S h) n l d B e (GExists g)
| BU_forall : forall h n l d B (e : environment B) g,
    context_wf n l d -> environment_wf n l e -> goal_wf n l (GForall g) ->
    bounded_uniform h (S n) (S l) d (option B)
      (extend_environment (EVar (n, S l)) e) g ->
    bounded_uniform (S h) n l d B e (GForall g)
| BU_implies : forall h n l d B (e : environment B) c g,
    bounded_uniform h n l
      ({| closure_binders := B; closure_clause := c; closure_env := e |} :: d)
      B e g -> bounded_uniform (S h) n l d B e (GImplies c g)
| BU_atom : forall h n l d B (e : environment B) p t c,
    In c d -> bounded_uniform_back h n l d (closure_binders c) (closure_env c)
      (closure_clause c) p (instantiate e t) ->
    bounded_uniform (S h) n l d B e (GAtom p t)
(** Обратные правила с посылкой добавляют единицу к границе подвывода;
    факт, как и прямые базовые правила, допустим при любой границе. *)
with bounded_uniform_back : nat -> nat -> nat -> context -> forall B,
    environment B -> clause B -> nat -> runtime_term -> Prop :=
| BUB_fact : forall h n l d B (e : environment B) p head t,
    instantiate e head = t ->
    bounded_uniform_back h n l d B e (DAtom p head) p t
| BUB_rule : forall h n l d B (e : environment B) g p head t,
    instantiate e head = t -> bounded_uniform h n l d B e g ->
    bounded_uniform_back (S h) n l d B e (DImplies g p head) p t
| BUB_and_l : forall h n l d B (e : environment B) a b p t,
    bounded_uniform_back h n l d B e a p t ->
    bounded_uniform_back (S h) n l d B e (DAnd a b) p t
| BUB_and_r : forall h n l d B (e : environment B) a b p t,
    bounded_uniform_back h n l d B e b p t ->
    bounded_uniform_back (S h) n l d B e (DAnd a b) p t
| BUB_forall : forall h n l d B (e : environment B) c p t witness,
    proof_term n l witness ->
    bounded_uniform_back h n l d (option B) (extend_environment witness e) c p t ->
    bounded_uniform_back (S h) n l d B e (DForall c) p t.

(** Совместная индукция учитывает переходы между обоими видами вывода. *)
Scheme bounded_uniform_mutual_ind := Induction for bounded_uniform Sort Prop
with bounded_uniform_back_mutual_ind := Induction for bounded_uniform_back Sort Prop.
(** Объединённая схема одновременно обрабатывает обе разновидности. *)
Combined Scheme bounded_uniform_mutind from
  bounded_uniform_mutual_ind, bounded_uniform_back_mutual_ind.

(** Увеличение числовой границы сохраняет оба вывода, не меняя секвенцию. *)
Lemma bounded_uniform_height_mono :
  (forall h n l d B (e : environment B) g,
    bounded_uniform h n l d B e g -> forall k, h <= k ->
    bounded_uniform k n l d B e g) /\
  (forall h n l d B (e : environment B) c p t,
    bounded_uniform_back h n l d B e c p t -> forall k, h <= k ->
    bounded_uniform_back k n l d B e c p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - now constructor.
  - destruct k; [lia|]. apply BU_and; [eapply H|eapply H0]; eauto; lia.
  - destruct k; [lia|]. apply BU_or_l. eapply H; eauto; lia.
  - destruct k; [lia|]. apply BU_or_r. eapply H; eauto; lia.
  - destruct k; [lia|]. eapply BU_exists; [exact p|]. eapply H; eauto; lia.
  - destruct k; [lia|]. apply BU_forall; try assumption. eapply H; eauto; lia.
  - destruct k; [lia|]. apply BU_implies. eapply H; eauto; lia.
  - destruct k; [lia|]. eapply BU_atom; [exact i|]. eapply H; eauto; lia.
  - now constructor.
  - destruct k; [lia|]. apply BUB_rule; [exact e0|]. eapply H; eauto; lia.
  - destruct k; [lia|]. apply BUB_and_l. eapply H; eauto; lia.
  - destruct k; [lia|]. apply BUB_and_r. eapply H; eauto; lia.
  - destruct k; [lia|]. eapply BUB_forall; [exact p0|]. eapply H; eauto; lia.
Qed.

(** Числовая аннотация не меняет логические правила: ограниченный вывод
    забывает высоту и даёт исходный прямой либо обратный вывод. *)
Lemma bounded_uniform_forget :
  (forall h n l d B (e : environment B) g,
    bounded_uniform h n l d B e g -> uniform n l d B e g) /\
  (forall h n l d B (e : environment B) c p t,
    bounded_uniform_back h n l d B e c p t -> uniform_back n l d B e c p t).
Proof.
  apply bounded_uniform_mutind; intros; eauto using uniform, uniform_back.
Qed.

(** Каждый конечный вывод имеет числовую верхнюю границу высоты. В бинарном
    случае границы подвыводов согласуются максимумом с помощью монотонности. *)
Lemma uniform_has_bounded_height :
  (forall n l d B (e : environment B) g, uniform n l d B e g ->
    exists h, bounded_uniform h n l d B e g) /\
  (forall n l d B (e : environment B) c p t, uniform_back n l d B e c p t ->
    exists h, bounded_uniform_back h n l d B e c p t).
Proof.
  apply lifting_uniform_mutind; intros.
  - exists 0. constructor.
  - exists 0. now constructor.
  - destruct H as [ht A], H0 as [kt B0]. exists (S (Nat.max ht kt)).
    apply BU_and.
    + eapply (proj1 bounded_uniform_height_mono); [exact A|apply Nat.le_max_l].
    + eapply (proj1 bounded_uniform_height_mono); [exact B0|apply Nat.le_max_r].
  - destruct H as [ht A]. exists (S ht). now apply BU_or_l.
  - destruct H as [ht A]. exists (S ht). now apply BU_or_r.
  - destruct H as [ht A]. exists (S ht). eapply BU_exists; eauto.
  - destruct H as [ht A]. exists (S ht). now apply BU_forall.
  - destruct H as [ht A]. exists (S ht). now apply BU_implies.
  - destruct H as [ht A]. exists (S ht). eapply BU_atom; eauto.
  - exists 0. now constructor.
  - destruct H as [ht A]. exists (S ht). apply BUB_rule; assumption.
  - destruct H as [ht A]. exists (S ht). now apply BUB_and_l.
  - destruct H as [ht A]. exists (S ht). now apply BUB_and_r.
  - destruct H as [ht A]. exists (S ht). eapply BUB_forall; eauto.
Qed.

(** Равномерный вывод переносится по поточечному соответствию окружений
    и замыканий, без функциональной экстенсиональности. *)
Lemma lifting_uniform_pointwise_mutual :
  (forall n l d B (e : environment B) g, uniform n l d B e g ->
    forall d' (e' : environment B), lifting_context_rel d d' ->
      (forall x, e x = e' x) -> uniform n l d' B e' g) /\
  (forall n l d B (e : environment B) c p t,
    uniform_back n l d B e c p t ->
    forall d' (e' : environment B), lifting_context_rel d d' ->
      (forall x, e x = e' x) -> uniform_back n l d' B e' c p t).
Proof.
  apply lifting_uniform_mutind; intros.
  - constructor.
  - apply U_eq. rewrite <- (instantiate_environment_pointwise B a e e' H0).
    rewrite <- (instantiate_environment_pointwise B b e e' H0). exact e0.
  - apply U_and; [eapply H|eapply H0]; eauto.
  - apply U_or_l. eapply H; eauto.
  - apply U_or_r. eapply H; eauto.
  - eapply U_exists; [exact p|]. eapply H; eauto.
    intros [x|]; simpl; auto.
  - apply U_forall.
    + eapply lifting_context_rel_wf; eauto.
    + intros x. rewrite <- H1. apply e0.
    + exact g0.
    + eapply H; eauto. intros [x|]; simpl; auto.
  - apply U_implies. eapply H; eauto.
    destruct H0 as [Forward Back]. split; intros c0 [<-|I].
    + eexists; split; [left; reflexivity|constructor; exact H1].
    + destruct (Forward c0 I) as [c' [I' R]].
      exists c'; split; [right; exact I'|exact R].
    + eexists; split; [left; reflexivity|constructor; exact H1].
    + destruct (Back c0 I) as [c' [I' R]].
      exists c'; split; [right; exact I'|exact R].
  - destruct (proj1 H0 c i) as [c' [I R]]. destruct R.
    eapply U_atom with (c := {| closure_binders := B0;
      closure_clause := c; closure_env := e'0 |}); simpl; [exact I|].
    rewrite <- (instantiate_environment_pointwise B t e e' H1).
    eapply H; eauto.
  - apply UB_fact. rewrite <- (instantiate_environment_pointwise B h e e' H0).
    exact e0.
  - apply UB_rule.
    + rewrite <- (instantiate_environment_pointwise B h e e' H1). exact e0.
    + eapply H; eauto.
  - apply UB_and_l. eapply H; eauto.
  - apply UB_and_r. eapply H; eauto.
  - eapply UB_forall; [exact p0|]. eapply H; eauto.
    intros [x|]; simpl; auto.
Qed.

(** Поточечная замена окружений и соответствующих замыканий сохраняет ту же
    числовую границу обоих выводов; равенство функций не используется. *)
Lemma bounded_uniform_pointwise_mutual :
  (forall h n l d B (e : environment B) g, bounded_uniform h n l d B e g ->
    forall d' (e' : environment B), lifting_context_rel d d' ->
      (forall x, e x = e' x) -> bounded_uniform h n l d' B e' g) /\
  (forall h n l d B (e : environment B) c p t,
    bounded_uniform_back h n l d B e c p t ->
    forall d' (e' : environment B), lifting_context_rel d d' ->
      (forall x, e x = e' x) -> bounded_uniform_back h n l d' B e' c p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - apply BU_eq. rewrite <- (instantiate_environment_pointwise B a e e' H0).
    rewrite <- (instantiate_environment_pointwise B b e e' H0). exact e0.
  - apply BU_and; [eapply H|eapply H0]; eauto.
  - apply BU_or_l. eapply H; eauto.
  - apply BU_or_r. eapply H; eauto.
  - eapply BU_exists; [exact p|]. eapply H; eauto.
    intros [x|]; simpl; auto.
  - apply BU_forall.
    + eapply lifting_context_rel_wf; eauto.
    + intros x. rewrite <- H1. apply e0.
    + exact g0.
    + eapply H; eauto. intros [x|]; simpl; auto.
  - apply BU_implies. eapply H; eauto.
    destruct H0 as [Forward Back]. split; intros c0 [<-|I].
    + eexists; split; [left; reflexivity|constructor; exact H1].
    + destruct (Forward c0 I) as [c' [I' R]].
      exists c'; split; [right; exact I'|exact R].
    + eexists; split; [left; reflexivity|constructor; exact H1].
    + destruct (Back c0 I) as [c' [I' R]].
      exists c'; split; [right; exact I'|exact R].
  - destruct (proj1 H0 c i) as [c' [I R]]. destruct R.
    eapply BU_atom with (c := {| closure_binders := B0;
      closure_clause := c; closure_env := e'0 |}); simpl; [exact I|].
    rewrite <- (instantiate_environment_pointwise B t e e' H1).
    eapply H; eauto.
  - apply BUB_fact. rewrite <- (instantiate_environment_pointwise B head e e' H0).
    exact e0.
  - apply BUB_rule.
    + rewrite <- (instantiate_environment_pointwise B head e e' H1). exact e0.
    + eapply H; eauto.
  - apply BUB_and_l. eapply H; eauto.
  - apply BUB_and_r. eapply H; eauto.
  - eapply BUB_forall; [exact p0|]. eapply H; eauto.
    intros [x|]; simpl; auto.
Qed.

(** Локальный сдвиг eigen-переменных сохраняет высоту взаимных выводов.
    На глубине [r] обе границы возросли на [r]; корректность локальной
    секвенции передаётся явно и не предполагается для внешней секвенции. *)
Lemma bounded_uniform_shift_mutual :
  (forall h n l d B (e : environment B) g,
    bounded_uniform h n l d B e g ->
    forall n0 m0 l0 k0 r d' (e' : environment B),
      n = n0 + r -> l = l0 + r -> n0 <= m0 -> l0 <= k0 ->
      context_wf n l d -> environment_wf n l e -> goal_wf n l g ->
      context_wf (m0 + r) (k0 + r) d' ->
      rename_context_rel (rename_shift_variable n0 m0 l0 k0) d d' ->
      rename_env_rel (rename_shift_variable n0 m0 l0 k0) e e' ->
      bounded_uniform h (m0 + r) (k0 + r) d' B e'
        (rename_full_goal (rename_shift_variable n0 m0 l0 k0) g)) /\
  (forall h n l d B (e : environment B) c p t,
    bounded_uniform_back h n l d B e c p t ->
    forall n0 m0 l0 k0 r d' (e' : environment B),
      n = n0 + r -> l = l0 + r -> n0 <= m0 -> l0 <= k0 ->
      context_wf n l d -> environment_wf n l e -> clause_wf n l c ->
      context_wf (m0 + r) (k0 + r) d' ->
      rename_context_rel (rename_shift_variable n0 m0 l0 k0) d d' ->
      rename_env_rel (rename_shift_variable n0 m0 l0 k0) e e' ->
      bounded_uniform_back h (m0 + r) (k0 + r) d' B e'
        (rename_full_clause (rename_shift_variable n0 m0 l0 k0) c)
        p (rename_full_term (rename_shift_variable n0 m0 l0 k0) t)).
Proof.
  apply bounded_uniform_mutind; intros; subst n; subst l; simpl in *.
  - constructor.
  - apply BU_eq.
    rewrite (rename_instantiate_rel B a e e' _ H8).
    rewrite (rename_instantiate_rel B b e e' _ H8). now rewrite e0.
  - apply BU_and; [eapply H | eapply H0]; eauto; tauto.
  - apply BU_or_l. eapply H; eauto; tauto.
  - apply BU_or_r. eapply H; eauto; tauto.
  - eapply BU_exists with
      (t := rename_full_term (rename_shift_variable n0 m0 l0 k0) t).
    + exact (rename_shift_proof_term t n0 m0 l0 k0 r H2 H3 p).
    + eapply (H n0 m0 l0 k0 r); eauto using rename_env_rel_extend.
      intros [x|]; simpl; auto.
  - apply BU_forall.
    + exact H7.
    + intros x. rewrite (H9 x).
      exact (rename_shift_proof_term (e x) n0 m0 l0 k0 r H2 H3 (H5 x)).
    + exact (proj1 rename_shift_formulas_wf _ g n0 m0 l0 k0 r H2 H3 H6).
    + replace (S (m0 + r)) with (m0 + S r) by lia.
      replace (S (k0 + r)) with (k0 + S r) by lia.
      eapply (H n0 m0 l0 k0 (S r)); try reflexivity; try lia; eauto.
      * eapply (context_wf_mono d (n0 + r) _ (l0 + r)); [lia|lia|exact H4].
      * intros [x|]; simpl.
        -- eapply (runtime_wf_mono _ (n0 + r) _ (l0 + r));
             [lia|lia|apply H5].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ g (n0 + r) _ (l0 + r));
          [lia|lia|exact H6].
      * eapply (context_wf_mono d' (m0 + r) _ (k0 + r)); [lia|lia|exact H7].
      * intros [x|]; simpl; [apply H9|].
        rewrite (rename_shift_variable_fresh_depth n0 m0 l0 k0 r H2 H3).
        f_equal; f_equal; lia.
  - apply BU_implies. eapply (H n0 m0 l0 k0 r); eauto.
    + constructor; [split; tauto|exact H4].
    + tauto.
    + constructor; [|exact H7]. unfold closure_wf; simpl. split.
      * intros x. rewrite (H9 x).
        exact (rename_shift_proof_term (e x) n0 m0 l0 k0 r H2 H3 (H5 x)).
      * exact (proj2 rename_shift_formulas_wf _ c n0 m0 l0 k0 r H2 H3
          (proj1 H6)).
    + intros c0 [<-|InD].
      * eexists; split; [left; reflexivity|constructor; exact H9].
      * destruct (H8 c0 InD) as [c' [InD' R]].
        exists c'; split; [right; exact InD'|exact R].
  - destruct (H8 c i) as [c' [Ic R]].
    pose proof H4 as W. apply Forall_forall with (x := c) in W; auto.
    destruct R.
    eapply BU_atom with (c :=
      {| closure_binders := B0;
         closure_clause := rename_full_clause
           (rename_shift_variable n0 m0 l0 k0) c;
         closure_env := e'0 |}); simpl; [exact Ic|].
    rewrite (rename_instantiate_rel B t e e' _ H9).
    unfold closure_wf in W; simpl in W; destruct W as [WE WC].
    eapply (H n0 m0 l0 k0 r); eauto.
  - apply BUB_fact. rewrite (rename_instantiate_rel B head e e' _ H8).
    now rewrite e0.
  - apply BUB_rule.
    + rewrite (rename_instantiate_rel B head e e' _ H9). now rewrite e0.
    + eapply (H n0 m0 l0 k0 r); eauto; tauto.
  - apply BUB_and_l. eapply H; eauto; tauto.
  - apply BUB_and_r. eapply H; eauto; tauto.
  - eapply BUB_forall with
      (witness := rename_full_term
        (rename_shift_variable n0 m0 l0 k0) witness).
    + exact (rename_shift_proof_term witness n0 m0 l0 k0 r H2 H3 p0).
    + eapply (H n0 m0 l0 k0 r); eauto using rename_env_rel_extend.
      intros [x|]; simpl; auto.
Qed.

(** Преобразованные ограниченные контексты соответствуют друг другу без
    равенства функциональных окружений и без ограничений на образы решений. *)
Lemma solution_context_same_below : forall d n l rho q,
    context_wf n l d -> same_below n rho q ->
    lifting_context_rel (solution_context rho d) (solution_context q d).
Proof.
  intros d n l rho q W S. split; intros c I;
    unfold solution_context in *; apply in_map_iff in I;
    destruct I as [[B p e] [E I]]; subst c.
  - exists (solution_closure q
      {| closure_binders := B; closure_clause := p; closure_env := e |}).
    split; [apply in_map; exact I|].
    pose proof W as C. apply Forall_forall with (x :=
      {| closure_binders := B; closure_clause := p; closure_env := e |}) in C;
      [|exact I].
    destruct C as [Env Clause]. simpl in *; unfold solution_closure; simpl.
    rewrite (proj2 solution_formulas_same_below B p n l rho q Clause S).
    constructor. eapply solution_environment_same_below; eauto.
  - exists (solution_closure rho
      {| closure_binders := B; closure_clause := p; closure_env := e |}).
    split; [apply in_map; exact I|].
    pose proof W as C. apply Forall_forall with (x :=
      {| closure_binders := B; closure_clause := p; closure_env := e |}) in C;
      [|exact I].
    destruct C as [Env Clause]. simpl in *; unfold solution_closure; simpl.
    rewrite (proj2 solution_formulas_same_below B p n l rho q Clause S).
    constructor. eapply solution_environment_same_below; eauto.
Qed.

(** При неизменной границе вывод секвенции после применения одного решения
    переносится на другое, совпадающее с ним ниже границы. Исходные формула,
    контекст и окружение ограничены, но образы решений могут быть неограничены. *)
Lemma solution_uniform_same_below : forall B (g : goal B) d
    (e : environment B) n l rho q,
    context_wf n l d -> environment_wf n l e -> goal_wf n l g ->
    same_below n rho q ->
    uniform n l (solution_context rho d) B (solution_environment rho e)
      (solution_goal rho g) ->
    uniform n l (solution_context q d) B (solution_environment q e)
      (solution_goal q g).
Proof.
  intros B g d e n l rho q D E G S U.
  rewrite <- (proj1 solution_formulas_same_below B g n l rho q G S).
  eapply (proj1 lifting_uniform_pointwise_mutual); [exact U| |].
  - eapply solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.

(** Совпадение решений на исходной границе сохраняет высоту прямого вывода
    преобразованной секвенции; сами образы решений могут быть неограничены. *)
Lemma bounded_solution_uniform_same_below : forall h B (g : goal B) d
    (e : environment B) n l rho q,
    context_wf n l d -> environment_wf n l e -> goal_wf n l g ->
    same_below n rho q ->
    bounded_uniform h n l (solution_context rho d) B (solution_environment rho e)
      (solution_goal rho g) ->
    bounded_uniform h n l (solution_context q d) B (solution_environment q e)
      (solution_goal q g).
Proof.
  intros h B g d e n l rho q D E G S U.
  rewrite <- (proj1 solution_formulas_same_below B g n l rho q G S).
  eapply (proj1 bounded_uniform_pointwise_mutual); [exact U| |].
  - eapply solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.

(** То же свойство для обратного вывода: ограничена исходная программная формула,
    окружение и исходный терм цели, но не их образы при решении. *)
Lemma bounded_solution_back_same_below : forall h B (c : clause B) d
    (e : environment B) n l p target rho q,
    context_wf n l d -> environment_wf n l e -> clause_wf n l c ->
    ids_below n target -> same_below n rho q ->
    bounded_uniform_back h n l (solution_context rho d) B
      (solution_environment rho e) (solution_clause rho c) p
      (instance rho target) ->
    bounded_uniform_back h n l (solution_context q d) B
      (solution_environment q e) (solution_clause q c) p
      (instance q target).
Proof.
  intros h B c d e n l p target rho q D E C T S U.
  rewrite <- (proj2 solution_formulas_same_below B c n l rho q C S).
  rewrite <- (instance_same_below n rho q target T S).
  eapply (proj2 bounded_uniform_pointwise_mutual); [exact U| |].
  - eapply solution_context_same_below; eauto.
  - eapply solution_environment_same_below; eauto.
Qed.

(** При расширении числовой границы переименовываются только eigen-переменные
    уровней выше исходного. Переменные старых уровней сохраняются независимо от
    величины идентификатора, в том числе внутри неограниченных образов решения. *)
Definition lifting_eigen_shift (n m level : nat) (x : variable) : variable :=
  if Nat.leb (snd x) level then x else (fst x + (m - n), snd x).

(** Переименование инъективно: оно сохраняет уровень и на каждом уровне
    является либо тождеством, либо прибавлением одной и той же константы. *)
Lemma lifting_eigen_shift_injective : forall n m level x y,
    lifting_eigen_shift n m level x = lifting_eigen_shift n m level y ->
    x = y.
Proof.
  intros n m level [i j] [k h] E.
  unfold lifting_eigen_shift in E; simpl in E.
  destruct (Nat.leb j level) eqn:J; destruct (Nat.leb h level) eqn:H;
    inversion E; subst; try reflexivity;
    apply Nat.leb_le in J || apply Nat.leb_gt in J;
    apply Nat.leb_le in H || apply Nat.leb_gt in H; f_equal; lia.
Qed.

(** Имена исходной области неподвижны без условия на идентификатор. *)
Lemma lifting_eigen_shift_old : forall n m level x,
    snd x <= level -> lifting_eigen_shift n m level x = x.
Proof.
  intros n m level x L. unfold lifting_eigen_shift.
  rewrite (proj2 (Nat.leb_le _ _) L). reflexivity.
Qed.

(** На любой глубине свежий параметр правила всеобщности переходит в
    соответствующий параметр увеличенной границы, сохраняя уровень. *)
Lemma lifting_eigen_shift_fresh : forall n m level depth,
    n <= m ->
    lifting_eigen_shift n m level (n + depth, S (level + depth)) =
      (m + depth, S (level + depth)).
Proof.
  intros n m level depth Bound. unfold lifting_eigen_shift; cbn [fst snd].
  assert (E : Nat.leb (S (level + depth)) level = false)
    by (apply Nat.leb_gt; lia).
  rewrite E. f_equal; lia.
Qed.

(** Переименование затрагивает только eigen-переменные; логические и связанные
    переменные, константы и форма терма остаются прежними. *)
Fixpoint lifting_rename_term {B} (f : variable -> variable) (t : term B)
    : term B :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar (f x)
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (lifting_rename_term f a) (lifting_rename_term f b)
  end.

(** Терм исходной области видимости неподвижен при сдвиге, даже если его
    идентификаторы никак не ограничены. *)
Lemma lifting_rename_scoped_old : forall t n m level,
    scoped_term level t ->
    lifting_rename_term (lifting_eigen_shift n m level) t = t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n m level S;
    simpl in *; try reflexivity.
  - rewrite lifting_eigen_shift_old; [reflexivity|exact S].
  - destruct S as [A B]. now rewrite (IH n m level A), (IH' n m level B).
Qed.

(** Любой допустимый свидетель на данной глубине остаётся допустимым после
    переименования; логические переменные не сдвигаются, уровни сохраняются. *)
Lemma lifting_rename_proof_term : forall t n m level depth,
    n <= m -> proof_term (n + depth) (level + depth) t ->
    proof_term (m + depth) (level + depth)
      (lifting_rename_term (lifting_eigen_shift n m level) t).
Proof.
  induction t as [x|[i j]|x|c|a IH b IH'];
    intros n m level depth Bound [Ids Scoped]; simpl in *.
  - split.
    + unfold ids_below in *. simpl in *. intros k [<-|[]].
      specialize (Ids (fst x) (or_introl eq_refl)). lia.
    + exact Scoped.
  - unfold ids_below in Ids. simpl in Ids.
    specialize (Ids i (or_introl eq_refl)).
    unfold lifting_eigen_shift; cbn [fst snd].
    destruct (Nat.leb j level); split; simpl; try exact Scoped;
      unfold ids_below; simpl; intros k [<-|[]]; lia.
  - destruct x.
  - split; [unfold ids_below; simpl; intuition|exact Scoped].
  - apply ids_below_pair in Ids as [A B]. destruct Scoped as [C D].
    destruct (IH n m level depth Bound (conj A C)) as [A' C'].
    destruct (IH' n m level depth Bound (conj B D)) as [B' D'].
    split; simpl; auto. apply ids_below_pair; auto.
Qed.

(** Всеобщий узел локально ограничивает всю свою секвенцию. Поэтому сдвиг
    применяется только к выводу тела: старые формула, контекст и окружение
    остаются неподвижными, а eigen-переменная переносится на новую границу. *)
Lemma lifting_uniform_forall_bound : forall n m level d B
    (e : environment B) (g : goal (option B)),
    n <= m -> context_wf n level d -> environment_wf n level e ->
    goal_wf n level g ->
    uniform (S n) (S level) d (option B)
      (extend_environment (EVar (n, S level)) e) g ->
    uniform (S m) (S level) d (option B)
      (extend_environment (EVar (m, S level)) e) g.
Proof.
  intros n m level d B e g Bound D E G U.
  pose proof (proj1 uniform_shift_mutual _ _ _ _ _ _ U
    n m level level 1 d (extend_environment (EVar (m, S level)) e)) as H.
  simpl in H.
  assert (DS : context_wf (S n) (S level) d).
  { eapply (context_wf_mono d n (S n) level (S level)); [lia|lia|exact D]. }
  assert (ES : environment_wf (S n) (S level)
      (extend_environment (EVar (n, S level)) e)).
  { intros [x|]; simpl.
    - eapply (runtime_wf_mono (e x) n (S n) level (S level));
        [lia|lia|apply E].
    - split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia]. }
  assert (GS : goal_wf (S n) (S level) g).
  { eapply (proj1 formulas_wf_mono _ g n (S n) level (S level));
      [lia|lia|exact G]. }
  assert (DM : context_wf (S m) (S level) d).
  { eapply (context_wf_mono d n (S m) level (S level)); [lia|lia|exact D]. }
  assert (R : rename_context_rel
      (rename_shift_variable n m level level) d d).
  { intros c Ic. exists c; split; [exact Ic|].
    apply rename_shift_old_closure.
    apply Forall_forall with (x := c) in D; assumption. }
  assert (ER : rename_env_rel (rename_shift_variable n m level level)
      (extend_environment (EVar (n, S level)) e)
      (extend_environment (EVar (m, S level)) e)).
  { intros [x|]; simpl.
    - symmetry. apply rename_shift_old_runtime, E.
    - rewrite rename_shift_variable_fresh by lia. reflexivity. }
  rewrite !Nat.add_1_r in H.
  specialize (H eq_refl eq_refl Bound (le_n _) DS ES GS DM R ER).
  rewrite (proj1 rename_shift_old_formulas (option B) g n m level level G)
    in H.
  exact H.
Qed.

(** Границу идентификаторов можно увеличить, сохранив секвенцию буквально.
    Для произвольных узлов корректность цели или контекста не требуется:
    единственный всеобщный узел использует свои локальные предпосылки и
    переименование только собственного подвывода. *)
Lemma lifting_uniform_bound_mutual :
  (forall n level d B (e : environment B) g,
    uniform n level d B e g -> forall m, n <= m -> uniform m level d B e g) /\
  (forall n level d B (e : environment B) c p t,
    uniform_back n level d B e c p t -> forall m, n <= m ->
    uniform_back m level d B e c p t).
Proof.
  apply lifting_uniform_mutind; intros.
  - constructor.
  - now apply U_eq.
  - apply U_and; [eapply H|eapply H0]; eauto.
  - apply U_or_l. eapply H; eauto.
  - apply U_or_r. eapply H; eauto.
  - eapply U_exists; [|eapply H; eauto].
    destruct p as [Ids Scoped]. split; [eapply ids_below_mono; eauto|exact Scoped].
  - apply U_forall.
    + eapply context_wf_mono; [exact H0|apply le_n|exact c].
    + intros x. eapply runtime_wf_mono; [exact H0|apply le_n|apply e0].
    + eapply (proj1 formulas_wf_mono); [exact H0|apply le_n|exact g0].
    + eapply lifting_uniform_forall_bound; eauto.
  - apply U_implies. eapply H; eauto.
  - eapply U_atom; [exact i|]. eapply H; eauto.
  - now apply UB_fact.
  - apply UB_rule; [exact e0|]. eapply H; eauto.
  - apply UB_and_l. eapply H; eauto.
  - apply UB_and_r. eapply H; eauto.
  - eapply UB_forall; [|eapply H; eauto].
    destruct p0 as [Ids Scoped]. split; [eapply ids_below_mono; eauto|exact Scoped].
Qed.

(** Локальный перенос eigen-переменной всеобщего правила не увеличивает
    высоту подвывода, поскольку сдвиг применяется к нему поэлементно. *)
Lemma bounded_uniform_forall_bound : forall h n m level d B
    (e : environment B) (g : goal (option B)),
    n <= m -> context_wf n level d -> environment_wf n level e ->
    goal_wf n level g ->
    bounded_uniform h (S n) (S level) d (option B)
      (extend_environment (EVar (n, S level)) e) g ->
    bounded_uniform h (S m) (S level) d (option B)
      (extend_environment (EVar (m, S level)) e) g.
Proof.
  intros h n m level d B e g Bound D E G U.
  pose proof (proj1 bounded_uniform_shift_mutual _ _ _ _ _ _ _ U
    n m level level 1 d (extend_environment (EVar (m, S level)) e)) as H.
  simpl in H.
  assert (DS : context_wf (S n) (S level) d).
  { eapply (context_wf_mono d n (S n) level (S level)); [lia|lia|exact D]. }
  assert (ES : environment_wf (S n) (S level)
      (extend_environment (EVar (n, S level)) e)).
  { intros [x|]; simpl.
    - eapply (runtime_wf_mono (e x) n (S n) level (S level));
        [lia|lia|apply E].
    - split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia]. }
  assert (GS : goal_wf (S n) (S level) g).
  { eapply (proj1 formulas_wf_mono _ g n (S n) level (S level));
      [lia|lia|exact G]. }
  assert (DM : context_wf (S m) (S level) d).
  { eapply (context_wf_mono d n (S m) level (S level)); [lia|lia|exact D]. }
  assert (R : rename_context_rel
      (rename_shift_variable n m level level) d d).
  { intros c Ic. exists c; split; [exact Ic|].
    apply rename_shift_old_closure.
    apply Forall_forall with (x := c) in D; assumption. }
  assert (ER : rename_env_rel (rename_shift_variable n m level level)
      (extend_environment (EVar (n, S level)) e)
      (extend_environment (EVar (m, S level)) e)).
  { intros [x|]; simpl.
    - symmetry. apply rename_shift_old_runtime, E.
    - rewrite rename_shift_variable_fresh by lia. reflexivity. }
  rewrite !Nat.add_1_r in H.
  specialize (H eq_refl eq_refl Bound (le_n _) DS ES GS DM R ER).
  rewrite (proj1 rename_shift_old_formulas (option B) g n m level level G)
    in H. exact H.
Qed.

(** Увеличение границы идентификаторов сохраняет секвенцию и высоту
    вывода. В случае всеобщности переименовывается только локальный подвывод. *)
Lemma bounded_uniform_bound_mutual :
  (forall h n level d B (e : environment B) g,
    bounded_uniform h n level d B e g -> forall m, n <= m ->
    bounded_uniform h m level d B e g) /\
  (forall h n level d B (e : environment B) c p t,
    bounded_uniform_back h n level d B e c p t -> forall m, n <= m ->
    bounded_uniform_back h m level d B e c p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - now apply BU_eq.
  - apply BU_and; [eapply H|eapply H0]; eauto.
  - apply BU_or_l. eapply H; eauto.
  - apply BU_or_r. eapply H; eauto.
  - eapply BU_exists; [|eapply H; eauto].
    destruct p as [Ids Scoped]. split; [eapply ids_below_mono; eauto|exact Scoped].
  - apply BU_forall.
    + eapply context_wf_mono; [exact H0|apply le_n|exact c].
    + intros x. eapply runtime_wf_mono; [exact H0|apply le_n|apply e0].
    + eapply (proj1 formulas_wf_mono); [exact H0|apply le_n|exact g0].
    + eapply bounded_uniform_forall_bound; eauto.
  - apply BU_implies. eapply H; eauto.
  - eapply BU_atom; [exact i|]. eapply H; eauto.
  - now apply BUB_fact.
  - apply BUB_rule; [exact e0|]. eapply H; eauto.
  - apply BUB_and_l. eapply H; eauto.
  - apply BUB_and_r. eapply H; eauto.
  - eapply BUB_forall; [|eapply H; eauto].
    destruct p0 as [Ids Scoped]. split; [eapply ids_below_mono; eauto|exact Scoped].
Qed.
