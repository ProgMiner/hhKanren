From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureRenaming Pure.Uniform.PureUniformTransport
  tests.RuleReductionDemandAnnotations.

(** * Подъём границы для аннотированных выводов

    Перенос сопоставляет помеченные и непомеченные вхождения раздельно.
    Одинаковые пары не различаются по позиции, поскольку правило атома
    хранит лишь доказательство принадлежности контексту. Этот перенос служит
    работе с уже имеющимся размеченным чистым выводом; он не строит вывод и
    не превращает счётчик обращений в убывающий ранг. *)

(** Каждому исходному замыканию соответствует замыкание с той же меткой. *)
Definition demand_rename_context_rel (f : variable -> variable)
    (ctx ctx' : demand_context) : Prop :=
  forall mark c, In (mark, c) ctx ->
    exists c', In (mark, c') ctx' /\ rename_closure_rel f c c'.

(** Попозиционное отношение контекстов сохраняет также порядок и кратность
    пар. Оно сильнее отношения, необходимого правилу атома. *)
Definition demand_rename_context_pointwise (f : variable -> variable)
    (ctx ctx' : demand_context) : Prop :=
  Forall2 (fun a b => fst a = fst b /\
    rename_closure_rel f (snd a) (snd b)) ctx ctx'.

(** Попозиционное соответствие даёт соответствие каждого выбора по метке. *)
Lemma demand_rename_pointwise_member : forall f ctx ctx',
    demand_rename_context_pointwise f ctx ctx' ->
    demand_rename_context_rel f ctx ctx'.
Proof.
  intros f ctx ctx' R.
  induction R as [|[mark c] [mark' c'] xs ys [M C] R IH];
    intros tag d Member; simpl in *.
  - contradiction.
  - destruct Member as [E|Member].
    + inversion E; subst. exists c'. auto.
    + destruct (IH tag d Member) as [d' [InD Rel]].
      exists d'. auto.
Qed.

(** Взаимный перенос сохраняет счётчик обращений и все метки выбранных
    замыканий; формулы и окружения связаны полным переименованием. Взаимная
    индукция переносит выбранное вхождение по отношению контекстов; под
    квантором свежая переменная сдвигается вместе с границами. *)
Theorem demand_shift_mutual :
  (forall n l ctx B (e : environment B) g count,
    demand_uniform n l ctx B e g count ->
    forall n0 m0 l0 k0 r ctx' (e' : environment B),
      n = n0 + r -> l = l0 + r -> n0 <= m0 -> l0 <= k0 ->
      context_wf n l (demand_erase ctx) ->
      environment_wf n l e -> goal_wf n l g ->
      context_wf (m0 + r) (k0 + r) (demand_erase ctx') ->
      demand_rename_context_rel (rename_shift_variable n0 m0 l0 k0)
        ctx ctx' ->
      rename_env_rel (rename_shift_variable n0 m0 l0 k0) e e' ->
      demand_uniform (m0 + r) (k0 + r) ctx' B e'
        (rename_full_goal (rename_shift_variable n0 m0 l0 k0) g) count) /\
  (forall n l ctx B (e : environment B) c p t count,
    demand_back n l ctx B e c p t count ->
    forall n0 m0 l0 k0 r ctx' (e' : environment B),
      n = n0 + r -> l = l0 + r -> n0 <= m0 -> l0 <= k0 ->
      context_wf n l (demand_erase ctx) ->
      environment_wf n l e -> clause_wf n l c ->
      context_wf (m0 + r) (k0 + r) (demand_erase ctx') ->
      demand_rename_context_rel (rename_shift_variable n0 m0 l0 k0)
        ctx ctx' ->
      rename_env_rel (rename_shift_variable n0 m0 l0 k0) e e' ->
      demand_back (m0 + r) (k0 + r) ctx' B e'
        (rename_full_clause (rename_shift_variable n0 m0 l0 k0) c)
        p (rename_eigen_term (rename_shift_variable n0 m0 l0 k0) t) count).
Proof.
  apply demand_mutind; intros;
    match goal with
    | _ : _ = _ + ?depth |- _ => rename depth into depth_shift
    end;
    subst n; subst l; simpl in *.
  - constructor.
  - apply DU_eq.
    rewrite (rename_instantiate_rel B a e e' _ H8).
    rewrite (rename_instantiate_rel B b e e' _ H8). now rewrite e0.
  - apply DU_and; [eapply H | eapply H0]; eauto; tauto.
  - apply DU_or_l. eapply H; eauto; tauto.
  - apply DU_or_r. eapply H; eauto; tauto.
  - eapply DU_exists with
      (t := rename_eigen_term (rename_shift_variable n0 m0 l0 k0) t).
    + apply (rename_shift_proof_term t n0 m0 l0 k0 depth_shift H2 H3).
      assumption.
    + eapply (H n0 m0 l0 k0 depth_shift); eauto.
      all: unfold rename_env_rel in *; intros [x|]; simpl; auto.
  - apply DU_forall.
    + exact H7.
    + intros x. rewrite (H9 x).
      exact (rename_shift_proof_term (e x) n0 m0 l0 k0 depth_shift
        H2 H3 (H5 x)).
    + exact (proj1 rename_shift_formulas_wf _ g n0 m0 l0 k0 depth_shift
        H2 H3 H6).
    + replace (S (m0 + depth_shift)) with (m0 + S depth_shift) by lia.
      replace (S (k0 + depth_shift)) with (k0 + S depth_shift) by lia.
      eapply (H n0 m0 l0 k0 (S depth_shift));
        try reflexivity; try lia; eauto.
      * eapply (context_wf_mono (demand_erase ctx) (n0 + depth_shift) _
          (l0 + depth_shift)); [lia|lia|exact H4].
      * intros [x|]; simpl.
        -- eapply (runtime_wf_mono _ (n0 + depth_shift) _ (l0 + depth_shift));
             [lia|lia|apply H5].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ g (n0 + depth_shift) _
          (l0 + depth_shift));
          [lia|lia|exact H6].
      * eapply (context_wf_mono (demand_erase ctx') (m0 + depth_shift) _
          (k0 + depth_shift)); [lia|lia|exact H7].
      * intros [x|]; simpl; [apply H9|].
        rewrite (rename_shift_variable_fresh_depth n0 m0 l0 k0 depth_shift
          H2 H3).
        f_equal; f_equal; lia.
  - apply DU_implies. eapply (H n0 m0 l0 k0 depth_shift); eauto.
    + constructor; [split; tauto|exact H4].
    + tauto.
    + constructor; [|exact H7]. unfold closure_wf; simpl. split.
      * intros x. rewrite (H9 x).
        exact (rename_shift_proof_term (e x) n0 m0 l0 k0 depth_shift
          H2 H3 (H5 x)).
      * exact (proj2 rename_shift_formulas_wf _ c n0 m0 l0 k0 depth_shift
          H2 H3 (proj1 H6)).
    + intros mark c0 [Eq|InD].
      * inversion Eq; subst. eexists; split; [left; reflexivity|].
        constructor; exact H9.
      * destruct (H8 mark c0 InD) as [c' [InD' R]].
        exists c'; split; [right; exact InD'|exact R].
  - destruct (H8 mark c i) as [c' [Ic R]].
    pose proof H4 as W. apply Forall_forall with (x := c) in W.
    2: { unfold demand_erase. apply in_map_iff.
         exists (mark, c). auto. }
    destruct R.
    eapply DU_atom with (mark := mark) (c :=
      {| closure_binders := B0;
         closure_clause := rename_full_clause
           (rename_shift_variable n0 m0 l0 k0) c;
         closure_env := e'0 |}); simpl; [exact Ic|].
    rewrite (rename_instantiate_rel B t e e' _ H9).
    unfold closure_wf in W; simpl in W; destruct W as [WE WC].
    eapply (H n0 m0 l0 k0 depth_shift); eauto.
  - apply DB_fact. rewrite (rename_instantiate_rel B h e e' _ H8).
    now rewrite e0.
  - apply DB_rule.
    + rewrite (rename_instantiate_rel B h e e' _ H9). now rewrite e0.
    + eapply (H n0 m0 l0 k0 depth_shift); eauto; tauto.
  - apply DB_and_l. eapply H; eauto; tauto.
  - apply DB_and_r. eapply H; eauto; tauto.
  - eapply DB_forall with
      (witness := rename_eigen_term
        (rename_shift_variable n0 m0 l0 k0) witness).
    + apply (rename_shift_proof_term witness n0 m0 l0 k0 depth_shift H2 H3).
      assumption.
    + eapply (H n0 m0 l0 k0 depth_shift); eauto.
      all: unfold rename_env_rel in *; intros [x|]; simpl; auto.
Qed.

(** Корректный старый аннотированный контекст при сдвиге соответствует
    самому себе, причём исходная метка каждого вхождения сохраняется. *)
Lemma demand_rename_old_context : forall ctx n m l k,
    context_wf n l (demand_erase ctx) ->
    demand_rename_context_rel (rename_shift_variable n m l k) ctx ctx.
Proof.
  intros ctx n m l k W mark c Member.
  exists c; split; [exact Member|].
  apply rename_shift_old_closure.
  apply Forall_forall with (x := c) in W; [exact W|].
  unfold demand_erase. apply in_map_iff.
  exists (mark, c). now split.
Qed.

(** Внутри всеобщей цели локальная корректность позволяет перенести
    собственную переменную на новую границу без изменения счётчика. *)
Lemma demand_forall_bound : forall n m level ctx B
    (e : environment B) (g : goal (option B)) count,
    n <= m -> context_wf n level (demand_erase ctx) ->
    environment_wf n level e -> goal_wf n level g ->
    demand_uniform (S n) (S level) ctx (option B)
      (extend_environment (EVar (n, S level)) e) g count ->
    demand_uniform (S m) (S level) ctx (option B)
      (extend_environment (EVar (m, S level)) e) g count.
Proof.
  intros n m level ctx B e g count Bound D E G U.
  pose proof (proj1 demand_shift_mutual _ _ _ _ _ _ _ U
    n m level level 1 ctx (extend_environment (EVar (m, S level)) e)) as H.
  simpl in H.
  assert (DS : context_wf (S n) (S level) (demand_erase ctx)).
  { eapply (context_wf_mono (demand_erase ctx) n (S n) level (S level));
      [lia|lia|exact D]. }
  assert (ES : environment_wf (S n) (S level)
      (extend_environment (EVar (n, S level)) e)).
  { intros [x|]; simpl.
    - eapply (runtime_wf_mono (e x) n (S n) level (S level));
        [lia|lia|apply E].
    - split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia]. }
  assert (GS : goal_wf (S n) (S level) g).
  { eapply (proj1 formulas_wf_mono _ g n (S n) level (S level));
      [lia|lia|exact G]. }
  assert (DM : context_wf (S m) (S level) (demand_erase ctx)).
  { eapply (context_wf_mono (demand_erase ctx) n (S m) level (S level));
      [lia|lia|exact D]. }
  assert (R : demand_rename_context_rel
      (rename_shift_variable n m level level) ctx ctx).
  { now apply demand_rename_old_context. }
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

(** Увеличение границы сохраняет тот же аннотированный контекст, формулу
    и счётчик. Корректность корневой секвенции не предполагается:
    всеобщая цель предоставляет необходимые условия локально. Индукция
    сохраняет счётчик, а случай всеобщей цели использует предыдущий перенос
    собственного имени на новую границу. *)
Theorem demand_bound_mutual :
  (forall n level ctx B (e : environment B) g count,
    demand_uniform n level ctx B e g count ->
    forall m, n <= m -> demand_uniform m level ctx B e g count) /\
  (forall n level ctx B (e : environment B) c p t count,
    demand_back n level ctx B e c p t count ->
    forall m, n <= m -> demand_back m level ctx B e c p t count).
Proof.
  apply demand_mutind; intros.
  - constructor.
  - now apply DU_eq.
  - apply DU_and; [eapply H|eapply H0]; eauto.
  - apply DU_or_l. eapply H; eauto.
  - apply DU_or_r. eapply H; eauto.
  - eapply DU_exists; [|eapply H; eauto].
    eapply runtime_wf_mono; [eassumption|apply le_n|assumption].
  - apply DU_forall.
    + eapply context_wf_mono; [exact H0|apply le_n|exact c].
    + intros x. eapply runtime_wf_mono; [exact H0|apply le_n|apply e0].
    + eapply (proj1 formulas_wf_mono); [exact H0|apply le_n|exact g0].
    + eapply demand_forall_bound; eauto.
  - apply DU_implies. eapply H; eauto.
  - eapply DU_atom; [exact i|]. eapply H; eauto.
  - now apply DB_fact.
  - apply DB_rule; [exact e0|]. eapply H; eauto.
  - apply DB_and_l. eapply H; eauto.
  - apply DB_and_r. eapply H; eauto.
  - eapply DB_forall; [|eapply H; eauto].
    eapply runtime_wf_mono; [eassumption|apply le_n|assumption].
Qed.
