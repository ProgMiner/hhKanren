From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Pure.Uniform.PureUniformLemmaReuse
  Pure.Uniform.PureUniformObservations Rule.Preparation.RulePreparation.

Module RP := RulePreparation.

Require Export Rule.Derived.RuleDerivedEnvironment.

(** * Перенос равномерного вывода при подстановке имён *)

(** ** Согласование окружений замыканий и контекстов *)

(** Согласованные замыкания могут иметь различные типы имён: второе
    получается capture-avoiding подстановкой и согласованным окружением. *)
Definition full_env_closure_rel (n l : nat) (c c' : closure) : Prop :=
  exists (C : Type) (f : closure_binders c -> term C) (e : environment C),
    c' = {| closure_binders := C;
            closure_clause := full_env_clause f (closure_clause c);
            closure_env := e |} /\
    (forall b, formula_term_wf n l (f b)) /\
    forall b, closure_env c b = apply_bound_env e (f b).

(** Для выбора программной формулы требуются представители в обоих
    направлениях, но порядок и кратность контекста несущественны. *)
Definition full_env_context_rel (n l : nat) (D D' : context) : Prop :=
  (forall c, In c D -> exists c', In c' D' /\ full_env_closure_rel n l c c') /\
  (forall c', In c' D' -> exists c, In c D /\ full_env_closure_rel n l c c').

(** Тождественная подстановка связанных имён оставляет контекст в этом
    отношении к самому себе, независимо от его содержимого. *)
Lemma full_env_context_rel_refl : forall n l D,
  full_env_context_rel n l D D.
Proof.
  intros n l D.
  assert (R : forall c, full_env_closure_rel n l c c).
  { intros [B d e]. unfold full_env_closure_rel; simpl.
    exists B, (@BVar B), e. split.
    - f_equal. symmetry. apply (proj2 full_env_identity_formulas). reflexivity.
    - split; [intros b; simpl; exact I|intros b; reflexivity]. }
  split; intros c I; exists c; auto.
Qed.

(** Увеличение границ не нарушает согласование замыканий. *)
Lemma full_env_closure_rel_mono : forall n l m k c c',
  n <= m -> l <= k -> full_env_closure_rel n l c c' ->
  full_env_closure_rel m k c c'.
Proof.
  intros n l m k c c' N L [C [f [e [E [WF Agree]]]]].
  exists C, f, e. split; [exact E|]. split; [|exact Agree].
  intros b. eapply formula_term_wf_mono; eauto.
Qed.

(** То же для обоих направлений соответствия контекстов. *)
Lemma full_env_context_rel_mono : forall n l m k D D',
  n <= m -> l <= k -> full_env_context_rel n l D D' ->
  full_env_context_rel m k D D'.
Proof.
  intros n l m k D D' N L [F R]. split.
  - intros c I. destruct (F c I) as [c' [I' Rel]].
    exists c'; split; [exact I'|].
    eapply full_env_closure_rel_mono; eauto.
  - intros c' I'. destruct (R c' I') as [c [I Rel]].
    exists c; split; [exact I|].
    eapply full_env_closure_rel_mono; eauto.
Qed.

(** ** Перенос вывода при подстановке связанных имён *)

(** Прямой перенос равномерного вывода и обратной цепочки через
    произвольную корректную подстановку связанных имён. *)
Lemma full_env_uniform_forward :
  (forall n l D B (e : environment B) g, uniform n l D B e g ->
    forall C (f : B -> term C) (e' : environment C) D',
      context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
      context_wf n l D' -> environment_wf n l e' ->
      (forall b, formula_term_wf n l (f b)) ->
      full_env_context_rel n l D D' ->
      (forall b, e b = apply_bound_env e' (f b)) ->
      uniform n l D' C e' (full_env_goal f g)) /\
  (forall n l D B (e : environment B) d p t,
    uniform_back n l D B e d p t ->
    forall C (f : B -> term C) (e' : environment C) D',
      context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
      context_wf n l D' -> environment_wf n l e' ->
      (forall b, formula_term_wf n l (f b)) ->
      full_env_context_rel n l D D' ->
      (forall b, e b = apply_bound_env e' (f b)) ->
      uniform_back n l D' C e' (full_env_clause f d) p t).
Proof.
  apply uniform_renaming_mutind; intros.
  - apply U_true.
  - apply U_eq.
    rewrite !full_env_instantiate_term.
    rewrite <- (apply_bound_env_pointwise B a e
      (fun b => apply_bound_env e' (f b))).
    + rewrite <- (apply_bound_env_pointwise B b e
        (fun b => apply_bound_env e' (f b))); eauto.
    + auto.
  - apply U_and; [eapply H|eapply H0]; eauto; simpl in *; tauto.
  - apply U_or_l. eapply H; eauto; simpl in *; tauto.
  - apply U_or_r. eapply H; eauto; simpl in *; tauto.
  - eapply U_exists; [exact p|]. eapply H; eauto.
    + intros [z|]; simpl; [apply H1|exact p].
    + intros [z|]; simpl; [apply H4|exact p].
    + apply full_env_lift_wf. exact H5.
    + intros [z|]; rewrite full_env_lift_instantiate; simpl; auto.
  - cbn [full_env_goal].
    apply U_forall; [exact H3|exact H4| |].
    + apply (proj1 full_env_formulas_wf).
      * apply full_env_lift_wf. exact H5.
      * exact H2.
    + eapply H; eauto.
      * eapply (context_wf_mono d n (S n) l (S l)); [lia|lia|exact H0].
      * intros [z|]; simpl.
        -- eapply (runtime_wf_mono _ n (S n) l (S l));
             [lia|lia|apply H1].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ g n (S n) l (S l));
          [lia|lia|exact H2].
      * eapply (context_wf_mono D' n (S n) l (S l)); [lia|lia|exact H3].
      * intros [z|]; simpl.
        -- eapply (runtime_wf_mono _ n (S n) l (S l));
             [lia|lia|apply H4].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * apply full_env_lift_wf. intros b.
        eapply (formula_term_wf_mono _ _ n (S n) l (S l));
          [lia|lia|apply H5].
      * eapply (full_env_context_rel_mono n l (S n) (S l));
          [lia|lia|exact H6].
      * intros [z|]; rewrite full_env_lift_instantiate; simpl; auto.
  - cbn [full_env_goal]. apply U_implies. eapply H; eauto.
    + constructor; [simpl; split; [exact H1|exact (proj1 H2)]|exact H0].
    + exact (proj2 H2).
    + constructor; [|exact H3]. simpl. split; [exact H4|].
      apply (proj2 full_env_formulas_wf); [exact H5|exact (proj1 H2)].
    + destruct H6 as [F R]. split; intros c0 [Eq|InC].
      * subst c0. exists {| closure_binders := C;
          closure_clause := full_env_clause f c; closure_env := e' |}.
        split; [left; reflexivity|].
        exists C, f, e'. repeat split; auto.
      * destruct (F c0 InC) as [c' [In' Rel]].
        exists c'; split; [right; exact In'|exact Rel].
      * subst c0. exists {| closure_binders := B;
          closure_clause := c; closure_env := e |}.
        split; [left; reflexivity|].
        exists C, f, e'. repeat split; auto.
      * destruct (R c0 InC) as [c' [In' Rel]].
        exists c'; split; [right; exact In'|exact Rel].
  - destruct (proj1 H6 c i) as [c' [In' [C0 [f0 [ec [Eq [FW Agree]]]]]]].
    subst c'. cbn [full_env_goal].
    eapply U_atom with
      (c := {| closure_binders := C0;
               closure_clause := full_env_clause f0 (closure_clause c);
               closure_env := ec |}); [exact In'|].
    rewrite full_env_instantiate_term.
    rewrite <- (apply_bound_env_pointwise B t e
      (fun b => apply_bound_env e' (f b))).
    + pose proof H0 as WC. pose proof H3 as WC'.
      apply Forall_forall with (x := c) in WC; [|exact i].
      apply Forall_forall with
        (x := {| closure_binders := C0;
                 closure_clause := full_env_clause f0 (closure_clause c);
                 closure_env := ec |}) in WC'; [|exact In'].
      eapply H; eauto; [exact (proj1 WC)|exact (proj2 WC)|exact (proj1 WC')].
    + auto.
  - cbn [full_env_clause]. apply UB_fact.
    rewrite full_env_instantiate_term.
    rewrite <- (apply_bound_env_pointwise B h e
      (fun b => apply_bound_env e' (f b))); auto.
  - cbn [full_env_clause]. apply UB_rule.
    + rewrite full_env_instantiate_term.
      rewrite <- (apply_bound_env_pointwise B h e
        (fun b => apply_bound_env e' (f b))); auto.
    + eapply H; eauto; simpl in *; tauto.
  - apply UB_and_l. eapply H; eauto; simpl in *; tauto.
  - apply UB_and_r. eapply H; eauto; simpl in *; tauto.
  - eapply UB_forall; [exact p0|]. eapply H; eauto.
    + intros [z|]; simpl; [apply H1|exact p0].
    + intros [z|]; simpl; [apply H4|exact p0].
    + apply full_env_lift_wf. exact H5.
    + intros [z|]; rewrite full_env_lift_instantiate; simpl; auto.
Qed.

(** ** Восстановление исходного вывода и закрытие окружения *)

(** Вспомогательная взаимная индукция по раскрытому выводу: исходные
    формула, окружение и контекст остаются произвольными. *)
Lemma full_env_uniform_reverse_induction :
  (forall n l D' C (e' : environment C) g',
    uniform n l D' C e' g' ->
    forall B (g : goal B) (f : B -> term C) (e : environment B) D,
      g' = full_env_goal f g ->
      context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
      context_wf n l D' -> environment_wf n l e' ->
      (forall b, formula_term_wf n l (f b)) ->
      full_env_context_rel n l D D' ->
      (forall b, e b = apply_bound_env e' (f b)) ->
      uniform n l D B e g) /\
  (forall n l D' C (e' : environment C) d' p t,
    uniform_back n l D' C e' d' p t ->
    forall B (d : clause B) (f : B -> term C) (e : environment B) D,
      d' = full_env_clause f d ->
      context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
      context_wf n l D' -> environment_wf n l e' ->
      (forall b, formula_term_wf n l (f b)) ->
      full_env_context_rel n l D D' ->
      (forall b, e b = apply_bound_env e' (f b)) ->
      uniform_back n l D B e d p t).
Proof.
  apply uniform_renaming_mutind; intros.
  - destruct g; simpl in H; try discriminate. constructor.
  - destruct g; simpl in H; try discriminate.
    assert (Ea : a = RP.subst_binders_term f t).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return term T -> term T with
         | GEq x _ => fun _ => x | _ => fun x => x end) a) H). }
    assert (Eb : b = RP.subst_binders_term f t0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return term T -> term T with
         | GEq _ x => fun _ => x | _ => fun x => x end) b) H). }
    rewrite Ea, Eb, !full_env_instantiate_term in e0.
    apply U_eq.
    rewrite <- (apply_bound_env_pointwise B0 t e1
      (fun x => apply_bound_env e (f x))) in e0 by auto.
    rewrite <- (apply_bound_env_pointwise B0 t0 e1
      (fun x => apply_bound_env e (f x))) in e0 by auto.
    exact e0.
  - destruct g; simpl in H1; try discriminate.
    assert (Ea : a = full_env_goal f g1).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GAnd x _ => fun _ => x | _ => fun x => x end) a) H1). }
    assert (Eb : b = full_env_goal f g2).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GAnd _ x => fun _ => x | _ => fun x => x end) b) H1). }
    simpl in H4. destruct H4 as [W1 W2].
    apply U_and; [eapply H|eapply H0]; eauto.
  - destruct g; simpl in H0; try discriminate.
    assert (Ea : a = full_env_goal f g1).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GOr x _ => fun _ => x | _ => fun x => x end) a) H0). }
    simpl in H3. apply U_or_l. eapply H; eauto. exact (proj1 H3).
  - destruct g; simpl in H0; try discriminate.
    assert (Eb : b = full_env_goal f g2).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GOr _ x => fun _ => x | _ => fun x => x end) b) H0). }
    simpl in H3. apply U_or_r. eapply H; eauto. exact (proj2 H3).
  - destruct g0; simpl in H0; try discriminate.
    assert (Eg : g = full_env_goal (RP.lift_term_env f) g0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal (option T) -> goal (option T) with
         | GExists x => fun _ => x | _ => fun x => x end) g) H0). }
    eapply U_exists; [exact p|].
    eapply H with (f := RP.lift_term_env f); eauto.
    + intros [x|]; simpl; [apply H2|exact p].
    + intros [x|]; simpl; [apply H5|exact p].
    + apply full_env_lift_wf. exact H6.
    + intros [x|]; rewrite full_env_lift_instantiate; simpl; auto.
  - destruct g1; simpl in H0; try discriminate.
    assert (Eg : g = full_env_goal (RP.lift_term_env f) g1).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal (option T) -> goal (option T) with
         | GForall x => fun _ => x | _ => fun x => x end) g) H0). }
    apply U_forall; [exact H1|exact H2|exact H3|].
    eapply H with (f := RP.lift_term_env f); eauto.
    + eapply (context_wf_mono D n (S n) l (S l)); [lia|lia|exact H1].
    + intros [x|]; simpl.
      * eapply (runtime_wf_mono _ n (S n) l (S l)); [lia|lia|apply H2].
      * unfold runtime_term_wf, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + eapply (proj1 formulas_wf_mono _ g1 n (S n) l (S l));
        [lia|lia|exact H3].
    + eapply (context_wf_mono d n (S n) l (S l)); [lia|lia|exact H4].
    + intros [x|]; simpl.
      * eapply (runtime_wf_mono _ n (S n) l (S l)); [lia|lia|apply H5].
      * unfold runtime_term_wf, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + apply full_env_lift_wf. intros b.
      eapply (formula_term_wf_mono _ _ n (S n) l (S l));
        [lia|lia|apply H6].
    + eapply (full_env_context_rel_mono n l (S n) (S l));
        [lia|lia|exact H7].
    + intros [x|]; rewrite full_env_lift_instantiate; simpl; auto.
  - destruct g0; simpl in H0; try discriminate.
    assert (Ec : c = full_env_clause f c0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return clause T -> clause T with
         | GImplies x _ => fun _ => x | _ => fun x => x end) c) H0). }
    assert (Eg : g = full_env_goal f g0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GImplies _ x => fun _ => x | _ => fun x => x end) g) H0). }
    simpl in H3. destruct H3 as [Wc Wg].
    apply U_implies.
    eapply H with (f := f); eauto.
    + constructor; [split; assumption|exact H1].
    + constructor; [split; [exact H5|]|exact H4].
      rewrite Ec. apply (proj2 full_env_formulas_wf); assumption.
    + destruct H7 as [F R]. split.
      * intros z [E|I].
        -- subst z. exists {| closure_binders := B;
             closure_clause := c; closure_env := e |}.
           split; [left; reflexivity|].
           exists B, f, e. split; [now rewrite Ec|]. split; assumption.
        -- destruct (F z I) as [z' [I' Rel]].
           exists z'; split; [right; exact I'|exact Rel].
      * intros z [E|I].
        -- subst z. exists {| closure_binders := B0;
             closure_clause := c0; closure_env := e0 |}.
           split; [left; reflexivity|].
           exists B, f, e. split; [now rewrite Ec|]. split; assumption.
        -- destruct (R z I) as [z' [I' Rel]].
           exists z'; split; [right; exact I'|exact Rel].
  - destruct g; simpl in H0; try discriminate.
    assert (Ep : p = n0).
    { exact (f_equal (fun z : goal B =>
        match z with GAtom q _ => q | _ => p end) H0). }
    assert (Et : t = RP.subst_binders_term f t0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return term T -> term T with
         | GAtom _ x => fun _ => x | _ => fun x => x end) t) H0). }
    subst n0.
    destruct H7 as [F R].
    destruct (R c i) as [c0 [Ic [C0 [f0 [ec [E [FW A]]]]]]].
    subst c. simpl in *.
    pose proof H1 as Wc0.
    apply Forall_forall with (x := c0) in Wc0; [|exact Ic].
    destruct Wc0 as [E0 C0w].
    pose proof H4 as Wc.
    apply Forall_forall with
      (x := {| closure_binders := C0;
               closure_clause := full_env_clause f0 (closure_clause c0);
               closure_env := ec |}) in Wc; [|exact i].
    destruct Wc as [Ew Cw].
    eapply U_atom with (c := c0); [exact Ic|].
    assert (Inst : apply_bound_env e t = apply_bound_env e0 t0).
    { rewrite Et, full_env_instantiate_term.
      symmetry. apply apply_bound_env_pointwise.
      intros z. exact (H8 z). }
    rewrite <- Inst.
    eapply H with (f := f0); eauto.
    split; assumption.
  - destruct d0; simpl in H; try discriminate.
    assert (Ep : p = n0).
    { exact (f_equal (fun z : clause B =>
        match z with DAtom q _ => q | _ => p end) H). }
    assert (Eh : h = RP.subst_binders_term f t0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return term T -> term T with
         | DAtom _ x => fun _ => x | _ => fun x => x end) h) H). }
    subst n0. rewrite Eh, full_env_instantiate_term in e0.
    apply UB_fact.
    rewrite <- (apply_bound_env_pointwise B0 t0 e1
      (fun x => apply_bound_env e (f x))) in e0 by auto.
    exact e0.
  - destruct d0; simpl in H0; try discriminate.
    assert (Ep : p = n0).
    { exact (f_equal (fun z : clause B =>
        match z with DImplies _ q _ => q | _ => p end) H0). }
    assert (Eh : h = RP.subst_binders_term f t0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return term T -> term T with
         | DImplies _ _ x => fun _ => x | _ => fun x => x end) h) H0). }
    assert (Eg : g = full_env_goal f g0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return goal T -> goal T with
         | DImplies x _ _ => fun _ => x | _ => fun x => x end) g) H0). }
    subst n0. rewrite Eh, full_env_instantiate_term in e0. apply UB_rule.
    + rewrite <- (apply_bound_env_pointwise B0 t0 e1
        (fun x => apply_bound_env e (f x))) in e0 by auto.
      exact e0.
    + simpl in H3. eapply H; eauto. exact (proj1 H3).
  - destruct d0; simpl in H0; try discriminate.
    assert (Ea : a = full_env_clause f d0_1).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return clause T -> clause T with
         | DAnd x _ => fun _ => x | _ => fun x => x end) a) H0). }
    simpl in H3. apply UB_and_l. eapply H; eauto. exact (proj1 H3).
  - destruct d0; simpl in H0; try discriminate.
    assert (Eb : b = full_env_clause f d0_2).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return clause T -> clause T with
         | DAnd _ x => fun _ => x | _ => fun x => x end) b) H0). }
    simpl in H3. apply UB_and_r. eapply H; eauto. exact (proj2 H3).
  - destruct d0; simpl in H0; try discriminate.
    assert (Ec : c = full_env_clause (RP.lift_term_env f) d0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return clause (option T) -> clause (option T) with
         | DForall x => fun _ => x | _ => fun x => x end) c) H0). }
    eapply UB_forall; [exact p0|].
    eapply H with (f := RP.lift_term_env f); eauto.
    + intros [x|]; simpl; [apply H2|exact p0].
    + intros [x|]; simpl; [apply H5|exact p0].
    + apply full_env_lift_wf. exact H6.
    + intros [x|]; rewrite full_env_lift_instantiate; simpl; auto.
Qed.

(** Обратный перенос с раскрытой формулы на исходную; требуется взаимное
    соответствие контекстов, поскольку атом может выбрать любое замыкание. *)
Lemma full_env_uniform_reverse :
  (forall n l D D' B C (e : environment B) (e' : environment C)
      (f : B -> term C) (g : goal B),
    context_wf n l D -> context_wf n l D' ->
    environment_wf n l e -> environment_wf n l e' ->
    goal_wf n l g ->
    (forall b, formula_term_wf n l (f b)) ->
    full_env_context_rel n l D D' ->
    (forall b, e b = apply_bound_env e' (f b)) ->
    uniform n l D' C e' (full_env_goal f g) -> uniform n l D B e g) /\
  (forall n l D D' B C (e : environment B) (e' : environment C)
      (f : B -> term C) (d : clause B) p t,
    context_wf n l D -> context_wf n l D' ->
    environment_wf n l e -> environment_wf n l e' ->
    clause_wf n l d ->
    (forall b, formula_term_wf n l (f b)) ->
    full_env_context_rel n l D D' ->
    (forall b, e b = apply_bound_env e' (f b)) ->
    uniform_back n l D' C e' (full_env_clause f d) p t ->
    uniform_back n l D B e d p t).
Proof.
  split; intros; eapply (proj1 full_env_uniform_reverse_induction)
    || eapply (proj2 full_env_uniform_reverse_induction); eauto.
Qed.

(** Полный прямой и обратный перенос равномерного и сфокусированного
    вывода через произвольную capture-avoiding подстановку связанных имён.
    Условия корректности требуются правилам кванторов; отношение контекстов
    сопоставляет также локальные замыкания импликаций. Формулировка охватывает
    все чистые формулы и тем самым переводы вложенных [GRule].

    Обратное направление использует [full_env_uniform_reverse]. *)
Theorem full_env_uniform_transport :
  (forall n l D D' B C (e : environment B) (e' : environment C)
      (f : B -> term C) (g : goal B),
    context_wf n l D -> context_wf n l D' ->
    environment_wf n l e -> environment_wf n l e' ->
    goal_wf n l g ->
    (forall b, formula_term_wf n l (f b)) ->
    full_env_context_rel n l D D' ->
    (forall b, e b = apply_bound_env e' (f b)) ->
    (uniform n l D B e g <-> uniform n l D' C e' (full_env_goal f g))) /\
  (forall n l D D' B C (e : environment B) (e' : environment C)
      (f : B -> term C) (d : clause B) p t,
    context_wf n l D -> context_wf n l D' ->
    environment_wf n l e -> environment_wf n l e' ->
    clause_wf n l d ->
    (forall b, formula_term_wf n l (f b)) ->
    full_env_context_rel n l D D' ->
    (forall b, e b = apply_bound_env e' (f b)) ->
    (uniform_back n l D B e d p t <->
     uniform_back n l D' C e' (full_env_clause f d) p t)).
Proof.
  split; intros; split; intros.
  - eapply (proj1 full_env_uniform_forward); eauto.
  - eapply (proj1 full_env_uniform_reverse); eauto.
  - eapply (proj2 full_env_uniform_forward); eauto.
  - eapply (proj2 full_env_uniform_reverse); eauto.
Qed.

(** Закрытие произвольного корректного лексического окружения сохраняет и
    отражает оба вида вывода. *)
Corollary full_env_close_uniform :
  (forall n l D B (e : environment B) (g : goal B),
    context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
    (uniform n l D B e g <->
     uniform n l D Empty_set closed_environment (full_env_goal e g))) /\
  (forall n l D B (e : environment B) (d : clause B) p t,
    context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
    (uniform_back n l D B e d p t <->
     uniform_back n l D Empty_set closed_environment
       (full_env_clause e d) p t)).
Proof.
  split; intros n l D B e f.
  - intros CW EW GW.
    eapply (proj1 full_env_uniform_transport n l D D B Empty_set e
      closed_environment e f); eauto using full_env_context_rel_refl.
    + intros b. destruct b.
    + intros b. apply herbrand_runtime_formula_wf. apply EW.
    + intros b. symmetry. apply RP.instantiate_closed_env.
  - intros p t CW EW DW.
    eapply (proj2 full_env_uniform_transport n l D D B Empty_set e
      closed_environment e f p t); eauto using full_env_context_rel_refl.
    + intros b. destruct b.
    + intros b. apply herbrand_runtime_formula_wf. apply EW.
    + intros b. symmetry. apply RP.instantiate_closed_env.
Qed.
