Require Pure.PureBinding TermBinders Rule.RuleTranslationOpening.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge Rule.Search.RuleSearchBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Search.Invariants.RuleSearchInvariantsSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.Invariants.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

Require Export Rule.Derived.RuleDerivedWitnesses.

(** * Раскрытие формул и обратных выводов

    [BVar] обозначает связанную переменную; открытие заменяет выбранные
    связанные имена runtime-термом и поднимается под кванторы без захвата.
    Прямой перенос допускает дополнительные корректные замыкания, обратный
    требует представителей контекста в обоих направлениях и корректности
    обоих окружений. *)

(** Операции открытия чистых формул и их свойства. *)
Notation pure_open_goal :=
  PureBinding.pure_open_goal (only parsing).
Notation pure_open_clause :=
  PureBinding.pure_open_clause (only parsing).
Notation pure_open_wf :=
  PureBinding.pure_open_wf (only parsing).
Notation pure_open_rename_formulas :=
  PureBinding.pure_open_rename_formulas (only parsing).
Notation pure_open_identity :=
  PureBinding.pure_open_identity (only parsing).
Notation pure_open_many :=
  PureBinding.pure_open_many (only parsing).

(** Термовое открытие заменяет выбранный связанный лист свидетелем. *)
Notation open_renamed_binders_term :=
  TermBinders.open_renamed_binders_term (only parsing).

(** В переводе Rule открытие проходит через охрану и телескоп закона. *)
Notation pure_open_guard_close :=
  RuleTranslationOpening.pure_open_guard_close (only parsing).
Notation pure_open_law :=
  RuleTranslationOpening.pure_open_law (only parsing).
Notation pure_open_translate :=
  RuleTranslationOpening.pure_open_translate (only parsing).

(** ** Согласованные контексты и прямой перенос вывода *)

(** Замыкание и результат открытия его формулы согласованы поточечно:
    каждое старое имя читается из нового окружения либо заменяется [w].
    Типы связанных имён замыканий могут различаться. *)
Definition pure_open_closure_rel (w : runtime_term) (c c' : closure) : Prop :=
  exists (C : Type) (pm : closure_binders c -> option C)
    (e' : environment C),
    c' = {| closure_binders := C;
            closure_clause := pure_open_clause pm w (closure_clause c);
            closure_env := e' |} /\
    forall b, closure_env c b =
      match pm b with None => w | Some z => e' z end.

(** Каждое исходное замыкание представлено открытым замыканием целевой
    программы; дополнительные замыкания допустимы при их корректности. *)
Definition pure_open_context_rel (w : runtime_term) (D D' : context) : Prop :=
  forall c, In c D -> exists c', In c' D' /\ pure_open_closure_rel w c c'.

(** Взаимный перенос конечных прямого и обратного выводов
    через открытие связанных имён. Все условия являются ограничениями
    корректности или поточечным согласованием окружений; само искомое
    применение закона здесь не предполагается. Локальные гипотезы и
    выбранные атомом замыкания переносятся через контекстное отношение;
    кванторы обрабатываются поднятием отображения и окружений. Доказательство
    идёт взаимной индукцией по выводам; при всеобщности свежая
    eigen-переменная добавляется согласованно в оба окружения. *)
Lemma pure_open_uniform_mutual :
  (forall n l D B (e : environment B) g, uniform n l D B e g ->
    forall (C : Type) (pm : B -> option C) w (e' : environment C) D',
      runtime_term_wf n l w ->
      context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
      context_wf n l D' -> environment_wf n l e' ->
      pure_open_context_rel w D D' ->
      (forall b, e b = match pm b with None => w | Some c => e' c end) ->
      uniform n l D' C e' (pure_open_goal pm w g)) /\
  (forall n l D B (e : environment B) d p t,
    uniform_back n l D B e d p t ->
    forall (C : Type) (pm : B -> option C) w (e' : environment C) D',
      runtime_term_wf n l w ->
      context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
      context_wf n l D' -> environment_wf n l e' ->
      pure_open_context_rel w D D' ->
      (forall b, e b = match pm b with None => w | Some c => e' c end) ->
      uniform_back n l D' C e' (pure_open_clause pm w d) p t).
Proof.
  apply uniform_renaming_mutind; intros.
  - apply U_true.
  - apply U_eq.
    rewrite !RuleReductionSyntacticBridge.apply_bound_env_open_term.
    rewrite <- (apply_bound_env_pointwise B a e
      (RuleReductionSyntacticBridge.env_of_pmap pm w e')).
    + rewrite <- (apply_bound_env_pointwise B b e
        (RuleReductionSyntacticBridge.env_of_pmap pm w e')); [exact e0|].
      intros z. exact (H6 z).
    + intros z. exact (H6 z).
  - apply U_and; [eapply H|eapply H0]; eauto; simpl in *; tauto.
  - apply U_or_l. eapply H; eauto; simpl in *; tauto.
  - apply U_or_r. eapply H; eauto; simpl in *; tauto.
  - (* Подъём отображения и двух окружений под существование. *)
    eapply U_exists; [exact p|]. eapply H; eauto.
    + intros [z|]; simpl; [apply H2|exact p].
    + intros [z|]; simpl; [apply H5|exact p].
    + intros [z|]; simpl; [rewrite H7; destruct (pm z)|]; reflexivity.
  - (* Всеобщность: монотонность WF и согласование свежего eigen-имени. *)
    cbn [pure_open_goal].
    apply U_forall; [exact H4|exact H5| |].
    + apply (proj1 pure_open_wf); assumption.
    + eapply H; eauto.
      * eapply (runtime_wf_mono w n (S n) l (S l)); [lia|lia|exact H0].
      * eapply (context_wf_mono d n (S n) l (S l)); [lia|lia|exact H1].
      * intros [z|]; simpl.
        -- eapply (runtime_wf_mono _ n (S n) l (S l)); [lia|lia|apply H2].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ g n (S n) l (S l));
          [lia|lia|exact H3].
      * eapply (context_wf_mono D' n (S n) l (S l)); [lia|lia|exact H4].
      * intros [z|]; simpl.
        -- eapply (runtime_wf_mono _ n (S n) l (S l)); [lia|lia|apply H5].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * intros [z|]; simpl; [rewrite H7; destruct (pm z)|]; reflexivity.
  - (* Локальные замыкания должны быть связаны открытием программной формулы. *)
    cbn [pure_open_goal]. apply U_implies.
    eapply H; eauto.
    + constructor; [simpl; split; [exact H2|exact (proj1 H3)]|exact H1].
    + exact (proj2 H3).
    + constructor; [|exact H4]. simpl. split; [exact H5|].
      apply (proj2 pure_open_wf); [exact H0|exact (proj1 H3)].
    + intros z [Z|Z].
      * subst z. eexists. split; [left; reflexivity|].
        exists C, pm, e'. split; [reflexivity|exact H7].
      * destruct (H6 z Z) as [z' [I R]].
        exists z'. split; [right; exact I|exact R].
  - (* Атом использует представителя выбранного замыкания контекста. *)
    destruct (H6 c i) as [c' [I [C0 [pm0 [ec [E A]]]]]].
    subst c'. cbn [pure_open_goal].
    eapply U_atom with
      (c := {| closure_binders := C0;
               closure_clause := pure_open_clause pm0 w (closure_clause c);
               closure_env := ec |}); [exact I|].
    rewrite RuleReductionSyntacticBridge.apply_bound_env_open_term.
    rewrite <- (apply_bound_env_pointwise B t e
      (RuleReductionSyntacticBridge.env_of_pmap pm w e')).
    + pose proof H1 as CW. pose proof H4 as CW'.
      apply Forall_forall with (x := c) in CW; [|exact i].
      apply Forall_forall with
        (x := {| closure_binders := C0;
                 closure_clause := pure_open_clause pm0 w (closure_clause c);
                 closure_env := ec |}) in CW'; [|exact I].
      eapply H; eauto; [exact (proj1 CW)|exact (proj2 CW)|exact (proj1 CW')].
    + intros z. exact (H7 z).
  - apply UB_fact.
    rewrite RuleReductionSyntacticBridge.apply_bound_env_open_term.
    rewrite <- (apply_bound_env_pointwise B h e
      (RuleReductionSyntacticBridge.env_of_pmap pm w e')); [exact e0|].
    intros z. exact (H6 z).
  - apply UB_rule.
    + rewrite RuleReductionSyntacticBridge.apply_bound_env_open_term.
      rewrite <- (apply_bound_env_pointwise B h e
        (RuleReductionSyntacticBridge.env_of_pmap pm w e')); [exact e0|].
      intros z. exact (H7 z).
    + eapply H; eauto; simpl in *; tauto.
  - apply UB_and_l. eapply H; eauto; simpl in *; tauto.
  - apply UB_and_r. eapply H; eauto; simpl in *; tauto.
  - (* Подъём отображения под программный квантор. *)
    eapply UB_forall; [exact p0|].
    eapply H; eauto.
    all: try (intros [z|]; simpl; [apply H2|exact p0]).
    all: try (intros [z|]; simpl; [apply H5|exact p0]).
    all: try (intros [z|]; simpl;
      [rewrite H7; destruct (pm z)|]; reflexivity).
Qed.


(** ** Двустороннее соответствие и восстановление исходного вывода *)

(** Обратное соответствие контекстов сохраняет представителей в обоих
    направлениях. Оно необходимо при выборе программной формулы в раскрытом контексте. *)
Definition pure_open_context_birel (w : runtime_term) (D D' : context) : Prop :=
  pure_open_context_rel w D D' /\
  (forall c', In c' D' ->
    exists c, In c D /\ pure_open_closure_rel w c c').

(** Обратный перенос конечного вывода раскрытой формулы. Мотив индукции
    оставляет исходный тип binders, формулу, отображение, окружение и
    контекст произвольными; это необходимо при выборе замыкания атомом.
    Перенос охватывает весь чистый перевод, включая вложенные [GRule].
    Взаимная индукция восстанавливает исходный конструктор по равенству
    открытой формулы; атом использует представителя в исходном контексте. *)
Lemma pure_open_uniform_reverse_mutual :
  (forall n l D' C (e' : environment C) g',
    uniform n l D' C e' g' ->
    forall B (g : goal B) (pm : B -> option C) w
      (e : environment B) D,
      g' = pure_open_goal pm w g ->
      runtime_term_wf n l w ->
      context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
      context_wf n l D' -> environment_wf n l e' ->
      pure_open_context_birel w D D' ->
      (forall b, e b = match pm b with None => w | Some c => e' c end) ->
      uniform n l D B e g) /\
  (forall n l D' C (e' : environment C) d' p t,
    uniform_back n l D' C e' d' p t ->
    forall B (d : clause B) (pm : B -> option C) w
      (e : environment B) D,
      d' = pure_open_clause pm w d ->
      runtime_term_wf n l w ->
      context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
      context_wf n l D' -> environment_wf n l e' ->
      pure_open_context_birel w D D' ->
      (forall b, e b = match pm b with None => w | Some c => e' c end) ->
      uniform_back n l D B e d p t).
Proof.
  apply uniform_renaming_mutind; intros.
  - (* U_true *) destruct g; simpl in H; try discriminate. constructor.
  - (* U_eq *) destruct g; simpl in H; try discriminate.
    assert (Ea : a = RuleInstantiation.rename_open_term pm w t).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return term T -> term T with
         | GEq x _ => fun _ => x | _ => fun x => x end) a) H). }
    assert (Eb : b = RuleInstantiation.rename_open_term pm w t0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return term T -> term T with
         | GEq _ x => fun _ => x | _ => fun x => x end) b) H). }
    rewrite Ea, Eb in e0. apply U_eq.
    rewrite !RuleReductionSyntacticBridge.apply_bound_env_open_term in e0.
    rewrite <- (apply_bound_env_pointwise B0 t e1
      (RuleReductionSyntacticBridge.env_of_pmap pm w e)) in e0.
    2: { intros z. exact (H7 z). }
    rewrite <- (apply_bound_env_pointwise B0 t0 e1
      (RuleReductionSyntacticBridge.env_of_pmap pm w e)) in e0.
    2: { intros z. exact (H7 z). }
    exact e0.
  - (* U_and *) destruct g; simpl in H1; try discriminate.
    assert (Ea : a = pure_open_goal pm w g1).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GAnd x _ => fun _ => x | _ => fun x => x end) a) H1). }
    assert (Eb : b = pure_open_goal pm w g2).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GAnd _ x => fun _ => x | _ => fun x => x end) b) H1). }
    simpl in H5. destruct H5 as [W1 W2].
    apply U_and; [eapply H|eapply H0]; eauto.
  - (* U_or_l *) destruct g; simpl in H0; try discriminate.
    assert (Ea : a = pure_open_goal pm w g1).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GOr x _ => fun _ => x | _ => fun x => x end) a) H0). }
    simpl in H4. apply U_or_l. eapply H; eauto. exact (proj1 H4).
  - (* U_or_r *) destruct g; simpl in H0; try discriminate.
    assert (Eb : b = pure_open_goal pm w g2).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GOr _ x => fun _ => x | _ => fun x => x end) b) H0). }
    simpl in H4. apply U_or_r. eapply H; eauto. exact (proj2 H4).
  - (* U_exists *) destruct g0; simpl in H0; try discriminate.
    assert (Eg : g = pure_open_goal (RuleInstantiation.lift_pmap pm) w g0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal (option T) -> goal (option T) with
         | GExists x => fun _ => x | _ => fun x => x end) g) H0). }
    eapply U_exists; [exact p|].
    eapply H with (pm := RuleInstantiation.lift_pmap pm) (w := w); eauto.
    + intros [x|]; simpl; [apply H3|exact p].
    + intros [x|]; simpl; [apply H6|exact p].
    + intros [x|]; simpl; [rewrite H8; destruct (pm x)|]; reflexivity.
  - (* U_forall *) destruct g1; simpl in H0; try discriminate.
    assert (Eg : g = pure_open_goal (RuleInstantiation.lift_pmap pm) w g1).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal (option T) -> goal (option T) with
         | GForall x => fun _ => x | _ => fun x => x end) g) H0). }
    apply U_forall; [exact H2|exact H3|exact H4|].
    eapply H with (pm := RuleInstantiation.lift_pmap pm) (w := w); eauto.
    + exact (runtime_wf_mono w n (S n) l (S l)
        (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) H1).
    + eapply (context_wf_mono D n (S n) l (S l)); [lia|lia|exact H2].
    + intros [x|]; simpl.
      * eapply (runtime_wf_mono _ n (S n) l (S l)); [lia|lia|apply H3].
      * unfold runtime_term_wf, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + eapply (proj1 formulas_wf_mono _ g1 n (S n) l (S l));
        [lia|lia|exact H4].
    + eapply (context_wf_mono d n (S n) l (S l)); [lia|lia|exact H5].
    + intros [x|]; simpl.
      * eapply (runtime_wf_mono _ n (S n) l (S l)); [lia|lia|apply H6].
      * unfold runtime_term_wf, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + intros [x|]; simpl; [rewrite H8; destruct (pm x)|]; reflexivity.
  - (* U_implies *) destruct g0; simpl in H0; try discriminate.
    assert (Ec : c = pure_open_clause pm w c0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return clause T -> clause T with
         | GImplies x _ => fun _ => x | _ => fun x => x end) c) H0). }
    assert (Eg : g = pure_open_goal pm w g0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GImplies _ x => fun _ => x | _ => fun x => x end) g) H0). }
    simpl in H4. destruct H4 as [Wc Wg].
    apply U_implies.
    eapply H with (pm := pm) (w := w); eauto.
    + constructor; [split; assumption|exact H2].
    + constructor; [split; [exact H6|]|exact H5].
      rewrite Ec. apply (proj2 pure_open_wf); assumption.
    + destruct H7 as [F R]. split.
      * intros z [E|I].
        -- subst z. exists {| closure_binders := B; closure_clause := c;
                              closure_env := e |}.
           split; [left; reflexivity|].
           exists B, pm, e. split; [now rewrite Ec|exact H8].
        -- destruct (F z I) as [z' [I' Rel]].
           exists z'. split; [right; exact I'|exact Rel].
      * intros z [E|I].
        -- subst z. exists {| closure_binders := B0; closure_clause := c0;
                              closure_env := e0 |}.
           split; [left; reflexivity|].
           exists B, pm, e. split; [now rewrite Ec|exact H8].
        -- destruct (R z I) as [z' [I' Rel]].
           exists z'. split; [right; exact I'|exact Rel].
  - (* U_atom *) destruct g; simpl in H0; try discriminate.
    assert (Ep : p = n0).
    { exact (f_equal (fun z : goal B =>
        match z with GAtom q _ => q | _ => p end) H0). }
    assert (Et : t = RuleInstantiation.rename_open_term pm w t0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return term T -> term T with
         | GAtom _ x => fun _ => x | _ => fun x => x end) t) H0). }
    subst n0.
    destruct H7 as [F R].
    destruct (R c i) as [c0 [Ic [C0 [pm0 [ec [E A]]]]]].
    subst c. simpl in *.
    pose proof H2 as Wc0.
    apply Forall_forall with (x := c0) in Wc0; [|exact Ic].
    destruct Wc0 as [E0 C0w].
    pose proof H5 as Wc.
    apply Forall_forall with
      (x := {| closure_binders := C0;
               closure_clause := pure_open_clause pm0 w (closure_clause c0);
               closure_env := ec |}) in Wc; [|exact i].
    destruct Wc as [Ew Cw].
    eapply U_atom with (c := c0); [exact Ic|].
    assert (Inst : apply_bound_env e t = apply_bound_env e0 t0).
    { rewrite Et, RuleReductionSyntacticBridge.apply_bound_env_open_term.
      symmetry. apply apply_bound_env_pointwise.
      intros z. exact (H8 z). }
    rewrite <- Inst.
    eapply H with (pm := pm0) (w := w); eauto.
    split; assumption.
  - (* UB_fact *) destruct d0; simpl in H; try discriminate.
    assert (Ep : p = n0).
    { exact (f_equal (fun z : clause B =>
        match z with DAtom q _ => q | _ => p end) H). }
    assert (Eh : h = RuleInstantiation.rename_open_term pm w t0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return term T -> term T with
         | DAtom _ x => fun _ => x | _ => fun x => x end) h) H). }
    subst n0. rewrite Eh in e0. apply UB_fact.
    rewrite RuleReductionSyntacticBridge.apply_bound_env_open_term in e0.
    rewrite <- (apply_bound_env_pointwise B0 t0 e1
      (RuleReductionSyntacticBridge.env_of_pmap pm w e)) in e0.
    + exact e0.
    + intros z. exact (H7 z).
  - (* UB_rule *) destruct d0; simpl in H0; try discriminate.
    assert (Ep : p = n0).
    { exact (f_equal (fun z : clause B =>
        match z with DImplies _ q _ => q | _ => p end) H0). }
    assert (Eh : h = RuleInstantiation.rename_open_term pm w t0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return term T -> term T with
         | DImplies _ _ x => fun _ => x | _ => fun x => x end) h) H0). }
    assert (Eg : g = pure_open_goal pm w g0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return goal T -> goal T with
         | DImplies x _ _ => fun _ => x | _ => fun x => x end) g) H0). }
    subst n0. rewrite Eh in e0. apply UB_rule.
    + rewrite RuleReductionSyntacticBridge.apply_bound_env_open_term in e0.
      rewrite <- (apply_bound_env_pointwise B0 t0 e1
        (RuleReductionSyntacticBridge.env_of_pmap pm w e)) in e0.
      * exact e0.
      * intros z. exact (H8 z).
    + simpl in H4. eapply H; eauto. exact (proj1 H4).
  - (* UB_and_l *) destruct d0; simpl in H0; try discriminate.
    assert (Ea : a = pure_open_clause pm w d0_1).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return clause T -> clause T with
         | DAnd x _ => fun _ => x | _ => fun x => x end) a) H0). }
    simpl in H4. apply UB_and_l. eapply H; eauto. exact (proj1 H4).
  - (* UB_and_r *) destruct d0; simpl in H0; try discriminate.
    assert (Eb : b = pure_open_clause pm w d0_2).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return clause T -> clause T with
         | DAnd _ x => fun _ => x | _ => fun x => x end) b) H0). }
    simpl in H4. apply UB_and_r. eapply H; eauto. exact (proj2 H4).
  - (* UB_forall *) destruct d0; simpl in H0; try discriminate.
    assert (Ec : c = pure_open_clause (RuleInstantiation.lift_pmap pm) w d0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return clause (option T) -> clause (option T) with
         | DForall x => fun _ => x | _ => fun x => x end) c) H0). }
    eapply UB_forall; [exact p0|].
    eapply H with (pm := RuleInstantiation.lift_pmap pm) (w := w); eauto.
    + intros [x|]; simpl; [apply H3|exact p0].
    + intros [x|]; simpl; [apply H6|exact p0].
    + intros [x|]; simpl; [rewrite H8; destruct (pm x)|]; reflexivity.
Qed.

(** Контекст соотносится сам с собой открытием тождественного отображения;
    выбранный свидетель при этом нигде не вставляется. Каждое замыкание
    служит собственным представителем благодаря тождественному открытию. *)
Lemma pure_open_context_birel_refl : forall w D,
  pure_open_context_birel w D D.
Proof.
  intros w D. assert (R : forall c, pure_open_closure_rel w c c).
  { intros [B cl e]. exists B, (@Some B), e. simpl.
    rewrite (proj2 pure_open_identity B cl (@Some B) w) by reflexivity.
    split; reflexivity. }
  split; intros c I; exists c; split; [exact I|apply R|exact I|apply R].
Qed.


(** ** Обратные цепочки при открытии слоя и телескопа *)

(** Открытие одного слоя обратной цепочки произвольным допустимым
    свидетелем должно давать цепочку исходной программной формулы с подстановкой этого
    свидетеля вместо закрытого имени. Формулировка включает все программные
    конструкции и вложенные [GRule]. Перенос применяется к целому выводу,
    а не к отдельным синтаксическим случаям. Равенство открытия закрытого
    тела сводит результат к прямому переносу при тождественном контексте. *)
Lemma close_body_back_open :
  forall B (d : RF.clause B) n l D (e : environment B)
    (x : variable) (w : runtime_term) p t,
    context_wf n l D -> environment_wf n l e ->
    RF.clause_wf n l d -> runtime_term_wf n l w ->
    uniform_back n l D (option B) (extend_environment w e)
      (RT.translate_clause (RD.close_body x d)) p t ->
    uniform_back n l D B e
      (solution_clause (fun y => if variable_eq_dec y x then w else LVar y)
        (RT.translate_clause d)) p t.
Proof.
  intros B d n l D e x w p t CW EW DW W Back.
  rewrite <- translate_close_body_open.
  unfold RuleInstantiation.open_clause.
  rewrite (proj2 pure_open_translate).
  eapply (proj2 pure_open_uniform_mutual); eauto.
  - intros [b|]; simpl; [apply EW|exact W].
  - apply (proj2 RT.translate_wf). unfold RD.close_body.
    apply (proj2 RD.close_wf). exact DW.
  - intros c I. exists c. split; [exact I|].
    destruct c as [X cl ec].
    exists X, (@Some X), ec. simpl.
    rewrite (proj2 pure_open_identity X cl (@Some X) w); [|reflexivity].
    split; [reflexivity|]. intros b. reflexivity.
Qed.

(** Реальная обратная цепочка после раскрытия телескопа переносится к
    синтаксическому открытию тем же списком свидетелей. Условия относятся
    только к корректности исходного контекста, окружения, программной формулы и
    свидетелей; ни применение исходного закона, ни его посылка не
    предполагаются. Индукция по списку снимает очередной программный
    квантор, применяет индукционное предположение и переносит его результат
    через одно открытие; корректность сохраняется на каждом шаге. *)
Lemma backchain_open_many_transport :
  forall ws n l D B (e : environment B) (d : clause B) p t,
    context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
    Forall (runtime_term_wf n l) ws ->
    backchain_open_many n l D p t ws e d ->
    exists opened, pure_open_many ws d = Some opened /\
      clause_wf n l opened /\ uniform_back n l D B e opened p t.
Proof.
  induction ws as [|w ws IH]; intros n l D B e d p t CW EW DW WW Back.
  - exists d. simpl. auto.
  - inversion WW as [|? ? W WR]; subst.
    destruct d as [B q h|B g q h|B body|B left0 right0];
      simpl in Back; try contradiction.
    assert (EE : environment_wf n l (extend_environment w e)).
    { intros [b|]; simpl; [apply EW|exact W]. }
    destruct (IH n l D (option B) (extend_environment w e) body p t
      CW EE DW WR Back) as [opened [Open [WF UB]]].
    exists (pure_open_clause (fun b => b) w opened).
    split; [simpl; now rewrite Open|].
    split; [eapply (proj2 pure_open_wf); eauto|].
    eapply (proj2 pure_open_uniform_mutual); eauto.
    + intros c I. exists c. split; [exact I|].
      destruct c as [X cl ec].
      exists X, (@Some X), ec. simpl.
      rewrite (proj2 pure_open_identity X cl (@Some X) w); [|reflexivity].
      split; [reflexivity|]. intros b. reflexivity.
Qed.
