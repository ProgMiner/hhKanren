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
    обоих окружений. Контрпримеры ниже показывают существенность условий. *)

(** Открытие связанных имён чистой цели частичным отображением. Лист
    [None] заменяется данным runtime-термом; под квантором отображение
    поднимается существующей операцией [lift_pmap]. Взаимное определение
    одновременно открывает цели и программные формулы. *)
Fixpoint pure_open_goal {B C : Type} (pm : B -> option C) (w : runtime_term)
    (g : goal B) : goal C :=
  (match g in goal B0 return (B0 -> option C) -> goal C with
  | GAtom p t => fun f => GAtom p (RuleInstantiation.rename_open_term f w t)
  | GEq a b => fun f => GEq (RuleInstantiation.rename_open_term f w a)
      (RuleInstantiation.rename_open_term f w b)
  | GTrue => fun _ => GTrue
  | GFalse => fun _ => GFalse
  | GAnd a b => fun f => GAnd (pure_open_goal f w a) (pure_open_goal f w b)
  | GOr a b => fun f => GOr (pure_open_goal f w a) (pure_open_goal f w b)
  | GExists a => fun f => GExists
      (pure_open_goal (RuleInstantiation.lift_pmap f) w a)
  | GForall a => fun f => GForall
      (pure_open_goal (RuleInstantiation.lift_pmap f) w a)
  | GImplies d a => fun f =>
      GImplies (pure_open_clause f w d) (pure_open_goal f w a)
  end) pm
with pure_open_clause {B C : Type} (pm : B -> option C) (w : runtime_term)
    (d : clause B) : clause C :=
  (match d in clause B0 return (B0 -> option C) -> clause C with
  | DAtom p t => fun f => DAtom p (RuleInstantiation.rename_open_term f w t)
  | DImplies g p t => fun f => DImplies (pure_open_goal f w g) p
      (RuleInstantiation.rename_open_term f w t)
  | DForall d => fun f => DForall
      (pure_open_clause (RuleInstantiation.lift_pmap f) w d)
  | DAnd a b => fun f => DAnd (pure_open_clause f w a) (pure_open_clause f w b)
  end) pm.

(** Открытие сохраняет корректность обеих категорий формул, если вставляемый
    свидетель допустим. Взаимная индукция по формулам использует сохранение
    корректности при открытии терма и не ограничивает форму формулы. *)
Lemma pure_open_wf :
  (forall B (g : goal B), forall (C : Type) (pm : B -> option C) w n l,
    proof_term n l w -> goal_wf n l g -> goal_wf n l (pure_open_goal pm w g)) /\
  (forall B (d : clause B), forall (C : Type) (pm : B -> option C) w n l,
    proof_term n l w -> clause_wf n l d ->
    clause_wf n l (pure_open_clause pm w d)).
Proof.
  apply formula_mutual_ind; intros; simpl in *; try tauto;
    try solve [eapply RuleInstantiation.rename_open_term_wf; eauto];
    try solve [intuition eauto using RuleInstantiation.rename_open_term_wf].
Qed.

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
      proof_term n l w ->
      context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
      context_wf n l D' -> environment_wf n l e' ->
      pure_open_context_rel w D D' ->
      (forall b, e b = match pm b with None => w | Some c => e' c end) ->
      uniform n l D' C e' (pure_open_goal pm w g)) /\
  (forall n l D B (e : environment B) d p t,
    uniform_back n l D B e d p t ->
    forall (C : Type) (pm : B -> option C) w (e' : environment C) D',
      proof_term n l w ->
      context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
      context_wf n l D' -> environment_wf n l e' ->
      pure_open_context_rel w D D' ->
      (forall b, e b = match pm b with None => w | Some c => e' c end) ->
      uniform_back n l D' C e' (pure_open_clause pm w d) p t).
Proof.
  apply uniform_renaming_mutind; intros.
  - apply U_true.
  - apply U_eq.
    rewrite !RuleReductionSyntacticBridge.bridge_instantiate_rename_open_term.
    rewrite <- (instantiate_environment_pointwise B a e
      (RuleReductionSyntacticBridge.env_of_pmap pm w e')).
    + rewrite <- (instantiate_environment_pointwise B b e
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
    rewrite RuleReductionSyntacticBridge.bridge_instantiate_rename_open_term.
    rewrite <- (instantiate_environment_pointwise B t e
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
    rewrite RuleReductionSyntacticBridge.bridge_instantiate_rename_open_term.
    rewrite <- (instantiate_environment_pointwise B h e
      (RuleReductionSyntacticBridge.env_of_pmap pm w e')); [exact e0|].
    intros z. exact (H6 z).
  - apply UB_rule.
    + rewrite RuleReductionSyntacticBridge.bridge_instantiate_rename_open_term.
      rewrite <- (instantiate_environment_pointwise B h e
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
      proof_term n l w ->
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
      proof_term n l w ->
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
    rewrite !RuleReductionSyntacticBridge.bridge_instantiate_rename_open_term in e0.
    rewrite <- (instantiate_environment_pointwise B0 t e1
      (RuleReductionSyntacticBridge.env_of_pmap pm w e)) in e0.
    2: { intros z. exact (H7 z). }
    rewrite <- (instantiate_environment_pointwise B0 t0 e1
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
      * unfold runtime_wf, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + eapply (proj1 formulas_wf_mono _ g1 n (S n) l (S l));
        [lia|lia|exact H4].
    + eapply (context_wf_mono d n (S n) l (S l)); [lia|lia|exact H5].
    + intros [x|]; simpl.
      * eapply (runtime_wf_mono _ n (S n) l (S l)); [lia|lia|apply H6].
      * unfold runtime_wf, ids_below. simpl.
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
    assert (Inst : instantiate e t = instantiate e0 t0).
    { rewrite Et, RuleReductionSyntacticBridge.bridge_instantiate_rename_open_term.
      symmetry. apply instantiate_environment_pointwise.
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
    rewrite RuleReductionSyntacticBridge.bridge_instantiate_rename_open_term in e0.
    rewrite <- (instantiate_environment_pointwise B0 t0 e1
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
    + rewrite RuleReductionSyntacticBridge.bridge_instantiate_rename_open_term in e0.
      rewrite <- (instantiate_environment_pointwise B0 t0 e1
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


(** Открытие проходит через все кванторы телескопа закона с поднятием
    отображения на соответствующую глубину. Индукция по длине телескопа
    использует равенство поднятых отображений на следующем слое. *)
Lemma pure_open_guard_close :
  forall n (B C : Type) (pm : B -> option C) w
    (d : clause (RF.binders n B)),
    pure_open_clause pm w (RT.guard_close n d) =
    RT.guard_close n
      (pure_open_clause (RuleInstantiation.binders_pmap n pm) w d).
Proof.
  intros n. induction n as [|n IH]; intros B C pm w d.
  - reflexivity.
  - cbn [RT.guard_close].
    rewrite IH.
    cbn [pure_open_clause].
    rewrite RuleInstantiation.binders_pmap_succ.
    reflexivity.
Qed.


(** Открытие терма коммутирует с согласованными переименованиями имён.
    Согласование задано поточечно и не требует равенства функций. Индукция
    по терму разбирает образ связанной переменной и составной терм. *)
Lemma pure_open_rename_term :
  forall (B C D E : Type) (f : B -> C) (k : D -> E)
    (g : C -> option E) (h : B -> option D) w (t : term B),
    (forall b, g (f b) = option_map k (h b)) ->
    RuleInstantiation.rename_open_term g w (RuleGuard.guard_rename_term f t) =
    RuleGuard.guard_rename_term k (RuleInstantiation.rename_open_term h w t).
Proof.
  intros B C D E f k g h w t A.
  induction t as [x|x|b|c|t IHt u IHu]; simpl; try reflexivity.
  - rewrite A. destruct (h b); simpl; [reflexivity|].
    symmetry. apply RuleReductionSyntacticBridge.bridge_guard_rename_lift.
  - now rewrite IHt, IHu.
Qed.

(** Естественность открытия относительно переименования связанных имён
    взаимно для целей и программных формул; под кванторами согласование
    поднимается поточечно. Взаимная индукция сводит атомарные случаи к
    предыдущей лемме, а кванторы — к разбору поднятого отображения. *)
Lemma pure_open_rename_formulas :
  (forall B (a : goal B), forall (C D E : Type) (f : B -> C) (k : D -> E)
    (g : C -> option E) (h : B -> option D) w,
    (forall b, g (f b) = option_map k (h b)) ->
    pure_open_goal g w (RuleGuard.guard_rename_goal f a) =
    RuleGuard.guard_rename_goal k (pure_open_goal h w a)) /\
  (forall B (d : clause B), forall (C D E : Type) (f : B -> C) (k : D -> E)
    (g : C -> option E) (h : B -> option D) w,
    (forall b, g (f b) = option_map k (h b)) ->
    pure_open_clause g w (RuleGuard.guard_rename_clause f d) =
    RuleGuard.guard_rename_clause k (pure_open_clause h w d)).
Proof.
  apply formula_mutual_ind; intros; simpl.
  - f_equal. now apply pure_open_rename_term.
  - f_equal; now apply pure_open_rename_term.
  - reflexivity.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal. apply H. intros [b|]; simpl; [rewrite H0; destruct (h b)|];
      reflexivity.
  - f_equal. apply H. intros [b|]; simpl; [rewrite H0; destruct (h b)|];
      reflexivity.
  - f_equal; auto.
  - f_equal. now apply pure_open_rename_term.
  - f_equal; [now apply H|now apply pure_open_rename_term].
  - f_equal. apply H. intros [b|]; simpl; [rewrite H0; destruct (h b)|];
      reflexivity.
  - f_equal; auto.
Qed.

(** Открытие закона коммутирует с его построением: отображение имён
    поднимается через все кванторы телескопа. Формулировка охватывает
    произвольные чистые посылку и заключение. Случай охраны под внутренним
    квантором использует естественность переименования относительно открытия.
    После раскрытия закона отдельно доказывается коммутирование открытия
    с охраной по индукции по программной формуле. *)
Lemma pure_open_law :
  forall n (B C : Type) (pm : B -> option C) w
    (a : goal (RF.binders n B)) (d : clause (RF.binders n B)),
    pure_open_clause pm w (RT.law n a d) =
    RT.law n
      (pure_open_goal (RuleInstantiation.binders_pmap n pm) w a)
      (pure_open_clause (RuleInstantiation.binders_pmap n pm) w d).
Proof.
  intros n B C pm w a d. unfold RT.law.
  rewrite pure_open_guard_close.
  assert (Guard : forall X (cl : clause X) Y (f : X -> option Y) w0 a0,
    pure_open_clause f w0 (RuleGuard.pure_guard a0 cl) =
    RuleGuard.pure_guard (pure_open_goal f w0 a0) (pure_open_clause f w0 cl)).
  { intros X cl. induction cl as
      [X p t|X g p t|X body IH|X left0 IHd right0 IHe];
      intros Y f w0 a0; simpl.
    - reflexivity.
    - reflexivity.
    - rewrite IH. f_equal. f_equal.
      apply (proj1 pure_open_rename_formulas).
      intros b. simpl. destruct (f b); reflexivity.
    - now rewrite IHd, IHe.
  }
  now rewrite Guard.
Qed.


(** Перевод и типизированное открытие коммутируют одновременно для целей
    и программных формул. Случай [GRule] использует естественность закона,
    включая произвольные вложенные конструкции. Взаимная индукция по
    исходным формулам применяет к этому случаю предыдущую лемму о законе. *)
Lemma pure_open_translate :
  (forall B (g : RF.goal B), forall (C : Type) (pm : B -> option C) w,
    RT.translate_goal (RuleInstantiation.rename_open_goal pm w g) =
    pure_open_goal pm w (RT.translate_goal g)) /\
  (forall B (d : RF.clause B), forall (C : Type) (pm : B -> option C) w,
    RT.translate_clause (RuleInstantiation.rename_open_clause pm w d) =
    pure_open_clause pm w (RT.translate_clause d)).
Proof.
  apply RF.formula_mutual_ind; intros; simpl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite H, H0, H1, H2, pure_open_law.
  - reflexivity.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
Qed.


(** Открытие, сохраняющее каждое связанное имя, тождественно на формулах.
    Поточечное условие остаётся верным после поднятия под квантор.
    После индукции по термам применяется взаимная индукция по формулам. *)
Lemma pure_open_identity :
  (forall B (a : goal B), forall (f : B -> option B) w,
    (forall b, f b = Some b) -> pure_open_goal f w a = a) /\
  (forall B (d : clause B), forall (f : B -> option B) w,
    (forall b, f b = Some b) -> pure_open_clause f w d = d).
Proof.
  assert (T : forall B (t : term B) (f : B -> option B) w,
    (forall b, f b = Some b) ->
    RuleInstantiation.rename_open_term f w t = t).
  { intros B t. induction t; intros f w A; simpl; try reflexivity.
    - now rewrite A.
    - now rewrite IHt1, IHt2.
  }
  apply formula_mutual_ind; intros; simpl.
  - f_equal. now apply T.
  - f_equal; now apply T.
  - reflexivity.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal. apply H. intros [b|]; simpl; [now rewrite H0|reflexivity].
  - f_equal. apply H. intros [b|]; simpl; [now rewrite H0|reflexivity].
  - f_equal; auto.
  - f_equal. now apply T.
  - f_equal; [auto|now apply T].
  - f_equal. apply H. intros [b|]; simpl; [now rewrite H0|reflexivity].
  - f_equal; auto.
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
    RF.clause_wf n l d -> proof_term n l w ->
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


(** Последовательное открытие внешних кванторов фактическими свидетелями.
    Сначала открывается оставшийся внутренний телескоп в расширенном типе
    имён, после чего снимается внешний слой; это сохраняет порядок и не
    предполагает перестановочности подстановок. *)
Fixpoint pure_open_many (ws : list runtime_term) {B : Type}
    (d : clause B) : option (clause B) :=
  match ws with
  | [] => Some d
  | w :: rest =>
      (match d in clause X return option (clause X) with
       | DForall body =>
           option_map (pure_open_clause (fun b => b) w)
             (pure_open_many rest body)
       | _ => None
       end)
  end.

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
    Forall (proof_term n l) ws ->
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
