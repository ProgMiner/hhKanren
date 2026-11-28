From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Positions.HMPositionsIndexed HM.Positions.HMPositionsFamily
  HM.Lexical.HMLexicalEnvironment
  HM.Lexical.HMLexicalTelescope HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsLinear HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsObservation
  HM.Reconstruction.HMReconstructionRoot
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationSymbolicGeneralization.
Require Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.
Module SG := RulePreparationSymbolicGeneralization.
Module RD := RulePreparationDerive.

(** * Линейное происхождение реального локального стека

    Грамматика сохраняет точные сырые замыкания и полный старый контекст;
    она не зависит от выбора последующей оценки запроса. Линейность здесь
    относится к форме фактной программной формулы, а не к числу
    использований переменной в выражении. Список имён задаёт позиции
    лексического стека и не является синтаксической опорой контекста.
    Предоставленные схемы уже находятся в исходном стеке; происхождение
    кадров λ и [let] отслеживается отдельно. *)

(** Кадр λ мономорфен, а заключение каждого кадра [let] является
    конкретным атомом связывания, а не произвольным деревом фактов. *)
Inductive hm_application_linear_origin : list variable -> RF.context -> Prop :=
| hm_application_linear_origin_empty : hm_application_linear_origin [] []
| hm_application_linear_origin_lambda :
    forall names locals B (env : environment B) b key (typ : term B),
    hm_application_linear_origin names locals ->
    ~ In key names -> env b = EVar key ->
    hm_application_linear_origin (key :: names)
      ({| RF.closure_binders := B;
          RF.closure_clause := binding_fact (BVar b) typ;
          RF.closure_env := env |} :: locals)
| hm_application_linear_origin_let :
    forall names locals B (env : environment B) b key
      (q a : RF.goal B) (typ : term B) theta matching vs,
    hm_application_linear_origin names locals ->
    ~ In key names -> env b = EVar key ->
    hm_application_linear_origin (key :: names)
      ({| RF.closure_binders := B;
          RF.closure_clause := SG.symbolic_derived theta matching env q a
            (binding_fact (BVar b) typ) vs (locals ++ hm_context);
           RF.closure_env := env |} :: locals)
| hm_application_linear_origin_supplied : forall names locals key c,
    hm_application_linear_origin names locals ->
    ~ In key names ->
    hm_supplied_binding key (RF.closure_clause c) ->
    hm_application_linear_origin (key :: names) (c :: locals).

(** Усиленная грамматика забывается в ранее установленное происхождение. *)
Lemma hm_application_linear_origin_origin :
    forall names locals, hm_application_linear_origin names locals ->
    hm_family_origin_stack names locals.
Proof.
  intros names locals Origin. induction Origin.
  - constructor.
  - eapply hm_family_origin_lambda; eauto.
  - eapply hm_family_origin_let; eauto using hm_binding_fact_is_binder_tree.
  - now apply hm_family_origin_supplied.
Qed.

(** История предоставленного префикса не постулирует промежуточных
    исполнений: все его начальные кадры даются как исходные схемы. *)
Lemma hm_application_linear_origin_of_supplied :
    forall keys local, hm_supplied_stack keys local ->
    hm_application_linear_origin keys local.
Proof.
  intros keys local Stack. induction Stack.
  - constructor.
  - now apply hm_application_linear_origin_supplied.
Qed.

(** Точное происхождение локального префикса индексированной позиции. *)
Definition hm_application_position_linear_origin
    (p : guided_indexed_position) : Prop :=
  exists names locals,
    hm_family_position_context p = locals ++ hm_context /\
    hm_application_linear_origin names locals.

(** Каждый переход сохраняет усиленное происхождение. В переходе
    продолжения [rule] используется точная открытая форма заключения. *)
Lemma hm_application_step_linear_origin :
    forall parent child, guided_indexed_step parent child ->
    hm_family_position_fresh parent ->
    hm_application_position_linear_origin parent ->
    hm_application_position_linear_origin child.
Proof.
  intros parent child Step Fresh [names [locals [Context Origin]]].
  destruct Step; cbn [hm_family_position_fresh hm_family_position_context] in *;
    try solve [exists names, locals; auto].
  - destruct Fresh as [_ [[b [typ [key [Shape [Key NotIn]]]]] _]].
    subst d.
    exists (key :: names),
      ({| RF.closure_binders := B;
          RF.closure_clause := binding_fact (BVar b) typ;
          RF.closure_env := env |} :: locals).
    split; [simpl; now rewrite Context|].
    apply hm_application_linear_origin_lambda; auto.
    eapply hm_family_context_fresh_raw_stack; eauto using
      hm_family_origin_is_raw, hm_application_linear_origin_origin.
  - destruct Fresh as [_ [_ [_ [b [typ [key [Shape [Key NotIn]]]]]]]].
    subst d.
    destruct (hm_prepare_open_binding B env old l alpha q n a b typ
      vs a' d' matching H0) as [typ' Prepared].
    subst d'.
    exists (key :: names),
      ({| RF.closure_binders := B;
          RF.closure_clause := SG.symbolic_derived mu
            (fun x => StoreImpl.lookup x matching) env q a'
            (binding_fact (BVar b) typ') vs ctx;
          RF.closure_env := env |} :: locals).
    split; [simpl; now rewrite Context|].
    rewrite Context.
    eapply hm_application_linear_origin_let; eauto.
    eapply hm_family_context_fresh_raw_stack; eauto using
      hm_family_origin_is_raw, hm_application_linear_origin_origin.
Qed.

(** На любой достижимой позиции все локальные кадры имеют именно это
    линейное происхождение, независимо от успешности поиска. *)
Theorem hm_application_reachable_linear_origin :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    hm_application_position_linear_origin p.
Proof.
  intros e t old level alpha rho p Reach.
  unfold hm_indexed_family in Reach. induction Reach.
  - exists [], []. split; [reflexivity|constructor].
  - eapply hm_application_step_linear_origin; [exact H| |exact IHReach].
    eapply hm_family_reachable_position_fresh. exact Reach.
Qed.

(** Линейная сырая клауза после помеченного перевода сохраняет
    фиксированный eigen-ключ и единственную атомарную голову. *)
Lemma hm_application_linear_translate :
    forall B (c : RF.clause B) b (env : environment B) key,
    hm_binder_linear_fact b c -> env b = EVar key ->
    hm_layout_linear_fact key env (marked_translate_clause c).
Proof.
  intros B c. induction c; intros b env key Shape Key; simpl in *;
    try contradiction.
  - destruct Shape as [-> [u ->]]. split; [reflexivity|].
    exists (instantiate env u). simpl. now rewrite Key.
  - intros w. apply IHc with (b := Some b); simpl; auto.
Qed.

(** Буквальный eigen-ключ, в отличие от связанного, не читается из
    окружения замыкания. Обе формы дают один и тот же линейный факт. *)
Lemma hm_application_supplied_linear_translate :
    forall B (c : RF.clause B) key (env : environment B),
    hm_supplied_binding key c ->
    hm_layout_linear_fact key env (marked_translate_clause c).
Proof.
  intros B c. induction c; intros key env Shape; simpl in *;
    try contradiction.
  - destruct Shape as [-> [typ ->]]. split; [reflexivity|].
    eexists. reflexivity.
  - intros w. now apply IHc.
Qed.

(** Символическая производная конкретного заключения [binding_fact]
    линейна уже до применения произвольной целевой оценки. *)
Lemma hm_application_derived_raw_linear :
    forall B (q a : RF.goal B) (typ : term B) b theta matching env vs ctx,
    hm_binder_linear_fact b
      (SG.symbolic_derived theta matching env q a
        (binding_fact (BVar b) typ) vs ctx).
Proof.
  intros. unfold SG.symbolic_derived.
  apply hm_binder_linear_close_many.
  apply hm_binder_linear_substitution.
  apply hm_binder_linear_substitution.
  apply hm_binding_fact_linear.
Qed.

(** Один список символических кадров строится по сырой истории и
    подходит одновременно для всех решений. Тип λ-кадра раскрывается
    в сыром окружении; производная [let] сохраняется целиком. *)
Theorem hm_application_linear_origin_frames :
    forall names locals, hm_application_linear_origin names locals ->
    exists frames,
      hm_layout_stack_linear frames /\
      forall theta,
        hm_constraint_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)).
Proof.
  intros names locals Origin. induction Origin.
  - exists []. split; [intros key c In; contradiction|].
    intro theta. constructor.
  - destruct IHOrigin as [frames [Linear All]].
    exists (hm_cmono (instantiate env typ) :: frames). split.
    + intros selected c [Equal|Member]; [discriminate|].
      eapply Linear; eauto.
    + intro theta. simpl.
      eapply hm_cs_mono; [apply All|exact H|].
      eapply hm_constraint_lambda_mono.
      * change (instance theta (env b) = EVar key). now rewrite H0.
      * apply instantiate_solution_term.
  - destruct IHOrigin as [frames [Linear All]].
    set (derived := SG.symbolic_derived theta matching env q a
      (binding_fact (BVar b) typ) vs (locals ++ hm_context)).
    set (c := {| marked_binders := B;
      marked_body := marked_translate_clause derived; marked_env := env |}).
    assert (FactLinear : hm_layout_linear_fact key (marked_env c) (marked_body c)).
    { unfold c. simpl. eapply hm_application_linear_translate; [|exact H0].
      unfold derived. apply hm_application_derived_raw_linear. }
    exists (hm_cfact key c :: frames). split.
    + intros selected c' [Equal|Member].
      * inversion Equal; subst. exact FactLinear.
      * eapply Linear; eauto.
    + intro beta. simpl.
      change (hm_constraint_stack beta (key :: names)
        (hm_cfact key c :: frames)
        (marked_solution_closure beta c ::
          marked_solution_context beta (marked_translate_context locals))).
      apply hm_cs_fact; [apply All|exact H|].
      now apply hm_layout_linear_is_fact.
  - destruct IHOrigin as [frames [Linear All]].
    set (raw := marked_translate_closure c).
    assert (Fact : hm_layout_linear_fact key (marked_env raw) (marked_body raw)).
    { destruct c. simpl in *. now apply hm_application_supplied_linear_translate. }
    exists (hm_cfact key raw :: frames). split.
    + intros selected c' [Equal|Member].
      * inversion Equal; subst. exact Fact.
      * eapply Linear; eauto.
    + intro theta. simpl. apply hm_cs_fact; [apply All|exact H|].
      now apply hm_layout_linear_is_fact.
Qed.

(** Точное соответствие кадров автоматически даёт строгий лексический
    стек: в нём не ослабляется список имён, захваченный законом. *)
Lemma hm_application_constraint_stack_lexical :
    forall theta names frames local,
    hm_constraint_stack theta names frames local ->
    hm_lexical_stack names local.
Proof.
  intros theta names frames local Stack. induction Stack.
  - constructor.
  - constructor; auto. left.
    destruct c as [B body env]. simpl in *.
    now apply hm_root_fact_tree_solution.
  - constructor; auto. left.
    destruct c as [B body env]. simpl in *.
    destruct H0 as [head [Body Head]]. simpl in Body, Head. rewrite Body.
    simpl. split; [reflexivity|]. eexists. exact Head.
  - constructor; auto. right.
    eapply hm_lexical_law_at_lexical; eauto.
Qed.

(** Из линейного происхождения позиции один список кадров подходит
    для любой оценки:
    одновременно получаются точный решённый префикс, строгий лексический
    стек, наблюдательный стек и линейность всех схем. *)
Theorem hm_application_origin_common_frames :
    forall p, hm_application_position_linear_origin p ->
    exists names locals frames,
      hm_family_position_context p = locals ++ hm_context /\
      hm_application_linear_origin names locals /\
      hm_layout_stack_linear frames /\
      forall theta,
        hm_constraint_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_observed_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_lexical_stack names
          (marked_solution_context theta (marked_translate_context locals)).
Proof.
  intros p (names & locals & Context & Origin).
  destruct (hm_application_linear_origin_frames names locals Origin)
    as (frames & Linear & All).
  exists names, locals, frames. split; [exact Context|].
  split; [exact Origin|]. split; [exact Linear|].
  intro theta. pose proof (All theta) as Stack.
  split; [exact Stack|]. split.
  - now apply hm_constraint_stack_observed.
  - now apply hm_application_constraint_stack_lexical with (theta := theta)
      (frames := frames).
Qed.

(** Корень без внешних схем получает общие кадры из сырой истории. *)
Theorem hm_application_reachable_common_frames :
    forall e t old level alpha rho p,
    hm_indexed_family e t old level alpha rho p ->
    exists names locals frames,
      hm_family_position_context p = locals ++ hm_context /\
      hm_application_linear_origin names locals /\
      hm_layout_stack_linear frames /\
      forall theta,
        hm_constraint_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_observed_stack theta names frames
          (marked_solution_context theta (marked_translate_context locals)) /\
        hm_lexical_stack names
          (marked_solution_context theta (marked_translate_context locals)).
Proof.
  intros. apply hm_application_origin_common_frames.
  eapply hm_application_reachable_linear_origin; eauto.
Qed.

(** Один фактный телескоп не может одновременно иметь два различных
    eigen-ключа: в атомарной ветви сравниваются конструкторы голов. *)
Lemma hm_application_fact_key_unique :
    forall B (c : marked_clause B) (env : environment B) x y,
    hm_lexical_fact_tree x env c -> hm_lexical_fact_tree y env c -> x = y.
Proof.
  intros B c. induction c; intros env x y X Y;
    cbn [hm_lexical_fact_tree] in X, Y; try contradiction.
  - destruct X as [_ [a A]]. destruct Y as [_ [b E]].
    rewrite A in E. inversion E. reflexivity.
  - eapply IHc with (env := extend_environment (Cst 0) env).
    + apply X.
    + apply Y.
  - eapply IHc1; [exact (proj1 X)|exact (proj1 Y)].
Qed.

(** Фактный стек записывает точное соответствие каждой позиции ключу. *)
Inductive hm_application_fact_stack : list variable -> marked_context -> Prop :=
| hm_application_fact_empty : hm_application_fact_stack [] []
| hm_application_fact_push : forall names local key c,
    hm_application_fact_stack names local ->
    hm_lexical_fact_tree key (marked_env c) (marked_body c) ->
    hm_application_fact_stack (key :: names) (c :: local).

(** Грамматика сырого происхождения даёт фактный стек после любой оценки. *)
Lemma hm_application_raw_solution_fact_stack :
    forall names locals, hm_family_raw_fact_stack names locals ->
    forall theta, hm_application_fact_stack names
      (marked_solution_context theta (marked_translate_context locals)).
Proof.
  intros names locals Stack. induction Stack; intro theta.
  - constructor.
  - simpl. constructor; [apply IHStack|].
    simpl. eapply hm_binder_fact_tree_translate_solution; eauto.
    now apply hm_environment_key_solution.
  - simpl. constructor; [apply IHStack|].
    destruct c. simpl in *. now apply hm_family_supplied_after_solution.
Qed.

(** В одном и том же упорядоченном фактном контексте список ключей
    однозначен. Поэтому список для общих кадров можно отождествить
    со списком, полученным из целевого чтения, не меняя порядок кадров. *)
Lemma hm_application_fact_stack_names_unique :
    forall names local, hm_application_fact_stack names local ->
    forall names', hm_application_fact_stack names' local -> names = names'.
Proof.
  intros names local Stack. induction Stack; intros names' Other.
  - inversion Other. reflexivity.
  - inversion Other; subst.
    f_equal; [|now apply IHStack].
    destruct c as [B body env]. simpl in *.
    eapply hm_application_fact_key_unique; eauto.
Qed.
