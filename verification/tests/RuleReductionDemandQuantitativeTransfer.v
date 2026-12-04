From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Rule.RuleTranslationContext.
Require Import Utils Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport Pure.Uniform.PureUniformCut
  Pure.Search.PureSearchLifting
  Rule.Search.RuleSearch Rule.Derived.RuleDerivedActualWitnesses
  Rule.Derived.RuleDerivedEnvironmentUniform Rule.Derived.RuleDerivedMatchingBridge
  tests.RuleReductionDemandQuantitativeCut.

Module Actual := RuleDerivedActualWitnesses.

(** * Ограниченная по высоте подстановка для чистого вывода

    Ранее [uniform_substitute_mutual] сохранял конечную выводимость, но не
    предъявлял оценку высоты. Следующая взаимная лемма переносит числовую
    границу без увеличения и обрабатывает все чистые конструкции, включая
    локальные предположения и обратные цепочки.

    Ограничение [substitution_wf] относится к подстановке, действительно
    применяемой к выводу. Оно не предполагает, что произвольное исходное
    scoped-решение имеет образы с ограниченными идентификаторами. *)

(** Подстановка допустимых термов сохраняет границу высоты прямого и
    сфокусированного обратного вывода. Под [forall] подстановка допускается
    на увеличенных границах по монотонности, а поточечный перенос окружения
    не требует функциональной экстенсиональности. *)
Theorem quantitative_substitute_mutual :
  (forall h n l ctx B (env : environment B) g,
    bounded_uniform h n l ctx B env g ->
    forall rho, substitution_wf n l rho ->
    bounded_uniform h n l (solution_context rho ctx) B
      (solution_environment rho env) (solution_goal rho g)) /\
  (forall h n l ctx B (env : environment B) d p t,
    bounded_uniform_back h n l ctx B env d p t ->
    forall rho, substitution_wf n l rho ->
    bounded_uniform_back h n l (solution_context rho ctx) B
      (solution_environment rho env) (solution_clause rho d) p (subst_logical rho t)).
Proof.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - apply BU_eq. rewrite !apply_bound_env_solution_term, e0. reflexivity.
  - apply BU_and; [eapply H|eapply H0]; eauto.
  - apply BU_or_l. eapply H; eauto.
  - apply BU_or_r. eapply H; eauto.
  - eapply BU_exists with (t := subst_logical rho t).
    + now apply instance_proof_term.
    + eapply (proj1 bounded_uniform_pointwise_mutual).
      * eapply H; eauto.
      * apply lifting_context_rel_refl.
      * intros [x|]; simpl; apply solution_environment_extend_pointwise.
  - apply BU_forall.
    + now apply solution_context_wf.
    + now apply solution_environment_wf.
    + now apply (proj1 solution_formulas_wf).
    + eapply (proj1 bounded_uniform_pointwise_mutual).
      * eapply H. apply (substitution_wf_mono n (S n) l (S l) rho);
          [lia|lia|assumption].
      * apply lifting_context_rel_refl.
      * intros [x|]; simpl; apply solution_environment_extend_pointwise.
  - apply BU_implies. eapply H; eauto.
  - eapply BU_atom with (c := solution_closure rho c).
    + apply in_map. exact i.
    + rewrite apply_bound_env_solution_term. eapply H; eauto.
  - apply BUB_fact. rewrite apply_bound_env_solution_term, e0. reflexivity.
  - apply BUB_rule.
    + rewrite apply_bound_env_solution_term, e0. reflexivity.
    + eapply H; eauto.
  - apply BUB_and_l. eapply H; eauto.
  - apply BUB_and_r. eapply H; eauto.
  - eapply BUB_forall with (witness := subst_logical rho witness).
    + now apply instance_proof_term.
    + eapply (proj2 bounded_uniform_pointwise_mutual).
      * eapply H; eauto.
      * apply lifting_context_rel_refl.
      * intros [x|]; simpl; apply solution_environment_extend_pointwise.
Qed.

(** Ограниченный по высоте вариант фактического параллельного переноса.
    Замыкания обобщения получают выбранные допустимые свидетели, остальные
    допустимые имена — нормальную форму конечного состояния, а за пределами
    границ применяется безопасное продолжение существующей конструкции.
    Полученная высота равна [h]; факт существования ответа запроса здесь
    по-прежнему должен быть предоставлен отдельно. *)
Theorem quantitative_bounded_parallel_residual :
  forall h bound level D B (env : environment B) (g : goal B)
    xs ws out (Sout : store_normalizes (store out)),
  RuleSearch.state_wf out -> next_id out <= bound ->
  Forall (runtime_term_wf bound level) ws ->
  bounded_uniform h bound level D B env g ->
  bounded_uniform h bound level
    (solution_context
      (Actual.bounded_parallel_residual bound level xs ws out Sout) D) B
    (solution_environment
      (Actual.bounded_parallel_residual bound level xs ws out Sout) env)
    (solution_goal
      (Actual.bounded_parallel_residual bound level xs ws out Sout) g).
Proof.
  intros h bound level D B env g xs ws out Sout OW Bound WW U.
  eapply (proj1 quantitative_substitute_mutual); [exact U|].
  eapply Actual.bounded_parallel_residual_wf; eauto.
Qed.

(** Аналогичный результат для обратной цепочки и её runtime-аргумента:
    все образы термов образуются одной и той же ограниченной параллельной
    подстановкой. *)
Theorem quantitative_bounded_parallel_residual_back :
  forall h bound level D B (env : environment B) (d : clause B) p t
    xs ws out (Sout : store_normalizes (store out)),
  RuleSearch.state_wf out -> next_id out <= bound ->
  Forall (runtime_term_wf bound level) ws ->
  bounded_uniform_back h bound level D B env d p t ->
  bounded_uniform_back h bound level
    (solution_context
      (Actual.bounded_parallel_residual bound level xs ws out Sout) D) B
    (solution_environment
      (Actual.bounded_parallel_residual bound level xs ws out Sout) env)
    (solution_clause
      (Actual.bounded_parallel_residual bound level xs ws out Sout) d) p
    (subst_logical (Actual.bounded_parallel_residual bound level xs ws out Sout) t).
Proof.
  intros h bound level D B env d p t xs ws out Sout OW Bound WW U.
  eapply (proj2 quantitative_substitute_mutual); [exact U|].
  eapply Actual.bounded_parallel_residual_wf; eauto.
Qed.

(** Одновременное повышение границы имён и уровня сохраняет высоту и
    буквальную исходную секвенцию, если она корректна на прежних границах.
    Внутренние свежие eigen-переменные сдвигаются ограниченным
    переименованием; внешние имена остаются неподвижными. *)
Lemma quantitative_raise_wf :
  forall h n m l k D B (env : environment B) (g : goal B),
  n <= m -> l <= k ->
  context_wf n l D -> environment_wf n l env -> goal_wf n l g ->
  bounded_uniform h n l D B env g ->
  bounded_uniform h m k D B env g.
Proof.
  intros h n m l k D B env g N L CW EW GW U.
  pose proof (proj1 bounded_uniform_shift_mutual _ _ _ _ _ _ _ U
    n m l k 0 D env) as H.
  simpl in H. rewrite !Nat.add_0_r in H.
  specialize (H eq_refl eq_refl N L CW EW GW).
  assert (CW' : context_wf m k D).
  { eapply context_wf_mono; eauto. }
  specialize (H CW').
  assert (Rel : rename_context_rel (rename_shift_variable n m l k) D D).
  { intros c Ic. exists c. split; [exact Ic|].
    apply rename_shift_old_closure.
    apply Forall_forall with (x := c) in CW; assumption. }
  assert (EnvRel : rename_env_rel (rename_shift_variable n m l k) env env).
  { intros b. symmetry. apply rename_shift_old_runtime. apply EW. }
  specialize (H Rel EnvRel).
  rewrite (proj1 rename_shift_old_formulas B g n m l k GW) in H.
  exact H.
Qed.

(** Вывод запроса можно сначала поднять на произвольные большие границу и
    уровень, а затем инстанцировать фактическими допустимыми свидетелями.
    Вся операция сохраняет прежнюю границу высоты [h].

    Только реальные свидетели и конечное состояние проверяются на новых
    границах; никакой глобальной ограниченности образов исходного решения
    не требуется. Полученный инстанцированный контекст ещё необходимо
    согласовать с контекстом закона для конкретного вызова. *)
Theorem quantitative_raised_parallel_residual :
  forall h n m l k D B (env : environment B) (g : goal B)
    xs ws out (Sout : store_normalizes (store out)),
  n <= m -> l <= k ->
  context_wf n l D -> environment_wf n l env -> goal_wf n l g ->
  RuleSearch.state_wf out -> next_id out <= m ->
  Forall (runtime_term_wf m k) ws ->
  bounded_uniform h n l D B env g ->
  bounded_uniform h m k
    (solution_context (Actual.bounded_parallel_residual m k xs ws out Sout) D)
    B (solution_environment
      (Actual.bounded_parallel_residual m k xs ws out Sout) env)
    (solution_goal (Actual.bounded_parallel_residual m k xs ws out Sout) g).
Proof.
  intros h n m l k D B env g xs ws out Sout N L CW EW GW OW Bound WW U.
  apply (quantitative_bounded_parallel_residual h m k D B env g xs ws out Sout
    OW Bound WW).
  exact (quantitative_raise_wf h n m l k D B env g N L CW EW GW U).
Qed.


(** * Ограниченное раскрытие связанных имён

    Взаимная лемма ниже является количественным вариантом прямого
    [pure_open_uniform_mutual]. Свидетель проверяется как [runtime_term_wf] на
    текущей границе; никакой глобальной ограниченности образов произвольной
    исходной подстановки здесь нет. *)

(** Захватоизбегающее раскрытие связанных имён переносит прямой и обратный
    выводы без роста высоты. Контекстное отношение допускает разные типы
    связанных имён у соответствующих замыканий и дополнительные корректные
    замыкания в целевом контексте. *)
Theorem quantitative_pure_open_mutual :
  (forall h n l D B (e : environment B) g, bounded_uniform h n l D B e g ->
    forall C (pm : B -> option C) w (e' : environment C) D',
      runtime_term_wf n l w ->
      context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
      context_wf n l D' -> environment_wf n l e' ->
      RuleDerivedOpening.pure_open_context_rel w D D' ->
      (forall b, e b = match pm b with None => w | Some c => e' c end) ->
      bounded_uniform h n l D' C e' (RuleDerivedOpening.pure_open_goal pm w g)) /\
  (forall h n l D B (e : environment B) d p t,
    bounded_uniform_back h n l D B e d p t ->
    forall C (pm : B -> option C) w (e' : environment C) D',
      runtime_term_wf n l w ->
      context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
      context_wf n l D' -> environment_wf n l e' ->
      RuleDerivedOpening.pure_open_context_rel w D D' ->
      (forall b, e b = match pm b with None => w | Some c => e' c end) ->
      bounded_uniform_back h n l D' C e'
        (RuleDerivedOpening.pure_open_clause pm w d) p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - apply BU_eq.
    rewrite !RuleReductionSyntacticBridge.apply_bound_env_open_term.
    rewrite <- (apply_bound_env_pointwise B a e
      (RuleReductionSyntacticBridge.env_of_pmap pm w e')).
    + rewrite <- (apply_bound_env_pointwise B b e
        (RuleReductionSyntacticBridge.env_of_pmap pm w e')); [exact e0|].
      intros z. exact (H6 z).
    + intros z. exact (H6 z).
  - apply BU_and; [eapply H|eapply H0]; eauto; simpl in *; tauto.
  - apply BU_or_l. eapply H; eauto; simpl in *; tauto.
  - apply BU_or_r. eapply H; eauto; simpl in *; tauto.
  - eapply BU_exists; [exact p|]. eapply H; eauto.
    + intros [z|]; simpl; [apply H2|exact p].
    + intros [z|]; simpl; [apply H5|exact p].
    + intros [z|]; simpl; [rewrite H7; destruct (pm z)|]; reflexivity.
  - cbn [RuleDerivedOpening.pure_open_goal].
    apply BU_forall; [exact H4|exact H5| |].
    + apply (proj1 RuleDerivedOpening.pure_open_wf); assumption.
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
  - cbn [RuleDerivedOpening.pure_open_goal]. apply BU_implies.
    eapply H; eauto.
    + constructor; [simpl; split; [exact H2|exact (proj1 H3)]|exact H1].
    + exact (proj2 H3).
    + constructor; [|exact H4]. simpl. split; [exact H5|].
      apply (proj2 RuleDerivedOpening.pure_open_wf); [exact H0|exact (proj1 H3)].
    + intros z [Z|Z].
      * subst z. eexists. split; [left; reflexivity|].
        exists C, pm, e'. split; [reflexivity|exact H7].
      * destruct (H6 z Z) as [z' [I R]].
        exists z'. split; [right; exact I|exact R].
  - destruct (H6 c i) as [c' [I [C0 [pm0 [ec [E A]]]]]].
    subst c'. cbn [RuleDerivedOpening.pure_open_goal].
    eapply BU_atom with
      (c := {| closure_binders := C0;
               closure_clause := RuleDerivedOpening.pure_open_clause pm0 w
                 (closure_clause c);
               closure_env := ec |}); [exact I|].
    rewrite RuleReductionSyntacticBridge.apply_bound_env_open_term.
    rewrite <- (apply_bound_env_pointwise B t e
      (RuleReductionSyntacticBridge.env_of_pmap pm w e')).
    + pose proof H1 as CW. pose proof H4 as CW'.
      apply Forall_forall with (x := c) in CW; [|exact i].
      apply Forall_forall with
        (x := {| closure_binders := C0;
                 closure_clause := RuleDerivedOpening.pure_open_clause pm0 w
                   (closure_clause c);
                 closure_env := ec |}) in CW'; [|exact I].
      eapply H; eauto; [exact (proj1 CW)|exact (proj2 CW)|exact (proj1 CW')].
    + intros z. exact (H7 z).
  - apply BUB_fact.
    rewrite RuleReductionSyntacticBridge.apply_bound_env_open_term.
    rewrite <- (apply_bound_env_pointwise B head e
      (RuleReductionSyntacticBridge.env_of_pmap pm w e')); [exact e0|].
    intros z. exact (H6 z).
  - apply BUB_rule.
    + rewrite RuleReductionSyntacticBridge.apply_bound_env_open_term.
      rewrite <- (apply_bound_env_pointwise B head e
        (RuleReductionSyntacticBridge.env_of_pmap pm w e')); [exact e0|].
      intros z. exact (H7 z).
    + eapply H; eauto; simpl in *; tauto.
  - apply BUB_and_l. eapply H; eauto; simpl in *; tauto.
  - apply BUB_and_r. eapply H; eauto; simpl in *; tauto.
  - eapply BUB_forall; [exact p0|].
    eapply H; eauto.
    all: try (intros [z|]; simpl; [apply H2|exact p0]).
    all: try (intros [z|]; simpl; [apply H5|exact p0]).
    all: try (intros [z|]; simpl;
      [rewrite H7; destruct (pm z)|]; reflexivity).
Qed.


(** Последовательное раскрытие [count] внешних программных кванторов
    извлекает фактические допустимые свидетели и остаток обратного вывода.
    Каждый снятый квантор уменьшает числовую границу ровно на единицу;
    последующий захватоизбегающий перенос не добавляет высоты. *)
Lemma quantitative_open_many_extract :
  forall count h n l D B (e : environment B) (d : clause B) p t,
  count <= RuleDerivedWitnesses.clause_outer_foralls d ->
  context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
  bounded_uniform_back h n l D B e d p t ->
  exists ws opened remaining,
    length ws = count /\
    Forall (runtime_term_wf n l) ws /\
    RuleDerivedOpening.pure_open_many ws d = Some opened /\
    clause_wf n l opened /\
    h = count + remaining /\
    bounded_uniform_back remaining n l D B e opened p t.
Proof.
  induction count as [|count IH]; intros h n l D B e d p t
    Count CW EW DW Back.
  - exists [], d, h. simpl. repeat split; assumption || constructor.
  - destruct d as [B q head|B g q head|B body|B left0 right0];
      simpl in Count; try lia.
    destruct h as [|h].
    + pose proof (bounded_uniform_back_zero_observation
        _ _ _ _ _ _ _ _ _ Back eq_refl) as Impossible.
      simpl in Impossible. contradiction.
    + pose proof (bounded_uniform_back_forall_observation
        _ _ _ _ _ _ _ _ _ Back) as Obs.
      simpl in Obs. destruct (Obs h eq_refl) as [w [W Inner]].
      assert (EE : environment_wf n l (extend_environment w e)).
      { intros [b|]; simpl; [apply EW|exact W]. }
      destruct (IH h n l D (option B) (extend_environment w e) body p t
        ltac:(lia) CW EE DW Inner)
        as [ws [opened [remaining [Len [WW [Open [WF [Height UB]]]]]]]].
      exists (w :: ws), (RuleDerivedOpening.pure_open_clause (fun b => b) w opened),
        remaining.
      split; [simpl; now rewrite Len|].
      split; [constructor; assumption|].
      split; [simpl; now rewrite Open|].
      split; [eapply (proj2 RuleDerivedOpening.pure_open_wf); eauto|].
      split; [simpl; lia|].
      eapply (proj2 quantitative_pure_open_mutual); eauto.
      * intros c I. exists c. split; [exact I|].
        destruct c as [X cl ec].
        exists X, (@Some X), ec. simpl.
        rewrite (proj2 RuleDerivedOpening.pure_open_identity X cl (@Some X) w);
          [|reflexivity].
        split; [reflexivity|]. intros b. reflexivity.
Qed.

(** Количественный вариант [close_many_back_parallel] для произвольной
    формулы заключения, включая вложенные [GRule]. Фактические свидетели
    извлекаются из ограниченной обратной цепочки, после чего синтаксическая
    лемма [close_many_parallel_open] связывает раскрытие с одной параллельной
    подстановкой. Ни на [rho], ни на её образы не накладывается глобальная
    ограниченность идентификаторов.

    Формула [h = length xs + remaining] точнее оценки [h + length xs]:
    на раскрытие тратятся уже имевшиеся в обратной цепочке кванторные шаги. *)
Theorem quantitative_close_many_back_parallel :
  forall xs h n l D B (e : environment B) (d : RuleFormulas.clause B) rho p t,
  NoDup xs ->
  context_wf n l D -> environment_wf n l e ->
  clause_wf n l
    (solution_clause rho
      (RuleTranslation.translate_clause (RulePreparationDerive.close_many xs d))) ->
  bounded_uniform_back h n l D B e
    (solution_clause rho
      (RuleTranslation.translate_clause (RulePreparationDerive.close_many xs d)))
    p t ->
  exists ws remaining,
    length ws = length xs /\ Forall (runtime_term_wf n l) ws /\
    h = length xs + remaining /\
    bounded_uniform_back remaining n l D B e
      (solution_clause
        (fun x => if in_dec variable_eq_dec x xs
                  then RuleDerivedWitnesses.quantified_witness_assignment xs ws x
                  else rho x)
        (RuleTranslation.translate_clause d)) p t.
Proof.
  intros xs h n l D B e d rho p t ND CW EW DW Back.
  destruct (quantitative_open_many_extract (length xs) h n l D B e
    (solution_clause rho
      (RuleTranslation.translate_clause (RulePreparationDerive.close_many xs d)))
    p t (RuleDerivedWitnesses.close_many_outer_foralls xs B d rho)
    CW EW DW Back)
    as [ws [opened [remaining [Len [WW [Open [WF [Height UB]]]]]]]].
  rewrite (RuleDerivedTelescope.close_many_parallel_open xs ws B d rho ND Len)
    in Open.
  inversion Open; subst opened.
  exists ws, remaining. repeat split; assumption.
Qed.


(** * Количественное добавление охраны

    При построении закона [pure_guard] посылка вставляется в каждую
    потенциальную голову заключения. На одной сфокусированной цепочке
    выбирается лишь одна ветвь программной конъюнкции, поэтому для этой
    операции достаточно одной копии высоты вывода посылки. *)

(** Если заключение имеет обратный вывод высоты [hb], а охраняющая цель —
    вывод высоты [hq], то охранённое заключение имеет обратный вывод высоты
    не более [hb + hq + 1]. Тело исходного программного правила сохраняется,
    а под кванторами посылка переносится без роста высоты посредством
    [quantitative_pure_open_mutual]. *)
Theorem quantitative_back_pure_guard :
  forall B (d : clause B) n l D (e : environment B) a p t hb hq,
  context_wf n l D -> environment_wf n l e ->
  clause_wf n l d -> goal_wf n l a ->
  bounded_uniform hq n l D B e a ->
  bounded_uniform_back hb n l D B e d p t ->
  bounded_uniform_back (hb + hq + 1) n l D B e
    (RuleGuard.pure_guard a d) p t.
Proof.
  intros B d. induction d as [B q head|B body q head|B body IH
    |B left0 IHl right0 IHr];
    intros n l D e a p t hb hq CW EW DW AW UA Back.
  - pose proof (PureSearchLifting.uniform_back_fact_observation _ _ _ _ _
      _ _ _ ((proj2 bounded_uniform_forget) _ _ _ _ _ _ _ _ _ Back)) as Obs.
    simpl in Obs. destruct Obs as [Pred Head]. subst p.
    cbn [RuleGuard.pure_guard].
    eapply (proj2 bounded_uniform_height_mono) with (h := S hq).
    + apply BUB_rule; assumption.
    + lia.
  - destruct hb as [|hb].
    + pose proof (bounded_uniform_back_zero_observation
        _ _ _ _ _ _ _ _ _ Back eq_refl) as Impossible.
      simpl in Impossible. contradiction.
    + pose proof (bounded_uniform_back_rule_observation
        _ _ _ _ _ _ _ _ _ Back) as Obs.
      simpl in Obs. destruct (Obs hb eq_refl) as [Pred [Head Body]].
      subst p. cbn [RuleGuard.pure_guard].
      eapply (proj2 bounded_uniform_height_mono) with (h := S (S (hq + hb))).
      * apply BUB_rule; [exact Head|]. apply BU_and.
        -- eapply (proj1 bounded_uniform_height_mono); [exact UA|lia].
        -- eapply (proj1 bounded_uniform_height_mono); [exact Body|lia].
      * lia.
  - destruct hb as [|hb].
    + pose proof (bounded_uniform_back_zero_observation
        _ _ _ _ _ _ _ _ _ Back eq_refl) as Impossible.
      simpl in Impossible. contradiction.
    + pose proof (bounded_uniform_back_forall_observation
        _ _ _ _ _ _ _ _ _ Back) as Obs.
      simpl in Obs. destruct (Obs hb eq_refl) as [w [W Chain]].
      assert (EE : environment_wf n l (extend_environment w e)).
      { intros [b|]; simpl; [apply EW|exact W]. }
      assert (AU : bounded_uniform hq n l D (option B) (extend_environment w e)
        (RuleGuard.rename_binders_goal (@Some B) a)).
      { rewrite <- (proj1 RuleDerivedTelescope.pure_open_total_rename B a
          (option B) (@Some B) (fun b => Some (Some b)) w); [|reflexivity].
        eapply (proj1 quantitative_pure_open_mutual); eauto.
        intros c I. exists c. split; [exact I|].
        destruct c as [X cl ec].
        exists X, (@Some X), ec. simpl.
        rewrite (proj2 RuleDerivedOpening.pure_open_identity X cl (@Some X) w);
          [|reflexivity].
        split; [reflexivity|]. intros b. reflexivity. }
      cbn [RuleGuard.pure_guard].
      eapply (proj2 bounded_uniform_height_mono)
        with (h := S (hb + hq + 1)).
      * eapply BUB_forall; [exact W|].
        eapply IH; eauto.
        apply (proj2 (proj1 RuleGuard.rename_binders_formulas_wf B a
          (option B) (@Some B) n l)). exact AW.
      * lia.
  - destruct hb as [|hb].
    + pose proof (bounded_uniform_back_zero_observation
        _ _ _ _ _ _ _ _ _ Back eq_refl) as Impossible.
      simpl in Impossible. contradiction.
    + pose proof (bounded_uniform_back_and_observation
        _ _ _ _ _ _ _ _ _ Back) as Obs.
      simpl in Obs. destruct (Obs hb eq_refl) as [Left|Right].
      * cbn [RuleGuard.pure_guard].
        eapply (proj2 bounded_uniform_height_mono)
          with (h := S (hb + hq + 1)).
        -- apply BUB_and_l. eapply IHl; eauto. exact (proj1 DW).
        -- lia.
      * cbn [RuleGuard.pure_guard].
        eapply (proj2 bounded_uniform_height_mono)
          with (h := S (hb + hq + 1)).
        -- apply BUB_and_r. eapply IHr; eauto. exact (proj2 DW).
        -- lia.
Qed.


(** Подъём обратной цепочки через весь телескоп закона добавляет ровно
    по одному шагу на каждый допустимый свидетель. Порядок свидетелей
    совпадает с [law_binders_environment] и существующей реализацией
    [guard_close]. *)
Lemma quantitative_back_guard_close :
  forall n B (c : clause (RuleFormulas.binders n B)) bound level D
    (e : environment B) f p t h,
  (forall i, i < n -> runtime_term_wf bound level (f i)) ->
  bounded_uniform_back h bound level D (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n f e) c p t ->
  bounded_uniform_back (h + n) bound level D B e
    (RuleTranslation.guard_close n c) p t.
Proof.
  induction n as [|n IH]; intros B c bound level D e f p t h WF Back.
  - now rewrite Nat.add_0_r.
  - cbn [RuleTranslation.guard_close].
    replace (h + S n) with (S h + n) by lia.
    eapply IH with (f := fun i => f (S i)).
    + intros i I. apply WF. lia.
    + cbn [RuleDerivedTelescope.law_binders_environment] in Back.
      eapply BUB_forall with (witness := f 0); [apply WF; lia|exact Back].
Qed.

(** Количественная специализация полного закона: при заданных выводах
    посылки и заключения в одном окружении телескопа достаточно высоты
    [hb + hq + 1 + n]. Это синтаксический перенос; он не утверждает, что
    произвольный запрос даёт требуемый вывод посылки или фактические
    свидетели. *)
Theorem quantitative_back_law :
  forall n B (a : goal (RuleFormulas.binders n B))
    (d : clause (RuleFormulas.binders n B)) bound level D
    (e : environment B) f p t hb hq,
  context_wf bound level D ->
  environment_wf bound level (RuleDerivedTelescope.law_binders_environment n f e) ->
  goal_wf bound level a -> clause_wf bound level d ->
  (forall i, i < n -> runtime_term_wf bound level (f i)) ->
  bounded_uniform hq bound level D (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n f e) a ->
  bounded_uniform_back hb bound level D (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n f e) d p t ->
  bounded_uniform_back (hb + hq + 1 + n) bound level D B e
    (RuleTranslation.law n a d) p t.
Proof.
  intros n B a d bound level D e f p t hb hq CW EW AW DW WF UA Back.
  unfold RuleTranslation.law.
  eapply quantitative_back_guard_close; [exact WF|].
  eapply quantitative_back_pure_guard; eauto.
Qed.


(** * Количественное согласование поддержек окружения

    Для фактической производной параллельная подстановка свидетелей и
    нормализация конечного состояния не обязаны совпадать на всех связанных
    именах окружения. Старое доказательство устанавливает совпадение только
    на поддержке каждой формулы и затем применяет
    [uniform_supported_transport_bounded], теряя высоту. Ниже тот же
    контекстный перенос сохраняет границу высоты. *)

(** Прямой и обратный ограниченные выводы переносятся на поддерживающе
    эквивалентный контекст и поточечно согласованное на поддержке окружение.
    Корректность обоих полных контекстов и окружений требуется явно:
    вычисление [forall] проверяет и значения, не встречающиеся в формуле.
    Типы контекстных замыканий и их локальные области сохраняются. *)
Theorem quantitative_supported_transport_mutual :
  (forall h n l d B (e : environment B) g,
    bounded_uniform h n l d B e g ->
    context_wf n l d -> environment_wf n l e -> goal_wf n l g ->
    forall d' (e' : environment B),
      RuleDerivedGeneralization.supported_context_rel d d' ->
      context_wf n l d' -> environment_wf n l e' ->
      (forall b, In b (goal_binder_support g) -> e b = e' b) ->
      bounded_uniform h n l d' B e' g) /\
  (forall h n l d B (e : environment B) c p t,
    bounded_uniform_back h n l d B e c p t ->
    context_wf n l d -> environment_wf n l e -> clause_wf n l c ->
    forall d' (e' : environment B),
      RuleDerivedGeneralization.supported_context_rel d d' ->
      context_wf n l d' -> environment_wf n l e' ->
      (forall b, In b (clause_binder_support c) -> e b = e' b) ->
      bounded_uniform_back h n l d' B e' c p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - apply BU_eq.
    rewrite <- (RuleDerivedGeneralization.instantiate_binder_support_agree B a e e').
    2: { intros x X. apply H5. simpl. apply in_or_app. auto. }
    rewrite <- (RuleDerivedGeneralization.instantiate_binder_support_agree B b e e').
    + assumption.
    + intros x X. apply H5. simpl. apply in_or_app. auto.
  - apply BU_and; [eapply H|eapply H0]; eauto; simpl in *; try tauto;
      intros x X; apply H7; apply in_or_app; auto.
  - apply BU_or_l. eapply H; eauto; simpl in *; try tauto;
      intros x X; apply H6; apply in_or_app; auto.
  - apply BU_or_r. eapply H; eauto; simpl in *; try tauto;
      intros x X; apply H6; apply in_or_app; auto.
  - eapply BU_exists; [exact p|]. eapply H; eauto.
    + intros [x|]; simpl; [apply H1|exact p].
    + intros [x|]; simpl; [apply H5|exact p].
    + intros [x|] X; simpl.
      * apply H6. simpl. apply outer_binder_support_some. exact X.
      * reflexivity.
  - apply BU_forall; [exact H4|exact H5|exact H2|]. eapply H; eauto.
    + eapply (context_wf_mono d n (S n) l (S l)); eauto; lia.
    + intros [x|]; simpl.
      * exact (runtime_wf_mono (e x) n (S n) l (S l)
          (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) (H1 x)).
      * unfold runtime_term_wf, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + simpl in H2. exact ((proj1 formulas_wf_mono) _ g n (S n) l (S l)
        (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) H2).
    + eapply (context_wf_mono d' n (S n) l (S l)); eauto; lia.
    + intros [x|]; simpl.
      * exact (runtime_wf_mono (e' x) n (S n) l (S l)
          (Nat.le_succ_diag_r n) (Nat.le_succ_diag_r l) (H5 x)).
      * unfold runtime_term_wf, ids_below. simpl.
        split; [intros i [<-|[]]; lia|lia].
    + intros [x|] X; simpl.
      * apply H6. simpl. apply outer_binder_support_some. exact X.
      * reflexivity.
  - apply BU_implies. eapply H; eauto.
    + constructor; [split; [exact H1|simpl in H2; tauto]|exact H0].
    + simpl in H2. tauto.
    + destruct H3 as [F R]. split; intros q [E|I].
      * subst q. eexists. split; [left; reflexivity|].
        constructor. intros x X. apply H6. simpl.
        apply in_or_app. left. exact X.
      * destruct (F q I) as [q' [J Rel]].
        exists q'. split; [right; exact J|exact Rel].
      * subst q. eexists. split; [left; reflexivity|].
        constructor. intros x X. apply H6. simpl.
        apply in_or_app. left. exact X.
      * destruct (R q I) as [q' [J Rel]].
        exists q'. split; [right; exact J|exact Rel].
    + constructor; [split; [exact H5|simpl in H2; tauto]|exact H4].
    + intros x X. apply H6. simpl. apply in_or_app. right. exact X.
  - pose proof (proj1 H3 c i) as [c' [Ic Rel]].
    assert (Wc : closure_wf n l c)
      by (apply Forall_forall with (x := c) in H0; assumption).
    assert (Wc' : closure_wf n l c')
      by (apply Forall_forall with (x := c') in H4; assumption).
    destruct Rel.
    eapply BU_atom with
      (c := {| closure_binders := B0; closure_clause := c;
               closure_env := e'0 |}); [exact Ic|].
    rewrite <- (RuleDerivedGeneralization.instantiate_binder_support_agree B t e e');
      [|exact H6].
    eapply H; eauto; apply Wc || apply Wc'.
  - apply BUB_fact.
    rewrite <- (RuleDerivedGeneralization.instantiate_binder_support_agree
      B head e e'); eauto.
  - apply BUB_rule.
    + rewrite <- (RuleDerivedGeneralization.instantiate_binder_support_agree
        B head e e'); eauto.
      intros x X. apply H6. simpl. apply in_or_app. right. exact X.
    + eapply H; eauto; simpl in *; try tauto.
      intros x X. apply H6. simpl. apply in_or_app. left. exact X.
  - apply BUB_and_l. eapply H; eauto; simpl in *; try tauto;
      intros x X; apply H6; apply in_or_app; auto.
  - apply BUB_and_r. eapply H; eauto; simpl in *; try tauto;
      intros x X; apply H6; apply in_or_app; auto.
  - eapply BUB_forall; [exact p0|]. eapply H; eauto.
    + intros [x|]; simpl; [apply H1|exact p0].
    + intros [x|]; simpl; [apply H5|exact p0].
    + intros [x|] X; simpl.
      * apply H6. simpl. apply outer_binder_support_some. exact X.
      * reflexivity.
Qed.


(** * Высота запроса после согласования контекста

    Этот мост объединяет уже доказанные ограниченные по высоте подъём,
    параллельную остаточную подстановку и перенос по поддержке. Отношение
    [supported_context_rel] предъявляется явно: в фактическом доказательстве
    его необходимо вывести из полного matcher, свежести, вычитания поддержки
    контекста и расширения хранилищ; здесь эти условия не подменяются
    предположением о существовании атомарного обслуживания. *)

(** При доказанном согласовании исходного инстанцированного контекста с
    конечной базой запрос на любой большей границе сохраняет высоту [h].
    Остаточная подстановка вычисляется из фактических свидетелей и [out].
    Ни равенство функций окружения, ни глобальная ограниченность образов
    произвольного исходного scoped-решения не требуются. *)
Theorem quantitative_parallel_query_at_base :
  forall h n m l k D B (env : environment B) (g : goal B)
    xs ws out (Sout : store_normalizes (store out)) base,
  let residual := Actual.bounded_parallel_residual m k xs ws out Sout in
  n <= m -> l <= k ->
  context_wf n l D -> environment_wf n l env -> goal_wf n l g ->
  RuleSearch.state_wf out -> next_id out <= m ->
  Forall (runtime_term_wf m k) ws ->
  bounded_uniform h n l D B env g ->
  RuleDerivedGeneralization.supported_context_rel
    (solution_context residual D) base ->
  context_wf m k base ->
  bounded_uniform h m k base B (solution_environment residual env)
    (solution_goal residual g).
Proof.
  intros h n m l k D B env g xs ws out Sout base.
  cbn zeta.
  intros N L CW EW GW OW Bound WW U Rel BaseW.
  set (residual := Actual.bounded_parallel_residual m k xs ws out Sout) in *.
  assert (ResidualW : substitution_wf m k residual).
  { unfold residual. eapply Actual.bounded_parallel_residual_wf; eauto. }
  assert (CW' : context_wf m k D).
  { exact (context_wf_mono D n m l k N L CW). }
  assert (EW' : environment_wf m k env).
  { intros b. eapply runtime_wf_mono; [exact N|exact L|apply EW]. }
  assert (GW' : goal_wf m k g).
  { exact ((proj1 formulas_wf_mono) B g n m l k N L GW). }
  assert (Sub : bounded_uniform h m k (solution_context residual D) B
    (solution_environment residual env) (solution_goal residual g)).
  { unfold residual.
    exact (quantitative_raised_parallel_residual h n m l k D B env g
      xs ws out Sout N L CW EW GW OW Bound WW U). }
  eapply (proj1 quantitative_supported_transport_mutual); [exact Sub| | | | | | |].
  - now apply solution_context_wf.
  - now apply solution_environment_wf.
  - now apply (proj1 solution_formulas_wf).
  - exact Rel.
  - exact BaseW.
  - now apply solution_environment_wf.
  - intros. reflexivity.
Qed.


(** * Количественное закрытие окружения

    Перенос по произвольной capture-avoiding подстановке связанных имён
    сохраняет высоту. Условие корректности относится к выбранным термам
    окружения и текущей границе, а не к образам произвольной логической
    подстановки. *)

Import RuleDerivedEnvironment RuleDerivedEnvironmentUniform.
Module QRP := RulePreparation.

(** Прямой перенос целей и сфокусированных обратных цепочек при полной
    подстановке связанных имён; контекстные соответствия двусторонние и
    проходят через локально добавленные замыкания. *)
Theorem quantitative_full_env_forward :
  (forall h n l D B (e : environment B) g, bounded_uniform h n l D B e g ->
    forall C (f : B -> term C) (e' : environment C) D',
      context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
      context_wf n l D' -> environment_wf n l e' ->
      (forall b, formula_term_wf n l (f b)) ->
      full_env_context_rel n l D D' ->
      (forall b, e b = apply_bound_env e' (f b)) ->
      bounded_uniform h n l D' C e' (full_env_goal f g)) /\
  (forall h n l D B (e : environment B) d p t,
    bounded_uniform_back h n l D B e d p t ->
    forall C (f : B -> term C) (e' : environment C) D',
      context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
      context_wf n l D' -> environment_wf n l e' ->
      (forall b, formula_term_wf n l (f b)) ->
      full_env_context_rel n l D D' ->
      (forall b, e b = apply_bound_env e' (f b)) ->
      bounded_uniform_back h n l D' C e' (full_env_clause f d) p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - apply BU_eq.
    rewrite !full_env_instantiate_term.
    rewrite <- (apply_bound_env_pointwise B a e
      (fun b => apply_bound_env e' (f b))).
    + rewrite <- (apply_bound_env_pointwise B b e
        (fun b => apply_bound_env e' (f b))); eauto.
    + auto.
  - apply BU_and; [eapply H|eapply H0]; eauto; simpl in *; tauto.
  - apply BU_or_l. eapply H; eauto; simpl in *; tauto.
  - apply BU_or_r. eapply H; eauto; simpl in *; tauto.
  - eapply BU_exists; [exact p|]. eapply H; eauto.
    + intros [z|]; simpl; [apply H1|exact p].
    + intros [z|]; simpl; [apply H4|exact p].
    + apply full_env_lift_wf. exact H5.
    + intros [z|]; rewrite full_env_lift_instantiate; simpl; auto.
  - cbn [full_env_goal].
    apply BU_forall; [exact H3|exact H4| |].
    + apply (proj1 full_env_formulas_wf).
      * apply full_env_lift_wf. exact H5.
      * exact H2.
    + eapply H; eauto.
      * eapply (context_wf_mono d n (S n) l (S l)); [lia|lia|exact H0].
      * intros [z|]; simpl.
        -- eapply (runtime_wf_mono _ n (S n) l (S l)); [lia|lia|apply H1].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * eapply (proj1 formulas_wf_mono _ g n (S n) l (S l));
          [lia|lia|exact H2].
      * eapply (context_wf_mono D' n (S n) l (S l)); [lia|lia|exact H3].
      * intros [z|]; simpl.
        -- eapply (runtime_wf_mono _ n (S n) l (S l)); [lia|lia|apply H4].
        -- split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
      * apply full_env_lift_wf. intros z.
        eapply (formula_term_wf_mono _ _ n (S n) l (S l));
          [lia|lia|apply H5].
      * eapply (full_env_context_rel_mono n l (S n) (S l));
          [lia|lia|exact H6].
      * intros [z|]; rewrite full_env_lift_instantiate; simpl; auto.
  - cbn [full_env_goal]. apply BU_implies. eapply H; eauto.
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
    eapply BU_atom with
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
  - cbn [full_env_clause]. apply BUB_fact.
    rewrite full_env_instantiate_term.
    rewrite <- (apply_bound_env_pointwise B head e
      (fun b => apply_bound_env e' (f b))); auto.
  - cbn [full_env_clause]. apply BUB_rule.
    + rewrite full_env_instantiate_term.
      rewrite <- (apply_bound_env_pointwise B head e
        (fun b => apply_bound_env e' (f b))); auto.
    + eapply H; eauto; simpl in *; tauto.
  - apply BUB_and_l. eapply H; eauto; simpl in *; tauto.
  - apply BUB_and_r. eapply H; eauto; simpl in *; tauto.
  - eapply BUB_forall; [exact p0|]. eapply H; eauto.
    + intros [z|]; simpl; [apply H1|exact p0].
    + intros [z|]; simpl; [apply H4|exact p0].
    + apply full_env_lift_wf. exact H5.
    + intros [z|]; rewrite full_env_lift_instantiate; simpl; auto.
Qed.


(** Обратное направление индукции по уже закрытому ограниченному выводу.
    Исходная формула и подстановка связанных имён остаются произвольными;
    поэтому выбираемое атомом закрытое замыкание восстанавливается через
    обратную часть отношения контекстов. Высота не увеличивается. *)
Theorem quantitative_full_env_reverse :
  (forall h n l D' C (e' : environment C) g',
    bounded_uniform h n l D' C e' g' ->
    forall B (g : goal B) (f : B -> term C) (e : environment B) D,
      g' = full_env_goal f g ->
      context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
      context_wf n l D' -> environment_wf n l e' ->
      (forall b, formula_term_wf n l (f b)) ->
      full_env_context_rel n l D D' ->
      (forall b, e b = apply_bound_env e' (f b)) ->
      bounded_uniform h n l D B e g) /\
  (forall h n l D' C (e' : environment C) d' p t,
    bounded_uniform_back h n l D' C e' d' p t ->
    forall B (d : clause B) (f : B -> term C) (e : environment B) D,
      d' = full_env_clause f d ->
      context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
      context_wf n l D' -> environment_wf n l e' ->
      (forall b, formula_term_wf n l (f b)) ->
      full_env_context_rel n l D D' ->
      (forall b, e b = apply_bound_env e' (f b)) ->
      bounded_uniform_back h n l D B e d p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - destruct g; simpl in H; try discriminate. constructor.
  - destruct g; simpl in H; try discriminate.
    assert (Ea : a = QRP.subst_binders_term f t).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return term T -> term T with
         | GEq x _ => fun _ => x | _ => fun x => x end) a) H). }
    assert (Eb : b = QRP.subst_binders_term f t0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return term T -> term T with
         | GEq _ x => fun _ => x | _ => fun x => x end) b) H). }
    rewrite Ea, Eb, !full_env_instantiate_term in e0.
    apply BU_eq.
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
    apply BU_and; [eapply H|eapply H0]; eauto.
  - destruct g; simpl in H0; try discriminate.
    assert (Ea : a = full_env_goal f g1).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GOr x _ => fun _ => x | _ => fun x => x end) a) H0). }
    simpl in H3. apply BU_or_l. eapply H; eauto. exact (proj1 H3).
  - destruct g; simpl in H0; try discriminate.
    assert (Eb : b = full_env_goal f g2).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal T -> goal T with
         | GOr _ x => fun _ => x | _ => fun x => x end) b) H0). }
    simpl in H3. apply BU_or_r. eapply H; eauto. exact (proj2 H3).
  - destruct g0; simpl in H0; try discriminate.
    assert (Eg : g = full_env_goal (QRP.lift_term_env f) g0).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal (option T) -> goal (option T) with
         | GExists x => fun _ => x | _ => fun x => x end) g) H0). }
    eapply BU_exists; [exact p|].
    eapply H with (f := QRP.lift_term_env f); eauto.
    + intros [x|]; simpl; [apply H2|exact p].
    + intros [x|]; simpl; [apply H5|exact p].
    + apply full_env_lift_wf. exact H6.
    + intros [x|]; rewrite full_env_lift_instantiate; simpl; auto.
  - destruct g1; simpl in H0; try discriminate.
    assert (Eg : g = full_env_goal (QRP.lift_term_env f) g1).
    { exact (f_equal (fun z : goal B =>
        (match z in goal T return goal (option T) -> goal (option T) with
         | GForall x => fun _ => x | _ => fun x => x end) g) H0). }
    apply BU_forall; [exact H1|exact H2|exact H3|].
    eapply H with (f := QRP.lift_term_env f); eauto.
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
    + apply full_env_lift_wf. intros z.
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
    apply BU_implies.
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
    assert (Et : t = QRP.subst_binders_term f t0).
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
    eapply BU_atom with (c := c0); [exact Ic|].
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
    assert (Eh : head = QRP.subst_binders_term f t0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return term T -> term T with
         | DAtom _ x => fun _ => x | _ => fun x => x end) head) H). }
    subst n0. rewrite Eh, full_env_instantiate_term in e0.
    apply BUB_fact.
    rewrite <- (apply_bound_env_pointwise B0 t0 e1
      (fun x => apply_bound_env e (f x))) in e0 by auto.
    exact e0.
  - destruct d0; simpl in H0; try discriminate.
    assert (Ep : p = n0).
    { exact (f_equal (fun z : clause B =>
        match z with DImplies _ q _ => q | _ => p end) H0). }
    assert (Eh : head = QRP.subst_binders_term f t0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return term T -> term T with
         | DImplies _ _ x => fun _ => x | _ => fun x => x end) head) H0). }
    assert (Eg : g = full_env_goal f g0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return goal T -> goal T with
         | DImplies x _ _ => fun _ => x | _ => fun x => x end) g) H0). }
    subst n0. rewrite Eh, full_env_instantiate_term in e0. apply BUB_rule.
    + rewrite <- (apply_bound_env_pointwise B0 t0 e1
        (fun x => apply_bound_env e (f x))) in e0 by auto.
      exact e0.
    + simpl in H3. eapply H; eauto. exact (proj1 H3).
  - destruct d0; simpl in H0; try discriminate.
    assert (Ea : a = full_env_clause f d0_1).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return clause T -> clause T with
         | DAnd x _ => fun _ => x | _ => fun x => x end) a) H0). }
    simpl in H3. apply BUB_and_l. eapply H; eauto. exact (proj1 H3).
  - destruct d0; simpl in H0; try discriminate.
    assert (Eb : b = full_env_clause f d0_2).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return clause T -> clause T with
         | DAnd _ x => fun _ => x | _ => fun x => x end) b) H0). }
    simpl in H3. apply BUB_and_r. eapply H; eauto. exact (proj2 H3).
  - destruct d0; simpl in H0; try discriminate.
    assert (Ec : c = full_env_clause (QRP.lift_term_env f) d0).
    { exact (f_equal (fun z : clause B =>
        (match z in clause T return clause (option T) -> clause (option T) with
         | DForall x => fun _ => x | _ => fun x => x end) c) H0). }
    eapply BUB_forall; [exact p0|].
    eapply H with (f := QRP.lift_term_env f); eauto.
    + intros [x|]; simpl; [apply H2|exact p0].
    + intros [x|]; simpl; [apply H5|exact p0].
    + apply full_env_lift_wf. exact H6.
    + intros [x|]; rewrite full_env_lift_instantiate; simpl; auto.
Qed.


(** Полное закрытие корректного лексического окружения сохраняет и отражает
    одну и ту же высоту как прямого, так и обратного вывода. Формула и
    контекст могут содержать произвольные чистые переводы вложенных
    [GRule]; префиксы являются обычной частью [D]. *)
Theorem quantitative_full_env_close :
  (forall h n l D B (e : environment B) (g : goal B),
    context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
    (bounded_uniform h n l D B e g <->
     bounded_uniform h n l D Empty_set closed_environment (full_env_goal e g))) /\
  (forall h n l D B (e : environment B) (d : clause B) p t,
    context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
    (bounded_uniform_back h n l D B e d p t <->
     bounded_uniform_back h n l D Empty_set closed_environment
       (full_env_clause e d) p t)).
Proof.
  split.
  - intros h n l D B e g CW EW GW. split; intro U.
    + eapply (proj1 quantitative_full_env_forward); [exact U| | | | | | | |].
      * exact CW.
      * exact EW.
      * exact GW.
      * exact CW.
      * intros [].
      * intros b. apply herbrand_runtime_formula_wf. apply EW.
      * apply full_env_context_rel_refl.
      * intros b. symmetry. apply QRP.instantiate_closed_env.
    + eapply (proj1 quantitative_full_env_reverse); [exact U| | | | | | | | |].
      * reflexivity.
      * exact CW.
      * exact EW.
      * exact GW.
      * exact CW.
      * intros [].
      * intros b. apply herbrand_runtime_formula_wf. apply EW.
      * apply full_env_context_rel_refl.
      * intros b. symmetry. apply QRP.instantiate_closed_env.
  - intros h n l D B e d p t CW EW DW. split; intro U.
    + eapply (proj2 quantitative_full_env_forward); [exact U| | | | | | | |].
      * exact CW.
      * exact EW.
      * exact DW.
      * exact CW.
      * intros [].
      * intros b. apply herbrand_runtime_formula_wf. apply EW.
      * apply full_env_context_rel_refl.
      * intros b. symmetry. apply QRP.instantiate_closed_env.
    + eapply (proj2 quantitative_full_env_reverse); [exact U| | | | | | | | |].
      * reflexivity.
      * exact CW.
      * exact EW.
      * exact DW.
      * exact CW.
      * intros [].
      * intros b. apply herbrand_runtime_formula_wf. apply EW.
      * apply full_env_context_rel_refl.
      * intros b. symmetry. apply QRP.instantiate_closed_env.
Qed.


(** Ослабление корректной цели по допустимому отношению контекстов не
    увеличивает высоту; обратная часть нужна при выборе программной формулы.
    Оно применяется ниже только для добавления уже корректного лексического
    префикса и закона. *)
Lemma quantitative_context_weaken_mutual :
  (forall h n l D B (e : environment B) g,
    bounded_uniform h n l D B e g ->
    forall D', context_weaken n l D D' -> bounded_uniform h n l D' B e g) /\
  (forall h n l D B (e : environment B) d p t,
    bounded_uniform_back h n l D B e d p t ->
    forall D', context_weaken n l D D' ->
      bounded_uniform_back h n l D' B e d p t).
Proof.
  apply bounded_uniform_mutind; intros.
  - constructor.
  - now constructor.
  - apply BU_and; [eapply H|eapply H0]; eauto.
  - apply BU_or_l. eapply H; eauto.
  - apply BU_or_r. eapply H; eauto.
  - eapply BU_exists; [exact p|]. eapply H; eauto.
  - apply BU_forall.
    + eapply context_weaken_wf; eauto.
    + exact e0.
    + exact g0.
    + eapply H. apply (context_weaken_mono n (S n) l (S l));
        [lia|lia|assumption].
  - apply BU_implies. eapply H. now apply context_weaken_cons.
  - eapply BU_atom.
    + eapply (proj1 H0); eauto.
    + eapply H; eauto.
  - now constructor.
  - apply BUB_rule; [exact e0|]. eapply H; eauto.
  - apply BUB_and_l. eapply H; eauto.
  - apply BUB_and_r. eapply H; eauto.
  - eapply BUB_forall; [exact p0|]. eapply H; eauto.
Qed.

(** Чистый запрос после подъёма, параллельной подстановки и согласования
    поддержек переносится под любой корректный лексический префикс и закон,
    затем закрывается по полному окружению без роста высоты.

    Это устраняет количественную потерю до точки [QueryClosed] старого
    доказательства. Согласование контекстов остаётся явным обязательством:
    его конструкция из matcher и свежести сама здесь не доказывается. *)
Theorem quantitative_parallel_query_closed_under_law :
  forall h n m l k D B (env : environment B) (g : goal B)
    xs ws out (Sout : store_normalizes (store out)) base prefix law,
  let residual := Actual.bounded_parallel_residual m k xs ws out Sout in
  n <= m -> l <= k ->
  context_wf n l D -> environment_wf n l env -> goal_wf n l g ->
  RuleSearch.state_wf out -> next_id out <= m ->
  Forall (runtime_term_wf m k) ws ->
  bounded_uniform h n l D B env g ->
  RuleDerivedGeneralization.supported_context_rel
    (solution_context residual D) base ->
  context_wf m k (prefix ++ law :: base) ->
  bounded_uniform h m k (prefix ++ law :: base) Empty_set closed_environment
    (full_env_goal (solution_environment residual env) (solution_goal residual g)).
Proof.
  intros h n m l k D B env g xs ws out Sout base prefix law.
  cbn zeta.
  intros N L CW EW GW OW Bound WW U Rel FullW.
  set (residual := Actual.bounded_parallel_residual m k xs ws out Sout) in *.
  assert (BaseW : context_wf m k base).
  { unfold context_wf in *. apply Forall_forall. intros c InC.
    apply Forall_forall with (x := c) in FullW; [exact FullW|].
    apply in_or_app. right. now right. }
  assert (BaseU : bounded_uniform h m k base B
    (solution_environment residual env) (solution_goal residual g)).
  { unfold residual.
    exact (quantitative_parallel_query_at_base h n m l k D B env g xs ws
      out Sout base N L CW EW GW OW Bound WW U Rel BaseW). }
  assert (Expanded : bounded_uniform h m k (prefix ++ law :: base) B
    (solution_environment residual env) (solution_goal residual g)).
  { eapply (proj1 quantitative_context_weaken_mutual); [exact BaseU|].
    split.
    - intros c InC. apply in_or_app. right. now right.
    - intros c InC. right.
      unfold context_wf in FullW.
      apply Forall_forall with (x := c) in FullW; assumption. }
  assert (RW : substitution_wf m k residual).
  { unfold residual. eapply Actual.bounded_parallel_residual_wf; eauto. }
  assert (EW' : environment_wf m k env).
  { intros b. eapply runtime_wf_mono; [exact N|exact L|apply EW]. }
  assert (GW' : goal_wf m k g).
  { exact ((proj1 formulas_wf_mono) B g n m l k N L GW). }
  apply (proj1 (proj1 quantitative_full_env_close h m k
    (prefix ++ law :: base) B (solution_environment residual env)
    (solution_goal residual g) FullW
    (solution_environment_wf m k residual B env EW' RW)
    ((proj1 solution_formulas_wf) B g m k residual GW' RW))).
  exact Expanded.
Qed.


(** * Согласование контекста из фактической подготовки и ответа

    Следующий результат устраняет явную гипотезу отношения контекстов из
    предыдущего моста для настоящего [derive_ctx]. Список обобщения
    вычисляется точно так же, как в реализации, включая вычитание
    захваченных имён, область результата полного matcher и [nodup].
    Фактический ответ запроса даёт свежесть выбранных имён относительно
    поддержки каждой исходной программной формулы и используемых имён её
    окружения. *)

(** Параллельная подстановка свидетелей после нормализации ответа согласует
    нормализованную на [mid] программу с программой, нормализованной на
    расширяющем [out], на всей необходимой поддержке.

    Требования корректности касаются входной подготовки и промежуточного
    состояния, а также числовой границы, покрывающей оба счётчика.
    Равенство хранилищ или равенство функций окружения не предполагаются;
    не требуется и глобальная ограниченность образов [rho]. *)
Theorem quantitative_actual_supported_context :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) bound lev ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> level <= lev ->
  let captured := RulePreparationDerive.list_minus
    (RulePreparationDerive.goal_free_norm (store mid) Smid env a' ++
     RulePreparationDerive.clause_free_norm (store mid) Smid env d') vs in
  let general := RulePreparationDerive.list_minus
    (RulePreparationDerive.list_minus
      (RulePreparationDerive.goal_free_norm (store mid) Smid env q)
      (RulePreparationDerive.context_free_support (store mid) Smid ctx)) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with None => true | Some _ => false end)
    vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  let residual := Actual.bounded_parallel_residual bound lev quantified ws out Sout in
  let rho := normal_substitution (store out) Sout in
  RuleDerivedGeneralization.supported_context_rel
    (solution_context residual
      (solution_context (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_context ctx)))
    (solution_context rho (RuleTranslationContext.translate_context ctx)).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound lev ws WF Prep Emits MidW Ext Bs Bm Level.
  cbn zeta.
  set (captured := RulePreparationDerive.list_minus
    (RulePreparationDerive.goal_free_norm (store mid) Smid env a' ++
     RulePreparationDerive.clause_free_norm (store mid) Smid env d') vs).
  set (general := RulePreparationDerive.list_minus
    (RulePreparationDerive.list_minus
      (RulePreparationDerive.goal_free_norm (store mid) Smid env q)
      (RulePreparationDerive.context_free_support (store mid) Smid ctx)) captured).
  set (remain := filter
    (fun x => match StoreImpl.lookup x sigma with None => true | Some _ => false end)
    vs).
  set (quantified := nodup variable_eq_dec (general ++ remain)).
  set (rho := normal_substitution (store out) Sout).
  set (parallel := fun x =>
    if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x
    else rho x).
  set (residual := Actual.bounded_parallel_residual bound lev quantified ws out Sout).
  destruct WF as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits)
    as [u [next [Reach Step]]].
  pose proof (RuleDerivedGeneralization.query_answer_quantified_pure_context_fresh
    B level s Sin env ctx q n a d k vs a' d' sigma prepared u mid next Smid
    Prep (proj1 SW) QW EW CW Reach Step) as Fresh.
  cbn zeta in Fresh.
  change (forall c, In c ctx -> forall x, In x quantified ->
    ~ In x (clause_logical_support
      (solution_clause (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_clause (RuleFormulas.closure_clause c)))) /\
    (forall b, In b (clause_binder_support
      (RuleTranslation.translate_clause (RuleFormulas.closure_clause c))) ->
      ~ In x (term_logical_support
        (solution_environment (normal_substitution (store mid) Smid)
          (RuleFormulas.closure_env c) b)))) in Fresh.
  assert (ResidualClause : forall c, In c ctx ->
    solution_clause parallel
      (solution_clause (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_clause (RuleFormulas.closure_clause c))) =
    solution_clause rho (RuleTranslation.translate_clause (RuleFormulas.closure_clause c))).
  { intros c Ic.
    transitivity (solution_clause rho
      (solution_clause (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_clause (RuleFormulas.closure_clause c)))).
    - apply (proj2 Actual.solution_formulas_support_agree).
      intros x X. unfold parallel.
      destruct (in_dec variable_eq_dec x quantified) as [Q|Q]; [|reflexivity].
      exfalso. exact (proj1 (Fresh c Ic x Q) X).
    - rewrite (proj2
        RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
      apply (proj2 RuleDerivedTelescope.solution_formulas_pointwise). intros x.
      symmetry. unfold rho.
      exact (normal_instance (store mid) (LVar x)
        (normal_substitution (store mid) Smid x)
        (normal_substitution (store out) Sout)
        (normal_form_correct (store mid) Smid (LVar x))
        (store_model_restrict _ _ _ Ext
          (normal_substitution_is_model (store out) Sout))). }
  assert (ResidualEnv : forall c, In c ctx ->
    forall b, In b (clause_binder_support
      (RuleTranslation.translate_clause (RuleFormulas.closure_clause c))) ->
    subst_logical parallel
      (subst_logical (normal_substitution (store mid) Smid)
        (RuleFormulas.closure_env c b)) =
    subst_logical rho (RuleFormulas.closure_env c b)).
  { intros c Ic b Bc.
    transitivity (subst_logical rho
      (subst_logical (normal_substitution (store mid) Smid) (RuleFormulas.closure_env c b))).
    - apply instance_logical_support_agree. intros x X.
      unfold parallel. destruct (in_dec variable_eq_dec x quantified) as [Q|Q];
        [|reflexivity].
      exfalso. exact (proj2 (Fresh c Ic x Q) b Bc X).
    - rewrite subst_logical_compose.
      apply instance_logical_support_agree. intros x _.
      symmetry. unfold rho.
      exact (normal_instance (store mid) (LVar x)
        (normal_substitution (store mid) Smid x)
        (normal_substitution (store out) Sout)
        (normal_form_correct (store mid) Smid (LVar x))
        (store_model_restrict _ _ _ Ext
          (normal_substitution_is_model (store out) Sout))). }
  assert (Context0 : context_wf bound level
    (RuleTranslationContext.translate_context ctx)).
  { apply RuleTranslationContext.translate_context_wf.
    eapply (RuleSearchInvariants.context_wf_mono ctx (next_id s) bound
      level level); [exact Bs|lia|exact CW]. }
  destruct MidW as [FreshMid [NormMid ScopedMid]].
  assert (MidBaseW : context_wf bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleTranslationContext.translate_context ctx))).
  { unfold solution_context. apply Forall_forall. intros c I.
    apply in_map_iff in I. destruct I as [c0 [<- I]].
    pose proof Context0 as C0.
    apply Forall_forall with (x := c0) in C0; [|exact I].
    destruct c0 as [X cl ce]. destruct C0 as [EC CC].
    unfold solution_closure. simpl in *.
    split.
    - pose proof (PureSearchAnswerUniform.answer_environment_wf X ce bound
        level mid Smid FreshMid ScopedMid EC) as E.
      rewrite Nat.max_l in E by exact Bm. exact E.
    - pose proof (proj2 PureSearchAnswerUniform.solution_formulas_wf_both X cl
        bound level mid Smid FreshMid ScopedMid CC) as C.
      rewrite Nat.max_l in C by exact Bm. exact C. }
  assert (MidBaseRaised : context_wf bound lev
    (solution_context (normal_substitution (store mid) Smid)
      (RuleTranslationContext.translate_context ctx))).
  { eapply (context_wf_mono _ bound bound level lev); eauto; lia. }
  assert (PairRel : forall c, In c ctx ->
    RuleDerivedGeneralization.supported_closure_rel
      (solution_closure residual
        (solution_closure (normal_substitution (store mid) Smid)
          (RuleTranslationContext.translate_closure c)))
      (solution_closure rho (RuleTranslationContext.translate_closure c))).
  { intros c Ic.
    assert (MC : closure_wf bound lev
      (solution_closure (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_closure c))).
    { apply Forall_forall with
        (x := solution_closure (normal_substitution (store mid) Smid)
          (RuleTranslationContext.translate_closure c)) in MidBaseRaised.
      - exact MidBaseRaised.
      - unfold solution_context, RuleTranslationContext.translate_context.
        apply in_map. apply in_map. exact Ic. }
    pose proof (ResidualClause c Ic) as CE.
    pose proof (ResidualEnv c Ic) as EE.
    destruct c as [X cl ec]. simpl in *.
    destruct MC as [ME MC].
    unfold solution_closure. cbn.
    assert (EqClause :
      solution_clause residual
        (solution_clause (normal_substitution (store mid) Smid)
          (RuleTranslation.translate_clause cl)) =
      solution_clause rho (RuleTranslation.translate_clause cl)).
    { transitivity (solution_clause parallel
        (solution_clause (normal_substitution (store mid) Smid)
          (RuleTranslation.translate_clause cl))).
      - unfold residual, parallel, rho.
        apply (proj2 Actual.bounded_parallel_residual_formulas). exact MC.
      - exact CE. }
    rewrite EqClause. constructor.
    intros b Ib.
    rewrite (proj2 RuleDerivedGeneralization.solution_formulas_binder_support) in Ib.
    unfold solution_environment.
    transitivity (subst_logical parallel
      (subst_logical (normal_substitution (store mid) Smid) (ec b))).
    - unfold residual, parallel, rho.
      apply Actual.bounded_parallel_residual_instance. apply ME.
    - apply EE. exact Ib. }
  split.
  - intros c I.
    unfold solution_context, RuleTranslationContext.translate_context in I.
    apply in_map_iff in I. destruct I as [c1 [<- I]].
    apply in_map_iff in I. destruct I as [c2 [<- I]].
    apply in_map_iff in I. destruct I as [rc [<- I]].
    exists (solution_closure rho (RuleTranslationContext.translate_closure rc)).
    split.
    + unfold solution_context, RuleTranslationContext.translate_context.
      apply in_map. apply in_map. exact I.
    + apply PairRel. exact I.
  - intros c I.
    unfold solution_context, RuleTranslationContext.translate_context in I.
    apply in_map_iff in I. destruct I as [c1 [<- I]].
    apply in_map_iff in I. destruct I as [rc [<- I]].
    exists (solution_closure residual
      (solution_closure (normal_substitution (store mid) Smid)
        (RuleTranslationContext.translate_closure rc))).
    split.
    + unfold solution_context, RuleTranslationContext.translate_context.
      apply in_map. apply in_map. apply in_map. exact I.
    + apply PairRel. exact I.
Qed.


(** Корректность секвенции запроса после нормализации фактическим [mid].
    Граница покрывает и исходный счётчик, и счётчик ответа; входное
    корректное scoped-состояние не заменяется предположением об ограниченности
    произвольной подстановки на всех именах. *)
Lemma quantitative_actual_mid_sequent_wf :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s mid
    (Smid : store_normalizes (store mid)) bound,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RuleSearch.state_wf mid ->
  next_id s <= bound -> next_id mid <= bound ->
  context_wf bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleTranslationContext.translate_context ctx)) /\
  environment_wf bound level
    (solution_environment (normal_substitution (store mid) Smid) env) /\
  goal_wf bound level
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q)).
Proof.
  intros B ctx env level q n a d k s mid Smid bound WF MidW Bs Bm.
  destruct WF as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct MidW as [FreshMid [NormMid ScopedMid]].
  assert (Env0 : environment_wf bound level env).
  { intros b. eapply (runtime_wf_mono (env b) (next_id s) bound level level);
      [exact Bs|lia|apply EW]. }
  assert (Q0 : goal_wf bound level (RuleTranslation.translate_goal q)).
  { apply (proj2 (proj1 RuleTranslation.translate_wf _ _ _ _)).
    eapply (proj1 RuleFormulas.formulas_wf_mono _ q (next_id s) bound level level);
      [exact Bs|lia|exact QW]. }
  assert (Context0 : context_wf bound level
    (RuleTranslationContext.translate_context ctx)).
  { apply RuleTranslationContext.translate_context_wf.
    eapply (RuleSearchInvariants.context_wf_mono ctx (next_id s) bound
      level level); [exact Bs|lia|exact CW]. }
  split.
  - unfold solution_context. apply Forall_forall. intros c I.
    apply in_map_iff in I. destruct I as [c0 [<- I]].
    apply Forall_forall with (x := c0) in Context0; [|exact I].
    destruct c0 as [X cl ce]. destruct Context0 as [EC CC].
    unfold solution_closure. simpl in *. split.
    + pose proof (PureSearchAnswerUniform.answer_environment_wf X ce bound level
        mid Smid FreshMid ScopedMid EC) as E.
      rewrite Nat.max_l in E by exact Bm. exact E.
    + pose proof (proj2 PureSearchAnswerUniform.solution_formulas_wf_both X cl
        bound level mid Smid FreshMid ScopedMid CC) as C.
      rewrite Nat.max_l in C by exact Bm. exact C.
  - split.
    + pose proof (PureSearchAnswerUniform.answer_environment_wf B env bound level
        mid Smid FreshMid ScopedMid Env0) as E.
      rewrite Nat.max_l in E by exact Bm. exact E.
    + pose proof (PureSearchAnswerUniform.answer_goal_wf B
        (RuleTranslation.translate_goal q) bound level mid Smid
        FreshMid ScopedMid Q0) as G.
      rewrite Nat.max_l in G by exact Bm. exact G.
Qed.

(** Точный список внешнего обобщения [derive_ctx] для конкретного ответа.
    Определение сохраняет порядок, [nodup], домен полного matcher и проектное
    вычитание захваченных имён. *)
Definition quantitative_actual_quantified {B} mid
    (Smid : store_normalizes (store mid)) (env : environment B)
    (ctx : RuleFormulas.context) (q a' : RuleFormulas.goal B)
    (d' : RuleFormulas.clause B) vs sigma : list variable :=
  let captured := RulePreparationDerive.list_minus
    (RulePreparationDerive.goal_free_norm (store mid) Smid env a' ++
     RulePreparationDerive.clause_free_norm (store mid) Smid env d') vs in
  let general := RulePreparationDerive.list_minus
    (RulePreparationDerive.list_minus
      (RulePreparationDerive.goal_free_norm (store mid) Smid env q)
      (RulePreparationDerive.context_free_support (store mid) Smid ctx)) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with None => true | Some _ => false end)
    vs in
  nodup variable_eq_dec (general ++ remain).


(** Количественный [QueryClosed] для фактического шага: список
    обобщения, остаточная подстановка, конечная база и локальный закон
    вычисляются из тех же данных [prepare], ответа запроса и [out], что и
    в [concrete_forward_uniform_complete].

    На каждом заданном корректном префиксе и любых бо́льших границе и уровне
    высота исходного вывода запроса [h] сохраняется. Согласование поддержки
    выводится выше из фактической трассы и расширения хранилища; здесь оно не
    является предпосылкой. Корректность префикса и допустимость выбранных
    свидетелей обязательны и не выводятся из одного scoped-решения. *)
Theorem quantitative_actual_query_closed_under_law :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out))
    bound nb lev h ws prefix,
  let quantified := quantitative_actual_quantified mid Smid env ctx q a' d'
    vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let rho := normal_substitution (store out) Sout in
  let residual := Actual.bounded_parallel_residual nb lev quantified ws out Sout in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := solution_context rho (RuleTranslationContext.translate_context ctx) in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= nb ->
  bound <= nb -> level <= lev ->
  Forall (runtime_term_wf nb lev) ws ->
  bounded_uniform h bound level
    (solution_context theta (RuleTranslationContext.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf nb lev (prefix ++ solution_closure rho law :: base) ->
  bounded_uniform h nb lev (prefix ++ solution_closure rho law :: base)
    Empty_set closed_environment
    (full_env_goal (solution_environment residual (solution_environment theta env))
      (solution_goal residual
        (solution_goal theta (RuleTranslation.translate_goal q)))).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound nb lev h ws prefix.
  cbn zeta.
  intros WF Prep Emits MidW OutW Ext Bs Bm Bo Bound Level WW Query FullW.
  set (quantified := quantitative_actual_quantified mid Smid env ctx q a' d'
    vs sigma) in *.
  set (theta := normal_substitution (store mid) Smid) in *.
  set (rho := normal_substitution (store out) Sout) in *.
  set (residual := Actual.bounded_parallel_residual nb lev quantified ws out Sout)
    in *.
  set (law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |}) in *.
  set (base := solution_context rho (RuleTranslationContext.translate_context ctx))
    in *.
  destruct (quantitative_actual_mid_sequent_wf B ctx env level q n a d k
    s mid Smid bound WF MidW Bs Bm) as [MidCW [MidEW MidGW]].
  assert (Rel : RuleDerivedGeneralization.supported_context_rel
    (solution_context residual
      (solution_context theta (RuleTranslationContext.translate_context ctx))) base).
  { unfold residual, quantified, quantitative_actual_quantified, theta, base, rho.
    eapply (quantitative_actual_supported_context B ctx env level q n a d k
      s Sin vs a' d' sigma prepared mid Smid out Sout nb lev ws);
      eauto; lia. }
  eapply (quantitative_parallel_query_closed_under_law h bound nb level lev
    (solution_context theta (RuleTranslationContext.translate_context ctx)) B
    (solution_environment theta env) (solution_goal theta (RuleTranslation.translate_goal q))
    quantified ws out Sout base prefix (solution_closure rho law));
    eauto.
Qed.


(** Две корректные секвенции в одном лексическом контексте с равными
    полностью закрытыми формулами имеют ограниченные выводы одинаковой
    высоты. Типы связанных имён и окружения могут различаться.

    Это количественный мост между закрытым запросом и посылкой закона:
    конкретное равенство закрытых образов для фактического matcher должно
    быть доказано отдельно и не предполагается следствием одного scoped
    решения. Аналогичная обратная часть переносит сфокусированное
    заключение при том же runtime-аргументе. *)
Theorem quantitative_full_env_common_image :
  (forall h n l D B C (e : environment B) (e' : environment C)
    (g : goal B) (g' : goal C),
    context_wf n l D -> environment_wf n l e -> goal_wf n l g ->
    environment_wf n l e' -> goal_wf n l g' ->
    full_env_goal e g = full_env_goal e' g' ->
    bounded_uniform h n l D B e g ->
    bounded_uniform h n l D C e' g') /\
  (forall h n l D B C (e : environment B) (e' : environment C)
    (d : clause B) (d' : clause C) p t,
    context_wf n l D -> environment_wf n l e -> clause_wf n l d ->
    environment_wf n l e' -> clause_wf n l d' ->
    full_env_clause e d = full_env_clause e' d' ->
    bounded_uniform_back h n l D B e d p t ->
    bounded_uniform_back h n l D C e' d' p t).
Proof.
  split.
  - intros h n l D B C e e' g g' CW EW GW EW' GW' Eq U.
    pose proof ((proj1 (proj1 quantitative_full_env_close
      h n l D B e g CW EW GW)) U) as Closed.
    rewrite Eq in Closed.
    exact ((proj2 (proj1 quantitative_full_env_close
      h n l D C e' g' CW EW' GW')) Closed).
  - intros h n l D B C e e' d d' p t CW EW DW EW' DW' Eq Back.
    pose proof ((proj1 (proj2 quantitative_full_env_close
      h n l D B e d p t CW EW DW)) Back) as Closed.
    rewrite Eq in Closed.
    exact ((proj2 (proj2 quantitative_full_env_close
      h n l D C e' d' p t CW EW' DW')) Closed).
Qed.


(** Равенство закрытых образов посылки и запроса для фактического ответа.
    Значения binders строятся из реально выделенного [vs], полного образа
    matcher, нормализации [mid] и одной последующей подстановки [tau].
    Подстановка [tau] здесь произвольна: утверждение чисто синтаксическое
    и не заявляет ограниченности её образов или существования Rule-ответа. *)
Lemma quantitative_actual_match_closed_premise :
  forall B (ctx : RuleFormulas.context) level s
    (Sin : store_normalizes (store s)) (env : environment B)
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid)) tau,
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  fresh_state s ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  let mu := Matching.match_image vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let values := fun i => subst_logical tau
    (subst_logical theta (subst_logical mu (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  full_env_goal
    (RuleDerivedTelescope.law_binders_environment n values
      (solution_environment tau (solution_environment theta
        (solution_environment mu env))))
    (solution_goal tau (solution_goal theta
      (solution_goal mu (RuleTranslation.translate_goal a)))) =
  solution_goal tau (solution_goal theta
    (RuleTranslation.translate_goal (RulePreparation.close_goal env q))).
Proof.
  intros B ctx level s Sin env q n a d vs a' d' sigma prepared mid Smid tau
    Prep Fresh Emits.
  cbn zeta.
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits)
    as [u [next [Reach Step]]].
  pose proof (RuleDerivedMatchingBridge.prepare_answer_match_translated
    B ctx level s Sin env q n a d vs a' d' sigma prepared u mid next Smid tau
    Prep Fresh Reach Step) as Match.
  destruct (Actual.prepare_opened_telescope_exact B level s Sin env q n a d
    vs a' d' sigma prepared Prep) as [Opened _].
  assert (Source :
    full_env_goal
      (RuleDerivedTelescope.law_binders_environment n
        (fun i => nth i (map (fun v => LVar v) vs) (Cst 0)) env)
      (RuleTranslation.translate_goal a) =
    RuleTranslation.translate_goal (RulePreparation.close_goal env a')).
  { unfold RulePreparation.close_goal.
    rewrite (proj1 RuleDerivedMatchingBridge.full_env_translate_formulas
      B a' Empty_set env).
    rewrite Opened. symmetry. apply RuleDerivedMatchingBridge.full_env_law_telescope. }
  transitivity
    (full_env_goal
      (solution_environment tau
        (solution_environment (normal_substitution (store mid) Smid)
          (solution_environment (Matching.match_image vs sigma)
            (RuleDerivedTelescope.law_binders_environment n
              (fun i => nth i (map (fun v => LVar v) vs) (Cst 0)) env))))
      (solution_goal tau
        (solution_goal (normal_substitution (store mid) Smid)
          (solution_goal (Matching.match_image vs sigma)
            (RuleTranslation.translate_goal a))))).
  - apply (proj1 full_env_formulas_pointwise). intros b. symmetry.
    apply RuleDerivedTelescope.law_binders_environment_solution3.
  - rewrite !((proj1 full_env_close_solution)), Source.
    rewrite <- (proj1 RuleReductionSyntacticMatchTransport.solution_goal_compose_both
      Empty_set (solution_goal (Matching.match_image vs sigma)
        (RuleTranslation.translate_goal (RulePreparation.close_goal env a')))
      tau (normal_substitution (store mid) Smid)) in Match.
    rewrite <- (proj1 RuleReductionSyntacticMatchTransport.solution_goal_compose_both
      Empty_set (RuleTranslation.translate_goal (RulePreparation.close_goal env q))
      tau (normal_substitution (store mid) Smid)) in Match.
    exact Match.
Qed.


(** Фактический полный matcher переносит ограниченный чистый вывод
    закрытого запроса в посылку закона с теми же реально выделенными
    именами и той же высотой. Корректность целевого окружения телескопа и
    образа посылки предъявляется явно: для конкретного параллельного
    свидетеля её ещё нужно вывести из свежести и корректности состояний.
    Никакого вывода продолжения, атомарного сервиса или продуктивности
    поиска в предпосылках нет. *)
Theorem quantitative_actual_match_premise_from_closed :
  forall B (ctx : RuleFormulas.context) level s
    (Sin : store_normalizes (store s)) (env : environment B)
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid)) tau
    h bound lev D,
  let mu := Matching.match_image vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let values := fun i => subst_logical tau
    (subst_logical theta (subst_logical mu (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  let law_env := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment tau (solution_environment theta
      (solution_environment mu env))) in
  let premise := solution_goal tau (solution_goal theta
    (solution_goal mu (RuleTranslation.translate_goal a))) in
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  fresh_state s ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  context_wf bound lev D ->
  environment_wf bound lev law_env -> goal_wf bound lev premise ->
  bounded_uniform h bound lev D Empty_set closed_environment
    (solution_goal tau (solution_goal theta
      (RuleTranslation.translate_goal (RulePreparation.close_goal env q)))) ->
  bounded_uniform h bound lev D (RuleFormulas.binders n B) law_env premise.
Proof.
  intros B ctx level s Sin env q n a d vs a' d' sigma prepared mid Smid tau
    h bound lev D.
  cbn zeta.
  intros Prep Fresh Emits CW EW GW Query.
  pose proof (quantitative_actual_match_closed_premise B ctx level s Sin env
    q n a d vs a' d' sigma prepared mid Smid tau Prep Fresh Emits) as Eq.
  cbn zeta in Eq.
  apply (proj2 (proj1 quantitative_full_env_close h bound lev D
    (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n
      (fun i => subst_logical tau
        (subst_logical (normal_substitution (store mid) Smid)
          (subst_logical (Matching.match_image vs sigma)
            (nth i (map (fun v => LVar v) vs) (Cst 0)))))
      (solution_environment tau
        (solution_environment (normal_substitution (store mid) Smid)
          (solution_environment (Matching.match_image vs sigma) env))))
    (solution_goal tau
      (solution_goal (normal_substitution (store mid) Smid)
        (solution_goal (Matching.match_image vs sigma)
          (RuleTranslation.translate_goal a))))
    CW EW GW)).
  now rewrite Eq.
Qed.


(** * Корректность инстанцированной посылки и окружения закона

    Здесь выделяются именно две WF-цели, необходимые для обратного переноса
    закрытого запроса. Список [xs] произволен: условия свежести обобщаемых
    имён нужны для согласования контекстов, но не для допустимости конечной
    параллельной подстановки на уже корректных термах. *)

(** При фактическом [prepare] и ответе запроса полное окружение телескопа
    закона и тройной образ посылки корректны на любой общей большей границе
    и уровне. Свежие имена matcher не меняют старые имена исходной посылки
    и окружения; выбранные значения телескопа проверяются по настоящим
    свидетельствам [runtime_term_wf].

    За пределами общей границы используется ограниченное продолжение
    параллельной подстановки. Следовательно, доказательство не предполагает
    ограниченности всех образов ни нормальной, ни произвольной scoped
    подстановки. *)
Theorem quantitative_actual_matched_law_wf :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) bound lev xs ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= bound ->
  level <= lev -> Forall (runtime_term_wf bound lev) ws ->
  let mu := Matching.match_image vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let rho := normal_substitution (store out) Sout in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let values := fun i => subst_logical parallel
    (subst_logical theta (subst_logical mu (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  let law_env := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel (solution_environment theta
      (solution_environment mu env))) in
  let premise := solution_goal parallel (solution_goal theta
    (solution_goal mu (RuleTranslation.translate_goal a))) in
  environment_wf bound lev law_env /\ goal_wf bound lev premise.
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound lev xs ws WF Prep Emits MidW OutW Bs Bm Bo Level WW.
  cbn zeta.
  set (mu := Matching.match_image vs sigma).
  set (theta := normal_substitution (store mid) Smid).
  set (rho := normal_substitution (store out) Sout).
  set (parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x).
  set (residual := Actual.bounded_parallel_residual bound lev xs ws out Sout).
  pose proof WF as WF0.
  destruct WF0 as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  assert (VsLen : length vs = n).
  { destruct (RulePreparation.prepare_spec B level s Sin env q n a d
      vs a' d' sigma prepared Prep) as [Len _]. exact Len. }
  assert (MatchBelow : same_below (next_id s) mu (fun x => LVar x)).
  { intros x Below. unfold mu.
    apply RuleReductionSyntacticMatching.match_image_outside.
    intro InVs.
    pose proof (RuleSearchFreshness.prepare_vs_above B level s Sin env q n a d
      vs a' d' sigma prepared Prep x InVs). lia. }
  assert (OriginalEnvironmentMatch : forall b, subst_logical mu (env b) = env b).
  { intro b. transitivity (subst_logical (fun x => LVar x) (env b)).
    - apply subst_logical_same_below with (n := next_id s).
      + exact (proj1 (EW b)).
      + exact MatchBelow.
    - apply subst_logical_identity. }
  assert (OriginalPremiseMatch :
    solution_goal mu (RuleTranslation.translate_goal a) =
      RuleTranslation.translate_goal a).
  { transitivity (solution_goal (fun x => LVar x) (RuleTranslation.translate_goal a)).
    - apply (proj1 solution_formulas_same_below _ _ (next_id s) level).
      + apply (proj2 (proj1 RuleTranslation.translate_wf _ _ _ _)). exact AW.
      + exact MatchBelow.
    - apply (proj1 PureSolution.solution_formula_identity). }
  assert (MidEnv : environment_wf bound lev (solution_environment theta env)).
  { destruct (quantitative_actual_mid_sequent_wf B ctx env level q n a d k
      s mid Smid bound WF MidW Bs Bm) as [_ [ME _]].
    intros b. eapply (runtime_wf_mono _ bound bound level lev);
      [lia|exact Level|apply ME]. }
  assert (ResidualW : substitution_wf bound lev residual).
  { unfold residual. eapply Actual.bounded_parallel_residual_wf; eauto. }
  assert (ParallelEnv : environment_wf bound lev
    (solution_environment parallel (solution_environment theta env))).
  { intros b. unfold solution_environment.
    unfold parallel, rho.
    rewrite <- (Actual.bounded_parallel_residual_instance out Sout bound lev
      xs ws (subst_logical theta (env b)) (MidEnv b)).
    exact (solution_environment_wf bound lev residual B
      (solution_environment theta env) MidEnv ResidualW b). }
  assert (MatchW : RuleSearchInvariantsSupport.match_store_wf bound lev sigma).
  { eapply Actual.actual_prepare_match_store_wf; eauto. }
  assert (ValuesW : forall i, i < n ->
    runtime_term_wf bound lev
      (subst_logical parallel
        (subst_logical theta (subst_logical mu
          (nth i (map (fun v => LVar v) vs) (Cst 0)))))).
  { intros i I.
    assert (Nth :
      nth i (map (fun v => @LVar Empty_set v) vs) (Cst 0) =
        LVar (nth i vs (0, 0))).
    { transitivity (nth i (map (fun v => @LVar Empty_set v) vs) (LVar (0, 0))).
      - apply nth_indep. rewrite length_map, VsLen. exact I.
      - apply map_nth. }
    rewrite Nth. simpl.
    unfold mu, Matching.match_image.
    destruct (in_dec variable_eq_dec (nth i vs (0, 0)) vs) as [InVs|NotVs].
    2: { exfalso. apply NotVs. apply nth_In. lia. }
    unfold parallel, rho, theta.
    eapply Actual.parallel_final_witness_instance_wf; eauto.
    eapply Actual.final_normal_instance_proof_term; eauto.
    destruct (StoreImpl.lookup (nth i vs (0, 0)) sigma) as [u|] eqn:Lookup.
    - eapply MatchW. exact Lookup.
    - eapply Actual.actual_prepare_answer_fresh_proof_term; eauto. }
  split.
  - apply RuleDerivedTelescope.law_binders_environment_wf.
    + intros b. unfold solution_environment.
      rewrite OriginalEnvironmentMatch. apply ParallelEnv.
    + exact ValuesW.
  - rewrite OriginalPremiseMatch.
    assert (MidPremise : goal_wf bound lev
      (solution_goal theta (RuleTranslation.translate_goal a))).
    { destruct MidW as [FreshMid [NormMid ScopedMid]].
      assert (A0 : goal_wf bound level (RuleTranslation.translate_goal a)).
      { apply (proj2 (proj1 RuleTranslation.translate_wf _ _ _ _)).
        eapply (proj1 RuleFormulas.formulas_wf_mono _ a (next_id s) bound
          level level); [exact Bs|lia|exact AW]. }
      pose proof (PureSearchAnswerUniform.answer_goal_wf
        (RuleFormulas.binders n B) (RuleTranslation.translate_goal a)
        bound level mid Smid FreshMid ScopedMid A0) as A.
      rewrite Nat.max_l in A by exact Bm.
      exact ((proj1 formulas_wf_mono) _ _ bound bound level lev
        (le_n bound) Level A). }
    assert (Eq :
      solution_goal parallel (solution_goal theta (RuleTranslation.translate_goal a)) =
      solution_goal residual (solution_goal theta (RuleTranslation.translate_goal a))).
    { unfold residual, parallel, rho. symmetry.
      apply (proj1 Actual.bounded_parallel_residual_formulas). exact MidPremise. }
    rewrite Eq. apply (proj1 solution_formulas_wf); assumption.
Qed.


(** Для настоящего [prepare] и ответа [mid] ограниченный вывод запроса
    переносится к посылке исходного закона в произвольном корректном
    лексическом префиксе без роста высоты.

    Это соединяет проверенные выше согласование контекстов, безопасное
    ограниченное продолжение подстановки, точное равенство полного matcher
    и WF телескопа. Существование ответа запроса и его исходный ограниченный
    чистый вывод остаются явными входами; атомарный перенос заключения и
    продуктивность продолжения не предполагаются. *)
Theorem quantitative_actual_query_to_law_premise :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out))
    bound nb lev h ws prefix,
  let quantified := quantitative_actual_quantified mid Smid env ctx q a' d'
    vs sigma in
  let mu := Matching.match_image vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let rho := normal_substitution (store out) Sout in
  let parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x else rho x in
  let values := fun i => subst_logical parallel
    (subst_logical theta (subst_logical mu (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  let law_env := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel (solution_environment theta
      (solution_environment mu env))) in
  let premise := solution_goal parallel (solution_goal theta
    (solution_goal mu (RuleTranslation.translate_goal a))) in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := solution_context rho (RuleTranslationContext.translate_context ctx) in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= nb ->
  bound <= nb -> level <= lev ->
  Forall (runtime_term_wf nb lev) ws ->
  bounded_uniform h bound level
    (solution_context theta (RuleTranslationContext.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf nb lev (prefix ++ solution_closure rho law :: base) ->
  bounded_uniform h nb lev (prefix ++ solution_closure rho law :: base)
    (RuleFormulas.binders n B) law_env premise.
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound nb lev h ws prefix.
  cbn zeta.
  intros WF Prep Emits MidW OutW Ext Bs Bm Bo Bound Level WW Query FullW.
  set (quantified := quantitative_actual_quantified mid Smid env ctx q a' d'
    vs sigma) in *.
  set (mu := Matching.match_image vs sigma) in *.
  set (theta := normal_substitution (store mid) Smid) in *.
  set (rho := normal_substitution (store out) Sout) in *.
  set (parallel := fun x => if in_dec variable_eq_dec x quantified
    then RuleDerivedWitnesses.quantified_witness_assignment quantified ws x else rho x)
    in *.
  set (residual := Actual.bounded_parallel_residual nb lev quantified ws out Sout)
    in *.
  set (values := fun i => subst_logical parallel
    (subst_logical theta (subst_logical mu (nth i (map (fun v => LVar v) vs) (Cst 0)))))
    in *.
  set (law_env := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel (solution_environment theta
      (solution_environment mu env)))) in *.
  set (premise := solution_goal parallel (solution_goal theta
    (solution_goal mu (RuleTranslation.translate_goal a)))) in *.
  set (law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |}) in *.
  set (base := solution_context rho (RuleTranslationContext.translate_context ctx))
    in *.
  assert (LawWF : environment_wf nb lev law_env /\ goal_wf nb lev premise).
  { unfold law_env, premise, values, mu, theta, parallel, rho.
    eapply quantitative_actual_matched_law_wf; eauto; lia. }
  pose proof (quantitative_actual_query_closed_under_law B ctx env level q n a d k
    s Sin vs a' d' sigma prepared mid Smid out Sout bound nb lev h ws prefix
    WF Prep Emits MidW OutW Ext Bs Bm Bo Bound Level WW Query FullW) as Closed.
  change (bounded_uniform h nb lev (prefix ++ solution_closure rho law :: base)
    Empty_set closed_environment
    (full_env_goal (solution_environment residual (solution_environment theta env))
      (solution_goal residual
        (solution_goal theta (RuleTranslation.translate_goal q))))) in Closed.
  rewrite !((proj1 full_env_close_solution)) in Closed.
  rewrite <- (proj1 RuleDerivedMatchingBridge.full_env_translate_formulas
    B q Empty_set env) in Closed.
  change (bounded_uniform h nb lev (prefix ++ solution_closure rho law :: base)
    Empty_set closed_environment
    (solution_goal residual
      (solution_goal theta
        (RuleTranslation.translate_goal (RulePreparation.close_goal env q)))))
    in Closed.
  destruct (quantitative_actual_mid_sequent_wf B ctx env level q n a d k
    s mid Smid bound WF MidW Bs Bm) as [_ [MidEnv MidGoal]].
  assert (MidClosedW : goal_wf nb lev
    (solution_goal theta
      (RuleTranslation.translate_goal (RulePreparation.close_goal env q)))).
  { unfold RulePreparation.close_goal.
    rewrite (proj1 RuleDerivedMatchingBridge.full_env_translate_formulas
      B q Empty_set env).
    rewrite <- (proj1 full_env_close_solution).
    apply (proj1 full_env_formulas_wf).
    - intros b. apply herbrand_runtime_formula_wf.
      eapply (runtime_wf_mono _ bound nb level lev); eauto.
    - eapply (proj1 formulas_wf_mono); eauto. }
  assert (ResidualEq :
    solution_goal residual
      (solution_goal theta
        (RuleTranslation.translate_goal (RulePreparation.close_goal env q))) =
    solution_goal parallel
      (solution_goal theta
        (RuleTranslation.translate_goal (RulePreparation.close_goal env q)))).
  { unfold residual, parallel, rho.
    apply (proj1 Actual.bounded_parallel_residual_formulas). exact MidClosedW. }
  rewrite ResidualEq in Closed.
  unfold law_env, premise, values, mu in *.
  eapply (quantitative_actual_match_premise_from_closed B ctx level s Sin env q n
    a d vs a' d' sigma prepared mid Smid parallel h nb lev
    (prefix ++ solution_closure rho law :: base)); eauto.
  - exact (proj1 (proj1 WF)).
  - exact (proj1 LawWF).
  - exact (proj2 LawWF).
Qed.


(** Имена фактического обобщения не встречаются в логической поддержке
    исходного заключения после нормализации ответа запроса. Для имён [vs]
    используется свежесть выделения и отсутствие в хранилище [mid]; для
    остальных — вычитание захваченной поддержки открытого заключения. *)
Lemma quantitative_actual_conclusion_support_fresh :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid)),
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  forall x,
    In x (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma) ->
    ~ In x (clause_logical_support
      (solution_clause (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_clause d))).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    WF Prep Emits x Q X.
  pose proof WF as WF0.
  destruct WF0 as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct (Actual.prepare_opened_telescope_exact B level s Sin env q n a d
    vs a' d' sigma prepared Prep) as [_ Opened].
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits)
    as [u [next [Reach Step]]].
  assert (VsAbove : forall v, In v vs -> next_id s <= fst v).
  { eapply RuleSearchFreshness.prepare_vs_above; eauto. }
  destruct (in_dec variable_eq_dec x vs) as [V|V].
  - assert (Absent : Store.store_absent vs (store mid)).
    { exact (RuleSearchFreshnessConnection.query_answer_store_absent
        B level s Sin env ctx q n a d k vs a' d' sigma prepared u mid next
        Prep (proj1 SW) QW EW CW Reach Step). }
    assert (DF : RuleSearchFreshness.clause_fresh vs d).
    { eapply (proj2 (RuleSearchFreshness.goal_fresh_wf vs)); eauto. }
    assert (EF : RuleSearchFreshness.env_fresh vs
      (RulePreparationDerive.env_binders n env)).
    { apply RuleDerivedGeneralization.fresh_environment_binders.
      eapply RuleSearchFreshness.env_fresh_of_wf; eauto. }
    pose proof (proj2 (RuleDerivedGeneralization.formula_free_norm_fresh vs)
      _ d DF (store mid) Smid (RulePreparationDerive.env_binders n env)
      EF Absent x V) as F.
    apply F.
    apply (proj2 (proj2 RuleDerivedGeneralization.formula_norm_support_bridge
      _ d (store mid) Smid (RulePreparationDerive.env_binders n env) x)).
    left. exact X.
  - assert (OpenSupport : In x
      (clause_logical_support
        (solution_clause (normal_substitution (store mid) Smid)
          (RuleTranslation.translate_clause d')))).
    { rewrite Opened.
      eapply (proj2 (Actual.telescope_solution_support n)); eauto. }
    assert (Free : In x
      (RulePreparationDerive.clause_free_norm (store mid) Smid env d')).
    { apply (proj2 (proj2 RuleDerivedGeneralization.formula_norm_support_bridge
        B d' (store mid) Smid env x)). left. exact OpenSupport. }
    unfold quantitative_actual_quantified in Q.
    apply nodup_In in Q. apply in_app_or in Q as [G|R].
    + apply RulePreparationDerive.list_minus_spec in G as [_ NotCaptured].
      apply NotCaptured. apply RulePreparationDerive.list_minus_spec.
      split; [|exact V]. apply in_or_app. right. exact Free.
    + pose proof (proj1 (RulePreparationDerive.derive_remain_spec vs sigma x R))
        as XV. contradiction.
Qed.


(** На исходном заключении буквальная параллельная подстановка после
    нормализации [mid] совпадает с нормализацией расширяющего хранилища
    [out]. Свидетели и их допустимость здесь не ограничиваются: выбранные
    имена отсутствуют в поддержке рассматриваемой формулы. *)
Lemma quantitative_actual_conclusion_parallel :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let rho := normal_substitution (store out) Sout in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  solution_clause parallel
    (solution_clause (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_clause d)) =
  solution_clause rho (RuleTranslation.translate_clause d).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout ws WF Prep Emits Ext.
  cbn zeta.
  transitivity (solution_clause (normal_substitution (store out) Sout)
    (solution_clause (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_clause d))).
  - apply (proj2 Actual.solution_formulas_support_agree).
    intros x X.
    destruct (in_dec variable_eq_dec x
      (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma))
      as [Q|Q]; [|reflexivity].
    exfalso.
    exact (quantitative_actual_conclusion_support_fresh B ctx env level q n
      a d k s Sin vs a' d' sigma prepared mid Smid WF Prep Emits x Q X).
  - rewrite (proj2
      RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
    apply (proj2 RuleDerivedTelescope.solution_formulas_pointwise).
    intros x. symmetry.
    exact (normal_instance (store mid) (LVar x)
      (normal_substitution (store mid) Smid x)
      (normal_substitution (store out) Sout)
      (normal_form_correct (store mid) Smid (LVar x))
      (store_model_restrict _ _ _ Ext
        (normal_substitution_is_model (store out) Sout))).
Qed.


(** Значения внешнего окружения совпадают на связанных именах, реально
    используемых открытыми посылкой или заключением. Вне этой поддержки
    поточечного равенства окружений не требуется. *)
Lemma quantitative_actual_opened_environment_agree :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let rho := normal_substitution (store out) Sout in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  forall b,
  In b (goal_binder_support (RuleTranslation.translate_goal a')) \/
  In b (clause_binder_support (RuleTranslation.translate_clause d')) ->
  subst_logical parallel
    (subst_logical (normal_substitution (store mid) Smid) (env b)) =
  subst_logical rho (env b).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout ws WF Prep Emits Ext.
  cbn zeta. intros b Support.
  destruct WF as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits)
    as [u [next [Reach Step]]].
  assert (Absent : Store.store_absent vs (store mid)).
  { exact (RuleSearchFreshnessConnection.query_answer_store_absent
      B level s Sin env ctx q n a d k vs a' d' sigma prepared u mid next
      Prep (proj1 SW) QW EW CW Reach Step). }
  assert (Above : forall v, In v vs -> next_id s <= fst v).
  { eapply RuleSearchFreshness.prepare_vs_above; eauto. }
  assert (EF : RuleSearchFreshness.env_fresh vs env).
  { eapply RuleSearchFreshness.env_fresh_of_wf; eauto. }
  assert (EnvFresh : forall x, In x vs ->
    ~ In x (term_logical_support
      (subst_logical (normal_substitution (store mid) Smid) (env b)))).
  { intros x V X.
    pose proof (RuleDerivedGeneralization.term_free_norm_fresh
      (store mid) Smid B (BVar b) env vs
      ltac:(unfold RuleSearchFreshness.term_fresh; simpl; tauto)
      EF Absent x V) as F.
    apply F.
    apply (proj2 (RuleDerivedGeneralization.term_norm_support_bridge
      (store mid) Smid B env (BVar b) x)).
    right. exists b. simpl. auto. }
  transitivity (subst_logical (normal_substitution (store out) Sout)
    (subst_logical (normal_substitution (store mid) Smid) (env b))).
  - apply instance_logical_support_agree. intros x X.
    destruct (in_dec variable_eq_dec x
      (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma))
      as [Q|Q]; [|reflexivity].
    exfalso.
    destruct (in_dec variable_eq_dec x vs) as [V|V].
    + exact (EnvFresh x V X).
    + assert (Free : In x
        (RulePreparationDerive.goal_free_norm (store mid) Smid env a' ++
         RulePreparationDerive.clause_free_norm (store mid) Smid env d')).
      { apply in_or_app. destruct Support as [A|D].
        - left. apply (proj2 (proj1
            RuleDerivedGeneralization.formula_norm_support_bridge B a'
              (store mid) Smid env x)).
          right. exists b. auto.
        - right. apply (proj2 (proj2
            RuleDerivedGeneralization.formula_norm_support_bridge B d'
              (store mid) Smid env x)).
          right. exists b. auto. }
      unfold quantitative_actual_quantified in Q.
      apply nodup_In in Q. apply in_app_or in Q as [G|R].
      * apply RulePreparationDerive.list_minus_spec in G as [_ NC].
        apply NC. apply RulePreparationDerive.list_minus_spec. auto.
      * pose proof (proj1
          (RulePreparationDerive.derive_remain_spec vs sigma x R)) as XV.
        contradiction.
  - rewrite subst_logical_compose.
    apply instance_logical_support_agree. intros x _.
    symmetry.
    exact (normal_instance (store mid) (LVar x)
      (normal_substitution (store mid) Smid x)
      (normal_substitution (store out) Sout)
      (normal_form_correct (store mid) Smid (LVar x))
      (store_model_restrict _ _ _ Ext
        (normal_substitution_is_model (store out) Sout))).
Qed.


(** Обратный подъём через раскрытый телескоп сохраняет высоту обратной
    цепочки. Равенство закрытых образов используется вместо равенства
    функций окружения; допустимость свидетелей проверяется поиндексно. *)
Lemma quantitative_telescope_back_reverse :
  forall n B (d : clause (RuleFormulas.binders n B)) bound level D
    (e : environment B) f p t h,
  context_wf bound level D ->
  environment_wf bound level e ->
  clause_wf bound level d ->
  (forall i, i < n -> runtime_term_wf bound level (f i)) ->
  bounded_uniform_back h bound level D B e
    (RuleDerivedTelescope.pure_telescope_open_clause n f d) p t ->
  bounded_uniform_back h bound level D (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n f e) d p t.
Proof.
  induction n as [|n IH]; intros B d bound level D e f p t h CW EW DW FW Back.
  - exact Back.
  - cbn [RuleDerivedTelescope.pure_telescope_open_clause] in Back.
    assert (FW0 : runtime_term_wf bound level (f 0)) by (apply FW; lia).
    assert (FT : forall i, i < n -> runtime_term_wf bound level (f (S i))).
    { intros i I. apply FW. lia. }
    assert (TailW : environment_wf bound level
      (RuleDerivedTelescope.law_binders_environment n (fun i => f (S i)) e)).
    { apply RuleDerivedTelescope.law_binders_environment_wf; assumption. }
    assert (OpenedW : clause_wf bound level
      (RuleDerivedOpening.pure_open_clause (fun x => x) (f 0) d)).
    { apply (proj2 RuleDerivedOpening.pure_open_wf); assumption. }
    pose proof (IH B _ bound level D e (fun i => f (S i)) p t h
      CW EW OpenedW FT Back) as Opened.
    cbn [RuleDerivedTelescope.law_binders_environment].
    eapply (proj2 quantitative_full_env_common_image); [exact CW|exact TailW|
      exact OpenedW| |exact DW| |exact Opened].
    + intros [b|]; simpl; [apply TailW|exact FW0].
    + apply (proj2 full_env_open_formulas).
      intros [b|]; simpl; [reflexivity|].
      symmetry. apply Terms.lift_runtime_runtime.
Qed.


(** Обратная цепочка раскрытого заключения и вывод посылки восстанавливают
    обратную цепочку исходного закона. Величина добавки [hq + 1 + n] не
    зависит от высоты [hb] входной цепочки; допустимость выбранных значений
    и корректность текущего лексического контекста проверяются явно. *)
Theorem quantitative_opened_conclusion_to_law :
  forall n B (a : goal (RuleFormulas.binders n B))
    (d : clause (RuleFormulas.binders n B)) bound level D
    (e : environment B) f p t hb hq,
  context_wf bound level D -> environment_wf bound level e ->
  goal_wf bound level a -> clause_wf bound level d ->
  (forall i, i < n -> runtime_term_wf bound level (f i)) ->
  bounded_uniform hq bound level D (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n f e) a ->
  bounded_uniform_back hb bound level D B e
    (RuleDerivedTelescope.pure_telescope_open_clause n f d) p t ->
  bounded_uniform_back (hb + hq + 1 + n) bound level D B e
    (RuleTranslation.law n a d) p t.
Proof.
  intros n B a d bound level D e f p t hb hq CW EW AW DW FW Premise Back.
  eapply quantitative_back_law; eauto.
  - apply RuleDerivedTelescope.law_binders_environment_wf; assumption.
  - eapply quantitative_telescope_back_reverse; eauto.
Qed.


(** Точное совпадение раскрытого заключения фактической производной с
    телескопом исходного закона. Порядок значений задаётся выделенным [vs],
    полным образом matcher и последовательной нормализацией [mid] и
    параллельной подстановкой. Никакая ограниченность произвольных образов
    последней подстановки здесь не используется. *)
Theorem quantitative_actual_opened_conclusion_image :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let rho := normal_substitution (store out) Sout in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let mu := Matching.match_image vs sigma in
  let values := fun i => subst_logical parallel
    (subst_logical (normal_substitution (store mid) Smid)
      (subst_logical mu (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  solution_clause parallel
    (RuleTranslation.translate_clause
      (RulePreparation.norm_clause (store mid) Smid
        (RulePreparationDerive.sigma_subst_clause
          (fun x => match StoreImpl.lookup x sigma with
                    | Some u => u | None => LVar x end) d'))) =
  RuleDerivedTelescope.pure_telescope_open_clause n values
    (solution_clause rho (RuleTranslation.translate_clause d)).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout ws WF Prep Emits Ext.
  cbn zeta.
  assert (Len : length vs = n).
  { destruct (RulePreparation.prepare_spec B level s Sin env q n a d
      vs a' d' sigma prepared Prep) as [L _]. exact L. }
  destruct (Actual.prepare_opened_telescope_exact B level s Sin env q n a d
    vs a' d' sigma prepared Prep) as [_ Opened].
  assert (SigmaEq : forall x,
    (match StoreImpl.lookup x sigma with Some u => u | None => LVar x end) =
    Matching.match_image vs sigma x).
  { intro x. unfold Matching.match_image.
    destruct (in_dec variable_eq_dec x vs) as [I|I]; [reflexivity|].
    destruct (StoreImpl.lookup x sigma) as [u|] eqn:L; [|reflexivity].
    exfalso. apply I. eapply RuleSearchFreshness.prepare_sigma_domain; eauto. }
  rewrite RuleReductionSyntacticBridge.bridge_translate_norm_clause.
  rewrite (proj2 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
  rewrite (proj2 RuleDerivedTelescope.solution_formulas_pointwise _ _ _ _ SigmaEq).
  rewrite Opened.
  rewrite <- (@RuleDerivedTelescope.pure_telescope_open_translate n B d (Cst 0)
    (map (fun v => LVar v) vs) ltac:(rewrite length_map, Len; lia)).
  rewrite RuleDerivedTelescope.pure_telescope_solution_three.
  assert (MatchBelow : same_below (next_id s)
    (Matching.match_image vs sigma) (fun x => LVar x)).
  { intros x Below. apply RuleReductionSyntacticMatching.match_image_outside.
    intro InVs.
    pose proof (RuleSearchFreshness.prepare_vs_above B level s Sin env q n a d
      vs a' d' sigma prepared Prep x InVs). lia. }
  assert (MatchD : solution_clause (Matching.match_image vs sigma)
    (RuleTranslation.translate_clause d) = RuleTranslation.translate_clause d).
  { transitivity (solution_clause (fun x => LVar x)
      (RuleTranslation.translate_clause d)).
    - apply (proj2 solution_formulas_same_below _ _ (next_id s) level).
      + apply (proj2 (proj2 RuleTranslation.translate_wf _ _ _ _)).
        exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 WF)))))).
      + exact MatchBelow.
    - apply (proj2 PureSolution.solution_formula_identity). }
  rewrite MatchD.
  rewrite <- Opened.
  rewrite (quantitative_actual_conclusion_parallel B ctx env level q n a d k
    s Sin vs a' d' sigma prepared mid Smid out Sout ws WF Prep Emits Ext).
  reflexivity.
Qed.


(** Из ограниченной обратной цепочки фактической закрытой производной
    извлекаются допустимые свидетели и цепочка открытого заключения закона.
    Кванторные шаги уже входят во входную высоту:
    [h = length xs + remaining]. Корректность текущего контекста, окружения
    и закрытой формулы предъявляется на той же границе, что и цепочка. *)
Theorem quantitative_actual_extract_opened_conclusion :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out))
    bound lev D p t h,
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let rho := normal_substitution (store out) Sout in
  let body := RulePreparation.norm_clause (store mid) Smid
    (RulePreparationDerive.sigma_subst_clause
      (fun x => match StoreImpl.lookup x sigma with
                | Some u => u | None => LVar x end) d') in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
  context_wf bound lev D -> environment_wf bound lev (solution_environment rho env) ->
  clause_wf bound lev
    (solution_clause rho
      (RuleTranslation.translate_clause (RulePreparationDerive.close_many xs body))) ->
  bounded_uniform_back h bound lev D B (solution_environment rho env)
    (solution_clause rho
      (RuleTranslation.translate_clause (RulePreparationDerive.close_many xs body))) p t ->
  exists ws remaining,
    length ws = length xs /\ Forall (runtime_term_wf bound lev) ws /\
    h = length xs + remaining /\
    let parallel := fun x => if in_dec variable_eq_dec x xs
      then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
    let values := fun i => subst_logical parallel
      (subst_logical (normal_substitution (store mid) Smid)
        (subst_logical (Matching.match_image vs sigma)
          (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
    bounded_uniform_back remaining bound lev D B (solution_environment rho env)
      (RuleDerivedTelescope.pure_telescope_open_clause n values
        (solution_clause rho (RuleTranslation.translate_clause d))) p t.
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound lev D p t h.
  cbn zeta.
  intros WF Prep Emits Ext CW EW DW Back.
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
    in *.
  set (rho := normal_substitution (store out) Sout) in *.
  set (body := RulePreparation.norm_clause (store mid) Smid
    (RulePreparationDerive.sigma_subst_clause
      (fun x => match StoreImpl.lookup x sigma with
                | Some u => u | None => LVar x end) d')) in *.
  destruct (quantitative_close_many_back_parallel xs h bound lev D B
    (solution_environment rho env) body rho p t
    ltac:(unfold xs, quantitative_actual_quantified; apply NoDup_nodup)
    CW EW DW Back) as [ws [remaining [Len [WW [Height Opened]]]]].
  exists ws, remaining. repeat split; try assumption.
  cbn zeta.
  unfold body, xs, rho in Opened.
  rewrite (quantitative_actual_opened_conclusion_image B ctx env level q n a d k
    s Sin vs a' d' sigma prepared mid Smid out Sout ws WF Prep Emits Ext)
    in Opened.
  exact Opened.
Qed.


(** Свежесть имён фактического обобщения относительно исходной посылки:
    как и для заключения, используются свежесть выделенного телескопа и
    вычитание захваченной поддержки раскрытой формулы. *)
Lemma quantitative_actual_premise_support_fresh :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid)),
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  forall x,
    In x (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma) ->
    ~ In x (goal_logical_support
      (solution_goal (normal_substitution (store mid) Smid)
        (RuleTranslation.translate_goal a))).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    WF Prep Emits x Q X.
  destruct WF as [SW [CW [EW GW]]]. simpl in GW.
  destruct GW as [QW [AW [DW KW]]].
  destruct (Actual.prepare_opened_telescope_exact B level s Sin env q n a d
    vs a' d' sigma prepared Prep) as [Opened _].
  destruct (RuleReductionSyntacticTrace.emits_reaches _ _ Emits)
    as [u [next [Reach Step]]].
  assert (VsAbove : forall v, In v vs -> next_id s <= fst v).
  { eapply RuleSearchFreshness.prepare_vs_above; eauto. }
  destruct (in_dec variable_eq_dec x vs) as [V|V].
  - assert (Absent : Store.store_absent vs (store mid)).
    { exact (RuleSearchFreshnessConnection.query_answer_store_absent
        B level s Sin env ctx q n a d k vs a' d' sigma prepared u mid next
        Prep (proj1 SW) QW EW CW Reach Step). }
    assert (GF : RuleSearchFreshness.goal_fresh vs a).
    { eapply (proj1 (RuleSearchFreshness.goal_fresh_wf vs)); eauto. }
    assert (EF : RuleSearchFreshness.env_fresh vs
      (RulePreparationDerive.env_binders n env)).
    { apply RuleDerivedGeneralization.fresh_environment_binders.
      eapply RuleSearchFreshness.env_fresh_of_wf; eauto. }
    pose proof (proj1 (RuleDerivedGeneralization.formula_free_norm_fresh vs)
      _ a GF (store mid) Smid (RulePreparationDerive.env_binders n env)
      EF Absent x V) as F.
    apply F.
    apply (proj2 (proj1 RuleDerivedGeneralization.formula_norm_support_bridge
      _ a (store mid) Smid (RulePreparationDerive.env_binders n env) x)).
    left. exact X.
  - assert (OpenSupport : In x
      (goal_logical_support
        (solution_goal (normal_substitution (store mid) Smid)
          (RuleTranslation.translate_goal a')))).
    { rewrite Opened.
      eapply (proj1 (Actual.telescope_solution_support n)); eauto. }
    assert (Free : In x
      (RulePreparationDerive.goal_free_norm (store mid) Smid env a')).
    { apply (proj2 (proj1 RuleDerivedGeneralization.formula_norm_support_bridge
        B a' (store mid) Smid env x)). left. exact OpenSupport. }
    unfold quantitative_actual_quantified in Q.
    apply nodup_In in Q. apply in_app_or in Q as [G|R].
    + apply RulePreparationDerive.list_minus_spec in G as [_ NotCaptured].
      apply NotCaptured. apply RulePreparationDerive.list_minus_spec.
      split; [|exact V]. apply in_or_app. left. exact Free.
    + pose proof (proj1 (RulePreparationDerive.derive_remain_spec vs sigma x R))
        as XV. contradiction.
Qed.


(** Параллельный образ исходной посылки совпадает с её нормализацией
    на конечном расширяющем хранилище. Равенство получено на поддержке,
    без предположений о значениях свидетелей вне неё. *)
Lemma quantitative_actual_premise_parallel :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) ws,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let rho := normal_substitution (store out) Sout in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  solution_goal parallel
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal a)) =
  solution_goal rho (RuleTranslation.translate_goal a).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout ws WF Prep Emits Ext.
  cbn zeta.
  transitivity (solution_goal (normal_substitution (store out) Sout)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal a))).
  - apply (proj1 Actual.solution_formulas_support_agree).
    intros x X.
    destruct (in_dec variable_eq_dec x
      (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma))
      as [Q|Q]; [|reflexivity].
    exfalso.
    exact (quantitative_actual_premise_support_fresh B ctx env level q n
      a d k s Sin vs a' d' sigma prepared mid Smid WF Prep Emits x Q X).
  - rewrite (proj1
      RuleReductionSyntacticMatchTransport.solution_goal_compose_both).
    apply (proj1 RuleDerivedTelescope.solution_formulas_pointwise).
    intros x. symmetry.
    exact (normal_instance (store mid) (LVar x)
      (normal_substitution (store mid) Smid x)
      (normal_substitution (store out) Sout)
      (normal_form_correct (store mid) Smid (LVar x))
      (store_model_restrict _ _ _ Ext
        (normal_substitution_is_model (store out) Sout))).
Qed.


(** Окружения телескопа с одинаковыми внутренними свидетелями совпадают на
    поддержке нормализованных посылки и заключения закона. Внешние имена
    переводятся в поддержку фактически раскрытых [a'] и [d']; равенства
    окружений вне поддержки не требуется. *)
Theorem quantitative_actual_law_environment_support :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) ws values,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let rho := normal_substitution (store out) Sout in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let src := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel
      (solution_environment (normal_substitution (store mid) Smid) env)) in
  let dst := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment rho env) in
  (forall b, In b (goal_binder_support
      (solution_goal rho (RuleTranslation.translate_goal a))) -> src b = dst b) /\
  (forall b, In b (clause_binder_support
      (solution_clause rho (RuleTranslation.translate_clause d))) -> src b = dst b).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout ws values WF Prep Emits Ext.
  cbn zeta.
  destruct (Actual.prepare_opened_telescope_exact B level s Sin env q n a d
    vs a' d' sigma prepared Prep) as [OpenA OpenD].
  pose proof (quantitative_actual_opened_environment_agree B ctx env level q n
    a d k s Sin vs a' d' sigma prepared mid Smid out Sout ws
    WF Prep Emits Ext) as Agree.
  cbn zeta in Agree.
  split; intros b Support.
  - rewrite (proj1 RuleDerivedGeneralization.solution_formulas_binder_support)
      in Support.
    apply RuleDerivedTelescope.law_binders_environment_external_agree.
    intros x E. subst b. unfold solution_environment.
    apply Agree. left. rewrite OpenA.
    eapply (proj1 (Actual.telescope_binder_support n)); eauto.
  - rewrite (proj2 RuleDerivedGeneralization.solution_formulas_binder_support)
      in Support.
    apply RuleDerivedTelescope.law_binders_environment_external_agree.
    intros x E. subst b. unfold solution_environment.
    apply Agree. right. rewrite OpenD.
    eapply (proj2 (Actual.telescope_binder_support n)); eauto.
Qed.


(** Корректность полного окружения телескопа отражает корректность
    исходного окружения и каждого действительно используемого значения. *)
Lemma quantitative_law_environment_wf_inverse :
  forall n B (e : environment B) f bound level,
  environment_wf bound level
    (RuleDerivedTelescope.law_binders_environment n f e) ->
  environment_wf bound level e /\
  (forall i, i < n -> runtime_term_wf bound level (f i)).
Proof.
  induction n as [|n IH]; intros B e f bound level W.
  - split; [exact W|]. intros i I. lia.
  - assert (Tail : environment_wf bound level
      (RuleDerivedTelescope.law_binders_environment n (fun i => f (S i)) e)).
    { intro b. exact (W (Some b)). }
    destruct (IH B e (fun i => f (S i)) bound level Tail) as [EW FW].
    split; [exact EW|].
    intros [|i] I.
    + exact (W None).
    + apply FW. lia.
Qed.


(** Вывод фактического запроса даёт посылку непосредственно в окружении
    исходного закона. Совпадение окружений используется только на поддержке;
    высота [h] сохраняется для любого корректного лексического префикса. *)
Theorem quantitative_actual_query_to_solved_law_premise :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out))
    bound nb lev h ws prefix,
  let xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma in
  let mu := Matching.match_image vs sigma in
  let theta := normal_substitution (store mid) Smid in
  let rho := normal_substitution (store out) Sout in
  let parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x in
  let values := fun i => subst_logical parallel
    (subst_logical theta (subst_logical mu (nth i (map (fun v => LVar v) vs) (Cst 0)))) in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := solution_context rho (RuleTranslationContext.translate_context ctx) in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= nb ->
  bound <= nb -> level <= lev ->
  Forall (runtime_term_wf nb lev) ws ->
  bounded_uniform h bound level
    (solution_context theta (RuleTranslationContext.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf nb lev (prefix ++ solution_closure rho law :: base) ->
  bounded_uniform h nb lev (prefix ++ solution_closure rho law :: base)
    (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n values
      (solution_environment rho env))
    (solution_goal rho (RuleTranslation.translate_goal a)).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound nb lev h ws prefix.
  cbn zeta.
  intros WF Prep Emits MidW OutW Ext Bs Bm Bo Bound Level WW Query FullW.
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma).
  set (mu := Matching.match_image vs sigma).
  set (theta := normal_substitution (store mid) Smid).
  set (rho := normal_substitution (store out) Sout).
  set (parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x).
  set (values := fun i => subst_logical parallel
    (subst_logical theta (subst_logical mu (nth i (map (fun v => LVar v) vs) (Cst 0))))).
  set (law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |}).
  set (base := solution_context rho (RuleTranslationContext.translate_context ctx)).
  set (D := prefix ++ solution_closure rho law :: base).
  set (src := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel
      (solution_environment theta (solution_environment mu env)))).
  set (mid_env := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment parallel (solution_environment theta env))).
  set (dst := RuleDerivedTelescope.law_binders_environment n values
    (solution_environment rho env)).
  assert (MatchBelow : same_below (next_id s) mu (fun x => LVar x)).
  { intros x Below. unfold mu.
    apply RuleReductionSyntacticMatching.match_image_outside.
    intro V. pose proof (RuleSearchFreshness.prepare_vs_above B level s Sin
      env q n a d vs a' d' sigma prepared Prep x V). lia. }
  assert (MatchEnv : forall b, subst_logical mu (env b) = env b).
  { intro b. transitivity (subst_logical (fun x => LVar x) (env b)).
    - apply subst_logical_same_below with (n := next_id s).
      + exact (proj1 (proj1 (proj2 (proj2 WF)) b)).
      + exact MatchBelow.
    - apply subst_logical_identity. }
  assert (MatchA : solution_goal mu (RuleTranslation.translate_goal a) =
    RuleTranslation.translate_goal a).
  { transitivity (solution_goal (fun x => LVar x)
      (RuleTranslation.translate_goal a)).
    - apply (proj1 solution_formulas_same_below _ _ (next_id s) level).
      + apply (proj2 (proj1 RuleTranslation.translate_wf _ _ _ _)).
        exact (proj1 (proj2 (proj2 (proj2 (proj2 WF))))).
      + exact MatchBelow.
    - apply (proj1 PureSolution.solution_formula_identity). }
  assert (EnvEq : forall b, src b = mid_env b).
  { intro b. unfold src, mid_env.
    apply RuleDerivedTelescope.law_binders_environment_base_agree.
    intro z. unfold solution_environment. now rewrite MatchEnv. }
  pose proof (quantitative_actual_query_to_law_premise B ctx env level q n a d k
    s Sin vs a' d' sigma prepared mid Smid out Sout bound nb lev h ws prefix
    WF Prep Emits MidW OutW Ext Bs Bm Bo Bound Level WW Query FullW) as U.
  change (bounded_uniform h nb lev D (RuleFormulas.binders n B) src
    (solution_goal parallel (solution_goal theta
      (solution_goal mu (RuleTranslation.translate_goal a))))) in U.
  rewrite MatchA in U.
  assert (PEq : solution_goal parallel
    (solution_goal theta (RuleTranslation.translate_goal a)) =
    solution_goal rho (RuleTranslation.translate_goal a)).
  { unfold parallel, xs, rho, theta.
    exact (quantitative_actual_premise_parallel B ctx env level q n a d k s Sin
      vs a' d' sigma prepared mid Smid out Sout ws WF Prep Emits Ext). }
  rewrite PEq in U.
  assert (SW : environment_wf nb lev src).
  { unfold src, values, parallel, xs, rho, theta, mu.
    exact (proj1 (quantitative_actual_matched_law_wf B ctx env level q n a d k
      s Sin vs a' d' sigma prepared mid Smid out Sout nb lev
      (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma) ws
      WF Prep Emits MidW OutW ltac:(lia) ltac:(lia) Bo Level WW)). }
  assert (ValuesW : forall i, i < n -> runtime_term_wf nb lev (values i)).
  { exact (proj2 (quantitative_law_environment_wf_inverse n _ _ _ _ _ SW)). }
  assert (LawW : closure_wf nb lev (solution_closure rho law)).
  { apply Forall_forall with (x := solution_closure rho law) in FullW.
    - exact FullW.
    - apply in_or_app. right. now left. }
  destruct LawW as [SolvedEnv LawClause].
  change (clause_wf nb lev
    (solution_clause rho
      (RuleTranslation.law n (RuleTranslation.translate_goal a)
        (RuleTranslation.translate_clause d)))) in LawClause.
  rewrite RuleReductionSyntacticBridge.bridge_solution_law in LawClause.
  apply RuleTranslation.law_wf in LawClause as [AW DW].
  assert (DstW : environment_wf nb lev dst).
  { unfold dst. apply RuleDerivedTelescope.law_binders_environment_wf;
      assumption. }
  eapply (proj1 quantitative_supported_transport_mutual);
    [exact U|exact FullW|exact SW|exact AW| |exact FullW|exact DstW|].
  - split; intros c I; exists c; split; try exact I;
      destruct c as [X cl ce]; constructor; reflexivity.
  - intros b Support. rewrite EnvEq.
    unfold mid_env, dst, values, parallel, xs, rho, theta, mu.
    exact (proj1 (quantitative_actual_law_environment_support B ctx env level q
      n a d k s Sin vs a' d' sigma prepared mid Smid out Sout ws
      (fun i => subst_logical
        (fun x => if in_dec variable_eq_dec x
          (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
          then RuleDerivedWitnesses.quantified_witness_assignment
            (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma) ws x
          else normal_substitution (store out) Sout x)
        (subst_logical (normal_substitution (store mid) Smid)
          (subst_logical (Matching.match_image vs sigma)
            (nth i (map (fun v => LVar v) vs) (Cst 0)))))
      WF Prep Emits Ext) b Support).
Qed.


(** Локальная атомарная реализация фактической производной на заданном
    корректном префиксе. Корректность решённой производной формулы указана
    явно: её отдельный вывод из исходной подготовки здесь не скрывается.
    Добавка к высоте входной цепочки равна [hq + 2 + n] и не зависит от
    её высоты [hb]. *)
Theorem quantitative_actual_atomic_step_with_derived_wf :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out))
    bound nb lev hq hb prefix C (e : environment C) p target,
  let theta := normal_substitution (store mid) Smid in
  let rho := normal_substitution (store out) Sout in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := solution_context rho (RuleTranslationContext.translate_context ctx) in
  let derived := RulePreparationDerive.derive_ctx mid Smid env q a' d'
    vs sigma ctx in
  let D := prefix ++ solution_closure rho law :: base in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= nb ->
  bound <= nb -> level <= lev ->
  bounded_uniform hq bound level
    (solution_context theta (RuleTranslationContext.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf nb lev D ->
  clause_wf nb lev (solution_clause rho
    (RuleTranslation.translate_clause derived)) ->
  bounded_uniform_back hb nb lev D B (solution_environment rho env)
    (solution_clause rho (RuleTranslation.translate_clause derived))
    p (apply_bound_env e target) ->
  bounded_uniform (hb + hq + 2 + n) nb lev D C e (GAtom p target).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound nb lev hq hb prefix C e p target.
  cbn zeta.
  intros WF Prep Emits MidW OutW Ext Bs Bm Bo Bound Level Query FullW
    DerivedW Back.
  set (rho := normal_substitution (store out) Sout) in *.
  set (law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |}) in *.
  set (base := solution_context rho (RuleTranslationContext.translate_context ctx))
    in *.
  set (D := prefix ++ solution_closure rho law :: base) in *.
  assert (LawW : closure_wf nb lev (solution_closure rho law)).
  { apply Forall_forall with (x := solution_closure rho law) in FullW.
    - exact FullW.
    - unfold D. apply in_or_app. right. now left. }
  destruct LawW as [SolvedEnv LawClause].
  change (environment_wf nb lev (solution_environment rho env)) in SolvedEnv.
  change (clause_wf nb lev
    (solution_clause rho
      (RuleTranslation.law n (RuleTranslation.translate_goal a)
        (RuleTranslation.translate_clause d)))) in LawClause.
  rewrite RuleReductionSyntacticBridge.bridge_solution_law in LawClause.
  apply RuleTranslation.law_wf in LawClause as [AW DW].
  change (clause_wf nb lev
    (solution_clause rho
      (RuleTranslation.translate_clause
        (RulePreparationDerive.close_many
          (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
          (RulePreparation.norm_clause (store mid) Smid
            (RulePreparationDerive.sigma_subst_clause
              (fun x => match StoreImpl.lookup x sigma with
                        | Some u => u | None => LVar x end) d')))))) in DerivedW.
  change (bounded_uniform_back hb nb lev D B (solution_environment rho env)
    (solution_clause rho
      (RuleTranslation.translate_clause
        (RulePreparationDerive.close_many
          (quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
          (RulePreparation.norm_clause (store mid) Smid
            (RulePreparationDerive.sigma_subst_clause
              (fun x => match StoreImpl.lookup x sigma with
                        | Some u => u | None => LVar x end) d')))))
    p (apply_bound_env e target)) in Back.
  destruct (quantitative_actual_extract_opened_conclusion B ctx env level q n
    a d k s Sin vs a' d' sigma prepared mid Smid out Sout nb lev D p
    (apply_bound_env e target) hb WF Prep Emits Ext FullW SolvedEnv DerivedW Back)
    as [ws [remaining [Len [WW [Height Opened]]]]].
  set (xs := quantitative_actual_quantified mid Smid env ctx q a' d' vs sigma)
    in *.
  set (theta := normal_substitution (store mid) Smid) in *.
  set (mu := Matching.match_image vs sigma) in *.
  set (parallel := fun x => if in_dec variable_eq_dec x xs
    then RuleDerivedWitnesses.quantified_witness_assignment xs ws x else rho x)
    in *.
  set (values := fun i => subst_logical parallel
    (subst_logical theta (subst_logical mu (nth i (map (fun v => LVar v) vs) (Cst 0)))))
    in *.
  assert (ValuesW : forall i, i < n -> runtime_term_wf nb lev (values i)).
  { pose proof (quantitative_actual_matched_law_wf B ctx env level q n a d k
      s Sin vs a' d' sigma prepared mid Smid out Sout nb lev xs ws WF Prep Emits
      MidW OutW ltac:(lia) ltac:(lia) Bo Level WW) as [EW _].
    exact (proj2 (quantitative_law_environment_wf_inverse n _ _ _ _ _ EW)). }
  pose proof (quantitative_actual_query_to_solved_law_premise B ctx env level q
    n a d k s Sin vs a' d' sigma prepared mid Smid out Sout bound nb lev hq
    ws prefix WF Prep Emits MidW OutW Ext Bs Bm Bo Bound Level WW Query FullW)
    as Premise.
  change (bounded_uniform hq nb lev D (RuleFormulas.binders n B)
    (RuleDerivedTelescope.law_binders_environment n values
      (solution_environment rho env))
    (solution_goal rho (RuleTranslation.translate_goal a))) in Premise.
  pose proof (quantitative_opened_conclusion_to_law n B
    (solution_goal rho (RuleTranslation.translate_goal a))
    (solution_clause rho (RuleTranslation.translate_clause d))
    nb lev D (solution_environment rho env) values p (apply_bound_env e target)
    remaining hq FullW SolvedEnv AW DW ValuesW Premise Opened) as LawBack.
  rewrite <- RuleReductionSyntacticBridge.bridge_solution_law in LawBack.
  eapply (proj1 bounded_uniform_height_mono)
    with (h := S (remaining + hq + 1 + n)).
  - eapply BU_atom with (c := solution_closure rho law).
    + unfold D. apply in_or_app. right. now left.
    + exact LawBack.
  - lia.
Qed.


(** Корректность фактической производной после нормализации конечного
    состояния. Граница покрывает счётчики исходного, промежуточного и
    конечного состояний; произвольное scoped-решение не ограничивается. *)
Lemma quantitative_actual_solved_derived_wf :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) nb lev,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  next_id s <= nb -> next_id mid <= nb -> next_id out <= nb ->
  level <= lev ->
  clause_wf nb lev
    (solution_clause (normal_substitution (store out) Sout)
      (RuleTranslation.translate_clause
        (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx))).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout nb lev WF Prep Emits MidW OutW Bs Bm Bo Level.
  assert (NBound : next_id s + n <= nb).
  { destruct n as [|n]; [lia|].
    assert (Len : length vs = S n).
    { destruct (RulePreparation.prepare_spec B level s Sin env q (S n) a d
        vs a' d' sigma prepared Prep) as [L _]. exact L. }
    assert (V : In (nth n vs (0, 0)) vs) by (apply nth_In; lia).
    pose proof (Actual.actual_prepare_answer_fresh_proof_term B ctx env level q
      (S n) a d k s Sin vs a' d' sigma prepared mid nb lev
      WF Prep Emits Bm Level _ V) as T.
    pose proof (RuleSearchFreshness.prepare_vs_eq B level s Sin env q
      (S n) a d vs a' d' sigma prepared Prep) as Vs.
    pose proof (RulePreparation.allocate_fresh_nth level (S n) s n
      ltac:(lia)) as Nth.
    rewrite Vs, Nth in T.
    destruct T as [Ids _]. unfold ids_below in Ids. simpl in Ids.
    specialize (Ids (next_id s + n) (or_introl eq_refl)). lia. }
  assert (OpenedW : RuleFormulas.clause_wf nb lev d').
  { destruct (RuleSearch.prepare_opened_formulas_wf B ctx level s Sin env q n
      a d k vs a' d' sigma prepared WF Prep) as [_ Open].
    eapply (proj2 RuleFormulas.formulas_wf_mono _ d'
      (next_id s + n) nb level lev); eauto. }
  assert (MatchW : RuleSearchInvariantsSupport.match_store_wf nb lev sigma).
  { eapply Actual.actual_prepare_match_store_wf; eauto. }
  destruct MidW as [FreshMid [NormMid ScopedMid]].
  assert (MidBound : store_below nb (store mid)).
  { unfold fresh_state, store_below in FreshMid.
    unfold store_below. intros x u L.
    destruct (FreshMid x u L) as [X U]. split; [lia|].
    eapply ids_below_mono; [exact Bm|exact U]. }
  assert (DerivedW : RuleFormulas.clause_wf nb lev
    (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx)).
  { unfold RulePreparationDerive.derive_ctx.
    eapply RulePreparationDerive.derive_wf; eauto. }
  destruct OutW as [FreshOut [NormOut ScopedOut]].
  pose proof (proj2 PureSearchAnswerUniform.solution_formulas_wf_both B
    (RuleTranslation.translate_clause
      (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx))
    nb lev out Sout FreshOut ScopedOut
    ((proj2 (proj2 RuleTranslation.translate_wf _ _ _ _)) DerivedW)) as W.
  rewrite Nat.max_l in W by exact Bo. exact W.
Qed.


(** Фактический атомарный шаг: корректность производной выводится из
    подготовки и состояний, а не предъявляется отдельно. Оценка
    [hb + hq + 2 + n] равномерна по высоте [hb] входной обратной цепочки. *)
Theorem quantitative_actual_atomic_step :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out))
    bound nb lev hq hb prefix C (e : environment C) p target,
  let theta := normal_substitution (store mid) Smid in
  let rho := normal_substitution (store out) Sout in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := solution_context rho (RuleTranslationContext.translate_context ctx) in
  let derived := RulePreparationDerive.derive_ctx mid Smid env q a' d'
    vs sigma ctx in
  let D := prefix ++ solution_closure rho law :: base in
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= nb ->
  bound <= nb -> level <= lev ->
  bounded_uniform hq bound level
    (solution_context theta (RuleTranslationContext.translate_context ctx))
    B (solution_environment theta env)
    (solution_goal theta (RuleTranslation.translate_goal q)) ->
  context_wf nb lev D ->
  bounded_uniform_back hb nb lev D B (solution_environment rho env)
    (solution_clause rho (RuleTranslation.translate_clause derived))
    p (apply_bound_env e target) ->
  bounded_uniform (hb + hq + 2 + n) nb lev D C e (GAtom p target).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound nb lev hq hb prefix C e p target.
  cbn zeta.
  intros WF Prep Emits MidW OutW Ext Bs Bm Bo Bound Level Query FullW Back.
  eapply (quantitative_actual_atomic_step_with_derived_wf B ctx env level q n
    a d k s Sin vs a' d' sigma prepared mid Smid out Sout bound nb lev hq hb
    prefix C e p target); eauto.
  eapply quantitative_actual_solved_derived_wf; eauto; lia.
Qed.


(** Количественный атомарный сервис для фактического [derive_ctx].
    Стоимость [hq + 2 + n] зависит от высоты данного вывода запроса и
    длины исходного телескопа, но не от высоты обслуживаемой цепочки. *)
Theorem quantitative_actual_atomic_realizer_wf :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) bound hq,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= bound ->
  bounded_uniform hq bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleTranslationContext.translate_context ctx))
    B (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q)) ->
  let rho := normal_substitution (store out) Sout in
  let derived := {| closure_binders := B;
    closure_clause := RuleTranslation.translate_clause
      (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx);
    closure_env := env |} in
  let law := {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := solution_context rho (RuleTranslationContext.translate_context ctx) in
  quantitative_atomic_realizer_wf (solution_closure rho derived)
    (solution_closure rho law :: base) bound level (hq + 2 + n).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound hq WF Prep Emits MidW OutW Ext Bs Bm Bo Query.
  cbn zeta. unfold quantitative_atomic_realizer_wf.
  intros hb nb lev Bound Level prefix C e p target FullW Back.
  eapply (proj1 bounded_uniform_height_mono)
    with (h := hb + hq + 2 + n).
  - eapply (quantitative_actual_atomic_step B ctx env level q n a d k s Sin
      vs a' d' sigma prepared mid Smid out Sout bound nb lev hq hb prefix
      C e p target); eauto; lia.
  - lia.
Qed.


(** Взаимный количественный разрез для фактической производной и исходного
    закона. Даны корректная подготовка, трасса ответа [mid], корректные
    состояния [mid] и [out], расширение хранилища и ограниченный вывод
    запроса высоты [hq]. Граница [bound] покрывает счётчики состояний.

    Для любой корректной прямой или обратной секвенции высоты не более [h],
    содержащей выбранную производную перед законом в произвольном префиксе,
    заключение даёт вывод без этого вхождения высоты не более
    [h * S (hq + 2 + n)]. Закон остаётся в чистом контексте.
    Это оценка переноса заданных конечных выводов, а не оценка поиска и
    не доказательство существования ответа продолжения. *)
Theorem quantitative_actual_cut_wf_mutual :
  forall B (ctx : RuleFormulas.context) (env : environment B) level
    (q : RuleFormulas.goal B) n
    (a : RuleFormulas.goal (RuleFormulas.binders n B))
    (d : RuleFormulas.clause (RuleFormulas.binders n B))
    (k : RuleFormulas.goal B) s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid (Smid : store_normalizes (store mid))
    out (Sout : store_normalizes (store out)) bound hq,
  RuleSearch.prepare_wf ctx env level q n a d k s ->
  RulePreparation.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  RuleReductionSyntacticTrace.emits
    (RuleSearch.RLeaf ctx env level q prepared) mid ->
  RuleSearch.state_wf mid -> RuleSearch.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= bound ->
  bounded_uniform hq bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RuleTranslationContext.translate_context ctx))
    B (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RuleTranslation.translate_goal q)) ->
  let rho := normal_substitution (store out) Sout in
  let derived := solution_closure rho {| closure_binders := B;
    closure_clause := RuleTranslation.translate_clause
      (RulePreparationDerive.derive_ctx mid Smid env q a' d' vs sigma ctx);
    closure_env := env |} in
  let law := solution_closure rho {| closure_binders := B;
    closure_clause := RuleTranslation.law n (RuleTranslation.translate_goal a)
      (RuleTranslation.translate_clause d); closure_env := env |} in
  let base := law ::
    solution_context rho (RuleTranslationContext.translate_context ctx) in
  (forall h nb lev D C (e : environment C) g,
    bounded_uniform h nb lev D C e g ->
    bound <= nb -> level <= lev ->
    context_wf nb lev D -> environment_wf nb lev e -> goal_wf nb lev g ->
    forall prefix, D = prefix ++ derived :: base ->
    bounded_uniform (h * S (hq + 2 + n)) nb lev (prefix ++ base) C e g) /\
  (forall h nb lev D C (e : environment C) cl p t,
    bounded_uniform_back h nb lev D C e cl p t ->
    bound <= nb -> level <= lev ->
    context_wf nb lev D -> environment_wf nb lev e -> clause_wf nb lev cl ->
    forall prefix, D = prefix ++ derived :: base ->
    bounded_uniform_back (h * S (hq + 2 + n)) nb lev
      (prefix ++ base) C e cl p t).
Proof.
  intros B ctx env level q n a d k s Sin vs a' d' sigma prepared mid Smid
    out Sout bound hq WF Prep Emits MidW OutW Ext Bs Bm Bo Query.
  cbn zeta.
  apply quantitative_cut_wf_mutual.
  exact (quantitative_actual_atomic_realizer_wf B ctx env level q n a d k s Sin
    vs a' d' sigma prepared mid Smid out Sout bound hq WF Prep Emits MidW
    OutW Ext Bs Bm Bo Query).
Qed.
