From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsWitness
  HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsCanonical
  HM.Reconstruction.HMReconstructionCost
  HM.Positions.HMPositionsRawContext
  Pure.Uniform.PureUniformTransport
  Pure.Herbrand.PureHerbrandOpenCompleteness
  Unification.Unification
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Derived.RuleDerivedGeneralization.
Require Rule.RuleFormulas Rule.Search.RuleSearchBridge
  Rule.Preparation.RulePreparationSymbolicInterface.

Module SI := RulePreparationSymbolicInterface.
Module RF := RuleFormulas.
Module RB := RuleSearchBridge.

(** * Позиционная факторизация исходного контекста

    Замыкания сравниваются поточечно: эта связь сильнее совпадения множеств
    вхождений и не требует равенства функций окружений. Это позволяет
    сопоставить исходную секвенцию и целевую после факторизации решения,
    сохранив локальный стек и программный суффикс по позициям. Список
    имён стека не следует путать с конечной синтаксической опорой. *)

(** Факторизация на большей границе является поточечным совпадением
    композитного и исходного решений на меньшей сырой границе. *)
Lemma hm_root_factor_same_below :
    forall old limit rho pi delta,
    old <= limit -> SI.symbolic_factor limit rho pi delta ->
    same_below old (fun x => instance delta (pi x)) rho.
Proof.
  intros old limit rho pi delta Bound Factor x Below.
  apply Factor. lia.
Qed.

(** Решение сырого замыкания при [rho] наблюдательно совпадает с
    последовательным применением [pi], затем [delta], включая все ячейки
    произвольного окружения и буквально одинаковую помеченную формулу. *)
Lemma hm_root_factor_closure :
    forall c old level limit rho pi delta,
    closure_wf old level (erase_closure c) ->
    old <= limit -> SI.symbolic_factor limit rho pi delta ->
    marked_closure_pointwise
      (marked_solution_closure delta (marked_solution_closure pi c))
      (marked_solution_closure rho c).
Proof.
  intros [B body env] old level limit rho pi delta WF Bound Factor.
  simpl in WF. destruct WF as [Env Formula].
  assert (Same : same_below old (fun x => instance delta (pi x)) rho).
  { now apply hm_root_factor_same_below with (limit := limit). }
  unfold marked_solution_closure. simpl.
  rewrite (proj2 marked_solution_formulas_compose).
  rewrite (proj2 marked_solution_formulas_same_below B body old level
    (fun x => instance delta (pi x)) rho Formula Same).
  constructor. intro b. unfold solution_environment.
  rewrite instance_compose. apply instance_same_below with (n := old).
  - exact (proj1 (Env b)).
  - exact Same.
Qed.

(** Позиционный подъём факторизации: каждый сырой элемент сопоставляется
    своему же элементу в другом решении. Порядок и повторения сохраняются,
    а неупоминаемые значения окружений всё равно проверяются полностью. *)
Theorem hm_root_factor_context_positions :
    forall ctx old level limit rho pi delta,
    context_wf old level (erase_context ctx) ->
    old <= limit -> SI.symbolic_factor limit rho pi delta ->
    Forall2 marked_closure_pointwise
      (marked_solution_context delta (marked_solution_context pi ctx))
      (marked_solution_context rho ctx).
Proof.
  intros ctx old level limit rho pi delta WF Bound Factor.
  induction ctx as [|c rest IH].
  - constructor.
  - unfold context_wf, erase_context in WF. simpl in WF.
    inversion WF as [|? ? Head Tail]; subst.
    change (Forall2 marked_closure_pointwise
      (marked_solution_closure delta (marked_solution_closure pi c) ::
        marked_solution_context delta (marked_solution_context pi rest))
      (marked_solution_closure rho c :: marked_solution_context rho rest)).
    constructor.
    + eapply hm_root_factor_closure; eauto.
    + apply IH. exact Tail.
Qed.

(** Исходная корректность Rule-контекста даёт позиционную факторизацию
    уже после помеченного перевода, в том числе внутри конструкций [rule]. *)
Corollary hm_root_raw_context_factor_positions :
    forall (ctx : RF.context) old level limit rho pi delta,
    RF.context_wf old level ctx ->
    old <= limit -> SI.symbolic_factor limit rho pi delta ->
    Forall2 marked_closure_pointwise
      (marked_solution_context delta
        (marked_solution_context pi (marked_translate_context ctx)))
      (marked_solution_context rho (marked_translate_context ctx)).
Proof.
  intros ctx old level limit rho pi delta WF Bound Factor.
  apply hm_root_factor_context_positions with (old := old) (level := level)
    (limit := limit); auto.
  rewrite erase_marked_translate_context.
  now apply RB.translate_context_wf.
Qed.

(** Совпадение целевого контекста с локальным префиксом и программным
    суффиксом порождает точный позиционный разрез исходного контекста.
    Суффикс пока лишь сопоставлен поточечно: его буквальное равенство
    программному контексту не предполагается. *)
Theorem hm_root_factor_context_split :
    forall (ctx : RF.context) old level limit rho pi delta local,
    RF.context_wf old level ctx ->
    old <= limit -> SI.symbolic_factor limit rho pi delta ->
    marked_solution_context pi (marked_translate_context ctx) =
      local ++ marked_solution_context pi (marked_translate_context hm_context) ->
    exists source_local source_suffix,
      marked_solution_context rho (marked_translate_context ctx) =
        source_local ++ source_suffix /\
      Forall2 marked_closure_pointwise
        (marked_solution_context delta local) source_local /\
      Forall2 marked_closure_pointwise
        (marked_solution_context delta
          (marked_solution_context pi (marked_translate_context hm_context)))
        source_suffix.
Proof.
  intros ctx old level limit rho pi delta local WF Bound Factor Split.
  pose proof (hm_root_raw_context_factor_positions ctx old level limit
    rho pi delta WF Bound Factor) as Positions.
  rewrite Split in Positions.
  unfold marked_solution_context at 1 in Positions.
  rewrite map_app in Positions.
  destruct (Forall2_app_inv_l
    (map (marked_solution_closure delta) local)
    (map (marked_solution_closure delta)
      (marked_solution_context pi (marked_translate_context hm_context)))
    Positions) as (source_local & source_suffix & Local & Suffix & Whole).
  exists source_local, source_suffix. repeat split; assumption.
Qed.

(** Если раскрытие терма под одним связующим равно произвольному
    переданному терму, этот терм буквально является новым связующим.
    Двух различных констант достаточно, чтобы исключить захват из старого
    окружения; равенство функций и выбор прообразов не используются. *)
Lemma hm_root_formal_parameter_identity :
    forall B (env : environment B) (t : term (option B)),
    (forall w, instantiate (extend_environment w env) t = w) ->
    t = BVar None.
Proof.
  intros B env t All.
  destruct t as [x|x|[b|]|c|left right]; simpl in *.
  - specialize (All (Cst 0)). discriminate.
  - specialize (All (Cst 0)). discriminate.
  - pose proof (All (Cst 0)) as A. pose proof (All (Cst 1)) as B0.
    simpl in A, B0. congruence.
  - reflexivity.
  - pose proof (All (Cst 0)) as A. pose proof (All (Cst 1)) as B0.
    simpl in A, B0. congruence.
  - specialize (All (Cst 0)). discriminate.
Qed.

(** Формальная голова [Con fixed w], корректная для каждого [w],
    синтаксически содержит свободную от параметра левую часть и именно
    [BVar None] справа. Это утверждение не требует сюръективности решения. *)
Lemma hm_root_formal_parameter_pair :
    forall B (env : environment B) (t : term (option B)) fixed,
    (forall w, instantiate (extend_environment w env) t = Con fixed w) ->
    exists left, t = Con left (BVar None) /\
      forall w, instantiate (extend_environment w env) left = fixed.
Proof.
  intros B env t fixed All.
  destruct t as [x|x|[b|]|c|left right]; simpl in *.
  - specialize (All (Cst 0)). discriminate.
  - specialize (All (Cst 0)). discriminate.
  - pose proof (All (Cst 0)) as A. pose proof (All (Cst 1)) as B0.
    simpl in A, B0. congruence.
  - specialize (All (Cst 0)). discriminate.
  - specialize (All (Cst 0)). discriminate.
  - assert (Right : forall w,
      instantiate (extend_environment w env) right = w).
    { intro w. specialize (All w). simpl in All.
      injection All as _ Right. exact Right. }
    apply hm_root_formal_parameter_identity in Right. subst right.
    exists left. split; [reflexivity|].
    intro w. specialize (All w). simpl in All.
    injection All as Left. exact Left.
Qed.

(** Если раскрытие терма не зависит от нового связующего, это связующее
    не входит в его конечную синтаксическую поддержку. Для конструктора
    сравниваются обе компоненты; для самой переменной используются две
    различные константы. *)
Lemma hm_root_formal_constant_support :
    forall B (t : term (option B)) (env : environment B),
    (forall a b, instantiate (extend_environment a env) t =
      instantiate (extend_environment b env) t) ->
    ~ In None (term_binder_support t).
Proof.
  intros B t. induction t as [x|x|[x|]|c|left IHl right IHr];
    intros env Stable; simpl.
  - tauto.
  - tauto.
  - intros [Equal|Impossible]; [discriminate|contradiction].
  - intros Ignored. specialize (Stable (Cst 0) (Cst 1)).
    simpl in Stable. discriminate.
  - tauto.
  - assert (LeftAbsent : ~ In None (term_binder_support left)).
    { apply IHl with (env := env). intros a b.
      specialize (Stable a b). simpl in Stable.
      injection Stable as Left _. exact Left. }
    assert (RightAbsent : ~ In None (term_binder_support right)).
    { apply IHr with (env := env). intros a b.
      specialize (Stable a b). simpl in Stable.
      injection Stable as _ Right. exact Right. }
    intro Member. apply in_app_or in Member. tauto.
Qed.

(** Независимая от формального параметра часть после произвольной
    подстановки остаётся независимой; зависимость от значений старого
    окружения при этом преобразуется обычным одновременным [instance]. *)
Lemma hm_root_formal_constant_solution :
    forall B (t : term (option B)) (env : environment B) fixed delta,
    (forall w, instantiate (extend_environment w env) t = fixed) ->
    forall w, instantiate
      (extend_environment w (solution_environment delta env))
      (solution_term delta t) = instance delta fixed.
Proof.
  intros B t env fixed delta Constant w.
  assert (NoParameter : ~ In None (term_binder_support t)).
  { eapply hm_root_formal_constant_support. intros a b.
    now rewrite (Constant a), (Constant b). }
  rewrite <- (Constant (Cst 0)), <- instantiate_solution_term.
  apply instantiate_binder_support_agree. intros [x|] Member; simpl.
  - reflexivity.
  - exfalso. apply NoParameter.
    now rewrite <- (solution_term_binder_support _ t delta).
Qed.

(** Формальная пара после подстановки сохраняет произвольный входной
    параметр буквально; преобразуется только её фиксированная часть. *)
Theorem hm_root_formal_pair_solution :
    forall B (env : environment B) (t : term (option B)) fixed delta,
    (forall w, instantiate (extend_environment w env) t = Con fixed w) ->
    forall w, instantiate
      (extend_environment w (solution_environment delta env))
      (solution_term delta t) = Con (instance delta fixed) w.
Proof.
  intros B env t fixed delta All.
  destruct (hm_root_formal_parameter_pair B env t fixed All)
    as (left & -> & Constant).
  intro w. simpl.
  rewrite (hm_root_formal_constant_solution B left env fixed delta Constant w).
  reflexivity.
Qed.

(** В тройке [Con first (Con second w)] формальный параметр также
    находится ровно в третьем поле, а первые два поля от него не зависят. *)
Lemma hm_root_formal_parameter_triple :
    forall B (env : environment B) (t : term (option B)) first second,
    (forall w, instantiate (extend_environment w env) t =
      Con first (Con second w)) ->
    exists left middle,
      t = Con left (Con middle (BVar None)) /\
      (forall w, instantiate (extend_environment w env) left = first) /\
      (forall w, instantiate (extend_environment w env) middle = second).
Proof.
  intros B env t first second All.
  destruct t as [x|x|[b|]|c|left right]; simpl in *.
  - specialize (All (Cst 0)). discriminate.
  - specialize (All (Cst 0)). discriminate.
  - pose proof (All (Cst 0)) as A. pose proof (All (Cst 1)) as B0.
    simpl in A, B0. congruence.
  - specialize (All (Cst 0)). discriminate.
  - specialize (All (Cst 0)). discriminate.
  - assert (Right : forall w,
      instantiate (extend_environment w env) right = Con second w).
    { intro w. specialize (All w). simpl in All.
      injection All as _ Right. exact Right. }
    destruct (hm_root_formal_parameter_pair B env right second Right)
      as (middle & -> & Middle).
    exists left, middle. split; [reflexivity|]. split; [|exact Middle].
    intro w. specialize (All w). simpl in All.
    injection All as Left _. exact Left.
Qed.

(** Тройка с формальным третьим полем коммутирует с произвольной
    подстановкой без требования прообраза для этого поля. *)
Theorem hm_root_formal_triple_solution :
    forall B (env : environment B) (t : term (option B)) first second delta,
    (forall w, instantiate (extend_environment w env) t =
      Con first (Con second w)) ->
    forall w, instantiate
      (extend_environment w (solution_environment delta env))
      (solution_term delta t) =
      Con (instance delta first) (Con (instance delta second) w).
Proof.
  intros B env t first second delta All.
  destruct (hm_root_formal_parameter_triple B env t first second All)
    as (left & middle & -> & Left & Middle).
  intro w. simpl.
  rewrite (hm_root_formal_constant_solution B left env first delta Left w).
  rewrite (hm_root_formal_constant_solution B middle env second delta Middle w).
  reflexivity.
Qed.

(** Формальные голова и посылка сохранённого закона сохраняют точный
    eigen-ключ, ground RHS и список имён при произвольной подстановке.
    Новый свидетель [w] подаётся непосредственно и не факторизуется через
    подстановку; утверждение одновременно покрывает все его значения. *)
Theorem hm_root_formal_law_terms_solution :
    forall B (env : environment B) (head query : term (option B))
      key value names delta,
    hm_ground_expression value ->
    (forall w, instantiate (extend_environment w env) head =
      Con (EVar key) w) ->
    (forall w, instantiate (extend_environment w env) query =
      args3 value (hm_names names) w) ->
    forall w,
      instantiate (extend_environment w (solution_environment delta env))
        (solution_term delta head) = Con (EVar key) w /\
      instantiate (extend_environment w (solution_environment delta env))
        (solution_term delta query) = args3 value (hm_names names) w.
Proof.
  intros B env head query key value names delta Ground Head Query w.
  split.
  - pose proof (hm_root_formal_pair_solution B env head (EVar key)
      delta Head w) as Result.
    exact Result.
  - unfold args3 in Query |- *.
    pose proof (hm_root_formal_triple_solution B env query value
      (hm_names names) delta Query w) as Result.
    rewrite (hm_ground_expression_instance value Ground delta),
      hm_names_instance in Result. exact Result.
Qed.

(** Перенос точного формального шаблона закона по произвольной
    подстановке. Две раскрытые части фиксируют один и тот же произвольный
    связанный свидетель; никаких условий на образ [delta] нет. *)
Theorem hm_root_formal_law_template_solution :
    forall B (env : environment B) (head query : term (option B))
      key value names delta,
    HMConstraintsExtraction.hm_lexical_law_at names key value env
      (MDForall (MDImplies (MGAtom hm_typeof query) hm_binding head)) ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (solution_environment delta env)
      (marked_solution_clause delta
        (MDForall (MDImplies (MGAtom hm_typeof query) hm_binding head))).
Proof.
  intros B env head query key value names delta Law.
  cbn [HMConstraintsExtraction.hm_lexical_law_at] in Law |- *.
  destruct Law as [Ground All]. split; [exact Ground|].
  assert (Head : forall w, instantiate (extend_environment w env) head =
    Con (EVar key) w).
  { intro w. specialize (All w).
    cbn [hm_lexical_law_instance hm_lexical_law_query] in All. tauto. }
  assert (Query : forall w, instantiate (extend_environment w env) query =
    args3 value (hm_names names) w).
  { intro w. specialize (All w).
    cbn [hm_lexical_law_instance hm_lexical_law_query] in All. tauto. }
  intro w.
  destruct (hm_root_formal_law_terms_solution B env head query key value
    names delta Ground Head Query w) as [Head' Query'].
  cbn [hm_lexical_law_instance hm_lexical_law_query].
  repeat split; auto.
Qed.

(** Непустой экземпляр лексического закона фиксирует синтаксическую форму
    открытой клаузы: правило с атомом типизации и головой связывания. *)
Lemma hm_root_law_opened_shape :
    forall B (d : marked_clause B) (env : environment B)
      names key value witness,
    hm_lexical_law_instance names key value witness env d ->
    exists query head,
      d = MDImplies (MGAtom hm_typeof query) hm_binding head.
Proof.
  intros B d. destruct d; intros env names key value witness Shape;
    cbn [hm_lexical_law_instance] in Shape; try contradiction.
  destruct Shape as [Query [Pred Head]]. subst.
  destruct m; cbn [hm_lexical_law_query] in Query; try contradiction.
  destruct Query as [Pred Query]. subst.
  eexists; eexists; reflexivity.
Qed.

(** Лексический закон с фиксированным RHS сохраняется при любой
    подстановке: сначала восстанавливается его синтаксический шаблон,
    затем к нему применяется формальный перенос всех свидетелей. *)
Theorem hm_root_lexical_law_solution :
    forall B (c : marked_clause B) (env : environment B)
      names key value delta,
    HMConstraintsExtraction.hm_lexical_law_at names key value env c ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (solution_environment delta env) (marked_solution_clause delta c).
Proof.
  intros B c. destruct c; intros env names key value delta Law;
    cbn [HMConstraintsExtraction.hm_lexical_law_at] in Law;
    try contradiction.
  destruct Law as [Ground All].
  destruct (hm_root_law_opened_shape _ c
    (extend_environment (Cst 0) env) names key value (Cst 0) (All (Cst 0)))
    as (query & head & Shape).
  subst c.
  apply hm_root_formal_law_template_solution.
  cbn [HMConstraintsExtraction.hm_lexical_law_at].
  split; assumption.
Qed.

(** Поточечно совпадающие полные окружения одной клаузы сохраняют
    точный лексический закон для всех его связанных свидетелей. *)
Lemma hm_root_lexical_law_pointwise :
    forall left right names key value,
    marked_closure_pointwise left right ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (marked_env left) (marked_body left) ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (marked_env right) (marked_body right).
Proof.
  intros left right names key value Related Law.
  destruct Related as [B c env env' Agree]. simpl in *.
  destruct c; cbn [HMConstraintsExtraction.hm_lexical_law_at] in Law |- *;
    try contradiction.
  destruct Law as [Ground All]. split; [exact Ground|].
  destruct (hm_root_law_opened_shape _ c
    (extend_environment (Cst 0) env) names key value (Cst 0) (All (Cst 0)))
    as (query & head & Shape). subst c.
  intro w. specialize (All w).
  cbn [hm_lexical_law_instance hm_lexical_law_query] in All |- *.
  destruct All as [[Pred Q] [Binding H]].
  split; [split; [exact Pred|]|split; [exact Binding|]].
  - rewrite <- Q. apply instantiate_environment_pointwise.
    intros [b|]; simpl; auto.
  - rewrite <- H. apply instantiate_environment_pointwise.
    intros [b|]; simpl; auto.
Qed.

(** Для конкретной позиции точный закон переносится из контекста [pi]
    в контекст [rho] через остаточную подстановку и поточечную факторизацию.
    Сюръективность остатка и готовый вывод RHS не предполагаются. *)
Theorem hm_root_factor_law_at :
    forall symbolic actual names key value delta,
    marked_closure_pointwise (marked_solution_closure delta symbolic) actual ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (marked_env symbolic) (marked_body symbolic) ->
    HMConstraintsExtraction.hm_lexical_law_at names key value
      (marked_env actual) (marked_body actual).
Proof.
  intros [B c env] actual names key value delta Related Law.
  eapply hm_root_lexical_law_pointwise; [exact Related|].
  simpl. now apply hm_root_lexical_law_solution.
Qed.

(** Фактная форма переносится между буквально одинаковыми формулами
    с поточечно равными окружениями; свидетели под кванторами не меняются. *)
Lemma hm_root_fact_tree_environment_pointwise :
    forall B (c : marked_clause B) key (left right : environment B),
    (forall b, left b = right b) ->
    hm_lexical_fact_tree key left c -> hm_lexical_fact_tree key right c.
Proof.
  intros B c. induction c; intros key left right Agree Shape;
    cbn [hm_lexical_fact_tree] in Shape |- *; try contradiction.
  - destruct Shape as [Pred [typ Head]]. split; [exact Pred|].
    exists typ. rewrite <- Head.
    symmetry. now apply instantiate_environment_pointwise.
  - intro w. eapply IHc; [|apply Shape].
    intros [b|]; simpl; auto.
  - destruct Shape as [L R]. split; [eapply IHc1|eapply IHc2]; eauto.
Qed.

(** Фактное дерево читает только конечную поддержку связанных имён
    своей формулы; на остальных ячейках окружения совпадение не нужно. *)
Lemma hm_root_fact_tree_environment_support :
    forall B (c : marked_clause B) key (left right : environment B),
    hm_lexical_fact_tree key left c ->
    (forall b, In b (clause_binder_support (erase_clause c)) ->
      left b = right b) ->
    hm_lexical_fact_tree key right c.
Proof.
  intros B c. induction c; intros key left right Shape Agree;
    cbn [hm_lexical_fact_tree] in Shape |- *; try contradiction.
  - destruct Shape as [Pred [typ Head]]. split; [exact Pred|]. exists typ.
    rewrite <- Head. symmetry. apply instantiate_binder_support_agree.
    exact Agree.
  - intro w. eapply IHc; [apply Shape|].
    intros [b|] Member; simpl; auto.
    apply Agree. simpl. now apply outer_binder_support_some.
  - destruct Shape as [L R]. split.
    + eapply IHc1; [exact L|]. intros b Member. apply Agree.
      simpl. apply in_or_app. now left.
    + eapply IHc2; [exact R|]. intros b Member. apply Agree.
      simpl. apply in_or_app. now right.
Qed.

(** Любая подстановка сохраняет фактное дерево с фиксированным eigen-ключом.
    Под [forall] берётся новый формальный логический маркер вне конечной
    поддержки замыкания, а его образ назначается непосредственно данному
    свидетелю. Значения остальных ячеек согласуются только на поддержке;
    сюръективность и экстенсиональность не используются. *)
Theorem hm_root_fact_tree_solution :
    forall B (c : marked_clause B) key (env : environment B),
    hm_lexical_fact_tree key env c ->
    forall delta,
    hm_lexical_fact_tree key (solution_environment delta env)
      (marked_solution_clause delta c).
Proof.
  intros B c. induction c; intros key env Shape delta;
    cbn [hm_lexical_fact_tree marked_solution_clause] in Shape |- *;
    try contradiction.
  - destruct Shape as [Pred [typ Head]]. split; [exact Pred|].
    exists (instance delta typ). rewrite instantiate_solution_term, Head.
    reflexivity.
  - intro witness.
    set (support := hm_fact_closure_support (MDForall c) env).
    set (marker := (open_ids_bound (map fst support), 0)).
    assert (Fresh : ~ In marker support).
    { intro Member. unfold marker in *.
      assert (IdMember : In (open_ids_bound (map fst support))
        (map fst support)).
      { apply in_map_iff. exists (open_ids_bound (map fst support), 0).
        simpl. auto. }
      pose proof (open_ids_bound_member _ _ IdMember). lia. }
    set (extended := hm_constraint_extend [(marker, witness)] delta).
    assert (Agree : forall x, In x support -> extended x = delta x).
    { intros x Member. unfold extended. apply hm_constraint_extend_outside.
      simpl. intros [Equal|Impossible]; [subst x; contradiction|contradiction]. }
    assert (BodyShape : hm_lexical_fact_tree key
      (extend_environment (LVar marker) env) c).
    { apply Shape. }
    pose proof (IHc key (extend_environment (LVar marker) env)
      BodyShape extended) as Lifted.
    assert (ClauseEq : marked_solution_clause extended c =
      marked_solution_clause delta c).
    { eapply hm_fact_solution_clause_support; [exact BodyShape|].
      intros x Member. apply Agree. unfold support, hm_fact_closure_support.
      apply in_or_app. left. simpl. exact Member. }
    rewrite ClauseEq in Lifted.
    eapply hm_root_fact_tree_environment_support; [exact Lifted|].
    intros [b|] Member; simpl.
    + unfold solution_environment. apply hm_fact_instance_support.
      intros x Used. apply Agree.
      unfold support, hm_fact_closure_support. apply in_or_app. right.
      apply in_flat_map. exists b. split; [|exact Used].
      simpl. apply outer_binder_support_some.
      now rewrite <- (hm_marked_solution_binder_support _ c delta).
    + change (extended marker = witness). unfold extended.
      apply hm_constraint_extend_lookup.
      * simpl. constructor; [tauto|constructor].
      * simpl. auto.
  - destruct Shape as [Left Right]. split; [now apply IHc1|now apply IHc2].
Qed.

(** Фактность переносится между поточечно соответствующими замыканиями. *)
Lemma hm_root_fact_closure_pointwise :
    forall symbolic actual key,
    marked_closure_pointwise symbolic actual ->
    hm_lexical_fact_tree key (marked_env symbolic) (marked_body symbolic) ->
    hm_lexical_fact_tree key (marked_env actual) (marked_body actual).
Proof.
  intros symbolic actual key Related Fact. destruct Related. simpl in *.
  eapply hm_root_fact_tree_environment_pointwise; eauto.
Qed.

(** Позиционно соответствующее замыкание после подстановки остаётся
    фактным деревом с тем же ключом. *)
Lemma hm_root_factor_fact_tree :
    forall symbolic actual key delta,
    hm_lexical_fact_tree key (marked_env symbolic) (marked_body symbolic) ->
    marked_closure_pointwise (marked_solution_closure delta symbolic) actual ->
    hm_lexical_fact_tree key (marked_env actual) (marked_body actual).
Proof.
  intros [B c env] actual key delta Fact Related.
  eapply hm_root_fact_closure_pointwise; [exact Related|].
  simpl. now apply hm_root_fact_tree_solution.
Qed.

(** Мономорфный атом после произвольной подстановки остаётся фактом
    с тем же eigen-ключом, хотя его тип может измениться. *)
Lemma hm_root_mono_solution_fact :
    forall model key typ c delta,
    hm_constraint_mono_closure model key typ c ->
    hm_lexical_fact_tree key
      (marked_env (marked_solution_closure delta c))
      (marked_body (marked_solution_closure delta c)).
Proof.
  intros model key typ [B d env] delta [head [Body Head]].
  simpl in *. subst d.
  cbn [marked_solution_closure marked_solution_clause hm_lexical_fact_tree].
  split; [reflexivity|].
  exists (instance delta (instance model typ)).
  rewrite instantiate_solution_term, Head. reflexivity.
Qed.

(** Факт, возникший из мономорфного кадра, переносится на позиционное
    замыкание исходного решения без сравнения типовых образов. *)
Lemma hm_root_factor_mono_fact :
    forall model key typ symbolic actual delta,
    hm_constraint_mono_closure model key typ symbolic ->
    marked_closure_pointwise (marked_solution_closure delta symbolic) actual ->
    hm_lexical_fact_tree key (marked_env actual) (marked_body actual).
Proof.
  intros model key typ symbolic actual delta Mono Related.
  pose proof (hm_root_mono_solution_fact model key typ symbolic delta Mono)
    as Fact.
  destruct Related as [B c env env' Agree]. simpl in *.
  eapply hm_root_fact_tree_environment_pointwise; eauto.
Qed.

(** Весь позиционно сопоставленный локальный контекст имеет тот же
    стёртый скелет кадров: схемы и мономорфные факты сохраняют ключи,
    а законы дополнительно сохраняют точный RHS и старые имена. *)
Theorem hm_root_factor_source_stack :
    forall pi names frames local,
    hm_constraint_stack pi names frames local ->
    forall delta source_local,
    Forall2 marked_closure_pointwise
      (marked_solution_context delta local) source_local ->
    hm_cost_source_stack names frames source_local.
Proof.
  intros pi names frames local Stack.
  induction Stack as
    [|names frames old key c Stack IH Fresh Fact
     |names frames old key c typ Stack IH Fresh Mono
     |names frames old key c value Stack IH Fresh Law];
    intros delta source_local Related;
    cbn [marked_solution_context] in Related.
  - inversion Related. constructor.
  - inversion Related as [|? actual ? tail Head Tail]; subst.
    eapply hm_cost_source_scheme; [eapply IH; exact Tail|exact Fresh|].
    eapply hm_root_factor_fact_tree; [|exact Head].
    destruct c as [B d env]. simpl in *.
    now apply hm_root_fact_tree_solution.
  - inversion Related as [|? actual ? tail Head Tail]; subst.
    eapply hm_cost_source_mono; [eapply IH; exact Tail|exact Fresh|].
    eapply hm_root_factor_mono_fact; eauto.
  - inversion Related as [|? actual ? tail Head Tail]; subst.
    eapply hm_cost_source_law; [eapply IH; exact Tail|exact Fresh|].
    eapply hm_root_factor_law_at; eauto.
Qed.

(** Поточечное совпадение замыканий симметрично; полное окружение
    сравнивается по аргументам, без равенства функций. *)
Lemma hm_root_closure_pointwise_sym :
    forall a b, marked_closure_pointwise a b -> marked_closure_pointwise b a.
Proof.
  intros a b R. destruct R. constructor. intros x. symmetry. apply H.
Qed.

(** Нулевая сырая граница закрытой программы делает факторизацию
    тривиальной; это сравнение включает полные пустые окружения. *)
Lemma hm_root_static_positions :
    forall (level : nat) rho pi delta,
    Forall2 marked_closure_pointwise
      (marked_solution_context delta
        (marked_solution_context pi (marked_translate_context hm_context)))
      (marked_solution_context rho (marked_translate_context hm_context)).
Proof.
  intros level rho pi delta.
  eapply hm_root_raw_context_factor_positions with
    (old := 0) (level := level) (limit := 0).
  - apply hm_raw_program_wf.
  - lia.
  - intros x Below. lia.
Qed.

(** Позиционное отношение влечёт двустороннее отношение принадлежности,
    используемое переносом рангового вывода. *)
Lemma hm_root_positions_context :
    forall a b, Forall2 marked_closure_pointwise a b ->
    marked_context_pointwise a b.
Proof.
  intros a b Related. induction Related as [|a b aa bb Head Tail IH].
  - split; intros c Member; contradiction.
  - destruct IH as [Forward Back]. split; intros c [Equal|Member].
    + subst c. exists b. split; [now left|exact Head].
    + destruct (Forward c Member) as (d & InD & Relation).
      exists d. split; [now right|exact Relation].
    + subst c. exists a. split; [now left|exact Head].
    + destruct (Back c Member) as (d & InD & Relation).
      exists d. split; [now right|exact Relation].
Qed.

(** Из сырого контекста и целевого стека извлекается исходный стек
    с теми же именами и кадрами. Программный суффикс сохраняет отдельное
    позиционное свидетельство, не подменяемое буквальным равенством. *)
Theorem hm_root_raw_source_stack :
    forall (ctx : RF.context) old level limit rho pi delta
      names frames local,
    RF.context_wf old level ctx ->
    old <= limit -> SI.symbolic_factor limit rho pi delta ->
    marked_solution_context pi (marked_translate_context ctx) =
      local ++ marked_solution_context pi (marked_translate_context hm_context) ->
    hm_constraint_stack pi names frames local ->
    exists source_local source_suffix,
      marked_solution_context rho (marked_translate_context ctx) =
        source_local ++ source_suffix /\
      hm_cost_source_stack names frames source_local /\
      Forall2 marked_closure_pointwise
        (marked_solution_context delta
          (marked_solution_context pi (marked_translate_context hm_context)))
        source_suffix.
Proof.
  intros ctx old level limit rho pi delta names frames local
    WF Bound Factor Split Stack.
  destruct (hm_root_factor_context_split ctx old level limit rho pi delta
    local WF Bound Factor Split) as (source_local & source_suffix & Eq & Local
      & Suffix).
  exists source_local, source_suffix. split; [exact Eq|]. split; [|exact Suffix].
  eapply hm_root_factor_source_stack; eauto.
Qed.

(** Общая стоимость ограничивает ранг исходного вывода снизу и является
    рангом построенного целевого вывода, который потому не больше
    исходного ранга. В этой лемме перенос
    исходного вывода к программному суффиксу является явной предпосылкой.
    Также отдельно предполагаются линейность фактных кадров, модель
    уравнений layout и корректность контекста и свидетелей. *)
Theorem hm_root_cost_reconstruction :
    forall rho pi names frames source_local target_local value typ
      start level out source_type height rank source_bound target_bound,
    scoped_instance pi ->
    hm_constraint_stack pi names frames target_local ->
    hm_lexical_stack names target_local ->
    hm_layout_stack_linear frames ->
    hm_cost_source_stack names frames source_local ->
    hm_ground_expression value ->
    hm_layout_expr frames value typ start level out ->
    equations_model pi (hm_layout_work out) ->
    context_wf target_bound level
      (erase_context
        (target_local ++ marked_solution_context pi
          (marked_translate_context hm_context))) ->
    proof_term target_bound level (hm_names names) ->
    proof_term target_bound level (instance pi typ) ->
    (forall x, In x (hm_layout_slots out) ->
      proof_term target_bound (snd x) (pi x)) ->
    ranked_uniform height rank source_bound level
      (source_local ++ marked_solution_context rho
        (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof (args3 value (hm_names names) source_type)) ->
    exists h r, r <= rank /\
      ranked_uniform h r target_bound level
        (target_local ++ marked_solution_context pi
          (marked_translate_context hm_context))
        Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names names) (instance pi typ))).
Proof.
  intros rho pi names frames source_local target_local value typ start level
    out source_type height rank source_bound target_bound Scoped Stack Lexical
    Linear SourceStack Ground Layout Model ContextWF NamesWF TypeWF Slots Source.
  destruct (hm_layout_has_cost _ _ _ _ _ _ Layout) as [cost Cost].
  assert (Lower : cost <= rank).
  { eapply hm_layout_cost_source_lower_bound; eauto. }
  destruct (hm_layout_cost_synth_pi pi names frames target_local value typ
    start level out cost target_bound Scoped Stack Lexical Linear Ground Cost
    Model ContextWF NamesWF TypeWF Slots) as [h Synth].
  exists h, cost. auto.
Qed.
