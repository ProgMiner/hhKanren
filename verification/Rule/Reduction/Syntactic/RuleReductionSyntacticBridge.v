Require TermBinders.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.RuleTranslationSyntax Rule.RuleGuard Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.
Module RT := RuleTranslationSyntax.
Module RG := RuleGuard.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module PU := PureUniform.
Module PF := PureFormulas.

(** * Синтаксический мост к производной программной формуле

    Этот слой устанавливает алгебру перевода, подстановки и нормализации,
    а также условные свойства конкретного [derive_ctx]. Сначала применяется
    сопоставление, затем нормальная подстановка хранилища; перестановка этих
    операций не предполагается. [bridge_derived_pure_wf] требует явно
    ограниченности и корректности хранилищ и открытого заключения.

    Дальнейший путь через фактические свидетели и корректный разрез приведён
    в [RuleDerivedWitnesses], [RuleDerivedTelescope] и [RuleDerivedUniform].
    Здесь не утверждается общая семантическая корректность поиска. *)

(** ** Алгебра подстановок

    Подстановки образов [RD.sigma_subst] и решений [PF.solution] заменяют
    логические переменные runtime-термами, не затрагивая eigen-переменные
    и связанные переменные. Фиксируем композицию и согласованность с
    переводом и нормализацией. *)

(** Подстановка внутрь вставленного runtime-терма совпадает с [instance]. *)
Lemma bridge_solution_term_lift : forall B (f : variable -> runtime_term)
    (u : runtime_term),
  Terms.solution_term f (@lift_runtime B u) =
  lift_runtime (instance f u).
Proof.
  intros B f u; induction u as [x|x|z|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct z.
  - now rewrite IHa, IHb.
Qed.

(** Композиция двух подстановок образов на терме сводится к поточечной
    композиции через [instance]. Индукция по терму; случай вставленного
    образа использует предыдущую лемму. *)
Lemma bridge_solution_term_comp : forall (f g : variable -> runtime_term)
    B (t : term B),
  Terms.solution_term f (Terms.solution_term g t) =
  Terms.solution_term (fun x => instance f (g x)) t.
Proof.
  intros f g B t; induction t as [x|x|b|c|a IHa b0 IHb]; simpl;
    try reflexivity.
  - now rewrite bridge_solution_term_lift.
  - now rewrite IHa, IHb.
Qed.

(** Композиция подстановок образов на целях и программных формулах
    расширенного синтаксиса. Взаимная индукция; листья — предыдущая
    лемма. *)
Lemma bridge_sigma_subst_comp :
  (forall B (g : RF.goal B), forall f h : variable -> runtime_term,
    RD.sigma_subst_goal f (RD.sigma_subst_goal h g) =
    RD.sigma_subst_goal (fun x => instance f (h x)) g) /\
  (forall B (d : RF.clause B), forall f h : variable -> runtime_term,
    RD.sigma_subst_clause f (RD.sigma_subst_clause h d) =
    RD.sigma_subst_clause (fun x => instance f (h x)) d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl.
  - now rewrite bridge_solution_term_comp.
  - now rewrite !bridge_solution_term_comp.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite H, H0, H1, H2.
  - now rewrite bridge_solution_term_comp.
  - now rewrite H, bridge_solution_term_comp.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Подстановка решения проходит через добавленные кванторы общности
    закрытия [guard_close]: она действует под каждым [DForall] без
    изменения связанных имён. Индукция по числу кванторов. *)
Lemma bridge_solution_guard_close : forall n B
    (c : PureFormulas.clause (RF.binders n B)) sig,
  solution_clause sig (RT.guard_close n c) =
  RT.guard_close n (solution_clause sig c).
Proof.
  intros n; induction n as [|n IHn]; intros B c sig.
  - reflexivity.
  - cbn [RT.guard_close]. apply IHn.
Qed.

(** Согласование термового переименования и открытия с подстановкой
    и вычислением окружения. *)
Notation bridge_guard_rename_lift :=
  TermBinders.bridge_guard_rename_lift (only parsing).
Notation bridge_solution_guard_rename_term :=
  TermBinders.bridge_solution_guard_rename_term (only parsing).
Notation env_of_pmap :=
  TermBinders.env_of_pmap (only parsing).
Notation bridge_instantiate_rename_open_term :=
  TermBinders.bridge_instantiate_rename_open_term (only parsing).

(** Внешнее связанное имя [b], поднятое под [m] слоёв телескопа. *)
Notation tele_some := RF.binders_outer (only parsing).

(** То же равенство для целей и программных формул, включая кванторы;
    взаимная индукция поднимает переименование под каждый связующий слой. *)
Lemma bridge_solution_guard_rename :
  (forall B (g : PureFormulas.goal B), forall C (f : B -> C)
      (sig : variable -> runtime_term),
    solution_goal sig (RG.guard_rename_goal f g) =
    RG.guard_rename_goal f (solution_goal sig g)) /\
  (forall B (d : PureFormulas.clause B), forall C (f : B -> C)
      (sig : variable -> runtime_term),
    solution_clause sig (RG.guard_rename_clause f d) =
    RG.guard_rename_clause f (solution_clause sig d)).
Proof.
  apply PureFormulas.formula_mutual_ind; intros; simpl.
  - now rewrite bridge_solution_guard_rename_term.
  - now rewrite !bridge_solution_guard_rename_term.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite bridge_solution_guard_rename_term.
  - now rewrite H, bridge_solution_guard_rename_term.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Подстановка решения проходит через охрану [pure_guard]: охранённая
    импликация переходит в охрану образов посылки и заключения.
    Индукция по программной формуле; случай [DForall] использует
    коммутирование с переименованием связанных имён. *)
Lemma bridge_solution_pure_guard : forall B
    (d : PureFormulas.clause B) (a : PureFormulas.goal B) sig,
  solution_clause sig (RG.pure_guard a d) =
  RG.pure_guard (solution_goal sig a) (solution_clause sig d).
Proof.
  intros B d; induction d as [B0 p t|B0 b p t|B0 body IH|B0 d1 IH1 d2 IH2];
    intros a sig; simpl.
  - reflexivity.
  - reflexivity.
  - now rewrite IH, (proj1 bridge_solution_guard_rename).
  - now rewrite IH1, IH2.
Qed.

(** Подстановка решения проходит через весь закон [law]: образ закона есть
    закон образов посылки и заключения. *)
Lemma bridge_solution_law : forall n B
    (a : PureFormulas.goal (RF.binders n B))
    (d : PureFormulas.clause (RF.binders n B)) sig,
  solution_clause sig (RT.law n a d) =
  RT.law n (solution_goal sig a) (solution_clause sig d).
Proof.
  intros n B a d sig. unfold RT.law.
  rewrite bridge_solution_guard_close, bridge_solution_pure_guard.
  reflexivity.
Qed.

(** Перевод коммутирует с подстановкой логических переменных для целей и
    программных формул. Взаимная индукция сводит термовые листья к
    определению, а случай [GRule] использует [bridge_solution_law]. *)
Lemma bridge_translate_sigma_subst :
  (forall B (g : RF.goal B), forall sig : variable -> runtime_term,
    RT.translate_goal (RD.sigma_subst_goal sig g) =
    solution_goal sig (RT.translate_goal g)) /\
  (forall B (d : RF.clause B), forall sig : variable -> runtime_term,
    RT.translate_clause (RD.sigma_subst_clause sig d) =
    solution_clause sig (RT.translate_clause d)).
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
  - now rewrite H, H0, H1, H2, bridge_solution_law.
  - reflexivity.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Согласованность перевода с нормализацией: перевод нормализованной
    формулы есть [solution] канонической подстановки от перевода.
    Композиция двух предыдущих результатов. *)
Lemma bridge_translate_norm_goal : forall B (g : RF.goal B) s S,
  RT.translate_goal (RP.norm_goal s S g) =
  solution_goal (normal_substitution s S) (RT.translate_goal g).
Proof.
  intros B g s S.
  rewrite (proj1 bridge_norm_sigma_subst).
  exact (proj1 bridge_translate_sigma_subst B g (normal_substitution s S)).
Qed.

(** Аналогичное согласование перевода и нормализации программной формулы. *)
Lemma bridge_translate_norm_clause : forall B (d : RF.clause B) s S,
  RT.translate_clause (RP.norm_clause s S d) =
  solution_clause (normal_substitution s S) (RT.translate_clause d).
Proof.
  intros B d s S.
  rewrite (proj2 bridge_norm_sigma_subst).
  exact (proj2 bridge_translate_sigma_subst B d (normal_substitution s S)).
Qed.

(** ** Открытие связанных имён и листья нормальных форм

    Раскрытие терма лексическим окружением после синтаксического
    открытия внешнего связанного имени совпадает с раскрытием исходной
    терма расширенным окружением: заменяемый лист [BVar None] в обоих
    случаях даёт [w]. Термовый случай — индукция по терму. *)

(** Индукция по терму: для нового связанного имени используется
    неизменность вложенного runtime-терма при инстанцировании. *)
Lemma bridge_instantiate_open_term : forall B (env : environment B)
    (w : runtime_term) (u : term (option B)),
  instantiate env (RI.rename_open_term (fun x => x) w u) =
  instantiate (extend_environment w env) u.
Proof.
  intros B env w u; induction u as [x|x|b|c|a IHa b0 IHb]; simpl.
  - reflexivity.
  - reflexivity.
  - destruct b as [b'|].
    + reflexivity.
    + apply instantiate_lift_runtime.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** ** Свобода листьев нормальных форм

    Нормальная форма не содержит связанных логических листьев: всякий
    [LVar z], оставшийся в нормальной форме, свободен в хранилище.
    Индукция по выводу [normal]; случай переменной — [walk_variable_free]. *)
Lemma bridge_normal_leaf_free : forall s t u,
  normal s t u ->
  forall z, occurs z u -> StoreImpl.lookup z s = None.
Proof.
  intros s t u N; induction N; intros z O.
  - inversion O; subst. exact (walk_variable_free _ _ _ H).
  - inversion O.
  - inversion O.
  - inversion O; subst; auto.
Qed.

(** Применение канонической нормальной подстановки тождественно на
    термах, все логические листья которых свободны в хранилище: свободный
    лист [LVar z] есть собственная нормальная форма по [Walk_free] и
    единственности нормализации. Индукция по терму. *)
Lemma bridge_instance_normal_fixed : forall s S u,
  (forall z, occurs z u -> StoreImpl.lookup z s = None) ->
  instance (normal_substitution s S) u = u.
Proof.
  intros s S u; induction u as [x|x|z|c|a IHa b0 IHb]; intros F; simpl.
  - pose proof (F x (Occurs_variable x)) as Free.
    apply (normal_deterministic s (LVar x)
      (normal_substitution s S x) (LVar x)).
    + exact (normal_substitution_correct s S x).
    + apply Normal_variable, Walk_free, Free.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - rewrite (IHa (fun y O => F y (Occurs_left y a b0 O))),
      (IHb (fun y O => F y (Occurs_right y a b0 O))).
    reflexivity.
Qed.

(** ** Корректность производного замыкания в чистом контексте

    Чистое замыкание производной программной формулы [derive_ctx]
    корректно при перечисленных ниже условиях. Явно требуются
    ограниченность и корректность области видимости хранилища ответа,
    инвариант образов [sigma], корректность окружения и открытого
    заключения, а также граница [next_id s + n <= bound]. Лемма принимает
    и равенство результата [prepare], но доказательство использует
    непосредственно указанные инварианты: [derive_wf] устанавливает
    корректность формулы, а [translate_wf] переносит её на чистый образ. *)
Lemma bridge_derived_pure_wf : forall B level (s out : state)
    (S : store_normalizes (store s)) (S_out : store_normalizes (store out))
    (env : environment B) (ctx : RF.context)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (bound : nat),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, out) ->
  store_below bound (store out) ->
  scoped_store (store out) ->
  RD.store_wf_invariant bound level sigma ->
  next_id s + n <= bound ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RF.clause_wf (next_id s + n) level d' ->
  PureFormulas.closure_wf bound level
    {| PureFormulas.closure_binders := B;
       PureFormulas.closure_clause :=
         RT.translate_clause (RD.derive_ctx out S_out env q a' d' vs sigma ctx);
       PureFormulas.closure_env := env |}.
Proof.
  intros B level s out S S_out env ctx q n a d vs a' d' sigma bound
    P SB SS HSigma Next EnvW D'W.
  assert (Le : next_id s <= bound) by lia.
  split.
  - intros x. eapply PureFormulas.runtime_wf_mono.
    + exact Le.
    + apply le_n.
    + exact (EnvW x).
  - eapply (proj2 (RT.translate_wf)).
    eapply (RD.derive_wf B out S_out env q a' d' vs sigma
      (RD.context_free_support (store out) S_out ctx) bound level SB SS HSigma).
    eapply (proj2 RF.formulas_wf_mono).
    + exact Next.
    + apply le_n.
    + exact D'W.
Qed.
