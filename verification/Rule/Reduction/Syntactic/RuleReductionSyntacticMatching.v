From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleInstantiation
  Rule.Preparation.RulePreparation.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module M := Matching.Matching.
Module MS := Matching.MatchingSoundness.

(** * Синтаксическое равенство сопоставления в чистых формулах

    Исходный факт этого слоя —
    [RulePreparation.prepare_match_image]: если подготовка правила при
    нормализуемом текущем хранилище завершается успешно, то полные
    закрытые нормализованные формулы равны после подстановки. Для
    поддерживаемого частичным чтением фрагмента из этого следует
    синтаксическое равенство деревьев

      [tree_instance (match_image vs sigma)
         (tree_map_term (norm_term (store s) S) ta)
       = tree_map_term (norm_term (store s) S) tq],

    где [ta] и [tq] — деревья открытой посылки и запроса, полученные
    [inst_tree] в окружении [env]. Здесь [sigma] — хранилище сопоставления,
    [vs] — список имён логических переменных, разрешённых для связывания,
    [match_image] — выборочное чтение этого хранилища по списку [vs], а
    [norm_term] нормализует листья текущим хранилищем [store s], не [sigma].

    Здесь это равенство переносится на чистые формулы [PureFormulas]:
    вводится структурное чтение дерева как чистого фрагмента
    ([tree_to_goal]), поднятие нормализации термов на чистые формулы
    ([solution_goal] с нормальной подстановкой) и синтаксическое
    инстанцирование чистых формул
    лексическим окружением ([inst_pure]). Из успешного частичного чтения
    получается удобная форма

      [solution_goal (match_image vs sigma) (solution_goal theta Ga)
         = solution_goal theta Gq],

    где [Gq] и [Ga] — образы [translate_goal q] и [translate_goal a'] при
    инстанцировании окружением, [theta] — нормальная подстановка хранилища
    [store s], а [match_image vs sigma] применяется только к нормализованному
    образу посылки. Это равенство синтаксических формул, а
    не утверждение об их истинности в модели или выводимости секвенции:
    семантика правила [GRule] и свойства производной программной формулы
    [derive_ctx] здесь не рассматриваются.

    Существенные ограничения результата:

    - равенство формулируется именно с нормализацией и с [match_image];
      равенство нормализованных деревьев само по себе не влечёт равенства
      исходных ([tests.RuleSyntacticMatchingExamples.unnormalized_form_fails]); этот контрпример не предъявляет
      успешную подготовку правила;
    - читать [sigma] как «обычную подстановку на всех переменных» можно лишь
      при доказанном доменном ограничении: [match_image] совпадает с обычным
      чтением хранилища на всех переменных, если домен [sigma] лежит в [vs]
      ([match_image_reads_store]);
    - в свободном случае (сопоставление ничего не связало, [sigma = empty])
      подстановка не нужна: равенство сводится к [norm Ga = norm Gq]
      ([prepare_pure_match_empty_sigma]);
    - нормализация и подстановка в общем случае не коммутируют
       ([tests.RuleSyntacticMatchingExamples.norm_instance_do_not_commute]),
       поэтому их перестановка без дополнительных условий не утверждается; в общей
      теореме подстановка применяется именно к нормализованному образу.

    Ни аксиом, ни [FE], ни [Eqdep], ни [proof_irrelevance] не используется. *)

(** ** 1. Чтение дерева как чистой формулы

    Дерево [goal_tree Empty_set] поддерживаемого фрагмента читается как
    чистая цель [PureFormulas.goal Empty_set] конструктор в конструктор:
    runtime-термы в листьях не меняются. В частности, равенство деревьев
    влечёт равенство их прочтений как чистых формул. *)

Definition tree_to_goal
    : RP.goal_tree Empty_set -> PureFormulas.goal Empty_set :=
  RP.goal_tree_fold
    PureFormulas.GAtom PureFormulas.GEq PureFormulas.GTrue PureFormulas.GFalse
    PureFormulas.GAnd PureFormulas.GOr.

(** ** 2. Нормализация листьев чистой формулы

    [solution_goal] и [solution_clause] с [normal_substitution s S]
    сохраняют конструкторы чистых формул, включая кванторы и импликации.
    На термовых листьях это тот же [solution_term], что и в [RP.norm_term]:
    связанные и eigen-переменные не меняются. *)

(** Нормализация листьев дерева коммутирует с чтением дерева как чистой
    формулы: для любого нормализуемого хранилища обе стороны применяют
    одну и ту же нормализацию к каждому runtime-терму в дереве. *)
Lemma tree_goal_norm : forall (s : StoreImpl.t) (S : store_normalizes s)
    (x : RP.goal_tree Empty_set),
  tree_to_goal (RP.tree_map_term (RP.norm_term s S) x) =
  solution_goal (normal_substitution s S) (tree_to_goal x).
Proof.
  unfold tree_to_goal, RP.tree_map_term.
  intros s S x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2]; simpl; try reflexivity.
  - now rewrite IH1, IH2.
  - now rewrite IH1, IH2.
Qed.

(** Применение подстановки к листьям дерева коммутирует со стандартным
    применением той же подстановки к чистой формуле: на листьях
    [subst_logical rho] и [solution_term rho] совпадают
    ([solution_term_runtime]). *)
Lemma tree_goal_solution : forall (rho : variable -> runtime_term)
    (x : RP.goal_tree Empty_set),
  tree_to_goal (RP.tree_instance rho x) =
  solution_goal rho (tree_to_goal x).
Proof.
  unfold tree_to_goal, RP.tree_instance, RP.tree_map_term.
  intros rho x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2]; simpl.
  - f_equal. symmetry. apply solution_term_runtime.
  - f_equal; symmetry; apply solution_term_runtime.
  - reflexivity.
  - reflexivity.
  - now rewrite IH1, IH2.
  - now rewrite IH1, IH2.
Qed.

(** ** 3. Синтаксическое инстанцирование чистых формул окружением

    [inst_pure env g] повторяет вычисление [inst_tree env g], но на чистых
    формулах: листья раскрываются [apply_bound_env env], конструкторы фрагмента
    сохраняются, а кванторы и импликации отклоняются ([None]). Сам [GRule]
    не является конструктором чистой цели; его перевод содержит конструкцию
    вне поддерживаемого фрагмента. Когда [inst_tree] успешно строит дерево
    исходной цели, [inst_pure] для перевода этой цели возвращает чтение
    дерева как формулы. Обратный мост [inst_pure_tree_closed] ниже требует
    успешного чтения чистого перевода исходной Rule-цели в том же окружении
    и предъявляет соответствующее дерево и полное закрытие этой цели. *)

Fixpoint inst_pure {B} (env : environment B) (g : PureFormulas.goal B)
    : option (PureFormulas.goal Empty_set) :=
  (match g in PureFormulas.goal B0
   return environment B0 -> option (PureFormulas.goal Empty_set) with
   | PureFormulas.GAtom p t => fun e =>
       Some (PureFormulas.GAtom p (apply_bound_env e t))
   | PureFormulas.GEq a b => fun e =>
       Some (PureFormulas.GEq (apply_bound_env e a) (apply_bound_env e b))
   | PureFormulas.GTrue => fun _ => Some PureFormulas.GTrue
   | PureFormulas.GFalse => fun _ => Some PureFormulas.GFalse
   | PureFormulas.GAnd a b => fun e =>
       match inst_pure e a, inst_pure e b with
       | Some a', Some b' => Some (PureFormulas.GAnd a' b')
       | _, _ => None
       end
   | PureFormulas.GOr a b => fun e =>
       match inst_pure e a, inst_pure e b with
       | Some a', Some b' => Some (PureFormulas.GOr a' b')
       | _, _ => None
       end
   | PureFormulas.GExists _ => fun _ => None
   | PureFormulas.GForall _ => fun _ => None
   | PureFormulas.GImplies _ _ => fun _ => None
   end) env.

(** Вложение дерева в полный синтаксис сохраняет все его листья. *)
Definition tree_to_rule : RP.goal_tree Empty_set -> RF.goal Empty_set :=
  RP.goal_tree_fold RF.GAtom RF.GEq RF.GTrue RF.GFalse RF.GAnd RF.GOr.

(** Закрытие одного терма совпадает с обычным инстанцированием. *)
Lemma subst_binders_instantiate : forall B (env : environment B) (t : term B),
  RP.subst_binders_term env t = apply_bound_env env t.
Proof.
  unfold RP.subst_binders_term.
  intros B env t; induction t; simpl; congruence.
Qed.

(** Если частичное чтение чистого перевода определено, оно соответствует
    дереву и полному закрытию исходной формулы. Это лишь совместимость
    старого интерфейса; полный matcher не ограничен данным фрагментом. *)
Lemma inst_pure_tree_closed :
  (forall B (g : RF.goal B) env G,
    inst_pure env (RT.translate_goal g) = Some G ->
    exists t, RP.inst_tree env g = Some t /\
      tree_to_goal t = G /\ RP.close_goal env g = tree_to_rule t) /\
  (forall B (d : RF.clause B), True).
Proof.
  apply (RF.formula_mutual_ind
    (fun B (g : RF.goal B) => forall env G,
      inst_pure env (RT.translate_goal g) = Some G ->
      exists t, RP.inst_tree env g = Some t /\
        tree_to_goal t = G /\ RP.close_goal env g = tree_to_rule t)
    (fun B (d : RF.clause B) => True)).
  - intros B p u env G H. simpl in H. inversion H; subst G.
    exists (RP.GTAtom p (apply_bound_env env u)). repeat split; simpl.
    unfold RP.close_goal; simpl. now rewrite subst_binders_instantiate.
  - intros B a b env G H. simpl in H. inversion H; subst G.
    exists (RP.GTEq (apply_bound_env env a) (apply_bound_env env b)).
    repeat split; simpl.
    unfold RP.close_goal; simpl. now rewrite !subst_binders_instantiate.
  - intros B env G H. simpl in H. inversion H; subst G.
    exists RP.GTTrue. repeat split; reflexivity.
  - intros B env G H. simpl in H. inversion H; subst G.
    exists RP.GTFalse. repeat split; reflexivity.
  - intros B a IHa b IHb env G H. simpl in H.
    destruct (inst_pure env (RT.translate_goal a)) as [ga|] eqn:A;
      try discriminate.
    destruct (inst_pure env (RT.translate_goal b)) as [gb|] eqn:C;
      try discriminate.
    inversion H; subst G.
    destruct (IHa env ga A) as [ta [Ta [Ea Ca]]].
    destruct (IHb env gb C) as [tb [Tb [Eb Cb]]].
    exists (RP.GTAnd ta tb). split.
    + simpl. now rewrite Ta, Tb.
    + split.
      * change (tree_to_goal (RP.GTAnd ta tb)) with
          (PureFormulas.GAnd (tree_to_goal ta) (tree_to_goal tb)).
        now rewrite Ea, Eb.
      * unfold RP.close_goal in *. simpl.
        change (tree_to_rule (RP.GTAnd ta tb)) with
          (RF.GAnd (tree_to_rule ta) (tree_to_rule tb)).
        now rewrite Ca, Cb.
  - intros B a IHa b IHb env G H. simpl in H.
    destruct (inst_pure env (RT.translate_goal a)) as [ga|] eqn:A;
      try discriminate.
    destruct (inst_pure env (RT.translate_goal b)) as [gb|] eqn:C;
      try discriminate.
    inversion H; subst G.
    destruct (IHa env ga A) as [ta [Ta [Ea Ca]]].
    destruct (IHb env gb C) as [tb [Tb [Eb Cb]]].
    exists (RP.GTOr ta tb). split.
    + simpl. now rewrite Ta, Tb.
    + split.
      * change (tree_to_goal (RP.GTOr ta tb)) with
          (PureFormulas.GOr (tree_to_goal ta) (tree_to_goal tb)).
        now rewrite Ea, Eb.
      * unfold RP.close_goal in *. simpl.
        change (tree_to_rule (RP.GTOr ta tb)) with
          (RF.GOr (tree_to_rule ta) (tree_to_rule tb)).
        now rewrite Ca, Cb.
  - intros B a IH env G H; simpl in H; discriminate.
  - intros B a IH env G H; simpl in H; discriminate.
  - intros B d IHd a IHa env G H; simpl in H; discriminate.
  - intros B q IHq n a IHa d IHd k IHk env G H; simpl in H.
    destruct (inst_pure env (RT.translate_goal q)); discriminate.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
Qed.

(** Нормализация дерева согласована с нормализацией полного вложения. *)
Lemma tree_rule_norm : forall s S t,
  RP.norm_goal s S (tree_to_rule t) =
  tree_to_rule (RP.tree_map_term (RP.norm_term s S) t).
Proof.
  unfold RP.norm_goal, RP.norm_term, tree_to_rule, RP.tree_map_term.
  intros s S t; induction t; simpl; try reflexivity; congruence.
Qed.

(** Подстановка runtime-образов согласована с полным вложением дерева. *)
Lemma tree_rule_solution : forall rho t,
  RuleMatchingSyntaxFormulas.sigma_subst_goal rho (tree_to_rule t) =
  tree_to_rule (RP.tree_instance rho t).
Proof.
  unfold tree_to_rule, RP.tree_instance, RP.tree_map_term.
  intros rho t; induction t; simpl; rewrite ?solution_term_runtime;
    congruence.
Qed.

(** Чистый перевод полного вложения дерева возвращает его чистое чтение. *)
Lemma tree_rule_translate : forall t,
  RT.translate_goal (tree_to_rule t) = tree_to_goal t.
Proof.
  unfold tree_to_rule, tree_to_goal.
  intros t; induction t; simpl; congruence.
Qed.

(** ** 4. Домен сопоставления и чтение сигмы

    При успешной подготовке всякий ключ, для которого [lookup] в [sigma]
    возвращает связь, принадлежит списку имён [vs] ([prepare_spec]).
    [match_image] читает хранилище только по именам из этого списка и
    оставляет остальные логические переменные без изменения. Поэтому при
    указанном ограничении домена оно совпадает с [store_lookup_instance]. *)

(** Вне списка разрешённых имён считывающая подстановка возвращает ту же
    логическую переменную независимо от содержимого хранилища. *)
Lemma match_image_outside : forall bindable (out : StoreImpl.t) x,
  ~ In x bindable -> M.match_image bindable out x = LVar x.
Proof.
  intros bindable out x H. unfold M.match_image.
  destruct (in_dec variable_eq_dec x bindable) as [X|X].
  - exfalso. exact (H X).
  - reflexivity.
Qed.

(** При доменном ограничении [домен out ⊆ bindable] выборочное чтение
    совпадает с обычным чтением хранилища на всех переменных: на выделенных
    обе операции читают [lookup], а вне выделенных связей нет вовсе. *)
Lemma match_image_reads_store : forall bindable (out : StoreImpl.t),
  (forall x t, StoreImpl.lookup x out = Some t -> In x bindable) ->
  forall x, M.match_image bindable out x = store_lookup_instance out x.
Proof.
  intros bindable out Dom x. unfold M.match_image, store_lookup_instance.
  destruct (in_dec variable_eq_dec x bindable) as [X|X].
  - destruct (StoreImpl.lookup x out) as [t|] eqn:L; reflexivity.
  - destruct (StoreImpl.lookup x out) as [t|] eqn:L.
    + exfalso. exact (X (Dom x t L)).
    + reflexivity.
Qed.

(** Домен сопоставления успешной подготовки: всякая связь [sigma] касается
    выделенной переменной. *)
Corollary prepare_sigma_domain : forall B (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  forall x t, StoreImpl.lookup x sigma = Some t -> In x vs.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' H x t L.
  destruct (RP.prepare_spec B level s S env q n a d vs a' d' sigma s' H)
    as [_ [_ [_ [_ [Dom _]]]]].
  exact (Dom x t L).
Qed.

(** ** 5. Равенство частично прочитанных чистых формул

    Равенство полных формул после успешной подготовки предоставляется
    [RP.prepare_match_image]. Следствие ниже связывает его с частичным
    чтением [inst_pure], если оба результата этого чтения определены. *)

(** Если успешная подготовка и результаты обоих вызовов [inst_pure] уже
    заданы, то равенство непосредственно относится к указанным [Gq] и [Ga]:
    единственность результатов следует из функциональности [inst_pure]. *)
Corollary prepare_pure_match_image_flat : forall B (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state)
    (Gq Ga : PureFormulas.goal Empty_set),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  inst_pure env (RT.translate_goal q) = Some Gq ->
  inst_pure env (RT.translate_goal a') = Some Ga ->
  solution_goal (M.match_image vs sigma)
    (solution_goal (normal_substitution (store s) S) Ga) =
  solution_goal (normal_substitution (store s) S) Gq.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' Gq Ga Prep Q A.
  destruct (proj1 inst_pure_tree_closed B q env Gq Q)
    as [tq [Tq [Eq Cq]]].
  destruct (proj1 inst_pure_tree_closed B a' env Ga A)
    as [ta [Ta [Ea Ca]]].
  pose proof (RP.prepare_match_image B level s S env q n a d
    vs a' d' sigma s' Prep) as Match.
  rewrite Ca, Cq, !tree_rule_norm, tree_rule_solution in Match.
  pose proof (f_equal (@RT.translate_goal Empty_set) Match) as Translated.
  rewrite !tree_rule_translate, tree_goal_solution, !tree_goal_norm,
    Ea, Eq in Translated.
  exact Translated.
Qed.

(** ** 6. Свободный случай: подстановка не нужна

    Если сопоставление ничего не связало ([sigma = empty]), то
    [match_image vs sigma] тождественна и равенство сводится к равенству
    нормализованных чистых формул. При этом пустота [sigma] не означает, что
    текущее хранилище [store s] пусто или что нормализацию можно опустить. *)

(** Применение подстановки, тождественной на вхождениях дерева,
    тождественно. *)
Lemma tree_instance_identity : forall (rho : variable -> runtime_term)
    (x : RP.goal_tree Empty_set),
  (forall v, RP.tree_occurs v x -> rho v = LVar v) ->
  RP.tree_instance rho x = x.
Proof.
  intros rho x H.
  transitivity (RP.tree_instance (fun v => LVar v) x).
  - exact (RP.tree_instance_agree rho (fun v => LVar v) x H).
  - clear H. unfold RP.tree_instance, RP.tree_map_term.
    induction x; simpl; try reflexivity;
      f_equal; auto using subst_logical_identity.
Qed.

(** Чтение пустого хранилища тождественно. *)
Lemma match_image_empty : forall bindable x,
  M.match_image bindable StoreImpl.empty x = LVar x.
Proof.
  intros bindable x. unfold M.match_image.
  destruct (in_dec variable_eq_dec x bindable) as [X|X]; simpl.
  - rewrite StoreImpl.lookup_empty. reflexivity.
  - reflexivity.
Qed.

(** Поточечно тождественная подстановка сохраняет термы и чистые формулы,
    в том числе под всеми связующими конструкциями. *)
Lemma pure_solution_pointwise_identity : forall rho,
  (forall x, rho x = LVar x) ->
  (forall B (g : PureFormulas.goal B), solution_goal rho g = g) /\
  (forall B (d : PureFormulas.clause B), solution_clause rho d = d).
Proof.
  intros rho Id.
  assert (Term : forall B (t : term B), solution_term rho t = t).
  { intros B t; induction t; simpl; try rewrite Id; simpl; congruence. }
  apply PureFormulas.formula_mutual_ind; simpl; intros;
    rewrite ?Term; congruence.
Qed.

(** Свободный случай общей теоремы: при [sigma = empty] равенство чистых
    формул не требует применения [match_image]. *)
Corollary prepare_pure_match_empty_sigma : forall B (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (s' : state) (Gq Ga : PureFormulas.goal Empty_set),
  RP.prepare level s S env q n a d = Some (vs, a', d', StoreImpl.empty, s') ->
  inst_pure env (RT.translate_goal q) = Some Gq ->
  inst_pure env (RT.translate_goal a') = Some Ga ->
  solution_goal (normal_substitution (store s) S) Ga =
  solution_goal (normal_substitution (store s) S) Gq.
Proof.
  intros B level s S env q n a d vs a' d' s' Gq Ga P Q A.
  pose proof (prepare_pure_match_image_flat B level s S env q n a d
    vs a' d' StoreImpl.empty s' Gq Ga P Q A) as E.
  rewrite (proj1 (pure_solution_pointwise_identity
    (M.match_image vs StoreImpl.empty) (match_image_empty vs)) _ _) in E.
  exact E.
Qed.

(** Формульное равенство описывает результат подготовки. Его можно
    переносить между связанными состояниями, не отождествляя это
    равенство с истинностью секвенции или с корректностью поиска. *)
