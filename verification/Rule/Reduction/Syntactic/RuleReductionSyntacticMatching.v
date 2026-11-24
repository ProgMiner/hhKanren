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
    ([goal_map_norm]), синтаксическое инстанцирование чистых формул
    лексическим окружением ([inst_pure]) и доказывается, что успешному
    [inst_tree] соответствует чтение его результата ([inst_tree_inst_pure]).
    В результате
    получается удобная форма

      [solution_goal (match_image vs sigma) (goal_map_norm Ga)
         = goal_map_norm Gq],

    где [Gq] и [Ga] — образы [translate_goal q] и [translate_goal a'] при
    инстанцировании окружением, [goal_map_norm] — нормализация листьев
    хранилищем [store s], а [solution_goal] применяет подстановку только к
    нормализованному образу посылки. Это равенство синтаксических формул, а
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
      ([match_image_reads_store], [prepare_match_image_store_read]);
    - в свободном случае (сопоставление ничего не связало, [sigma = empty])
      подстановка не нужна: равенство сводится к [norm Ga = norm Gq]
      ([prepare_pure_match_empty_sigma]);
    - нормализация и подстановка в общем случае не коммутируют
      ([tests.RuleSyntacticMatchingExamples.norm_instance_do_not_commute]), поэтому «перестановка» [solution] и
      [goal_map_norm] без дополнительных условий не утверждается; в общей
      теореме подстановка применяется именно к нормализованному образу.

    Ни аксиом, ни [FE], ни [Eqdep], ни [proof_irrelevance] не используется. *)

(** ** 0. Вспомогательные факты о чистом слое

    [lift_runtime] вкладывает runtime-терм в произвольный тип имён; на самом
    runtime-терме это вложение тождественно. Поэтому стандартная подстановка
    [solution_term] на runtime-термах совпадает с [instance]. *)

(** Вложение runtime-терма в тип термов с пустым типом связанных имён
    возвращает исходный терм. *)
Lemma lift_runtime_id : forall (t : runtime_term), lift_runtime t = t.
Proof.
  intros t; induction t as [x|x|z|c|a IHa b IHb]; simpl; try reflexivity.
  - destruct z.
  - now rewrite IHa, IHb.
Qed.

(** Для любой подстановки логических переменных стандартная операция
    [solution_term] на runtime-терме совпадает с [instance]. *)
Lemma solution_term_runtime : forall (rho : variable -> runtime_term)
    (t : runtime_term),
  solution_term rho t = instance rho t.
Proof.
  intros rho t; induction t as [x|x|z|c|a IHa b IHb]; simpl;
    unfold instance; simpl; try reflexivity.
  - rewrite lift_runtime_id. reflexivity.
  - destruct z.
  - now rewrite IHa, IHb.
Qed.

(** ** 1. Чтение дерева как чистой формулы

    Дерево [goal_tree Empty_set] поддерживаемого фрагмента читается как
    чистая цель [PureFormulas.goal Empty_set] конструктор в конструктор:
    runtime-термы в листьях не меняются. В частности, равенство деревьев
    влечёт равенство их прочтений как чистых формул. *)

Fixpoint tree_to_goal (x : RP.goal_tree Empty_set)
    : PureFormulas.goal Empty_set :=
  match x with
  | RP.GTAtom p t => PureFormulas.GAtom p t
  | RP.GTEq a b => PureFormulas.GEq a b
  | RP.GTTrue => PureFormulas.GTrue
  | RP.GTFalse => PureFormulas.GFalse
  | RP.GTAnd x1 x2 => PureFormulas.GAnd (tree_to_goal x1) (tree_to_goal x2)
  | RP.GTOr x1 x2 => PureFormulas.GOr (tree_to_goal x1) (tree_to_goal x2)
  end.

(** ** 2. Нормализация листьев чистой формулы

    [goal_map_norm s S g] применяет [norm_term s S] к терму каждого
    атома и каждого равенства и рекурсивно проходит связки, кванторы,
    импликации и программные формулы. Это структурный аналог
    [RulePreparation.norm_goal]/[RulePreparation.norm_clause] для чистого синтаксиса:
    связанные переменные [norm_term] не трогает, как и eigen-переменные;
    нормализуются логические переменные согласно хранилищу. Для переноса
    равенства сопоставления используется только фрагмент атомов, равенств,
    констант истины и лжи, конъюнкции и дизъюнкции, хотя функция определена
    на всём чистом синтаксисе. *)

Fixpoint goal_map_norm {B} (s : StoreImpl.t) (S : store_normalizes s)
    (g : PureFormulas.goal B) : PureFormulas.goal B :=
  match g with
  | PureFormulas.GAtom p t => PureFormulas.GAtom p (RP.norm_term s S t)
  | PureFormulas.GEq a b =>
      PureFormulas.GEq (RP.norm_term s S a) (RP.norm_term s S b)
  | PureFormulas.GTrue => PureFormulas.GTrue
  | PureFormulas.GFalse => PureFormulas.GFalse
  | PureFormulas.GAnd a b =>
      PureFormulas.GAnd (goal_map_norm s S a) (goal_map_norm s S b)
  | PureFormulas.GOr a b =>
      PureFormulas.GOr (goal_map_norm s S a) (goal_map_norm s S b)
  | PureFormulas.GExists a => PureFormulas.GExists (goal_map_norm s S a)
  | PureFormulas.GForall a => PureFormulas.GForall (goal_map_norm s S a)
  | PureFormulas.GImplies c a =>
      PureFormulas.GImplies (clause_map_norm s S c) (goal_map_norm s S a)
  end
(** Нормализация программной формулы обрабатывает её термы и рекурсивно
    нормализует входящие в неё цели и программные формулы. *)
with clause_map_norm {B} (s : StoreImpl.t) (S : store_normalizes s)
    (c : PureFormulas.clause B) : PureFormulas.clause B :=
  match c with
  | PureFormulas.DAtom p t => PureFormulas.DAtom p (RP.norm_term s S t)
  | PureFormulas.DImplies g p t =>
      PureFormulas.DImplies (goal_map_norm s S g) p (RP.norm_term s S t)
  | PureFormulas.DForall d => PureFormulas.DForall (clause_map_norm s S d)
  | PureFormulas.DAnd d e =>
      PureFormulas.DAnd (clause_map_norm s S d) (clause_map_norm s S e)
  end.

(** Нормализация листьев дерева коммутирует с чтением дерева как чистой
    формулы: для любого нормализуемого хранилища обе стороны применяют
    одну и ту же нормализацию к каждому runtime-терму в дереве. *)
Lemma tree_goal_norm : forall (s : StoreImpl.t) (S : store_normalizes s)
    (x : RP.goal_tree Empty_set),
  tree_to_goal (RP.tree_map_term (RP.norm_term s S) x) =
  goal_map_norm s S (tree_to_goal x).
Proof.
  intros s S x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2]; simpl; try reflexivity.
  - now rewrite IH1, IH2.
  - now rewrite IH1, IH2.
Qed.

(** Применение подстановки к листьям дерева коммутирует со стандартным
    применением той же подстановки к чистой формуле: на листьях
    [instance rho] и [solution_term rho] совпадают
    ([solution_term_runtime]). *)
Lemma tree_goal_solution : forall (rho : variable -> runtime_term)
    (x : RP.goal_tree Empty_set),
  tree_to_goal (RP.tree_instance rho x) =
  solution_goal rho (tree_to_goal x).
Proof.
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
    формулах: листья раскрываются [instantiate env], конструкторы фрагмента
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
       Some (PureFormulas.GAtom p (instantiate e t))
   | PureFormulas.GEq a b => fun e =>
       Some (PureFormulas.GEq (instantiate e a) (instantiate e b))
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

(** Если [inst_tree] вернул дерево [t], то [inst_pure] от перевода той же
    цели в том же окружении возвращает [tree_to_goal t]. Вторая компонента
    утверждения для программных формул есть [True]; она служит предикатом
    совместной индукции и не утверждает соответствия для этих формул. *)
Theorem inst_tree_inst_pure_both :
  (forall B (g : RF.goal B) (env : environment B)
      (t : RP.goal_tree Empty_set),
     RP.inst_tree env g = Some t ->
     inst_pure env (RT.translate_goal g) = Some (tree_to_goal t)) /\
  (forall B (d : RF.clause B), True).
Proof.
  apply (RF.formula_mutual_ind
    (fun B (g : RF.goal B) =>
       forall (env : environment B) (t : RP.goal_tree Empty_set),
         RP.inst_tree env g = Some t ->
         inst_pure env (RT.translate_goal g) = Some (tree_to_goal t))
    (fun B (d : RF.clause B) => True)).
  - intros B0 n u env t I. simpl in I |- *. injection I as <-. reflexivity.
  - intros B0 a b env t I. simpl in I |- *. injection I as <-. reflexivity.
  - intros B0 env t I. simpl in I |- *. injection I as <-. reflexivity.
  - intros B0 env t I. simpl in I |- *. injection I as <-. reflexivity.
  - intros B0 a Ha b Hb env t I. simpl in I |- *.
    destruct (RP.inst_tree env a) as [ta|] eqn:Ea; [|discriminate].
    destruct (RP.inst_tree env b) as [tb|] eqn:Eb; [|discriminate].
    injection I as <-.
    rewrite (Ha env ta Ea), (Hb env tb Eb). reflexivity.
  - intros B0 a Ha b Hb env t I. simpl in I |- *.
    destruct (RP.inst_tree env a) as [ta|] eqn:Ea; [|discriminate].
    destruct (RP.inst_tree env b) as [tb|] eqn:Eb; [|discriminate].
    injection I as <-.
    rewrite (Ha env ta Ea), (Hb env tb Eb). reflexivity.
  - intros B0 a Ha env t I. simpl in I |- *. discriminate I.
  - intros B0 a Ha env t I. simpl in I |- *. discriminate I.
  - intros B0 d Hd a Ha env t I. simpl in I |- *. discriminate I.
  - intros B0 q Hq n a Ha d Hd k Hk env t I. simpl in I |- *. discriminate I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
Qed.

(** Целевая компонента предыдущей теоремы: успешное построение дерева
    определяет результат инстанцирования перевода цели. *)
Corollary inst_tree_inst_pure : forall B (env : environment B)
    (g : RF.goal B) (t : RP.goal_tree Empty_set),
  RP.inst_tree env g = Some t ->
  inst_pure env (RT.translate_goal g) = Some (tree_to_goal t).
Proof.
  intros B env g t I. exact (proj1 inst_tree_inst_pure_both B g env t I).
Qed.

(** Вложение дерева в полный синтаксис сохраняет все его листья. *)
Fixpoint tree_to_rule (t : RP.goal_tree Empty_set) : RF.goal Empty_set :=
  match t with
  | RP.GTAtom p u => RF.GAtom p u
  | RP.GTEq a b => RF.GEq a b
  | RP.GTTrue => RF.GTrue
  | RP.GTFalse => RF.GFalse
  | RP.GTAnd a b => RF.GAnd (tree_to_rule a) (tree_to_rule b)
  | RP.GTOr a b => RF.GOr (tree_to_rule a) (tree_to_rule b)
  end.

(** Закрытие одного терма совпадает с обычным инстанцированием. *)
Lemma subst_binders_instantiate : forall B (env : environment B) (t : term B),
  RP.subst_binders_term env t = instantiate env t.
Proof.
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
    exists (RP.GTAtom p (instantiate env u)). repeat split; simpl.
    unfold RP.close_goal; simpl. now rewrite subst_binders_instantiate.
  - intros B a b env G H. simpl in H. inversion H; subst G.
    exists (RP.GTEq (instantiate env a) (instantiate env b)).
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
    + split; simpl; [congruence|].
      unfold RP.close_goal in *. simpl. now rewrite Ca, Cb.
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
    + split; simpl; [congruence|].
      unfold RP.close_goal in *. simpl. now rewrite Ca, Cb.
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
  intros s S t; induction t; simpl; congruence.
Qed.

(** Подстановка runtime-образов согласована с полным вложением дерева. *)
Lemma tree_rule_solution : forall rho t,
  RuleMatchingSyntaxFormulas.sigma_subst_goal rho (tree_to_rule t) =
  tree_to_rule (RP.tree_instance rho t).
Proof.
  intros rho t; induction t; simpl; rewrite ?solution_term_runtime;
    congruence.
Qed.

(** Чистый перевод полного вложения дерева возвращает его чистое чтение. *)
Lemma tree_rule_translate : forall t,
  RT.translate_goal (tree_to_rule t) = tree_to_goal t.
Proof. intros t; induction t; simpl; congruence. Qed.

(** ** 4. Домен сопоставления и чтение сигмы

    При успешной подготовке всякий ключ, для которого [lookup] в [sigma]
    возвращает связь, принадлежит списку имён [vs] ([prepare_spec]).
    [match_image] читает хранилище только по именам из этого списка и
    оставляет остальные логические переменные без изменения. Поэтому при
    указанном ограничении домена оно поточечно совпадает с [store_read]. *)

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

(** Одношаговое чтение хранилища как подстановки: результат [lookup], если
    связь есть, иначе сама логическая переменная. Это определение не
    нормализует полученный runtime-терм. *)
Definition store_read (out : StoreImpl.t) (x : variable) : runtime_term :=
  match StoreImpl.lookup x out with
  | Some t => t
  | None => LVar x
  end.

(** При доменном ограничении [домен out ⊆ bindable] выборочное чтение
    совпадает с обычным чтением хранилища на всех переменных: на выделенных
    обе операции читают [lookup], а вне выделенных связей нет вовсе. *)
Lemma match_image_reads_store : forall bindable (out : StoreImpl.t),
  (forall x t, StoreImpl.lookup x out = Some t -> In x bindable) ->
  forall x, M.match_image bindable out x = store_read out x.
Proof.
  intros bindable out Dom x. unfold M.match_image, store_read.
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

(** Итоговая форма чтения: для успешной подготовки [match_image vs sigma]
    есть обычное чтение хранилища [sigma]. *)
Corollary prepare_match_image_store_read : forall B (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  forall x, M.match_image vs sigma x = store_read sigma x.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' H x.
  apply match_image_reads_store.
  exact (prepare_sigma_domain B level s S env q n a d vs a' d' sigma s' H).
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
  solution_goal (M.match_image vs sigma) (goal_map_norm (store s) S Ga) =
  goal_map_norm (store s) S Gq.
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
  rewrite (RP.tree_instance_agree rho (fun v => LVar v) x H).
  induction x as [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2]; simpl.
  - f_equal. apply instance_identity.
  - f_equal; apply instance_identity.
  - reflexivity.
  - reflexivity.
  - f_equal.
    + apply IH1. intros v O. apply H. left. exact O.
    + apply IH2. intros v O. apply H. right. exact O.
  - f_equal.
    + apply IH1. intros v O. apply H. left. exact O.
    + apply IH2. intros v O. apply H. right. exact O.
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
  goal_map_norm (store s) S Ga = goal_map_norm (store s) S Gq.
Proof.
  intros B level s S env q n a d vs a' d' s' Gq Ga P Q A.
  pose proof (prepare_pure_match_image_flat B level s S env q n a d
    vs a' d' StoreImpl.empty s' Gq Ga P Q A) as E.
  rewrite (proj1 (pure_solution_pointwise_identity
    (M.match_image vs StoreImpl.empty) (match_image_empty vs)) _ _) in E.
  exact E.
Qed.

(** ** Отчёт об основаниях

    Формульное равенство подготовки и его частные следствия доказаны без
    аксиом. Общая корректность
    Rule-поиска, истинность секвенции, семантика правила [GRule] и свойства
    производной программной формулы здесь не утверждаются. *)
