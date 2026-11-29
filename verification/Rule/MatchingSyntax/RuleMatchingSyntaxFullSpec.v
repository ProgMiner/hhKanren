From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Matching.Matching
  Rule.RuleFormulas Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.MatchingSyntax.RuleMatchingSyntaxFormulas
  Rule.MatchingSyntax.RuleMatchingSyntaxProjectionProof.

Module RF := RuleFormulas.
Module S := RuleMatchingSyntax.
Module F := RuleMatchingSyntaxFormulas.
Module M := Matching.
Module TS := RuleMatchingSyntaxSoundness.
Module MC := MatchingCompleteness.
Module P := RuleMatchingSyntaxProjections.
Module PP := RuleMatchingSyntaxProjectionProof.

(** * Декларативная спецификация однонаправленного сопоставления

    Здесь равенство формул структурное, а не логическая эквивалентность.
    Позиционное представление связующих имён отождествляет α-варианты;
    оно не отождествляет различные позиции связанных имён. Подстановка
    одновременна и её образы имеют тип [runtime_term], поэтому локальные
    [BVar] не могут попасть в образ и быть захвачены.

    Сначала раскрывается окружение, затем подстановка действует только на
    левую сторону. Обе операции определены для всех конструкторов, включая
    истину, ложь, импликации и все четыре компонента вложенного [GRule].
    Это спецификация синтаксического matching, не унификации и не семантики
    разрешимости целей. *)

(** Подстановка фиксирует все переменные вне разрешённого множества и
    согласуется с видимыми входными записями разрешённых переменных. *)
Definition admissible (xs : list variable) (s : StoreImpl.t)
    (sigma : variable -> runtime_term) : Prop :=
  (forall x, ~ In x xs -> sigma x = LVar x) /\
  (forall x t, In x xs -> StoreImpl.lookup x s = Some t -> sigma x = t).

(** Решение сопоставления целей: раскрываем окружение в обеих формулах
    и требуем, чтобы допустимая подстановка превратила левую в правую. *)
Definition goal_solution {B} (env : environment B) xs s
    (g h : RF.goal B) (sigma : variable -> runtime_term) : Prop :=
  admissible xs s sigma /\
  F.sigma_subst_goal sigma (F.reveal_goal (S.env_opening env) g) =
    F.reveal_goal (S.env_opening env) h.

(** Для программных формул действует то же требование, в том числе
    для формул с кванторами и с вложенными целями. *)
Definition clause_solution {B} (env : environment B) xs s
    (d e : RF.clause B) (sigma : variable -> runtime_term) : Prop :=
  admissible xs s sigma /\
  F.sigma_subst_clause sigma (F.reveal_clause (S.env_opening env) d) =
    F.reveal_clause (S.env_opening env) e.

(** Если подстановка оставляет имя неизменным, всякое его логическое
    вхождение в терме сохраняется. *)
Lemma unchanged_term_occurs : forall B (t : term B) x sigma,
  sigma x = LVar x -> TS.occurs_syntax x t ->
  TS.occurs_syntax x (solution_term sigma t).
Proof.
  intros B t; induction t as [y|y|b|c|a IHa b IHb];
    intros x sigma H O; cbn [TS.occurs_syntax] in O;
    cbn [solution_term TS.occurs_syntax]; try contradiction.
  - subst y. rewrite H. reflexivity.
  - destruct O as [O|O]; [left; eapply IHa|right; eapply IHb];
      eassumption.
Qed.

(** Форма формулы хранит все конструкторы, номера предикатов и длины
    телескопов, но не содержит термов и типов связанных имён. *)
Inductive formula_shape : Type :=
| ShapeAtom : nat -> formula_shape
| ShapeEq : formula_shape
| ShapeTrue : formula_shape
| ShapeFalse : formula_shape
| ShapeAnd : formula_shape -> formula_shape -> formula_shape
| ShapeOr : formula_shape -> formula_shape -> formula_shape
| ShapeExists : formula_shape -> formula_shape
| ShapeForall : formula_shape -> formula_shape
| ShapeImplies : formula_shape -> formula_shape -> formula_shape
| ShapeRule : formula_shape -> nat -> formula_shape -> formula_shape ->
    formula_shape -> formula_shape
| ShapeDAtom : nat -> formula_shape
| ShapeDImplies : formula_shape -> nat -> formula_shape
| ShapeDForall : formula_shape -> formula_shape
| ShapeDAnd : formula_shape -> formula_shape -> formula_shape.

(** Формы целей и программ определяются взаимной структурной рекурсией. *)
Fixpoint goal_shape {B} (g : RF.goal B) : formula_shape :=
  match g with
  | RF.GAtom p _ => ShapeAtom p
  | RF.GEq _ _ => ShapeEq
  | RF.GTrue => ShapeTrue
  | RF.GFalse => ShapeFalse
  | RF.GAnd a b => ShapeAnd (goal_shape a) (goal_shape b)
  | RF.GOr a b => ShapeOr (goal_shape a) (goal_shape b)
  | RF.GExists a => ShapeExists (goal_shape a)
  | RF.GForall a => ShapeForall (goal_shape a)
  | RF.GImplies d a => ShapeImplies (clause_shape d) (goal_shape a)
  | RF.GRule q n a d k =>
      ShapeRule (goal_shape q) n (goal_shape a) (clause_shape d)
        (goal_shape k)
  end
with clause_shape {B} (d : RF.clause B) : formula_shape :=
  match d with
  | RF.DAtom p _ => ShapeDAtom p
  | RF.DImplies g p _ => ShapeDImplies (goal_shape g) p
  | RF.DForall d => ShapeDForall (clause_shape d)
  | RF.DAnd d e => ShapeDAnd (clause_shape d) (clause_shape e)
  end.

(** Раскрытие и runtime-подстановка сохраняют форму при любом лексическом
    окружении, в том числе под кванторами и телескопами. *)
Lemma shape_transforms :
  (forall B (g : RF.goal B),
    (forall op, goal_shape (F.reveal_goal op g) = goal_shape g) /\
    (forall rho, goal_shape (F.sigma_subst_goal rho g) = goal_shape g)) /\
  (forall B (d : RF.clause B),
    (forall op, clause_shape (F.reveal_clause op d) = clause_shape d) /\
    (forall rho, clause_shape (F.sigma_subst_clause rho d) = clause_shape d)).
Proof.
  apply RF.formula_mutual_ind; intros; split; intros;
    cbn [goal_shape clause_shape F.reveal_goal F.reveal_clause
         F.sigma_subst_goal F.sigma_subst_clause] in *;
    f_equal; intuition eauto.
Qed.

(** Равенства форм достаточно для построения зависимой пары. Равенство длин
    телескопа устраняется непосредственно, до обращения к его компонентам. *)
Lemma build_shape_complete :
  (forall B (g h : RF.goal B), goal_shape g = goal_shape h ->
    exists p, S.build_gpair g h = Some p) /\
  (forall B (d e : RF.clause B), clause_shape d = clause_shape e ->
    exists p, S.build_cpair d e = Some p).
Proof.
  apply RF.formula_mutual_ind; intros;
    match goal with
    | H : goal_shape _ = goal_shape ?h |- _ => destruct h
    | H : clause_shape _ = clause_shape ?h |- _ => destruct h
    end;
    cbn [goal_shape clause_shape S.build_gpair S.build_cpair] in *;
    try discriminate.
  all: try match goal with
  | H : ShapeRule _ ?n _ _ _ = ShapeRule _ ?m _ _ _ |- _ =>
      destruct (PeanoNat.Nat.eq_dec n m) as [E|E];
      [destruct E; cbn [S.cast_goal S.cast_clause] in * |
       inversion H; contradiction]
  end.
  all: try match goal with H : @eq formula_shape _ _ |- _ =>
    inversion H; clear H; subst end.
  all: try match goal with
  | |- context [PeanoNat.Nat.eq_dec ?n ?n] =>
      destruct (PeanoNat.Nat.eq_dec n n); [|contradiction]
  end.
  all: try solve [eexists; reflexivity].
  all: repeat match goal with
  | H : forall h, _ -> exists p, S.build_gpair ?g h = Some p,
    E : goal_shape ?g = goal_shape ?h |- _ =>
      destruct (H h E) as [? ?]; clear H
  end.
  all: repeat match goal with
  | H : forall h, _ -> exists p, S.build_cpair ?g h = Some p,
    E : clause_shape ?g = clause_shape ?h |- _ =>
      destruct (H h E) as [? ?]; clear H
  end.
  all: repeat match goal with
  | H : ?x = Some _ |- context [?x] => rewrite H end.
  all: try solve [eexists; reflexivity].
Qed.

(** Расширение хранилища не меняет результат подстановки в формулу, если
    все разрешённые переменные, встречающиеся в ней, уже связаны. *)
Lemma formula_image_agree :
  (forall B (g : RF.goal B) xs s out,
    lookup_extends s out ->
    (forall x, F.occurs_goal x g -> In x xs ->
      exists t, StoreImpl.lookup x s = Some t) ->
    F.sigma_subst_goal (M.match_image xs out) g =
      F.sigma_subst_goal (M.match_image xs s) g) /\
  (forall B (d : RF.clause B) xs s out,
    lookup_extends s out ->
    (forall x, F.occurs_clause x d -> In x xs ->
      exists t, StoreImpl.lookup x s = Some t) ->
    F.sigma_subst_clause (M.match_image xs out) d =
      F.sigma_subst_clause (M.match_image xs s) d).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [F.sigma_subst_goal F.sigma_subst_clause F.occurs_goal
         F.occurs_clause] in *;
    f_equal;
    eauto 8 using TS.solution_term_image_agree.
Qed.

(** Если раскрытая формула-образец после подстановки равна раскрытому
    запросу, синтаксическая сборка пары обязательно успешна. *)
Lemma solutions_build_pairs :
  (forall B (op : S.opening B) (g h : RF.goal B) rho,
    F.sigma_subst_goal rho (F.reveal_goal op g) = F.reveal_goal op h ->
    exists p, S.build_gpair g h = Some p) /\
  (forall B (op : S.opening B) (d e : RF.clause B) rho,
    F.sigma_subst_clause rho (F.reveal_clause op d) =
      F.reveal_clause op e ->
    exists p, S.build_cpair d e = Some p).
Proof.
  split; intros B op a b rho Eq.
  - apply (proj1 build_shape_complete B a b).
    pose proof (f_equal (@goal_shape B) Eq) as Shapes.
    rewrite (proj2 (proj1 shape_transforms B (F.reveal_goal op a)) rho),
      (proj1 (proj1 shape_transforms B a) op),
      (proj1 (proj1 shape_transforms B b) op) in Shapes.
    exact Shapes.
  - apply (proj2 build_shape_complete B a b).
    pose proof (f_equal (@clause_shape B) Eq) as Shapes.
    rewrite (proj2 (proj2 shape_transforms B (F.reveal_clause op a)) rho),
      (proj1 (proj2 shape_transforms B a) op),
      (proj1 (proj2 shape_transforms B b) op) in Shapes.
    exact Shapes.
Qed.

(** Канонический путь равенства натуральных чисел выбирается разрешимым
    сравнением; невозможная ветвь устраняется предъявленным равенством. *)
Definition nat_path (n m : nat) (p : n = m) : n = m :=
  match PeanoNat.Nat.eq_dec n m with
  | left e => e
  | right ne => False_rect _ (ne p)
  end.

(** Выбранный путь не зависит от исходного доказательства равенства. *)
Lemma nat_path_constant : forall n m (p q : n = m),
  nat_path n m p = nat_path n m q.
Proof.
  intros n m p q; unfold nat_path.
  destruct (PeanoNat.Nat.eq_dec n m); [reflexivity|contradiction].
Qed.

(** Канонический путь, нормализованный в начальной точке, совпадает с
    исходным путём. Доказательство использует только устранение равенства. *)
Lemma nat_path_normalized : forall n m (p : n = m),
  eq_trans (eq_sym (nat_path n n eq_refl)) (nat_path n m p) = p.
Proof.
  intros n m p; destruct p.
  apply eq_trans_sym_inv_l.
Qed.

(** Для натуральных чисел равенства единственны конструктивно. *)
Lemma nat_path_unique : forall (n m : nat) (p q : n = m), p = q.
Proof.
  intros n m p q.
  rewrite <- (nat_path_normalized n m p), <- (nat_path_normalized n m q).
  rewrite (nat_path_constant n m p q). reflexivity.
Qed.

(** Проекция значения зависимой пары на фиксированную длину телескопа. *)
Definition nat_index_value (P : nat -> Type) (n : nat)
    (p : {m : nat & P m}) : option (P n) :=
  match p with
  | existT _ m value =>
      match PeanoNat.Nat.eq_dec n m with
      | left e => Some (eq_rect m P value n (eq_sym e))
      | right _ => None
      end
  end.

(** Проекция зависимой пары с известной длиной возвращает её значение. *)
Lemma nat_index_value_same : forall P n (v : P n),
  nat_index_value P n (existT P n v) = Some v.
Proof.
  intros P n v. unfold nat_index_value.
  destruct (PeanoNat.Nat.eq_dec n n) as [E|E]; [|contradiction].
  rewrite (nat_path_unique n n E eq_refl). reflexivity.
Qed.

(** Равенство зависимых пар одинаковой длины даёт равенство значений;
    доказательство конструктивно и не использует аксиому [Eqdep]. *)
Lemma nat_index_pair_inj : forall (P : nat -> Type) n (a b : P n),
  existT P n a = existT P n b -> a = b.
Proof.
  intros P n a b H.
  pose proof (f_equal (nat_index_value P n) H) as E.
  rewrite !nat_index_value_same in E. now injection E.
Qed.

(** Однослойное представление целей с параметром, а не индексом [B].
    Оно позволяет разбирать равенство конструкторов через обычные проекции. *)
Inductive goal_layer (B : Type) : Type :=
| GLAtom : nat -> term B -> goal_layer B
| GLEq : term B -> term B -> goal_layer B
| GLTrue : goal_layer B
| GLFalse : goal_layer B
| GLAnd : RF.goal B -> RF.goal B -> goal_layer B
| GLOr : RF.goal B -> RF.goal B -> goal_layer B
| GLExists : RF.goal (option B) -> goal_layer B
| GLForall : RF.goal (option B) -> goal_layer B
| GLImplies : RF.clause B -> RF.goal B -> goal_layer B
| GLRule : RF.goal B ->
    {n : nat & (RF.goal (RF.binders n B) * RF.clause (RF.binders n B))%type} ->
    RF.goal B -> goal_layer B.

(** Аналогичное параметрическое представление программной формулы. *)
Inductive clause_layer (B : Type) : Type :=
| DLAtom : nat -> term B -> clause_layer B
| DLImplies : RF.goal B -> nat -> term B -> clause_layer B
| DLForall : RF.clause (option B) -> clause_layer B
| DLAnd : RF.clause B -> RF.clause B -> clause_layer B.

(** Получение однослойного представления цели. *)
Definition view_goal {B} (g : RF.goal B) : goal_layer B :=
  match g in RF.goal C return goal_layer C with
  | @RF.GAtom C p t => GLAtom C p t
  | @RF.GEq C a b => GLEq C a b
  | @RF.GTrue C => GLTrue C
  | @RF.GFalse C => GLFalse C
  | @RF.GAnd C a b => GLAnd C a b
  | @RF.GOr C a b => GLOr C a b
  | @RF.GExists C a => GLExists C a
  | @RF.GForall C a => GLForall C a
  | @RF.GImplies C d a => GLImplies C d a
  | @RF.GRule C q n a d k => GLRule C q (existT _ n (a,d)) k
  end.

(** Получение однослойного представления программной формулы. *)
Definition view_clause {B} (d : RF.clause B) : clause_layer B :=
  match d in RF.clause C return clause_layer C with
  | @RF.DAtom C p t => DLAtom C p t
  | @RF.DImplies C g p t => DLImplies C g p t
  | @RF.DForall C d => DLForall C d
  | @RF.DAnd C d e => DLAnd C d e
  end.

(** Взаимное сохранение вхождения распространяется на весь синтаксис,
    включая тела программных формул и все компоненты вложенного [rule]. *)
Lemma unchanged_formula_occurs :
  (forall B (g : RF.goal B) x sigma,
    sigma x = LVar x -> F.occurs_goal x g ->
    F.occurs_goal x (F.sigma_subst_goal sigma g)) /\
  (forall B (d : RF.clause B) x sigma,
    sigma x = LVar x -> F.occurs_clause x d ->
    F.occurs_clause x (F.sigma_subst_clause sigma d)).
Proof.
  apply RF.formula_mutual_ind; intros; cbn
    [F.occurs_goal F.occurs_clause F.sigma_subst_goal
     F.sigma_subst_clause] in *;
    eauto using unchanged_term_occurs; intuition eauto using unchanged_term_occurs.
Qed.

(** Если цель не содержит имя из образца, то любое решение обязано
    нетождественно подставить это имя. Это утверждение не зависит от
    алгоритма и справедливо под произвольными связующими операторами. *)
Lemma fresh_goal_solution_necessary : forall B (g h : RF.goal B) x sigma,
  F.occurs_goal x g -> ~ F.occurs_goal x h ->
  F.sigma_subst_goal sigma g = h -> sigma x <> LVar x.
Proof.
  intros B g h x sigma O N E Id.
  apply N. rewrite <- E.
  exact (proj1 unchanged_formula_occurs B g x sigma Id O).
Qed.

(** То же необходимое условие для программной формулы. *)
Lemma fresh_clause_solution_necessary :
  forall B (d e : RF.clause B) x sigma,
  F.occurs_clause x d -> ~ F.occurs_clause x e ->
  F.sigma_subst_clause sigma d = e -> sigma x <> LVar x.
Proof.
  intros B d e x sigma O N E Id.
  apply N. rewrite <- E.
  exact (proj2 unchanged_formula_occurs B d x sigma Id O).
Qed.

(** Свежесть по числовой границе следует из обычного инварианта аллокатора:
    все идентификаторы выделенного списка не меньше границы, а все
    логические имена раскрытого нормализованного запроса — строго меньше.
    Для формул с окружением ограничение относится именно к раскрытой и
    нормализованной цели, а не только к исходному тексту. *)
Lemma allocated_ids_fresh_goal : forall B (h : RF.goal B) bound xs,
  Forall (fun x => bound <= fst x) xs ->
  (forall x, F.occurs_goal x h -> fst x < bound) ->
  forall x, In x xs -> ~ F.occurs_goal x h.
Proof.
  intros B h bound xs Alloc Bound x InX Occ.
  rewrite Forall_forall in Alloc.
  specialize (Alloc x InX). specialize (Bound x Occ). lia.
Qed.

(** Термовое сопоставление не меняет ключ, отсутствующий в образце.
    В частности, новые записи не появляются из правой стороны. *)
Lemma match_term_full_absent : forall B (beq : S.eq_dec B) xs
    (a b : term B) s out,
  S.match_term_full beq xs a b s = Some out ->
  forall x, ~ TS.occurs_syntax x a ->
    StoreImpl.lookup x out = StoreImpl.lookup x s.
Proof.
  intros B beq xs a; induction a as [y|y|z|c|a IHa b IHb];
    intros target s out Match x Absent;
    cbn [S.match_term_full] in Match;
    cbn [TS.occurs_syntax] in Absent.
  - assert (x <> y) as Ne by (intro E; apply Absent; exact E).
    destruct (in_dec variable_eq_dec y xs).
    + destruct (StoreImpl.lookup y s) as [v|] eqn:L;
        destruct (S.term_to_runtime target) as [r|] eqn:R;
        try discriminate.
      * destruct (runtime_term_eq_dec v r); try discriminate.
        inversion Match; reflexivity.
      * inversion Match; subst out. apply StoreImpl.lookup_set_neq; exact Ne.
    + destruct target; try discriminate.
      destruct (variable_eq_dec y v); try discriminate.
      inversion Match; reflexivity.
  - destruct target; try discriminate.
    destruct (variable_eq_dec y v); try discriminate.
    inversion Match; reflexivity.
  - destruct target; try discriminate.
    destruct (beq z b); try discriminate.
    inversion Match; reflexivity.
  - destruct target; try discriminate.
    destruct (PeanoNat.Nat.eq_dec c n); try discriminate.
    inversion Match; reflexivity.
  - destruct target; try discriminate.
    destruct (S.match_term_full beq xs a target1 s) as [mid|] eqn:First;
      try discriminate.
    rewrite (IHb target2 mid out Match x) by tauto.
    apply (IHa target1 s mid First x). tauto.
Qed.

(** Полнота термового сопоставления в присутствии локальных связанных
    имён: любое допустимое решение сохраняет согласованность хранилища.
    Образ выделенной переменной не содержит [BVar] по своему типу. *)
Lemma match_term_full_complete_with_binders :
  forall B (beq : S.eq_dec B) xs (a : term B) s rho,
  MC.rigid_fix rho xs -> MC.store_agrees xs rho s ->
  exists out,
    S.match_term_full beq xs a (solution_term rho a) s = Some out /\
    MC.store_agrees xs rho out.
Proof.
  intros B beq xs a; induction a as [x|x|b|c|a IHa b IHb];
    intros s rho Rigid Agree; cbn [solution_term S.match_term_full].
  - destruct (in_dec variable_eq_dec x xs) as [InX|NotIn].
    + rewrite TS.term_to_runtime_lift.
      destruct (StoreImpl.lookup x s) as [t|] eqn:Lookup.
      * assert (t = rho x) by (eapply Agree; eauto).
        subst t. destruct (runtime_term_eq_dec (rho x) (rho x));
          [eauto|contradiction].
      * exists (StoreImpl.set x (rho x) s). split; [reflexivity|].
        intros y InY t LookupY.
        destruct (variable_eq_dec y x) as [->|Ne].
        -- rewrite StoreImpl.lookup_set_eq in LookupY.
           inversion LookupY; reflexivity.
        -- rewrite StoreImpl.lookup_set_neq in LookupY by exact Ne.
           eapply Agree; eauto.
    + rewrite (Rigid x NotIn). cbn [lift_runtime].
      destruct (variable_eq_dec x x); [eauto|contradiction].
  - destruct (variable_eq_dec x x); [eauto|contradiction].
  - destruct (beq b b); [eauto|contradiction].
  - destruct (PeanoNat.Nat.eq_dec c c); [eauto|contradiction].
  - destruct (IHa s rho Rigid Agree) as [mid [First AgreeMid]].
    destruct (IHb mid rho Rigid AgreeMid) as [out [Second AgreeOut]].
    rewrite First. exists out. auto.
Qed.

(** Список логической поддержки перечисляет в точности логические вхождения. *)
Lemma occurs_syntax_support : forall B (a : term B) x,
  TS.occurs_syntax x a <-> In x (term_logical_support a).
Proof.
  intros B a; induction a as [y|y|z|c|a IHa b IHb]; intros x;
    cbn [term_logical_support TS.occurs_syntax].
  - simpl. intuition congruence.
  - tauto.
  - tauto.
  - tauto.
  - rewrite in_app_iff, <- IHa, <- IHb. tauto.
Qed.

(** Точный домен одного термового шага: при пустом исходном ключе новая
    запись появляется в точности для разрешённого вхождения в образце. *)
Lemma match_term_full_exact_new_domain :
  forall B (beq : S.eq_dec B) xs (a b : term B) s out,
  S.match_term_full beq xs a b s = Some out ->
  forall x, StoreImpl.lookup x s = None ->
  ((exists t, StoreImpl.lookup x out = Some t) <->
   In x xs /\ TS.occurs_syntax x a).
Proof.
  intros B beq xs a b s out Match x Old. split.
  - intros [t New]. split.
    + eapply TS.match_term_full_domain; eauto.
    + destruct (in_dec variable_eq_dec x (term_logical_support a)) as [InA|NotInA].
      * apply occurs_syntax_support; exact InA.
      * exfalso.
        assert (~ TS.occurs_syntax x a) as Absent.
        { intro Occ. apply NotInA. apply occurs_syntax_support; exact Occ. }
        pose proof (match_term_full_absent B beq xs a b s out Match
          x Absent) as E.
        rewrite Old in E. rewrite New in E. discriminate.
  - intros [InX Occ].
    eapply TS.match_term_full_occurs_bound; eauto.
Qed.

(** Точное описание добавленных ключей для одного этапа обхода. *)
Definition domain_step (xs : list variable) (occ : variable -> Prop)
    (s out : StoreImpl.t) : Prop :=
  lookup_extends s out /\
  forall x, StoreImpl.lookup x s = None ->
    ((exists t, StoreImpl.lookup x out = Some t) <-> In x xs /\ occ x).

(** Последовательная композиция двух этапов объединяет их вхождения. *)
Lemma domain_step_compose : forall xs p q s mid out,
  domain_step xs p s mid -> domain_step xs q mid out ->
  domain_step xs (fun x => p x \/ q x) s out.
Proof.
  intros xs p q s mid out [E1 D1] [E2 D2].
  split; [eapply lookup_extends_trans; eauto|].
  intros x Old.
  destruct (StoreImpl.lookup x mid) as [t|] eqn:Mid.
  - assert (A : In x xs /\ p x).
    { apply (proj1 (D1 x Old)). eauto. }
    split.
    + intros _. destruct A as [InX Occ]. split; [exact InX|auto].
    + intros _. exists t. apply E2. exact Mid.
  - rewrite (D2 x Mid).
    assert (~ (In x xs /\ p x)) as NP.
    { intros A. destruct (proj2 (D1 x Old) A) as [u U].
      rewrite Mid in U. discriminate. }
    tauto.
Qed.

(** Неподвижный этап не добавляет ключей. *)
Lemma domain_step_identity : forall xs s,
  domain_step xs (fun _ => False) s s.
Proof.
  intros xs s; split.
  - unfold lookup_extends; auto.
  - intros x Old; split; [intros [t T]; rewrite Old in T; discriminate|tauto].
Qed.

(** Термовый шаг удовлетворяет описанию своего домена. *)
Lemma domain_step_term : forall B beq xs (a b : term B) s out,
  S.match_term_full beq xs a b s = Some out ->
  domain_step xs (fun x => TS.occurs_syntax x a) s out.
Proof.
  intros B beq xs a b s out H; split.
  - eapply TS.match_term_full_extends; eauto.
  - eapply match_term_full_exact_new_domain; eauto.
Qed.

(** Замена описания вхождений логически эквивалентным. *)
Lemma domain_step_equiv : forall xs p q s out,
  domain_step xs p s out -> (forall x, p x <-> q x) ->
  domain_step xs q s out.
Proof.
  intros xs p q s out [E D] Equiv; split; [exact E|].
  intros x Old. rewrite (D x Old), (Equiv x). reflexivity.
Qed.

(** Точная характеристика домена одновременно для всех зависимых пар. *)
Lemma pair_domain :
  (forall B (p : S.gpair B) op beq xs s out,
    S.match_gpair op beq xs p s = Some out ->
    domain_step xs (fun x => F.occurs_goal x
      (F.reveal_goal op (P.left_goal p))) s out) /\
  (forall B (p : S.cpair B) op beq xs s out,
    S.match_cpair op beq xs p s = Some out ->
    domain_step xs (fun x => F.occurs_clause x
      (F.reveal_clause op (P.left_clause p))) s out).
Proof.
  assert (Both : forall B,
    (forall (p : S.gpair B) op beq xs s out,
      S.match_gpair op beq xs p s = Some out ->
      domain_step xs (fun x => F.occurs_goal x
        (F.reveal_goal op (P.left_goal p))) s out) /\
    (forall (p : S.cpair B) op beq xs s out,
      S.match_cpair op beq xs p s = Some out ->
      domain_step xs (fun x => F.occurs_clause x
        (F.reveal_clause op (P.left_clause p))) s out)).
  2: { split; intros; [eapply (proj1 (Both B))|eapply (proj2 (Both B))];
       eassumption. }
  apply S.gpair_cpair_mutual_ind; intros;
    cbn [S.match_gpair S.match_cpair P.left_goal P.left_clause
         F.reveal_goal F.reveal_clause F.occurs_goal F.occurs_clause] in *.
  all: try match goal with
  | H : context [PeanoNat.Nat.eq_dec ?n ?n] |- _ =>
      destruct (PeanoNat.Nat.eq_dec n n); [|contradiction]
  end.
  all: try solve [inversion H; subst; apply domain_step_identity].
  all: try solve [eapply domain_step_term; eassumption].
  all: try solve [eauto].
  all: try match goal with
  | H : context [if PeanoNat.Nat.eq_dec ?a ?b then _ else _] |- _ =>
      destruct (PeanoNat.Nat.eq_dec a b); cbn in H; try discriminate
  end.
  all: repeat match goal with
  | H : context [match ?f with Some _ => _ | None => None end] |- _ =>
      destruct f eqn:?; cbn in H; try discriminate
  end.
  all: repeat first [solve [eauto using domain_step_term] |
                     eapply domain_step_compose].
Qed.

(** Звуковость термового шага сохраняется при дальнейшем расширении
    результата: все разрешённые вхождения уже имеют записи. *)
Lemma term_sound_after_extension : forall B (beq : S.eq_dec B) xs
    (a b : term B) s mid out,
  S.match_term_full beq xs a b s = Some mid ->
  lookup_extends mid out ->
  solution_term (M.match_image xs out) a = b.
Proof.
  intros B beq xs a b s mid out Match Extend.
  rewrite (TS.solution_term_image_agree B xs a mid out Extend).
  - eapply TS.match_term_full_sound_general; eauto.
  - intros x Occ InX.
    eapply TS.match_term_full_occurs_bound; eauto.
Qed.

(** Взаимная звуковость пар остаётся верной при произвольном последующем
    расширении результата. *)
Lemma pair_sound_after_extension :
  (forall B (p : S.gpair B) op beq xs s mid out,
    S.match_gpair op beq xs p s = Some mid -> lookup_extends mid out ->
    F.sigma_subst_goal (M.match_image xs out)
      (F.reveal_goal op (P.left_goal p)) =
    F.reveal_goal op (P.right_goal p)) /\
  (forall B (p : S.cpair B) op beq xs s mid out,
    S.match_cpair op beq xs p s = Some mid -> lookup_extends mid out ->
    F.sigma_subst_clause (M.match_image xs out)
      (F.reveal_clause op (P.left_clause p)) =
    F.reveal_clause op (P.right_clause p)).
Proof.
  assert (Both : forall B,
    (forall (p : S.gpair B) op beq xs s mid out,
      S.match_gpair op beq xs p s = Some mid -> lookup_extends mid out ->
      F.sigma_subst_goal (M.match_image xs out)
        (F.reveal_goal op (P.left_goal p)) =
      F.reveal_goal op (P.right_goal p)) /\
    (forall (p : S.cpair B) op beq xs s mid out,
      S.match_cpair op beq xs p s = Some mid -> lookup_extends mid out ->
      F.sigma_subst_clause (M.match_image xs out)
        (F.reveal_clause op (P.left_clause p)) =
      F.reveal_clause op (P.right_clause p))).
  2: { split; intros; [eapply (proj1 (Both B))|eapply (proj2 (Both B))];
       eassumption. }
  apply S.gpair_cpair_mutual_ind; intros;
    cbn [S.match_gpair S.match_cpair P.left_goal P.left_clause
         P.right_goal P.right_clause F.reveal_goal F.reveal_clause
         F.sigma_subst_goal F.sigma_subst_clause] in *.
  all: try match goal with
  | H : context [if PeanoNat.Nat.eq_dec ?a ?b then _ else _] |- _ =>
      destruct (PeanoNat.Nat.eq_dec a b); cbn in H; try discriminate
  end.
  all: repeat match goal with
  | H : context [match ?f with Some _ => _ | None => None end] |- _ =>
      destruct f eqn:?; cbn in H; try discriminate
  end.
  all: try match goal with H : Some _ = Some _ |- _ => inversion H; subst end.
  all: try subst.
  all: try reflexivity.
  all: try (f_equal; eauto 12 using term_sound_after_extension,
    TS.match_term_full_extends, F.match_gpair_extends, F.match_cpair_extends,
    lookup_extends_trans).
Qed.

(** Успешное сопоставление цели сохраняет входные записи. *)
Lemma goal_match_extends : forall B (env : environment B) beq xs g h s out,
  S.match_goal_full env beq xs g h s = Some out -> lookup_extends s out.
Proof.
  intros B env beq xs g h s out H.
  unfold S.match_goal_full in H.
  destruct (S.build_gpair g h) as [p|] eqn:P; try discriminate.
  eapply F.match_gpair_extends; eassumption.
Qed.

(** Успешное сопоставление программной формулы сохраняет входные записи. *)
Lemma clause_match_extends : forall B (env : environment B) beq xs d e s out,
  S.match_clause_full env beq xs d e s = Some out -> lookup_extends s out.
Proof.
  intros B env beq xs d e s out H.
  unfold S.match_clause_full in H.
  destruct (S.build_cpair d e) as [p|] eqn:P; try discriminate.
  eapply F.match_cpair_extends; eassumption.
Qed.

(** Общая звуковость для обеих категорий. *)
Theorem matching_full_sound :
  (forall B (env : environment B) beq xs g h s out,
    S.match_goal_full env beq xs g h s = Some out ->
    goal_solution env xs s g h (M.match_image xs out)) /\
  (forall B (env : environment B) beq xs d e s out,
    S.match_clause_full env beq xs d e s = Some out ->
    clause_solution env xs s d e (M.match_image xs out)).
Proof.
  split; intros B env beq xs a b s out Match.
  - assert (Ext : lookup_extends s out) by
      (eapply goal_match_extends; eauto).
    unfold goal_solution, admissible. split.
    + split.
      * intros x NotIn. eapply TS.match_image_rigid_syn; eauto.
      * intros x t InX Lookup.
        eapply TS.match_image_lookup_syn; eauto.
    + unfold S.match_goal_full in Match.
      destruct (S.build_gpair a b) as [p|] eqn:Build; try discriminate.
      destruct (proj1 PP.build_projects_conj_independent B a b p Build)
        as [Left Right].
      pose proof (proj1 pair_sound_after_extension B p (S.env_opening env)
        beq xs s out out Match (fun _ _ H => H)) as Sound.
      now rewrite Left, Right in Sound.
  - assert (Ext : lookup_extends s out) by
      (eapply clause_match_extends; eauto).
    unfold clause_solution, admissible. split.
    + split.
      * intros x NotIn. eapply TS.match_image_rigid_syn; eauto.
      * intros x t InX Lookup.
        eapply TS.match_image_lookup_syn; eauto.
    + unfold S.match_clause_full in Match.
      destruct (S.build_cpair a b) as [p|] eqn:Build; try discriminate.
      destruct (proj2 PP.build_projects_conj_independent B a b p Build)
        as [Left Right].
      pose proof (proj2 pair_sound_after_extension B p (S.env_opening env)
        beq xs s out out Match (fun _ _ H => H)) as Sound.
      now rewrite Left, Right in Sound.
Qed.

(** Успех обхода уже построенной пары по произвольному решению, с
    сохранением согласованности накопленных записей. *)
Lemma pair_complete :
  (forall B (p : S.gpair B) op beq xs s rho,
    MC.rigid_fix rho xs -> MC.store_agrees xs rho s ->
    F.sigma_subst_goal rho (F.reveal_goal op (P.left_goal p)) =
      F.reveal_goal op (P.right_goal p) ->
    exists out, S.match_gpair op beq xs p s = Some out /\
      MC.store_agrees xs rho out) /\
  (forall B (p : S.cpair B) op beq xs s rho,
    MC.rigid_fix rho xs -> MC.store_agrees xs rho s ->
    F.sigma_subst_clause rho (F.reveal_clause op (P.left_clause p)) =
      F.reveal_clause op (P.right_clause p) ->
    exists out, S.match_cpair op beq xs p s = Some out /\
      MC.store_agrees xs rho out).
Proof.
  assert (Both : forall B,
    (forall (p : S.gpair B) op beq xs s rho,
      MC.rigid_fix rho xs -> MC.store_agrees xs rho s ->
      F.sigma_subst_goal rho (F.reveal_goal op (P.left_goal p)) =
        F.reveal_goal op (P.right_goal p) ->
      exists out, S.match_gpair op beq xs p s = Some out /\
        MC.store_agrees xs rho out) /\
    (forall (p : S.cpair B) op beq xs s rho,
      MC.rigid_fix rho xs -> MC.store_agrees xs rho s ->
      F.sigma_subst_clause rho (F.reveal_clause op (P.left_clause p)) =
        F.reveal_clause op (P.right_clause p) ->
      exists out, S.match_cpair op beq xs p s = Some out /\
        MC.store_agrees xs rho out)).
  2: { split; intros; [eapply (proj1 (Both B))|eapply (proj2 (Both B))];
       eassumption. }
  apply S.gpair_cpair_mutual_ind; intros;
    cbn [S.match_gpair S.match_cpair P.left_goal P.left_clause
         P.right_goal P.right_clause F.reveal_goal F.reveal_clause
         F.sigma_subst_goal F.sigma_subst_clause] in *.
  all: try match goal with
  | E : @eq (RF.goal ?B) _ _ |- _ =>
      let V := fresh "View" in
      pose proof (f_equal (@view_goal B) E) as V;
      cbn [view_goal] in V; inversion V; clear V
  end.
  all: try match goal with
  | E : @eq (RF.clause ?B) _ _ |- _ =>
      let V := fresh "View" in
      pose proof (f_equal (@view_clause B) E) as V;
      cbn [view_clause] in V; inversion V; clear V
  end.
  all: try match goal with
  | H : existT _ _ _ = existT _ _ _ |- _ =>
      apply nat_index_pair_inj in H; inversion H; clear H
  end.
  all: try match goal with
  | |- context [PeanoNat.Nat.eq_dec ?n ?n] =>
      destruct (PeanoNat.Nat.eq_dec n n); [|contradiction]
  end.
  all: try solve [exists s; auto].
  all: try solve [eapply match_term_full_complete_with_binders; eauto].
  all: try solve [eauto].
  all: repeat match goal with
  | A : MC.store_agrees ?xs ?rho ?s |-
      context [match ?f with Some _ => _ | None => None end] =>
      let T := fresh "Step" in let Z := fresh "Z" in
      let R := fresh "Run" in let A2 := fresh "Agree" in
      assert (T : exists mid, f = Some mid /\ MC.store_agrees xs rho mid)
        by (eauto 6 using match_term_full_complete_with_binders);
      destruct T as [Z [R A2]]; rewrite R
  end.
  all: try solve [eauto using match_term_full_complete_with_binders].
  apply nat_index_pair_inj in H8.
  repeat match goal with
  | A : MC.store_agrees ?xs ?rho ?s |-
      context [match ?f with Some _ => _ | None => None end] =>
      let T := fresh "Step" in let Z := fresh "Z" in
      let R := fresh "Run" in let A2 := fresh "Agree" in
      assert (T : exists mid, f = Some mid /\ MC.store_agrees xs rho mid)
        by (eauto 6 using match_term_full_complete_with_binders);
      destruct T as [Z [R A2]]; rewrite R
  end.
  eauto using match_term_full_complete_with_binders.
Qed.

(** Общая полнота относительно односторонних runtime-подстановок.
    На правую сторону подстановка не распространяется; старые записи
    разрешённых переменных должны согласовываться со свидетелем. *)
Theorem matching_full_complete :
  (forall B (env : environment B) beq xs g h s sigma,
    goal_solution env xs s g h sigma ->
    exists out, S.match_goal_full env beq xs g h s = Some out) /\
  (forall B (env : environment B) beq xs d e s sigma,
    clause_solution env xs s d e sigma ->
    exists out, S.match_clause_full env beq xs d e s = Some out).
Proof.
  split; intros B env beq xs a b s rho [Admissible Eq];
    destruct Admissible as [Rigid Agree].
  - destruct (proj1 solutions_build_pairs B (S.env_opening env) a b rho Eq)
      as [p Build].
    destruct (proj1 PP.build_projects_conj_independent B a b p Build)
      as [Left Right].
    assert (PairEq :
      F.sigma_subst_goal rho
        (F.reveal_goal (S.env_opening env) (P.left_goal p)) =
      F.reveal_goal (S.env_opening env) (P.right_goal p)).
    { now rewrite Left, Right. }
    assert (StoreAgree : MC.store_agrees xs rho s).
    { intros x InX t Lookup. symmetry. eapply Agree; eauto. }
    destruct (proj1 pair_complete B p (S.env_opening env) beq xs s rho
      Rigid StoreAgree PairEq) as [out [Run _]].
    exists out. unfold S.match_goal_full. now rewrite Build.
  - destruct (proj2 solutions_build_pairs B (S.env_opening env) a b rho Eq)
      as [p Build].
    destruct (proj2 PP.build_projects_conj_independent B a b p Build)
      as [Left Right].
    assert (PairEq :
      F.sigma_subst_clause rho
        (F.reveal_clause (S.env_opening env) (P.left_clause p)) =
      F.reveal_clause (S.env_opening env) (P.right_clause p)).
    { now rewrite Left, Right. }
    assert (StoreAgree : MC.store_agrees xs rho s).
    { intros x InX t Lookup. symmetry. eapply Agree; eauto. }
    destruct (proj2 pair_complete B p (S.env_opening env) beq xs s rho
      Rigid StoreAgree PairEq) as [out [Run _]].
    exists out. unfold S.match_clause_full. now rewrite Build.
Qed.

(** Точный новый видимый домен: это пересечение разрешённых имён с
    логическими переменными раскрытого образца, за вычетом старого домена.
    В частности, учитываются переменные, появившиеся при раскрытии окружения.
    Утверждение касается записей, а не минимального носителя подстановки. *)
Theorem matching_full_exact_new_domain :
  (forall B (env : environment B) beq xs g h s out,
    S.match_goal_full env beq xs g h s = Some out ->
    forall x, StoreImpl.lookup x s = None ->
      ((exists t, StoreImpl.lookup x out = Some t) <->
       In x xs /\ F.occurs_goal x (F.reveal_goal (S.env_opening env) g))) /\
  (forall B (env : environment B) beq xs d e s out,
    S.match_clause_full env beq xs d e s = Some out ->
    forall x, StoreImpl.lookup x s = None ->
      ((exists t, StoreImpl.lookup x out = Some t) <->
       In x xs /\ F.occurs_clause x (F.reveal_clause (S.env_opening env) d))).
Proof.
  split; intros B env beq xs a b s out Match x Old.
  - unfold S.match_goal_full in Match.
    destruct (S.build_gpair a b) as [p|] eqn:Build; try discriminate.
    destruct (proj1 PP.build_projects_conj_independent B a b p Build)
      as [Left _].
    pose proof (proj1 pair_domain B p (S.env_opening env) beq xs s out Match)
      as [_ Domain].
    rewrite Left in Domain. exact (Domain x Old).
  - unfold S.match_clause_full in Match.
    destruct (S.build_cpair a b) as [p|] eqn:Build; try discriminate.
    destruct (proj2 PP.build_projects_conj_independent B a b p Build)
      as [Left _].
    pose proof (proj2 pair_domain B p (S.env_opening env) beq xs s out Match)
      as [_ Domain].
    rewrite Left in Domain. exact (Domain x Old).
Qed.

(** При свежести выделенных имён относительно раскрытой цели каждый новый
    ключ успешного результата необходим любой подстановке-решению. *)
Theorem fresh_goal_match_domain_lower_bound :
  forall B (env : environment B) beq xs g h s out rho,
  S.match_goal_full env beq xs g h s = Some out ->
  (forall x, In x xs ->
    ~ F.occurs_goal x (F.reveal_goal (S.env_opening env) h)) ->
  F.sigma_subst_goal rho (F.reveal_goal (S.env_opening env) g) =
    F.reveal_goal (S.env_opening env) h ->
  forall x t, StoreImpl.lookup x s = None ->
    StoreImpl.lookup x out = Some t -> rho x <> LVar x.
Proof.
  intros B env beq xs g h s out rho Match Fresh Eq x t Old New.
  pose proof (proj1 matching_full_exact_new_domain B env beq xs g h
    s out Match x Old) as Domain.
  destruct (proj1 Domain (ex_intro _ t New)) as [InX Occ].
  eapply fresh_goal_solution_necessary; eauto.
Qed.

(** При пустом входном хранилище свежесть гарантирует нетождественность
    каждой созданной записи: достаточно применить нижнюю оценку к
    считывающей подстановке и звуковости алгоритма. *)
Theorem fresh_goal_match_no_identity :
  forall B (env : environment B) beq xs g h out,
  S.match_goal_full env beq xs g h StoreImpl.empty = Some out ->
  (forall x, In x xs ->
    ~ F.occurs_goal x (F.reveal_goal (S.env_opening env) h)) ->
  forall x t, StoreImpl.lookup x out = Some t -> t <> LVar x.
Proof.
  intros B env beq xs g h out Match Fresh x t Lookup Eq.
  pose proof (proj1 matching_full_sound B env beq xs g h
    StoreImpl.empty out Match) as [Admissible Solution].
  pose proof (fresh_goal_match_domain_lower_bound B env beq xs g h
    StoreImpl.empty out (M.match_image xs out) Match Fresh Solution x t
    (StoreImpl.lookup_empty x) Lookup) as Changed.
  destruct (proj1 matching_full_exact_new_domain B env beq xs g h
    StoreImpl.empty out Match x (StoreImpl.lookup_empty x)) as [Forward _].
  destruct (Forward (ex_intro _ t Lookup)) as [InX _].
  unfold M.match_image in Changed.
  destruct (in_dec variable_eq_dec x xs); [|contradiction].
  rewrite Lookup, Eq in Changed. contradiction.
Qed.

(** При пустом входном хранилище и свежести разрешённых имён относительно
    раскрытой правой цели видимый домен результата совпадает с носителем
    считывающей подстановки. Вместе с предыдущей нижней оценкой это даёт
    минимальность носителя по включению среди однонаправленных решений. *)
Theorem fresh_goal_match_support :
  forall B (env : environment B) beq xs g h out,
  S.match_goal_full env beq xs g h StoreImpl.empty = Some out ->
  (forall x, In x xs ->
    ~ F.occurs_goal x (F.reveal_goal (S.env_opening env) h)) ->
  forall x, (exists t, StoreImpl.lookup x out = Some t) <->
    M.match_image xs out x <> LVar x.
Proof.
  intros B env beq xs g h out Match Fresh x. split.
  - intros [t Lookup].
    destruct (proj1 matching_full_exact_new_domain B env beq xs g h
      StoreImpl.empty out Match x (StoreImpl.lookup_empty x)) as [D _].
    destruct (D (ex_intro _ t Lookup)) as [InX _].
    rewrite (TS.match_image_lookup_syn xs out x t InX Lookup).
    eapply fresh_goal_match_no_identity; eauto.
  - intro Changed.
    destruct (StoreImpl.lookup x out) as [t|] eqn:Lookup; [eauto|].
    exfalso; apply Changed.
    unfold M.match_image.
    destruct (in_dec variable_eq_dec x xs); [rewrite Lookup|]; reflexivity.
Qed.

(** ** Минимальный носитель сопоставления целей

    Пусть одностороннее сопоставление образца [g] с целью [h] началось
    с пустого хранилища и завершилось успешно. Ни одно из разрешённых к
    связыванию имён не должно встречаться в [h] после раскрытия окружения.
    Тогда считываемая из результата подстановка решает задачу, а каждое
    имя, которое она меняет, обязано менять любое другое решение. Это
    минимальность по включению множеств изменяемых имён, без предположения
    об идемпотентности сравниваемых подстановок. *)
Theorem fresh_goal_match_minimal :
  forall B (env : environment B) beq xs g h out,
  S.match_goal_full env beq xs g h StoreImpl.empty = Some out ->
  (forall x, In x xs ->
    ~ F.occurs_goal x (F.reveal_goal (S.env_opening env) h)) ->
  goal_solution env xs StoreImpl.empty g h (M.match_image xs out) /\
  forall rho, goal_solution env xs StoreImpl.empty g h rho ->
    forall x, M.match_image xs out x <> LVar x -> rho x <> LVar x.
Proof.
  intros B env beq xs g h out Match Fresh.
  split.
  - exact (proj1 matching_full_sound B env beq xs g h
      StoreImpl.empty out Match).
  - intros rho [_ Eq] x Changed.
    destruct (proj2 (fresh_goal_match_support B env beq xs g h out
      Match Fresh x) Changed) as [t Lookup].
    eapply fresh_goal_match_domain_lower_bound; eauto using StoreImpl.lookup_empty.
Qed.

(** Аналогичное нижнее ограничение носителя для программных формул. *)
Theorem fresh_clause_match_domain_lower_bound :
  forall B (env : environment B) beq xs d e s out rho,
  S.match_clause_full env beq xs d e s = Some out ->
  (forall x, In x xs ->
    ~ F.occurs_clause x (F.reveal_clause (S.env_opening env) e)) ->
  F.sigma_subst_clause rho (F.reveal_clause (S.env_opening env) d) =
    F.reveal_clause (S.env_opening env) e ->
  forall x t, StoreImpl.lookup x s = None ->
    StoreImpl.lookup x out = Some t -> rho x <> LVar x.
Proof.
  intros B env beq xs d e s out rho Match Fresh Eq x t Old New.
  pose proof (proj2 matching_full_exact_new_domain B env beq xs d e
    s out Match x Old) as Domain.
  destruct (proj1 Domain (ex_intro _ t New)) as [InX Occ].
  eapply fresh_clause_solution_necessary; eauto.
Qed.

(** Истина сопоставляется с истиной, не меняя хранилище. *)
Lemma match_true : forall B (env : environment B) beq xs s,
  S.match_goal_full env beq xs RF.GTrue RF.GTrue s = Some s.
Proof. reflexivity. Qed.

(** Ложь сопоставляется с ложью как синтаксическая формула, а не как доказуемая
    цель, и также не меняет хранилище. *)
Lemma match_false : forall B (env : environment B) beq xs s,
  S.match_goal_full env beq xs RF.GFalse RF.GFalse s = Some s.
Proof. reflexivity. Qed.

(** Истина и ложь имеют различные конструкторы. *)
Lemma match_true_false : forall B (env : environment B) beq xs s,
  S.match_goal_full env beq xs RF.GTrue RF.GFalse s = None.
Proof. reflexivity. Qed.
