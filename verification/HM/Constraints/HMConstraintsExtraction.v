From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.SubstitutionNormal
  Pure.PureFormulas Unification.Unification HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalLookup HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsPrincipalSolution.
Require Import Pure.Uniform.PureUniformStructural.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Конечные деревья ограничений для полной грамматики выражений HM

    Этот файл определяет синтаксическую систему ограничений отдельно от
    последующих результатов об извлечении из рангового вывода. Само её
    определение не устанавливает существование дерева для любого вывода.

    Выражения и типы здесь представлены runtime-термами FOHH; они не
    отождествляются с доказательством обычной типизации HM. Список имён
    индексирует лексические кадры, а не является опорой формулы. Каждый
    выбранный закон [let] раскрывается в сохранённом старом хвосте; его
    отдельные использования могут породить отдельные копии ограничений. *)

(** Выбор одной атомарной ветви фактного дерева с произвольными
    first-order свидетелями универсальных кванторов. *)
Inductive hm_constraint_fact : forall B, environment B ->
    marked_clause B -> variable -> runtime_term -> Prop :=
| hm_cf_atom : forall B (env : environment B) head key typ,
    instantiate env head = Con (EVar key) typ ->
    hm_constraint_fact B env (MDAtom hm_binding head) key typ
| hm_cf_forall : forall B (env : environment B) body key typ w,
    hm_constraint_fact (option B) (extend_environment w env) body key typ ->
    hm_constraint_fact B env (MDForall body) key typ
| hm_cf_left : forall B (env : environment B) a b key typ,
    hm_constraint_fact B env a key typ ->
    hm_constraint_fact B env (MDAnd a b) key typ
| hm_cf_right : forall B (env : environment B) a b key typ,
    hm_constraint_fact B env b key typ ->
    hm_constraint_fact B env (MDAnd a b) key typ.

(** Реальная обратная цепочка по фактному дереву выбирает одну конечную
    ветвь и конкретные first-order свидетели. Тела правил исключаются
    структурой дерева, а не дополнительным предположением о выводе. *)
Lemma hm_constraint_fact_from_back :
    forall h r n l ctx B (env : environment B) c key typ,
    hm_lexical_fact_tree key env c ->
    ranked_uniform_back h r n l ctx B env c hm_binding
      (Con (EVar key) typ) ->
    hm_constraint_fact B env c key typ.
Proof.
  intros h r n l ctx B env c key typ Shape Back.
  remember hm_binding as p eqn:P.
  remember (Con (EVar key) typ) as target eqn:T.
  revert key typ P T Shape.
  induction Back; intros key typ P T Shape; subst p t;
    cbn [hm_lexical_fact_tree] in Shape; try contradiction.
  - apply hm_cf_atom. assumption.
  - destruct Shape as [Left Right].
    apply hm_cf_left. eapply IHBack; eauto.
  - destruct Shape as [Left Right].
    apply hm_cf_right. eapply IHBack; eauto.
  - eapply hm_cf_forall. eapply IHBack; eauto.
Qed.

(** Символический кадр: фактная схема, мономорфный параметр или
    нерекурсивный закон, значение которого типизируется в хвосте стека. *)
Inductive hm_constraint_frame : Type :=
| hm_cfact : variable -> marked_closure -> hm_constraint_frame
| hm_cmono : runtime_term -> hm_constraint_frame
| hm_claw : runtime_term -> hm_constraint_frame.

(** Закон [let] с фиксированным RHS: все его экземпляры используют именно
    указанное выражение, а не независимо выбранный свидетель. *)
Definition hm_lexical_law_at (older : list variable) (key : variable)
    (value : runtime_term) {B} (env : environment B)
    (c : marked_clause B) : Prop :=
  (match c in marked_clause C return environment C -> Prop with
   | MDForall body => fun e =>
       hm_ground_expression value /\ forall w,
         hm_lexical_law_instance older key value w (extend_environment w e) body
   | _ => fun _ => False
   end) env.

(** Закон с фиксированным RHS удовлетворяет исходной лексической форме. *)
Lemma hm_lexical_law_at_lexical :
    forall B (c : marked_clause B) env older key value,
    hm_lexical_law_at older key value env c ->
    hm_lexical_law older key env c.
Proof.
  intros B c. destruct c; intros env older key value H;
    cbn [hm_lexical_law_at hm_lexical_law] in *; try contradiction.
  now exists value.
Qed.

(** Фактический программный закон [let] фиксирует именно переданный RHS. *)
Lemma hm_let_law_at : forall value older key,
    hm_ground_expression value ->
    hm_lexical_law_at older key value closed_environment
      (marked_translate_clause (hm_let_law value older key)).
Proof.
  intros value older key Ground. cbn [hm_let_law marked_translate_clause
    hm_lexical_law_at]. split; [exact Ground|].
  intros w. cbn [hm_lexical_law_instance hm_lexical_law_query typeof args3
    instantiate extend_environment v0 hm_binding hm_typeof].
  cbn [marked_translate_goal typeof hm_lexical_law_query args3 instantiate v0
    extend_environment].
  repeat rewrite hm_lexical_under_binder_instantiate.
  repeat split; reflexivity.
Qed.

(** Фактическое замыкание мономорфного параметра имеет единственную
    атомарную голову с фиксированным ключом и образом символического типа. *)
Definition hm_constraint_mono_closure (rho : variable -> runtime_term)
    (key : variable) (typ : runtime_term) (c : marked_closure) : Prop :=
  exists head : term (marked_binders c),
    marked_body c = MDAtom hm_binding head /\
    instantiate (marked_env c) head = Con (EVar key) (instance rho typ).

(** Фактический атом параметра λ соответствует символическому типу,
    когда его раскрытый тип равен образу этого терма под моделью. *)
Lemma hm_constraint_lambda_mono :
    forall B (env : environment B) b key (arg : term B) rho typ,
    env b = EVar key -> instantiate env arg = instance rho typ ->
    hm_constraint_mono_closure rho key typ
      {| marked_binders := B;
         marked_body := MDAtom hm_binding (Con (BVar b) arg);
         marked_env := env |}.
Proof.
  intros B env b key arg rho typ Key Ty.
  exists (Con (BVar b) arg). simpl. split; [reflexivity|].
  now rewrite Key, Ty.
Qed.

(** Соответствие старого символического стека фактически данному стеку
    после подстановки. Закон хранит выражение и именно старый хвост имён;
    для фактов сохраняется вся схема, а не произвольный предикат. *)
Inductive hm_constraint_stack (rho : variable -> runtime_term) :
    list variable -> list hm_constraint_frame -> marked_context -> Prop :=
| hm_cs_empty : hm_constraint_stack rho [] [] []
| hm_cs_fact : forall names frames old key c,
    hm_constraint_stack rho names frames old ->
    ~ In key names ->
    hm_lexical_fact_tree key (marked_env c) (marked_body c) ->
    hm_constraint_stack rho (key :: names) (hm_cfact key c :: frames)
      (marked_solution_closure rho c :: old)
| hm_cs_mono : forall names frames old key c typ,
    hm_constraint_stack rho names frames old ->
    ~ In key names ->
    hm_constraint_mono_closure rho key typ c ->
    hm_constraint_stack rho (key :: names) (hm_cmono typ :: frames) (c :: old)
| hm_cs_law : forall names frames old key c value,
    hm_constraint_stack rho names frames old ->
    ~ In key names ->
    hm_lexical_law_at names key value (marked_env c) (marked_body c) ->
    hm_constraint_stack rho (key :: names) (hm_claw value :: frames)
      (c :: old).

(** Каждый найденный в стеке имён индекс имеет синхронный символический
    кадр; недопустимые индексы не превращаются в предпосылку грамматики. *)
Lemma hm_constraint_stack_nth :
    forall rho names frames old,
    hm_constraint_stack rho names frames old ->
    forall i key, nth_error names i = Some key ->
      exists frame, nth_error frames i = Some frame.
Proof.
  intros rho names frames old Stack.
  induction Stack; intros i k At; destruct i; simpl in *; try discriminate.
  - eexists. reflexivity.
  - now apply IHStack with (key := k).
  - eexists. reflexivity.
  - now apply IHStack with (key := k).
  - eexists. reflexivity.
  - now apply IHStack with (key := k).
Qed.

(** Настоящий вывод [lookup] в лексически корректном контексте выбирает
    имеющийся символический кадр и его eigen-ключ. Лексическая корректность
    указанного фактического стека здесь предъявлена явно. *)
Lemma hm_constraint_ranked_lookup_frame :
    forall rho names frames old h r n l i name,
    hm_constraint_stack rho names frames old ->
    hm_lexical_stack names old ->
    ranked_uniform h r n l
      (old ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_lookup (args3 (hm_index i) (hm_names names) name)) ->
    exists key frame, name = EVar key /\
      nth_error names i = Some key /\ nth_error frames i = Some frame.
Proof.
  intros rho names frames old h r n l i name Stack Lexical Lookup.
  assert (Spec : hm_lookup_context_spec
      (old ++ marked_solution_context rho (marked_translate_context hm_context))).
  { apply hm_lexical_lookup_context. intros c Member.
    destruct (hm_lexical_stack_keyed names old Lexical c Member)
      as (key & InNames & Keyed). now exists key. }
  destruct (hm_ranked_lookup_nth h r n l _ names i name Spec Lookup)
    as (key & At & Name).
  destruct (hm_constraint_stack_nth rho names frames old Stack i key At)
    as (frame & Frame).
  exists key, frame. auto.
Qed.

(** Выбор закона по индексу одновременно разрезает три стека.
    Его RHS и закон относятся именно к совпадающему старому хвосту,
    независимо от числа более новых кадров. *)
Lemma hm_constraint_stack_law_origin :
    forall rho names frames old,
    hm_constraint_stack rho names frames old ->
    forall i value, nth_error frames i = Some (hm_claw value) ->
    exists keys older prefix suffix later tail key c,
      names = keys ++ key :: older /\ length keys = i /\
      frames = prefix ++ hm_claw value :: suffix /\ length prefix = i /\
      old = later ++ c :: tail /\ length later = i /\
      hm_constraint_stack rho older suffix tail /\
      hm_lexical_law_at older key value (marked_env c) (marked_body c).
Proof.
  intros rho names frames old Stack.
  induction Stack as
    [|names frames old key c Stack IH Fresh Fact
     |names frames old key c typ Stack IH Fresh Mono
     |names frames old key c value Stack IH Fresh Law];
    intros i v At; destruct i as [|i]; simpl in At; try discriminate.
  - destruct (IH i v At) as
      (keys & older & prefix & suffix & later & tail & k & d &
       Names & Nlen & Frames & Flen & Old & Olen & Tail & L).
    exists (key :: keys), older, (hm_cfact key c :: prefix), suffix,
      (marked_solution_closure rho c :: later), tail, k, d.
    simpl. repeat split; auto.
    + now rewrite Names.
    + now rewrite Frames.
    + now rewrite Old.
  - destruct (IH i v At) as
      (keys & older & prefix & suffix & later & tail & k & d &
       Names & Nlen & Frames & Flen & Old & Olen & Tail & L).
    exists (key :: keys), older, (hm_cmono typ :: prefix), suffix,
      (c :: later), tail, k, d.
    simpl. repeat split; auto.
    + now rewrite Names.
    + now rewrite Frames.
    + now rewrite Old.
  - inversion At; subst v.
    exists [], names, [], frames, [], old, key, c.
    simpl. repeat split; auto.
  - destruct (IH i v At) as
      (keys & older & prefix & suffix & later & tail & k & d &
       Names & Nlen & Frames & Flen & Old & Olen & Tail & L).
    exists (key :: keys), older, (hm_claw value :: prefix), suffix,
      (c :: later), tail, k, d.
    simpl. repeat split; auto.
    + now rewrite Names.
    + now rewrite Frames.
    + now rewrite Old.
Qed.

(** Открытый экземпляр закона, действительно выбранный обратной цепочкой,
    даёт настоящий вывод его RHS на строго меньшей высоте. Контекст здесь
    пока не урезается: перенос в сохранённый хвост является отдельным
    обязательством. *)
Lemma hm_constraint_law_instance_observe :
    forall h r n l ctx B (env : environment B) c p target,
    ranked_uniform_back h r n l ctx B env c p target ->
    forall older key value w,
    hm_lexical_law_instance older key value w env c ->
    exists hb, hb < h /\ p = hm_binding /\
      target = Con (EVar key) w /\
      ranked_uniform hb r n l ctx Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)).
Proof.
  intros h r n l ctx B env c p target Back.
  induction Back; intros older key value w Shape;
    cbn [hm_lexical_law_instance] in Shape; try contradiction.
  destruct Shape as [Query [P Head]].
  subst p. exists h. repeat split; try lia; try reflexivity.
  - now rewrite <- Head.
  - destruct g; cbn [hm_lexical_law_query] in Query; try contradiction.
    destruct Query as [Pred Args]. subst n0.
    eapply hm_ranked_atom_instantiate_transport; [|eassumption].
    rewrite instantiate_runtime. exact Args.
Qed.

(** Выбор закрытого закона также раскрывает его конкретного свидетеля и
    ground RHS. Строгое уменьшение высоты обосновывает рекурсию по
    исходному дереву вывода, но само по себе не удаляет поздние кадры. *)
Lemma hm_constraint_law_observe :
    forall h r n l ctx B (env : environment B) c p target,
    ranked_uniform_back h r n l ctx B env c p target ->
    forall older key,
    hm_lexical_law older key env c ->
    exists value w hb, hm_ground_expression value /\ hb < h /\
      p = hm_binding /\ target = Con (EVar key) w /\
      ranked_uniform hb r n l ctx Empty_set closed_environment
        (MGAtom hm_typeof (args3 value (hm_names older) w)).
Proof.
  intros h r n l ctx B env c p target Back.
  induction Back; intros older key Shape;
    cbn [hm_lexical_law] in Shape; try contradiction.
  destruct Shape as [value [Ground All]].
  match goal with
  | D : ranked_uniform_back _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (hm_constraint_law_instance_observe _ _ _ _ _ _ _ _ _ _
        D older key value witness (All witness))
        as (hb & Less & Pred & Target & RHS)
  end.
  exists value, witness, hb. repeat split; auto; lia.
Qed.

(** Конечное дерево генерации. Список [fresh] перечисляет идентификаторы,
    выделенные для промежуточных типов; его условия свежести проверяются
    отдельно. Это список логических переменных промежуточных типов, а не
    список eigen-имён лексического окружения. Однако [hm_ct_fact] выдаёт
    пустой [fresh], даже если выбранные свидетели фактной ветви содержат
    логические переменные: этот список не является полным перечнем
    переменных специализации. Раскрытие закона вызывается только на
    сохранённом хвосте.
    Само дерево, в том числе все копии RHS, конечно по индуктивному
    определению; его существование для произвольного выражения не задано. *)
Inductive hm_constraint_tree :
    list hm_constraint_frame -> runtime_term -> runtime_term ->
    list equation -> list variable -> Prop :=
| hm_ct_int : forall stack typ,
    hm_constraint_tree stack hint typ [(typ, tint)] []
| hm_ct_bool : forall stack typ,
    hm_constraint_tree stack hbool typ [(typ, tbool)] []
| hm_ct_mono : forall stack i typ u,
    nth_error stack i = Some (hm_cmono u) ->
    hm_constraint_tree stack (hvar (hm_index i)) typ [(typ, u)] []
| hm_ct_fact : forall stack i typ key c u,
    nth_error stack i = Some (hm_cfact key c) ->
    hm_constraint_fact (marked_binders c) (marked_env c)
      (marked_body c) key u ->
    hm_constraint_tree stack (hvar (hm_index i)) typ [(typ, u)] []
| hm_ct_law : forall prefix older i value typ work fresh,
    length prefix = i ->
    hm_constraint_tree older value typ work fresh ->
    hm_constraint_tree (prefix ++ hm_claw value :: older)
      (hvar (hm_index i)) typ work fresh
| hm_ct_lam : forall stack body typ a b work fresh,
    hm_constraint_tree (hm_cmono (LVar a) :: stack) body (LVar b)
      work fresh ->
    hm_constraint_tree stack (hlam body) typ
      ((typ, tarrow (LVar a) (LVar b)) :: work) (a :: b :: fresh)
| hm_ct_app : forall stack f x typ a wf wx ff fx,
    hm_constraint_tree stack f (tarrow (LVar a) typ) wf ff ->
    hm_constraint_tree stack x (LVar a) wx fx ->
    hm_constraint_tree stack (happ f x) typ (wf ++ wx) (a :: ff ++ fx)
| hm_ct_pair : forall stack x y typ a b wx wy fx fy,
    hm_constraint_tree stack x (LVar a) wx fx ->
    hm_constraint_tree stack y (LVar b) wy fy ->
    hm_constraint_tree stack (hpair x y) typ
      ((typ, tpair (LVar a) (LVar b)) :: wx ++ wy)
      (a :: b :: fx ++ fy)
| hm_ct_let : forall stack value body typ a wv wb fv fb,
    hm_constraint_tree stack value (LVar a) wv fv ->
    hm_constraint_tree (hm_claw value :: stack) body typ wb fb ->
    hm_constraint_tree stack (hlet value body) typ (wv ++ wb)
      (a :: fv ++ fb).

(** Интерпретация узлов дерева при одновременной first-order подстановке.
    Значения типов не ограничены кодами типов HM. *)
Inductive hm_constraint_meaning (rho : variable -> runtime_term) :
    list hm_constraint_frame -> runtime_term -> runtime_term -> Prop :=
| hm_cm_int : forall stack typ,
    instance rho typ = tint ->
    hm_constraint_meaning rho stack hint typ
| hm_cm_bool : forall stack typ,
    instance rho typ = tbool ->
    hm_constraint_meaning rho stack hbool typ
| hm_cm_mono : forall stack i typ u,
    nth_error stack i = Some (hm_cmono u) ->
    instance rho typ = instance rho u ->
    hm_constraint_meaning rho stack (hvar (hm_index i)) typ
| hm_cm_fact : forall stack i typ key c u,
    nth_error stack i = Some (hm_cfact key c) ->
    hm_constraint_fact (marked_binders c) (marked_env c)
      (marked_body c) key u ->
    instance rho typ = instance rho u ->
    hm_constraint_meaning rho stack (hvar (hm_index i)) typ
| hm_cm_law : forall prefix older i value typ,
    length prefix = i ->
    hm_constraint_meaning rho older value typ ->
    hm_constraint_meaning rho (prefix ++ hm_claw value :: older)
      (hvar (hm_index i)) typ
| hm_cm_lam : forall stack body typ a b,
    instance rho typ = tarrow (rho a) (rho b) ->
    hm_constraint_meaning rho (hm_cmono (LVar a) :: stack) body (LVar b) ->
    hm_constraint_meaning rho stack (hlam body) typ
| hm_cm_app : forall stack f x typ a,
    hm_constraint_meaning rho stack f (tarrow (LVar a) typ) ->
    hm_constraint_meaning rho stack x (LVar a) ->
    hm_constraint_meaning rho stack (happ f x) typ
| hm_cm_pair : forall stack x y typ a b,
    instance rho typ = tpair (rho a) (rho b) ->
    hm_constraint_meaning rho stack x (LVar a) ->
    hm_constraint_meaning rho stack y (LVar b) ->
    hm_constraint_meaning rho stack (hpair x y) typ
| hm_cm_let : forall stack value body typ a,
    hm_constraint_meaning rho stack value (LVar a) ->
    hm_constraint_meaning rho (hm_claw value :: stack) body typ ->
    hm_constraint_meaning rho stack (hlet value body) typ.

(** Любая модель всех уравнений конечного дерева удовлетворяет всем его
    синтаксическим узлам, включая каждую отдельную копию закона [let]. *)
Theorem hm_constraint_tree_model :
    forall stack e typ work fresh,
    hm_constraint_tree stack e typ work fresh ->
    forall rho, equations_model rho work ->
    hm_constraint_meaning rho stack e typ.
Proof.
  intros stack e typ work fresh Tree.
  induction Tree; intros rho Model; unfold equations_model in Model.
  - inversion Model; subst. constructor. exact H1.
  - inversion Model; subst. constructor. exact H1.
  - inversion Model; subst. eapply hm_cm_mono; eauto.
  - inversion Model; subst. eapply hm_cm_fact; eauto.
  - eapply hm_cm_law; eauto.
  - inversion Model; subst. eapply hm_cm_lam; [exact H1|].
    apply IHTree. exact H2.
  - apply Forall_app in Model as [Mf Mx].
    eapply hm_cm_app; eauto.
  - inversion Model; subst. apply Forall_app in H2 as [Mx My].
    eapply hm_cm_pair with (a := a) (b := b); eauto.
  - apply Forall_app in Model as [Mv Mb].
    eapply hm_cm_let; eauto.
Qed.

(** Если дерево уже построено и его уравнения совместимы с исходным
    хранилищем, общий теоретико-унификационный результат даёт одну
    principal scoped-модель также и для синтаксической интерпретации дерева.
    Совместность с хранилищем, граница и его нормальность здесь явно
    предполагаются: из одной конечности списка они не следуют. *)
Theorem hm_constraint_tree_scoped_principal :
    forall stack e typ work fresh s,
    hm_constraint_tree stack e typ work fresh ->
    fresh_state s -> equations_below (next_id s) work ->
    scoped_store (store s) -> store_normalizes (store s) ->
    (exists rho, scoped_instance rho /\ store_model rho (store s) /\
      equations_model rho work) ->
    exists out sigma,
      unify work s (Some out) /\
      scoped_instance sigma /\ store_model sigma (store out) /\
      store_model sigma (store s) /\ equations_model sigma work /\
      hm_constraint_meaning sigma stack e typ /\
      forall rho, store_model rho (store s) -> scoped_instance rho ->
        equations_model rho work ->
        exists residual, scoped_instance residual /\
          store_model residual (store out) /\
          forall x, fst x < next_id s ->
            rho x = instance residual (sigma x).
Proof.
  intros stack e typ work fresh s Tree Fresh Below Scoped Normal Model.
  destruct (hm_finite_constraints_scoped_principal work s
    Fresh Below Scoped Normal Model) as
    (out & sigma & Run & Sigma & Out & Input & Equations & Principal).
  exists out, sigma. split; [exact Run|].
  split; [exact Sigma|]. split; [exact Out|]. split; [exact Input|].
  split; [exact Equations|]. split; [|exact Principal].
  eapply hm_constraint_tree_model; eauto.
Qed.

(** Одновременное расширение модели конечным списком назначений.
    При повторении ключа первое назначение имеет приоритет. *)
Fixpoint hm_constraint_extend
    (assignments : list (variable * runtime_term))
    (rho : variable -> runtime_term) (x : variable) : runtime_term :=
  match assignments with
  | [] => rho x
  | (y, t) :: rest =>
      if variable_eq_dec x y then t else hm_constraint_extend rest rho x
  end.

(** Вне конечного списка назначений исходная модель не меняется. *)
Lemma hm_constraint_extend_outside : forall assignments rho x,
    ~ In x (map fst assignments) ->
    hm_constraint_extend assignments rho x = rho x.
Proof.
  induction assignments as [|[y t] rest IH]; intros rho x Outside; simpl in *.
  - reflexivity.
  - destruct (variable_eq_dec x y) as [E|E].
    + subst. exfalso. apply Outside. now left.
    + apply IH. intro Member. apply Outside. now right.
Qed.

(** При попарно различных ключах каждое назначение читается дословно,
    без повторного применения модели к самому присвоенному терму. *)
Lemma hm_constraint_extend_lookup : forall assignments rho x t,
    NoDup (map fst assignments) ->
    In (x, t) assignments ->
    hm_constraint_extend assignments rho x = t.
Proof.
  induction assignments as [|[y u] rest IH]; intros rho x t Unique Member.
  - contradiction.
  - simpl in Member. destruct Member as [E|Member].
    + inversion E; subst. simpl.
      destruct (variable_eq_dec x x); congruence.
    + simpl. destruct (variable_eq_dec x y) as [E|E].
      * subst y. inversion Unique as [|? ? Fresh Tail]; subst.
        exfalso. apply Fresh. apply in_map with (f := fst) in Member.
        exact Member.
      * apply IH; [inversion Unique; assumption|exact Member].
Qed.

(** Если все новые ID не меньше границы, расширение сохраняет старую
    модель одновременно для каждого уровня каждого старого ID. *)
Lemma hm_constraint_extend_same_below : forall assignments rho n,
    Forall (fun xt => n <= fst (fst xt)) assignments ->
    same_below n (hm_constraint_extend assignments rho) rho.
Proof.
  intros assignments rho n Above x Below.
  apply hm_constraint_extend_outside. intro Member.
  apply in_map_iff in Member.
  destruct Member as [[y t] [E Member]]. simpl in E. subst y.
  apply Forall_forall with (x := (x, t)) in Above; auto. simpl in Above. lia.
Qed.

(** Старый терм с ограниченными ID имеет в расширенной модели в точности
    тот же образ; это не требует идемпотентности подстановки. *)
Lemma hm_constraint_extend_old_term : forall assignments rho n t,
    Forall (fun xt => n <= fst (fst xt)) assignments ->
    ids_below n t ->
    instance (hm_constraint_extend assignments rho) t = instance rho t.
Proof.
  intros assignments rho n t Above Below.
  apply instance_same_below with (n := n); [exact Below|].
  now apply hm_constraint_extend_same_below.
Qed.

(** Расширение допустимой модели сохраняет scoped-свойство, если каждый
    записанный терм допустим на уровне своей новой переменной. *)
Lemma hm_constraint_extend_scoped : forall assignments rho,
    scoped_instance rho ->
    Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) assignments ->
    scoped_instance (hm_constraint_extend assignments rho).
Proof.
  induction assignments as [|[y t] rest IH]; intros rho Scoped Values x.
  - exact (Scoped x).
  - inversion Values as [|? ? Value Tail]; subst.
    simpl. destruct (variable_eq_dec x y) as [E|E].
    + subst. exact Value.
    + exact (IH rho Scoped Tail x).
Qed.

(** Совместное конечное назначение произвольных scoped first-order
    свидетелей: никакой сюръективности исходной [rho] не требуется. *)
Theorem hm_constraint_fresh_model_extension :
    forall assignments rho n,
    scoped_instance rho ->
    NoDup (map fst assignments) ->
    Forall (fun xt => n <= fst (fst xt)) assignments ->
    Forall (fun xt => scoped_term (snd (fst xt)) (snd xt)) assignments ->
    exists model,
      scoped_instance model /\ same_below n model rho /\
      forall x t, In (x, t) assignments -> model x = t.
Proof.
  intros assignments rho n Scoped Unique Above Values.
  exists (hm_constraint_extend assignments rho). repeat split.
  - now apply hm_constraint_extend_scoped.
  - now apply hm_constraint_extend_same_below.
  - intros x t Member. now apply hm_constraint_extend_lookup.
Qed.
