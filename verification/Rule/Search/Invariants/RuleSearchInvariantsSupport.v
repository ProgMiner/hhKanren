From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module M := Matching.

(** * Вспомогательные инварианты для структурной корректности [GRule]

    Этот файл не меняет [RulePreparation] и [RulePreparationDerive]: он доказывает
    недостающие локальные леммы о хранилище образов сопоставления и о
    свежих именах. Контрпример к прежней формулировке обязательства
    производной программной формулы приведён в файле тестов
    RuleSearchInvariantsExamples.

    Содержательная причина усиления такова. Успешная подготовка [prepare]
    строит хранилище сопоставления [sigma] на нормализованных образах
    запроса и открытой посылки. Если это хранилище не ограничено, то
    производная программная формула [derive_ctx], применяющая [sigma] к
    заключению, может содержать имена за пределами текущей границы. Поэтому
    структурный инвариант продолжения [rule_continuation_wf] обязан
    хранить корректность ВСЕХ образов [sigma], а не только корректность
    исходных формул и контекста. Проверка относится к видимым образам
    хранилища сопоставления, а не к хранилищу состояния поиска: эти два
    хранилища играют разные роли. *)

(** ** Хранилище образов сопоставления

    [match_store_wf bound level sigma] говорит, что каждая видимая связь
    хранилища [sigma] является runtime-термом, все идентификаторы которого
    строго меньше [bound], а все уровни не превосходят [level]. Это ровно
    та гарантия, которую [RulePreparationDerive.derive_wf] требует от [sigma]. *)

Definition match_store_wf (bound level : nat) (sigma : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x sigma = Some t ->
    PureFormulas.runtime_wf bound level t.

(** Пустое хранилище корректно при любой границе и уровне. *)
Lemma match_store_wf_empty : forall bound level,
  match_store_wf bound level StoreImpl.empty.
Proof.
  intros bound level x t L. rewrite StoreImpl.lookup_empty in L.
  discriminate.
Qed.

(** Инвариант хранилища образов монотонен по границе и уровню. *)
Lemma match_store_wf_mono : forall sigma n m k l,
  n <= m -> k <= l -> match_store_wf n k sigma -> match_store_wf m l sigma.
Proof.
  intros sigma n m k l N L W x t Lu.
  eapply PureFormulas.runtime_wf_mono; [exact N|exact L|exact (W x t Lu)].
Qed.

(** Сопоставление термов сохраняет инвариант хранилища образов: новая
    связь есть либо прежняя связь, либо сам субъект [b], либо его часть.
    Требуется корректность именно субъекта [b] — правой стороны
    сопоставления, то есть образа запроса. Доказательство повторяет
    рекурсию [match_term] по образцу. *)
Lemma match_term_preserves_store_wf : forall bindable (a b : runtime_term)
    (s out : StoreImpl.t) n level,
  M.match_term bindable a b s = Some out ->
  PureFormulas.runtime_wf n level b ->
  match_store_wf n level s ->
  match_store_wf n level out.
Proof.
  induction a as [x|x|z|c|a1 IH1 a2 IH2]; intros b s out n level Mat Wb Ws;
    cbn [M.match_term] in Mat; try discriminate.
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c0|] eqn:E.
      * destruct (runtime_term_eq_dec c0 b) as [Ecb|Ecb]; try discriminate.
        subst c0. inversion Mat; subst. exact Ws.
      * inversion Mat; subst out; clear Mat.
        intros y t Ly. destruct (variable_eq_dec y x) as [->|N].
        -- rewrite StoreImpl.lookup_set_eq in Ly.
           inversion Ly; subst t. exact Wb.
        -- rewrite (StoreImpl.lookup_set_neq y x b s N) in Ly.
           exact (Ws y t Ly).
    + destruct (runtime_term_eq_dec (LVar x) b) as [E|E]; try discriminate.
      inversion Mat; subst. exact Ws.
  - destruct (runtime_term_eq_dec (EVar x) b) as [E|E]; try discriminate.
    inversion Mat; subst. exact Ws.
  - destruct z.
  - destruct (runtime_term_eq_dec (Cst c) b) as [E|E]; try discriminate.
    inversion Mat; subst. exact Ws.
  - destruct b as [x'|x'|z'|c'|b1 b2]; try discriminate.
    destruct (M.match_term bindable a1 b1 s) as [s'|] eqn:E1; try discriminate.
    destruct Wb as [Wb1 [Ws1 Ws2]].
    apply (IH2 b2 s').
    + exact Mat.
    + split.
      * intros i Hi. apply Wb1. apply in_or_app. right. exact Hi.
      * exact Ws2.
    + apply (IH1 b1 s).
      * exact E1.
      * split.
        -- intros i Hi. apply Wb1. apply in_or_app. left. exact Hi.
        -- exact Ws1.
      * exact Ws.
Qed.

(** ** Листья дерева поддерживаемого фрагмента

    [leaves_wf] требует корректности всех термов-листьев дерева
    [RulePreparation.goal_tree]: атомов и обеих сторон равенств. Это ровно
    то условие на дерево запроса, при котором обход [match_tree]
    сохраняет инвариант хранилища образов. *)

Fixpoint leaves_wf (n level : nat) (y : RP.goal_tree Empty_set) : Prop :=
  match y with
  | RP.GTAtom _ t => PureFormulas.runtime_wf n level t
  | RP.GTEq a b =>
      PureFormulas.runtime_wf n level a /\ PureFormulas.runtime_wf n level b
  | RP.GTTrue => True
  | RP.GTFalse => True
  | RP.GTAnd y1 y2 => leaves_wf n level y1 /\ leaves_wf n level y2
  | RP.GTOr y1 y2 => leaves_wf n level y1 /\ leaves_wf n level y2
  end.

(** Обход дерева сопоставлением сохраняет инвариант хранилища образов:
    на листьях применяется лемма для [match_term], на ветвях — индукция
    с корректными листьями дерева-субъекта (второго аргумента). *)
Lemma match_tree_preserves_store_wf : forall bindable
    (x y : RP.goal_tree Empty_set)
    (s out : StoreImpl.t) n level,
  RP.match_tree bindable x y s = Some out ->
  leaves_wf n level y ->
  match_store_wf n level s ->
  match_store_wf n level out.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s out n level Mat Wy Ws;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in Mat |- *;
    try discriminate; try solve [injection Mat as <-; exact Ws].
  - destruct (Nat.eq_dec p p') as [E|E]; [|discriminate].
    eapply match_term_preserves_store_wf; [exact Mat|exact Wy|exact Ws].
  - destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      [|discriminate].
    destruct Wy as [W1 W2].
    eapply match_term_preserves_store_wf; [exact Mat|exact W2|].
    eapply match_term_preserves_store_wf; [exact E1|exact W1|exact Ws].
  - destruct (RP.match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      [|discriminate].
    destruct Wy as [W1 W2].
    eapply IH2; [exact Mat|exact W2|].
    eapply IH1; [exact E1|exact W1|exact Ws].
  - destruct (RP.match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      [|discriminate].
    destruct Wy as [W1 W2].
    eapply IH2; [exact Mat|exact W2|].
    eapply IH1; [exact E1|exact W1|exact Ws].
Qed.

(** ** Связь проверок [formula_term_wf] и [runtime_wf]

    Для runtime-термов (тип имён [Empty_set]) проверка корректности
    формулы совпадает с проверкой [runtime_wf]; различие только в форме
    записи списка идентификаторов. *)

Lemma formula_term_wf_unfolded : forall n level (t : runtime_term),
  PureFormulas.formula_term_wf n level t <->
  (ids_below n t /\ scoped_term level t).
Proof.
  intros n level t; induction t as [x|x|b|c|a IHa b IHb]; simpl.
  - split.
    + intros [B L]; split.
      * intros i Hi. simpl in Hi. destruct Hi as [E|[]]. subst i. exact B.
      * exact L.
    + intros [B L]; split; [apply (B (fst x))|exact L]; simpl; auto.
  - split.
    + intros [B L]; split.
      * intros i Hi. simpl in Hi. destruct Hi as [E|[]]. subst i. exact B.
      * exact L.
    + intros [B L]; split; [apply (B (fst x))|exact L]; simpl; auto.
  - destruct b.
  - split; [intros _; split|intros _]; auto.
    intros i Hi. simpl in Hi. destruct Hi.
  - split.
    + intros [Wa Wb]. split.
      * apply (proj2 (ids_below_pair n a b)).
        split; [apply (proj1 (IHa))|apply (proj1 (IHb))]; auto.
      * split; [apply (proj1 (IHa))|apply (proj1 (IHb))]; auto.
    + intros [B [Sa Sb]].
      destruct (proj1 (ids_below_pair n a b) B) as [Ba Bb].
      split; [apply (proj2 (IHa))|apply (proj2 (IHb))]; split; auto.
Qed.

(** Нормализация листьев сохраняет их корректность: применяется
    [RulePreparationDerive.norm_term_wf], а совпадение форм проверок обеспечено
    предыдущей леммой. *)
Lemma leaves_norm_wf : forall (s : state)
    (S : store_normalizes (store s)) n level
    (y : RP.goal_tree Empty_set),
  store_below n (store s) -> scoped_store (store s) ->
  leaves_wf n level y ->
  leaves_wf n level (RP.tree_map_term (RP.norm_term (store s) S) y).
Proof.
  intros s S n level y; induction y as
    [p t|a b| | |y1 IH1 y2 IH2|y1 IH1 y2 IH2];
    intros SB SS W; simpl in W |- *.
  - apply formula_term_wf_unfolded. apply RD.norm_term_wf; auto.
    apply formula_term_wf_unfolded. exact W.
  - destruct W as [W1 W2]. split; apply formula_term_wf_unfolded;
      apply RD.norm_term_wf; auto; apply formula_term_wf_unfolded; auto.
  - exact I.
  - exact I.
  - destruct W as [W1 W2]. split; auto.
  - destruct W as [W1 W2]. split; auto.
Qed.

(** ** Интеграция с исполняемой подготовкой

    Корректность хранилища для произвольного типа связанных имён
    предоставляется леммой [RD.prepare_match_store_wf_any]. *)

(** Листья дерева, полученного [inst_tree] из корректного запроса в
    корректном окружении, корректны: на атомах и равенствах работает
    [PureFormulas.instantiate_wf]. *)
Lemma inst_tree_leaves_wf : forall B (env : environment B) n level
    (q : RF.goal B) tq,
  RF.goal_wf n level q ->
  @PureFormulas.environment_wf B n level env ->
  RP.inst_tree env q = Some tq ->
  leaves_wf n level tq.
Proof.
  intros B env n level q.
  induction q as
    [B0 p u|B0 u1 u2|B0|B0|B0 a IHa b IHb|B0 a IHa b IHb|
     B0 a IHa|B0 a IHa|B0 d Hd a|B0 q0 Hq0 n0 a d Hd k];
    intros tq W E I; simpl in W, I.
  - injection I as <-. simpl.
    exact (PureFormulas.instantiate_wf u env n level (instantiate env u)
      W E eq_refl).
  - injection I as <-. simpl. destruct W as [W1 W2]. split.
    + exact (PureFormulas.instantiate_wf u1 env n level
        (instantiate env u1) W1 E eq_refl).
    + exact (PureFormulas.instantiate_wf u2 env n level
        (instantiate env u2) W2 E eq_refl).
  - injection I as <-. simpl. exact I.
  - injection I as <-. simpl. exact I.
  - destruct (RP.inst_tree env a) as [ta|] eqn:Ia; [|discriminate].
    destruct (RP.inst_tree env b) as [tb|] eqn:Ib; [|discriminate].
    injection I as <-. simpl. destruct W as [W1 W2]. split.
    + eapply IHa; eauto.
    + eapply IHb; eauto.
  - destruct (RP.inst_tree env a) as [ta|] eqn:Ia; [|discriminate].
    destruct (RP.inst_tree env b) as [tb|] eqn:Ib; [|discriminate].
    injection I as <-. simpl. destruct W as [W1 W2]. split.
    + eapply IHa; eauto.
    + eapply IHb; eauto.
  - discriminate.
  - discriminate.
  - discriminate.
  - discriminate.
Qed.

(** ** Итоговые гарантии подготовки

    Успешная подготовка локально корректной [GRule]-цели в корректном
    состоянии даёт корректное хранилище образов [sigma] на границе
    [next_id s] и уровне подготовки. *)
Lemma prepare_match_store_wf_of_wf : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' sigma s',
  state_wf s ->
  RF.goal_wf (next_id s) level q ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  match_store_wf (next_id s) level sigma.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' SW QW EW H.
  destruct SW as [FS [SN SS]].
  eapply RD.prepare_match_store_wf_any; eassumption.
Qed.

(** ** Свежие имена

    [fresh_names_wf bound level vs] фиксирует, что каждое выделенное имя
    лежит ниже границы [bound] и имеет уровень выделения [level]. Это
    свойство [allocate_fresh] и его сохранение подготовкой. *)

Definition fresh_names_wf (bound level : nat) (vs : list variable) : Prop :=
  Forall (fun v => fst v < bound /\ snd v = level) vs.

(** Свежие имена монотонны по границе. *)
Lemma fresh_names_wf_mono : forall vs n m level,
  n <= m -> fresh_names_wf n level vs -> fresh_names_wf m level vs.
Proof.
  intros vs n m level N W. unfold fresh_names_wf in *.
  eapply Forall_impl; [|exact W]. intros v [B L]; split; lia.
Qed.

(** Успешная подготовка выделяет имена строго ниже новой границы
    [next_id s'] и ровно на уровне подготовки; это прямое следствие
    [allocate_fresh_bounds] и [allocate_fresh_next]. *)
Lemma prepare_fresh_names_wf : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs a' d' sigma s',
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  fresh_names_wf (next_id s') level vs.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' H.
  unfold RP.prepare in H.
  destruct (RP.allocate_fresh level n s) as [vs0 s0] eqn:AF.
  destruct (RP.match_closed_goals (store s) S env vs0
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs0) n a) q)
    as [sig|] eqn:IM; try discriminate.
  injection H as Ev Ea' Ed' Es Es'.
  subst vs0 s0 a' d' sig.
  pose proof (RP.allocate_fresh_bounds level n s) as Bnd.
  pose proof (RP.allocate_fresh_next level n s) as Nxt.
  rewrite AF in Bnd, Nxt. simpl in Bnd, Nxt.
  unfold fresh_names_wf.
  eapply Forall_impl; [|exact Bnd]. intros v [B1 B2]. split; [|exact B2].
  lia.
Qed.

(** Корректность образов обеспечивается полным формульным сопоставителем. *)
