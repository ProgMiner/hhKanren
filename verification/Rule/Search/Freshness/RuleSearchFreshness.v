From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.

(** * Свежесть выделенных имён [vs] вдоль Rule-поиска

    Файл исследует и доказывает инварианты, которые нужны для семантики
    случая [GRule] и которые НЕ следуют из одной лишь
    [RuleSearchInvariantsStore.answer_lookup_extends]: последняя говорит, что
    хранилище только расширяется, но ничего не говорит о том, появляются ли
    в нём выделенные имена [vs] и их образы.

    Главный вопрос раздела — «может ли унификация, исполняющая запрос
    [query] ПОСЛЕ выделения [vs], косвенно ввести эти имена в хранилище
    ответа». Для корректного начального листа запроса — нет; для этого
    нужны инварианты продолжений, а не только отдельных унификаций:

    - новые логические переменные [LVar] создаются с идентификатором
      [next_id s] операцией [fresh] и при [Lower_younger]; всеобщая цель
      отдельно создаёт eigen-переменную [EVar] с тем же идентификатором;
    - [next_id] вдоль поиска не убывает, а после подготовки [prepare] он уже
      строго больше идентификаторов всех [v ∈ vs]
      ([prepare_spec]: [next_id s' = next_id s + n], а [vs] — это ровно
      [next_id s], …, [next_id s + n - 1]);
    - следовательно, ни одно сгенерированное имя не совпадает с [v ∈ vs];
    - остальные имена унификация берёт из уже существующих термов
      (уравнений и образов хранилища), а [vs] в них отсутствуют по
      индуктивному предположению.

    Формально это [unify_preserves_absent] ниже: успешная унификация
    сохраняет отсутствие [vs] в хранилище, если [vs] отсутствуют во входном
    хранилище и во всех сторонах уравнений, а идентификаторы [vs] строго
    меньше [next_id]. Унификационные переходы Rule-поиска покрыты
    следствиями [step_eq_preserves_absent],
    [step_back_atom_preserves_absent], [step_back_implies_preserves_absent].
    Слабый инвариант [tree_fresh] сохраняет слишком мало данных:
    контрпример в файле тестов RuleSearchFreshnessExamples опровергает его
    сохранение на шаге. В [RuleSearchFreshnessProof] доказано сохранение
    усиленного [tree_fresh_strong], проверяющего продолжения. Свежесть производной
    программной формулы доказана в [RuleSearchFreshnessSupport].

    Согласование сопоставления (связь [σX] с запросом и посылкой) разобрано
    в [Rule.Preparation.RulePreparationMatchingSemantics]; здесь доказывается только синтаксическая
    часть — свежесть [vs] и сохранение [dom σ ⊆ vs]. *)

(** ** Базовые определения отсутствия

    [store_absent vs st] — «ни одно имя из [vs] не встречается в видимых
    связях [st]»: ни как ключ, ни внутри образа. [rt_absent vs t] — то же
    для терма. [vs_below vs n] — «все идентификаторы [vs] строго меньше
    [n]», то есть [vs] выделены до границы [n]. *)

Definition store_absent (vs : list variable) (st : StoreImpl.t) : Prop :=
  (forall v, In v vs -> StoreImpl.lookup v st = None) /\
  (forall x t, StoreImpl.lookup x st = Some t ->
     forall v, In v vs -> ~ occurs v t).

(** Ни одна отслеживаемая логическая переменная не встречается в
    runtime-терме. Это условие не запрещает eigen-переменные с теми же
    числовыми компонентами. *)
Definition rt_absent (vs : list variable) (t : runtime_term) : Prop :=
  forall v, In v vs -> ~ occurs v t.

(** Идентификаторы всех отслеживаемых имён строго ниже границы счётчика. *)
Definition vs_below (vs : list variable) (n : nat) : Prop :=
  forall v, In v vs -> fst v < n.

(** Пустое хранилище не содержит ни одного имени. *)
Lemma store_absent_empty : forall vs, store_absent vs StoreImpl.empty.
Proof.
  intros vs; split.
  - intros v _; apply StoreImpl.lookup_empty.
  - intros x t L; rewrite StoreImpl.lookup_empty in L; discriminate L.
Qed.

(** Отсутствие в паре распадается на компоненты. *)
Lemma rt_absent_con : forall vs a b,
    rt_absent vs (Con a b) -> rt_absent vs a /\ rt_absent vs b.
Proof.
  intros vs a b H; split; intros v I O.
  - apply (H v I); now apply Occurs_left.
  - apply (H v I); now apply Occurs_right.
Qed.

(** Отсутствие отслеживаемых имён в [LVar x] влечёт [x ∉ vs]. *)
Lemma rt_absent_var_inv : forall vs x,
    rt_absent vs (LVar x) -> ~ In x vs.
Proof.
  intros vs x H I; apply (H x I); constructor.
Qed.

(** Отсутствие сохраняется при переходе к подсписку отслеживаемых имён. *)
Lemma rt_absent_mono : forall vs ws t,
    (forall v, In v ws -> In v vs) -> rt_absent vs t -> rt_absent ws t.
Proof.
  intros vs ws t S A v I; apply (A v (S v I)).
Qed.

(** [vs_below] монотонен по границе. *)
Lemma vs_below_mono : forall vs n m,
    n <= m -> vs_below vs n -> vs_below vs m.
Proof. intros vs n m L H v I; apply H in I; lia. Qed.

(** ** Добавление связи сохраняет отсутствие

    Если [x ∉ vs] и образ [u] не содержит [vs], то [set x u st] снова не
    содержит [vs]. Свежесть ключа [x] в [st] НЕ требуется: [set] лишь
    добавляет запись в голову списка, поэтому для [v ∈ vs] поиск
    проходит дальше, а единственная новая видимая запись — [(x, u)].
    Это важно для унификации: голова [LVar x] после [walk] свободна, но
    пользоваться свободой ключа в инварианте отсутствия не нужно. *)

Lemma store_absent_set : forall vs st x u,
    store_absent vs st ->
    ~ In x vs ->
    rt_absent vs u ->
    store_absent vs (StoreImpl.set x u st).
Proof.
  intros vs st x u [Keys Imgs] Xnotin Unot; split.
  - intros v I. destruct (variable_eq_dec v x) as [E|E].
    + subst v; exfalso; exact (Xnotin I).
    + rewrite StoreImpl.lookup_set_neq by exact E. apply Keys; exact I.
  - intros y t L v I.
    destruct (variable_eq_dec y x) as [E|E].
    + subst y; rewrite StoreImpl.lookup_set_eq in L; injection L as E2; subst t.
      exact (Unot v I).
    + rewrite StoreImpl.lookup_set_neq in L by exact E.
      exact (Imgs y t L v I).
Qed.

(** ** Разыменование сохраняет отсутствие

    [walk] раскрывает только голову: свободная переменная остаётся собой
    (её имя не из [vs], поскольку исходный терм чист), а переход по связи
    ведёт в образ хранилища, который чист по [store_absent]. *)

Lemma walk_absent : forall st t u vs,
    walk st t u -> store_absent vs st -> rt_absent vs t -> rt_absent vs u.
Proof.
  intros st t u vs W; induction W; intros A T.
  - exact T.
  - apply IHW; [exact A|].
    exact (proj2 A x t H).
  - intros v I O; inversion O.
  - intros v I O; inversion O.
  - exact T.
Qed.

(** ** Понижение уровня сохраняет отсутствие

    [lower] либо отказывает, либо возвращает терм и состояние. В успешном
    случае: [next_id] не убывает, новый терм чист, новое хранилище чисто.
    Единственное место, где появляется новое имя, — [Lower_younger], и это
    имя имеет идентификатор [next_id s]; по [vs_below] оно не из [vs]. *)

Definition lower_absent_prop (vs : list variable)
    (r : runtime_term) (s : state)
    (o : option (runtime_term * state)) : Prop :=
  vs_below vs (next_id s) ->
  rt_absent vs r ->
  store_absent vs (store s) ->
  match o with
  | None => True
  | Some (u, out) =>
      next_id s <= next_id out /\ rt_absent vs u /\ store_absent vs (store out)
  end.

(** Взаимная индукция по [lower]/[lower_head]. *)
Lemma lower_absent_mutual : forall vs x,
  (forall r s o, lower x r s o -> lower_absent_prop vs r s o) /\
  (forall r s o, lower_head x r s o -> lower_absent_prop vs r s o).
Proof.
  intros vs x.
  apply lower_mutind; unfold lower_absent_prop.
  - (* Lower_walk *) intros t0 s0 u0 result w l IH B T A.
    destruct result as [[u1 out]|]; simpl in *.
    + apply (IH B).
      * exact (walk_absent _ _ _ _ w A T).
      * exact A.
    + trivial.
  - (* Lower_occurs *) intros s0 B T A; trivial.
  - (* Lower_variable *) intros y s0 ne l B T A. split; [lia|]. split; assumption.
  - (* Lower_younger *) intros y s0 ne l B T A. split; [unfold put; simpl; lia|]. split.
    + (* новое имя [next_id s] не из [vs] *)
      intros v I O; inversion O; subst v.
      specialize (B _ I); simpl in B; lia.
    + (* put по ключу [y], которого нет в [vs]; образ чист *)
      assert (Y : ~ In y vs) by (apply rt_absent_var_inv; exact T).
      apply store_absent_set.
      * exact A.
      * exact Y.
      * intros v I O; inversion O; subst v.
        specialize (B _ I); simpl in B; lia.
  - (* Lower_eigen *) intros y s0 l B T A. split; [unfold put; simpl; lia|]. split; assumption.
  - (* Lower_escape *) intros y s0 l B T A; trivial.
  - (* Lower_constant *) intros c s0 B T A. split; [unfold put; simpl; lia|]. split; assumption.
  - (* Lower_pair_left_failure *) intros a b s0 l IH B T A; trivial.
  - (* Lower_pair_right_failure *)
    intros a b s0 a' s' l IH l0 IH0 B T A; trivial.
  - (* Lower_pair_success *)
    intros a b s0 a' b' s' s'' l IH l0 IH0 B T A.
    assert (Hca := rt_absent_con vs a b T). destruct Hca as [Ta Tb].
    destruct (IH B Ta A) as [N1 [Ua Sa]].
    assert (B' : vs_below vs (next_id s'))
      by (apply (vs_below_mono vs (next_id s0) (next_id s')); [exact N1|exact B]).
    destruct (IH0 B' Tb Sa) as [N2 [Ub Sb]].
    split; [lia|]. split.
    + intros v I O; inversion O as [|? ? O1|? ? O2]; subst.
      * exact (Ua v I O1).
      * exact (Ub v I O2).
    + exact Sb.
Qed.

(** Следствие для одного шага понижения. *)
Corollary lower_preserves_absent : forall vs x t s u mid,
    lower x t s (Some (u, mid)) ->
    vs_below vs (next_id s) ->
    rt_absent vs t ->
    store_absent vs (store s) ->
    next_id s <= next_id mid /\ rt_absent vs u /\ store_absent vs (store mid).
Proof.
  intros vs x t s u mid L B T A.
  exact (proj1 (lower_absent_mutual vs x) t s (Some (u, mid)) L B T A).
Qed.

(** ** Унификация сохраняет отсутствие

    Свойство для списка уравнений и для обработки голов; гипотезы —
    отсутствие [vs] в хранилище и во всех сторонах уравнений. *)

Definition work_absent (vs : list variable) (work : list equation) : Prop :=
  Forall (fun ab => rt_absent vs (fst ab) /\ rt_absent vs (snd ab)) work.

Definition unify_absent_prop (vs : list variable)
    (work : list equation) (s : state) (o : option state) : Prop :=
  vs_below vs (next_id s) ->
  work_absent vs work ->
  store_absent vs (store s) ->
  match o with
  | None => True
  | Some out => store_absent vs (store out)
  end.

Definition heads_absent_prop (vs : list variable)
    (a b : runtime_term) (todo : list equation) (s : state)
    (o : option state) : Prop :=
  vs_below vs (next_id s) ->
  rt_absent vs a ->
  rt_absent vs b ->
  work_absent vs todo ->
  store_absent vs (store s) ->
  match o with
  | None => True
  | Some out => store_absent vs (store out)
  end.

(** Взаимная индукция по выводу унификации. *)
Lemma unify_absent_mutual : forall vs,
  (forall w s o, unify_work w s o -> unify_absent_prop vs w s o) /\
  (forall a b w s o, unify_heads a b w s o -> heads_absent_prop vs a b w s o).
Proof.
  intros vs.
  apply unify_mutind; unfold unify_absent_prop, heads_absent_prop.
  - (* Unify_done *) intros s0 B W A; exact A.
  - (* Unify_walk *) intros a b todo s0 a' b' result w w0 u IHp B W A.
    destruct (Forall_inv W) as [Ta Tb].
    pose proof (Forall_inv_tail W) as Trest.
    apply (IHp B); [| |exact Trest|exact A].
    + exact (walk_absent _ _ _ _ w A Ta).
    + exact (walk_absent _ _ _ _ w0 A Tb).
  - (* Unify_equal *) intros t todo s0 result u IHp B Tt1 Tt2 W A.
    exact (IHp B W A).
  - (* Unify_left_failure *)
    intros x t todo s0 ne l B Tx Tt W A; trivial.
  - (* Unify_left_success *)
    intros x t todo s0 u s' result ne l u0 IHp B Tx Tt W A.
    destruct (lower_preserves_absent vs x t s0 u s' l B Tt A) as [N [U S']].
    apply (IHp (vs_below_mono vs (next_id s0) (next_id (put x u s')) N B) W).
    apply store_absent_set.
    + exact S'.
    + exact (rt_absent_var_inv vs x Tx).
    + exact U.
  - (* Unify_right_failure *)
    intros t x todo s0 nv l B Tt Tx W A; trivial.
  - (* Unify_right_success *)
    intros t x todo s0 u s' result nv l u0 IHp B Tt Tx W A.
    destruct (lower_preserves_absent vs x t s0 u s' l B Tt A) as [N [U S']].
    apply (IHp (vs_below_mono vs (next_id s0) (next_id (put x u s')) N B) W).
    apply store_absent_set.
    + exact S'.
    + exact (rt_absent_var_inv vs x Tx).
    + exact U.
  - (* Unify_pair *) intros a b c d todo s0 result ne u0 IHp B Ta Tb W A.
    apply (IHp B).
    + apply rt_absent_con with (a := a) (b := b) in Ta; destruct Ta as [Ta1 Ta2].
      apply rt_absent_con with (a := c) (b := d) in Tb; destruct Tb as [Tb1 Tb2].
      constructor; [split; assumption|].
      constructor; [split; assumption|exact W].
    + exact A.
  - (* Unify_clash *) intros a b todo s0 cl B Ta Tb W A; trivial.
Qed.

(** Успешная унификация не вводит [vs]: итоговое хранилище чисто. *)
Theorem unify_preserves_absent : forall vs work s out,
    unify work s (Some out) ->
    vs_below vs (next_id s) ->
    work_absent vs work ->
    store_absent vs (store s) ->
    store_absent vs (store out).
Proof.
  intros vs work s out U B W A.
  destruct U as [_ UW].
  exact (proj1 (unify_absent_mutual vs) work s (Some out) UW B W A).
Qed.

(** Готовые следствия для конкретных форм уравнений поиска. *)
Lemma work_absent_single : forall vs a b,
    rt_absent vs a -> rt_absent vs b -> work_absent vs [(a, b)].
Proof. intros vs a b Ta Tb. constructor; [split; assumption|constructor]. Qed.

Lemma work_absent_pair : forall vs a b c d,
    rt_absent vs a -> rt_absent vs b -> rt_absent vs c -> rt_absent vs d ->
    work_absent vs [(a, b); (c, d)].
Proof.
  intros vs a b c d Ta Tb Tc Td.
  constructor; [split; assumption|].
  constructor; [split; assumption|constructor].
Qed.

(** ** Свежесть после подготовки [GRule]

    Успешная [prepare] выделяет ровно [n] имён [next_id s], …, [next_id s+n-1]
    и не трогает хранилище. Поэтому:

    - идентификаторы [vs] строго меньше [next_id s'] (и [vs] попарно
      различны);
    - если входное состояние свежее ([fresh_state s]), то [vs] отсутствуют в
      [store s'] — как ключи и внутри образов: у образов все идентификаторы
      меньше [next_id s], а у [vs] — не меньше;
    - [dom σ ⊆ vs] — это компонент [prepare_spec]. *)

(** Все выделенные имена имеют идентификатор не меньше исходной границы. *)
Lemma allocate_fresh_above : forall level n s v,
    In v (fst (RP.allocate_fresh level n s)) -> next_id s <= fst v.
Proof.
  intros level n s v I.
  pose proof (RP.allocate_fresh_bounds level n s) as B.
  rewrite Forall_forall in B. destruct (B _ I) as [B1 _]. lia.
Qed.

(** Все выделенные имена имеют уровень выделения. *)
Lemma allocate_fresh_level : forall level n s v,
    In v (fst (RP.allocate_fresh level n s)) -> snd v = level.
Proof.
  intros level n s v I.
  pose proof (RP.allocate_fresh_bounds level n s) as B.
  rewrite Forall_forall in B. destruct (B _ I) as [_ B2]. exact B2.
Qed.

(** Хранилище с границей [n] не содержит имён, идентификаторы которых не
    меньше [n]: ни как ключи (это [store_below]), ни внутри образов
    (по [ids_below]). *)
Lemma store_below_absent : forall st n vs,
    store_below n st ->
    (forall v, In v vs -> n <= fst v) ->
    store_absent vs st.
Proof.
  intros st n vs B Above; split.
  - intros v I. apply lookup_above_bound with (n := n); [exact B|].
    apply Above; exact I.
  - intros x t L v I O.
    destruct (B _ _ L) as [_ Ids].
    pose proof (occurs_id_in_term_ids t v O) as Oi.
    pose proof (Ids _ Oi) as Lb.
    pose proof (Above _ I) as La. lia.
Qed.

(** Свежий [store s] не содержит [vs], выделенных не ниже его границы. *)
Lemma fresh_state_absent : forall s vs,
    fresh_state s ->
    (forall v, In v vs -> next_id s <= fst v) ->
    store_absent vs (store s).
Proof.
  intros s vs FS Above.
  exact (store_below_absent (store s) (next_id s) vs FS Above).
Qed.

(** Список [vs] — это ровно результат [allocate_fresh]; удобно зафиксировать
    это равенством, чтобы не раскрывать [prepare] в каждой лемме. *)
Lemma prepare_vs_eq : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  vs = fst (RP.allocate_fresh level n s).
Proof.
  intros B level s S env q n a d vs a' d' sigma s' P.
  unfold RP.prepare in P.
  destruct (RP.allocate_fresh level n s) as [vs0 s0] eqn:E.
  destruct (RP.match_closed_goals (store s) S env vs0
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs0) n a) q)
    as [sg|] eqn:Im; [|discriminate].
  injection P as Ev Ea Ed Es Es'. subst vs0. reflexivity.
Qed.

(** Все [v ∈ vs] имеют идентификатор не меньше [next_id s]. *)
Lemma prepare_vs_above : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  forall v, In v vs -> next_id s <= fst v.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' P v I.
  rewrite (prepare_vs_eq B level s S env q n a d vs a' d' sigma s' P) in I.
  exact (allocate_fresh_above level n s v I).
Qed.

(** Уровень каждого [v ∈ vs] равен уровню выделения. *)
Lemma prepare_vs_level : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  forall v, In v vs -> snd v = level.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' P v I.
  rewrite (prepare_vs_eq B level s S env q n a d vs a' d' sigma s' P) in I.
  exact (allocate_fresh_level level n s v I).
Qed.

(** Подготовка: [vs] лежит ниже новой границы. *)
Lemma prepare_vs_below : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  vs_below vs (next_id s').
Proof.
  intros B level s S env q n a d vs a' d' sigma s' P v I.
  destruct (RP.prepare_spec B level s S env q n a d vs a' d' sigma s' P)
    as [Len [ND [Next [Same _]]]].
  rewrite (prepare_vs_eq B level s S env q n a d vs a' d' sigma s' P) in I.
  pose proof (RP.allocate_fresh_bounds level n s) as Bd.
  rewrite Forall_forall in Bd. destruct (Bd _ I) as [B1 _]. rewrite Next. lia.
Qed.

(** Подготовка: [vs] свежи относительно результирующего хранилища. *)
Theorem prepare_store_absent : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  fresh_state s ->
  store_absent vs (store s').
Proof.
  intros B level s S env q n a d vs a' d' sigma s' P FS.
  destruct (RP.prepare_spec B level s S env q n a d vs a' d' sigma s' P)
    as [Len [ND [Next [Same _]]]].
  rewrite Same.
  apply fresh_state_absent; [exact FS|].
  exact (prepare_vs_above B level s S env q n a d vs a' d' sigma s' P).
Qed.

(** Область [σX] лежит в [vs]: компонент [prepare_spec]. *)
Theorem prepare_sigma_domain : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  forall x t, StoreImpl.lookup x sigma = Some t -> In x vs.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' P.
  exact (proj1 (proj2 (proj2 (proj2 (proj2
    (RP.prepare_spec B level s S env q n a d vs a' d' sigma s' P)))))).
Qed.

(** ** Свежесть формул и окружений

    Синтаксическая свежесть формул определяется через список логических имён
    [term_logical_support]/[goal_logical_support] (см. [Terms] и
    [PureFormulas]); связанные имена [BVar] в неё не входят — их значения
    берутся из окружения, свежесть которого проверяется отдельно. *)

Definition term_fresh {B} (vs : list variable) (t : term B) : Prop :=
  forall v, In v vs -> ~ In v (term_logical_support t).

(** Свежесть формулы означает отсутствие имён [vs] в списках логических переменных
    всех её термов; при [GRule] проверяются все четыре компонента. *)
Fixpoint goal_fresh {B} (vs : list variable) (g : RF.goal B) : Prop :=
  match g with
  | RF.GAtom _ t => term_fresh vs t
  | RF.GEq a b => term_fresh vs a /\ term_fresh vs b
  | RF.GTrue | RF.GFalse => True
  | RF.GAnd a b | RF.GOr a b => goal_fresh vs a /\ goal_fresh vs b
  | RF.GExists a | RF.GForall a => goal_fresh vs a
  | RF.GImplies d a => clause_fresh vs d /\ goal_fresh vs a
  | RF.GRule q _ a d k =>
      goal_fresh vs q /\ goal_fresh vs a /\ clause_fresh vs d /\ goal_fresh vs k
  end
(** Свежесть программной формулы проверяется взаимно со свежестью цели:
    для импликации проверяются посылка и терм головы, для квантора и
    конъюнкции — соответствующие подформулы. *)
with clause_fresh {B} (vs : list variable) (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ t => term_fresh vs t
  | RF.DImplies g _ t => goal_fresh vs g /\ term_fresh vs t
  | RF.DForall d => clause_fresh vs d
  | RF.DAnd d e => clause_fresh vs d /\ clause_fresh vs e
  end.

(** Окружение свежо, если каждый его runtime-терм не содержит имён [vs]. *)
Definition env_fresh (vs : list variable) {B} (env : environment B) : Prop :=
  forall b, rt_absent vs (env b).

(** Для замыкания проверяются и программная формула, и её окружение. *)
Definition closure_fresh (vs : list variable) (c : RF.closure) : Prop :=
  env_fresh vs (RF.closure_env c) /\
  clause_fresh vs (RF.closure_clause c).

(** Контекст свеж, когда свежо каждое входящее в него замыкание. *)
Definition ctx_fresh (vs : list variable) (ctx : RF.context) : Prop :=
  Forall (closure_fresh vs) ctx.

(** Для runtime-термов принадлежность списку логических переменных
    равносильна вхождению. *)
Lemma runtime_support_occurs : forall (t : runtime_term) (x : variable),
    In x (term_logical_support t) <-> occurs x t.
Proof.
  intros t; induction t as [y|y|z|c|a IHa b IHb]; intros x; simpl.
  - split; intro H.
    + destruct H as [E|[]]. subst y. constructor.
    + inversion H. subst. left. reflexivity.
  - split; intro H; inversion H.
  - destruct z.
  - split; intro H; inversion H.
  - rewrite in_app_iff. split.
    + intros [H|H].
      * apply Occurs_left. apply IHa. exact H.
      * apply Occurs_right. apply IHb. exact H.
    + intros H; inversion H as [|? ? Ha|? ? Hb]; subst.
      * left. apply IHa. exact Ha.
      * right. apply IHb. exact Hb.
Qed.

(** [rt_absent] эквивалентно отсутствию в списке логических переменных. *)
Lemma rt_absent_support : forall vs t,
    rt_absent vs t <-> forall v, In v vs -> ~ In v (term_logical_support t).
Proof.
  intros vs t; split; intros H v I J.
  - apply (H v I). apply runtime_support_occurs; exact J.
  - apply (H v I). apply runtime_support_occurs; exact J.
Qed.

(** Список логических переменных [lift_runtime] совпадает со списком
    исходного терма. *)
Lemma lift_runtime_logical_support : forall B (t : runtime_term),
    term_logical_support (lift_runtime (B := B) t) = term_logical_support t.
Proof.
  intros B t; induction t as [x|x|z|c|a IHa b IHb]; simpl.
  - reflexivity.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** ** Инстанциация сохраняет свежесть

    Если формула свежа, а все значения окружения чисты, то её runtime-образ
    (результат [instantiate]) не содержит [vs]. *)

(** Свежесть пары распадается на компоненты. *)
Lemma term_fresh_con : forall vs B (a b : term B),
    term_fresh vs (Con a b) -> term_fresh vs a /\ term_fresh vs b.
Proof.
  intros vs B a b T; split; intros v I J.
  - apply (T v I). simpl. apply in_or_app. left. exact J.
  - apply (T v I). simpl. apply in_or_app. right. exact J.
Qed.

(** Инстанциация свежего терма в свежем окружении даёт runtime-терм,
    не содержащий имён из [vs]. *)
Lemma instantiate_fresh : forall vs B (t : term B) env,
    term_fresh vs t -> env_fresh vs env -> rt_absent vs (instantiate env t).
Proof.
  intros vs B t; induction t as [x|x|b|c|a IHa b IHb]; intros env T E; simpl.
  - intros v I O; apply (T v I). simpl; inversion O; auto.
  - intros v I O; inversion O.
  - apply E.
  - intros v I O; inversion O.
  - destruct (term_fresh_con vs B a b T) as [Ta Tb].
    intros v I O; inversion O as [|? ? O1|? ? O2]; subst.
    + exact (IHa env Ta E v I O1).
    + exact (IHb env Tb E v I O2).
Qed.

(** Формула, корректная с границей [bound], свежа для любого [vs] с
    идентификаторами не меньше [bound]. *)
Lemma term_fresh_wf : forall vs B (t : term B) bound level,
    (forall v, In v vs -> bound <= fst v) ->
    PureFormulas.formula_term_wf bound level t ->
    term_fresh vs t.
Proof.
  intros vs B t; induction t as [x|x|b|c|a IHa b IHb];
    intros bound level Above W; simpl in *.
  - intros v I H; destruct H as [E|[]]. subst v.
    destruct W as [Bd _]; simpl in Bd.
    pose proof (Above x I) as A; lia.
  - intros v I H; exact H.
  - intros v I H; simpl in H; inversion H.
  - intros v I H; simpl in H; inversion H.
  - intros v I H; simpl in H; apply in_app_iff in H; destruct H as [H|H].
    + apply (IHa bound level Above (proj1 W) v I H).
    + apply (IHb bound level Above (proj2 W) v I H).
Qed.

(** Свежесть целей и программных формул из их корректности. *)
Lemma goal_fresh_wf : forall vs,
  (forall B (g : RF.goal B) bound level,
     (forall v, In v vs -> bound <= fst v) ->
     RF.goal_wf bound level g -> goal_fresh vs g) /\
  (forall B (d : RF.clause B) bound level,
     (forall v, In v vs -> bound <= fst v) ->
     RF.clause_wf bound level d -> clause_fresh vs d).
Proof.
  intros vs.
  apply (RF.formula_mutual_ind
    (fun B (g : RF.goal B) => forall bound level,
        (forall v, In v vs -> bound <= fst v) ->
        RF.goal_wf bound level g -> goal_fresh vs g)
    (fun B (d : RF.clause B) => forall bound level,
        (forall v, In v vs -> bound <= fst v) ->
        RF.clause_wf bound level d -> clause_fresh vs d)).
  - intros B p t bound level A W. simpl. exact (term_fresh_wf vs B t bound level A W).
  - intros B a b bound level A W. simpl.
    exact (conj (term_fresh_wf vs B a bound level A (proj1 W))
                (term_fresh_wf vs B b bound level A (proj2 W))).
  - intros B bound level A W; exact I.
  - intros B bound level A W; exact I.
  - intros B a IHa b IHb bound level A W; simpl.
    exact (conj (IHa bound level A (proj1 W)) (IHb bound level A (proj2 W))).
  - intros B a IHa b IHb bound level A W; simpl.
    exact (conj (IHa bound level A (proj1 W)) (IHb bound level A (proj2 W))).
  - intros B a IHa bound level A W; simpl. exact (IHa bound level A W).
  - intros B a IHa bound level A W; simpl. exact (IHa bound level A W).
  - intros B d IHd a IHa bound level A W; simpl.
    exact (conj (IHd bound level A (proj1 W)) (IHa bound level A (proj2 W))).
  - intros B q IHq n a IHa d IHd k IHk bound level A W; simpl.
    destruct W as [Wq [Wa [Wd Wk]]].
    exact (conj (IHq bound level A Wq)
      (conj (IHa bound level A Wa) (conj (IHd bound level A Wd)
        (IHk bound level A Wk)))).
  - intros B p t bound level A W; simpl. exact (term_fresh_wf vs B t bound level A W).
  - intros B g IHg p t bound level A W; simpl.
    exact (conj (IHg bound level A (proj1 W))
                (term_fresh_wf vs B t bound level A (proj2 W))).
  - intros B d IHd bound level A W; simpl. exact (IHd bound level A W).
  - intros B d IHd e IHe bound level A W; simpl.
    exact (conj (IHd bound level A (proj1 W)) (IHe bound level A (proj2 W))).
Qed.

(** ** Нормализация сохраняет свежесть

    Если терм не содержит [vs], а хранилище их не содержит, то и его
    нормальная форма их не содержит: нормализация лишь разыменовывает
    переменные и спускается в пары, а образы связей чисты по
    [store_absent]. *)

Lemma normal_absent : forall s t u vs,
    normal s t u -> rt_absent vs t -> store_absent vs s -> rt_absent vs u.
Proof.
  intros s t u vs N; induction N; intros T A.
  - exact (walk_absent _ _ _ _ H A T).
  - intros v I O; inversion O.
  - intros v I O; inversion O.
  - pose proof (walk_absent _ _ _ _ H A T) as W.
    apply rt_absent_con in W. destruct W as [Wa Wb].
    intros v I O; inversion O as [|? ? O1|? ? O2]; subst.
    + exact (IHN1 Wa A v I O1).
    + exact (IHN2 Wb A v I O2).
Qed.

(** Нормализация терма сохраняет свежесть формулы. *)
Lemma norm_term_absent : forall s S B (t : term B) vs,
    term_fresh vs t -> store_absent vs s ->
    term_fresh vs (RP.norm_term s S t).
Proof.
  intros s S B t; induction t as [x|x|b|c|a IHa b IHb]; intros vs T A; simpl.
  - unfold term_fresh. rewrite lift_runtime_logical_support.
    assert (Hx : rt_absent vs (LVar x)).
    { intros w Jw O; inversion O; subst.
      apply (T x Jw). simpl. left. reflexivity. }
    intros v I J. apply runtime_support_occurs in J.
    exact (normal_absent s (LVar x) (normal_form s S (LVar x)) vs
      (normal_form_correct s S (LVar x)) Hx A v I J).
  - exact T.
  - exact T.
  - exact T.
  - destruct (term_fresh_con vs B a b T) as [Ta Tb].
    unfold term_fresh. intros v I J. simpl in J.
    apply in_app_iff in J. destruct J as [J|J].
    + exact (IHa vs Ta A v I J).
    + exact (IHb vs Tb A v I J).
Qed.

(** ** Свежесть деревьев поддерживаемого фрагмента

    [inst_tree] и нормализация листьев [tree_map_term] сохраняют отсутствие
    [vs] в частном древовидном фрагменте. Действительная подготовка
    [prepare] вызывает [match_closed_goals] и полный формульный
    сопоставитель; свежесть его результата устанавливается в
    [RuleSearchFreshnessSupport.prepare_match_store_absent]. *)

Definition tree_absent (vs : list variable) (x : RP.goal_tree Empty_set) : Prop :=
  forall v, In v vs -> ~ RP.tree_occurs v x.

Lemma inst_tree_absent : forall vs,
  (forall B (g : RF.goal B), goal_fresh vs g ->
     forall (env : environment B) (t : RP.goal_tree Empty_set),
       env_fresh vs env ->
       RP.inst_tree env g = Some t -> tree_absent vs t) /\
  (forall B (d : RF.clause B), True).
Proof.
  intros vs.
  apply (RF.formula_mutual_ind
    (fun B (g : RF.goal B) => goal_fresh vs g ->
       forall (env : environment B) (t : RP.goal_tree Empty_set),
         env_fresh vs env ->
         RP.inst_tree env g = Some t -> tree_absent vs t)
    (fun B (d : RF.clause B) => True)).
  - intros B p u GQ env tg E I. simpl in I. injection I as <-.
    intros v Iv O. simpl in O.
    exact (instantiate_fresh vs B u env GQ E v Iv O).
  - intros B a b GQ env tg I E. simpl in E. injection E as <-.
    destruct GQ as [Ga Gb]. intros v Iv O. simpl in O. destruct O as [O|O].
    + exact (instantiate_fresh vs B a env Ga I v Iv O).
    + exact (instantiate_fresh vs B b env Gb I v Iv O).
  - intros B GQ env tg E I. simpl in I. injection I as <-.
    intros v Iv O; simpl in O; exact O.
  - intros B GQ env tg E I. simpl in I. injection I as <-.
    intros v Iv O; simpl in O; exact O.
  - intros B g Hg h Hh GQ env tg E I. simpl in I.
    destruct (RP.inst_tree env g) as [t1|] eqn:Eg; [|discriminate].
    destruct (RP.inst_tree env h) as [t2|] eqn:Eh; [|discriminate].
    injection I as <-. destruct GQ as [Gg Gh].
    intros v Iv O; simpl in O. destruct O as [O|O].
    + exact (Hg Gg env t1 E Eg v Iv O).
    + exact (Hh Gh env t2 E Eh v Iv O).
  - intros B g Hg h Hh GQ env tg E I. simpl in I.
    destruct (RP.inst_tree env g) as [t1|] eqn:Eg; [|discriminate].
    destruct (RP.inst_tree env h) as [t2|] eqn:Eh; [|discriminate].
    injection I as <-. destruct GQ as [Gg Gh].
    intros v Iv O; simpl in O. destruct O as [O|O].
    + exact (Hg Gg env t1 E Eg v Iv O).
    + exact (Hh Gh env t2 E Eh v Iv O).
  - intros B a Ha GQ env tg E I. simpl in I. discriminate I.
  - intros B a Ha GQ env tg E I. simpl in I. discriminate I.
  - intros B d Hd a Ha GQ env tg E I. simpl in I. discriminate I.
  - intros B q Hq n a Ha d Hd k Hk GQ env tg E I. simpl in I. discriminate I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
Qed.

(** Нормализация листьев сохраняет отсутствие [vs]. *)
Lemma tree_map_norm_absent : forall s S x vs,
    tree_absent vs x -> store_absent vs s ->
    tree_absent vs (RP.tree_map_term (RP.norm_term s S) x).
Proof.
  intros s S x; induction x as [p t|a b| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros vs T A.
  - intros v I O. simpl in O.
    pose proof (norm_term_absent s S Empty_set t vs
      (proj1 (rt_absent_support vs t) T) A) as H.
    apply (proj2 (runtime_support_occurs (RP.norm_term s S t) v)) in O.
    exact (H v I O).
  - intros v I O. simpl in O. destruct O as [O|O].
    + pose proof (norm_term_absent s S Empty_set a vs
        (proj1 (rt_absent_support vs a) (fun w J Wo => T w J (or_introl Wo))) A) as H.
      apply (proj2 (runtime_support_occurs (RP.norm_term s S a) v)) in O.
      exact (H v I O).
    + pose proof (norm_term_absent s S Empty_set b vs
        (proj1 (rt_absent_support vs b) (fun w J Wo => T w J (or_intror Wo))) A) as H.
      apply (proj2 (runtime_support_occurs (RP.norm_term s S b) v)) in O.
      exact (H v I O).
  - intros v I O; simpl in O; exact O.
  - intros v I O; simpl in O; exact O.
  - intros v I O; simpl in O; destruct O as [O|O].
    + exact (IH1 vs (fun w J Wo => T w J (or_introl Wo)) A v I O).
    + exact (IH2 vs (fun w J Wo => T w J (or_intror Wo)) A v I O).
  - intros v I O; simpl in O; destruct O as [O|O].
    + exact (IH1 vs (fun w J Wo => T w J (or_introl Wo)) A v I O).
    + exact (IH2 vs (fun w J Wo => T w J (or_intror Wo)) A v I O).
Qed.

(** ** Список логических переменных дерева фрагмента

    Для перехода от свежести запроса (список логических имён формулы) к
    [tree_absent] нужен список всех логических переменных дерева,
    входящих в его листья. *)

Fixpoint tree_support (x : RP.goal_tree Empty_set) : list variable :=
  match x with
  | RP.GTAtom _ t => term_logical_support t
  | RP.GTEq a b => term_logical_support a ++ term_logical_support b
  | RP.GTTrue | RP.GTFalse => []
  | RP.GTAnd x1 x2 | RP.GTOr x1 x2 =>
      tree_support x1 ++ tree_support x2
  end.

Lemma tree_support_occurs : forall x v,
    In v (tree_support x) <-> RP.tree_occurs v x.
Proof.
  intros x; induction x as [p t|a b| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros v; simpl.
  - apply runtime_support_occurs.
  - rewrite in_app_iff. split.
    + intros [H|H]; [left|right]; [apply runtime_support_occurs|apply runtime_support_occurs]; exact H.
    + intros [H|H]; [left|right]; [apply runtime_support_occurs|apply runtime_support_occurs]; exact H.
  - tauto.
  - tauto.
  - rewrite in_app_iff. split.
    + intros [H|H]; [left|right]; [apply IH1|apply IH2]; exact H.
    + intros [H|H]; [left|right]; [apply IH1|apply IH2]; exact H.
  - rewrite in_app_iff. split.
    + intros [H|H]; [left|right]; [apply IH1|apply IH2]; exact H.
    + intros [H|H]; [left|right]; [apply IH1|apply IH2]; exact H.
Qed.

Lemma tree_absent_iff_support : forall vs x,
    tree_absent vs x <->
    forall v, In v vs -> ~ In v (tree_support x).
Proof.
  intros vs x; split; intros H v I J.
  - apply (H v I). apply tree_support_occurs; exact J.
  - apply (H v I). apply tree_support_occurs; exact J.
Qed.

(** ** Семантическая свобода [vs] в модели хранилища

    Если [vs] отсутствуют в хранилище, то их значения не ограничены
    моделью: любую реализацию можно переопределить на [vs], не разрушив
    реализацию. Это семантическое выражение свежести: хранилище не
    «связывает» [vs]. *)

Section Frame.
  Context (M : kripke_model).

  Lemma eval_runtime_occurs_agree' : forall B C (rho : valuation M B)
      (sigma : valuation M C) t,
      (forall x, occurs x t -> logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      eval_runtime M rho t = eval_runtime M sigma t.
  Proof.
    intros B C rho sigma t; induction t as [x|x|z|c|a IHa b IHb];
      intros L E; unfold eval_runtime; simpl.
    - apply L; constructor.
    - apply E.
    - destruct z.
    - reflexivity.
    - f_equal.
      + apply IHa; [intros y O; apply L|exact E]; now apply Occurs_left.
      + apply IHb; [intros y O; apply L|exact E]; now apply Occurs_right.
  Qed.

  Lemma realizes_reassign_absent : forall s vs
      (rho rho' : valuation M Empty_set),
      store_absent vs s ->
      (forall x, ~ In x vs -> logical_value M rho' x = logical_value M rho x) ->
      (forall x, eigen_value M rho' x = eigen_value M rho x) ->
      SubstitutionSemantics.realizes M rho s ->
      SubstitutionSemantics.realizes M rho' s.
  Proof.
    intros s vs rho rho' [Keys Imgs] L E R x t Lu.
    assert (Hag : eval_runtime M rho' t = eval_runtime M rho t).
    { apply eval_runtime_occurs_agree'.
      - intros y O. apply L. intro I. exact (Imgs x t Lu y I O).
      - exact E. }
    rewrite Hag.
    assert (X : ~ In x vs) by (intro I; rewrite (Keys x I) in Lu; discriminate Lu).
    rewrite (L x X). apply R. exact Lu.
  Qed.
End Frame.

(** ** Свежесть в шагах унификации поиска

    Три перехода Rule-поиска, выполняющие унификацию, сохраняют отсутствие
    [vs] в хранилище ответа. Это прямое применение
    [unify_preserves_absent]: стороны уравнений получаются
    инстанцированием формул/целей, свежих по [goal_fresh]/[clause_fresh]. *)

Lemma step_eq_preserves_absent : forall B (env : environment B)
    (a b : term B) a' b' (s s' : state) vs,
    vs_below vs (next_id s) ->
    store_absent vs (store s) ->
    goal_fresh vs (RF.GEq a b) ->
    env_fresh vs env ->
    instantiate env a = a' ->
    instantiate env b = b' ->
    unify [(a', b')] s (Some s') ->
    store_absent vs (store s').
Proof.
  intros B env a b a' b' s s' vs Below Abs [Ta Tb] Ef Ia Ib U.
  apply (unify_preserves_absent vs [(a', b')] s s' U Below).
  - apply work_absent_single.
    + rewrite <- Ia. apply instantiate_fresh; assumption.
    + rewrite <- Ib. apply instantiate_fresh; assumption.
  - exact Abs.
Qed.

(** Обратный вывод по атому: голова [t] программной формулы инстанцируется и
    унифицируется с целью. *)
Lemma step_back_atom_preserves_absent : forall B (env : environment B)
    (t : term B) h target (s s' : state) vs,
    vs_below vs (next_id s) ->
    store_absent vs (store s) ->
    term_fresh vs t ->
    env_fresh vs env ->
    rt_absent vs target ->
    instantiate env t = h ->
    unify [(h, target)] s (Some s') ->
    store_absent vs (store s').
Proof.
  intros B env t h target s s' vs Below Abs Tf Ef Tt Ih U.
  apply (unify_preserves_absent vs [(h, target)] s s' U Below).
  - apply work_absent_single.
    + rewrite <- Ih. apply (instantiate_fresh vs B t env); assumption.
    + exact Tt.
  - exact Abs.
Qed.

(** Обратный вывод по программному правилу: та же унификация головы. *)
Lemma step_back_implies_preserves_absent : forall B (env : environment B)
    (g : RF.goal B) (t : term B) h target (s s' : state) vs,
    vs_below vs (next_id s) ->
    store_absent vs (store s) ->
    term_fresh vs t ->
    env_fresh vs env ->
    rt_absent vs target ->
    instantiate env t = h ->
    unify [(h, target)] s (Some s') ->
    store_absent vs (store s').
Proof.
  intros B env g t h target s s' vs Below Abs Tf Ef Tt Ih U.
  exact (step_back_atom_preserves_absent B env t h target s s'
    vs Below Abs Tf Ef Tt Ih U).
Qed.

(** ** Свежесть производной программной формулы (обязательство)


    [RD.derive] строит программную формулу [∀X′∀Y. σX θ d'] из образа запроса [q],
    открытого заключения [d'] и хранилища сопоставления [σX]. Если [q],
    [a'], [d'], окружение, хранилище состояния и образы [σX] не содержат
    внешних имён [vsx], а [match_vs] не пересекается с [vsx], то и
    производная программная формула не содержит [vsx]. Ниже свойство задано как
    утверждение; его доказательство
    [derived_clause_fresh_proof] находится в
    [RuleSearchFreshnessSupport] и использует сохранение свежести
    подстановкой, нормализацией и замыканием. *)

(** Для хранилища сопоставления здесь требуется свежесть видимых образов;
    отсутствие отслеживаемых имён среди ключей этим условием не задаётся. *)
Definition match_store_fresh (vs : list variable) (st : StoreImpl.t) : Prop :=
  forall x t, StoreImpl.lookup x st = Some t -> rt_absent vs t.

Definition derived_clause_fresh : Prop :=
  forall B (s : state) (S : store_normalizes (store s))
    (env : environment B) (q a' : RF.goal B) (d' : RF.clause B)
    (match_vs : list variable) (sigma : StoreImpl.t)
    (vsx progs : list variable),
  store_absent vsx (store s) ->
  goal_fresh vsx q ->
  goal_fresh vsx a' ->
  clause_fresh vsx d' ->
  env_fresh vsx env ->
  (forall v, In v match_vs -> ~ In v vsx) ->
  match_store_fresh vsx sigma ->
  clause_fresh vsx
    (RD.derive s S env q a' d' match_vs sigma progs).

(** ** Инвариант свежести вдоль всей трассы поиска

    [tree_fresh vs t] фиксирует: на каждом активном узле [vs] лежат ниже
    [next_id], отсутствуют в хранилище и в проверяемых формулах и
    окружениях. Соответствующие случаи унификации используют
    [step_eq_preserves_absent],
    [step_back_atom_preserves_absent] и
    [step_back_implies_preserves_absent]; подготовка [GRule] хранилище не
    меняет и выделяет имена не ниже [next_id]. Однако [RProduct] не
    проверяет сохранённое продолжение, а [RRuleProduct] не проверяет все
    данные сопоставления. Поэтому этот инвариант не сохраняется каждым
    шагом; контрпример и сильный инвариант даны в
    [RuleSearchFreshnessProof]. *)

Definition leaf_fresh (vs : list variable) {B} (ctx : RF.context)
    (env : environment B) (g : RF.goal B) (s : state) : Prop :=
  vs_below vs (next_id s) /\
  store_absent vs (store s) /\
  ctx_fresh vs ctx /\
  env_fresh vs env /\
  goal_fresh vs g.

Definition prepare_node_fresh (vs : list variable) {B} (ctx : RF.context)
    (env : environment B) (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) (s : state) : Prop :=
  vs_below vs (next_id s) /\
  store_absent vs (store s) /\
  ctx_fresh vs ctx /\
  env_fresh vs env /\
  goal_fresh vs q /\
  goal_fresh vs a /\
  clause_fresh vs d /\
  goal_fresh vs k.

Definition select_node_fresh (vs : list variable) (ctx rest : RF.context)
    (target : runtime_term) (s : state) : Prop :=
  vs_below vs (next_id s) /\
  store_absent vs (store s) /\
  ctx_fresh vs ctx /\
  ctx_fresh vs rest /\
  rt_absent vs target.

Definition backchain_node_fresh (vs : list variable) {B} (ctx : RF.context)
    (env : environment B) (d : RF.clause B) (target : runtime_term)
    (s : state) : Prop :=
  vs_below vs (next_id s) /\
  store_absent vs (store s) /\
  ctx_fresh vs ctx /\
  env_fresh vs env /\
  clause_fresh vs d /\
  rt_absent vs target.

Definition rule_continuation_fresh (vs : list variable)
    (k : RS.rule_continuation) : Prop :=
  ctx_fresh vs (RS.rr_context k) /\
  env_fresh vs (RS.rr_env k) /\
  goal_fresh vs (RS.rr_query k) /\
  goal_fresh vs (RS.rr_open_premise k) /\
  clause_fresh vs (RS.rr_open_conclusion k) /\
  goal_fresh vs (RS.rr_continuation k).

Fixpoint tree_fresh (vs : list variable) (t : RS.search_tree) : Prop :=
  match t with
  | RS.RLeaf ctx env level g s => leaf_fresh vs ctx env g s
  | RS.RSelect ctx rest level _ target s => select_node_fresh vs ctx rest target s
  | RS.RBackchain ctx env level d _ target s =>
      backchain_node_fresh vs ctx env d target s
  | RS.RPrepare ctx env level q n a d k s =>
      prepare_node_fresh vs ctx env q n a d k s
  | RS.RSum lhs rhs => tree_fresh vs lhs /\ tree_fresh vs rhs
  | RS.RProduct lhs _ => tree_fresh vs lhs
  | RS.RRuleProduct lhs k =>
      tree_fresh vs lhs /\ rule_continuation_fresh vs k
  end.

(** ** Перенос инварианта по трассе (условный результат)

    [step_fresh_obligation] — ровно недостающая часть: каждый переход
    сохраняет [tree_fresh], а метка ответа даёт [store_absent]. При этой
    гипотезе перенос по достижимости доказывается полностью: инвариант
    начального листа переходит на каждый достижимый узел, а ответ несёт
    отсутствие [vs] в своём хранилище.

    Эта гипотеза в действительности ложна: контрпример с продолжением
    обычного произведения построен в тестах.
    Условное следствие ниже остаётся корректным, но для фактического ответа
    следует пользоваться доказанным сильным инвариантом. *)

Definition step_fresh_obligation : Prop :=
  forall (vs : list variable) (t : RS.search_tree) (l : RS.label)
    (next : RS.configuration),
  tree_fresh vs t -> RS.step t l next ->
  (match l with
   | RS.RAnswer s => store_absent vs (store s)
   | _ => True
   end) /\
  (match next with
   | RS.RStop => True
   | RS.RRunning u => tree_fresh vs u
   end).

Section FreshTrace.
  Variable Obl : step_fresh_obligation.

  (** Инвариант переносится по любому конечному продолжению. *)
  Lemma tree_fresh_reaches : forall (vs : list variable)
      (t u : RS.search_tree),
      tree_fresh vs t -> RS.tree_reaches t u -> tree_fresh vs u.
  Proof.
    intros vs t u Inv R; revert Inv.
    induction R as [t|t l v w Stp R IH]; intro Inv.
    - exact Inv.
    - apply IH.
      exact (proj2 (Obl vs t l (RS.RRunning v) Inv Stp)).
  Qed.

  Theorem answer_store_absent : forall (vs : list variable) B
      (ctx : RF.context) (env : environment B) level (g : RF.goal B)
      (s : state) (u : RS.search_tree) (out : state)
      (next : RS.configuration),
    tree_fresh vs (RS.RLeaf ctx env level g s) ->
    RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
    RS.step u (RS.RAnswer out) next ->
    store_absent vs (store out).
  Proof.
    intros vs B ctx env level g s u out next Inv R Stp.
    exact (proj1 (Obl vs u (RS.RAnswer out) next
      (tree_fresh_reaches vs _ _ Inv R) Stp)).
  Qed.
End FreshTrace.

(** ** Свежесть контекста и окружения из корректности *)

Lemma runtime_wf_term_fresh : forall vs bound level (t : runtime_term),
    (forall v, In v vs -> bound <= fst v) ->
    PureFormulas.runtime_wf bound level t -> term_fresh vs t.
Proof.
  intros vs bound level t Above [B S] v I J.
  apply (proj1 (runtime_support_occurs t v)) in J.
  pose proof (occurs_id_in_term_ids t v J) as Oi.
  pose proof (B _ Oi) as Lb.
  pose proof (Above v I) as La. lia.
Qed.

Lemma env_fresh_of_wf : forall vs B bound level (env : environment B),
    (forall v, In v vs -> bound <= fst v) ->
    @PureFormulas.environment_wf B bound level env -> env_fresh vs env.
Proof.
  intros vs B bound level env Above E b v I J.
  apply (proj2 (runtime_support_occurs (env b) v)) in J.
  exact (runtime_wf_term_fresh vs bound level (env b) Above (E b) v I J).
Qed.

Lemma closure_fresh_of_wf : forall vs (c : RF.closure) bound level,
    (forall v, In v vs -> bound <= fst v) ->
    RF.closure_wf bound level c -> closure_fresh vs c.
Proof.
  intros vs c bound level Above [E C]; split.
  - apply (env_fresh_of_wf vs (RF.closure_binders c) bound level); assumption.
  - exact (proj2 (goal_fresh_wf vs) (RF.closure_binders c)
      (RF.closure_clause c) bound level Above C).
Qed.

Lemma ctx_fresh_of_wf : forall vs (ctx : RF.context) bound level,
    (forall v, In v vs -> bound <= fst v) ->
    RF.context_wf bound level ctx -> ctx_fresh vs ctx.
Proof.
  intros vs ctx bound level Above W.
  induction W as [|c rest C R IH].
  - constructor.
  - constructor.
    + apply (closure_fresh_of_wf vs c bound level); assumption.
    + exact IH.
Qed.

(** ** Начальный лист запроса после подготовки

    Если формулы входа корректны на границе [next_id s], а состояние
    свежее, то лист запроса [q] в состоянии [s'] удовлетворяет
    [tree_fresh]: [vs] ниже [next_id s'] ([prepare_vs_below]), хранилище
    [s'] не содержит [vs] ([prepare_store_absent]), а [q], окружение и
    контекст свежи по [goal_fresh_wf] и [ctx_fresh_of_wf]. *)

Theorem prepare_query_leaf_fresh : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (ctx : RF.context) (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) vs (a' : RF.goal B) (d' : RF.clause B)
    sigma (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  fresh_state s ->
  RF.goal_wf (next_id s) level q ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RF.context_wf (next_id s) level ctx ->
  tree_fresh vs (RS.RLeaf ctx env level q s').
Proof.
  intros B level s S env ctx q n a d k vs a' d' sigma s' P FS Wq We Wc.
  unfold tree_fresh, leaf_fresh.
  split; [|split; [|split; [|split]]].
  - apply (prepare_vs_below B level s S env q n a d vs a' d' sigma s' P).
  - apply (prepare_store_absent B level s S env q n a d vs a' d' sigma s' P
      FS).
  - apply (ctx_fresh_of_wf vs ctx (next_id s) level).
    + intros v I.
      exact (prepare_vs_above B level s S env q n a d vs a' d' sigma s' P v I).
    + exact Wc.
  - apply (env_fresh_of_wf vs B (next_id s) level env).
    + intros v I.
      exact (prepare_vs_above B level s S env q n a d vs a' d' sigma s' P v I).
    + exact We.
  - apply (proj1 (goal_fresh_wf vs) B q (next_id s) level).
    + intros v I.
      exact (prepare_vs_above B level s S env q n a d vs a' d' sigma s' P v I).
    + exact Wq.
Qed.

(** ** Что доказано, а что нет

    Доказано (без аксиом, FE, Eqdep и равенства доказательств):

    - [unify_preserves_absent]: успешная унификация сохраняет отсутствие
      [vs] в хранилище, если [vs] ниже [next_id], отсутствуют во входном
      хранилище и во всех сторонах уравнений. Это точный ответ на вопрос
      «может ли унификация запроса косвенно ввести [vs]»: нет, поскольку
      единственные создаваемые имена имеют идентификатор [next_id], а
      [vs] лежат строго ниже;
    - [lower_preserves_absent], [walk_absent]: те же факты для [lower] и
      [walk] (включая генерацию свежего псевдонима в [Lower_younger]);
    - [step_eq_preserves_absent], [step_back_atom_preserves_absent],
      [step_back_implies_preserves_absent]: унификационные переходы
      Rule-поиска сохраняют отсутствие [vs] в хранилище ответа;
    - [prepare_vs_below], [prepare_store_absent], [prepare_sigma_domain],
      [prepare_vs_level]: свежесть [vs] после подготовки;
    - [term_fresh_wf], [goal_fresh_wf], [instantiate_fresh],
      [norm_term_absent], [normal_absent], [inst_tree_absent],
      [tree_map_norm_absent]: свежесть формул, инстанцирования и
      нормализации;
    - [realizes_reassign_absent]: значения [vs] не ограничены моделью
      хранилища (семантическая свобода свежих имён);
    - [answer_store_absent]: перенос инварианта [tree_fresh] по достижимости
      ПРИ гипотезе [step_fresh_obligation].

    Также доказано: [prepare_query_leaf_fresh] — стартовый лист запроса
    после подготовки удовлетворяет [tree_fresh] при корректности входа.

    Здесь [answer_store_absent] условна и принимает
    [step_fresh_obligation] гипотезой. Эта гипотеза опровергнута в
    тестах; в [RuleSearchFreshnessProof] доказан безусловный перенос для
    усиленного инварианта. Свежесть производной программной формулы
    отдельно доказана в [RuleSearchFreshnessSupport]. *)
