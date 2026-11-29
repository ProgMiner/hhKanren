From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Renaming.
Require Export Unification.UnificationEquations.
Require Export Substitution.SubstitutionLower.

(** * Унификация как отношение поиска

    Унификация последовательно обрабатывает уравнения в текущем состоянии.
    Для очередной пары [walk] даёт две разыменованные головы. Если требуется
    связать логическую переменную, [lower] проверяет вхождение и уровни
    и при необходимости выделяет псевдонимы, прежде чем будет добавлена
    сама связь. Здесь задаётся отношение конечного поиска; существование
    вывода на корректных входах будет доказано отдельно. *)

(** Жёсткий конфликт возникает между головами, ни одна из которых не
    является логической переменной: либо внешние конструкторы различны,
    либо различны метки двух констант или двух eigen-переменных. Две пары
    исследуются по компонентам и сами по себе конфликтом не считаются. *)
Inductive clash : runtime_term -> runtime_term -> Prop :=
| Clash_constants : forall c d, c <> d -> clash (Cst c) (Cst d)
| Clash_eigens : forall x y, x <> y -> clash (EVar x) (EVar y)
| Clash_eigen_constant : forall x c, clash (EVar x) (Cst c)
| Clash_constant_eigen : forall c x, clash (Cst c) (EVar x)
| Clash_eigen_pair : forall x a b, clash (EVar x) (Con a b)
| Clash_pair_eigen : forall a b x, clash (Con a b) (EVar x)
| Clash_constant_pair : forall c a b, clash (Cst c) (Con a b)
| Clash_pair_constant : forall a b c, clash (Con a b) (Cst c).

(** Жёсткий конфликт сохраняется инъективным переименованием; в частности,
    различные eigen-переменные не могут слиться. *)
Lemma search_clash_rename : forall a b f,
    (forall x y, f x = f y -> x = y) -> clash a b ->
    clash (search_rename_term f a) (search_rename_term f b).
Proof.
  intros a b f Inj C. inversion C; subst; simpl; constructor; eauto.
Qed.

(** Жёсткий конфликт не устраняется подстановкой: после подстановки остаётся
    различие конструкторов или их меток. Это свойство пригодится при разборе
    конечного отказа унификации. *)
Lemma clash_instance_neq : forall a b rho,
    clash a b -> instance rho a <> instance rho b.
Proof.
  intros a b rho H; inversion H; subst; simpl; congruence.
Qed.

(** Конфликт после обхода исключает равенство исходных образов в любой модели
    хранилища даже без предпосылок свежести и уровней: [walk] сохраняет образ,
    а конфликт подстановкой не устраняется. *)
Lemma walked_clash_no_model : forall s a b a' b' rho,
    walk (store s) a a' -> walk (store s) b b' -> clash a' b' ->
    store_model rho (store s) -> instance rho a <> instance rho b.
Proof.
  intros s a b a' b' rho A B C M E.
  apply (clash_instance_neq _ _ rho C).
  rewrite <- (walk_instance _ _ _ _ A M),
    <- (walk_instance _ _ _ _ B M).
  exact E.
Qed.

(** ** Правила конечного поиска

    [unify_work] обрабатывает список, а [unify_heads] — очередное уравнение
    после разыменования сторон. Равные головы пропускаются. Иначе, если
    обе головы — переменные, связывается левая; две пары дают два уравнения
    в порядке их компонент. Успех возвращает [Some out], явный отказ —
    [None]. Отсутствие конечного вывода не означает [None]. *)
Inductive unify_work : list equation -> state -> option state -> Prop :=
| Unify_done : forall s, unify_work [] s (Some s)
| Unify_walk : forall a b todo s a' b' result,
    walk (store s) a a' -> walk (store s) b b' ->
    unify_heads a' b' todo s result -> unify_work ((a, b) :: todo) s result
with unify_heads :
    runtime_term -> runtime_term -> list equation -> state ->
    option state -> Prop :=
| Unify_equal : forall t todo s result,
    unify_work todo s result -> unify_heads t t todo s result
| Unify_left_failure : forall x t todo s,
    LVar x <> t -> lower x t s None ->
    unify_heads (LVar x) t todo s None
| Unify_left_success : forall x t todo s u s' result,
    LVar x <> t -> lower x t s (Some (u, s')) ->
    unify_work todo (put x u s') result ->
    unify_heads (LVar x) t todo s result
| Unify_right_failure : forall t x todo s,
    non_variable t -> lower x t s None ->
    unify_heads t (LVar x) todo s None
| Unify_right_success : forall t x todo s u s' result,
    non_variable t -> lower x t s (Some (u, s')) ->
    unify_work todo (put x u s') result ->
    unify_heads t (LVar x) todo s result
| Unify_pair : forall a b c d todo s result,
    Con a b <> Con c d ->
    unify_work ((a, c) :: (b, d) :: todo) s result ->
    unify_heads (Con a b) (Con c d) todo s result
| Unify_clash : forall a b todo s,
    clash a b -> unify_heads a b todo s None.

(** Обе стороны каждого уравнения имеют нормальную форму в хранилище [s]. *)
Definition normal_work (s : StoreImpl.t) (work : list equation) : Prop :=
  Forall (fun ab => normalizes s (fst ab) /\ normalizes s (snd ab)) work.

(** Спецификация [unify] требует нормализуемости обеих сторон входных
    уравнений и конечного вывода [unify_work] на исходном списке. Она
    не подменяет вход списком нормальных форм. При нормализуемости
    хранилища отдельное условие на существование этих форм выполняется. *)
Definition unify (work : list equation) (s : state) (result : option state)
    : Prop :=
  normal_work (store s) work /\ unify_work work s result.

(** Нормализации хранилища достаточно для нормализации всех входных уравнений.
    Индукция по списку нормализует обе стороны его головы. *)
Lemma store_normalizes_normal_work : forall s work,
    store_normalizes s -> normal_work s work.
Proof.
  intros s work S; unfold normal_work.
  induction work as [|[a b] todo IH]; constructor; simpl; auto.
  split; apply store_normalizes_term; exact S.
Qed.

(** При нормализующемся хранилище внешняя предпосылка спецификации избыточна.
    В обратную сторону используется нормализация всех уравнений. *)
Lemma unify_iff_unify_work : forall work s result,
    store_normalizes (store s) ->
    (unify work s result <-> unify_work work s result).
Proof.
  intros work s result S; split.
  - intro H; inversion H; assumption.
  - intro H; constructor; [now apply store_normalizes_normal_work|exact H].
Qed.

(** Ориентация уравнения не влияет на жёсткий конфликт. Это позволяет
    использовать одни и те же рассуждения об отказе для обеих сторон;
    доказательство разбирает возможные несовпадения конструкторов и меток. *)
Lemma clash_sym : forall a b, clash a b -> clash b a.
Proof.
  intros a b H; inversion H; subst; constructor; congruence.
Qed.

(** Конфликт сильнее простого синтаксического неравенства: он свидетельствует
    о несовпадении жёстких голов. В частности, конфликтующие термы различны;
    обратное направление для произвольных термов здесь не утверждается. *)
Lemma clash_neq : forall a b, clash a b -> a <> b.
Proof.
  intros a b H; inversion H; subst; congruence.
Qed.

(** Ни одна сторона жёсткого конфликта не является логической переменной;
    это непосредственно следует из разбора конструкторов конфликта. *)
Lemma clash_non_variable : forall a b,
    clash a b -> non_variable a /\ non_variable b.
Proof.
  intros a b H; inversion H; simpl; auto.
Qed.

(** Конфликт в точности означает неравенство непеременных голов, не являющихся
    одновременно парами. Обратное направление — перебор форм обоих термов. *)
Lemma clash_classification : forall a b,
    clash a b <->
    non_variable a /\ non_variable b /\ a <> b /\
    ~ (exists a1 a2 b1 b2, a = Con a1 a2 /\ b = Con b1 b2).
Proof.
  intros a b; split.
  - intro H; repeat split.
    + exact (proj1 (clash_non_variable _ _ H)).
    + exact (proj2 (clash_non_variable _ _ H)).
    + exact (clash_neq _ _ H).
    + inversion H; subst; intros (a1 & a2 & b1 & b2 & E & F);
        discriminate.
  - destruct a, b; simpl; intros (Ha & Hb & Hneq & Hpair);
      try contradiction; try (constructor; congruence).
    exfalso; apply Hpair; do 4 eexists; split; reflexivity.
Qed.

(** При конфликте голов результат обязательно [None]: остальные правила
    несовместимы с формами этих голов. *)
Lemma unify_heads_clash : forall a b todo s result,
    clash a b -> unify_heads a b todo s result -> result = None.
Proof.
  intros a b todo s result Hclash H; inversion H; subst;
    try reflexivity; inversion Hclash; subst; congruence.
Qed.

(** Равные головы могут только пропускаться; инверсия вывода исключает
    связывание, разложение и конфликт. *)
Lemma unify_heads_equal : forall t todo s result,
    unify_heads t t todo s result -> unify_work todo s result.
Proof.
  intros t todo s result H; inversion H; subst; try assumption;
    try contradiction; try (inversion H1; subst; congruence).
  all: try match goal with
    | Hc : clash _ _ |- _ => inversion Hc; subst; congruence
    end.
Qed.

(** Взаимные схемы позволяют доказывать свойства одновременно для списка и
    для обработки его разыменованных голов. *)
Scheme unify_work_ind' := Induction for unify_work Sort Prop
with unify_heads_ind' := Induction for unify_heads Sort Prop.
(** Объединённый принцип согласует индукционные предположения обоих отношений. *)
Combined Scheme unify_mutind from unify_work_ind', unify_heads_ind'.

(** При нулевом уровне допустимых логических листьев успешная обработка
    списка и его головы сохраняет допустимость видимых связей. *)
Lemma unify_leaves_in_zero_mutual : forall L R,
  (forall x, L x -> snd x = 0) ->
  (forall w s r, unify_work w s r ->
    store_leaves_in L R (store s) -> equations_leaves_in L R w ->
    match r with Some out => store_leaves_in L R (store out)
                 | None => True end) /\
  (forall a b w s r, unify_heads a b w s r ->
    store_leaves_in L R (store s) ->
    equations_leaves_in L R ((a,b) :: w) ->
    match r with Some out => store_leaves_in L R (store out)
                 | None => True end).
Proof.
  intros L R Level.
  pose proof (fun x => proj1 (lower_leaves_in_zero_mutual L R Level x))
    as Lower.
  apply unify_mutind; simpl; intros; try assumption; try exact I.
  all: unfold equations_leaves_in in *.
  all: try match goal with
  | W : Forall _ ((_ , _) :: _) |- _ =>
      inversion W as [|ab rest AB Tail]; clear W; subst;
      destruct AB as [A B]; cbn [fst snd term_leaves_in] in A, B
  end.
  - eapply H; [eassumption|]. constructor; [|exact Tail].
    simpl. split; eapply walk_leaves_in; eauto.
  - apply H; assumption.
  - destruct (Lower _ _ _ _ l H0 B) as [-> U].
    apply H; [eapply store_leaves_in_set; eassumption|exact Tail].
  - destruct (Lower _ _ _ _ l H0 A) as [-> U].
    apply H; [eapply store_leaves_in_set; eassumption|exact Tail].
  - apply H; [assumption|]. destruct A, B. repeat constructor; auto.
Qed.

(** Выходное хранилище успешной унификации использует лишь исходные
    допустимые листья. *)
Lemma unify_leaves_in_zero : forall L R work s out,
  (forall x, L x -> snd x = 0) ->
  store_leaves_in L R (store s) -> equations_leaves_in L R work ->
  unify work s (Some out) -> store_leaves_in L R (store out).
Proof.
  intros L R work s out Level Store Work [_ U].
  exact (proj1 (unify_leaves_in_zero_mutual L R Level) _ _ _ U Store Work).
Qed.

(** Успешный поиск сохраняет прежние записи хранилища; для голов нужна их
    свобода в исходном состоянии. Взаимная индукция соединяет расширения
    после [lower], добавления связи и рекурсивного вызова. *)
Lemma unify_lookup_extends_mutual :
  (forall w s r, unify_work w s r -> forall out,
    r = Some out -> lookup_extends (store s) (store out)) /\
  (forall a b w s r, unify_heads a b w s r ->
    lower_head_free s a -> lower_head_free s b -> forall out,
    r = Some out -> lookup_extends (store s) (store out)).
Proof.
  apply unify_mutind; intros; try discriminate.
  - inversion H; subst; unfold lookup_extends; auto.
  - eapply H; [| |exact H0]; unfold lower_head_free; intros y E; subst;
      eapply walk_variable_free; eauto.
  - eauto.
  - eapply lookup_extends_trans; [eapply lower_lookup_extends; eauto |].
    eapply lookup_extends_trans; [apply lookup_extends_put | eauto].
    rewrite (lower_lookup_target _ _ _ _ _ l).
    apply H0 with (y := x); reflexivity.
  - eapply lookup_extends_trans; [eapply lower_lookup_extends; eauto |].
    eapply lookup_extends_trans; [apply lookup_extends_put | eauto].
    rewrite (lower_lookup_target _ _ _ _ _ l).
    apply H1 with (y := x); reflexivity.
  - eauto.
Qed.

(** Успешная унификация расширяет хранилище, не изменяя старые записи.
    Следует из компоненты для списка взаимной индукции. *)
Lemma unify_lookup_extends : forall work s out,
  unify work s (Some out) -> lookup_extends (store s) (store out).
Proof.
  intros work s out H; inversion H; subst.
  eapply (proj1 unify_lookup_extends_mutual); eauto.
Qed.

(** Результат списка и результат обработки голов однозначны. Взаимная индукция
    сопоставляет правила, используя однозначность [walk] и [lower]. *)
Lemma unify_deterministic_mutual :
  (forall w s r, unify_work w s r ->
    forall r', unify_work w s r' -> r = r') /\
  (forall a b w s r, unify_heads a b w s r ->
    forall r', unify_heads a b w s r' -> r = r').
Proof.
  apply unify_mutind; intros;
    match goal with
    | H : unify_work _ _ ?r |- _ = ?r => inversion H; subst; clear H
    | H : unify_heads _ _ _ _ ?r |- _ = ?r => inversion H; subst; clear H
    end;
    try reflexivity; try congruence.
  all: repeat match goal with
    | H : walk _ ?t ?u, H' : walk _ ?t ?v |- _ =>
        first [constr_eq u v; fail 1 |
          let E := fresh in
          pose proof (walk_deterministic _ _ _ _ H H') as E;
          subst]
    end.
  all: try solve [eauto | congruence].
  all: repeat match goal with
    | H : lower ?x ?t ?s ?r, H' : lower ?x ?t ?s ?r' |- _ =>
        first [constr_eq r r'; fail 1 |
          let E := fresh in
          pose proof (lower_deterministic _ _ _ _ _ H H') as E;
          inversion E; subst; clear E]
    end.
  all: try solve [eauto | congruence].
  all: try match goal with
    | H : clash _ _ |- _ => inversion H; subst; simpl in *; congruence
    end.
  all: try solve [simpl in *; contradiction | eauto | congruence].
Qed.

(** Два вывода спецификации на одном входе имеют одинаковый результат;
    это компонента для списка предыдущей взаимной индукции. *)
Lemma unify_deterministic : forall work s r r',
  unify work s r -> unify work s r' -> r = r'.
Proof.
  intros work s r r' H H'. inversion H; inversion H'; subst.
  eapply (proj1 unify_deterministic_mutual); eauto.
Qed.

(** Вернёмся к успешному связыванию: [bind_preserves_normalization] из
    [SubstitutionLower] сохраняет свежесть и нормализуемость прежних термов.
    Для продолжения поиска отсюда получаем нормализуемость хранилища и, по
    монотонности границ, ограниченность оставшихся уравнений. *)
Corollary bind_preserves_search_invariants : forall x t s u mid todo,
    lower x t s (Some (u, mid)) -> fresh_state s ->
    store_normalizes (store s) -> fst x < next_id s ->
    ids_below (next_id s) t -> equations_below (next_id s) todo ->
    fresh_state (put x u mid) /\
    store_normalizes (store (put x u mid)) /\
    equations_below (next_id (put x u mid)) todo.
Proof.
  intros x t s u mid todo L FS SN X T B.
  destruct (bind_preserves_normalization x t s u mid L FS X T)
    as [F [N P]].
  split; [exact F|]. split.
  - intros y v I. apply P, store_normalizes_variable; exact SN.
  - unfold equations_below in *.
    eapply Forall_impl; [|exact B].
    intros [a b] [A B']; split; eapply ids_below_mono; eauto.
Qed.

(** Обход обеих сторон сохраняет их ограниченность, а хвост остаётся ограничен.
    Разбираем ограничение списка и применяем сохранение границ при [walk]. *)
Lemma walked_equation_search_bounds : forall a b a' b' todo s,
    fresh_state s -> equations_below (next_id s) ((a, b) :: todo) ->
    walk (store s) a a' -> walk (store s) b b' ->
    ids_below (next_id s) a' /\ ids_below (next_id s) b' /\
    equations_below (next_id s) todo.
Proof.
  intros a b a' b' todo s FS B WA WB.
  inversion B as [|ab rest [A B'] BT]; subst; simpl in *.
  repeat split; eauto using walk_ids_below.
Qed.

(** В любой ориентации переменной в пройденном уравнении связывание сохраняет
    инварианты поиска. Границы извлекаются после обхода обеих сторон. *)
Corollary walked_bind_preserves_search_invariants :
  forall a b a' b' todo s x t u mid,
    fresh_state s -> store_normalizes (store s) ->
    equations_below (next_id s) ((a, b) :: todo) ->
    walk (store s) a a' -> walk (store s) b b' ->
    ((a' = LVar x /\ b' = t) \/ (a' = t /\ b' = LVar x)) ->
    lower x t s (Some (u, mid)) ->
    fresh_state (put x u mid) /\
    store_normalizes (store (put x u mid)) /\
    equations_below (next_id (put x u mid)) todo.
Proof.
  intros a b a' b' todo s x t u mid FS SN B WA WB Orientation L.
  destruct (walked_equation_search_bounds _ _ _ _ _ _ FS B WA WB)
    as [A [B' BT]].
  assert (X : fst x < next_id s) by
    (destruct Orientation as [[E _] | [_ E]];
     [rewrite E in A; apply A | rewrite E in B'; apply B']; simpl; auto).
  assert (T : ids_below (next_id s) t) by
    (destruct Orientation as [[_ ->] | [-> _]]; assumption).
  eapply bind_preserves_search_invariants; eauto.
Qed.

(** Инвариант успешного результата списка фиксирует свежесть, рост счётчика и
    сохранение нормализуемости; для отказа условие тривиально. *)
Definition work_normalization work s result : Prop :=
  match result with
  | None => True
  | Some out => fresh_state s -> equations_below (next_id s) work ->
      fresh_state out /\ next_id s <= next_id out /\
      (forall v, normalizes (store s) v -> normalizes (store out) v)
  end.

(** Тот же инвариант для списка с заданными головами [a] и [b]. *)
Definition heads_normalization a b todo s result : Prop :=
  work_normalization ((a,b)::todo) s result.

(** Все выводы списка и голов удовлетворяют инварианту нормализации. Взаимная
    индукция использует сохранение при связывании и разбирает пары покомпонентно. *)
Lemma unify_normalization_mutual :
  (forall work s r, unify_work work s r -> work_normalization work s r) /\
  (forall a b todo s r, unify_heads a b todo s r ->
    heads_normalization a b todo s r).
Proof.
  apply unify_mutind; unfold heads_normalization, work_normalization; simpl.
  - intros s FS B; split; [exact FS|]. split; [lia|auto].
  - intros a b todo s a' b' result WA WB U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B; inversion B as [|ab rest [BA BB] BT]; subst; simpl in *.
    apply IH; [exact FS|]. constructor; [|exact BT].
    split; eapply walk_ids_below; eauto.
  - intros t todo s result U IH; destruct result as [out|]; simpl; auto.
    intros FS B; inversion B; subst; eauto.
  - auto.
  - intros x t todo s u mid result NE L U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B; inversion B as [|ab rest [BX BT] BW]; subst; simpl in *.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (bind_preserves_normalization x t s u mid L FS X BT)
      as [FM [NM N]].
    destruct (IH FM (equations_below_mono _ _ _ NM BW)) as [FO [NO NN]].
    split; [exact FO|]. split; [eapply Nat.le_trans; eauto|].
    intros v V; apply NN, N, V.
  - auto.
  - intros t x todo s u mid result NV L U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B; inversion B as [|ab rest [BT BX] BW]; subst; simpl in *.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (bind_preserves_normalization x t s u mid L FS X BT)
      as [FM [NM N]].
    destruct (IH FM (equations_below_mono _ _ _ NM BW)) as [FO [NO NN]].
    split; [exact FO|]. split; [eapply Nat.le_trans; eauto|].
    intros v V; apply NN, N, V.
  - intros a b c d todo s result NE U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B; inversion B as [|ab rest [BA BC] BW]; subst; simpl in *.
    apply ids_below_pair in BA as [BA BB].
    apply ids_below_pair in BC as [BC BD].
    apply IH; [exact FS|]. constructor; [split; assumption|].
    constructor; [split; assumption|exact BW].
  - auto.
Qed.

(** Успешный поиск сохраняет свежесть и нормализуемость при ограниченном входе;
    это непосредственная специализация взаимного инварианта. *)
Theorem unify_work_preserves_normalization : forall work s out,
    unify_work work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work ->
    fresh_state out /\ next_id s <= next_id out /\
    (forall t, normalizes (store s) t -> normalizes (store out) t).
Proof.
  intros work s out U; exact (proj1 unify_normalization_mutual work s _ U).
Qed.

(** То же сохранение для внешней спецификации: извлекаем вывод поиска. *)
Corollary unify_preserves_normalization : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work ->
    fresh_state out /\ next_id s <= next_id out /\
    (forall t, normalizes (store s) t -> normalizes (store out) t).
Proof.
  intros work s out U; inversion U; subst.
  eapply unify_work_preserves_normalization; eauto.
Qed.

(** Если исходное хранилище нормализуется, успешная унификация сохраняет и это
    свойство: применяем сохранение нормализуемости к каждой переменной. *)
Theorem unify_preserves_store_normalization : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> store_normalizes (store s) ->
    fresh_state out /\ next_id s <= next_id out /\
    store_normalizes (store out) /\
    (forall t, normalizes (store s) t -> normalizes (store out) t).
Proof.
  intros work s out U FS B S.
  destruct (unify_preserves_normalization work s out U FS B) as [F [N P]].
  split; [exact F|]. split; [exact N|]. split; [|exact P].
  intros x t I; apply P, store_normalizes_variable; exact S.
Qed.
