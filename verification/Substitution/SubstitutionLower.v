From Stdlib Require Import List Arith Lia.
Require Import Terms Renaming.
Require Export Substitution.SubstitutionNormal.

(** * Понижение уровня

    Прежде чем связать переменную [x] с термом, проверяем, можно ли
    представить терм на уровне [x] и не возникнет ли циклическая связь.
    [lower] разыменовывает голову, а [lower_head] разбирает её форму.
    Логическая переменная более высокого уровня получает связь со
    свежим псевдонимом уровня [x]; её исходное имя не меняется.
    Слишком высокую eigen-переменную заменить нельзя. Её обнаружение
    или обнаружение самой [x] даёт конечный отказ [None]. Успех возвращает
    подготовленный терм и состояние с новыми связями. Отсутствие
    конечного вывода, например из-за цикла, не является таким отказом. *)
Inductive lower (x : variable) :
    runtime_term -> state -> option (runtime_term * state) -> Prop :=
(** Сначала получаем голову walk, затем понижаем её. *)
| Lower_walk : forall t s u result,
    walk (store s) t u -> lower_head x u s result -> lower x t s result
(** [lower_head] принимает уже полученную голову; само отношение
    не требует, чтобы логическая переменная в этой позиции была свободна. *)
with lower_head (x : variable) :
    runtime_term -> state -> option (runtime_term * state) -> Prop :=
(** Целевая переменная в голове вызывает occurs-check. *)
| Lower_occurs : forall s,
    lower_head x (LVar x) s None
(** Другая переменная допустимого уровня остаётся без изменений. *)
| Lower_variable : forall y s,
    y <> x -> snd y <= snd x ->
    lower_head x (LVar y) s (Some (LVar y, s))
(** Более молодая логическая переменная получает связь со свежей логической
    переменной на уровне цели. *)
| Lower_younger : forall y s,
    y <> x -> snd x < snd y ->
    let '(v, s') := fresh (snd x) s in
    lower_head x (LVar y) s (Some (v, put y v s'))
(** Eigen-переменная допустимого уровня остаётся без изменений. *)
| Lower_eigen : forall y s,
    snd y <= snd x -> lower_head x (EVar y) s (Some (EVar y, s))
(** Слишком молодая eigen-переменная вызывает конечную неудачу. *)
| Lower_escape : forall y s,
    snd x < snd y -> lower_head x (EVar y) s None
(** Константа возвращается без изменения состояния. *)
| Lower_constant : forall c s,
    lower_head x (Cst c) s (Some (Cst c, s))
(** Неудача на левой компоненте определяет неудачу всей пары. *)
| Lower_pair_left_failure : forall a b s,
    lower x a s None -> lower_head x (Con a b) s None
(** После успеха слева неудача справа даёт неудачу без итогового состояния. *)
| Lower_pair_right_failure : forall a b s a' s',
    lower x a s (Some (a', s')) -> lower x b s' None ->
    lower_head x (Con a b) s None
(** При двух успехах возвращается пара результатов и последнее состояние. *)
| Lower_pair_success : forall a b s a' b' s' s'',
    lower x a s (Some (a', s')) -> lower x b s' (Some (b', s'')) ->
    lower_head x (Con a b) s (Some (Con a' b', s'')).

(** Взаимные схемы индукции по выводам lower и lower_head. *)
Scheme lower_ind' := Induction for lower Sort Prop
with lower_head_ind' := Induction for lower_head Sort Prop.
(** Объединённый принцип взаимной индукции для обоих отношений. *)
Combined Scheme lower_mutind from lower_ind', lower_head_ind'.

(** При нулевом уровне допустимых логических листьев успешное [lower]
    не вводит посторонних листьев и не меняет состояние: ветка выделения
    свежего имени невозможна. *)
Lemma lower_leaves_in_zero_mutual : forall L R,
  (forall x, L x -> snd x = 0) -> forall x,
  (forall t s r, lower x t s r ->
    store_leaves_in L R (store s) -> term_names_satisfy L R t ->
    match r with
    | Some (u, out) => out = s /\ term_names_satisfy L R u
    | None => True
    end) /\
  (forall t s r, lower_head x t s r ->
    store_leaves_in L R (store s) -> term_names_satisfy L R t ->
    match r with
    | Some (u, out) => out = s /\ term_names_satisfy L R u
    | None => True
    end).
Proof.
  intros L R Level x. apply lower_mutind; simpl; intros;
    try solve [exact I | split; auto].
  - apply H; auto. eapply walk_leaves_in; eauto.
  - exfalso. match goal with
    | Y : L ?y, LT : snd x < snd ?y |- _ =>
        rewrite (Level y Y) in LT; lia
    end.
  - match goal with
    | IH1 : _ -> _ -> ?mid = ?s /\ _,
      IH2 : _ -> _ -> ?out = ?mid /\ _,
      S : store_leaves_in _ _ (store ?s),
      T : _ /\ _ |- _ =>
      destruct T as [A B]; destruct (IH1 S A) as [-> A'];
      destruct (IH2 S B) as [-> B']; auto
    end.
Qed.

(** ** Уровни, видимые связи и однозначность результата *)

(** Успешный результат [lower] сохраняет ограничения уровней хранилища. *)
Definition lower_scoped_result (s : state)
    (r : option (runtime_term * state)) : Prop :=
  match r with
  | None => True
  | Some (_, out) => scoped_store (store s) -> scoped_store (store out)
  end.

(** [lower] и обработка головы сохраняют ограничения уровней. Взаимная
    индукция проверяет новую связь с псевдонимом и композицию на парах. *)
Lemma lower_scoped_mutual : forall x,
  (forall t s r, lower x t s r -> lower_scoped_result s r) /\
  (forall t s r, lower_head x t s r -> lower_scoped_result s r).
Proof.
  intro x; apply lower_mutind; unfold lower_scoped_result; simpl; intros;
    try exact I; try assumption.
  - apply scoped_store_cons; [assumption|simpl; lia].
  - eauto.
Qed.

(** Успешный [lower] сохраняет ограничения уровней хранилища по взаимной лемме. *)
Lemma lower_preserves_scoped_store : forall x t s u out,
    lower x t s (Some (u, out)) ->
    scoped_store (store s) -> scoped_store (store out).
Proof.
  intros x t s u out L; exact (proj1 (lower_scoped_mutual x) t s _ L).
Qed.

(** После [walk] переменная в голове свободна. Для самостоятельного вызова
    [lower_head] это не следует из определения, поэтому нужное условие
    выделено отдельно и используется в следующих леммах. *)
Definition lower_head_free (s : state) (t : runtime_term) : Prop :=
  forall y, t = LVar y -> StoreImpl.lookup y (store s) = None.

(** Успешный lower сохраняет прежние связи и значение целевого ключа;
    для lower_head нужна свобода головы. Взаимная индукция рассматривает
    выделение свежего ключа и последовательную обработку пары. *)
Lemma lower_lookup_properties_mutual : forall x,
  (forall t s r, lower x t s r -> forall u out,
    r = Some (u, out) ->
    lookup_extends (store s) (store out) /\
    StoreImpl.lookup x (store out) = StoreImpl.lookup x (store s)) /\
  (forall t s r, lower_head x t s r -> lower_head_free s t ->
    forall u out, r = Some (u, out) ->
    lookup_extends (store s) (store out) /\
    StoreImpl.lookup x (store out) = StoreImpl.lookup x (store s)).
Proof.
  intro x. apply lower_mutind; intros; try discriminate.
  - eapply H; [|exact H0].
    unfold lower_head_free; intros y E; subst.
    eapply walk_variable_free; eauto.
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    split; [unfold lookup_extends; auto | reflexivity].
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    simpl in *; split.
    + apply lookup_extends_cons. match goal with
      | F : lower_head_free _ _ |- _ => apply F with (y := y); reflexivity
      end.
    + apply StoreImpl.lookup_set_neq. congruence.
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    split; [unfold lookup_extends; auto | reflexivity].
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    split; [unfold lookup_extends; auto | reflexivity].
  - match goal with E : Some _ = Some _ |- _ => inversion E; subst end.
    match goal with
    | I : forall u out, Some (?a, ?s) = Some (u, out) -> _,
      J : forall u out, Some (?b, ?q) = Some (u, out) -> _ |- _ =>
        destruct (I a s eq_refl) as [A B];
        destruct (J b q eq_refl) as [C D]
    end.
    split; [eapply lookup_extends_trans; eauto | congruence].
Qed.

(** Успешный lower расширяет хранилище; проекция взаимной леммы. *)
Lemma lower_lookup_extends : forall x t s u out,
  lower x t s (Some (u, out)) -> lookup_extends (store s) (store out).
Proof.
  intros; eapply (proj1 (proj1 (lower_lookup_properties_mutual x) _ _ _ H
    _ _ eq_refl)).
Qed.

(** Успешный lower не изменяет поиск целевой переменной; проекция леммы. *)
Lemma lower_lookup_target : forall x t s u out,
  lower x t s (Some (u, out)) ->
  StoreImpl.lookup x (store out) = StoreImpl.lookup x (store s).
Proof.
  intros; eapply (proj2 (proj1 (lower_lookup_properties_mutual x) _ _ _ H
    _ _ eq_refl)).
Qed.

(** Оба отношения детерминированы, включая неудачу и итоговое состояние;
    взаимная индукция сравнивает walk, ветви условий и результаты подтермов. *)
Lemma lower_deterministic_mutual : forall x,
  (forall t s r, lower x t s r ->
    forall r', lower x t s r' -> r = r') /\
  (forall t s r, lower_head x t s r ->
    forall r', lower_head x t s r' -> r = r').
Proof.
  intro x. apply lower_mutind; intros;
    match goal with
    | H : lower _ _ _ ?r |- _ = ?r => inversion H; subst; clear H
    | H : lower_head _ _ _ ?r |- _ = ?r => inversion H; subst; clear H
    end;
    try reflexivity; try congruence.
  all: try match goal with
    | H : walk _ ?t ?u, H' : walk _ ?t ?v |- _ =>
        pose proof (walk_deterministic _ _ _ _ H H'); subst
    end.
  all: try solve [eauto | congruence].
  all: repeat match goal with
    | IH : forall r, lower _ ?t ?s r -> _ = r,
      H : lower _ ?t ?s _ |- _ =>
        specialize (IH _ H); inversion IH; subst; clear IH
    end.
  all: try solve [eauto | congruence].
  all: try lia.
Qed.

(** Результат lower единственен по проекции взаимной детерминированности. *)
Lemma lower_deterministic : forall x t s r r',
  lower x t s r -> lower x t s r' -> r = r'.
Proof.
  intros. eapply (proj1 (lower_deterministic_mutual x)); eauto.
Qed.

(** Любой конечный вывод понижения, в том числе завершающийся отказом, сначала
    содержит конечный вывод разыменования. Это позволяет извлечь голову ещё
    до разбора результата понижения. *)
Lemma lower_walkable_exists : forall x t s,
  (exists r, lower x t s r) -> walkable (store s) t.
Proof.
  intros x t s [r L]. inversion L; subst. exists u; assumption.
Qed.

(** Если разыменованная голова — пара, конечный вывод понижения обязательно
    содержит обработку её левой компоненты. Детерминированность [walk]
    отождествляет указанную голову с головой внутри исходного вывода. *)
Lemma lower_pair_left_exists : forall x t s a b,
  (exists r, lower x t s r) -> walk (store s) t (Con a b) ->
  exists r, lower x a s r.
Proof.
  intros x t s a b [r L] W. inversion L; subst.
  assert (u = Con a b) by (eapply walk_deterministic; eauto).
  subst u. inversion H0; subst; eauto.
Qed.

(** После успешного левого подвывода существует правый подвывод в его
    итоговом состоянии; используется детерминированность понижения. *)
Lemma lower_pair_right_exists : forall x t s a b v mid,
  (exists r, lower x t s r) -> walk (store s) t (Con a b) ->
  lower x a s (Some (v, mid)) -> exists r, lower x b mid r.
Proof.
  intros x t s a b v mid [r L] W A. inversion L; subst.
  assert (u = Con a b) by (eapply walk_deterministic; eauto).
  subst u. inversion H0; subst;
    try match goal with L : lower _ a s ?r |- _ =>
      pose proof (lower_deterministic _ _ _ _ _ A L) as E;
      inversion E; subst
    end; eauto.
Qed.

(** ** Свежесть и размеры нормальных форм *)

(** Следующие инварианты связывают понижение с нормализацией и завершением
    последующей унификации. *)
(** Успешный результат должен быть пригоден для последующего связывания:
    его переменные свободны, целевая переменная в нём не встречается, а уровни
    не превышают уровня цели. Одновременно сохраняются свежесть, прежние
    младшие связи и нормализуемость термов. Это обязательства при указанных
    входных границах; при неудаче условие ничего не требует. *)
Definition lower_shape x t s result : Prop :=
  match result with
  | None => True
  | Some (u, out) =>
      fresh_state s -> fst x < next_id s -> ids_below (next_id s) t ->
      fresh_state out /\ next_id s <= next_id out /\
      ids_below (next_id out) u /\ scoped_term (snd x) u /\
      unbound_term (store out) u /\ ~ occurs x u /\
      (forall y, snd y <= snd x ->
        StoreImpl.lookup y (store out) = StoreImpl.lookup y (store s)) /\
      (forall v, normalizes (store s) v -> normalizes (store out) v)
  end.

(** Оба отношения удовлетворяют структурным инвариантам; взаимная индукция
    использует свежесть при переименовании и последовательно соединяет пары. *)
Lemma lower_shape_mutual : forall x,
  (forall t s r, lower x t s r -> lower_shape x t s r) /\
   (forall t s r, lower_head x t s r -> walk (store s) t t ->
      lower_shape x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_shape; simpl.
  - intros t s u result W L IH. destruct result as [[v out]|]; simpl; auto.
    intros FS X T. apply IH.
    + eapply walk_head_stable; exact W.
    + exact FS.
    + exact X.
    + eapply walk_ids_below; eauto.
  - auto.
  - intros y s NE LE W FS X T.
    split; [exact FS|]. split; [lia|]. split; [exact T|].
    split; [exact LE|]. split.
    + intros z O; inversion O; subst; eapply walk_variable_free; exact W.
    + split; [intro O; inversion O; subst; contradiction|].
      split; auto.
  - intros y s NE LT W FS X T.
    assert (Y : fst y < next_id s) by (apply T; simpl; auto).
    assert (LY : StoreImpl.lookup y (store s) = None)
      by (eapply walk_variable_free; exact W).
    assert (LF : StoreImpl.lookup (next_id s, snd x) (store s) = None).
    { eapply lookup_above_bound; [exact FS|simpl; lia]. }
    assert (NF : (next_id s, snd x) <> y).
    { intro E; apply (f_equal fst) in E; simpl in E; lia. }
    assert (NX : x <> (next_id s, snd x)).
    { intro E; apply (f_equal fst) in E; simpl in E; lia. }
    split.
    + intros z v I.
      change (StoreImpl.lookup z (StoreImpl.set y (LVar (next_id s, snd x)) (store s)) = Some v) in I.
      destruct (variable_eq_dec z y) as [E|E].
      * subst z; rewrite StoreImpl.lookup_set_eq in I; inversion I; subst; split; [simpl; lia|].
        intros i [<-|[]]; simpl; lia.
      * rewrite StoreImpl.lookup_set_neq in I by exact E.
        destruct (FS _ _ I) as [Z V]; split; [simpl; lia|].
        eapply (ids_below_mono (next_id s)); [simpl; lia|exact V].
    + split; [simpl; lia|]. split.
      * intros i [<-|[]]; simpl; lia.
      * split; [simpl; lia|]. split.
        -- intros z O; inversion O; subst.
           rewrite StoreImpl.lookup_set_neq; [exact LF|exact NF].
        -- split.
           ++ intro O; inversion O; subst; apply NX; assumption.
           ++ split.
              ** intros z Z.
                  change (StoreImpl.lookup z (StoreImpl.set y (LVar (next_id s, snd x))
                    (store s)) = StoreImpl.lookup z (store s)).
                 rewrite StoreImpl.lookup_set_neq; [reflexivity|].
                 intro E; subst; simpl in *; lia.
              ** intros v V; apply normalizes_cons_unbound; [|exact V].
                 intros z O; inversion O; subst.
                 rewrite StoreImpl.lookup_set_neq; [exact LF|exact NF].
  - intros y s LE W FS X T.
    split; [exact FS|]. split; [lia|]. split; [exact T|].
    split; [exact LE|]. split; [intros z O; inversion O|].
    split; [intro O; inversion O|]. split; auto.
  - auto.
  - intros c s W FS X T.
    split; [exact FS|]. split; [lia|]. split; [exact T|].
    split; [exact I|]. split; [intros z O; inversion O|].
    split; [intro O; inversion O|]. split; auto.
  - auto.
  - auto.
  - intros a b s a' b' mid out LA IHA LB IHB W FS X T.
    apply ids_below_pair in T as [TA TB].
    destruct (IHA FS X TA) as [FM [NM [BA [SA [UA [XA [LOWA NA]]]]]]].
    destruct (IHB FM ltac:(lia) ltac:(eapply ids_below_mono; eauto))
      as [FO [NO [BB [SB [UB [XB [LOWB NB]]]]]]].
    split; [exact FO|]. split; [lia|]. split.
    + apply ids_below_pair; split; [eapply ids_below_mono; eauto|exact BB].
    + split; [simpl; auto|]. split.
      * intros y O; inversion O; subst.
        -- rewrite LOWB; [apply UA; assumption|].
           eapply (occurs_scoped a' (snd x) y); eauto.
        -- apply UB; assumption.
      * split.
        -- intro O; inversion O; subst; contradiction.
        -- split.
           ++ intros y Y; rewrite LOWB, LOWA; auto.
           ++ intros v V; apply NB, NA, V.
Qed.

(** Успешный lower сохраняет свежесть и нормализуемость, ограничивает результат
    и не меняет младшие связи; это проекция lower_shape_mutual. *)
Theorem lower_structure : forall x t s u out,
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    fresh_state out /\ next_id s <= next_id out /\
    ids_below (next_id out) u /\ scoped_term (snd x) u /\
    unbound_term (store out) u /\ ~ occurs x u /\
    (forall y, snd y <= snd x ->
      StoreImpl.lookup y (store out) = StoreImpl.lookup y (store s)) /\
    (forall v, normalizes (store s) v -> normalizes (store out) v).
Proof.
  intros x t s u out L; exact (proj1 (lower_shape_mutual x) t s _ L).
Qed.

(** Добавим к успешному понижению запись [x ↦ u]. При указанных границах
    сохраняются свежесть, неубывание счётчика и нормализуемость прежних термов.
    Результат [lower] свободен и не содержит [x], поэтому он остаётся свободным
    и после записи. Для этой леммы свобода ключа [x] не требуется; сохранение
    старых записей при связывании устанавливается отдельно при свободном ключе. *)
Theorem bind_preserves_normalization : forall x t s u mid,
    lower x t s (Some (u, mid)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    fresh_state (put x u mid) /\ next_id s <= next_id (put x u mid) /\
    (forall v, normalizes (store s) v ->
      normalizes (store (put x u mid)) v).
Proof.
  intros x t s u mid L FS X T.
  destruct (lower_structure x t s u mid L FS X T)
    as [FM [NM [BU [SU [UU [NX [LOW N]]]]]]].
  assert (U : unbound_term (StoreImpl.set x u (store mid)) u).
  { intros y O; rewrite StoreImpl.lookup_set_neq.
    - apply UU; exact O.
    - intro E; subst; contradiction. }
  split.
  - intros y v I.
    change (StoreImpl.lookup y (StoreImpl.set x u (store mid)) = Some v) in I.
    destruct (variable_eq_dec y x) as [E|E].
    + subst y; rewrite StoreImpl.lookup_set_eq in I; inversion I; subst; split;
        [simpl; lia|exact BU].
    + rewrite StoreImpl.lookup_set_neq in I by exact E. apply FM; exact I.
  - split; [exact NM|]. intros v V.
    apply normalizes_cons_unbound; [exact U|now apply N].
Qed.


(** Для оценки действия [lower] на произвольный терм используем лемму
    [normal_root_rename_size] из [SubstitutionNormal]: отдельное выделение
    псевдонима сохраняет размер нормальной формы. Инвариант ниже утверждает то
    же для всей успешной операции при условиях свежести и ограниченности;
    неудача не накладывает требований. *)
Definition lower_preserves_size (x : variable) (t : runtime_term) (s : state)
    (r : option (runtime_term * state)) : Prop :=
  match r with
  | None => True
  | Some (_, out) =>
      fresh_state s -> fst x < next_id s -> ids_below (next_id s) t ->
      forall v a b, normal (store s) v a -> normal (store out) v b ->
        term_size a = term_size b
  end.

(** Взаимная индукция доказывает сохранение размера: выделение сводится к
    переименованию, для пары используется промежуточная нормальная форма. *)
Lemma lower_preserves_size_mutual : forall x,
  (forall t s r, lower x t s r -> lower_preserves_size x t s r) /\
  (forall t s r, lower_head x t s r -> walk (store s) t t ->
    lower_preserves_size x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_preserves_size; simpl.
  - intros t s u r W L IH. destruct r as [[v out]|]; simpl; auto.
    intros FS X T. apply IH.
    + eapply walk_head_stable; exact W.
    + exact FS.
    + exact X.
    + eapply walk_ids_below; eauto.
  - auto.
  - intros; eapply normal_deterministic in H3; eauto; now subst.
  - intros y s NE LT W FS X T v a b A B.
    assert (Y : fst y < next_id s) by (apply T; simpl; auto).
    assert (LY : StoreImpl.lookup y (store s) = None)
      by (eapply walk_variable_free; exact W).
    assert (LF : StoreImpl.lookup (next_id s, snd x) (store s) = None).
    { eapply lookup_above_bound; [exact FS|simpl; lia]. }
    eapply (normal_root_rename_size (store s) y (next_id s, snd x)
      v a b); try exact LY; try exact LF; try exact A; try exact B.
    intro E; apply (f_equal fst) in E; simpl in E; lia.
  - intros; eapply normal_deterministic in H3; eauto; now subst.
  - auto.
  - intros; eapply normal_deterministic in H3; eauto; now subst.
  - auto.
  - auto.
  - intros a b s a' b' mid out LA IHA LB IHB W FS X T v p q P Q.
    apply ids_below_pair in T as [TA TB].
    destruct (lower_structure x a s a' mid LA FS X TA)
      as [FM [NM [_ [_ [_ [_ [_ Preserve]]]]]]].
    destruct (Preserve v (ex_intro _ p P)) as [m M].
    transitivity (term_size m).
    + eapply IHA; eauto.
    + eapply IHB; eauto using ids_below_mono; try lia.
Qed.

(** Успешный lower сохраняет размер нормальных форм при указанных инвариантах;
    это проекция взаимной леммы. *)
Theorem lower_normal_size : forall x t s u out,
    lower x t s (Some (u, out)) -> fresh_state s ->
    fst x < next_id s -> ids_below (next_id s) t ->
    forall v a b, normal (store s) v a -> normal (store out) v b ->
      term_size a = term_size b.
Proof.
  intros x t s u out L.
  exact (proj1 (lower_preserves_size_mutual x) t s _ L).
Qed.

(** При свежести и нормализуемости существует конечный результат lower,
    возможно неудача. Полная индукция идёт по размеру нормальной формы;
    обработка левой компоненты сохраняет меру для правой. *)
Theorem lower_terminates : forall x t s,
    fresh_state s -> store_normalizes (store s) ->
    fst x < next_id s -> ids_below (next_id s) t ->
    exists r, lower x t s r.
Proof.
  intros x t s FS SN X T.
  destruct (store_normalizes_term _ SN t) as [u N].
  remember (term_size u) as n eqn:Size.
  revert x t s u FS SN X T N Size.
  induction n using lt_wf_ind.
  intros x t s u FS SN X T N Size.
  inversion N as [t0 y W | t0 y W | t0 c W |
                  t0 a b a' b' W A B]; subst.
  - destruct (variable_eq_dec y x) as [E|E].
    + subst y. exists None. eapply Lower_walk; [exact W|constructor].
    + destruct (le_gt_dec (snd y) (snd x)) as [LE|GT].
      * exists (Some (LVar y, s)). eapply Lower_walk; [exact W|].
        now apply Lower_variable.
      * exists (Some (LVar (next_id s, snd x),
                       put y (LVar (next_id s, snd x))
                         (snd (fresh (snd x) s)))).
        eapply Lower_walk; [exact W|]. apply Lower_younger; auto.
  - destruct (le_gt_dec (snd y) (snd x)) as [LE|GT].
    + exists (Some (EVar y, s)); eapply Lower_walk; [exact W|].
      now apply Lower_eigen.
    + exists None; eapply Lower_walk; [exact W|]. now apply Lower_escape.
  - exists (Some (Cst c, s)); eapply Lower_walk; [exact W|constructor].
  - assert (AB : ids_below (next_id s) (Con a b))
      by (eapply walk_ids_below; eauto).
    apply ids_below_pair in AB as [TA TB].
    assert (LA : term_size a' < term_size (Con a' b'))
      by (rewrite term_size_pair; lia).
    destruct (H (term_size a') LA x a s a' FS SN X TA A eq_refl)
      as [ra Ra].
    destruct ra as [[v mid]|].
    + destruct (lower_structure x a s v mid Ra FS X TA)
        as [FM [NM [_ [_ [_ [_ [_ Preserve]]]]]]].
      assert (SM : store_normalizes (store mid)).
      { intros z q L. apply Preserve, store_normalizes_variable; exact SN. }
      destruct (Preserve b (ex_intro _ b' B)) as [b'' BM].
      assert (SZ : term_size b' = term_size b'')
        by (eapply lower_normal_size; eauto).
      assert (LB : term_size b'' < term_size (Con a' b'))
        by (rewrite term_size_pair; lia).
      assert (XM : fst x < next_id mid) by lia.
      assert (TBM : ids_below (next_id mid) b)
        by (eapply (ids_below_mono (next_id s)); eauto).
      destruct (H (term_size b'') LB x b mid b'' FM SM XM TBM BM eq_refl)
        as [rb Rb].
      destruct rb as [[w out]|].
      * exists (Some (Con v w, out)); eapply Lower_walk; [exact W|].
        eapply Lower_pair_success; eauto.
      * exists None; eapply Lower_walk; [exact W|].
        eapply Lower_pair_right_failure; eauto.
    + exists None; eapply Lower_walk; [exact W|].
      now apply Lower_pair_left_failure.
Qed.


(** ** Корректность успешного понижения *)

(** Перейдём от структурных инвариантов к смыслу понижения. Для успеха любая
    модель итогового хранилища моделирует исходное и отождествляет вход с
    выходом; для неудачи это условие тривиально. Позднее отдельно рассмотрим
    продолжение исходной модели и последствия конечного отказа. *)
Definition lower_sound_property (x : variable) t s result : Prop :=
  match result with
  | None => True
  | Some (u, out) => forall rho, store_model rho (store out) ->
      store_model rho (store s) /\ subst_logical rho t = subst_logical rho u
  end.

(** Семантическая корректность обоих отношений: взаимная индукция использует
    свободу головы, уравнение новой связи и композицию обработки пары. *)
Lemma lower_sound_mutual : forall x,
  (forall t s r, lower x t s r -> lower_sound_property x t s r) /\
  (forall t s r, lower_head x t s r -> lower_head_free s t ->
    lower_sound_property x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_sound_property; simpl; intros;
    try exact I; try (split; [assumption|reflexivity]).
  - destruct result as [[v out]|]; simpl in *; auto.
    assert (F : lower_head_free s u).
    { intros y E; subst; eapply walk_variable_free; eauto. }
    intros rho R; destruct (H F rho R) as [M E]; split; auto.
    transitivity (subst_logical rho u); [eapply walk_instance; eauto|exact E].
  - split.
    + eapply store_model_restrict; [apply lookup_extends_cons | exact H0].
      apply H with (y := y); reflexivity.
    + change (rho y = subst_logical rho (LVar (next_id s, snd x))).
      apply H0; apply StoreImpl.lookup_set_eq.
  - destruct (H0 rho H2) as [M2 E2].
    destruct (H rho M2) as [M1 E1].
    split; [exact M1|]. simpl; now rewrite E1, E2.
Qed.

(** ** Поиск с запасом и сертифицированное завершение *)

(** Интерфейс поиска по существованию конечного вывода. *)
Module Type LowerSearchInterface.
  (** Поиск возвращает результат и его реляционный сертификат. *)
  Parameter search_lower : forall (x : variable) (t : runtime_term) (s : state),
    (exists r, lower x t s r) ->
    {r : option (runtime_term * state) | lower x t s r}.
End LowerSearchInterface.

(** Ограниченный поиск использует внешний [option] для исчерпания запаса,
    а внутренний результат отношения также является [option]. Поэтому
    [None] снаружи означает тайм-аут, а [Some (exist _ None _)] — конечный
    логический отказ с сертификатом. Топливо и вспомогательные построения
    скрыты сигнатурой модуля. *)
Module LowerSearch : LowerSearchInterface.

(** Поиск с ограничением глубины и существованием вывода: при завершении
    возвращается зависимая пара результата и его доказательства. *)
Fixpoint lower_bounded (fuel : nat) (x : variable) (t : runtime_term)
    (s : state) (H : exists r, lower x t s r) {struct fuel} :
    option {r : option (runtime_term * state) | lower x t s r}.
Proof.
  destruct fuel as [|n].
  - exact None.
  - destruct (walk_certificate (store s) t
      (lower_walkable_exists x t s H)) as [h W].
    destruct h as [y|y|z|c|a b].
    + destruct (variable_eq_dec y x) as [E|E].
      * subst y. refine (Some (exist _ None _)).
        eapply Lower_walk; [exact W|constructor].
      * destruct (le_gt_dec (snd y) (snd x)) as [LE|GT].
        -- refine (Some (exist _ (Some (LVar y, s)) _)).
           eapply Lower_walk; [exact W|]. now apply Lower_variable.
        -- refine (Some (exist _ (Some (LVar (next_id s, snd x),
             put y (LVar (next_id s, snd x)) (snd (fresh (snd x) s)))) _)).
           eapply Lower_walk; [exact W|]. apply Lower_younger; auto.
    + destruct (le_gt_dec (snd y) (snd x)) as [LE|GT].
      * refine (Some (exist _ (Some (EVar y, s)) _)).
        eapply Lower_walk; [exact W|]. now apply Lower_eigen.
      * refine (Some (exist _ None _)). eapply Lower_walk; [exact W|].
        now apply Lower_escape.
    + destruct z.
    + refine (Some (exist _ (Some (Cst c, s)) _)).
      eapply Lower_walk; [exact W|constructor].
    + destruct (lower_bounded n x a s
        (lower_pair_left_exists x t s a b H W)) as [[ra A]|].
      * destruct ra as [[v mid]|].
        -- destruct (lower_bounded n x b mid
             (lower_pair_right_exists x t s a b v mid H W A))
             as [[rb B]|].
           ++ destruct rb as [[w out]|].
              ** refine (Some (exist _ (Some (Con v w, out)) _)).
                 eapply Lower_walk; [exact W|]. eapply Lower_pair_success; eauto.
              ** refine (Some (exist _ None _)). eapply Lower_walk; [exact W|].
                 eapply Lower_pair_right_failure; eauto.
           ++ exact None.
        -- refine (Some (exist _ None _)). eapply Lower_walk; [exact W|].
           now apply Lower_pair_left_failure.
      * exact None.
Defined.

(** Завершение с указанным результатом без сравнения сертификатов. *)
Definition completed {x t s} (r : option (runtime_term * state))
    (v : option {r : option (runtime_term * state) | lower x t s r}) : Prop :=
  match v with None => False | Some (exist _ r' _) => r' = r end.

(** Взаимная индукция по конечному выводу строит запас, достаточный для
    любого большего. Детерминированность [walk] отождествляет вычисленную голову
    с головой вывода. Для пары после успеха слева детерминированность [lower]
    согласует промежуточное состояние; максимум запасов двух подвыводов
    достаточен для обоих вызовов. Сертификаты на равенство не сравниваются. *)
Lemma lower_bounded_complete : forall x t s r, lower x t s r ->
  exists n, forall m (H : exists r, lower x t s r), n <= m ->
    completed r (lower_bounded m x t s H).
Proof.
  intro x. assert (M :
    (forall t s r, lower x t s r ->
      exists n, forall m (H : exists r, lower x t s r), n <= m ->
        completed r (lower_bounded m x t s H)) /\
    (forall h s r, lower_head x h s r ->
      exists n, forall t (W : walk (store s) t h)
        (H : exists r, lower x t s r) m, n <= m ->
        completed r (lower_bounded (S m) x t s H))).
  { apply lower_mutind.
    - intros t s u r W L [n IH]. exists (S n).
      intros [|m] H B; [lia|]. apply (IH t W H m). lia.
    - intros s. exists 0. intros t W H m _.
      cbn [lower_bounded].
      destruct (walk_certificate (store s) t
        (lower_walkable_exists x t s H)) as [h Wh].
      assert (h = LVar x) by (eapply walk_deterministic; eauto). subst h.
      destruct (variable_eq_dec x x); [|contradiction].
      destruct e. reflexivity.
    - intros y s NE LE. exists 0. intros t W H m _.
      cbn [lower_bounded].
      destruct (walk_certificate (store s) t
        (lower_walkable_exists x t s H)) as [h Wh].
      assert (h = LVar y) by (eapply walk_deterministic; eauto). subst h.
      destruct (variable_eq_dec y x); [contradiction|].
      destruct (le_gt_dec (snd y) (snd x)); [reflexivity|lia].
    - intros y s NE LT. exists 0. intros t W H m _.
      cbn [lower_bounded].
      destruct (walk_certificate (store s) t
        (lower_walkable_exists x t s H)) as [h Wh].
      assert (h = LVar y) by (eapply walk_deterministic; eauto). subst h.
      destruct (variable_eq_dec y x); [contradiction|].
      destruct (le_gt_dec (snd y) (snd x)); [lia|reflexivity].
    - intros y s LE. exists 0. intros t W H m _.
      cbn [lower_bounded].
      destruct (walk_certificate (store s) t
        (lower_walkable_exists x t s H)) as [h Wh].
      assert (h = EVar y) by (eapply walk_deterministic; eauto). subst h.
      destruct (le_gt_dec (snd y) (snd x)); [reflexivity|lia].
    - intros y s LT. exists 0. intros t W H m _.
      cbn [lower_bounded].
      destruct (walk_certificate (store s) t
        (lower_walkable_exists x t s H)) as [h Wh].
      assert (h = EVar y) by (eapply walk_deterministic; eauto). subst h.
      destruct (le_gt_dec (snd y) (snd x)); [lia|reflexivity].
    - intros c s. exists 0. intros t W H m _.
      cbn [lower_bounded].
      destruct (walk_certificate (store s) t
        (lower_walkable_exists x t s H)) as [h Wh].
      assert (h = Cst c) by (eapply walk_deterministic; eauto). subst h.
      reflexivity.
    - intros a b s L [n IH]. exists n. intros t W H m B.
      cbn [lower_bounded].
      destruct (walk_certificate (store s) t
        (lower_walkable_exists x t s H)) as [h Wh].
      assert (h = Con a b) by (eapply walk_deterministic; eauto). subst h.
      specialize (IH m (lower_pair_left_exists x t s a b H Wh) B).
      destruct (lower_bounded m x a s
        (lower_pair_left_exists x t s a b H Wh)) as [[r R]|];
        cbn [completed] in IH; [|contradiction].
      subst r. reflexivity.
    - intros a b s a' s' L [n IH] R [k JH].
      exists (Nat.max n k). intros t W H m B.
      cbn [lower_bounded].
      destruct (walk_certificate (store s) t
        (lower_walkable_exists x t s H)) as [h Wh].
      assert (h = Con a b) by (eapply walk_deterministic; eauto). subst h.
      specialize (IH m (lower_pair_left_exists x t s a b H Wh) ltac:(lia)).
      destruct (lower_bounded m x a s
        (lower_pair_left_exists x t s a b H Wh)) as [[r A]|];
        cbn [completed] in IH; [|contradiction].
      subst r.
      specialize (JH m (lower_pair_right_exists x t s a b a' s' H Wh A)
        ltac:(lia)).
      destruct (lower_bounded m x b s'
        (lower_pair_right_exists x t s a b a' s' H Wh A))
        as [[r C]|]; cbn [completed] in JH; [|contradiction].
      subst r. reflexivity.
    - intros a b s a' b' s' s'' L [n IH] R [k JH].
      exists (Nat.max n k). intros t W H m B.
      cbn [lower_bounded].
      destruct (walk_certificate (store s) t
        (lower_walkable_exists x t s H)) as [h Wh].
      assert (h = Con a b) by (eapply walk_deterministic; eauto). subst h.
      specialize (IH m (lower_pair_left_exists x t s a b H Wh) ltac:(lia)).
      destruct (lower_bounded m x a s
        (lower_pair_left_exists x t s a b H Wh)) as [[r A]|];
        cbn [completed] in IH; [|contradiction].
      subst r.
      specialize (JH m (lower_pair_right_exists x t s a b a' s' H Wh A)
        ltac:(lia)).
      destruct (lower_bounded m x b s'
        (lower_pair_right_exists x t s a b a' s' H Wh A))
        as [[r C]|]; cbn [completed] in JH; [|contradiction].
      subst r. reflexivity.
  }
  exact (proj1 M).
Qed.

(** Переход к следующему запасу возможен только после тайм-аута. *)
Definition lower_step x t s (H : exists r, lower x t s r) (m n : nat) :=
  m = S n /\ match lower_bounded n x t s H with
              | None => True | Some _ => False end.

(** При существовании конечного вывода полнота даёт конечную границу, на
    которой поиск завершён. Каждый переход увеличивает запас и возможен
    только до этой границы; разность границы и запаса строго убывает.
    Так строится [Acc] для отношения переходов без выбора границы из [Prop]
    в вычисляемые данные. *)
Lemma lower_step_accessible : forall x t s H n,
  Acc (lower_step x t s H) n.
Proof.
  intros x t s H n. destruct H as [r L] eqn:EH.
  pose proof (lower_bounded_complete x t s r L) as [bound Finish].
  remember (ex_intro (fun r => lower x t s r) r L) as H0.
  remember (bound - n) as d eqn:D. revert n D.
  induction d using lt_wf_ind. intros n D. constructor.
  intros m [E Timeout]. subst m.
  assert (n < bound).
  { destruct (le_lt_dec bound n); [|lia].
    specialize (Finish n H0 l).
    destruct (lower_bounded n x t s H0);
      cbn [completed] in Finish; cbn in Timeout; contradiction. }
  apply (H1 (bound - S n)); lia.
Qed.

(** Структурная рекурсия по доказательству доступности [Acc] проверяет
    запасы начиная с данного и при тайм-ауте переходит к следующему.
    Извлечение стирает доказательства и оставляет вычисление поиска; при этом
    непрозрачное доказательство [Acc] не обещает редукции самого терма в Rocq. *)
Fixpoint lower_search_acc x t s (H : exists r, lower x t s r) n
    (A : Acc (lower_step x t s H) n) {struct A} :
    {r : option (runtime_term * state) | lower x t s r}.
Proof.
  destruct A as [Next].
  destruct (lower_bounded n x t s H) as [[r R]|] eqn:E.
  - exists r. exact R.
  - apply (lower_search_acc x t s H (S n)). apply Next.
    split; [reflexivity|]. rewrite E. exact I.
Defined.

(** Полный поиск требует только существования реляционного вывода. *)
Definition search_lower x t s (H : exists r, lower x t s r) :
    {r : option (runtime_term * state) | lower x t s r} :=
  lower_search_acc x t s H 0 (lower_step_accessible x t s H 0).

End LowerSearch.
Export LowerSearch.

(** ** Продолжение модели после успешного понижения *)

(** Обратное семантическое направление требует дополнительных условий: при
    свежем состоянии и ограниченном входном терме успешный [lower] допускает
    продолжение допустимой модели, если образ терма допустим на уровне цели.
    Продолжение совпадает с исходной моделью ниже старой границы и сохраняет
    образ преобразуемого терма. Для отказа условие тривиально. *)
Definition lower_extension_property (x : variable) t s result :=
  match result with
  | None => True
  | Some (u, out) => forall rho,
      fresh_state s -> ids_below (next_id s) t ->
      store_model rho (store s) -> scoped_instance rho ->
      scoped_term (snd x) (subst_logical rho t) ->
      exists q, fresh_state out /\ next_id s <= next_id out /\
        ids_below (next_id out) u /\ same_below (next_id s) rho q /\
        store_model q (store out) /\ scoped_instance q /\
        subst_logical q u = subst_logical rho t
  end.

(** Указанное продолжение существует для выводов [lower] и его голов.
    Взаимная индукция вводит значение свежего псевдонима и последовательно
    продолжает модель для обеих компонент пары. *)
Lemma lower_extension_mutual : forall x,
  (forall t s r, lower x t s r -> lower_extension_property x t s r) /\
  (forall t s r, lower_head x t s r -> lower_extension_property x t s r).
Proof.
  intro x; apply lower_mutind; unfold lower_extension_property; simpl; intros;
    try exact I.
  - destruct result as [[v out]|]; simpl in *; auto.
    intros rho FS B M SC S.
    pose proof (walk_instance _ _ _ rho w M) as E.
    rewrite E in S |- *.
    apply H with (rho := rho); auto.
    eapply walk_ids_below; eauto.
  - idtac.
    exists rho; split; [assumption|]. split; [lia|].
    split; [assumption|]. split; [unfold same_below; auto|].
    split; [assumption|]. split; [assumption|reflexivity].
  - rename H into FS; rename H0 into B; rename H1 into M;
      rename H2 into SC; rename H3 into S.
    assert (Y : fst y < next_id s) by (apply B; simpl; auto).
    destruct (fresh_alias_extension s y (snd x) rho FS Y M SC S)
      as [q [A [SQ [MQ Q]]]].
    exists q; split.
    + intros z v I.
      change (StoreImpl.lookup z (StoreImpl.set y (LVar (next_id s, snd x)) (store s)) = Some v) in I.
      destruct (variable_eq_dec z y) as [E|E].
      * subst z; rewrite StoreImpl.lookup_set_eq in I; inversion I; subst; split;
          [simpl; lia|].
        intros i [Ei|[]]; subst; simpl; lia.
      * rewrite StoreImpl.lookup_set_neq in I by exact E.
        destruct (FS _ _ I) as [Z V]; split; [simpl; lia|].
        eapply (ids_below_mono (next_id s)); [simpl; lia|exact V].
    + split; [simpl; lia|]. split.
      * intros i [E|[]]; subst; simpl; lia.
      * split; [exact A|]. split; [exact MQ|]. split; [exact SQ|].
        simpl; exact Q.
  - exists rho; split; [assumption|]. split; [lia|].
    split; [assumption|]. split; [unfold same_below; auto|].
    split; [assumption|]. split; [assumption|reflexivity].
  - exists rho; split; [assumption|]. split; [lia|].
    split; [assumption|]. split; [unfold same_below; auto|].
    split; [assumption|]. split; [assumption|reflexivity].
  - rename H1 into FS; rename H2 into B; rename H3 into M;
      rename H4 into SC; rename H5 into S.
    apply ids_below_pair in B as [BA BB]. simpl in S; destruct S as [SA SB].
    destruct (H rho FS BA M SC SA)
      as [q [FQ [NQ [AQ [A [MQ [SQ EQ]]]]]]].
    assert (BB' : ids_below (next_id s') b)
      by (eapply ids_below_mono; eauto).
    assert (EB : subst_logical rho b = subst_logical q b)
      by (apply (subst_logical_same_below (next_id s)); assumption).
    destruct (H0 q FQ BB' MQ SQ ltac:(now rewrite <- EB))
      as [v [FV [NV [BV [C [MV [SV EV]]]]]]].
    exists v; split; [exact FV|]. split; [lia|]. split.
    + apply ids_below_pair; split; [eapply ids_below_mono; eauto|exact BV].
    + split; [eapply same_below_trans; eauto|]. split; [exact MV|].
      split; [exact SV|]. simpl.
      rewrite <- (subst_logical_same_below _ _ _ _ AQ C), EQ, EV, <- EB.
      reflexivity.
Qed.

(** Модель уравнения [x = t] продолжается на состояние после успешного [lower]
    и добавления связи. При свежести и ограниченности входа значение [x]
    сохраняется, а новая запись удовлетворяется равенством образов. Этот
    результат используется и при продолжении решений унификации, и при анализе
    отказа после успешного связывания. *)
Lemma bind_solution_extension : forall x t s u mid rho,
    lower x t s (Some (u, mid)) -> fresh_state s -> fst x < next_id s ->
    ids_below (next_id s) t -> store_model rho (store s) ->
    scoped_instance rho -> rho x = subst_logical rho t ->
    exists q, fresh_state (put x u mid) /\
      next_id s <= next_id (put x u mid) /\
      same_below (next_id s) rho q /\
      store_model q (store (put x u mid)) /\ scoped_instance q.
Proof.
  intros x t s u mid rho L FS X T M SC E.
  destruct ((proj1 (lower_extension_mutual x)) _ _ _ L rho FS T M SC
    ltac:(rewrite <- E; apply SC))
    as [q [FQ [NQ [UQ [A [MQ [SQ EQ]]]]]]].
  exists q; split.
  - intros y v I.
    change (StoreImpl.lookup y (StoreImpl.set x u (store mid)) = Some v) in I.
    destruct (variable_eq_dec y x) as [H|H].
    + subst y; rewrite StoreImpl.lookup_set_eq in I; inversion I; subst; split;
        [simpl; lia|exact UQ].
    + rewrite StoreImpl.lookup_set_neq in I by exact H. apply FQ; exact I.
  - split; [exact NQ|]. split; [exact A|]. split; [|exact SQ].
    intros y v I.
    change (StoreImpl.lookup y (StoreImpl.set x u (store mid)) = Some v) in I.
    destruct (variable_eq_dec y x) as [H|H].
    + subst y; rewrite StoreImpl.lookup_set_eq in I; inversion I; subst v.
      rewrite <- (A x X), E; symmetry; exact EQ.
    + rewrite StoreImpl.lookup_set_neq in I by exact H; now apply MQ.
Qed.

(** ** Семантика отказа *)

(** При отказе [lower] исключается модель, где образ [t] допустим на уровне [x]
    и строго меньше образа [x]; при успехе условие ничего не требует. *)
Definition lower_failure_small (x : variable) (t : runtime_term) (s : state)
    (result : option (runtime_term * state)) : Prop :=
  match result with
  | Some _ => True
  | None => forall rho, fresh_state s -> fst x < next_id s ->
      ids_below (next_id s) t -> store_model rho (store s) ->
      scoped_instance rho -> scoped_term (snd x) (subst_logical rho t) ->
      term_size (subst_logical rho t) < term_size (rho x) -> False
  end.

(** Отказ [lower] и обработки его головы удовлетворяет условию малого образа.
    Взаимная индукция использует положительный размер второй компоненты пары;
    после успеха первой компоненты модель продолжается на новое состояние. *)
Lemma lower_failure_smaller : forall x,
    (forall t s result, lower x t s result ->
       lower_failure_small x t s result) /\
    (forall t s result, lower_head x t s result ->
       lower_failure_small x t s result).
Proof.
  intro x; apply lower_mutind; unfold lower_failure_small; simpl.
  - intros t s u result W H IH; destruct result as [[v out]|]; simpl in *; auto.
    intros rho FS X T M SC S Z.
    pose proof (walk_ids_below _ _ _ _ W FS T) as U.
    pose proof (walk_instance _ _ _ _ W M) as E.
    eapply IH; eauto; now rewrite <- E.
  - intros s rho FS X T M SC S Z; simpl in Z; lia.
  - auto.
  - auto.
  - auto.
  - intros y s L rho FS X T M SC S Z; simpl in S; lia.
  - auto.
  - intros a b s LA IH rho FS X T M SC S Z.
    apply ids_below_pair in T as [TA TB]; simpl in S; destruct S as [SA SB].
    change (S (term_size (subst_logical rho a) +
      term_size (subst_logical rho b)) < term_size (rho x)) in Z.
    pose proof (term_size_positive (subst_logical rho b));
      eapply IH; eauto; lia.
  - intros a b s a' s' LA IHA LB IHB rho FS X T M SC S Z.
    apply ids_below_pair in T as [TA TB]; simpl in S; destruct S as [SA SB].
    destruct (proj1 (lower_extension_mutual x) _ _ _ LA rho FS TA M SC SA)
      as [q [FQ [NQ [AQ [EQ [MQ [SQ QA]]]]]]].
    assert (EB : subst_logical rho b = subst_logical q b) by
      (exact (subst_logical_same_below (next_id s) rho q b TB EQ)).
    assert (EX : rho x = q x) by (apply EQ; exact X).
    eapply IHB; eauto.
    + lia.
    + eapply ids_below_mono; eauto.
    + now rewrite <- EB.
    + change (S (term_size (subst_logical rho a) +
        term_size (subst_logical rho b)) < term_size (rho x)) in Z.
      pose proof (term_size_positive (subst_logical rho a));
        rewrite <- EB, <- EX; lia.
  - auto.
Qed.

(** Если обход [t] не заканчивается на [x], отказ [lower] исключает равенство
    их образов в корректной модели. Для пар применяется предыдущая лемма о
    строго меньшей компоненте. Исключение корня необходимо: [lower] отвергает
    [LVar x], но унификация решает рефлексивное уравнение до вызова [lower]. *)
Lemma lower_failure_no_solution : forall x t s rho,
    lower x t s None -> fresh_state s -> fst x < next_id s ->
    ids_below (next_id s) t -> store_model rho (store s) ->
    scoped_instance rho -> ~ walk (store s) t (LVar x) ->
    rho x <> subst_logical rho t.
Proof.
  intros x t s rho L FS X T M SC ROOT E.
  inversion L as [t0 s0 u result W LH]; subst.
  pose proof (walk_ids_below _ _ _ _ W FS T) as U.
  pose proof (walk_instance _ _ _ _ W M) as EW.
  rewrite EW in E.
  assert (S : scoped_term (snd x) (subst_logical rho u)) by
    (rewrite <- E; apply SC).
  inversion LH; subst.
  - apply ROOT; exact W.
  - simpl in S; lia.
  - apply ids_below_pair in U as [UA UB]; simpl in S; destruct S as [SA SB].
    pose proof (proj1 (lower_failure_smaller x) a s None H) as F.
    cbn [lower_failure_small] in F; eapply F; eauto.
    cbn [subst_logical] in E. rewrite E, term_size_pair.
    pose proof (term_size_positive (subst_logical rho b)); lia.
  - apply ids_below_pair in U as [UA UB]; simpl in S; destruct S as [SA SB].
    pose proof (proj1 (lower_extension_mutual x) _ _ _ H) as EXT.
    cbn [lower_extension_property] in EXT.
    destruct (EXT rho FS UA M SC SA)
      as [q [FQ [NQ [AQ [EQ [MQ [SQ QA]]]]]]].
    assert (EB : subst_logical rho b = subst_logical q b) by
      (exact (subst_logical_same_below (next_id s) rho q b UB EQ)).
    assert (EX : rho x = q x) by (apply EQ; exact X).
    pose proof (proj1 (lower_failure_smaller x) b s' None H0) as F.
    cbn [lower_failure_small] in F; eapply F with (rho := q); eauto.
    + lia.
    + eapply ids_below_mono; eauto.
    + now rewrite <- EB.
     + cbn [subst_logical] in E.
       rewrite <- EB, <- EX, E, term_size_pair.
      pose proof (term_size_positive (subst_logical rho a)); lia.
Qed.

(** При наличии предпосылки существования реляционный результат совпадает с
    результатом сертифицированного поиска: одно направление использует
    детерминированность, другое — сертификат возвращённого результата. *)
Theorem lower_iff_search_lower : forall x t s H r,
    lower x t s r <-> proj1_sig (search_lower x t s H) = r.
Proof.
  intros x t s H r; split.
  - intro L. eapply lower_deterministic;
      [exact (proj2_sig (search_lower x t s H))|exact L].
  - intro E. rewrite <- E. exact (proj2_sig (search_lower x t s H)).
Qed.

(** ** Согласованность при переименовании *)

(** Успешные исходы [lower] сравнивают переименованные термы и сырые
    состояния; отказ согласуется только с отказом. *)
Local Notation search_lower_result_rel n m :=
  (Utils.option_outcome_rel
    (fun '(t, s) '(u, s') =>
      u = rename_free_term (search_rename_var n m) t /\
      search_raw_state_rel n m s s')) (only parsing).

(** Одновременный перенос понижения и обработки головы должен учитывать
    последовательные выделения псевдонимов внутри пары. *)
Lemma search_lower_rename_mutual : forall n m x,
    n <= m ->
    (forall t s r, lower x t s r -> forall s',
      search_raw_state_rel n m s s' ->
      exists r', lower (search_rename_var n m x)
        (rename_free_term (search_rename_var n m) t) s' r' /\
        search_lower_result_rel n m r r') /\
    (forall t s r, lower_head x t s r -> forall s',
      search_raw_state_rel n m s s' ->
      exists r', lower_head (search_rename_var n m x)
        (rename_free_term (search_rename_var n m) t) s' r' /\
        search_lower_result_rel n m r r').
Proof.
  intros n m x NM. apply lower_mutind; intros.
  - destruct (H s' H0) as [r' [L R]]. exists r'; split; [|exact R].
    eapply Lower_walk; [|exact L].
    eapply search_walk_rename; [exact w|exact (proj2 (proj2 H0))].
  - exists None; split; [constructor|exact I].
  - exists (Some (LVar (search_rename_var n m y), s')); split.
    + apply Lower_variable.
      * intro E; apply n0; exact (search_rename_var_injective n m y x NM E).
      * exact l.
    + simpl; auto.
  - exists (Some (LVar (next_id s', snd x),
      put (search_rename_var n m y) (LVar (next_id s', snd x))
        {| store := store s'; next_id := S (next_id s') |})). split.
    + simpl. replace (snd x) with (snd (search_rename_var n m x))
        by reflexivity.
      apply Lower_younger.
      * intro E; apply n0; exact (search_rename_var_injective n m y x NM E).
      * exact l.
    + simpl. pose proof (search_raw_counter n m s s' (snd x) H) as C.
      rewrite <- C. split; [reflexivity|].
      change (search_raw_state_rel n m
        (put y (LVar (next_id s, snd x))
          {| store := store s; next_id := S (next_id s) |})
        (put (search_rename_var n m y)
          (rename_free_term (search_rename_var n m) (LVar (next_id s, snd x)))
          {| store := store s'; next_id := S (next_id s') |})).
      apply search_raw_put; [exact NM|]. now apply search_raw_allocate.
  - exists (Some (EVar (search_rename_var n m y), s')); split;
      [apply Lower_eigen; exact l|simpl; auto].
  - exists None; split; [apply Lower_escape; exact l|exact I].
  - exists (Some (Cst c, s')); split; [constructor|simpl; auto].
  - destruct (H s' H0) as [[p|] [L R]]; [destruct p; contradiction|].
    exists None; split; [eapply Lower_pair_left_failure; exact L|exact I].
  - destruct (H s'0 H1) as [[p|] [L R]];
      [destruct p as [v mid]|contradiction].
    simpl in R. destruct R as [-> Mid].
    destruct (H0 mid Mid) as [[p|] [R Rrel]]; [destruct p; contradiction|].
    exists None; split; [eapply Lower_pair_right_failure; eauto|exact I].
  - destruct (H s'0 H1) as [[p|] [L R]];
      [destruct p as [v mid]|contradiction].
    simpl in R. destruct R as [-> Mid].
    destruct (H0 mid Mid) as [[p|] [R Rrel]];
      [destruct p as [z out]|contradiction].
    simpl in Rrel. destruct Rrel as [-> Out].
    exists (Some (Con (rename_free_term (search_rename_var n m) a')
      (rename_free_term (search_rename_var n m) b'), out)).
    split; [eapply Lower_pair_success; eauto|simpl; auto].
Qed.
