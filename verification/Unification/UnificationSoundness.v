From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Substitution.SubstitutionNormal
  Substitution.SubstitutionLower Unification.Unification.

(** * Корректность и общность унификации

    Все модели в этом разделе — синтаксические подстановки. Успешный
    поиск не теряет исходных уравнений: всякая модель выходного хранилища
    решает исходную задачу. В обратную сторону допустимое решение
    продолжается на свежие псевдонимы. Эти два направления позволяют
    сначала описать множество решений через выходное хранилище, а затем
    выделить наиболее общее решение как нормальную подстановку. *)
(** Начнём с направления от результата к исходной задаче. При успехе всякая
    модель выходного хранилища должна удовлетворять исходным связям и всем
    уравнениям. Ветка отказа здесь ничего не утверждает; она рассматривается
    отдельно в [UnificationCompleteness]. *)
Definition work_sound_property work s result : Prop :=
  match result with
  | None => True
  | Some out => forall rho, store_model rho (store out) ->
      store_model rho (store s) /\ equations_model rho work
  end.

(** Та же корректность для списка, начинающегося уравнением голов. *)
Definition heads_sound_property a b todo s result : Prop :=
  work_sound_property ((a, b) :: todo) s result.

(** Выводы для списка и для уже разыменованных голов сохраняют
    удовлетворимость исходных связей и уравнений в каждой модели
    успешного результата. *)
Lemma unify_sound_mutual :
  (forall work s r, unify_work work s r -> work_sound_property work s r) /\
  (forall a b todo s r, unify_heads a b todo s r ->
    lower_head_free s a -> lower_head_free s b ->
    heads_sound_property a b todo s r).
Proof.
  apply unify_mutind; unfold heads_sound_property, work_sound_property;
    simpl; intros; try exact I.
  - split; auto. constructor.
  - destruct result; simpl in *; auto.
    assert (Fa : lower_head_free s a').
    { intros y Q; subst; eapply walk_variable_free; eauto. }
    assert (Fb : lower_head_free s b').
    { intros y Q; subst; eapply walk_variable_free; eauto. }
    intros rho R; destruct (H Fa Fb rho R) as [M E].
    inversion E; subst; split; [exact M|]. constructor; auto.
    simpl in *.
    rewrite (walk_instance _ _ _ _ w M),
      (walk_instance _ _ _ _ w0 M). assumption.
  - destruct result; simpl in *; auto.
    intros rho R; destruct (H rho R) as [M E]; split; auto.
    constructor; auto.
  - destruct result; simpl in *; auto.
    intros rho R; destruct (H rho R) as [M E].
    assert (Fresh : StoreImpl.lookup x (store s') = None).
    { rewrite (lower_lookup_target _ _ _ _ _ l).
      apply H0 with (y := x); reflexivity. }
    assert (M' : store_model rho (store s')).
    { eapply store_model_restrict; [apply lookup_extends_put; exact Fresh|exact M]. }
    destruct ((proj1 (lower_sound_mutual x)) _ _ _ l rho M') as [Ms Et].
    split; [exact Ms|]. constructor; [|exact E]. simpl.
    rewrite Et. apply M; apply StoreImpl.lookup_set_eq.
  - destruct result; simpl in *; auto.
    intros rho R; destruct (H rho R) as [M E].
    assert (Fresh : StoreImpl.lookup x (store s') = None).
    { rewrite (lower_lookup_target _ _ _ _ _ l).
      apply H1 with (y := x); reflexivity. }
    assert (M' : store_model rho (store s')).
    { eapply store_model_restrict; [apply lookup_extends_put; exact Fresh|exact M]. }
    destruct ((proj1 (lower_sound_mutual x)) _ _ _ l rho M') as [Ms Et].
    split; [exact Ms|]. constructor; [|exact E]. simpl.
    rewrite Et. symmetry; apply M; apply StoreImpl.lookup_set_eq.
  - destruct result; simpl in *; auto.
    intros rho R; destruct (H rho R) as [M E].
    inversion E as [|? ? Ea E']; subst.
    inversion E' as [|? ? Eb E'']; subst.
    split; [exact M|]. constructor; [|exact E''].
    simpl in *; now rewrite Ea, Eb.
Qed.

(** Модель успешного результата является моделью исходной задачи; извлекаем
    вывод списка и применяем взаимную корректность. *)
Theorem unify_model_sound : forall work s out rho,
  unify work s (Some out) -> store_model rho (store out) ->
  store_model rho (store s) /\ equations_model rho work.
Proof.
  intros work s out rho H M; inversion H; subst.
  exact ((proj1 unify_sound_mutual) _ _ _ H1 rho M).
Qed.

(** В любой модели успешной унификации одного уравнения
    образы его сторон совпадают. *)
Corollary unify_single_model_sound : forall h t s mid rho,
  unify [(h, t)] s (Some mid) -> store_model rho (store mid) ->
  store_model rho (store s) /\ instance rho h = instance rho t.
Proof.
  intros h t s mid rho U M.
  destruct (unify_model_sound _ _ _ _ U M) as [A E].
  inversion E as [|ab rest Eq Tail]. exact (conj A Eq).
Qed.

(** ** Продолжение решений

    Успешный поиск позволяет продолжить любое допустимое решение исходного
    списка до модели выходного хранилища, не меняя значения переменных с
    идентификаторами ниже исходного счётчика. В ветви отказа условие тривиально;
    свежесть и ограниченность входа нужны для выделения псевдонимов. *)
Definition work_extension_property work s result :=
  match result with
  | None => True
  | Some out => forall rho,
      fresh_state s -> equations_below (next_id s) work ->
      store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work ->
      exists q, fresh_state out /\ next_id s <= next_id out /\
        same_below (next_id s) rho q /\ store_model q (store out) /\
        scoped_instance q
  end.

(** Инвариант продолжения для списка, начинающегося заданными головами. *)
Definition heads_extension_property a b todo s result :=
  work_extension_property ((a,b)::todo) s result.

(** Продолжение решения через связь и последующий поиск строится поэтапно:
    [bind_solution_extension] из [SubstitutionLower] продолжает модель через
    связь, затем переносим уравнения хвоста и составляем совпадения ниже границ. *)
Lemma work_bind_extension : forall x t s u mid todo out rho,
    lower x t s (Some (u, mid)) ->
    work_extension_property todo (put x u mid) (Some out) ->
    fresh_state s -> fst x < next_id s -> ids_below (next_id s) t ->
    equations_below (next_id s) todo -> store_model rho (store s) ->
    scoped_instance rho -> rho x = instance rho t ->
    equations_model rho todo ->
    exists q, fresh_state out /\ next_id s <= next_id out /\
      same_below (next_id s) rho q /\ store_model q (store out) /\
      scoped_instance q.
Proof.
  intros x t s u mid todo out rho L IH FS X T B M SC E EM.
  destruct (bind_solution_extension x t s u mid rho L FS X T M SC E)
    as [q [FQ [NQ [A [MQ SQ]]]]].
  destruct (equations_transport (next_id s) (next_id mid) rho q todo
    NQ A B EM) as [BQ EQ].
  destruct (IH q FQ BQ MQ SQ EQ) as [v [FV [NV [AV [MV SV]]]]].
  exists v; split; [exact FV|]. split; [simpl in NQ, NV; lia|].
  split; [eapply same_below_trans; eauto|auto].
Qed.

(** Все выводы списка и голов обладают свойством продолжения решений.
    Взаимная индукция использует продолжение после связи и разложение пар. *)
Lemma unify_extension_mutual :
  (forall work s r, unify_work work s r -> work_extension_property work s r) /\
  (forall a b todo s r, unify_heads a b todo s r ->
    heads_extension_property a b todo s r).
Proof.
  apply unify_mutind; unfold heads_extension_property, work_extension_property;
    simpl; intros; try exact I.
  - exists rho; split; [assumption|]. split; [lia|].
    split; [unfold same_below; auto|auto].
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E.
    inversion B as [|? ? [BA BB] BT]; subst.
    inversion E as [|? ? EQ ET]; subst; simpl in *.
    eapply H; eauto.
    + constructor; [split; eapply walk_ids_below; eauto|exact BT].
    + constructor; [|exact ET]; simpl.
      rewrite <- (walk_instance _ _ _ rho w M),
        <- (walk_instance _ _ _ rho w0 M); exact EQ.
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E; inversion B; inversion E; subst; eauto.
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E.
    inversion B as [|? ? [BX BT] BW]; subst.
    inversion E as [|? ? EQ EW]; subst; simpl in *.
    eapply work_bind_extension; eauto.
    apply BX; simpl; auto.
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E.
    inversion B as [|? ? [BT BX] BW]; subst.
    inversion E as [|? ? EQ EW]; subst; simpl in *.
    eapply work_bind_extension; eauto.
    apply BX; simpl; auto.
  - destruct result; simpl in *; auto.
    intros rho FS B M SC E.
    inversion B as [|? ? [BA BC] BW]; subst.
    apply ids_below_pair in BA as [BA BB].
    apply ids_below_pair in BC as [BC BD].
    inversion E as [|? ? EQ EW]; subst; simpl in EQ.
    injection EQ as EA EB.
    eapply H; eauto.
    + constructor; [split; assumption|].
      constructor; [split; assumption|exact BW].
    + constructor; [exact EA|]. constructor; assumption.
Qed.

(** При свежем счётчике и ограниченных уравнениях всякое допустимое
    исходное решение имеет продолжение до допустимой модели успешного
    результата. Продолжение совпадает с исходным решением на всех
    идентификаторах ниже входного счётчика, независимо от уровня. *)
Theorem unify_solution_extension : forall work s out rho,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> equations_model rho work ->
    exists q, fresh_state out /\ next_id s <= next_id out /\
      same_below (next_id s) rho q /\ store_model q (store out) /\
      scoped_instance q.
Proof.
  intros work s out rho U FS B M SC E; inversion U; subst.
  exact ((proj1 unify_extension_mutual) work s (Some out) H0 rho
    FS B M SC E).
Qed.


(** На свежем ограниченном входе допустимая подстановка решает исходную
    задачу тогда и только тогда, когда некоторая допустимая модель
    выходного хранилища имеет те же образы всех имён ниже [next_id s].
    Эта характеристика не требует выбора нормальной подстановки. *)
Theorem unify_scoped_solution_iff : forall work s out rho,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_instance rho ->
    (store_model rho (store s) /\ equations_model rho work <->
     exists q, same_below (next_id s) rho q /\
       store_model q (store out) /\ scoped_instance q).
Proof.
  intros work s out rho U FS B SC; split.
  - intros [M E].
    destruct (unify_solution_extension work s out rho U FS B M SC E)
      as [q [F [N [A [MQ SQ]]]]].
    exists q; auto.
  - intros [q [A [MQ SQ]]].
    destruct (unify_model_sound work s out q U MQ)
      as [MS ES].
    assert (A' : same_below (next_id s) q rho).
    { intros x X; symmetry; apply A; exact X. }
    split.
    + eapply store_model_transport; eauto.
    + destruct (equations_transport (next_id s) (next_id s) q rho work
        (le_n _) A' B ES) as [_ E]; exact E.
Qed.

(** Выходное состояние представляет любое допустимое по уровням исходное
    решение на идентификаторах ниже [next_id s]: его факторизация через
    нормальные формы имеет допустимый остаток, моделирующий выходное хранилище.
    В качестве остатка берём продолженную модель и применяем сохранение образа
    при нормализации. Глобальная факторизация не следует. *)
Theorem unify_factorization : forall work s out rho,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> store_model rho (store s) ->
    scoped_instance rho -> equations_model rho work ->
    represents_below (next_id s) rho out.
Proof.
  intros work s out rho U FS B M SC E.
  destruct (unify_solution_extension work s out rho U FS B M SC E)
    as [q [F [N [A [MQ SQ]]]]].
  exists q; split; [exact SQ|]. split; [exact MQ|].
  intros x u X H; rewrite (A x X).
  change (instance q (LVar x) = instance q u).
  eapply normal_instance; eauto.
Qed.

(** ** Уровни и нормальный унификатор

    Инвариант уровней результата поиска при свежем состоянии и ограниченном
    списке; отказ не требует доказательства. *)
Definition work_scoped_result work s r : Prop :=
  match r with
  | None => True
  | Some out => fresh_state s -> equations_below (next_id s) work ->
      scoped_store (store s) -> scoped_store (store out)
  end.

(** Выводы списка и голов сохраняют инвариант уровней. При связывании
    используется допустимость результата [lower], затем индукция для хвоста;
    разложение пар сохраняет ограниченность каждой новой стороны уравнения. *)
Lemma unify_scoped_mutual :
  (forall work s r, unify_work work s r -> work_scoped_result work s r) /\
  (forall a b todo s r, unify_heads a b todo s r ->
    work_scoped_result ((a,b)::todo) s r).
Proof.
  apply unify_mutind; unfold work_scoped_result; simpl.
  - auto.
  - intros a b todo s a' b' result WA WB U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B S; inversion B as [|ab rest [BA BB] BT]; subst; simpl in *.
    apply IH; auto. constructor; [|exact BT].
    split; eapply walk_ids_below; eauto.
  - intros t todo s result U IH; destruct result; simpl; auto.
    intros FS B S; inversion B; subst; eauto.
  - auto.
  - intros x t todo s u mid result NE L U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B S; inversion B as [|ab rest [BX BT] BW]; subst; simpl in *.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (lower_structure x t s u mid L FS X BT)
      as [FM [NM [BU [SU REST]]]].
    apply IH; [|eapply equations_below_mono; eauto|].
    + destruct (bind_preserves_normalization x t s u mid L FS X BT); assumption.
    + apply scoped_store_cons; [eapply lower_preserves_scoped_store; eauto|exact SU].
  - auto.
  - intros t x todo s u mid result NV L U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B S; inversion B as [|ab rest [BT BX] BW]; subst; simpl in *.
    assert (X : fst x < next_id s) by (apply BX; simpl; auto).
    destruct (lower_structure x t s u mid L FS X BT)
      as [FM [NM [BU [SU REST]]]].
    apply IH; [|eapply equations_below_mono; eauto|].
    + destruct (bind_preserves_normalization x t s u mid L FS X BT); assumption.
    + apply scoped_store_cons; [eapply lower_preserves_scoped_store; eauto|exact SU].
  - intros a b c d todo s result NE U IH.
    destruct result as [out|]; simpl; auto.
    intros FS B S; inversion B as [|ab rest [BA BC] BW]; subst; simpl in *.
    apply ids_below_pair in BA as [BA BB].
    apply ids_below_pair in BC as [BC BD].
    apply IH; auto. constructor; [split; assumption|].
    constructor; [split; assumption|exact BW].
  - auto.
Qed.

(** Успешная унификация сохраняет ограничения уровней при свежем ограниченном
    входе; извлекаем соответствующую компоненту взаимной индукции. *)
Theorem unify_preserves_scoped_store : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store s) ->
    scoped_store (store out).
Proof.
  intros work s out U; inversion U; subst.
  exact (proj1 unify_scoped_mutual work s _ H0).
Qed.

(** Успешная унификация термов с ограниченными идентификаторами сохраняет
    корректность состояния и не уменьшает счётчик. Используются сохранение
    нормализуемости и соблюдение областей видимости в хранилище. *)
Lemma unification_state_wf : forall a b s out,
    search_state_wf s -> ids_below (next_id s) a -> ids_below (next_id s) b ->
    unify [(a, b)] s (Some out) ->
    search_state_wf out /\ next_id s <= next_id out.
Proof.
  intros a b s out [F [N S]] A B U.
  assert (E : equations_below (next_id s) [(a,b)]).
  { constructor; [simpl; auto|constructor]. }
  destruct (unify_preserves_store_normalization _ _ _ U F E N)
    as [F' [L [N' _]]]. split; [|assumption].
  split; [assumption|]. split; [assumption|].
  eapply unify_preserves_scoped_store; eauto.
Qed.

(** Успешный поиск сохраняет ограничения уровней и нормализацию хранилища,
    поэтому нормальная форма допустимого на уровне терма допустима на нём же. *)
Corollary unify_preserves_scoped_normalization : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store s) ->
    store_normalizes (store s) ->
    scoped_store (store out) /\ store_normalizes (store out) /\
    (forall t u k, normal (store out) t u -> scoped_term k t -> scoped_term k u).
Proof.
  intros work s out U F B S N.
  pose proof (unify_preserves_scoped_store work s out U F B S) as SO.
  destruct (unify_preserves_store_normalization work s out U F B N)
    as [_ [_ [NO _]]].
  split; [exact SO|]. split; [exact NO|].
  intros; eapply normal_preserves_scope; eauto.
Qed.

(** Любой выбор нормальных форм моделирует выходное и исходное хранилища и
    решает уравнения. Любое исходное решение, допустимое по уровням,
    факторизуется через него только на ID < [next_id s], с допустимым остатком,
    моделирующим выходное хранилище. Допустимость самого выбора здесь не
    предполагается и не утверждается; глобальный MGU не доказывается. *)
Theorem relational_scoped_mgu : forall work s out sigma,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work ->
    normalizes_variables (store out) sigma ->
    store_model sigma (store out) /\ store_model sigma (store s) /\
    equations_model sigma work /\
    forall rho, store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work ->
      exists residual, scoped_instance residual /\
        store_model residual (store out) /\
        forall x, fst x < next_id s ->
          rho x = instance residual (sigma x).
Proof.
  intros work s out sigma U F B N.
  assert (M : store_model sigma (store out)).
  { apply normal_substitution_model; exact N. }
  destruct (unify_model_sound work s out sigma U M) as [MS E].
  split; [exact M|]. split; [exact MS|]. split; [exact E|].
  intros rho MR SR ER.
  destruct (unify_factorization work s out rho U F B MR SR ER)
    as [r [R [RM RF]]].
  exists r; split; [exact R|]. split; [exact RM|].
  intros x X; apply RF; auto.
Qed.

(** Корректность уровней выходного хранилища делает выбор нормальных форм
    допустимым. Предыдущая теорема даёт факторизацию допустимых исходных
    решений на ID < [next_id s] через допустимый остаток, моделирующий выходное
    хранилище; утверждения о глобальном MGU нет. *)
Corollary relational_scoped_mgu_from_store : forall work s out sigma,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store out) ->
    normalizes_variables (store out) sigma ->
    scoped_instance sigma /\ store_model sigma (store out) /\
    store_model sigma (store s) /\ equations_model sigma work /\
    forall rho, store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work ->
      exists residual, scoped_instance residual /\
        store_model residual (store out) /\
        forall x, fst x < next_id s ->
          rho x = instance residual (sigma x).
Proof.
  intros work s out sigma U F B S N.
  assert (SC : scoped_instance sigma).
  { intros x; eapply normal_preserves_scope; [apply N|exact S|].
    simpl; lia. }
  split; [exact SC|]. eapply relational_scoped_mgu; eauto.
Qed.

(** Если успешное выходное хранилище нормализуемо и допустимо по уровням,
    его нормальная подстановка моделирует оба хранилища и решает входные
    уравнения. При свежем ограниченном входе всякое допустимое решение
    факторизуется через неё на именах ниже [next_id s]; остаточная
    подстановка допустима и моделирует выходное хранилище. *)
Theorem normal_unifier_principal : forall work s out
    (S : store_normalizes (store out)),
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store out) ->
    let sigma := normal_substitution (store out) S in
    scoped_instance sigma /\ store_model sigma (store out) /\
    store_model sigma (store s) /\ equations_model sigma work /\
    forall rho, store_model rho (store s) -> scoped_instance rho ->
      equations_model rho work ->
      exists residual, scoped_instance residual /\
        store_model residual (store out) /\
        forall x, fst x < next_id s ->
          rho x = instance residual (sigma x).
Proof.
  intros work s out S U F B Scope; cbn zeta.
  eapply relational_scoped_mgu_from_store; eauto.
  exact (normal_substitution_correct (store out) S).
Qed.

(** Достаточно потребовать нормализуемость и допустимость по уровням
    от исходного хранилища: успешный поиск сохраняет оба свойства.
    Получаем явно заданную нормальную подстановку результата и её
    свойство факторизации на исходной области идентификаторов. *)
Theorem unify_normal_scoped_mgu : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store s) ->
    store_normalizes (store s) ->
    exists S : store_normalizes (store out),
      let sigma := normal_substitution (store out) S in
      scoped_instance sigma /\ store_model sigma (store out) /\
      store_model sigma (store s) /\ equations_model sigma work /\
      forall rho, store_model rho (store s) -> scoped_instance rho ->
        equations_model rho work ->
        exists residual, scoped_instance residual /\
          store_model residual (store out) /\
          forall x, fst x < next_id s ->
            rho x = instance residual (sigma x).
Proof.
  intros work s out U F B Scope Normal.
  destruct (unify_preserves_scoped_normalization work s out U F B Scope Normal)
    as [OutScope [OutNormal _]].
  exists OutNormal; eapply normal_unifier_principal; eauto.
Qed.

(** Существует допустимое по уровням решение успешной задачи, через которое
    каждое допустимое исходное решение факторизуется на ID < [next_id s].
    Остаток допустим и моделирует выходное хранилище; глобальный MGU не
    утверждается. Свидетель — нормальная подстановка из предыдущей теоремы. *)
Theorem unify_scoped_mgu : forall work s out,
    unify work s (Some out) -> fresh_state s ->
    equations_below (next_id s) work -> scoped_store (store s) ->
    store_normalizes (store s) ->
    exists sigma, scoped_instance sigma /\ store_model sigma (store out) /\
      store_model sigma (store s) /\ equations_model sigma work /\
      forall rho, store_model rho (store s) -> scoped_instance rho ->
        equations_model rho work ->
        exists residual, scoped_instance residual /\
          store_model residual (store out) /\
          forall x, fst x < next_id s ->
            rho x = instance residual (sigma x).
Proof.
  intros work s out U Fresh Bound Scoped Normal.
  destruct (unify_normal_scoped_mgu work s out U Fresh Bound Scoped Normal)
    as [S Principal].
  exists (normal_substitution (store out) S); exact Principal.
Qed.
