From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Unification.Unification
  Rule.RuleFormulas Rule.Preparation.RulePreparation Rule.Search.RuleSearch
  Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.

(** * Монотонность хранилища вдоль Rule-поиска

    Этот файл закрывает единственное синтаксическое условие, остававшееся
    гипотезой в [tests.RuleSearchAnswerBridge]: входное хранилище
    [store s] продолжает содержаться в хранилище любого фактического
    ответа [out] Rule-поиска. Утверждение доказывается для ВСЕЙ переходной
    системы [RS.step], а не только для обычного (свободного от [GRule])
    фрагмента.

    Содержание инварианта — «исполнение только добавляет связи и никогда не
    заменяет уже видимые». Формально это [lookup_extends] из
    [Substitution.Substitution]: каждая связь [x ↦ t] исходного хранилища
    находится в новом с тем же самым образом [t]. Именно это, а не более
    слабое семантическое [store_model], нужно мосту
    ([store_model_restrict] переводит одно в другое).

    Почему замена невозможна — разбор всех переходов:

    - успешная унификация ([Step_eq_success], [Step_back_atom_success],
      [Step_back_implies_success]) только добавляет связи: это уже доказано
      в [Unification.unify_lookup_extends], и опирается оно на то, что
      [lower] связывает лишь свободную логическую переменную
      ([lower_head_free]), а [StoreImpl.set] по свободному ключу не затеняет
      старых записей ([lookup_extends_put]);
    - фаза подготовки [GRule] ([Step_prepare_success]) хранилище не меняет
      вовсе: [RP.prepare_spec] даёт [store s' = store s];
    - выделение свежего имени ([Step_exists]) и вход под [GForall]
      ([Step_forall]) увеличивают только счётчик [next_id]; хранилище
      остаётся прежним ([fresh], запись состояния);
    - возобновление произведений [RS.resume] и [RS.resume_rule] передаёт
      состояние левой ветви без изменений (производная программная формула
      [RD.derive_ctx] синтаксическая и хранилищем не управляет);
    - остальные переходы вообще не трогают состояние.

    Все равенства хранилищ, на которые опирается разбор, зафиксированы
    отдельными леммами ([fresh_store], [forall_state_store],
    [prepare_store_same], [resume_store_extends],
    [resume_rule_store_extends]); в доказательстве шага они выполняются
    также и вычислением [simpl], но леммы полезны при повторном
    использовании.

    Поэтому контрпримера нет: сильная формулировка через [lookup_extends]
    верна. Более слабая «store_model-факторизация» получается из неё
    бесплатно ([store_model_restrict]) и приведена ниже как следствие.

    Инвариант по дереву [tree_store_extends init t] не требует ни
    [state_wf], ни [leaf_wf], ни [GRule]-свободы: он говорит только о
    хранилищах активных состояний и о том, что оба вида произведений
    наследуют его от левой ветви. У продолжений ([continuation],
    [rule_continuation]) собственного хранилища нет, поэтому проверять у них
    нечего.

    Важно, что инвариант не утверждает равенства хранилищ на разных
    поддеревьях: у левой ветви произведения, у её продолжения и у правой
    ветви суммы хранилища, вообще говоря, различны (левая ветвь могла
    выполнить много унификаций). Утверждается лишь общая нижняя граница:
    каждое из них расширяет ОДНО И ТО ЖЕ исходное [init]. Именно это и
    переносит свойство на ответ: возобновлённый узел произведения получает
    хранилище ответа левой ветви, а не какое-то «своё» хранилище
    продолжения. Поэтому факт «[store] у поддеревьев разные» не мешает:
    сравнивать их между собой не нужно.

    Отдельно про [GRule]: [prepare] действительно выделяет свежие имена, но
    сохраняет их в списке [vs] и использует при сопоставлении, а в
    [state.store] не добавляет ничего. По [RP.prepare_spec] выполняется
    [store s' = store s] (меняется только [next_id] на [n]); поэтому
    подготовка монотонность не нарушает, а свежие имена в доказательстве
    [lookup_extends] не участвуют вовсе. Для ответа следствие о реализации
    действует в направлении от выходного хранилища ко входному: любая
    модель расширения удовлетворяет и исходным связям.

    Ни аксиом, ни функциональной экстенсиональности, ни [Eqdep], ни
    [proof_irrelevance] не используется. *)

(** ** Инвариант дерева

    Хранилище каждого активного состояния расширяет исходное [init], а
    произведения проверяют левую ветвь. Для [RProduct] и [RRuleProduct]
    возобновлённый узел создаётся с тем же состоянием, что и ответ левой
    ветви (см. [resume_store_extends], [resume_rule_store_extends]), поэтому
    отдельного условия на продолжение не нужно; это существенно
    используется в доказательстве шага
    ([Step_product_answer_stop] и [Step_rule_product_answer_stop]). *)

Fixpoint tree_store_extends (init : StoreImpl.t) (t : RS.search_tree) : Prop :=
  match t with
  | RS.RLeaf _ _ _ _ s => lookup_extends init (store s)
  | RS.RSelect _ _ _ _ _ s => lookup_extends init (store s)
  | RS.RBackchain _ _ _ _ _ _ s => lookup_extends init (store s)
  | RS.RPrepare _ _ _ _ _ _ _ _ s => lookup_extends init (store s)
  | RS.RSum lhs rhs =>
      tree_store_extends init lhs /\ tree_store_extends init rhs
  | RS.RProduct lhs _ => tree_store_extends init lhs
  | RS.RRuleProduct lhs _ => tree_store_extends init lhs
  end.

(** Ответ [RAnswer s] обязан выдавать хранилище, расширяющее [init];
    неответные метки условия не накладывают. Это ровно та часть контракта,
    которая переносится на состояние ответа. *)
Definition answer_store_extends (init : StoreImpl.t) (l : RS.label) : Prop :=
  match l with
  | RS.RAnswer s => lookup_extends init (store s)
  | RS.RTick => True
  | RS.RDeadEnd => True
  | RS.RPrepareReject => True
  end.

(** ** Вспомогательные факты о переходах, не меняющих хранилище

    Для начального листа [RLeaf ... s] инвариант выполняется при
    [init := store s] рефлексивно, поэтому никакой корректности листа для
    [lookup_extends] не требуется (см. [leaf_answer_lookup_extends]). *)

(** Выделение свежего имени увеличивает только счётчик. *)
Lemma fresh_store : forall (level : nat) (s : state),
  store (snd (fresh level s)) = store s.
Proof. reflexivity. Qed.

(** Вход под всеобщий квантор сохраняет хранилище и повышает счётчик. *)
Lemma forall_state_store : forall (s : state) (level : nat),
  store {| store := store s; next_id := S (next_id s) |} = store s.
Proof. reflexivity. Qed.

(** Успешная подготовка [GRule] хранилище не меняет. *)
Lemma prepare_store_same : forall {B} level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma s',
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  store s' = store s.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' H.
  exact (proj1 (proj2 (proj2 (proj2
    (RP.prepare_spec B level s S env q n a d vs a' d' sigma s' H))))).
Qed.

(** Возобновление обычного произведения передаёт состояние как есть. *)
Lemma resume_store_extends : forall init (k : RS.continuation) (s : state),
  lookup_extends init (store s) ->
  tree_store_extends init (RS.resume k s).
Proof.
  intros init k s H. unfold RS.resume. simpl. exact H.
Qed.

(** Возобновление произведения правила передаёт состояние запроса как есть:
    производная программная формула [RD.derive_ctx] вычисляется
    синтаксически и хранилище не изменяет. *)
Lemma resume_rule_store_extends : forall init (k : RS.rule_continuation)
    (s : state) (S : store_normalizes (store s)),
  lookup_extends init (store s) ->
  tree_store_extends init (RS.resume_rule k s S).
Proof.
  intros init k s S H. unfold RS.resume_rule. simpl. exact H.
Qed.

(** ** Один шаг сохраняет инвариант и безопасность ответа

    Формулировка объединяет два обязательства: метка ответа расширяет
    исходное хранилище, живой преемник снова удовлетворяет инварианту.
    Доказательство — индукция по выводу [RS.step]. Ни одно правило не
    предполагает заключение: в случае унификации новое расширение даёт
    [unify_lookup_extends], в случае подготовки — [prepare_store_same], в
    случаях возобновления — уже установленное свойство ответа левой ветви. *)

Lemma store_step : forall (t : RS.search_tree) (l : RS.label)
    (next : RS.configuration) init,
  tree_store_extends init t -> RS.step t l next ->
  answer_store_extends init l /\
  (match next with
   | RS.RStop => True
   | RS.RRunning u => tree_store_extends init u
   end).
Proof.
  intros t l next init Inv Stp.
  induction Stp; simpl in Inv |- *.
  - (* Step_true *) split; [exact Inv|exact I].
  - (* Step_false *) split; [exact I|exact I].
  - (* Step_eq_success *)
    match goal with U : unify _ _ (Some ?o) |- _ =>
      split; [exact (lookup_extends_trans init (store s) (store o) Inv
        (unify_lookup_extends _ _ o U))|exact I] end.
  - (* Step_eq_failure *) split; [exact I|exact I].
  - (* Step_or *) split; [exact I|split; exact Inv].
  - (* Step_and *) split; [exact I|exact Inv].
  - (* Step_exists *) split; [exact I|exact Inv].
  - (* Step_forall *) split; [exact I|exact Inv].
  - (* Step_implies *) split; [exact I|exact Inv].
  - (* Step_atom *) split; [exact I|exact Inv].
  - (* Step_rule_enter *) split; [exact I|exact Inv].
  - (* Step_prepare_success *)
    match goal with
    | P : RP.prepare ?level ?st ?SN ?env ?q ?n ?a ?d
          = Some (?vs, ?a', ?d', ?sg, ?s') |- _ =>
        rewrite (prepare_store_same level st SN env q n a d vs a' d' sg s' P)
    end.
    split; [exact I|exact Inv].
  - (* Step_prepare_reject *) split; [exact I|exact I].
  - (* Step_select_nil *) split; [exact I|exact I].
  - (* Step_select_cons *) split; [exact I|split; exact Inv].
  - (* Step_back_and *) split; [exact I|split; exact Inv].
  - (* Step_back_forall *) split; [exact I|exact Inv].
  - (* Step_back_atom_other *) split; [exact I|exact I].
  - (* Step_back_atom_success *)
    match goal with U : unify _ _ (Some ?o) |- _ =>
      split; [exact (lookup_extends_trans init (store s) (store o) Inv
        (unify_lookup_extends _ _ o U))|exact I] end.
  - (* Step_back_atom_failure *) split; [exact I|exact I].
  - (* Step_back_implies_other *) split; [exact I|exact I].
  - (* Step_back_implies_success *)
    match goal with U : unify _ _ (Some ?o) |- _ =>
      split; [exact I|exact (lookup_extends_trans init (store s) (store o)
        Inv (unify_lookup_extends _ _ o U))] end.
  - (* Step_back_implies_failure *) split; [exact I|exact I].
  - (* Step_sum_stop *)
    destruct Inv as [IL IR].
    destruct (IHStp IL) as [Ans _].
    split; [exact Ans|exact IR].
  - (* Step_sum_more *)
    destruct Inv as [IL IR].
    destruct (IHStp IL) as [Ans Next].
    split; [exact Ans|split; [exact IR|exact Next]].
  - (* Step_product_nonanswer_stop *) split; [exact I|exact I].
  - (* Step_product_nonanswer_more *)
    destruct (IHStp Inv) as [_ Next].
    split; [exact I|exact Next].
  - (* Step_product_answer_stop *)
    destruct (IHStp Inv) as [Ans _].
    split; [exact I|exact Ans].
  - (* Step_product_answer_more *)
    destruct (IHStp Inv) as [Ans Next].
    split; [exact I|split; [exact Ans|exact Next]].
  - (* Step_rule_product_nonanswer_stop *) split; [exact I|exact I].
  - (* Step_rule_product_nonanswer_more *)
    destruct (IHStp Inv) as [_ Next].
    split; [exact I|exact Next].
  - (* Step_rule_product_answer_stop *)
    destruct (IHStp Inv) as [Ans _].
    split; [exact I|exact Ans].
  - (* Step_rule_product_answer_more *)
    destruct (IHStp Inv) as [Ans Next].
    split; [exact I|split; [exact Ans|exact Next]].
Qed.

(** Следствие для сохранения конкретной связи: значение [v] не
    переписывается на «более новое». Это прямое раскрытие
    [lookup_extends] и содержательный ответ на вопрос, заменяет ли какой-либо
    переход существующие связи: нет. *)
Corollary answer_preserves_binding : forall (t : RS.search_tree)
    (out : state) (next : RS.configuration) init x v,
  tree_store_extends init t -> RS.step t (RS.RAnswer out) next ->
  StoreImpl.lookup x init = Some v ->
  StoreImpl.lookup x (store out) = Some v.
Proof.
  intros t out next init x v Inv Stp L.
  exact (proj1 (store_step t (RS.RAnswer out) next init Inv Stp) x v L).
Qed.

(** ** Перенос по достижимости

    Инвариант выполняется в каждом достижимом продолжении: индукция по
    [RS.tree_reaches] с использованием сохранения на живом шаге. Ответов это
    утверждение не требует и о завершении ничего не говорит. *)

Lemma tree_store_extends_reaches : forall init (t u : RS.search_tree),
  tree_store_extends init t -> RS.tree_reaches t u ->
  tree_store_extends init u.
Proof.
  intros init t u Inv R. revert Inv.
  induction R as [t|t l u v Stp R IH]; intro Inv.
  - exact Inv.
  - apply IH.
    exact (proj2 (store_step t l (RS.RRunning u) init Inv Stp)).
Qed.

(** ** Главный результат: ответ расширяет исходное хранилище

    Никакой гипотезы о заключении нет: [lookup_extends] выводится из
    фактической достижимости и фактического ответа. Корректность листа,
    [state_wf], нормализуемость и свобода от [GRule] не используются. *)

Theorem answer_lookup_extends : forall (t : RS.search_tree) init
    (u : RS.search_tree) (out : state) (next : RS.configuration),
  tree_store_extends init t ->
  RS.tree_reaches t u ->
  RS.step u (RS.RAnswer out) next ->
  lookup_extends init (store out).
Proof.
  intros t init u out next Inv R Stp.
  pose proof (tree_store_extends_reaches init t u Inv R) as Wu.
  exact (proj1 (store_step u (RS.RAnswer out) next init Wu Stp)).
Qed.

(** Частный случай начального листа: достаточно [init := store s], и
    инвариант начала выполняется рефлексивно. *)
Corollary leaf_answer_lookup_extends : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) (s : state)
    (u : RS.search_tree) (out : state) (next : RS.configuration),
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  lookup_extends (store s) (store out).
Proof.
  intros B ctx env level g s u out next R Stp.
  eapply answer_lookup_extends with (t := RS.RLeaf ctx env level g s)
    (init := store s); [|exact R|exact Stp].
  intros x v L. exact L.
Qed.

(** ** Более слабая, чисто семантическая факторизация

    Мосту [RuleSearchAnswerBridge] нужна не вся синтаксическая информация
    [lookup_extends], а только перенос моделей: любая модель выходного
    хранилища моделирует и входное. Это ровно [store_model_restrict], и она
    выводится из предыдущей теоремы. Формулировка приведена явно, чтобы
    показать: сильный инвариант не «перепредполагает» заключение — он даёт
    более слабое и содержательное следствие. *)

Corollary leaf_answer_store_model_restrict : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) (s : state)
    (u : RS.search_tree) (out : state) (next : RS.configuration)
    (rho : variable -> runtime_term),
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  store_model rho (store out) ->
  store_model rho (store s).
Proof.
  intros B ctx env level g s u out next rho R Stp M.
  exact (store_model_restrict rho (store s) (store out)
    (leaf_answer_lookup_extends B ctx env level g s u out next R Stp) M).
Qed.

(** ** Отчёт об основаниях

    Используются только уже доказанные [unify_lookup_extends],
    [RP.prepare_spec] и структурная индукция по [RS.step]; новых аксиом,
    функциональной экстенсиональности, равенства доказательств или [Eqdep]
    в приведённом рассуждении не требуется. *)
