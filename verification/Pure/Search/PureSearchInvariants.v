From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Pure.Search.PureSearch.
Require Import Terms Pure.PureFormulas Streams Unification.Unification
  Unification.UnificationSoundness.

(** * Инварианты чистого поиска

    После определения LTS отделим локальную корректность узла от свойства
    всего дерева. [tree_structural] сохраняется каждым шагом и обеспечивает
    корректность достигнутых ответов и нижнюю границу их счётчиков. Отсюда
    следует будущая готовность, используемая при построении исполнения; ни
    инвариант, ни готовность сами по себе не обещают появления ответа. *)

(** Состояние имеет свежий счётчик, нормализуемое и корректное по области
    видимости хранилище; область проверяется относительно каждого ключа. *)
Definition state_wf s :=
  fresh_state s /\ store_normalizes (store s) /\ scoped_store (store s).
(** Корректность листа объединяет инвариант состояния и корректность контекста,
    окружения и цели относительно его счётчика и уровня. *)
Definition leaf_wf {B} d (env : environment B) level (g : goal B) s :=
  state_wf s /\ context_wf (next_id s) level d /\
  environment_wf (next_id s) level env /\
  goal_wf (next_id s) level g.
(** Для обратного вывода дополнительно проверяются выбранная программная формула и
    runtime-терм целевого атома. *)
Definition backchain_wf {B} d (env : environment B) level
    (clause : clause B) target s :=
  state_wf s /\ context_wf (next_id s) level d /\
  environment_wf (next_id s) level env /\
  clause_wf (next_id s) level clause /\
  runtime_wf (next_id s) level target.
(** При выборе правила корректны состояние, полный и оставшийся контексты,
    а также аргумент искомого атома. *)
Definition select_wf d remaining level target s :=
  state_wf s /\ context_wf (next_id s) level d /\
  context_wf (next_id s) level remaining /\
  runtime_wf (next_id s) level target.
(** Продолжение корректно при границе, если его сохранённые контекст,
    окружение и цель корректны на сохранённом уровне. *)
Definition continuation_wf bound (k : continuation) :=
  context_wf bound (cont_level k) (cont_context k) /\
  environment_wf bound (cont_level k) (cont_env k) /\
  goal_wf bound (cont_level k) (cont_goal k).

(** Увеличение счётчика без изменения хранилища сохраняет корректность
    состояния: прежние идентификаторы остаются ниже новой границы. *)
Lemma state_wf_allocate : forall s,
    state_wf s ->
    state_wf {| store := store s; next_id := S (next_id s) |}.
Proof.
  intros s [F [N S]]; split; [|split; assumption].
  intros x t L; destruct (F x t L) as [X T]; split; [simpl; lia|].
  eapply (ids_below_mono (next_id s)); [simpl; lia|exact T].
Qed.

(** Добавление свежей логической переменной либо eigen-переменной нового
    уровня сохраняет корректность окружения при увеличенном счётчике. Случаи
    нового и прежних имён проверяются отдельно. *)
Lemma allocate_environment : forall {B} (env : environment B) s level,
    environment_wf (next_id s) level env ->
    environment_wf (S (next_id s)) level
      (extend_environment (fst (fresh level s)) env) /\
    environment_wf (S (next_id s)) (S level)
      (extend_environment (EVar (next_id s, S level)) env).
Proof.
  intros B env s level E; split; intros [x|]; simpl.
  - eapply (runtime_wf_mono _ (next_id s) _ level); [lia|lia|apply E].
  - split.
    + unfold ids_below; simpl; intros i [H|[]]; subst; lia.
    + simpl; lia.
  - eapply (runtime_wf_mono _ (next_id s) _ level); [lia|lia|apply E].
  - split.
    + unfold ids_below; simpl; intros i [H|[]]; subst; lia.
    + simpl; lia.
Qed.

(** Успешная унификация термов с ограниченными идентификаторами сохраняет
    корректность состояния и не уменьшает счётчик. Используются теоремы о
    нормализации и области хранилища; корректность продолжения не утверждается. *)
Lemma unification_state_wf : forall a b s out,
    state_wf s -> ids_below (next_id s) a -> ids_below (next_id s) b ->
    unify [(a, b)] s (Some out) ->
    state_wf out /\ next_id s <= next_id out.
Proof.
  intros a b s out [F [N S]] A B U.
  assert (E : equations_below (next_id s) [(a,b)]).
  { constructor; [simpl; auto|constructor]. }
  destruct (unify_preserves_store_normalization _ _ _ U F E N)
    as [F' [L [N' _]]]. split; [|assumption].
  split; [assumption|]. split; [assumption|].
  eapply unify_preserves_scoped_store; eauto.
Qed.

(** Раскрытие импликации корректного листа сохраняет корректность: посылка
    добавляется в контекст как замыкание с текущим окружением. *)
Lemma implies_leaf_wf : forall B d (env : environment B) level clause g s,
    leaf_wf d env level (GImplies clause g) s ->
    leaf_wf ({| closure_binders := B; closure_clause := clause;
                closure_env := env |} :: d) env level g s.
Proof.
  intros B d env level clause g s [S [D [E [C G]]]].
  split; [exact S|]. split.
  - constructor; [unfold closure_wf; simpl; split; assumption|exact D].
  - split; assumption.
Qed.

(** Шаг существования сохраняет корректность листа при выделении свежей
    логической переменной; используются выделение и монотонность границы. *)
Lemma exists_leaf_wf : forall {B} d (env : environment B) level g s,
    leaf_wf d env level (GExists g) s ->
    leaf_wf d (extend_environment (fst (fresh level s)) env) level g
      (snd (fresh level s)).
Proof.
  intros B d env level g s [St [D [E G]]]. simpl in G |- *.
  split; [apply state_wf_allocate; exact St|]. split.
  - eapply (context_wf_mono d (next_id s) (S (next_id s)) level level);
      [lia|lia|exact D].
  - split; [apply (proj1 (allocate_environment env s level E))|].
    eapply (proj1 formulas_wf_mono _ _ (next_id s) (S (next_id s))
      level level); [lia|lia|exact G].
Qed.

(** Шаг всеобщности сохраняет корректность при новой eigen-переменной,
    увеличивая счётчик и уровень. Остальные данные ослабляются монотонностью. *)
Lemma forall_leaf_wf : forall {B} d (env : environment B) level g s,
    leaf_wf d env level (GForall g) s ->
    leaf_wf d (extend_environment (EVar (next_id s, S level)) env) (S level) g
      {| store := store s; next_id := S (next_id s) |}.
Proof.
  intros B d env level g s [St [D [E G]]]. simpl in G |- *.
  split; [apply state_wf_allocate; exact St|]. split.
  - eapply (context_wf_mono d (next_id s) (S (next_id s)) level (S level));
      [lia|lia|exact D].
  - split; [apply (proj2 (allocate_environment env s level E))|].
    eapply (proj1 formulas_wf_mono _ _ (next_id s) (S (next_id s))
      level (S level)); [lia|lia|exact G].
Qed.

(** Корректный атомный лист переходит к корректному выбору правила;
    корректность целевого терма следует из корректности инстанцирования. *)
Lemma atom_select_wf : forall {B} d (env : environment B) level p t u s,
    leaf_wf d env level (GAtom p t) s -> instantiate env t = u ->
    select_wf d d level u s.
Proof.
  intros B d env level p t u s [S [D [E T]]] I.
  split; [exact S|]. split; [exact D|]. split; [exact D|].
  eapply instantiate_wf; eauto.
Qed.

(** Выбор первого замыкания корректного непустого списка даёт корректные
    обратный вывод и поиск по хвосту. Инвертируем корректность списка. *)
Lemma select_cons_wf : forall {B} d clause (env : environment B) rest level target s,
    select_wf d ({| closure_binders := B; closure_clause := clause;
                    closure_env := env |} :: rest) level target s ->
    backchain_wf d env level clause target s /\
    select_wf d rest level target s.
Proof.
  intros B d clause env rest level target s [S [D [R T]]].
  inversion R as [|c cs C Rest]; subst. unfold closure_wf in C; simpl in C.
  destruct C as [E P]. split.
  - unfold backchain_wf; tauto.
  - unfold select_wf; tauto.
Qed.

(** При обратном выводе всеобщей программной формулы свежая логическая переменная
    сохраняет корректность узла; граница остальных данных увеличивается. *)
Lemma back_forall_wf : forall {B} d (env : environment B) level clause target s,
    backchain_wf d env level (DForall clause) target s ->
    backchain_wf d (extend_environment (fst (fresh level s)) env) level clause target
      (snd (fresh level s)).
Proof.
  intros B d env level clause target s [St [D [E [P T]]]]. simpl in P |- *.
  split; [apply state_wf_allocate; exact St|]. split.
  - eapply (context_wf_mono d (next_id s) (S (next_id s)) level level);
      [lia|lia|exact D].
  - split; [apply (proj1 (allocate_environment env s level E))|].
    split.
    + eapply (proj2 formulas_wf_mono _ _ (next_id s) (S (next_id s))
        level level);
        [lia|lia|exact P].
    + eapply (runtime_wf_mono target (next_id s) (S (next_id s)) level level);
        [lia|lia|exact T].
Qed.

(** Корректные состояние и продолжение при его счётчике дают корректный
    возобновлённый лист непосредственно по определениям. *)
Lemma resume_leaf_wf : forall k s,
    state_wf s -> continuation_wf (next_id s) k ->
    leaf_wf (cont_context k) (cont_env k) (cont_level k) (cont_goal k) s.
Proof. intros k s S [D [E G]]; split; [exact S|]. auto. Qed.

(** После успешной унификации головы корректного правила его тело образует
    корректный лист, а счётчик не уменьшается. Используются корректность
    инстанцирования, сохранение состояния унификацией и монотонность границ. *)
Lemma back_implies_success_wf : forall {B} d (env : environment B)
    level body p head target s h out,
    backchain_wf d env level (DImplies body p head) target s ->
    instantiate env head = h -> unify [(h, target)] s (Some out) ->
    leaf_wf d env level body out /\ next_id s <= next_id out.
Proof.
  intros B d env level body p head target s h out
    [S [D [E [[G H] T]]]] I U.
  destruct (instantiate_wf head env (next_id s) level h H E I) as [HB HS].
  destruct T as [TB TS].
  destruct (unification_state_wf h target s out S HB TB U) as [SO N].
  split; [|exact N]. split; [exact SO|]. split.
  - eapply context_wf_mono; eauto.
  - split.
    + intros x. eapply runtime_wf_mono; eauto.
    + eapply (proj1 formulas_wf_mono); eauto.
Qed.

(** Локальная готовность достаточна для следующего шага: для суммы нужны обе
    ветви, для произведения — только левая. Сохранение при шагах не заложено. *)
Fixpoint tree_ready (tree : search_tree) : Prop :=
  match tree with
  | Leaf d env level g s => leaf_wf d env level g s
  | Select d remaining level _ target s =>
      select_wf d remaining level target s
  | Backchain d env level clause _ target s =>
      backchain_wf d env level clause target s
  | Sum lhs rhs => tree_ready lhs /\ tree_ready rhs
  | Product lhs _ => tree_ready lhs
  end.

(** Конечная достижимость проходит только через продолжающиеся шаги и не
    предполагает ни заранее заданного потока, ни существования ответа. *)
Inductive tree_reaches : search_tree -> search_tree -> Prop :=
(** Пустой префикс. *)
| Reaches_refl : forall t, tree_reaches t t
(** Один продолжающийся шаг с последующим конечным префиксом. *)
| Reaches_step : forall t l u v,
    step t l (Running u) -> tree_reaches u v -> tree_reaches t v.

(** Одной локальной проверки недостаточно для рассуждения о дальнейшем поиске:
    после шага дерево может измениться. Поэтому требуем готовности каждого
    дерева, достижимого конечным продолжающимся префиксом, включая исходное.
    Само это условие не утверждает существования бесконечного исполнения. *)
Definition future_ready (t : search_tree) : Prop :=
  forall u, tree_reaches t u -> tree_ready u.

(** Сохранённое продолжение должно быть применимо не только к ближайшему
    ответу, но и к ответу после любого конечного префикса. Контракт требует
    для каждого такого ответа корректного состояния и нижней границы счётчика;
    существование самого ответа он не обещает. *)
Definition answer_contract (t : search_tree) (bound : nat) : Prop :=
  forall u s next, tree_reaches t u -> step u (Answer s) next ->
    state_wf s /\ bound <= next_id s.

(** Продолжение остаётся корректным при увеличении границы: это следует из
    монотонности контекста, окружения и цели на неизменном уровне. *)
Lemma continuation_wf_mono : forall k n m,
    n <= m -> continuation_wf n k -> continuation_wf m k.
Proof.
  intros k n m N [D [E G]]. split.
  - eapply context_wf_mono; eauto.
  - split.
    + intros x. eapply runtime_wf_mono; eauto.
    + eapply (proj1 formulas_wf_mono); eauto.
Qed.

(** Структурный инвариант задаёт нижнюю границу всех активных счётчиков и их
    локальную корректность. Произведение хранит собственную, возможно более
    сильную границу для левой ветви и продолжения; кванторов по трассам нет. *)
Fixpoint tree_structural (bound : nat) (t : search_tree) : Prop :=
  match t with
  | Leaf d env level g s =>
      leaf_wf d env level g s /\ bound <= next_id s
  | Select d remaining level _ target s =>
      select_wf d remaining level target s /\ bound <= next_id s
  | Backchain d env level clause _ target s =>
      backchain_wf d env level clause target s /\ bound <= next_id s
  | Sum lhs rhs => tree_structural bound lhs /\ tree_structural bound rhs
  | Product lhs k =>
      exists inner, bound <= inner /\ tree_structural inner lhs /\
        continuation_wf inner k
  end.

(** Структурный инвариант можно ослабить до меньшей нижней границы. Индукция
    по дереву сохраняет внутреннюю границу произведения. *)
Lemma tree_structural_weaken : forall t n m,
    n <= m -> tree_structural m t -> tree_structural n t.
Proof.
  induction t; simpl; intros lo hi N W; try (destruct W; split; auto; lia).
  - destruct W as [L R]; split; eauto.
  - destruct W as [inner [B [L K]]].
    exists inner; split; [lia|]. split; assumption.
Qed.

(** Структурный инвариант влечёт локальную готовность. Индукция забывает
    границы и корректность продолжения, не нужные для готовности. *)
Lemma tree_structural_ready : forall t bound,
    tree_structural bound t -> tree_ready t.
Proof.
  induction t; simpl; intros bound W; try tauto.
  - destruct W as [L R]; split; eauto.
  - destruct W as [inner [_ [L _]]]; eauto.
Qed.

(** Корректный лист структурно корректен с нижней границей, равной его
    счётчику; неравенство рефлексивно. *)
Lemma leaf_structural_initial : forall {B} d (env : environment B) level g s,
    leaf_wf d env level g s ->
    tree_structural (next_id s) (Leaf d env level g s).
Proof. intros; simpl; split; auto. Qed.

(** Раскрытие конъюнкции сохраняет структурный инвариант: текущий счётчик
    служит внутренней границей левой ветви и сохранённого продолжения. *)
Lemma structural_and_successor : forall {B} d (env : environment B) level a b s bound,
    tree_structural bound (Leaf d env level (GAnd a b) s) ->
    tree_structural bound
      (Product (Leaf d env level a s)
        {| cont_context := d; cont_binders := B; cont_env := env; cont_level := level;
           cont_goal := b |}).
Proof.
  intros Ty d env level a b s bound [[S [D [E [A B]]]] N].
  simpl. exists (next_id s); split; [exact N|]. split.
  - split; [|apply Nat.le_refl]. unfold leaf_wf; tauto.
  - unfold continuation_wf; simpl; tauto.
Qed.

(** Раскрытие дизъюнкции сохраняет структурный инвариант обеих ветвей;
    обе наследуют состояние и границу исходного листа. *)
Lemma structural_or_successor : forall {B} d (env : environment B) level a b s bound,
    tree_structural bound (Leaf d env level (GOr a b) s) ->
    tree_structural bound
      (Sum (Leaf d env level a s) (Leaf d env level b s)).
Proof.
  intros Ty d env level a b s bound [[S [D [E [A B]]]] N].
  simpl. unfold leaf_wf; tauto.
Qed.

(** Корректное продолжение можно возобновить со структурным инвариантом,
    если состояние корректно и его счётчик не меньше сохранённой границы. *)
Lemma structural_resume : forall k bound s,
    continuation_wf bound k -> state_wf s -> bound <= next_id s ->
    tree_structural bound (resume k s).
Proof.
  intros k bound s K S N; simpl; split; [|exact N].
  apply resume_leaf_wf; [exact S|].
  eapply continuation_wf_mono; eauto.
Qed.

(** Если непосредственный шаг активной ветви сохраняет структуру и безопасен
    для ответа, то и шаг суммы обладает этими свойствами. Инверсия шага
    рассматривает остановку ветви и её перестановку с соседней. *)
Lemma structural_sum_step : forall left right bound l next,
    tree_structural bound (Sum left right) ->
    (forall a result,
      step left a result ->
      (match result with
       | Stop => True
       | Running t => tree_structural bound t
       end) /\
      (match a with
       | Tick => True
       | Answer s => state_wf s /\ bound <= next_id s
       end)) ->
    step (Sum left right) l next ->
    (match next with
     | Stop => True
     | Running t => tree_structural bound t
     end) /\
    (match l with
     | Tick => True
     | Answer s => state_wf s /\ bound <= next_id s
     end).
Proof.
  intros left right bound l next [L R] IH S.
  inversion S; subst.
  - match goal with H : step left l Stop |- _ =>
      destruct (IH l Stop H) as [_ A] end.
    simpl; auto.
  - match goal with H : step left l (Running left') |- _ =>
      destruct (IH l (Running left') H) as [W A] end.
    simpl; auto.
Qed.

(** Для шага произведения достаточно сохранения структуры и безопасности
    ответа непосредственного шага слева. Инверсия разбирает такт и ответ,
    при ответе возобновляя продолжение; метка произведения всегда [Tick]. *)
Lemma structural_product_step : forall left k bound l next,
    tree_structural bound (Product left k) ->
    (forall inner a result,
      tree_structural inner left -> step left a result ->
      (match result with
       | Stop => True
       | Running t => tree_structural inner t
       end) /\
      (match a with
       | Tick => True
       | Answer s => state_wf s /\ inner <= next_id s
       end)) ->
    step (Product left k) l next ->
    (match next with
     | Stop => True
     | Running t => tree_structural bound t
     end) /\ l = Tick.
Proof.
  intros left k bound l next [inner [B [L K]]] IH S.
  inversion S; subst; split; try reflexivity; simpl; auto.
  - match goal with H : step left (Answer s) Stop |- _ =>
      destruct (IH inner (Answer s) Stop L H) as [_ [SW SN]] end.
    change (tree_structural bound (resume k s)).
    eapply tree_structural_weaken; [exact B|].
    eapply structural_resume; eauto.
  - match goal with H : step left Tick (Running left') |- _ =>
      destruct (IH inner Tick (Running left') L H) as [LS _] end.
    exists inner; split; [exact B|]. split; assumption.
  - match goal with H : step left (Answer s) (Running left') |- _ =>
      destruct (IH inner (Answer s) (Running left') L H)
        as [LS [SW SN]] end.
    split.
    + change (tree_structural bound (resume k s)).
      eapply tree_structural_weaken; [exact B|].
      eapply structural_resume; eauto.
    + exists inner; split; [exact B|]. split; assumption.
Qed.

(** Атомарными здесь называются все узлы, кроме суммы и произведения;
    это понятие относится к структуре поиска, а не к атомарности формулы. *)
Definition atomic_tree (t : search_tree) : Prop :=
  match t with Sum _ _ | Product _ _ => False | _ => True end.

(** Сохранение структуры и безопасность ответов для атомарных узлов влекут
    те же свойства для всех деревьев. Индукция применяет отдельные леммы
    для суммы и произведения к непосредственному шагу их левой ветви. *)
Lemma structural_step_from_atomic :
    (forall t l next bound, atomic_tree t -> tree_structural bound t ->
      step t l next ->
      (match next with Stop => True | Running u => tree_structural bound u end) /\
      (match l with
       | Tick => True | Answer s => state_wf s /\ bound <= next_id s
       end)) ->
    forall t l next bound, tree_structural bound t -> step t l next ->
      (match next with Stop => True | Running u => tree_structural bound u end) /\
      (match l with
       | Tick => True | Answer s => state_wf s /\ bound <= next_id s
       end).
Proof.
  intros Base t. induction t as [B d env level g s|
    d rem level p target s|B d env level clause p target s|
    lhs IHlhs rhs IHrhs|lhs IHlhs k]; intros l next bound W S.
  - eapply (Base (Leaf d env level g s) l next bound); [exact I|exact W|exact S].
  - eapply (Base (Select d rem level p target s) l next bound);
      [exact I|exact W|exact S].
  - eapply (Base (Backchain d env level clause p target s) l next bound);
      [exact I|exact W|exact S].
  - eapply structural_sum_step; [exact W| |exact S].
    intros a result A. eapply IHlhs; [exact (proj1 W)|exact A].
  - destruct (structural_product_step lhs k bound l next W) as [P E].
    + intros inner a result L A. eapply IHlhs; eauto.
    + exact S.
    + subst l; simpl; auto.
Qed.

(** Непосредственный шаг атомарного узла сохраняет структуру продолжения и
    безопасность ответа. Инверсия правил использует доказанные инварианты
    инстанцирования, выделения переменных и унификации. *)
Lemma structural_atomic_step : forall t l next bound,
    atomic_tree t -> tree_structural bound t -> step t l next ->
    (match next with Stop => True | Running u => tree_structural bound u end) /\
    (match l with
     | Tick => True | Answer s => state_wf s /\ bound <= next_id s
     end).
Proof.
  intros t l next bound A W S. inversion S; subst; simpl in A; try contradiction;
    simpl in W |- *; try tauto.
  all: try solve [split; [apply structural_or_successor; exact W|exact I]].
  all: try solve [split; [apply structural_and_successor; exact W|exact I]].
  all: try solve [destruct W as [W Bound]; split; [split|];
    eauto using exists_leaf_wf, forall_leaf_wf, implies_leaf_wf,
      atom_select_wf, back_forall_wf; simpl; try lia].
  all: try solve [destruct W as [W Bound];
    destruct (select_cons_wf _ _ _ _ _ _ _ W) as [L R];
    unfold tree_structural; simpl; tauto].
  all: try solve [destruct W as [[SW [D [E [[P Q] T]]]] Bound];
    split; [simpl; unfold backchain_wf; tauto|exact I]].
  all: try solve [destruct W as [W Bound];
    destruct (back_implies_success_wf _ _ _ _ _ _ _ _ _ _ W eq_refl H0)
      as [L N]; split; [split; [exact L|lia]|exact I]].
  - destruct W as [[SW _] Bound]; auto.
  - destruct W as [[SW [D [E [P Q]]]] Bound].
    destruct (instantiate_wf _ _ _ _ _ P E eq_refl) as [AB _].
    destruct (instantiate_wf _ _ _ _ _ Q E eq_refl) as [BB _].
    destruct (unification_state_wf _ _ _ _ SW AB BB H1) as [O N].
    split; [exact I|]. split; [exact O|lia].
  - destruct W as [W Bound]. split; [split|exact I].
    + exact (exists_leaf_wf _ _ _ _ _ W).
    + lia.
  - destruct W as [W Bound]. split; [split|exact I].
    + exact (back_forall_wf _ _ _ _ _ _ W).
    + lia.
  - destruct W as [[SW [D [E [P T]]]] Bound].
    destruct (instantiate_wf _ _ _ _ _ P E eq_refl) as [HB _].
    destruct (unification_state_wf _ _ _ _ SW HB (proj1 T) H0) as [O N].
    split; [exact I|]. split; [exact O|lia].
Qed.

(** Если каждый продолжающийся шаг сохраняет структурный инвариант, то из
    него следует будущая готовность. Индукция идёт по конечной достижимости,
    не предполагая существования ответа. *)
Lemma structural_preservation_implies_future_ready : forall t bound,
    tree_structural bound t ->
    (forall u l v, tree_structural bound u -> step u l (Running v) ->
      tree_structural bound v) ->
    future_ready t.
Proof.
  intros t bound W P u R. induction R.
  - eapply tree_structural_ready; eauto.
  - apply IHR; eauto.
Qed.

(** Сохранение структуры на шагах и безопасность непосредственных ответов
    дают контракт всех будущих ответов. Индукция по префиксу устанавливает
    структурный инвариант достигнутого дерева. *)
Lemma structural_preservation_implies_answer_contract : forall t bound,
    tree_structural bound t ->
    (forall u l v, tree_structural bound u -> step u l (Running v) ->
      tree_structural bound v) ->
    (forall u s next, tree_structural bound u -> step u (Answer s) next ->
      state_wf s /\ bound <= next_id s) ->
    answer_contract t bound.
Proof.
  intros t bound W P A u s next R S.
  assert (U : tree_structural bound u).
  { induction R; eauto. }
  eauto.
Qed.

(** Каждый шаг структурно корректного дерева сохраняет структуру живого
    преемника и выдаёт только безопасные состояния ответов. Теорема соединяет
    атомарный случай со структурной индукцией. *)
Theorem structural_step : forall t l next bound,
    tree_structural bound t -> step t l next ->
    (match next with Stop => True | Running u => tree_structural bound u end) /\
    (match l with
     | Tick => True | Answer s => state_wf s /\ bound <= next_id s
     end).
Proof. apply structural_step_from_atomic, structural_atomic_step. Qed.

(** Структурная корректность гарантирует готовность после любого конечного
    префикса: применяем переходную лемму и сохранение при одном шаге. *)
Theorem structural_future_ready : forall t bound,
    tree_structural bound t -> future_ready t.
Proof.
  intros t bound W. eapply structural_preservation_implies_future_ready;
    [exact W|]. intros u l v U S.
  exact (proj1 (structural_step u l (Running v) bound U S)).
Qed.

(** Структурная корректность гарантирует контракт всех будущих ответов.
    Оба условия переходной леммы следуют из теоремы об одном шаге. *)
Theorem structural_answer_contract : forall t bound,
    tree_structural bound t -> answer_contract t bound.
Proof.
  intros t bound W. eapply structural_preservation_implies_answer_contract;
    [exact W| |].
  - intros u l v U S.
    exact (proj1 (structural_step u l (Running v) bound U S)).
  - intros u s next U S.
    exact (proj2 (structural_step u (Answer s) next bound U S)).
Qed.

(** Корректный начальный лист готов после каждого конечного префикса:
    сначала строим для него структурный инвариант. *)
Corollary leaf_future_ready : forall {B} d (env : environment B) level g s,
    leaf_wf d env level g s -> future_ready (Leaf d env level g s).
Proof.
  intros. eapply structural_future_ready, leaf_structural_initial; eauto.
Qed.

(** Будущая готовность наследуется живым преемником: любой его префикс
    дополняется исходным шагом до префикса первоначального дерева. *)
Lemma future_ready_after : forall t l u,
    future_ready t -> step t l (Running u) -> future_ready u.
Proof.
  intros t l u H S v R. apply H. eapply Reaches_step; eauto.
Qed.

(** Контракт ответов наследуется живым преемником, поскольку его конечные
    префиксы являются продолжениями префиксов исходного дерева. *)
Lemma answer_contract_after : forall t l u bound,
    answer_contract t bound -> step t l (Running u) ->
    answer_contract u bound.
Proof.
  intros t l u bound H S v s next R A.
  eapply H; [eapply Reaches_step; eauto|exact A].
Qed.

(** Непосредственный ответ дерева с контрактом позволяет безопасно
    возобновить корректное продолжение. Контракт применяется к пустому
    префиксу, затем корректность продолжения ослабляется до счётчика ответа. *)
Lemma contract_resume_wf : forall t k bound s next,
    answer_contract t bound -> continuation_wf bound k ->
    step t (Answer s) next -> tree_ready (resume k s).
Proof.
  intros t k bound s next C K A.
  destruct (C t s next (Reaches_refl t) A) as [S N].
  apply resume_leaf_wf; [exact S|].
  eapply continuation_wf_mono; eauto.
Qed.

(** То же верно для ответа после произвольного конечного префикса: контракт
    обеспечивает корректность состояния и необходимую границу счётчика. *)
Lemma contract_future_resume_wf : forall t u k bound s next,
    answer_contract t bound -> continuation_wf bound k ->
    tree_reaches t u -> step u (Answer s) next -> tree_ready (resume k s).
Proof.
  intros t u k bound s next C K R A.
  destruct (C u s next R A) as [S N].
  apply resume_leaf_wf; [exact S|].
  eapply continuation_wf_mono; eauto.
Qed.

(** После продолжающегося шага левой ветви её будущая готовность и контракт
    сохраняются, как и неизменное продолжение. Применяются леммы наследования. *)
Lemma product_left_invariant_after : forall t u k bound l,
    future_ready t -> answer_contract t bound -> continuation_wf bound k ->
    step t l (Running u) ->
    future_ready u /\ answer_contract u bound /\ continuation_wf bound k.
Proof.
  intros t u k bound l F C K S. split.
  - eapply future_ready_after; eauto.
  - split; [eapply answer_contract_after; eauto|exact K].
Qed.

(** При будущей готовности и контракте левой ветви и корректном продолжении
    каждый живой непосредственный преемник произведения локально готов.
    Инверсия шага использует контракт для возобновления после ответа. *)
Lemma product_step_ready : forall t k bound l next,
    future_ready t -> answer_contract t bound -> continuation_wf bound k ->
    step (Product t k) l next ->
    match next with Stop => True | Running u => tree_ready u end.
Proof.
  intros t k bound l next F C K S. inversion S; subst; simpl; auto.
  - eapply contract_resume_wf; eauto.
  - apply F. eapply Reaches_step; [eassumption|constructor].
  - split.
    + eapply contract_resume_wf; eauto.
    + apply F. eapply Reaches_step; [eassumption|constructor].
Qed.
