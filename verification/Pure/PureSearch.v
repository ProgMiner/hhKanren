From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Streams Unification.Unification
  Unification.UnificationSoundness.

(** * LTS чистого поиска

    Оставим пока модели в стороне и опишем, как решается запрос: переходы
    преобразуют дерево поиска и помечаются внутренним тактом или ответом.
    Для продолжения поиска понадобятся также инварианты его состояний. Уровень
    здесь ограничивает синтаксическую область видимости, а не домен мира.
    Прогресс и построение потока рассматриваются в [PureSearchProgress],
    связь ответов с семантикой — в [PureSoundness]. *)

(** Программную формулу можно сохранить и применить позже, уже в другом
    месте поиска. Поэтому замыкание хранит не только формулу, но и тип её
    связанных имён вместе с их лексическим окружением. *)
Record closure := {
  (** Тип связанных имён замыкания. *)
  closure_binders : Type;
  (** Сохранённая программная формула. *)
  closure_program : clause closure_binders;
  (** Лексические значения её связанных имён. *)
  closure_env : environment closure_binders
}.
(** Контекст поиска — список доступных программных замыканий. *)
Definition context := list closure.

(** Новое связанное имя [None] отображается в данный runtime-терм,
    а прежние имена [Some y] разрешаются в старом окружении. *)
Definition extend_environment {B} (t : runtime_term) (env : environment B)
    : environment (option B) :=
  fun x => match x with None => t | Some y => env y end.

(** Для последовательной конъюнкции надо помнить, что делать с каждым
    ответом первой цели. Продолжение сохраняет контекст, окружение, уровень
    и оставшуюся цель, а подстановку и счётчик берёт из ответа левой ветви.
    В частности, после всеобщей цели восстанавливается уровень вызывающей стороны. *)
Record continuation := {
  (** Контекст вызывающей стороны. *)
  cont_context : context;
  (** Тип связанных имён продолжения. *)
  cont_binders : Type;
  (** Сохранённое лексическое окружение. *)
  cont_env : environment cont_binders;
  (** Уровень вызывающей стороны. *)
  cont_level : nat;
  (** Цель, решаемая после ответа левой ветви. *)
  cont_goal : goal cont_binders
}.

(** [Leaf] решает цель; [Select] перебирает замыкания, сохраняя полный
    контекст и оставшийся список; [Backchain] разбирает выбранную программную
    формулу, которая может быть не только правилом, но и фактом или конъюнкцией.
    [Sum] чередует альтернативы, [Product] передаёт ответы левой ветви
    продолжению. *)
Inductive search_tree : Type :=
| Leaf : forall {B}, context -> environment B -> nat -> goal B -> state ->
    search_tree
| Select : context -> context -> nat -> nat -> runtime_term -> state ->
    search_tree
| Backchain : forall {B}, context -> environment B -> nat ->
    clause B -> nat -> runtime_term -> state -> search_tree
| Sum : search_tree -> search_tree -> search_tree
| Product : search_tree -> continuation -> search_tree.

(** Конфигурация либо остановлена, либо содержит активное дерево поиска. *)
Inductive configuration : Type :=
(** Остановленное исполнение. *)
| Stop : configuration
(** Исполнение активного дерева. *)
| Running : search_tree -> configuration.

(** Шаг выдаёт внутренний такт или ответ с полученным состоянием. *)
Inductive label : Type :=
(** Внутренний шаг без ответа. *)
| Tick : label
(** Ответ с полученным состоянием. *)
| Answer : state -> label.

(** Продолжение возобновляется как лист с сохранённым лексическим окружением
    и состоянием, полученным от левой ветви. *)
Definition resume (k : continuation) (s : state) : search_tree :=
  Leaf (cont_context k) (cont_env k) (cont_level k) (cont_goal k) s.

(** Отношение одного конечного шага задаёт правила поиска и планирования.
    [unify] — существующее реляционное отношение унификации: отсутствие
    вывода не означает результат [None]. Общий счётчик выделяет идентификаторы
    логических переменных и эйгенпеременных; корректность состояний доказывается
    отдельно для начальных конфигураций и их преемников. *)
(** Правила цели: истина и успешное равенство выдают ответ; ложь и конечная
    неудача унификации останавливают ветвь. Конъюнкция создаёт произведение,
    дизъюнкция — сумму. Существование выделяет логическую переменную,
    всеобщность — эйгенпеременную нового уровня, импликация добавляет
    замыкание, атом начинает выбор правила. *)
Inductive step : search_tree -> label -> configuration -> Prop :=
| Step_true : forall B d (env : environment B) level s,
    step (Leaf d env level GTrue s) (Answer s) Stop
| Step_false : forall B d (env : environment B) level s,
    step (Leaf d env level GFalse s) Tick Stop
| Step_eq_success : forall B d (env : environment B) level a b a' b' s s',
    instantiate env a = a' -> instantiate env b = b' ->
    unify [(a', b')] s (Some s') ->
    step (Leaf d env level (GEq a b) s) (Answer s') Stop
| Step_eq_failure : forall B d (env : environment B) level a b a' b' s,
    instantiate env a = a' -> instantiate env b = b' ->
    unify [(a', b')] s None ->
    step (Leaf d env level (GEq a b) s) Tick Stop
| Step_or : forall B d (env : environment B) level a b s,
    step (Leaf d env level (GOr a b) s) Tick
      (Running (Sum (Leaf d env level a s) (Leaf d env level b s)))
| Step_and : forall B d (env : environment B) level a b s,
    step (Leaf d env level (GAnd a b) s) Tick
      (Running (Product (Leaf d env level a s)
        {| cont_context := d; cont_binders := _; cont_env := env; cont_level := level;
           cont_goal := b |}))
| Step_exists : forall B d (env : environment B) level g s,
    step (Leaf d env level (GExists g) s) Tick
      (Running (Leaf d (extend_environment (fst (fresh level s)) env) level g
                     (snd (fresh level s))))
| Step_forall : forall B d (env : environment B) level g s,
    step (Leaf d env level (GForall g) s) Tick
      (Running (Leaf d (extend_environment (EVar (next_id s, S level)) env) (S level) g
        {| store := store s; next_id := S (next_id s) |}))
| Step_implies : forall B d (env : environment B) level clause g s,
    step (Leaf d env level (GImplies clause g) s) Tick
      (Running (Leaf ({| closure_binders := _; closure_program := clause;
                        closure_env := env |} :: d) env level g s))
| Step_atom : forall B d (env : environment B) level p t t' s,
    instantiate env t = t' ->
    step (Leaf d env level (GAtom p t) s) Tick
      (Running (Select d d level p t' s))
(** Выбор перебирает список; обратный вывод раскрывает конъюнкцию или
    всеобщность программы и сопоставляет голову с целью. Несовпадающий
    предикат или конечная неудача унификации останавливают ветвь; успешный
    факт выдаёт ответ, успешное правило запускает его тело. *)
| Step_select_nil : forall d level p t s,
    step (Select d [] level p t s) Tick Stop
| Step_select_cons : forall B d clause (env : environment B) rest level p t s,
    step (Select d ({| closure_binders := _; closure_program := clause;
                      closure_env := env |} :: rest) level p t s) Tick
      (Running (Sum (Backchain d env level clause p t s)
                    (Select d rest level p t s)))
| Step_back_and : forall B d (env : environment B) level a b p t s,
    step (Backchain d env level (DAnd a b) p t s) Tick
      (Running (Sum (Backchain d env level a p t s)
                    (Backchain d env level b p t s)))
| Step_back_forall : forall B d (env : environment B) level clause p t s,
    step (Backchain d env level (DForall clause) p t s) Tick
      (Running (Backchain d (extend_environment (fst (fresh level s)) env) level clause p t
                          (snd (fresh level s))))
| Step_back_atom_other : forall B d (env : environment B) level q head p t s,
    q <> p -> step (Backchain d env level (DAtom q head) p t s) Tick Stop
| Step_back_atom_success : forall B d (env : environment B) level p head h t s s',
    instantiate env head = h -> unify [(h, t)] s (Some s') ->
    step (Backchain d env level (DAtom p head) p t s) (Answer s') Stop
| Step_back_atom_failure : forall B d (env : environment B) level p head h t s,
    instantiate env head = h -> unify [(h, t)] s None ->
    step (Backchain d env level (DAtom p head) p t s) Tick Stop
| Step_back_implies_other : forall B d (env : environment B) level body q head p t s,
    q <> p ->
    step (Backchain d env level (DImplies body q head) p t s) Tick Stop
| Step_back_implies_success : forall B d (env : environment B) level body p head h t s s',
    instantiate env head = h -> unify [(h, t)] s (Some s') ->
    step (Backchain d env level (DImplies body p head) p t s) Tick
      (Running (Leaf d env level body s'))
| Step_back_implies_failure : forall B d (env : environment B) level body p head h t s,
    instantiate env head = h -> unify [(h, t)] s None ->
    step (Backchain d env level (DImplies body p head) p t s) Tick Stop
(** Сумма передаёт метку левой ветви и при продолжении меняет порядок ветвей.
    Произведение скрывает её ответы как [Tick], запуская продолжение и,
    если левая ветвь жива, сохраняя её для дальнейшего поиска. *)
| Step_sum_stop : forall left right l,
    step left l Stop -> step (Sum left right) l (Running right)
| Step_sum_more : forall left right left' l,
    step left l (Running left') ->
    step (Sum left right) l (Running (Sum right left'))
| Step_product_tick_stop : forall left k,
    step left Tick Stop -> step (Product left k) Tick Stop
| Step_product_answer_stop : forall left k s,
    step left (Answer s) Stop ->
    step (Product left k) Tick (Running (resume k s))
| Step_product_tick_more : forall left left' k,
    step left Tick (Running left') ->
    step (Product left k) Tick (Running (Product left' k))
| Step_product_answer_more : forall left left' k s,
    step left (Answer s) (Running left') ->
    step (Product left k) Tick
      (Running (Sum (resume k s) (Product left' k))).

(** Из отдельных переходов складывается наблюдаемое исполнение. Коиндуктивное
    отношение связывает конфигурацию с конечным или бесконечным
    потоком меток: каждый элемент потока обоснован шагом поиска. *)
CoInductive executes : configuration -> @stream label -> Prop :=
(** Остановленная конфигурация порождает пустой поток. *)
| Executes_stop : executes Stop Nil
(** Метка шага предваряет исполнение его конфигурации-преемника. *)
| Executes_step : forall tree l next rest,
    step tree l next -> executes next rest ->
    executes (Running tree) (Cons l rest).

(** Если обе ветви могут сделать шаг, после шага живой левой ветви следующая
    очередь принадлежит правой, независимо от метки. Доказательство разбирает,
    останавливается ли правая ветвь; существование ответа не предполагается. *)
Lemma sum_two_turns : forall left left' right l r next,
    step left l (Running left') -> step right r next ->
    step (Sum left right) l (Running (Sum right left')) /\
    exists out, step (Sum right left') r out.
Proof.
  intros left left' right l r next L R; split.
  - now apply Step_sum_more.
  - destruct next as [|right'].
    + exists (Running left'); now apply Step_sum_stop.
    + exists (Running (Sum left' right')); now apply Step_sum_more.
Qed.

(** Нефинальный ответ левой ветви запускает продолжение параллельно остатку
    поиска. Утверждение непосредственно следует из конструктора шага. *)
Lemma product_spawns : forall left left' k s,
    step left (Answer s) (Running left') ->
    step (Product left k) Tick
      (Running (Sum (resume k s) (Product left' k))).
Proof. intros; now apply Step_product_answer_more. Qed.

(** Свободные переменные терма имеют идентификаторы ниже счётчика и уровни не
    выше текущего. Связанные имена типизированы, их образы проверяются отдельно. *)
Fixpoint formula_term_wf {B} (bound level : nat) (t : term B) : Prop :=
  match t with
  | LVar x | EVar x => fst x < bound /\ snd x <= level
  | BVar _ => True
  | Cst _ => True
  | Con a b => formula_term_wf bound level a /\
               formula_term_wf bound level b
  end.

(** Взаимная корректность цели и программы требует корректности всех их
    термов при указанной границе идентификаторов и уровне. *)
Fixpoint goal_wf {B} (bound level : nat) (g : goal B) : Prop :=
  match g with
  | GAtom _ t => formula_term_wf bound level t
  | GEq a b => formula_term_wf bound level a /\
               formula_term_wf bound level b
  | GTrue | GFalse => True
  | GAnd a b | GOr a b => goal_wf bound level a /\
                           goal_wf bound level b
  | GExists g | GForall g => goal_wf bound level g
  | GImplies d g => program_wf bound level d /\
                    goal_wf bound level g
  end
(** Для программных формул проверяются головы, тела и вложенные формулы. *)
with program_wf {B} (bound level : nat) (d : clause B) : Prop :=
  match d with
  | DAtom _ t => formula_term_wf bound level t
  | DImplies g _ t => goal_wf bound level g /\
                      formula_term_wf bound level t
  | DForall d => program_wf bound level d
  | DAnd a b => program_wf bound level a /\
                program_wf bound level b
  end.

(** Runtime-терм корректен, если его идентификаторы ниже границы, а все
    переменные находятся в допустимой области видимости уровня. *)
Definition runtime_wf bound level t :=
  ids_below bound t /\ scoped_term level t.
(** Каждый образ связанного имени в окружении является корректным термом. *)
Definition environment_wf {B} bound level (env : environment B) :=
  forall x, runtime_wf bound level (env x).
(** Замыкание корректно, когда корректны его окружение и программа. *)
Definition closure_wf bound level (c : closure) :=
  environment_wf bound level (closure_env c) /\
  program_wf bound level (closure_program c).
(** Контекст корректен, когда корректно каждое его замыкание. *)
Definition context_wf bound level (d : context) :=
  Forall (closure_wf bound level) d.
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
(** Для обратного вывода дополнительно проверяются выбранная программа и
    runtime-терм целевого атома. *)
Definition backchain_wf {B} d (env : environment B) level
    (clause : clause B) target s :=
  state_wf s /\ context_wf (next_id s) level d /\
  environment_wf (next_id s) level env /\
  program_wf (next_id s) level clause /\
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

(** Увеличение границы и уровня сохраняет корректность терма. Индукция по
    терму использует транзитивность неравенств для переменных. *)
Lemma formula_term_wf_mono : forall B (t : term B) n m k l,
    n <= m -> k <= l -> formula_term_wf n k t ->
    formula_term_wf m l t.
Proof.
  intros B t; induction t; simpl; intros; try tauto; try lia.
  destruct H1; split; eauto.
Qed.

(** Корректность целей и программ также монотонна по границе и уровню.
    Взаимная индукция сводит термы к предыдущей лемме. *)
Lemma formulas_wf_mono :
  (forall B (g : goal B) n m k l, n <= m -> k <= l ->
    goal_wf n k g -> goal_wf m l g) /\
  (forall B (d : clause B) n m k l, n <= m -> k <= l ->
    program_wf n k d -> program_wf m l d).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using formula_term_wf_mono.
Qed.

(** Корректный runtime-терм остаётся корректным при увеличении обеих границ;
    отдельно применяются монотонность идентификаторов и области видимости. *)
Lemma runtime_wf_mono : forall t n m k l,
    n <= m -> k <= l -> runtime_wf n k t -> runtime_wf m l t.
Proof.
  intros t n m k l N L [B S]; split.
  - eapply ids_below_mono; eauto.
  - eapply scoped_term_mono; eauto.
Qed.

(** Увеличение границы и уровня сохраняет корректность контекста. Для каждого
    замыкания применяем монотонность термов окружения и программы. *)
Lemma context_wf_mono : forall d n m k l,
    n <= m -> k <= l -> context_wf n k d -> context_wf m l d.
Proof.
  intros d n m k l N L D. unfold context_wf in *.
  eapply Forall_impl; [|exact D]. intros [B p env] [E P]; simpl in *.
  split.
  - intros x. eapply runtime_wf_mono; eauto.
  - eapply (proj2 formulas_wf_mono); eauto.
Qed.

(** Инстанцирование корректного терма в корректном окружении даёт корректный
    runtime-терм. Индукция использует окружение для связанных переменных. *)
Lemma instantiate_wf : forall {B} (t : term B) env n level u,
    formula_term_wf n level t ->
    environment_wf n level env -> instantiate env t = u ->
    runtime_wf n level u.
Proof.
  intros B t; induction t as [x|x|i|c|a IHa b IHb];
    intros env n level u W E I; simpl in *.
  - inversion I; subst; destruct W; split; simpl; auto.
    intros j [<-|[]]; auto.
  - inversion I; subst; destruct W; split; simpl; auto.
    intros j [<-|[]]; auto.
  - subst u; apply E.
  - inversion I; subst; split; simpl; auto. intros j J; contradiction.
  - destruct W as [A Wb].
    subst u; destruct (IHa _ _ _ _ A E eq_refl) as [AA AS].
    destruct (IHb _ _ _ _ Wb E eq_refl) as [BA BS].
    split; [apply ids_below_pair; auto|simpl; auto].
Qed.

(** Инстанцирование всегда имеет результат; указанная корректность терма
    для этого не нужна, свидетель — само значение функции. *)
Lemma instantiate_exists : forall {B} (t : term B) (env : environment B) n level,
    formula_term_wf n level t -> exists u, instantiate env t = u.
Proof. intros; eexists; reflexivity. Qed.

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

(** Добавление свежей логической переменной либо эйгенпеременной нового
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
    leaf_wf ({| closure_binders := B; closure_program := clause;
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

(** Шаг всеобщности сохраняет корректность при новой эйгенпеременной,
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
    select_wf d ({| closure_binders := B; closure_program := clause;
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

(** При обратном выводе всеобщего правила свежая логическая переменная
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
