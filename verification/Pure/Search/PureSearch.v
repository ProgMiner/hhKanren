From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Streams Unification.Unification
  Unification.UnificationSoundness.

(** * LTS чистого поиска

    Оставим пока модели в стороне и опишем, как решается запрос: переходы
    преобразуют дерево поиска и помечаются внутренним тактом или ответом.
    Для продолжения поиска понадобятся также инварианты его состояний. Уровень
    здесь ограничивает синтаксическую область видимости, а не домен мира.
    [EVar] обозначает eigen-переменную, [LVar] — логическую переменную,
    [BVar] — связанную переменную. Синтаксис целей и программных формул
    сохраняет [BVar]; после раскрытия окружения термы для унификации и
    целевой аргумент обратного вывода являются runtime-термами.
    Далее [PureSearchInvariants] устанавливает сохранение корректности,
    [PureSearchProgress] строит исполнение, а [PureSearchSoundness] объясняет
    смысл уже полученных ответов. *)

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
    логических переменных и eigen-переменных; корректность состояний доказывается
    отдельно для начальных конфигураций и их преемников. *)
(** Правила цели: истина и успешное равенство выдают ответ; ложь и конечная
    неудача унификации останавливают ветвь. Конъюнкция создаёт произведение,
    дизъюнкция — сумму. Существование выделяет логическую переменную,
    всеобщность — eigen-переменную нового уровня, импликация добавляет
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
      (Running (Leaf ({| closure_binders := _; closure_clause := clause;
                        closure_env := env |} :: d) env level g s))
| Step_atom : forall B d (env : environment B) level p t t' s,
    instantiate env t = t' ->
    step (Leaf d env level (GAtom p t) s) Tick
      (Running (Select d d level p t' s))
(** Выбор перебирает список; обратный вывод раскрывает конъюнкцию или
    всеобщность программной формулы и сопоставляет голову с целью. Несовпадающий
    предикат или конечная неудача унификации останавливают ветвь; успешный
    факт выдаёт ответ, успешное правило запускает его тело. *)
| Step_select_nil : forall d level p t s,
    step (Select d [] level p t s) Tick Stop
| Step_select_cons : forall B d clause (env : environment B) rest level p t s,
    step (Select d ({| closure_binders := _; closure_clause := clause;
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
