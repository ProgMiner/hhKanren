From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.Search.RuleSearch
  Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RI := RuleSearchInvariants.

(** * Синтаксические свидетельства конечных ответов Rule-поиска

    Этот файл задаёт конечную часть синтаксического маршрута:
    разложение ответов Rule-LTS без доказательства свойств расширенного
    языка через модели Крипке. Это вход в доказательство замены производной
    законом: разложение должно сначала предъявить фактический ответ запроса
    и продолжение, возобновлённое именно на нём. Здесь нет ни утверждений
    о семантике [GRule], ни доказательства свойств производной формулы
    [RulePreparationDerive.derive_ctx]: рассматривается только форма фактической трассы
    [RS.step] и место, в котором она выдаёт метку [RAnswer].

    Мотивация. Чтобы индуктивно перенести ответ Rule-дерева в ответ чистого
    дерева, недостаточно знать, что «где-то есть ответ»: нужно разложить
    ответ на конечную цепочку шагов и указать, какая часть составного узла
    (левая ветвь суммы, продолжение произведения, производная ветвь правила)
    его выдала, с каким состоянием хранилища и с какой наблюдаемой меткой.
    Поэтому вводится индуктивное отношение [emits], копирующее шаги трассы,
    и «фазовое» отношение [answer_chain], у которого для каждой составной
    конструкции есть конструкторы для её продолжающих шагов; непосредственный
    ответ любого узла охватывается общим конструктором. Доказывается их
    точная эквивалентность ([emits_iff_chain]). Это и есть композиционный
    интерфейс: любое [answer_chain] строится снизу вверх из фактических шагов,
    и любое [emits] раскладывается в такое свидетельство. Непосредственный
    ответ остаётся общим базовым случаем, а не обязательно ответом листа.

    Ответ суммы безусловно приписывается одной из её ветвей. Обратное
    направление, от ответа ветви к ответу суммы, требует условий готовности:
    сумма строго чередует ветви ([RS.Step_sum_more] переставляет их), поэтому
    застрявшая соседняя ветвь может блокировать продвижение. Эти результаты
    разобраны в [Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition],
    а конкретные контрпримеры приведены в тестах. Здесь фиксируется
    часть: фактическая трасса раскладывается, а собранная из фактических
    шагов цепочка снова даёт фактический ответ.

    Ни аксиомы, ни функциональная экстенсиональность, ни [Eqdep], ни
    [proof_irrelevance] не используются. *)

(** ** Метки без ответа и индуктивное отношение выдачи ответа

    [silent] означает лишь, что метка не является ответом; это включает
    также метки тупика и отказа подготовки. Следовательно, неответная метка
    не обязательно является внутренним тактом [RTick]. Проверка используется
    в правилах произведения, собственная метка которого всегда равна [RTick]. *)

Definition silent (l : RS.label) : Prop :=
  match l with
  | RS.RAnswer _ => False
  | _ => True
  end.

(** Метка не является ответом тогда и только тогда, когда она не имеет вида
    [RAnswer]. Это удобно при разборе правил с проверкой [silent]. *)
Lemma silent_iff_answer : forall l, silent l <-> (forall s, l <> RS.RAnswer s).
Proof.
  intros [| |s|]; unfold silent; simpl; split; intros H.
  - intros s0 E. discriminate E.
  - exact I.
  - intros s0 E. discriminate E.
  - exact I.
  - destruct H.
  - exact (H s eq_refl).
  - intros s0 E. discriminate E.
  - exact I.
Qed.

(** [emits t out] означает: в трассе, начинающейся с [t], на некотором
    конечном шаге выдаётся метка [RAnswer out] (с состоянием [out]).
    Конструктор [Emits_answer] требует отвечающий шаг с произвольной
    конфигурацией после шага, а [Emits_step] — предшествующий шаг с
    произвольной меткой и продолжающейся конфигурацией [RRunning u], за
    которым [u] выдаёт тот же [out]. Предшествующая метка может сама быть
    ответом, совпадающим с [out] или отличным от него. Отношение эквивалентно
    существованию
    достижимого узла с отвечающим шагом ([emits_iff_reaches]); останавливаться
    после ответа не требуется. *)
Inductive emits : RS.search_tree -> state -> Prop :=
(** Ответ выдаётся текущим шагом. *)
| Emits_answer : forall t out next,
    RS.step t (RS.RAnswer out) next -> emits t out
(** Продолжающий шаг с произвольной меткой, в том числе другим ответом,
    предшествует выдаче рассматриваемого ответа дальше по трассе. *)
| Emits_step : forall t lab u out,
    RS.step t lab (RS.RRunning u) -> emits u out -> emits t out.

(** Существование шага: дерево не застряло. Это самое слабое условие
    продвижения и именно оно оказывается достаточным для чередования
    суммы (см. второй файл маршрута). *)
Definition steps_once (t : RS.search_tree) : Prop :=
  exists lab next, RS.step t lab next.

(** ** Ответ как достижимый выдающий шаг

    Прямая характеризация [emits]: ответ есть тогда и только тогда, когда
    от дерева достижим узел, чей шаг помечен этим ответом. Обе стороны
    доказываются индукцией по соответствующему отношению и не требуют ни
    готовности, ни завершения трассы. *)

Lemma emits_reaches : forall t out, emits t out ->
  exists u next, RS.tree_reaches t u /\ RS.step u (RS.RAnswer out) next.
Proof.
  intros t out E. induction E as [t out next Stp|t lab u out Stp E IH].
  - exists t, next; split; [apply RS.Reaches_refl|exact Stp].
  - destruct IH as [v [nx [R St]]].
    exists v, nx; split; [|exact St].
    eapply RS.Reaches_step; eauto.
Qed.

(** Обратное направление: достижимый узел с отвечающим шагом даёт ответ
    всего дерева. *)
Lemma reaches_emits : forall t u out next,
  RS.tree_reaches t u -> RS.step u (RS.RAnswer out) next -> emits t out.
Proof.
  intros t u out next R Stp. revert out next Stp.
  induction R as [t|t lab u v Stp R IH]; intros out next St.
  - eapply Emits_answer; exact St.
  - eapply Emits_step; [exact Stp|]. eapply IH; exact St.
Qed.

(** Точная эквивалентность двух формулировок ответа. *)
Theorem emits_iff_reaches : forall t out,
  emits t out <->
  (exists u next, RS.tree_reaches t u /\ RS.step u (RS.RAnswer out) next).
Proof.
  intros t out; split.
  - apply emits_reaches.
  - intros [u [next [R St]]]. eapply reaches_emits; eauto.
Qed.

(** Всякий ответ предполагает хотя бы один шаг: дерево не застряло. *)
Lemma emits_steps_once : forall t out, emits t out -> steps_once t.
Proof.
  intros t out E. destruct E as [t out0 next Stp|t lab u out0 Stp E].
  - exact (ex_intro _ (RS.RAnswer out0) (ex_intro _ next Stp)).
  - exact (ex_intro _ lab (ex_intro _ (RS.RRunning u) Stp)).
Qed.

(** ** Строение составных шагов

    Правила [RS.step] для сумм и произведений перечисляют все свои
    возможности явно. Эти обращения нужны, чтобы утверждать: единственный
    способ выдать ответ из суммы — шаг её левой (передней) ветви, а
    собственные метки произведений всегда внутренние. *)

(** Шаг суммы повторяет метку шага передней ветви. Если та продолжается,
    ветви меняются местами; если останавливается, преемником становится
    задняя ветвь. Оба случая допускают и отвечающую, и неответную метку. *)
Lemma step_sum_inv : forall l r lab next,
  RS.step (RS.RSum l r) lab next ->
  (exists l', RS.step l lab (RS.RRunning l') /\
      next = RS.RRunning (RS.RSum r l')) \/
  (RS.step l lab RS.RStop /\ next = RS.RRunning r).
Proof.
  intros l r lab next H. inversion H; subst.
  - right. split; [assumption|reflexivity].
  - left. eexists. split; [eassumption|reflexivity].
Qed.

(** Шаг обычного произведения всегда помечен [RTick]. Неответный шаг левой
    ветви приводит к остановке или сохраняет произведение с её остатком.
    При ответе [s] запускается [resume k s]; если левая ветвь продолжается,
    это продолжение ставится перед произведением с её остатком в сумму.
    Ответ левой ветви при этом не выдаётся как метка произведения. *)
Lemma step_product_inv : forall left k lab next,
  RS.step (RS.RProduct left k) lab next ->
  lab = RS.RTick /\
  ((exists l, silent l /\ RS.step left l RS.RStop /\ next = RS.RStop) \/
   (exists l left', silent l /\ RS.step left l (RS.RRunning left') /\
      next = RS.RRunning (RS.RProduct left' k)) \/
   (exists s, RS.step left (RS.RAnswer s) RS.RStop /\
      next = RS.RRunning (RS.resume k s)) \/
   (exists s left', RS.step left (RS.RAnswer s) (RS.RRunning left') /\
      next = RS.RRunning
        (RS.RSum (RS.resume k s) (RS.RProduct left' k)))).
Proof.
  intros left k lab next H. inversion H; subst.
  - split; [reflexivity|]. left.
    eexists. split; [eassumption|]. split; [eassumption|reflexivity].
  - split; [reflexivity|]. right; left.
    eexists. eexists. split; [eassumption|]. split; [eassumption|reflexivity].
  - split; [reflexivity|]. right; right; left.
    eexists. split; [eassumption|reflexivity].
  - split; [reflexivity|]. right; right; right.
    eexists. eexists. split; [eassumption|reflexivity].
Qed.

(** Следствие: собственный шаг произведения не бывает ответом. *)
Corollary product_step_not_answer : forall left k s next,
  ~ RS.step (RS.RProduct left k) (RS.RAnswer s) next.
Proof.
  intros left k s next H.
  destruct (step_product_inv left k (RS.RAnswer s) next H) as [E _].
  discriminate E.
Qed.

(** Шаг произведения правила имеет те же четыре планировочные возможности
    и метку [RTick]. В обоих случаях ответа левой ветви для запуска
    [resume_rule k s S] требуется свидетельство [S] нормализуемости именно
    хранилища [store s] ответа запроса. При продолжающейся левой ветви
    возобновлённое продолжение образует сумму с произведением её остатка. *)
Lemma step_rule_product_inv : forall left k lab next,
  RS.step (RS.RRuleProduct left k) lab next ->
  lab = RS.RTick /\
  ((exists l, silent l /\ RS.step left l RS.RStop /\ next = RS.RStop) \/
   (exists l left', silent l /\ RS.step left l (RS.RRunning left') /\
      next = RS.RRunning (RS.RRuleProduct left' k)) \/
   (exists s (S : store_normalizes (store s)),
      RS.step left (RS.RAnswer s) RS.RStop /\
      next = RS.RRunning (RS.resume_rule k s S)) \/
   (exists s (S : store_normalizes (store s)) left',
      RS.step left (RS.RAnswer s) (RS.RRunning left') /\
      next = RS.RRunning
        (RS.RSum (RS.resume_rule k s S) (RS.RRuleProduct left' k)))).
Proof.
  intros left k lab next H. inversion H; subst.
  - split; [reflexivity|]. left.
    eexists. split; [eassumption|]. split; [eassumption|reflexivity].
  - split; [reflexivity|]. right; left.
    eexists. eexists. split; [eassumption|]. split; [eassumption|reflexivity].
  - split; [reflexivity|]. right; right; left.
    eexists. eexists. split; [eassumption|reflexivity].
  - split; [reflexivity|]. right; right; right.
    eexists. eexists. eexists. split; [eassumption|reflexivity].
Qed.

(** Следствие: собственный шаг произведения правила не бывает ответом. *)
Corollary rule_product_step_not_answer : forall left k s next,
  ~ RS.step (RS.RRuleProduct left k) (RS.RAnswer s) next.
Proof.
  intros left k s next H.
  destruct (step_rule_product_inv left k (RS.RAnswer s) next H) as [E _].
  discriminate E.
Qed.

(** ** Фазовое свидетельство ответа

    [answer_chain t out] — «ответ [out] получается из [t] конечной цепочкой
    шагов». В отличие от [emits], у каждой составной конструкции здесь есть
    собственные конструкторы, повторяющие правила [RS.step]:

    - [Chain_answer] — ответ выдаётся текущим шагом (любой узел);
    - [Chain_leaf], [Chain_select], [Chain_backchain], [Chain_prepare] —
      продолжающий шаг соответствующего узла, после которого ответ приходит из
      преемника;
    - [Chain_sum_swap], [Chain_sum_answer_more] — передняя ветвь суммы
      продолжается с неответной меткой или с ответом соответственно, ветви
      меняются местами, и искомый ответ приходит из [RSum r l'];
      [Chain_sum_stop] допускает любую метку остановки передней ветви,
      в том числе ответ, и требует цепочку из задней;
    - [Chain_product_tick], [Chain_product_answer_stop],
      [Chain_product_answer_more] — произведение либо скрывает неответный
      продолжающий шаг левой ветви, либо на её ответе возобновляет
      продолжение с состоянием ответа или запускает сумму
      «продолжение + остаток»;
    - [Chain_rule_tick], [Chain_rule_answer_stop],
      [Chain_rule_answer_more] — то же для произведения правила; продолжение
      [resume_rule] несёт сертификат нормализуемости хранилища ответа и
      производную программную формулу в лексическом контексте.

    Каждый конструктор содержит фактический шаг [RS.step] самого узла
    либо его соответствующей компоненты. Поэтому сборка цепочки снизу вверх
    даёт исполнение, а не обещание ответа. Неответная остановка левой ветви
    произведения в цепочку не входит: после неё продолжать исполнение
    невозможно. *)
Inductive answer_chain : RS.search_tree -> state -> Prop :=
(** Ответ выдаётся этим шагом; конструктор годится для любого узла. *)
| Chain_answer : forall t out next,
    RS.step t (RS.RAnswer out) next -> answer_chain t out
(** Продолжающий шаг листа: искомый ответ приходит из преемника.
    Отдельного ограничения на метку в конструкторе нет. *)
| Chain_leaf : forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s lab u out,
    RS.step (RS.RLeaf ctx env level g s) lab (RS.RRunning u) ->
    answer_chain u out -> answer_chain (RS.RLeaf ctx env level g s) out
(** Продолжающий шаг выбора программной формулы: искомый ответ приходит
    из преемника; метка шага не ограничена отдельно. *)
| Chain_select : forall ctx rem level p target s lab u out,
    RS.step (RS.RSelect ctx rem level p target s) lab (RS.RRunning u) ->
    answer_chain u out -> answer_chain (RS.RSelect ctx rem level p target s) out
(** Продолжающий шаг обратного вывода: искомый ответ приходит из
    преемника; метка шага не ограничена отдельно. *)
| Chain_backchain : forall B ctx (env : environment B) level
    (d : RF.clause B) p target s lab u out,
    RS.step (RS.RBackchain ctx env level d p target s) lab (RS.RRunning u) ->
    answer_chain u out ->
    answer_chain (RS.RBackchain ctx env level d p target s) out
(** Шаг узла подготовки с продолжающимся преемником; ответ приходит из
    этого преемника. Метка отдельно не ограничена; формулировка хранит
    фактический шаг, а не отдельную гипотезу об успешности подготовки. *)
| Chain_prepare : forall B ctx (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) s lab u out,
    RS.step (RS.RPrepare ctx env level q n a d k s) lab (RS.RRunning u) ->
    answer_chain u out ->
    answer_chain (RS.RPrepare ctx env level q n a d k s) out
(** Передняя ветвь суммы делает неответный продолжающий шаг; искомый ответ
    приходит из суммы с переставленными ветвями. *)
| Chain_sum_swap : forall l r l' lab out,
    silent lab -> RS.step l lab (RS.RRunning l') ->
    answer_chain (RS.RSum r l') out -> answer_chain (RS.RSum l r) out
(** Передняя ветвь суммы выдаёт ответ сама, но продолжается: этот ответ
    наблюдается, а запрошенный ответ [out] приходит позже из нового узла. *)
| Chain_sum_answer_more : forall l r l' s out,
    RS.step l (RS.RAnswer s) (RS.RRunning l') ->
    answer_chain (RS.RSum r l') out -> answer_chain (RS.RSum l r) out
(** Передняя ветвь суммы останавливается с произвольной меткой, возможно
    отвечающей; искомый ответ приходит из задней ветви. *)
| Chain_sum_stop : forall l r lab out,
    RS.step l lab RS.RStop ->
    answer_chain r out -> answer_chain (RS.RSum l r) out
(** Левая ветвь произведения делает неответный продолжающий шаг;
    произведение выдаёт [RTick], а искомая цепочка начинается с произведения
    её остатка и прежнего продолжения. *)
| Chain_product_tick : forall left k left' lab out,
    silent lab -> RS.step left lab (RS.RRunning left') ->
    answer_chain (RS.RProduct left' k) out ->
    answer_chain (RS.RProduct left k) out
(** Левая ветвь отвечает последним шагом: произведение возобновляет
    продолжение с состоянием ответа. *)
| Chain_product_answer_stop : forall left k s out,
    RS.step left (RS.RAnswer s) RS.RStop ->
    answer_chain (RS.resume k s) out ->
    answer_chain (RS.RProduct left k) out
(** Левая ветвь отвечает и продолжается: произведение запускает сумму
    «продолжение на этом ответе + остаток левой ветви». *)
| Chain_product_answer_more : forall left k left' s out,
    RS.step left (RS.RAnswer s) (RS.RRunning left') ->
    answer_chain (RS.RSum (RS.resume k s) (RS.RProduct left' k)) out ->
    answer_chain (RS.RProduct left k) out
(** Неответный продолжающий шаг левой ветви произведения правила; искомый
    ответ приходит из произведения с её остатком. *)
| Chain_rule_tick : forall left k left' lab out,
    silent lab -> RS.step left lab (RS.RRunning left') ->
    answer_chain (RS.RRuleProduct left' k) out ->
    answer_chain (RS.RRuleProduct left k) out
(** Ответ запроса последним шагом: продолжение получает производную формулу,
    построенную из актуального состояния ответа, и сертификат
    нормализуемости [S] его хранилища. Искомый ответ приходит из этого
    продолжения. *)
| Chain_rule_answer_stop : forall left k s
    (S : store_normalizes (store s)) out,
    RS.step left (RS.RAnswer s) RS.RStop ->
    answer_chain (RS.resume_rule k s S) out ->
    answer_chain (RS.RRuleProduct left k) out
(** Ответ запроса с продолжением: требуется сертификат нормализуемости
    хранилища этого ответа; искомый ответ приходит из суммы возобновлённого
    продолжения и произведения с остатком запроса. *)
| Chain_rule_answer_more : forall left k left' s
    (S : store_normalizes (store s)) out,
    RS.step left (RS.RAnswer s) (RS.RRunning left') ->
    answer_chain (RS.RSum (RS.resume_rule k s S)
      (RS.RRuleProduct left' k)) out ->
    answer_chain (RS.RRuleProduct left k) out.

(** ** Цепочка даёт фактический ответ

    Базовый конструктор предъявляет шаг с меткой [RAnswer out]. Каждый
    остальной задаёт фактический продолжающий шаг непосредственно или
    через правило составного узла и передаёт управление преемнику. Поэтому
    цепочка задаёт конечное исполнение до выдачи [out], не требуя остановки
    после неё. *)
Theorem chain_sound : forall t out, answer_chain t out -> emits t out.
Proof.
  intros t out C. induction C as
    [t out next Stp|
     B ctx env level g s lab u out Stp U IH|
     ctx rem level p target s lab u out Stp U IH|
     B ctx env level d p target s lab u out Stp U IH|
     B ctx env level q n a d k s lab u out Stp U IH|
     l r l' lab out Hi Stp C IH|
     l r l' s out Stp C IH|
     l r lab out Stp C IH|
     left k left' lab out Hi Stp C IH|
     left k s out Stp C IH|
     left k left' s out Stp C IH|
     left k left' lab out Hi Stp C IH|
     left k s S out Stp C IH|
     left k left' s S out Stp C IH].
  - eapply Emits_answer; exact Stp.
  - eapply Emits_step; [exact Stp|exact IH].
  - eapply Emits_step; [exact Stp|exact IH].
  - eapply Emits_step; [exact Stp|exact IH].
  - eapply Emits_step; [exact Stp|exact IH].
  - eapply Emits_step; [apply RS.Step_sum_more; exact Stp|exact IH].
  - eapply Emits_step; [apply RS.Step_sum_more; exact Stp|exact IH].
  - eapply Emits_step; [apply RS.Step_sum_stop; exact Stp|exact IH].
  - eapply Emits_step.
    + eapply RS.Step_product_nonanswer_more; [exact Hi|exact Stp].
    + exact IH.
  - eapply Emits_step.
    + eapply RS.Step_product_answer_stop; exact Stp.
    + exact IH.
  - eapply Emits_step.
    + eapply RS.Step_product_answer_more; exact Stp.
    + exact IH.
  - eapply Emits_step.
    + eapply RS.Step_rule_product_nonanswer_more; [exact Hi|exact Stp].
    + exact IH.
  - eapply Emits_step.
    + eapply RS.Step_rule_product_answer_stop; exact Stp.
    + exact IH.
  - eapply Emits_step.
    + eapply RS.Step_rule_product_answer_more; exact Stp.
    + exact IH.
Qed.

(** ** Любой ответ раскладывается в цепочку

    Обратная сторона: если в трассе где-то выдаётся ответ, то его можно
    предъявить как [answer_chain], разбирая шаги по форме узла. Для
    составных узлов используется обращение правил ([step_sum_inv],
    [step_product_inv], [step_rule_product_inv]), для листовых — собственные
    конструкторы [Chain_*]. Собственный ответ произведения невозможен
    ([product_step_not_answer], [rule_product_step_not_answer]); в случае
    остановки левой ветви без ответа правило [RS.step] ведёт в
    [RS.RStop], а достижимость [RS.RRunning u] исключает такое равенство
    по конструктору конфигурации. *)
Theorem chain_complete : forall t out, emits t out -> answer_chain t out.
Proof.
  intros t out E. induction E as
    [t out next Stp|t lab u out Stp E IH].
  - eapply Chain_answer; exact Stp.
  - destruct t as [B ctx env level g s|ctx rem level p target s|
      B ctx env level d p target s|
      B ctx env level q n a d k s|lhs rhs|lhs k|lhs k].
    + (* лист *) eapply Chain_leaf; [exact Stp|exact IH].
    + (* выбор *) eapply Chain_select; [exact Stp|exact IH].
    + (* обратный вывод *) eapply Chain_backchain; [exact Stp|exact IH].
    + (* подготовка *) eapply Chain_prepare; [exact Stp|exact IH].
    + (* сумма *)
      destruct (step_sum_inv lhs rhs lab (RS.RRunning u) Stp)
        as [[l' [Sl E']]|[Sl E']].
      * injection E' as Hu; subst u.
        destruct lab as [| |s0|].
        -- (* внутренний шаг передней ветви *)
           eapply Chain_sum_swap; [|exact Sl|exact IH]. unfold silent; exact I.
        -- (* тупик передней ветви *)
           eapply Chain_sum_swap; [|exact Sl|exact IH]. unfold silent; exact I.
        -- (* ответ передней ветви с продолжением *)
           eapply Chain_sum_answer_more; [exact Sl|exact IH].
        -- (* отказ подготовки передней ветви *)
           eapply Chain_sum_swap; [|exact Sl|exact IH]. unfold silent; exact I.
      * injection E' as Hu; subst u.
        eapply Chain_sum_stop; [exact Sl|exact IH].
    + (* произведение *)
      destruct (step_product_inv lhs k lab (RS.RRunning u) Stp)
        as [Tk Cases].
      destruct Cases as
        [[l [Hi [Sl E']]]|
         [[l [l' [Hi [Sl E']]]]|
          [[s [Sl E']]|[s [l' [Sl E']]]]]].
      * discriminate E'.
      * injection E' as Hu; subst u.
        eapply Chain_product_tick; [exact Hi|exact Sl|exact IH].
      * injection E' as Hu; subst u.
        eapply Chain_product_answer_stop; [exact Sl|exact IH].
      * injection E' as Hu; subst u.
        eapply Chain_product_answer_more; [exact Sl|exact IH].
    + (* произведение правила *)
      destruct (step_rule_product_inv lhs k lab (RS.RRunning u) Stp)
        as [Tk Cases].
      destruct Cases as
        [[l [Hi [Sl E']]]|
         [[l [l' [Hi [Sl E']]]]|
          [[s [S [Sl E']]]|[s [S [l' [Sl E']]]]]]].
      * discriminate E'.
      * injection E' as Hu; subst u.
        eapply Chain_rule_tick; [exact Hi|exact Sl|exact IH].
      * injection E' as Hu; subst u.
        eapply Chain_rule_answer_stop; [exact Sl|exact IH].
      * injection E' as Hu; subst u.
        eapply Chain_rule_answer_more; [exact Sl|exact IH].
Qed.

(** Точная эквивалентность: «где-то есть ответ» равносильно наличию
    конечного фазового свидетельства с фактическими шагами. *)
Theorem emits_iff_chain : forall t out, emits t out <-> answer_chain t out.
Proof.
  intros t out; split.
  - apply chain_complete.
  - apply chain_sound.
Qed.

(** ** Обращения цепочки по форме корня

    Эти леммы — «вторая сторона» композиционного интерфейса: из готового
    свидетельства составного узла извлекаются свидетельства его частей
    вместе с фактическими шагами и состояниями. Они доказываются инверсией
    единственного индуктивного определения [answer_chain]. *)

(** Ответ суммы: либо он выдан текущим шагом суммы, повторяющим ответ её
    передней ветви, либо передняя ветвь сделала продолжающий шаг и ответ
    приходит после перестановки ветвей, либо она остановилась и ответ
    приходит из задней ветви. В двух последних случаях метка шага передней
    ветви произвольна, в частности она может сама быть ответом. *)
Lemma chain_sum_inv : forall l r out,
  answer_chain (RS.RSum l r) out ->
  (exists next, RS.step (RS.RSum l r) (RS.RAnswer out) next) \/
  (exists lab l', RS.step l lab (RS.RRunning l') /\
      answer_chain (RS.RSum r l') out) \/
  (exists lab, RS.step l lab RS.RStop /\ answer_chain r out).
Proof.
  intros l r out C. inversion C; subst.
  - (* ответ выдан самим шагом суммы *)
    left. eexists. eassumption.
  - (* передняя ветвь сделала неответный шаг, ветви поменялись *)
    right; left. eexists. eexists. split; eassumption.
  - (* передняя ветвь выдала свой ответ и продолжается *)
    right; left. eexists. eexists. split; eassumption.
  - (* передняя ветвь остановилась *)
    right; right. eexists. split; eassumption.
Qed.

(** Ответ произведения не выдаётся его собственным шагом. Разложение
    допускает неответный продолжающий шаг левой ветви либо её ответ с
    остановкой или продолжением. В первом случае искомая цепочка идёт из
    произведения с остатком, в двух других — из возобновлённого продолжения
    или его суммы с произведением остатка соответственно. *)
Lemma chain_product_inv : forall left k out,
  answer_chain (RS.RProduct left k) out ->
  (exists left' lab, silent lab /\ RS.step left lab (RS.RRunning left') /\
      answer_chain (RS.RProduct left' k) out) \/
  (exists s, RS.step left (RS.RAnswer s) RS.RStop /\
      answer_chain (RS.resume k s) out) \/
  (exists s left', RS.step left (RS.RAnswer s) (RS.RRunning left') /\
      answer_chain (RS.RSum (RS.resume k s) (RS.RProduct left' k)) out).
Proof.
  intros left k out C. inversion C; subst.
  - (* собственный ответ произведения невозможен *)
    exfalso. eapply product_step_not_answer; eassumption.
  - (* неответный шаг левой ветви *)
    left. eexists. eexists. split; [eassumption|]. split; eassumption.
  - (* левая ветвь ответила последним шагом *)
    right; left. eexists. split; eassumption.
  - (* левая ветвь ответила и продолжается *)
    right; right. eexists. eexists. split; eassumption.
Qed.

(** Ответ произведения правила имеет такое же разложение. В обоих случаях
    ответа запроса существует сертификат нормализуемости хранилища именно
    этого ответа; он передаётся в [resume_rule] вместе с состоянием ответа,
    используемым при построении производной программной формулы. *)
Lemma chain_rule_product_inv : forall left k out,
  answer_chain (RS.RRuleProduct left k) out ->
  (exists left' lab, silent lab /\ RS.step left lab (RS.RRunning left') /\
      answer_chain (RS.RRuleProduct left' k) out) \/
  (exists s (S : store_normalizes (store s)),
      RS.step left (RS.RAnswer s) RS.RStop /\
      answer_chain (RS.resume_rule k s S) out) \/
  (exists s (S : store_normalizes (store s)) left',
      RS.step left (RS.RAnswer s) (RS.RRunning left') /\
      answer_chain (RS.RSum (RS.resume_rule k s S)
        (RS.RRuleProduct left' k)) out).
Proof.
  intros left k out C. inversion C; subst.
  - (* собственный ответ произведения правила невозможен *)
    exfalso. eapply rule_product_step_not_answer; eassumption.
  - (* неответный шаг запроса *)
    left. eexists. eexists. split; [eassumption|]. split; eassumption.
  - (* ответ запроса последним шагом: сертификат берётся из шага *)
    right; left. eexists. eexists. split; eassumption.
  - (* ответ запроса с продолжением *)
    right; right. eexists. eexists. eexists. split; eassumption.
Qed.

(** ** Согласованность хранилищ вдоль цепочки

    Ответ составного узла расширяет исходное хранилище ровно в том же
    смысле отношения [lookup_extends]: исходные результаты поиска связей
    сохраняются. Это синтаксическое свойство последовательности хранилищ
    переносится
    на композицию без семантики правила. Предпосылка [tree_store_extends]
    задаёт исходный инвариант для всего дерева. *)

Theorem emits_store_extends : forall (init : StoreImpl.t) t out,
  tree_store_extends init t -> emits t out -> lookup_extends init (store out).
Proof.
  intros init t out Inv E.
  destruct (emits_reaches t out E) as [u [next [R St]]].
  exact (answer_lookup_extends t init u out next Inv R St).
Qed.

(** Следствие для составных узлов: исходное хранилище вкладывается в
    хранилище ответа суммы, произведения и произведения правила. *)
(** Хранилище ответа суммы расширяет исходное. *)
Corollary emits_sum_store_extends : forall init l r out,
  tree_store_extends init (RS.RSum l r) -> emits (RS.RSum l r) out ->
  lookup_extends init (store out).
Proof.
  intros init l r out Inv E. eapply emits_store_extends; eauto.
Qed.

(** Хранилище ответа произведения расширяет исходное. *)
Corollary emits_product_store_extends : forall init left k out,
  tree_store_extends init (RS.RProduct left k) ->
  emits (RS.RProduct left k) out -> lookup_extends init (store out).
Proof.
  intros init left k out Inv E. eapply emits_store_extends; eauto.
Qed.

(** Хранилище ответа произведения правила расширяет исходное. *)
Corollary emits_rule_product_store_extends : forall init left k out,
  tree_store_extends init (RS.RRuleProduct left k) ->
  emits (RS.RRuleProduct left k) out -> lookup_extends init (store out).
Proof.
  intros init left k out Inv E. eapply emits_store_extends; eauto.
Qed.

(** ** Инварианты фактического ответа начального листа *)

(** Ответ корректного листа сохраняет корректность состояния и нижнюю
    границу идентификаторов. *)
Lemma leaf_emits_wf : forall B ctx (env : environment B) level g s out,
  RS.leaf_wf ctx env level g s ->
  emits (RS.RLeaf ctx env level g s) out ->
  RS.state_wf out /\ next_id s <= next_id out.
Proof.
  intros B ctx env level g s out W E.
  pose proof (RI.leaf_structural_initial _ _ _ _ _ _ W) as Init.
  destruct (emits_reaches _ _ E) as (t & c & R & St).
  pose proof (tree_structural_reaches _ _ _ Init R) as Next.
  exact (proj2 (RI.structural_step _ _ _ _ Next St)).
Qed.

(** Наблюдения листа наследуются его ответом, включая конъюнкции и [rule]. *)
Lemma leaf_emits_observes : forall B ctx (env : environment B) level g s out
    t u,
  emits (RS.RLeaf ctx env level g s) out ->
  state_observes s t u -> state_observes out t u.
Proof.
  intros B ctx env level g s out t u E Obs.
  destruct (emits_reaches _ _ E) as (v & c & R & St).
  eapply state_observes_extend; [|exact Obs].
  eapply leaf_answer_lookup_extends; eassumption.
Qed.

(** Конечная трасса даёт синтаксическое разложение фактического ответа.
    Далее его части используются для сведения к чистому выводу; истинность
    исходной цели из одного разложения ещё не следует. *)
