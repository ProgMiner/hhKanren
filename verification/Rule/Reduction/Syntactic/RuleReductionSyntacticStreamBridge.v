From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.Search.RuleSearch
  Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RI := RuleSearchInvariants.
Module RSD := RuleSearchSchedulingStepDeterminism.

(** * Связь индуктивных ответов с коиндуктивными наблюдениями

    Третья часть синтаксического маршрута (см. [Rule.Reduction.Syntactic.RuleReductionSyntacticTrace] и
    [Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition]). Здесь закрывается разрыв между двумя
    независимо введёнными понятиями ответа:

    - [emits t out] (и эквивалентное [answer_chain t out]) — индуктивное
      свидетельство: конечная цепочка шагов [RS.step], оканчивающаяся
      выдачей метки [RAnswer out]; после неё поиск может продолжаться;
    - [RS.executes (RS.RRunning t) tr] — коиндуктивное отношение исполнения:
      голова потока соответствует шагу, а хвост — исполнению преемника;
      остановке соответствует пустой поток;
    - [in_stream (RS.RAnswer out) tr] — индуктивное свидетельство того, что
      метка встречается на конечной позиции, без требования конечности потока.

    Основной результат ([executes_answer_iff]): если [tr] действительно
    исполняет [t], то принадлежность ответа потоку равносильна наличию
    индуктивного ответа:

      [executes (RRunning t) tr -> (in_stream (RAnswer out) tr <-> emits t out)].

    Разбор направлений и роль функциональности шага:

    - ([in_stream] -> [emits]) детерминизм НЕ нужен: индукция по позиции
      метки в потоке показывает, что от [t] достижим узел, чей шаг помечен
      этой меткой ([in_stream_steps]); для метки [RAnswer out] это и есть
      [emits] по [emits_iff_reaches].
    - ([emits] -> [in_stream]) используется детерминизм: свидетельство
      выбирает конкретный шаг, а в потоке стоит шаг, который выбрало
      исполнение; их совпадение даёт доказанная в
      [RuleSearchSchedulingStepDeterminism] функциональность шага
      ([RSD.step_unique]). Без неё это рассуждение не проходит: из одного
      узла могли бы выходить разные шаги, и ответ, выбранный свидетельством,
      не обязан стоять в произвольно взятом потоке. Именно поэтому
      направление ([emits] -> [in_stream]) доказывается с [RSD.step_unique],
      а не из одного лишь [executes].

    Как разбираются наблюдения:

    - остановка: из [executes RStop tr] следует [tr = Nil]
      ([executes_stop_nil]), а [in_stream x Nil] невозможно
      ([not_in_stream_nil]); значит, «ответов после остановки» нет;
    - метки [RTick], [RDeadEnd], [RPrepareReject] и ЛЮБЫЕ [RAnswer] до
      целевого ответа не мешают: [in_stream] индуктивен по позиции, а хвост
      потока разбирается независимо от головы;
    - ответ не обязан быть последним шагом: метка [RAnswer] может вести в
      [RRunning] ([RS.Step_sum_stop], [RS.Step_sum_more]), поэтому в [emits]
      есть шаг [Emits_step] с произвольной меткой; бесконечность потока не
      мешает, так как [emits] требует лишь конечного числа шагов;
    - обратное включение «[emits] есть — значит, есть и поток» НЕ верно без
      гипотезы [executes]: у дерева, которое выдаёт ответ, но после этого
      застревает, потока не существует вовсе ([tests.RuleSyntacticStreamCounterexample.emits_without_stream]).
      Поэтому основная теорема условна по фактическому исполнению, а не
      постулирует его существование.

    Отдельно доказано [executes_future_live]: каждый достижимый узел дерева
    с таким потоком умеет шагнуть. Для произвольного достижимого узла это
    использует детерминизм: его шаги нужно совместить с данным исполнением.
    Полная будущая готовность [RS.future_ready] сильнее этого свойства:
    она требует [RS.tree_ready] для каждого достижимого узла. Здесь она из
    потока не выводится и остаётся явной гипотезой соответствующих теорем
    сборки в [Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition]. В обратную сторону
    [RS.ready_trace_executes] строит исполнение по будущей готовности;
    ни готовность, ни существование потока не обещают завершения поиска.

    Доказательства моста используют, в частности, доказанную функциональность
    шага [RSD.step_unique]; семантическая корректность поиска здесь не
    утверждается. *)

(** ** 1. Наблюдения: остановка и раскрытие потока

    Вспомогательные факты о [executes] как о коиндуктивном отношении. Они
    не предполагают ни готовности, ни существования ответа. *)

(** Остановленная конфигурация даёт пустой поток. *)
Lemma executes_stop_nil : forall (tr : @stream RS.label),
  RS.executes RS.RStop tr -> tr = Nil.
Proof.
  intros tr H. inversion H. reflexivity.
Qed.

(** В пустом потоке нет ни одного элемента. *)
Lemma not_in_stream_nil : forall (x : RS.label), ~ in_stream x Nil.
Proof. intros x H; inversion H. Qed.

(** Непустой поток исполнения раскрывается в фактический шаг и исполнение
    преемника. *)
Lemma executes_cons_inv : forall (t : RS.search_tree) (lab : RS.label)
    (rest : @stream RS.label),
  RS.executes (RS.RRunning t) (Cons lab rest) ->
  exists next, RS.step t lab next /\ RS.executes next rest.
Proof.
  intros t lab rest H. inversion H. eexists. split; eassumption.
Qed.

(** Поток исполнения активного дерева непуст. Вместе с
    [executes_cons_inv] это даёт первый шаг; само существование исполнения
    здесь предполагается, а не выводится. *)
Lemma executes_running_cons : forall (t : RS.search_tree)
    (tr : @stream RS.label),
  RS.executes (RS.RRunning t) tr ->
  exists lab rest, tr = Cons lab rest.
Proof.
  intros t tr H. destruct tr as [|lab rest].
  - inversion H.
  - exists lab, rest. reflexivity.
Qed.

(** ** 2. Из потока к ответу (без детерминизма)

    Индукция по позиции метки в потоке. Если метка стоит в голове, поток
    сам даёт шаг с этой меткой. Если в хвосте, исполнение раскрывается на
    один шаг: продолжающийся шаг передаёт индукции исполнение преемника, а
    последний шаг (в [RStop]) делает хвост пустым, где элемента быть не
    может. Сравнение с другим шагом не нужно: берётся именно шаг,
    предъявленный исполнением. *)

(** Любая метка на конечной позиции потока исполнения помечает шаг
    некоторого достижимого из исходного дерева узла. *)
Lemma in_stream_steps : forall (x : RS.label) (tr : @stream RS.label),
  in_stream x tr ->
  forall (t : RS.search_tree), RS.executes (RS.RRunning t) tr ->
  exists u, RS.tree_reaches t u /\ exists next, RS.step u x next.
Proof.
  intros x tr IN. induction IN as [x0 head_tail|x1 h tail IN IH]; intros t Ex.
  - (* метка в голове: её выдаёт шаг самого узла *)
    exists t. split; [apply RS.Reaches_refl|].
    destruct (executes_cons_inv t x0 head_tail Ex) as [next [Stp _]].
    exists next. exact Stp.
  - (* метка в хвосте: один шаг исполнения и индукция по остатку *)
    destruct (executes_cons_inv t h tail Ex) as [next [Stp Hex]].
    destruct next as [|u].
    + (* шаг последний: хвост пуст, метки в нём нет *)
      pose proof (executes_stop_nil tail Hex) as E. subst tail.
      exact (False_ind _ (not_in_stream_nil x1 IN)).
    + (* шаг продолжается: индукция по исполнению преемника *)
      destruct (IH u Hex) as [v [R [nx Stp']]].
      exists v. split; [|exact (ex_intro _ nx Stp')].
      eapply RS.Reaches_step; eassumption.
Qed.

(** Следствие для ответа: принадлежность метки [RAnswer out] потоку даёт
    индуктивный ответ. Это направление не требует детерминизма шага. *)
Theorem in_stream_answer_emits : forall (out : state)
    (tr : @stream RS.label) (t : RS.search_tree),
  in_stream (RS.RAnswer out) tr ->
  RS.executes (RS.RRunning t) tr -> emits t out.
Proof.
  intros out tr t IN Ex.
  destruct (in_stream_steps (RS.RAnswer out) tr IN t Ex)
    as [u [R [next Stp]]].
  eapply reaches_emits; eassumption.
Qed.

(** ** 3. Из ответа в поток (функциональность шага)

    Здесь используется детерминированность: индуктивное свидетельство выбирает
    шаг, а поток содержит шаг, фактически выбранный исполнением. Совпадение
    даёт [RSD.step_unique]; сравнение идёт по метке и конфигурации-преемнику
    одновременно, поэтому случай «ответ с продолжением» тоже корректен:
    дальнейшие метки (в том числе другие ответы) разбираются в хвосте.
    Существование потока остаётся гипотезой, а не следствием [emits]. *)

(** Конечная выдача ответа встречается в любом предъявленном исполнении
    исходного дерева. *)
Theorem emits_in_stream : forall (t : RS.search_tree) (out : state),
  emits t out -> forall (tr : @stream RS.label),
  RS.executes (RS.RRunning t) tr -> in_stream (RS.RAnswer out) tr.
Proof.
  intros t out E. induction E as
    [t out next Stp|t lab u out Stp E IH]; intros tr Ex.
  - (* сам шаг ответа: метка совпадает с фактической *)
    destruct tr as [|h rest].
    + inversion Ex.
    + destruct (executes_cons_inv t h rest Ex) as [next' [Stp' Hex]].
      destruct (RSD.step_unique t h (RS.RAnswer out) next' next Stp' Stp)
        as [Eh En]. subst h. subst next'.
      apply inHead.
  - (* шаг без учёта ответа: продолжаем по хвосту *)
    destruct tr as [|h rest].
    + inversion Ex.
    + destruct (executes_cons_inv t h rest Ex) as [next' [Stp' Hex]].
      destruct (RSD.step_unique t h lab next' (RS.RRunning u) Stp' Stp)
        as [Eh En]. subst h. subst next'.
      apply inTail. apply IH. exact Hex.
Qed.

(** ** 4. Основная эквивалентность для фактического потока *)

(** В данном исполнении ответ встречается на конечной позиции в точности
    тогда, когда существует конечное свидетельство его выдачи. Обратное
    направление использует функциональность шага, но не требует готовности. *)
Theorem executes_answer_iff : forall (t : RS.search_tree) (out : state)
    (tr : @stream RS.label),
  RS.executes (RS.RRunning t) tr ->
  (in_stream (RS.RAnswer out) tr <-> emits t out).
Proof.
  intros t out tr Ex. split.
  - intros IN. exact (in_stream_answer_emits out tr t IN Ex).
  - intros E. exact (emits_in_stream t out E tr Ex).
Qed.

(** Множество операционных ответов: учитываются состояния, наблюдаемые
    хотя бы в одном фактическом исполнении исходного дерева. *)
Definition search_answer (root : RS.search_tree) (out : state) : Prop :=
  exists tr, RS.executes (RS.RRunning root) tr /\
    in_stream (RS.RAnswer out) tr.

(** Для корректного листа существование ответа в потоке эквивалентно
    конечному сертификату его выдачи. *)
Lemma leaf_search_answer_iff_emits : forall B ctx (env : environment B)
    level g s out,
  RS.leaf_wf ctx env level g s ->
  (search_answer (RS.RLeaf ctx env level g s) out <->
   emits (RS.RLeaf ctx env level g s) out).
Proof.
  intros B ctx env level g s out W. split.
  - intros (tr & Run & Ans). eapply in_stream_answer_emits; eassumption.
  - intros E.
    pose proof (RI.leaf_future_ready _ _ _ _ _ _ W) as Ready.
    exists (RS.ready_trace (RS.RRunning (RS.RLeaf ctx env level g s)) Ready).
    split.
    + apply RS.ready_trace_executes.
    + eapply emits_in_stream; [exact E|apply RS.ready_trace_executes].
Qed.

(** Равенство любых двух состояний ответа для одного корня, даже если
    свидетели принадлежности используют разные исполнения. *)
Definition at_most_one_answer (root : RS.search_tree) : Prop :=
  forall out other, search_answer root out ->
    search_answer root other -> out = other.

(** Наблюдаемый ответ корректного листа сохраняет корректность состояния
    и не уменьшает исходный счётчик. *)
Corollary leaf_stream_answer_wf : forall B ctx (env : environment B)
    level g s out tr,
  RS.leaf_wf ctx env level g s ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  in_stream (RS.RAnswer out) tr ->
  RS.state_wf out /\ next_id s <= next_id out.
Proof.
  intros B ctx env level g s out tr W Run Answer.
  apply (leaf_emits_wf B ctx env level g s out W).
  exact (proj1 (executes_answer_iff _ _ _ Run) Answer).
Qed.

(** Принадлежность потоку равносильна существованию достижимого
    отвечающего шага: это «индуктивная» форма того же утверждения. *)
Corollary executes_answer_reaches : forall (t : RS.search_tree) (out : state)
    (tr : @stream RS.label),
  RS.executes (RS.RRunning t) tr ->
  (in_stream (RS.RAnswer out) tr <->
   (exists u next, RS.tree_reaches t u /\ RS.step u (RS.RAnswer out) next)).
Proof.
  intros t out tr Ex. rewrite (executes_answer_iff t out tr Ex).
  apply emits_iff_reaches.
Qed.

(** Та же условная эквивалентность через фазовое свидетельство
    [answer_chain]; сама по себе она не доказывает сведения к чистому
    фрагменту. *)
Corollary executes_answer_chain : forall (t : RS.search_tree) (out : state)
    (tr : @stream RS.label),
  RS.executes (RS.RRunning t) tr ->
  (in_stream (RS.RAnswer out) tr <-> answer_chain t out).
Proof.
  intros t out tr Ex. rewrite (executes_answer_iff t out tr Ex).
  apply emits_iff_chain.
Qed.

(** ** 5. Что реальный поток даёт из планировочного инварианта

    Полная будущая готовность ([RS.future_ready]) здесь не выводится: это
    свойство локальной КОРРЕКТНОСТИ достижимых узлов, а поток говорит лишь
    о фактических шагах. Зато «нет тупика» выводится: каждый достижимый
    узел обязан уметь шагнуть. Достижимость рассматривает любые конечные
    продолжающие шаги, а не только заранее выбранный префикс потока.
    Доказательство сравнивает шаг из свидетельства достижимости с
    фактическим первым шагом потока ([RSD.step_unique]) и переходит к
    преемнику. Это не устанавливает [RS.tree_ready] для этих узлов. *)

(** Из исполнения и конечной достижимости следует существование хотя бы
    одного шага достигнутого узла, в том числе если он является корнем. *)
Theorem executes_future_live : forall (t : RS.search_tree)
    (tr : @stream RS.label),
  RS.executes (RS.RRunning t) tr ->
  forall u, RS.tree_reaches t u -> steps_once u.
Proof.
  intros t tr Ex u R. revert tr Ex.
  induction R as [s|s lab w u Stp R IH]; intros tr Ex.
  - (* база: сам поток даёт первый шаг *)
    destruct (executes_running_cons s tr Ex) as [h [rest E]].
    rewrite E in Ex.
    destruct (executes_cons_inv s h rest Ex) as [next [Stp' _]].
    exact (ex_intro _ h (ex_intro _ next Stp')).
  - (* шаг: сравниваем его с фактическим и переходим к преемнику *)
    destruct (executes_running_cons s tr Ex) as [h [rest E]].
    rewrite E in Ex.
    destruct (executes_cons_inv s h rest Ex) as [next [Stp' Hex]].
    destruct (RSD.step_unique s h lab next (RS.RRunning w) Stp' Stp)
      as [_ En]. subst next.
    eapply IH; exact Hex.
Qed.

(** ** 6. Следствия для реальных потоков: хранилище и разложение

    Для этих следствий не нужна готовность. Помимо фактического исполнения,
    отдельные утверждения требуют исходный инвариант хранилища или
    принадлежность ответа потоку. *)

(** Если дерево удовлетворяет [tree_store_extends init t], то хранилище
    наблюдаемого ответа сохраняет результаты поиска связей из [init]
    в смысле [lookup_extends]. *)
Corollary stream_answer_store_extends : forall (init : StoreImpl.t)
    (t : RS.search_tree) (out : state) (tr : @stream RS.label),
  tree_store_extends init t ->
  RS.executes (RS.RRunning t) tr ->
  in_stream (RS.RAnswer out) tr ->
  lookup_extends init (store out).
Proof.
  intros init t out tr Inv Ex IN.
  exact (emits_store_extends init t out Inv
    (in_stream_answer_emits out tr t IN Ex)).
Qed.

(** При исполнении суммы наблюдаемый ответ равносилен одному из случаев:
    текущий шаг суммы выдаёт ответ; передняя ветвь продолжает работу, а
    ответ выдаёт сумма с переставленными ветвями; передняя ветвь
    останавливается, а ответ выдаёт задняя. В двух последних случаях
    метка шага передней ветви произвольна, в том числе может быть ответом. *)
Corollary stream_sum_decomposition : forall (l r : RS.search_tree)
    (out : state) (tr : @stream RS.label),
  RS.executes (RS.RRunning (RS.RSum l r)) tr ->
  (in_stream (RS.RAnswer out) tr <->
   (exists next, RS.step (RS.RSum l r) (RS.RAnswer out) next) \/
   (exists lab l', RS.step l lab (RS.RRunning l') /\
       emits (RS.RSum r l') out) \/
   (exists lab, RS.step l lab RS.RStop /\ emits r out)).
Proof.
  intros l r out tr Ex. rewrite (executes_answer_iff (RS.RSum l r) out tr Ex).
  apply sum_phase_decomposition.
Qed.

(** Наблюдаемый ответ произведения равносилен одному из трёх случаев:
    неответный продолжающий шаг левой ветви и ответ остатка произведения,
    либо её ответ с остановкой и ответ возобновлённого продолжения, либо
    её ответ с продолжением и ответ суммы «продолжение + остаток». *)
Corollary stream_product_decomposition : forall (left : RS.search_tree)
    (k : RS.continuation) (out : state) (tr : @stream RS.label),
  RS.executes (RS.RRunning (RS.RProduct left k)) tr ->
  (in_stream (RS.RAnswer out) tr <->
   (exists lab left', silent lab /\ RS.step left lab (RS.RRunning left') /\
       emits (RS.RProduct left' k) out) \/
   (exists s, RS.step left (RS.RAnswer s) RS.RStop /\
       emits (RS.resume k s) out) \/
   (exists s left', RS.step left (RS.RAnswer s) (RS.RRunning left') /\
       emits (RS.RSum (RS.resume k s) (RS.RProduct left' k)) out)).
Proof.
  intros left k out tr Ex.
  rewrite (executes_answer_iff (RS.RProduct left k) out tr Ex).
  apply product_phase_decomposition.
Qed.

(** Для произведения правила действует то же разложение. В двух случаях
    ответа запроса [s] предъявляется сертификат нормализуемости его
    хранилища [store_normalizes (store s)], необходимый для [resume_rule]
    и построения производной программной формулы. *)
Corollary stream_rule_product_decomposition : forall (left : RS.search_tree)
    (k : RS.rule_continuation) (out : state) (tr : @stream RS.label),
  RS.executes (RS.RRunning (RS.RRuleProduct left k)) tr ->
  (in_stream (RS.RAnswer out) tr <->
   (exists lab left', silent lab /\ RS.step left lab (RS.RRunning left') /\
       emits (RS.RRuleProduct left' k) out) \/
   (exists s (S : store_normalizes (store s)),
       RS.step left (RS.RAnswer s) RS.RStop /\
       emits (RS.resume_rule k s S) out) \/
   (exists s (S : store_normalizes (store s)) left',
       RS.step left (RS.RAnswer s) (RS.RRunning left') /\
       emits (RS.RSum (RS.resume_rule k s S)
         (RS.RRuleProduct left' k)) out)).
Proof.
  intros left k out tr Ex.
  rewrite (executes_answer_iff (RS.RRuleProduct left k) out tr Ex).
  apply rule_product_phase_decomposition.
Qed.

(** Наблюдаемый ответ суммы принадлежит передней ветви либо задней при
    условии, что передняя способна сделать хотя бы один шаг. Будущая
    готовность для этого направления не требуется. *)
Corollary stream_sum_attribution : forall (l r : RS.search_tree)
    (out : state) (tr : @stream RS.label),
  RS.executes (RS.RRunning (RS.RSum l r)) tr ->
  in_stream (RS.RAnswer out) tr ->
  emits l out \/ (steps_once l /\ emits r out).
Proof.
  intros l r out tr Ex IN.
  exact (emits_sum_factor l r out
    (in_stream_answer_emits out tr (RS.RSum l r) IN Ex)).
Qed.

(** Наблюдаемый ответ произведения проходит через отвечающий шаг некоторого
    достижимого узла левой ветви. Если этот шаг останавливает ветвь, ответ
    выдаёт возобновлённое продолжение; иначе — его сумма с произведением
    остатка ветви. Состояние промежуточного ответа может отличаться от [out]. *)
Corollary stream_product_attribution : forall (left : RS.search_tree)
    (k : RS.continuation) (out : state) (tr : @stream RS.label),
  RS.executes (RS.RRunning (RS.RProduct left k)) tr ->
  in_stream (RS.RAnswer out) tr ->
  exists u, RS.tree_reaches left u /\
    ((exists s, RS.step u (RS.RAnswer s) RS.RStop /\
        emits (RS.resume k s) out) \/
     (exists s left', RS.step u (RS.RAnswer s) (RS.RRunning left') /\
        emits (RS.RSum (RS.resume k s) (RS.RProduct left' k)) out)).
Proof.
  intros left k out tr Ex IN.
  exact (emits_product_factor left k out
    (in_stream_answer_emits out tr (RS.RProduct left k) IN Ex)).
Qed.

(** ** 8. Следствия для начальных листов

    Для начального листа разбор не требует ни готовности, ни будущих
    состояний: мост условен только по фактическому исполнению. Отдельно
    приведён случай, когда первый шаг листа сам является ответом. *)

(** Мост для произвольного начального листа (любая цель, любое
    состояние): принадлежность ответа потоку равносильна [emits]. *)
Corollary initial_leaf_stream_bridge : forall B (ctx : RF.context)
    (env : environment B) (level : nat) (g : RF.goal B) (s : state)
    (tr : @stream RS.label),
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  forall out,
    in_stream (RS.RAnswer out) tr <->
    emits (RS.RLeaf ctx env level g s) out.
Proof.
  intros B ctx env level g s tr Ex out.
  apply executes_answer_iff. exact Ex.
Qed.

(** Для листа цели истины ответ [s] наблюдается при любом предъявленном
    исполнении. Его первый шаг — ответ с остановкой; готовность не нужна,
    но существование исполнения остаётся гипотезой. *)
Corollary initial_true_leaf_answer_in_stream : forall B (ctx : RF.context)
    (env : environment B) (level : nat) (s : state)
    (tr : @stream RS.label),
  RS.executes (RS.RRunning (RS.RLeaf ctx env level RF.GTrue s)) tr ->
  in_stream (RS.RAnswer s) tr.
Proof.
  intros B ctx env level s tr Ex.
  eapply emits_in_stream.
  - eapply Emits_answer. apply RS.Step_true.
  - exact Ex.
Qed.

(** Для начального листа реальный поток также даёт отсутствие тупиков во
    всех достижимых узлах. *)
Corollary initial_leaf_stream_live : forall B (ctx : RF.context)
    (env : environment B) (level : nat) (g : RF.goal B) (s : state)
    (tr : @stream RS.label),
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) tr ->
  forall u, RS.tree_reaches (RS.RLeaf ctx env level g s) u -> steps_once u.
Proof.
  intros B ctx env level g s tr Ex u R.
  exact (executes_future_live (RS.RLeaf ctx env level g s) tr Ex u R).
Qed.

(** ** 9. Согласованность наблюдений и точная асимметрия

    Так как мост верен для ЛЮБОГО фактического потока, принадлежность
    ответа не зависит от того, какой поток предъявлен: два любых исполнения
    одного дерева содержат одни и те же ответы. Это не требует отдельной
    теоремы единственности потока — достаточно двух применений моста,
    использующего детерминизм шага. Речь о принадлежности ответа, не о
    числе его появлений и не о равенстве потоков. *)

(** Два предъявленных исполнения одного дерева согласованы относительно
    вхождения каждого конкретного состояния ответа. *)
Corollary stream_answer_membership_consistent : forall (t : RS.search_tree)
    (out : state) (tr1 tr2 : @stream RS.label),
  RS.executes (RS.RRunning t) tr1 ->
  RS.executes (RS.RRunning t) tr2 ->
  (in_stream (RS.RAnswer out) tr1 <-> in_stream (RS.RAnswer out) tr2).
Proof.
  intros t out tr1 tr2 Ex1 Ex2.
  rewrite (executes_answer_iff t out tr1 Ex1).
  rewrite (executes_answer_iff t out tr2 Ex2).
  reflexivity.
Qed.

(** Существование хотя бы одного фактического потока с ответом даёт
    индуктивный ответ. Обратное неверно для произвольного дерева: [emits]
    может выполняться и без потока. Для корректного листа обратное
    направление доказано в [leaf_search_answer_iff_emits]. *)
Corollary emits_of_stream_membership : forall (t : RS.search_tree)
    (out : state),
  (exists tr : @stream RS.label,
     RS.executes (RS.RRunning t) tr /\ in_stream (RS.RAnswer out) tr) ->
  emits t out.
Proof.
  intros t out [tr [Ex IN]].
  exact (in_stream_answer_emits out tr t IN Ex).
Qed.

(** ** Область результатов

    Здесь доказываются свойства синтаксических шагов и наблюдений при
    указанных гипотезах, в том числе с использованием [RSD.step_unique].
    Общая корректность Rule-поиска и истинность формул расширенного языка
    этими результатами не утверждаются. *)
