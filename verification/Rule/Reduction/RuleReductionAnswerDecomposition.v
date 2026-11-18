From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionWalk
  Rule.RuleFormulas Rule.Search.RuleSearch Rule.Search.RuleSearchStoreInvariant
  Rule.Reduction.RuleReductionSyntacticTrace.

Module RF := RuleFormulas.
Module RS := RuleSearch.

(** * Разложение и композиция ответов Rule-поиска

    Вторая часть синтаксического маршрута (см. [Rule.Reduction.RuleReductionSyntacticTrace]).
    Здесь решаются три вопроса, которые нельзя обойти при индуктивном
    сведении ответов Rule-LTS к чистому фрагменту:

    1. Атрибуция ответа: если ответ выдаётся составным узлом, то какая
       именно часть его выдала и с каким состоянием хранилища?
       ([emits_sum_factor], [emits_product_factor],
       [emits_rule_product_factor]).
    2. Точное разложение: ответ суммы/произведения равносилен конечной
       цепочке шагов компонент с указанными промежуточными состояниями
       ([sum_phase_decomposition], [product_phase_decomposition],
       [rule_product_phase_decomposition]). Это и есть композиционный
       интерфейс: индукция по цепочке даёт листовой ответ и, значит,
       переносит любой пошаговый синтаксический перевод.
    3. Обратное разложение (сборка ответа составного узла из ответов
       компонент) БЕЗ дополнительного условия неверно: сумма строго
       чередует ветви, поэтому застрявшая соседняя ветвь блокирует
       продвижение. Даны точные положительные формулировки
       ([emits_sum_back_ready], [emits_sum_front_ready]) и контрпримеры,
       показывающие необходимость инварианта будущей готовности
       ([tests.RuleAnswerDecompositionExamples.naive_sum_right_lift_fails], [tests.RuleAnswerDecompositionExamples.naive_sum_left_lift_fails]).

    Все эти утверждения относятся к конечной выдаче ответа: они не требуют
    остановки всей трассы и не превращают тупик ветви в семантическую
    ложность. Общая семантическая корректность Rule-поиска здесь не
    утверждается. Ни аксиом, ни
    функциональной экстенсиональности, ни [Eqdep], ни [proof_irrelevance]
    не используется. *)

(** ** 1. Атрибуция ответа суммы

    Ответ суммы обязан приходить либо от передней ветви (тогда в её
    собственной трассе есть выдача этого ответа), либо от задней. Во втором
    случае передняя ветвь обязана была сделать хотя бы один шаг: без этого
    сумма вообще не может перейти к задней ветви. Доказательство — индукция
    по [emits] с уравнением на форму корня, чтобы индукционное предположение
    применялось к ПЕРЕСТАВЛЕННОЙ паре. *)

Lemma emits_sum_factor_aux : forall t out, emits t out ->
  forall l r, t = RS.RSum l r ->
  emits l out \/ (steps_once l /\ emits r out).
Proof.
  intros t out E. induction E as
    [t out next Stp|t lab u out Stp E IH].
  - intros l r Eq. subst t.
    destruct (step_sum_inv l r (RS.RAnswer out) next Stp) as
      [[l' [Sl _]]|[Sl _]].
    + left. eapply Emits_answer; eassumption.
    + left. eapply Emits_answer; eassumption.
  - intros l r Eq. subst t.
    destruct (step_sum_inv l r lab (RS.RRunning u) Stp) as
      [[l' [Sl Eq']]|[Sl Eq']].
    + injection Eq' as Hu; subst u.
      destruct (IH r l' eq_refl) as [FromR|[Once FromL']].
      * right. split; [|exact FromR].
        exists lab, (RS.RRunning l'). exact Sl.
      * left. eapply Emits_step; [exact Sl|exact FromL'].
    + injection Eq' as Hu; subst u.
      right. split; [|exact E].
      exists lab, RS.RStop. exact Sl.
Qed.

(** Ответ суммы выдаётся одной из её ветвей. Для задней ветви дополнительно
    предъявляется сертификат [steps_once]: передняя ветвь сделала хотя бы
    один шаг (иначе сумма не может обратиться к задней). *)
Theorem emits_sum_factor : forall l r out,
  emits (RS.RSum l r) out ->
  emits l out \/ (steps_once l /\ emits r out).
Proof.
  intros l r out E.
  exact (emits_sum_factor_aux (RS.RSum l r) out E l r eq_refl).
Qed.

(** ** 2. Точное разложение составных ответов

    Следующие теорема-эквивалентности — форма композиционного интерфейса.
    Правая сторона говорит: ответ получается ОДНИМ фактическим шагом
    компоненты и переходом к остатку. Значит, ответ составного узла не
    «постулируется» и не берётся из компоненты целиком: он всегда является
    конечной цепочкой таких переходов. Индукция по этой цепочке (или
    эквивалентно по [answer_chain]) и есть индукция сведения к чистому
    фрагменту. *)

Theorem sum_phase_decomposition : forall l r out,
  emits (RS.RSum l r) out <->
  (exists next, RS.step (RS.RSum l r) (RS.RAnswer out) next) \/
  (exists lab l', RS.step l lab (RS.RRunning l') /\
      emits (RS.RSum r l') out) \/
  (exists lab, RS.step l lab RS.RStop /\ emits r out).
Proof.
  intros l r out; split.
  - intro E. apply chain_complete in E.
    destruct (chain_sum_inv l r out E) as
      [[next Stp]|[[lab [l' [Sl C]]]|[lab [Sl C]]]].
    + left. eexists. exact Stp.
    + right; left. exists lab, l'. split; [exact Sl|].
      apply chain_sound. exact C.
    + right; right. exists lab. split; [exact Sl|].
      apply chain_sound. exact C.
  - intros [[next Stp]|[[lab [l' [Sl Sub]]]|[lab [Sl Sub]]]].
    + eapply Emits_answer; eassumption.
    + eapply Emits_step.
      * eapply RS.Step_sum_more; exact Sl.
      * exact Sub.
    + eapply Emits_step; [apply RS.Step_sum_stop; exact Sl|].
      exact Sub.
Qed.

(** Ответ произведения требует фактического ответа его левой ветви: сначала
    предъявляется шаг этой ветви (внутренний или отвечающий), затем —
    состояние этого ответа и продолжение. *)
Theorem product_phase_decomposition : forall left k out,
  emits (RS.RProduct left k) out <->
  (exists lab left', silent lab /\ RS.step left lab (RS.RRunning left') /\
      emits (RS.RProduct left' k) out) \/
  (exists s, RS.step left (RS.RAnswer s) RS.RStop /\
      emits (RS.resume k s) out) \/
  (exists s left', RS.step left (RS.RAnswer s) (RS.RRunning left') /\
      emits (RS.RSum (RS.resume k s) (RS.RProduct left' k)) out).
Proof.
  intros left k out; split.
  - intro E. apply chain_complete in E.
    destruct (chain_product_inv left k out E) as
      [[left' [lab [Hi [Sl C]]]]|[[s [Sl C]]|[s [left' [Sl C]]]]].
    + left. exists lab, left'. split; [exact Hi|]. split; [exact Sl|].
      apply chain_sound. exact C.
    + right; left. exists s. split; [exact Sl|]. apply chain_sound. exact C.
    + right; right. exists s, left'. split; [exact Sl|].
      apply chain_sound. exact C.
  - intros [[lab [left' [Hi [Sl Sub]]]]|[[s [Sl Sub]]|[s [left' [Sl Sub]]]]].
    + eapply Emits_step.
      * eapply RS.Step_product_nonanswer_more; [exact Hi|exact Sl].
      * exact Sub.
    + eapply Emits_step.
      * eapply RS.Step_product_answer_stop; exact Sl.
      * exact Sub.
    + eapply Emits_step.
      * eapply RS.Step_product_answer_more; exact Sl.
      * exact Sub.
Qed.

(** Ответ произведения правила: то же разложение, но продолжение несёт
    сертификат нормализуемости [store_normalizes (store s)] хранилища
    АКТУАЛЬНОГО ответа query. Без этого сертификата узел [resume_rule] даже
    не образовать: именно он фиксирует правильную последовательность
    хранилищ (входное [s] определяет и производную программную формулу, и состояние
    продолжения). *)
Theorem rule_product_phase_decomposition : forall left k out,
  emits (RS.RRuleProduct left k) out <->
  (exists lab left', silent lab /\ RS.step left lab (RS.RRunning left') /\
      emits (RS.RRuleProduct left' k) out) \/
  (exists s (S : store_normalizes (store s)),
      RS.step left (RS.RAnswer s) RS.RStop /\
      emits (RS.resume_rule k s S) out) \/
  (exists s (S : store_normalizes (store s)) left',
      RS.step left (RS.RAnswer s) (RS.RRunning left') /\
      emits (RS.RSum (RS.resume_rule k s S)
        (RS.RRuleProduct left' k)) out).
Proof.
  intros left k out; split.
  - intro E. apply chain_complete in E.
    destruct (chain_rule_product_inv left k out E) as
      [[left' [lab [Hi [Sl C]]]]|
       [[s [S [Sl C]]]|[s [S [left' [Sl C]]]]]].
    + left. exists lab, left'. split; [exact Hi|]. split; [exact Sl|].
      apply chain_sound. exact C.
    + right; left. exists s, S. split; [exact Sl|]. apply chain_sound. exact C.
    + right; right. exists s, S, left'. split; [exact Sl|].
      apply chain_sound. exact C.
  - intros [[lab [left' [Hi [Sl Sub]]]]|[[s [S [Sl Sub]]]|
             [s [S [left' [Sl Sub]]]]]].
    + eapply Emits_step.
      * eapply RS.Step_rule_product_nonanswer_more; [exact Hi|exact Sl].
      * exact Sub.
    + eapply Emits_step.
      * eapply RS.Step_rule_product_answer_stop; exact Sl.
      * exact Sub.
    + eapply Emits_step.
      * eapply RS.Step_rule_product_answer_more; exact Sl.
      * exact Sub.
Qed.

(** ** 3. Атрибуция ответа произведения

    Из точного разложения сразу следует, что ответ произведения обязан
    пройти через ФАКТИЧЕСКИЙ ответ его левой ветви: произведение не может
    ни выдать ответ само, ни обойти левую ветвь. Предъявляется достижимый
    узел левой ветви, на котором она отвечает, вместе с состоянием [s] этого
    ответа и продолжением. *)

Lemma emits_product_factor_aux : forall t out, emits t out ->
  forall left k, t = RS.RProduct left k ->
  exists u, RS.tree_reaches left u /\
    ((exists s, RS.step u (RS.RAnswer s) RS.RStop /\
        emits (RS.resume k s) out) \/
     (exists s left', RS.step u (RS.RAnswer s) (RS.RRunning left') /\
        emits (RS.RSum (RS.resume k s) (RS.RProduct left' k)) out)).
Proof.
  intros t out E. induction E as
    [t out next Stp|t lab u out Stp E IH].
  - intros left k Eq. subst t.
    exfalso. eapply product_step_not_answer; eassumption.
  - intros left k Eq. subst t.
    destruct (step_product_inv left k lab (RS.RRunning u) Stp) as [_ Cases].
    destruct Cases as
      [[l [Hi [Sl Eq']]]|
       [[l [l' [Hi [Sl Eq']]]]|
        [[s [Sl Eq']]|[s [l' [Sl Eq']]]]]].
    + discriminate Eq'.
    + injection Eq' as Hu; subst u.
      destruct (IH l' k eq_refl) as [v [R Cases]].
      exists v. split; [|exact Cases].
      eapply RS.Reaches_step; eassumption.
    + injection Eq' as Hu; subst u.
      exists left. split; [apply RS.Reaches_refl|].
      left. eexists. split; [exact Sl|exact E].
    + injection Eq' as Hu; subst u.
      exists left. split; [apply RS.Reaches_refl|].
      right. eexists. eexists. split; [exact Sl|exact E].
Qed.

(** Чистая формулировка атрибуции произведения (без уравнения на форму
    корня): ответ произведения проходит через фактический ответ его левой
    ветви. *)
Theorem emits_product_factor : forall left k out,
  emits (RS.RProduct left k) out ->
  exists u, RS.tree_reaches left u /\
    ((exists s, RS.step u (RS.RAnswer s) RS.RStop /\
        emits (RS.resume k s) out) \/
     (exists s left', RS.step u (RS.RAnswer s) (RS.RRunning left') /\
        emits (RS.RSum (RS.resume k s) (RS.RProduct left' k)) out)).
Proof.
  intros left k out E.
  exact (emits_product_factor_aux (RS.RProduct left k) out E left k eq_refl).
Qed.

(** Последовательность хранилищ для обычного произведения: продолжение
    начинается ровно с состояния ответа левой ветви и только расширяет его
    ([resume] не меняет состояние, а любой шаг только добавляет связи). *)
Corollary product_continuation_store_extends : forall k s out,
  emits (RS.resume k s) out -> lookup_extends (store s) (store out).
Proof.
  intros k s out E.
  eapply emits_store_extends; [|exact E].
  apply (resume_store_extends (store s) k s).
  intros x t L. exact L.
Qed.

(** Атрибуция ответа произведения правила: предъявляется не только ответ
    query, но и сертификат нормализуемости его хранилища — без него
    производное продолжение [resume_rule] не определено. *)
Lemma emits_rule_product_factor_aux : forall t out, emits t out ->
  forall left k, t = RS.RRuleProduct left k ->
  exists u, RS.tree_reaches left u /\
    ((exists s (S : store_normalizes (store s)),
        RS.step u (RS.RAnswer s) RS.RStop /\
        emits (RS.resume_rule k s S) out) \/
     (exists s (S : store_normalizes (store s)) left',
        RS.step u (RS.RAnswer s) (RS.RRunning left') /\
        emits (RS.RSum (RS.resume_rule k s S)
          (RS.RRuleProduct left' k)) out)).
Proof.
  intros t out E. induction E as
    [t out next Stp|t lab u out Stp E IH].
  - intros left k Eq. subst t.
    exfalso. eapply rule_product_step_not_answer; eassumption.
  - intros left k Eq. subst t.
    destruct (step_rule_product_inv left k lab (RS.RRunning u) Stp) as [_ Cases].
    destruct Cases as
      [[l [Hi [Sl Eq']]]|
       [[l [l' [Hi [Sl Eq']]]]|
        [[s [S [Sl Eq']]]|[s [S [l' [Sl Eq']]]]]]].
    + discriminate Eq'.
    + injection Eq' as Hu; subst u.
      destruct (IH l' k eq_refl) as [v [R Cases]].
      exists v. split; [|exact Cases].
      eapply RS.Reaches_step; eassumption.
    + injection Eq' as Hu; subst u.
      exists left. split; [apply RS.Reaches_refl|].
      left. eexists. eexists. split; [exact Sl|exact E].
    + injection Eq' as Hu; subst u.
      exists left. split; [apply RS.Reaches_refl|].
      right. eexists. eexists. eexists. split; [exact Sl|exact E].
Qed.

(** Чистая формулировка атрибуции произведения правила. *)
Theorem emits_rule_product_factor : forall left k out,
  emits (RS.RRuleProduct left k) out ->
  exists u, RS.tree_reaches left u /\
    ((exists s (S : store_normalizes (store s)),
        RS.step u (RS.RAnswer s) RS.RStop /\
        emits (RS.resume_rule k s S) out) \/
     (exists s (S : store_normalizes (store s)) left',
        RS.step u (RS.RAnswer s) (RS.RRunning left') /\
        emits (RS.RSum (RS.resume_rule k s S)
          (RS.RRuleProduct left' k)) out)).
Proof.
  intros left k out E.
  exact (emits_rule_product_factor_aux (RS.RRuleProduct left k) out E left k
    eq_refl).
Qed.

(** Последовательность хранилищ для произведения правила: производное
    продолжение строится по состоянию ответа query и только расширяет его
    хранилище. Это ровно та часть «правильной последовательности store»,
    которая переносится на композицию без семантики правила. *)
Corollary rule_product_continuation_store_extends : forall k s
    (S : store_normalizes (store s)) out,
  emits (RS.resume_rule k s S) out -> lookup_extends (store s) (store out).
Proof.
  intros k s S out E.
  eapply emits_store_extends; [|exact E].
  apply (resume_rule_store_extends (store s) k s S).
  intros x t L. exact L.
Qed.

(** ** 4. Сборка ответа суммы из ответа ветви: точное условие

    Наивное обратное утверждение «ответ ветви даёт ответ суммы» неверно.
    Здесь даны две верные формулировки: чтобы продвинуть заднюю ветвь,
    передняя должна уметь шагать (условие [future_ready l]); чтобы продвинуть
    переднюю по её собственной трассе, задняя должна уметь шагать на каждом
    своём такте ([future_ready r]). [future_ready] — уже существующий
    инвариант прогресса Rule-поиска: готовность КАЖДОГО достижимого узла.
    Он слабее, чем «дерево корректно», и сильнее, чем «корень умеет шагать».

    Доказательство [emits_sum_back_ready] индуктивно по трассе задней ветви
    и на каждом шаге берёт ГАРАНТИРОВАННЫЙ шаг передней ветви из вычислимой
    функции [RS.tree_progress]; поэтому никакого выбора и никаких аксиом не
    требуется. *)

Theorem emits_sum_back_ready : forall l r out,
  RS.future_ready l -> emits r out -> emits (RS.RSum l r) out.
Proof.
  intros l r out Live E. revert l Live.
  induction E as [r out next Stp|r lab r1 out Stp E IH].
  - intros l Live.
    destruct (RS.tree_progress l (Live l (RS.Reaches_refl l)))
      as [lab0 [nxt [Stepp _]]].
    destruct nxt as [|l'].
    + (* передняя ветвь остановилась: сумма переходит к задней *)
      eapply Emits_step.
      * eapply RS.Step_sum_stop; exact Stepp.
      * eapply Emits_answer; exact Stp.
    + (* передняя ветвь шагнула: теперь передняя — задняя ветвь *)
      eapply Emits_step.
      * eapply RS.Step_sum_more; exact Stepp.
      * destruct next as [|r2].
        -- eapply Emits_answer. eapply RS.Step_sum_stop. exact Stp.
        -- eapply Emits_answer. eapply RS.Step_sum_more. exact Stp.
  - intros l Live.
    destruct (RS.tree_progress l (Live l (RS.Reaches_refl l)))
      as [lab0 [nxt [Stepp _]]].
    destruct nxt as [|l'].
    + (* передняя ветвь остановилась: задняя работает одна *)
      eapply Emits_step.
      * eapply RS.Step_sum_stop; exact Stepp.
      * eapply Emits_step; [exact Stp|exact E].
    + (* передняя шагнула, задняя шагнула: пара снова (передняя, задняя),
         но уже для остатков; готовность остатка передней наследуется *)
      eapply Emits_step.
      * eapply RS.Step_sum_more; exact Stepp.
      * eapply Emits_step.
        -- eapply RS.Step_sum_more; exact Stp.
        -- apply IH. eapply RS.future_ready_after; eassumption.
Qed.

(** Ответ передней ветви поднимается в сумму, если задняя ветвь готова на
    каждом своём такте: тогда передняя всегда получит ход. *)
Theorem emits_sum_front_ready : forall l r out,
  RS.future_ready r -> emits l out -> emits (RS.RSum l r) out.
Proof.
  intros l r out Live E. revert r Live.
  induction E as [l out next Stp|l lab l1 out Stp E IH].
  - intros r Live. destruct next as [|l2].
    + eapply Emits_answer. eapply RS.Step_sum_stop. exact Stp.
    + eapply Emits_answer. eapply RS.Step_sum_more. exact Stp.
  - intros r Live.
    eapply Emits_step.
    + eapply RS.Step_sum_more; exact Stp.
    + eapply emits_sum_back_ready with (l := r) (r := l1).
      * exact Live.
      * exact E.
Qed.

(** ** 5. Сборка ответа произведения

    Когда левая ветвь отвечает последним шагом, произведение возобновляет
    продолжение на этом состоянии; дальнейший ответ продолжения переносится
    без планировочных условий. Когда левая ветвь продолжается после ответа,
    запускается сумма; ответ продолжения переносится по
    [emits_sum_front_ready], то есть при готовности отложенного остатка. *)

Theorem emits_product_of_answer_stop : forall left k s out,
  RS.step left (RS.RAnswer s) RS.RStop ->
  emits (RS.resume k s) out -> emits (RS.RProduct left k) out.
Proof.
  intros left k s out Stp E.
  eapply Emits_step.
  - eapply RS.Step_product_answer_stop; exact Stp.
  - exact E.
Qed.

(** Ответ продолжения после не последнего ответа левой ветви: нужна
    будущая готовность отложенного произведения. *)
Theorem emits_product_of_answer_more_ready : forall left k left' s out,
  RS.step left (RS.RAnswer s) (RS.RRunning left') ->
  RS.future_ready (RS.RProduct left' k) ->
  emits (RS.resume k s) out -> emits (RS.RProduct left k) out.
Proof.
  intros left k left' s out Stp Ready E.
  eapply Emits_step.
  - eapply RS.Step_product_answer_more; exact Stp.
  - eapply emits_sum_front_ready
      with (r := RS.RProduct left' k).
    + exact Ready.
    + exact E.
Qed.

(** Если продолжение отвечает немедленно, отложенный остаток вообще
    не нужен: сумма выдаёт ответ на первом же шаге продолжения. *)
Corollary emits_product_of_answer_more_immediate :
  forall left k left' s out,
  RS.step left (RS.RAnswer s) (RS.RRunning left') ->
  RS.step (RS.resume k s) (RS.RAnswer out) RS.RStop ->
  emits (RS.RProduct left k) out.
Proof.
  intros left k left' s out Stp RStp.
  eapply Emits_step.
  - eapply RS.Step_product_answer_more; exact Stp.
  - eapply Emits_answer. eapply RS.Step_sum_stop. exact RStp.
Qed.

(** Произведение правила: продолжение несёт сертификат нормализуемости и
    производную программную формулу, поэтому формулировка содержит его явно. *)
Theorem emits_rule_product_of_answer_stop : forall left k s
    (S : store_normalizes (store s)) out,
  RS.step left (RS.RAnswer s) RS.RStop ->
  emits (RS.resume_rule k s S) out -> emits (RS.RRuleProduct left k) out.
Proof.
  intros left k s S out Stp E.
  eapply Emits_step.
  - eapply RS.Step_rule_product_answer_stop; exact Stp.
  - exact E.
Qed.

(** То же для произведения правила: сертификат [S] и готовность
    отложенного [RRuleProduct] предъявляются явно. *)
Theorem emits_rule_product_of_answer_more_ready : forall left k left' s
    (S : store_normalizes (store s)) out,
  RS.step left (RS.RAnswer s) (RS.RRunning left') ->
  RS.future_ready (RS.RRuleProduct left' k) ->
  emits (RS.resume_rule k s S) out -> emits (RS.RRuleProduct left k) out.
Proof.
  intros left k left' s S out Stp Ready E.
  eapply Emits_step.
  - eapply RS.Step_rule_product_answer_more; exact Stp.
  - eapply emits_sum_front_ready
      with (r := RS.RRuleProduct left' k).
    + exact Ready.
    + exact E.
Qed.

(** ** Отчёт об основаниях

    Атрибуция и разложение безусловны; сборка требует ровно готовности
    соседних компонент (или немедленного ответа продолжения). Контрпримеры
    показывают, что без неё сборка ложна. Общая soundness Rule-поиска не
    утверждается. *)
