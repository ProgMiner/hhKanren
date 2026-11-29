Require Import Terms Streams Substitution.Substitution
  Substitution.SubstitutionNormal Rule.Search.RuleSearch
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge.

Module RS := RuleSearch.

(** * Одношаговое разложение ответов и его перенос на потоки

    Эти эквивалентности уточняют первый шаг составного узла. Они не
    заменяют леммы атрибуции ответа и не добавляют предпосылок к
    индуктивной цепочке [answer_chain]. *)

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

(** Первый шаг левой ветви может не выдавать ответа; в остальных случаях
    разложение предъявляет состояние ответа и продолжение. Существование
    ответа левой ветви для ответа произведения доказывается далее в
    [emits_product_factor]. *)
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
