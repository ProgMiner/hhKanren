From Stdlib Require Import List Arith.PeanoNat Arith.Wf_nat.
Import ListNotations.
Require Import Terms Substitution.SubstitutionNormal
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariants.

Module RS := RuleSearch.
Module RF := RuleFormulas.

(** * Ограниченное исполнение переходной системы

    Бюджет здесь измеряет шаги, а не число ответов: даже такт без ответа
    расходует единицу. Исполнитель записывает внешние метки тех же
    переходов, которыми задан поток. Например, произведение может
    заменить событие дочерней ветви на [RTick]. Если последний шаг приводит к
    остановке, возвращается [Stopped]; [FuelExhausted] означает лишь, что
    бюджет закончился на живом дереве. Он ничего не говорит о том, будет
    ли ответ позже. Готовность продолжений необходима для построения;
    у корректного исходного листа она следует из структурного инварианта.
    Этот наблюдатель не является предпосылкой теорем об исполнениях. *)

(** Остановка отличается от исчерпания бюджета на ещё живом дереве. *)
Inductive prefix_status :=
| Stopped
| FuelExhausted.

(** Конечный результат сохраняет статус и все события в порядке шагов. *)
Record prefix_result (A : Type) := {
  prefix_end : prefix_status;
  prefix_events : list A
}.

Arguments prefix_end {A} _.
Arguments prefix_events {A} _.

(** Для метки [RAnswer] сохраняем также корректность состояния ответа.
    [future_ready_progress] выводит её из готовности дерева; одно
    отношение шага её не гарантирует. Для прочих меток условия нет. *)
Record certified_label := {
  raw_label : RS.label;
  answer_wf : match raw_label with
              | RS.RAnswer out => search_state_wf out
              | _ => True
              end
}.

(** Готовность нужна только для живой конфигурации. *)
Definition configuration_ready (c : RS.configuration) : Prop :=
  match c with RS.RStop => True | RS.RRunning t => RS.future_ready t end.

(** Следующая конфигурация готова; только живой преемник требует переноса
    инварианта. *)
Lemma next_configuration_ready : forall t l c,
    RS.future_ready t -> RS.step t l c -> configuration_ready c.
Proof.
  intros t l [|u] Ready Step.
  - exact I.
  - exact (RS.future_ready_after t l u Ready Step).
Qed.

(** Точный префикс состоит только из переходов [RS.step]. Он заканчивается
    либо на остановке при любом остатке бюджета, либо на живом узле при
    нулевом остатке. Каждая записанная метка расходует единицу бюджета. *)
Inductive exact_rule_prefix :
    nat -> RS.configuration -> list RS.label -> prefix_status -> Prop :=
| Prefix_stopped : forall fuel,
    exact_rule_prefix fuel RS.RStop [] Stopped
| Prefix_exhausted : forall t,
    exact_rule_prefix 0 (RS.RRunning t) [] FuelExhausted
 | Prefix_step : forall fuel t lab next labs status,
    RS.step t lab next ->
    exact_rule_prefix fuel next labs status ->
     exact_rule_prefix (S fuel) (RS.RRunning t) (lab :: labs) status.

(** Строим свидетельство точного префикса по убывающему бюджету.
    Завершимость рекурсии обеспечивается непрозрачной [lt_wf], а выбор
    перехода — вычислимым свидетельством шага, не поиском доказательства.
    Остановку проверяем первой, в том числе после последнего шага. *)
Definition run_rule_prefix_certified (fuel : nat) (c : RS.configuration)
    (ready : configuration_ready c) :
    { result : prefix_result certified_label |
      exact_rule_prefix fuel c (map raw_label (prefix_events result))
        (prefix_end result) }.
Proof.
  revert c ready.
  refine (well_founded_induction_type lt_wf
    (fun n => forall c, configuration_ready c ->
      { result : prefix_result certified_label |
        exact_rule_prefix n c (map raw_label (prefix_events result))
          (prefix_end result) }) _ fuel).
  intros k IH [|t] Ready.
  - exists {| prefix_end := Stopped; prefix_events := [] |}. constructor.
  - destruct k as [|k].
    + exists {| prefix_end := FuelExhausted; prefix_events := [] |}.
      constructor.
    + destruct (RS.future_ready_progress t Ready) as [lab [next [Step WF]]].
      destruct (IH k (Nat.lt_succ_diag_r k) next
        (next_configuration_ready t lab next Ready Step)) as [rest Exact].
      exists {| prefix_end := prefix_end rest;
                prefix_events := {| raw_label := lab; answer_wf := WF |} ::
                  prefix_events rest |}.
      cbn. eapply Prefix_step; eassumption.
Defined.

(** Вычислительный интерфейс отбрасывает сертификат всего префикса;
    доказательство корректности одного ответа остаётся доступно наблюдателю. *)
Definition run_rule_prefix (fuel : nat) (c : RS.configuration)
    (ready : configuration_ready c) : prefix_result certified_label :=
  proj1_sig (run_rule_prefix_certified fuel c ready).

(** При готовой начальной конфигурации список содержит по одной внешней
    метке на шаг. [exact_rule_prefix] удостоверяет эти переходы и причину
    окончания, различая остановку и исчерпание бюджета. Теорема не
    удостоверяет семантику ответа и не гарантирует, что бюджета хватит
    до выдачи. *)
Theorem run_rule_prefix_exact : forall fuel c ready,
    let result := run_rule_prefix fuel c ready in
    exact_rule_prefix fuel c (map raw_label (prefix_events result))
      (prefix_end result).
Proof. intros fuel c ready. exact (proj2_sig
  (run_rule_prefix_certified fuel c ready)).
Qed.

(** Старт из корректного листа не требует отдельного доказательства
    готовности его будущих продолжений. *)
Definition run_rule_leaf {B} (fuel : nat) (ctx : RF.context)
    (env : environment B) (level : nat) (g : RF.goal B) (s : state)
    (wf : RS.leaf_wf ctx env level g s) : prefix_result certified_label :=
  run_rule_prefix fuel (RS.RRunning (RS.RLeaf ctx env level g s))
    (RuleSearchInvariants.leaf_future_ready B ctx env level g s wf).

(** Наблюдение различает все виды внешних событий; содержимое ответа
    выбирает вызывающая сторона. *)
Inductive observed_label (A : Type) :=
| ObservedTick
| ObservedDeadEnd
| ObservedAnswer (value : A)
| ObservedPrepareReject.

Arguments ObservedTick {A}.
Arguments ObservedDeadEnd {A}.
Arguments ObservedAnswer {A} _.
Arguments ObservedPrepareReject {A}.

(** Наблюдатель получает доказательство корректности именно того состояния,
    которое выдал поиск. Повторного исполнения переходов нет. *)
Definition observe_rule_label {A}
    (observe : forall out, search_state_wf out -> A)
    (event : certified_label) : observed_label A :=
  match raw_label event as lab return
    (match lab with RS.RAnswer out => search_state_wf out | _ => True end) ->
      observed_label A with
  | RS.RTick => fun _ => ObservedTick
  | RS.RDeadEnd => fun _ => ObservedDeadEnd
  | RS.RAnswer out => fun wf => ObservedAnswer (observe out wf)
  | RS.RPrepareReject => fun _ => ObservedPrepareReject
  end (answer_wf event).

(** Проекция меняет лишь содержимое ответов, не удаляя событий и не меняя
    границы исполненного префикса. *)
Definition observe_rule_prefix {A}
    (observe : forall out, search_state_wf out -> A)
    (result : prefix_result certified_label)
    : prefix_result (observed_label A) :=
  {| prefix_end := prefix_end result;
     prefix_events := map (observe_rule_label observe) (prefix_events result) |}.
