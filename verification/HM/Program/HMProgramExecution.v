From Stdlib Require Import Lia.
Require Import Terms Store Substitution.SubstitutionNormal
  Rule.Search.RuleSearch Rule.Search.RuleSearchExecution HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding.

Module RS := RuleSearch.

(** * Ограниченный запрос HM в пустом окружении

    Вход — декларативный синтаксис, а не произвольный терм FOHH.
    Индексы разрешаются в пустом начальном списке имён; выражение со
    свободным индексом не отвергается отдельным анализатором. *)

(** Порт результата занимает единственный зарезервированный идентификатор
    начального состояния, на нулевом уровне. *)
Definition hm_program_port : variable := (0, 0).

(** Начальное хранилище не содержит уравнений, в том числе для порта. *)
Definition hm_program_initial : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Начальная цель использует исходные кодировку и программу HM. *)
Definition hm_program_goal (E : hm_expr) : RF.goal Empty_set :=
  hm_query (encode_expr E) (LVar hm_program_port).

(** Пустое хранилище нормализуется, а код выражения и зарезервированный
    порт корректны на начальной границе. *)
Lemma hm_program_leaf_wf : forall E,
    RS.leaf_wf hm_context closed_environment 0 (hm_program_goal E)
      hm_program_initial.
Proof.
  intro E. split.
  - unfold search_state_wf, hm_program_initial. simpl.
    split; [|split; [apply empty_store_normalizes|]];
      intros x t Lookup; rewrite StoreImpl.lookup_empty in Lookup;
      discriminate.
  - split; [apply hm_raw_program_wf|]. split; [intros []|].
    change (PureFormulas.formula_term_wf 1 0 (encode_expr E) /\
      True /\ (0 < 1 /\ 0 <= 0)).
    split; [apply encode_expr_wf|lia].
Qed.

(** Наблюдаем только нормальную форму порта: хранилище не меняется,
    а остаточные логические переменные не декодируются и не переименуются. *)
Definition hm_program_observe (out : state) (wf : search_state_wf out)
    : runtime_term :=
  NormalFormImplementation.normal_form (store out) (proj1 (proj2 wf))
    (LVar hm_program_port).

(** Возвращает статус и все внешние события; каждое событие ответа содержит
    проекцию на типовой порт, а не декодированный тип Algorithm W. *)
Definition hm_program_run (fuel : nat) (E : hm_expr)
    : prefix_result (observed_label runtime_term) :=
  observe_rule_prefix hm_program_observe
    (run_rule_leaf fuel hm_context closed_environment 0 (hm_program_goal E)
      hm_program_initial (hm_program_leaf_wf E)).
