From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module RT := RuleTranslation.
Module SG := RulePreparationSymbolicGeneralization.
Require tests.RuleSymbolicInterfaceExamples.
Require Import Rule.Preparation.RulePreparationSymbolic.
Module SIE := RuleSymbolicInterfaceExamples.
Module SI := RulePreparationSymbolicInterface.
Module RSound := RuleTranslationContext.

(** * Лексический push и выбранная ветвь исходного вывода

    Этот пример не вводит нового сертификата поиска и не опровергает его
    полноту. Он показывает препятствие конкретной индукции по выбранному
    чистому выводу: точный локальный контракт может потребовать изменить
    ветвь дизъюнкции уже внутри запроса вложенного правила.

    Производная здесь используется только внутри продолжения породившего
    её правила. Внешний запрос является самим этим вложенным правилом;
    никакого глобального насыщения или обращения к будущему уровню нет. *)

(** Исходная программа содержит два разных факта предиката [0]. *)
Definition lexical_program : RF.context :=
  [{| RF.closure_binders := Empty_set;
      RF.closure_clause := RF.DAtom 0 (Cst 0);
      RF.closure_env := closed_environment |};
   {| RF.closure_binders := Empty_set;
      RF.closure_clause := RF.DAtom 0 (Cst 1);
      RF.closure_env := closed_environment |}].

(** Внутренний запрос и параметризованные посылка и заключение закона. *)
Definition lexical_query : RF.goal Empty_set := RF.GAtom 0 (Cst 0).
Definition lexical_premise : RF.goal (option Empty_set) :=
  RF.GAtom 0 (BVar None).
Definition lexical_conclusion : RF.clause (option Empty_set) :=
  RF.DAtom 1 (BVar None).

(** Выбранная исходным выводом правая ветвь потребует другой экземпляр
    закона, чем конкретный ответ запроса. *)
Definition lexical_right : RF.goal Empty_set := RF.GAtom 1 (Cst 1).
Definition lexical_continuation : RF.goal Empty_set :=
  RF.GOr RF.GTrue lexical_right.

(** Вложенное правило и внешнее правило, запрашивающее его целиком. *)
Definition lexical_inner : RF.goal Empty_set :=
  RF.GRule lexical_query 1 lexical_premise lexical_conclusion
    lexical_continuation.
Definition lexical_outer : RF.goal Empty_set :=
  RF.GRule lexical_inner 0 lexical_inner (RF.DAtom 2 (Cst 0)) RF.GTrue.

(** Открытый образец и реальный результат сопоставления свежего имени. *)
Definition lexical_open_premise : RF.goal Empty_set :=
  RF.GAtom 0 (LVar (0, 0)).
Definition lexical_open_conclusion : RF.clause Empty_set :=
  RF.DAtom 1 (LVar (0, 0)).
Definition lexical_matching :=
  StoreImpl.set (0, 0) (Cst 0) StoreImpl.empty.

(** Полный matcher действительно связывает свежее имя с аргументом
    внутреннего запроса; входное тождественное решение scoped. *)
Lemma lexical_inner_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    lexical_query 1 lexical_premise lexical_conclusion =
  Some ([(0, 0)], lexical_open_premise, lexical_open_conclusion,
    lexical_matching).
Proof.
  unfold symbolic_prepare, lexical_query, lexical_premise,
    lexical_conclusion, lexical_open_premise, lexical_open_conclusion,
    lexical_matching, variable_block.
  cbn. rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** Внешний полный matcher сравнивает синтаксис вложенного правила целиком. *)
Lemma lexical_outer_prepare :
  symbolic_prepare 0 0 (fun x => LVar x) closed_environment
    lexical_inner 0 lexical_inner (RF.DAtom 2 (Cst 0)) =
  Some ([], lexical_inner, RF.DAtom 2 (Cst 0), StoreImpl.empty).
Proof.
  reflexivity.
Qed.

(** Входной и целевой scoped-экземпляры совпадают на всех старых
    идентификаторах всех уровней посредством одной остаточной подстановки. *)
Lemma lexical_scoped_factor :
  scoped_instance (fun x => LVar x) /\
  forall old, SI.symbolic_factor old (fun x => LVar x)
    (fun x => LVar x) (fun x => LVar x).
Proof.
  split; [apply scoped_identity|].
  intros old x Below. reflexivity.
Qed.

(** Точная производная не хранит второй экземпляр закона: получается
    именно факт [1(0)]. *)
Lemma lexical_inner_derived :
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x lexical_matching) closed_environment
    lexical_query lexical_open_premise lexical_open_conclusion [(0, 0)]
    lexical_program = RF.DAtom 1 (Cst 0).
Proof.
  unfold lexical_matching, lexical_query, lexical_open_premise,
    lexical_open_conclusion, lexical_program.
  cbv beta zeta delta [SG.symbolic_derived].
  cbn [filter SG.RD.sigma_subst_clause solution_term].
  repeat rewrite StoreImpl.lookup_set_eq.
  vm_compute. reflexivity.
Qed.

(** Реальный локальный контракт внутреннего правила выполнен для любого
    контекста, а не только для контекста данного примера. Он обеспечивает
    продолжение посредством левой ветви и не сохраняет выбранную правую. *)
Lemma lexical_inner_local :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule lexical_query 1 lexical_premise lexical_conclusion
    lexical_continuation ctx env old level.
Proof.
  intros ctx env old level.
  unfold local_symbolic_rule, lexical_continuation.
  intros initial vs a' d' matching Initial Prepare bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  cbn zeta. simpl. apply U_or_l. constructor.
Qed.

(** Локальный контракт внешнего правила также выполнен во всех контекстах;
    вложенное правило остаётся полным синтаксисом его запроса и образца. *)
Lemma lexical_outer_local :
  forall ctx (env : environment Empty_set) old level,
  local_symbolic_rule lexical_inner 0 lexical_inner (RF.DAtom 2 (Cst 0))
    RF.GTrue ctx env old level.
Proof.
  intros ctx env old level.
  unfold local_symbolic_rule.
  intros initial vs a' d' matching Initial Prepare bound target query_solution
    residual Target Query Residual InitialFactor TargetFactor QueryProof LawProof.
  cbn zeta. simpl. constructor.
Qed.

(** Оба вызова достижимы в фактическом символическом замыкании исходной
    задачи: внутренний вызов находится непосредственно в запросе внешнего. *)
Lemma lexical_rules_reachable :
  symbolic_reachable lexical_outer lexical_program
    (Symbolic_goal Empty_set lexical_outer) /\
  symbolic_reachable lexical_outer lexical_program
    (Symbolic_goal Empty_set lexical_inner).
Proof.
  split; [apply Reach_root|].
  unfold lexical_outer.
  eapply Reach_child; [apply Reach_root|apply Child_rule_query].
Qed.

(** Исходный чистый вывод внутреннего правила выбирает именно правую
    ветвь: закон специализируется на [1], хотя запрос задан для [0]. *)
Lemma lexical_inner_selected_source :
  uniform 0 0 (RSound.translate_context lexical_program) Empty_set
    closed_environment (RT.translate_goal lexical_query) /\
  uniform 0 0
    (SIE.counterexample_law :: RSound.translate_context lexical_program)
    Empty_set closed_environment (RT.translate_goal lexical_right).
Proof.
  split.
  - exact SIE.counterexample_query_succeeds.
  - exact SIE.counterexample_law_applies.
Qed.

(** Следовательно, существует исходный чистый вывод внешнего правила,
    в запросе которого реально выбрана указанная правая ветвь. *)
Lemma lexical_outer_selected_source :
  uniform 0 0 (RSound.translate_context lexical_program) Empty_set
    closed_environment (RT.translate_goal lexical_outer).
Proof.
  unfold lexical_outer. simpl.
  apply U_and.
  - unfold lexical_inner. simpl. apply U_and.
    + exact (proj1 lexical_inner_selected_source).
    + apply U_implies. unfold lexical_continuation. simpl.
      apply U_or_r. exact (proj2 lexical_inner_selected_source).
  - apply U_implies. constructor.
Qed.

(** Push добавляет только точную производную внутреннего правила к его
    исходному лексическому контексту. *)
Definition lexical_derived_closure : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := SG.symbolic_derived (fun x => LVar x)
       (fun x => StoreImpl.lookup x lexical_matching) closed_environment
       lexical_query lexical_open_premise lexical_open_conclusion [(0, 0)]
       lexical_program;
     RF.closure_env := closed_environment |}.

(** После выделения идентификатора [0] pushed-контекст корректен при новой
    границе [1]; свободных имён в рассматриваемом результате нет. *)
Lemma lexical_pushed_context_wf :
  RF.context_wf 1 0 (lexical_derived_closure :: lexical_program).
Proof.
  unfold lexical_derived_closure. rewrite lexical_inner_derived.
  unfold lexical_program, RF.context_wf.
  constructor; [simpl; split; [intros []|exact I]|].
  constructor; [simpl; split; [intros []|exact I]|].
  constructor; [simpl; split; [intros []|exact I]|].
  constructor.
Qed.

(** В этом корректном pushed-контексте выбранная правая ветвь недоказуема
    даже в чистой системе. Поэтому любая лексическая семантика, корректная
    относительно [uniform], также не может её сохранить. *)
Lemma lexical_pushed_right_impossible :
  ~ uniform 0 0
      (RSound.translate_context (lexical_derived_closure :: lexical_program))
      Empty_set closed_environment (RT.translate_goal lexical_right).
Proof.
  unfold lexical_derived_closure. rewrite lexical_inner_derived.
  exact SIE.counterexample_derived_insufficient.
Qed.

(** Однако всё продолжение выводится на том же стеке по левой ветви.
    Контракт не противоречив и не утверждает несуществование LFP-доказательства. *)
Lemma lexical_pushed_continuation :
  uniform 0 0
    (RSound.translate_context (lexical_derived_closure :: lexical_program))
    Empty_set closed_environment (RT.translate_goal lexical_continuation).
Proof.
  unfold lexical_continuation. simpl. apply U_or_l. constructor.
Qed.
