From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.Search.RuleSearch
  Rule.Preparation.RulePreparation Rule.RuleInstantiation
  Rule.Preparation.RulePreparationDerive
  Rule.MatchingSyntax.RuleMatchingSyntax
  HM.Program.HMProgram.
Require TermBinders.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RP := RulePreparation.
Module RI := RuleInstantiation.
Module MS := RuleMatchingSyntax.
Module RD := RulePreparationDerive.

(** * Проверки синтаксиса и первых шагов программы HM

    Примеры ниже не утверждают типизируемость или нетипизируемость:
    проверяется конкретная программа и конечный шаг настоящего поиска.
    Полноценные трассы ответов и эквивалентность HM остаются отдельной задачей. *)

(** Закрытое выражение [λx.x]. *)
Definition identity : runtime_term := hlam (hvar hzero).
(** Закрытое выражение [λx.λy.x]. *)
Definition constant_function : runtime_term :=
  hlam (hlam (hvar (hsucc hzero))).
(** Закрытое выражение [λf.λx.f x]. *)
Definition apply_function : runtime_term :=
  hlam (hlam (happ (hvar (hsucc hzero)) (hvar hzero))).
(** Полиморфное использование локального тождества для [int] и [bool]. *)
Definition polymorphic_identity : runtime_term :=
  hlet identity (hpair (happ (hvar hzero) hint)
                       (happ (hvar hzero) hbool)).
(** Вложенное связывание, в котором внутренний индекс скрывает внешний. *)
Definition shadowed_identity : runtime_term :=
  hlet identity (hlet hbool (hvar hzero)).
(** Некорректное использование мономорфного параметра на двух типах. *)
Definition monomorphic_parameter : runtime_term :=
  hlam (hpair (happ (hvar hzero) hint) (happ (hvar hzero) hbool)).
(** Самоприменение, для которого необходим occurs check. *)
Definition self_application : runtime_term :=
  hlam (happ (hvar hzero) (hvar hzero)).

(** В программе представлены все девять клауз. *)
Example program_clause_count : length hm_program = 9.
Proof. reflexivity. Qed.

(** Программа не содержит свободных логических или eigen-переменных:
    связанные имена представлены типизированными индексами. *)
Example program_closed :
  Forall (RF.clause_wf 0 0) hm_program.
Proof. repeat constructor; simpl; repeat split; exact I. Qed.

(** Непосредственная проверка устройства связующего [let], включая различие
    переменной типа запроса и связанного параметра forward-формулы. *)
Example let_clause_exact :
  type_let =
  RF.DForall (RF.DForall (RF.DForall (RF.DForall
    (RF.DImplies
      (RF.GForall (RF.GExists
        (RF.GRule (typeof v5 v3 v0) 1
          (typeof v6 v4 v0) (binding_fact v2 v0)
          (typeof v4 (hcons v1 v3) v2))))
      hm_typeof (args3 (hlet v3 v2) v1 v0))))).
Proof. reflexivity. Qed.

(** Состояние для наблюдения первого шага [rule] в конкретном [let]. *)
Definition hm_test_state : state :=
  {| store := StoreImpl.empty; next_id := 2 |}.
(** Запрос для значения [λx.x] с ещё неизвестным типом. *)
Definition hm_test_query : RF.goal Empty_set :=
  typeof identity hnil (LVar (1, 1)).
(** Посылка исходной forward-формулы с одним связанным типом. *)
Definition hm_test_premise : RF.goal (option Empty_set) :=
  typeof (hlam (hvar hzero)) hnil v0.
(** Заключение связывает eigen-имя нового [let] с этим типом. *)
Definition hm_test_conclusion : RF.clause (option Empty_set) :=
  binding_fact (EVar (0, 1)) v0.
(** Продолжение типизирует тело в расширенном окружении. *)
Definition hm_test_continuation : RF.goal Empty_set :=
  typeof (hvar hzero) (hcons (EVar (0, 1)) hnil) tint.
(** Инстанция фактического узла [GRule] из клаузы [let]. *)
Definition hm_test_rule : RF.goal Empty_set :=
  RF.GRule hm_test_query 1 hm_test_premise hm_test_conclusion
    hm_test_continuation.

(** Поиск действительно переходит от узла [GRule] к подготовке именно
    этой посылки и заключения; это не тест полного ответа типизации. *)
Example let_rule_enters_preparation :
  RS.step (RS.RLeaf [] closed_environment 1 hm_test_rule hm_test_state)
    RS.RTick
    (RS.RRunning (RS.RPrepare [] closed_environment 1 hm_test_query 1
      hm_test_premise hm_test_conclusion hm_test_continuation hm_test_state)).
Proof. apply RS.Step_rule_enter. Qed.

(** Пустое хранилище нормализуемо независимо от имён переменных. *)
Lemma hm_empty_normalizes : store_normalizes StoreImpl.empty.
Proof.
  intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** В пустом хранилище нормальная форма совпадает с исходным термом. *)
Lemma hm_empty_normal_form : forall (S : store_normalizes StoreImpl.empty) t,
  normal_form StoreImpl.empty S t = t.
Proof.
  intros S t. apply normal_iff_normal_form.
  apply unbound_normal_self. intros x H. apply StoreImpl.lookup_empty.
Qed.

(** Нормализация терма формулы не меняет его в пустом хранилище. *)
Lemma hm_empty_norm_term : forall (S : store_normalizes StoreImpl.empty)
    B (t : term B), RP.norm_term StoreImpl.empty S t = t.
Proof.
  intros S B t. unfold RP.norm_term.
  induction t as [x|x|b|c|a IHa b IHb]; cbn [Terms.solution_term].
  - unfold normal_substitution. rewrite hm_empty_normal_form. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** После выделения параметра forward-формулы счётчик увеличивается на один. *)
Definition hm_prepared_state : state :=
  {| store := StoreImpl.empty; next_id := 3 |}.
(** Одностороннее сопоставление связывает только собственный параметр правила. *)
Definition hm_match_store : StoreImpl.t :=
  StoreImpl.set (2, 1) (LVar (1, 1)) StoreImpl.empty.
(** Открытая посылка содержит выделенную свежую переменную типа. *)
Definition hm_open_premise : RF.goal Empty_set :=
  typeof identity hnil (LVar (2, 1)).
(** Открытое заключение связывает то же свежее имя с именем let. *)
Definition hm_open_conclusion : RF.clause Empty_set :=
  binding_fact (EVar (0, 1)) (LVar (2, 1)).

(** Фактический matcher принимает посылку HM и возвращает точную подстановку
    единственного параметра forward-формулы, не связывая переменную запроса. *)
Lemma hm_let_prepare_exact :
  RP.prepare 1 hm_test_state hm_empty_normalizes closed_environment
    hm_test_query 1 hm_test_premise hm_test_conclusion =
  Some ([(2, 1)], hm_open_premise, hm_open_conclusion,
    hm_match_store, hm_prepared_state).
Proof.
  unfold RP.prepare.
  cbn [RP.allocate_fresh hm_test_state map fst snd next_id store].
  unfold hm_test_query, hm_test_premise, hm_test_conclusion,
    hm_open_premise, hm_open_conclusion, hm_match_store, hm_prepared_state.
   cbn [RI.open_telescope_goal RI.open_telescope_clause RI.open_layers RI.open_goal
     RI.open_clause RI.rename_open_goal RI.rename_open_clause
     TermBinders.rename_open_term Terms.term_fold RI.binders_pmap RI.lift_pmap].
  unfold RP.match_closed_goals.
    cbn [RP.close_goal RP.subst_binders_goal Terms.term_fold
     RuleInstantiation.sigma_subst_goal].
  unfold typeof, binding_fact, identity, hnil, hlam, hvar, hzero, args3,
    hm_typeof, hm_binding, v0.
   cbn [hd RI.open_goal RI.open_clause RI.rename_open_goal RI.rename_open_clause
     TermBinders.rename_open_term Terms.term_fold RI.binders_pmap RI.lift_pmap
     RP.close_goal RP.subst_binders_goal TermBinders.subst_binders_term
     RuleInstantiation.sigma_subst_goal].
   pose proof hm_empty_norm_term as EmptyNorm.
   unfold RP.norm_term in EmptyNorm.
   cbn [RP.norm_goal RI.sigma_subst_goal].
   rewrite !EmptyNorm.
   cbn [lift_runtime Terms.term_fold].
  unfold MS.match_goal_full.
  cbn [MS.build_gpair MS.match_gpair MS.reveal_term MS.match_term_full
    MS.term_to_runtime].
  repeat rewrite StoreImpl.lookup_empty.
  destruct (Nat.eq_dec 0 0) as [_|N]; [|contradiction].
  cbn [MS.match_gpair MS.reveal_term MS.match_term_full MS.term_to_runtime].
  repeat match goal with
    |- context [Nat.eq_dec ?x ?x] =>
      destruct (Nat.eq_dec x x) as [_|N]; [|contradiction]
  end.
  cbn [in_dec variable_eq_dec].
  rewrite StoreImpl.lookup_empty.
  reflexivity.
Qed.

(** Настоящий переход поиска использует вычисленное сопоставление и создаёт
    произведение запроса с продолжением: это ещё не ответ запроса. *)
Example hm_let_prepare_step :
  RS.step
    (RS.RPrepare [] closed_environment 1 hm_test_query 1 hm_test_premise
      hm_test_conclusion hm_test_continuation hm_test_state)
    RS.RTick
    (RS.RRunning
      (RS.RRuleProduct
        (RS.RLeaf [] closed_environment 1 hm_test_query hm_prepared_state)
        {| RS.rr_context := [];
           RS.rr_binders := Empty_set;
           RS.rr_env := closed_environment;
           RS.rr_level := 1;
           RS.rr_query := hm_test_query;
           RS.rr_open_premise := hm_open_premise;
           RS.rr_open_conclusion := hm_open_conclusion;
           RS.rr_fresh := [(2, 1)];
           RS.rr_match_store := hm_match_store;
           RS.rr_continuation := hm_test_continuation |})).
Proof.
  eapply RS.Step_prepare_success with (S := hm_empty_normalizes).
  exact hm_let_prepare_exact.
Qed.

(** Синтетический нормализованный тип значения [λx.x]; свободная переменная
    типа должна стать связанной в производном правиле. *)
Definition hm_let_synthetic_type : runtime_term :=
  tarrow (LVar (1, 1)) (LVar (1, 1)).

(** Нормализованный запрос для изолированной проверки [derive_ctx].
    Это не предъявленный ответ полного поиска [let]. *)
Definition hm_let_synthetic_query : RF.goal Empty_set :=
  typeof identity hnil hm_let_synthetic_type.

(** Сопоставление собственного параметра с нормализованным типом. *)
Definition hm_let_synthetic_match : StoreImpl.t :=
  StoreImpl.set (2, 1) hm_let_synthetic_type StoreImpl.empty.

(** Ожидаемая схема типа тождественной функции для локального имени. *)
Definition hm_let_synthetic_scheme : RF.clause Empty_set :=
  RF.DForall (binding_fact (EVar (0, 1)) (tarrow v0 v0)).

(** На изолированном нормализованном входе с пустым контекстом реальная
    [derive_ctx] обобщает ровно свободную переменную стрелки. *)
Lemma hm_let_synthetic_derive :
  RD.derive_ctx hm_prepared_state hm_empty_normalizes closed_environment
    hm_let_synthetic_query hm_open_premise hm_open_conclusion [(2, 1)]
    hm_let_synthetic_match [] = hm_let_synthetic_scheme.
Proof.
  unfold RD.derive_ctx, RD.derive, store_lookup_instance,
    RD.context_free_support, hm_prepared_state.
   cbn [flat_map store RuleSupport.goal_support_by RuleSupport.clause_support_by
      Terms.term_fold].
  unfold hm_let_synthetic_query, hm_open_premise, hm_open_conclusion,
    hm_let_synthetic_match, hm_let_synthetic_scheme, hm_let_synthetic_type,
    typeof, binding_fact, identity, args3, hnil, hlam, hvar, hzero, tarrow,
    hm_typeof, hm_binding, v0.
   cbn [RD.goal_free_norm RD.clause_free_norm RuleSupport.goal_support_by
     RuleSupport.clause_support_by RuleSupport.term_support_by
     Terms.term_fold apply_bound_env normal_substitution].
  repeat rewrite hm_empty_normal_form.
   cbn [term_logical_support term_fold app Utils.list_minus filter nodup].
  rewrite StoreImpl.lookup_set_eq.
  cbn [filter app nodup RD.sigma_subst_clause solution_term lift_runtime].
  rewrite StoreImpl.lookup_set_eq.
   cbn [RP.norm_clause lift_runtime RuleInstantiation.sigma_subst_clause
     Terms.solution_term normal_substitution].
  repeat rewrite hm_empty_normal_form.
  cbn [in_dec variable_eq_dec Nat.eq_dec].
  unfold normal_substitution.
   repeat rewrite hm_empty_normal_form.
  cbn [lift_runtime RD.close_many RD.close_body RD.closeCen Terms.term_fold
    RD.closeGen option_map RD.fresh_nameD RD.markerN RD.swapRep RD.ms_lift
    RD.peelToOption].
  reflexivity.
Qed.

Print Assumptions program_clause_count.
Print Assumptions program_closed.
Print Assumptions let_clause_exact.
Print Assumptions let_rule_enters_preparation.
Print Assumptions hm_let_prepare_exact.
Print Assumptions hm_let_prepare_step.
Print Assumptions hm_let_synthetic_derive.
