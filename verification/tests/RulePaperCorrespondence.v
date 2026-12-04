From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Rule.RuleFormulas Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RS := RuleSearch.

(** * Отказ подготовки [rule] на несовпадающих формах

    В статье Дитцена и Пфеннинга (ILPS 1991, §3.1, PDF-страница 9)
    общая форма конструкции имеет вид

    [rule G (forall X. GX => DX) K],

    где [G], [GX] и [K] — произвольные цели языка, а [DX] — программная
    формула. Грамматика целей на PDF-странице 3 включает атомы, [true],
    конъюнкцию, дизъюнкцию, [...], [forall] и гипотетическую импликацию.
    Ни в §3.1, ни в непосредственном обсуждении нет ограничения фазы
    сопоставления только атомами, равенствами, [true], [false], [and] и [or].

    Исторический обход бескванторных деревьев вынесен в
    [RulePrepareTreeHistorical]. Действующая подготовка использует
    полный формульный сопоставитель через [match_closed_goals].
    В каждом примере ниже [GTrue] сопоставляется с формулой другого
    внешнего конструктора. Эти вычисления проверяют конкретные отказы;
    они не утверждают, что формулы с кванторами или вложенным [rule]
    вообще не допускаются. *)

(** ** Фиксированные формулы-свидетели *)

(** Запрос формы [exists]. Это корректная цель расширенного языка. *)
Definition paper_existential_query : RF.goal Empty_set :=
  RF.GExists (RF.GTrue : RF.goal (option Empty_set)).

(** Истинный запрос, используемый в остальных примерах. *)
Definition paper_true_query : RF.goal Empty_set := RF.GTrue.

(** Телескоп из нуля связанных имён не меняет тип имён формулы. *)
Definition paper_true_zero : RF.goal (RF.binders 0 Empty_set) :=
  RF.GTrue.

(** Программная формула с нулём связанных имён. *)
Definition paper_conclusion_zero : RF.clause (RF.binders 0 Empty_set) :=
  RF.DAtom 0 (Cst 0).

(** Посылка с одним связанным именем под всеобщим квантором. *)
Definition paper_forall_premise : RF.goal (RF.binders 1 Empty_set) :=
  RF.GForall (RF.GTrue : RF.goal (option (RF.binders 1 Empty_set))).

(** Посылка с одним связанным именем под гипотетической импликацией. *)
Definition paper_implication_premise : RF.goal (RF.binders 1 Empty_set) :=
  RF.GImplies (RF.DAtom 0 (Cst 0) : RF.clause (RF.binders 1 Empty_set))
    RF.GTrue.

(** Заключение с одним связанным именем. *)
Definition paper_conclusion_one : RF.clause (RF.binders 1 Empty_set) :=
  RF.DAtom 0 (Cst 0).

(** Вложенный [rule] как запрос внешнего [rule]. *)
Definition paper_nested_rule_query : RF.goal Empty_set :=
  RF.GRule RF.GTrue 0 paper_true_zero paper_conclusion_zero RF.GTrue.

(** ** Вычислимые отказы подготовки *)

(** Запрос [exists] не совпадает с посылкой [GTrue].
    Отказ вычисляется до запуска подзапроса. *)
Theorem prepare_rejects_existential_query : forall level (s : state)
    (S : store_normalizes (store s)) (env : environment Empty_set),
  RP.prepare level s S env paper_existential_query 0
    paper_true_zero paper_conclusion_zero = None.
Proof.
  intros level s S env.
  unfold RP.prepare.
  simpl.
  reflexivity.
Qed.

(** После открытия телескопа посылка [forall] не совпадает с [GTrue]. *)
Theorem prepare_rejects_forall_premise : forall level (s : state)
    (S : store_normalizes (store s)) (env : environment Empty_set),
  RP.prepare level s S env paper_true_query 1
    paper_forall_premise paper_conclusion_one = None.
Proof.
  intros level s S env.
  unfold RP.prepare.
  simpl.
  reflexivity.
Qed.

(** Посылка [D => G] не совпадает с [GTrue]. *)
Theorem prepare_rejects_implication_premise : forall level (s : state)
    (S : store_normalizes (store s)) (env : environment Empty_set),
  RP.prepare level s S env paper_true_query 1
    paper_implication_premise paper_conclusion_one = None.
Proof.
  intros level s S env.
  unfold RP.prepare.
  simpl.
  reflexivity.
Qed.

(** Вложенный [rule] в запросе не совпадает с посылкой [GTrue]. *)
Theorem prepare_rejects_nested_rule_query : forall level (s : state)
    (S : store_normalizes (store s)) (env : environment Empty_set),
  RP.prepare level s S env paper_nested_rule_query 0
    paper_true_zero paper_conclusion_zero = None.
Proof.
  intros level s S env.
  unfold RP.prepare.
  simpl.
  reflexivity.
Qed.

(** ** Операционное проявление отказа *)

(** Узел подготовки реально порождает метку [RPrepareReject] и останавливается.
    Эта метка означает конечный отказ подготовки, а не семантическую ложность
    правила; отказ относится к указанной паре запроса и посылки.
    Правило перехода применяется к доказанному выше вычислению подготовки. *)
Theorem prepare_reject_step_for_existential_query : forall ctx
    (env : environment Empty_set) level (s : state)
    (S : store_normalizes (store s)) k,
  RS.step (RS.RPrepare ctx env level paper_existential_query 0
    paper_true_zero paper_conclusion_zero k s)
    RS.RPrepareReject RS.RStop.
Proof.
  intros ctx env level s S k.
  eapply RS.Step_prepare_reject with (S := S).
  exact (prepare_rejects_existential_query level s S env).
Qed.

(** Обёртка [prepare_rule] наследует тот же отказ по её определению. *)
Theorem prepare_rule_rejects_existential_query : forall level (s : state)
    (S : store_normalizes (store s)) (env : environment Empty_set) k,
  RP.prepare_rule level s S env
    (RF.GRule paper_existential_query 0 paper_true_zero
      paper_conclusion_zero k) = None.
Proof.
  intros level s S env k.
  unfold RP.prepare_rule.
  simpl.
  exact (prepare_rejects_existential_query level s S env).
Qed.

(** Вычислительные отказы получены раскрытием определений; утверждение о
    переходе дополнительно использует конструктор отношения переходов. *)
