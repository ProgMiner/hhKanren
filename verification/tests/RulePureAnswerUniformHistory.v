From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformRenaming Pure.Uniform.PureUniformTransport
  Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchStepDeterminism.

Module PF := PureFormulas.
Module PS := PureSearch.
Module PI := PureSearchInvariants.
Require Import Pure.Search.PureSearchAnswerUniform.

(** * Исторические локальные случаи чистого поиска

    Локальные обёртки и частные случаи сохранены отдельно от основного
    доказательства. Общий вывод ответов построен в [RuleReductionSyntacticUniformReduction]. *)

(** Введение импликации: вывод тела в расширенном контексте. *)
Lemma uniform_implies_intro : forall n level d B (e : environment B)
    (c : PF.clause B) (g : PF.goal B),
  uniform n level
    ({| PF.closure_binders := B; PF.closure_clause := c;
        PF.closure_env := e |} :: d) B e g ->
  uniform n level d B e (PF.GImplies c g).
Proof. intros; now apply U_implies. Qed.

(** Введение конъюнкции: нужны оба вывода. *)
Lemma uniform_and_intro : forall n level d B (e : environment B)
    (a b : PF.goal B),
  uniform n level d B e a -> uniform n level d B e b ->
  uniform n level d B e (PF.GAnd a b).
Proof. intros; now apply U_and. Qed.

(** Введение дизъюнкции: достаточно одной из ветвей. *)
Lemma uniform_or_l_intro : forall n level d B (e : environment B)
    (a b : PF.goal B),
  uniform n level d B e a -> uniform n level d B e (PF.GOr a b).
Proof. intros; now apply U_or_l. Qed.

(** Введение дизъюнкции по правой ветви. *)
Lemma uniform_or_r_intro : forall n level d B (e : environment B)
    (a b : PF.goal B),
  uniform n level d B e b -> uniform n level d B e (PF.GOr a b).
Proof. intros; now apply U_or_r. Qed.

(** Введение существования: выбранный свидетель должен быть допустимым
    [proof_term], тело выводится в расширенном окружении. *)
Lemma uniform_exists_intro : forall n level d B (e : environment B)
    (g : PF.goal (option B)) (t : runtime_term),
  proof_term n level t ->
  uniform n level d (option B) (extend_environment t e) g ->
  uniform n level d B e (PF.GExists g).
Proof. intros n level d B e g t P U. now apply U_exists with (t := t). Qed.

(** Введение всеобщности: собственная корректность секвенции передаётся явно,
    тело выводится на следующем уровне и с увеличенной границей. *)
Lemma uniform_forall_intro : forall n level d B (e : environment B)
    (g : PF.goal (option B)),
  context_wf n level d -> environment_wf n level e ->
  goal_wf n level (PF.GForall g) ->
  uniform (S n) (S level) d (option B)
    (extend_environment (EVar (n, S level)) e) g ->
  uniform n level d B e (PF.GForall g).
Proof. intros; now apply U_forall. Qed.

(** Введение атома: выбранное замыкание контекста и обратный вывод по нему. *)
Lemma uniform_atom_intro : forall n level d B (e : environment B)
    (p : nat) (t : term B) (c : PF.closure),
  In c d ->
  uniform_back n level d (PF.closure_binders c) (PF.closure_env c)
    (PF.closure_clause c) p (instantiate e t) ->
  uniform n level d B e (PF.GAtom p t).
Proof. intros n level d B e p t c I U. now apply U_atom with (c := c). Qed.

(** Введение правила обратного вывода: совпадение головы и вывод тела. *)
Lemma uniform_back_rule_intro : forall n level d B (e : environment B)
    (g : PF.goal B) (p : nat) (head : term B) (t : runtime_term),
  instantiate e head = t -> uniform n level d B e g ->
  uniform_back n level d B e (PF.DImplies g p head) p t.
Proof. intros; now apply UB_rule. Qed.

(** Введение конъюнкции программных формул в обратном выводе (левая и правая
    компоненты). *)
Lemma uniform_back_and_l_intro : forall n level d B (e : environment B)
    (a b : PF.clause B) (p : nat) (t : runtime_term),
  uniform_back n level d B e a p t ->
  uniform_back n level d B e (PF.DAnd a b) p t.
Proof. intros; now apply UB_and_l. Qed.

(** Правая компонента конъюнкции программных формул. *)
Lemma uniform_back_and_r_intro : forall n level d B (e : environment B)
    (a b : PF.clause B) (p : nat) (t : runtime_term),
  uniform_back n level d B e b p t ->
  uniform_back n level d B e (PF.DAnd a b) p t.
Proof. intros; now apply UB_and_r. Qed.

(** Введение всеобщей программной формулы: специализация допустимым
    свидетелем. *)
Lemma uniform_back_forall_intro : forall n level d B (e : environment B)
    (c : PF.clause (option B)) (p : nat) (t : runtime_term)
    (witness : runtime_term),
  proof_term n level witness ->
  uniform_back n level d (option B) (extend_environment witness e) c p t ->
  uniform_back n level d B e (PF.DForall c) p t.
Proof.
  intros n level d B e c p t witness P U.
  now apply UB_forall with (witness := witness).
Qed.


(** Истина: вывод [U_true] не требует посылок. *)
Theorem leaf_true_uniform : forall B (d : PF.context) (env : environment B)
    (level : nat) (s : state) (S : store_normalizes (store s)),
  uniform (next_id s) level
    (solution_context (normal_substitution (store s) S) d)
    B (solution_environment (normal_substitution (store s) S) env)
    (solution_goal (normal_substitution (store s) S) PF.GTrue).
Proof.
  intros B d env level s S.
  apply U_true.
Qed.


(** Сводная прямая форма: если цель листа и его ответ имеют вид одного из
    двух отвечающих правил, то [uniform]-вывод существует. Это в точности
    «спецификация посылок» обоих правил LTS, без инверсии самого шага. *)
Theorem leaf_rules_uniform : forall B (d : PF.context) (env : environment B)
    (level : nat) (g : PF.goal B) (s out : state)
    (S : store_normalizes (store out)),
  (g = PF.GTrue /\ out = s) \/
  (exists (a b : term B),
      g = PF.GEq a b /\
      unify [(instantiate env a, instantiate env b)] s (Some out)) ->
  uniform (next_id out) level
    (solution_context (normal_substitution (store out) S) d)
    B (solution_environment (normal_substitution (store out) S) env)
    (solution_goal (normal_substitution (store out) S) g).
Proof.
  intros B d env level g s out S [[Eg Eo]|[a [b [Eg U]]]].
  - subst g out. exact (leaf_true_uniform B d env level s S).
  - subst g. exact (leaf_eq_uniform B d env level a b s out S U).
Qed.

(** Форма с гипотезой [PS.step]: технический блокер снят структурным
    графом шага. Вместо инверсии зависимого правила (она давала бы равенства
    [existT] и требовала бы инъективности [existT], то есть [Eqdep]) шаг
    переводится в вычислимый граф [step_graph] из
    [Pure.Search.PureSearchStepDeterminism]. Граф раскрывает зависимые данные
    вместе с исходным листом, поэтому после [destruct] цели [g] никаких
    зависимых равенств не возникает: [simpl] сводит [step_graph] к конкретной
    формуле, из которой читаются ровно посылки правила. *)
Theorem leaf_answer_uniform : forall B (d : PF.context)
    (env : environment B) (level : nat) (g : PF.goal B) (s out : state)
    (next : PS.configuration) (S : store_normalizes (store out)),
  PS.step (PS.Leaf d env level g s) (PS.Answer out) next ->
  uniform (next_id out) level
    (solution_context (normal_substitution (store out) S) d)
    B (solution_environment (normal_substitution (store out) S) env)
    (solution_goal (normal_substitution (store out) S) g).
Proof.
  intros B d env level g s out next S Stp.
  (* шаг -> структурный граф; зависимые данные раскрываются вместе с листом,
     поэтому инверсии с [existT] не требуется *)
  pose proof (step_graph_of_step (PS.Leaf d env level g s) (PS.Answer out)
    next Stp) as G.
  simpl in G.
  destruct g as [p t|B0 u v| | |B0 x y|B0 x y|ex|fa|cl gl]; simpl in G.
  - (* [GAtom]: собственный шаг листа — [Tick], ответа нет *)
    discriminate G.
  - (* [GEq u v]: граф даёт унификацию и ответ *)
    destruct G as [r [U Eq]].
    destruct r as [res|].
    + injection Eq as Eo En. subst out.
      exact (leaf_eq_uniform B0 d env level u v s res S U).
    + discriminate Eq.
  - (* [GTrue]: ответ с состоянием листа *)
    injection G as Eo En. subst out.
    exact (leaf_true_uniform B d env level s S).
  - (* [GFalse]: ответа нет *)
    discriminate G.
  - (* [GAnd]: [Tick] *)
    discriminate G.
  - (* [GOr]: [Tick] *)
    discriminate G.
  - (* [GExists]: [Tick] *)
    discriminate G.
  - (* [GForall]: [Tick] *)
    discriminate G.
  - (* [GImplies]: [Tick] *)
    discriminate G.
Qed.

(** ** 4. Отвечающее правило обратного вывода по факту

    Сопоставление головы факта с целью — снова унификация; синтаксическое
    равенство даёт посылку [UB_fact]. Вместе с [U_atom] это даёт вывод
    атомарной цели (атом восстанавливается как [GAtom p (lift_runtime target)]). *)

Theorem backchain_fact_uniform : forall B (d : PF.context)
    (env : environment B) (level : nat) (p : nat) (head : term B)
    (target : runtime_term) (s out : state)
    (S : store_normalizes (store out)),
  unify [(instantiate env head, target)] s (Some out) ->
  uniform_back (next_id out) level
    (solution_context (normal_substitution (store out) S) d)
    B (solution_environment (normal_substitution (store out) S) env)
    (solution_clause (normal_substitution (store out) S) (PF.DAtom p head))
    p (instance (normal_substitution (store out) S) target).
Proof.
  intros B d env level p head target s out S U.
  apply UB_fact.
  exact (unify_canonical_head_eq B env head target s out S U).
Qed.

(** Атомарная цель, выбранная из контекста: [U_atom] по замыканию,
    построенному решением контекста, и [UB_fact] по факту. Атом
    восстанавливается как [GAtom p (lift_runtime target)]: его раскрытие в
    решённом окружении — ровно [instance rho target]. *)
Corollary backchain_atom_uniform : forall B (d : PF.context)
    (env : environment B) (level : nat) (p : nat) (head : term B)
    (target : runtime_term) (s out : state)
    (S : store_normalizes (store out)),
  In ({| PF.closure_binders := B; PF.closure_clause := PF.DAtom p head;
        PF.closure_env := env |}) d ->
  unify [(instantiate env head, target)] s (Some out) ->
  uniform (next_id out) level
    (solution_context (normal_substitution (store out) S) d)
    B (solution_environment (normal_substitution (store out) S) env)
    (PF.GAtom p (lift_runtime (instance (normal_substitution (store out) S) target))).
Proof.
  intros B d env level p head target s out S IN U.
  eapply U_atom
    with (c := solution_closure (normal_substitution (store out) S)
      {| PF.closure_binders := B; PF.closure_clause := PF.DAtom p head;
         PF.closure_env := env |}).
  - (* решённое замыкание — образ выбранного: оно лежит в решённом контексте *)
    unfold solution_context. apply in_map. exact IN.
  - rewrite instantiate_lift_runtime.
    exact (backchain_fact_uniform B d env level p head target s out S U).
Qed.

(** Обёртка с гипотезой [PS.step]: тот же приём структурного графа. Ответ
    возможен только при совпадении предиката, и граф даёт унификацию головы с
    целью; [next] определяется как [Stop]. *)
Theorem backchain_answer_uniform : forall B (d : PF.context)
    (env : environment B) (level : nat) (p : nat) (head : term B)
    (target : runtime_term) (s out : state)
    (next : PS.configuration)
    (S : store_normalizes (store out)),
  PS.step (PS.Backchain d env level (PF.DAtom p head) p target s)
    (PS.Answer out) next ->
  uniform_back (next_id out) level
    (solution_context (normal_substitution (store out) S) d)
    B (solution_environment (normal_substitution (store out) S) env)
    (solution_clause (normal_substitution (store out) S) (PF.DAtom p head))
    p (instance (normal_substitution (store out) S) target).
Proof.
  intros B d env level p head target s out next S Stp.
  pose proof (step_graph_of_step
    (PS.Backchain d env level (PF.DAtom p head) p target s) (PS.Answer out)
    next Stp) as G.
  simpl in G.
  destruct (Nat.eq_dec p p) as [E|E]; [|exfalso; apply E; reflexivity].
  simpl in G.
  destruct G as [r [U Eq]].
  destruct r as [res|].
  - injection Eq as Eo En. subst out.
    exact (backchain_fact_uniform B d env level p head target s res S U).
  - discriminate Eq.
Qed.

(** ** 6. Перенос готовых выводов вверх по правилам

    Леммы «введений» (раздел 2) уже дают все локальные композиции; здесь
    сформулированы те шаги, которые не зависят от промежуточных состояний:
    расширение контекста ([Step_implies]) и дизъюнкция. *)

(** Шаг [Step_implies] расширяет контекст: вывод тела поднимается к
    импликации. *)
Corollary uniform_back_implies_step : forall n level d B
    (env : environment B) (cl : PF.clause B) (g : PF.goal B),
  uniform n level
    ({| PF.closure_binders := B; PF.closure_clause := cl;
        PF.closure_env := env |} :: d) B env g ->
  uniform n level d B env (PF.GImplies cl g).
Proof. intros; now apply U_implies. Qed.

(** Дизъюнкция: вывод берётся из той ветви, которая ответила. *)
Corollary uniform_back_or_step : forall n level d B (env : environment B)
    (a b : PF.goal B),
  uniform n level d B env a \/ uniform n level d B env b ->
  uniform n level d B env (PF.GOr a b).
Proof. intros n level d B env a b [U|U]; [now apply U_or_l|now apply U_or_r]. Qed.

(** Проверка оснований сохранённых локальных случаев. *)
Print Assumptions uniform_implies_intro.
Print Assumptions uniform_and_intro.
Print Assumptions uniform_or_l_intro.
Print Assumptions uniform_or_r_intro.
Print Assumptions uniform_exists_intro.
Print Assumptions uniform_forall_intro.
Print Assumptions uniform_atom_intro.
Print Assumptions uniform_back_rule_intro.
Print Assumptions uniform_back_and_l_intro.
Print Assumptions uniform_back_and_r_intro.
Print Assumptions uniform_back_forall_intro.
Print Assumptions leaf_true_uniform.
Print Assumptions leaf_rules_uniform.
Print Assumptions leaf_answer_uniform.
Print Assumptions backchain_fact_uniform.
Print Assumptions backchain_atom_uniform.
Print Assumptions backchain_answer_uniform.
Print Assumptions uniform_back_implies_step.
Print Assumptions uniform_back_or_step.
