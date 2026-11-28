From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Streams Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearchInvariants Pure.Search.PureSearchCompleteness
  Pure.Search.PureSearchFairness Pure.Search.PureSearchLifting
  Pure.Search.PureSearchFactorization.

(** * Покрытие моделей хранилища одним чистым ответом

    Применим общую лемму [answer_coverage_below] к ответу, который
    представляет каноническую нормальную подстановку Rule-хранилища.
    Такой чистый ответ получим из семантической полноты поиска или из
    равномерного вывода. Покрываются модели только этого хранилища и
    только ниже указанной границы. *)

(** ** Условная связка с открытой семантической полнотой поиска

    Теперь применим лемму к каноническому решению Rule-ответа. Состояния
    разделены: [s] — исходный лист чистого поиска, [rule_out] — Rule-ответ с
    хранилищем [R = store rule_out], каноническая подстановка [sigma] берётся
    именно из [R]. Все корректные условия предъявлены явно и имеют
    семантическое содержание:

    - [leaf_wf d e level g s] — локальная корректность исходного листа;
    - [scoped_store (store rule_out)] — корректность хранилища Rule-ответа;
    - [scoped_instance sigma] и [store_model sigma (store s)] — каноническая
      подстановка является scoped-решением и моделирует входное хранилище
       (каноническая подстановка моделирует [R], но для переноса на [store s]
       нужна дополнительная связь между хранилищами);
    - [open_solution_valid d e g sigma] — именно семантическая общезначимость
      преобразованной чистой секвенции в решении [sigma], а не корректность
      какого-либо правила вывода;
    - [executes (Running (Leaf d e level g s)) tr] — исполнение поиска.

    Тогда существует один чистый ответ [pure_out], покрывающий все
    scoped-модели хранилища [R] на исходной границе [next_id s]: для каждой
    такой модели [rho] построение [fun x => instance rho (P x)] по
    существующему остатку [P] канонического решения даёт представление
    [represents_below]. *)
Theorem open_answer_coverage : forall B d (e : environment B)
    level (g : goal B) s rule_out
    (S : store_normalizes (store rule_out)) tr,
  leaf_wf d e level g s ->
  scoped_store (store rule_out) ->
  let sigma := normal_substitution (store rule_out) S in
  scoped_instance sigma ->
  store_model sigma (store s) ->
  open_solution_valid d e g sigma ->
  executes (Running (Leaf d e level g s)) tr ->
  exists pure_out, in_stream (Answer pure_out) tr /\
    forall rho, scoped_instance rho -> store_model rho (store rule_out) ->
      represents_below (next_id s) rho pure_out.
Proof.
  intros B d e level g s rule_out S tr W Scoped sigma SC M Valid Ex.
  (** Открытая семантическая полнота исходного листа даёт чистый ответ,
      представляющий каноническое решение на исходной границе, с
      существующим остатком [P]. *)
  destruct (pure_search_completeness B d e level g s sigma tr
    W M SC Valid Ex) as [pure_out [In [P [PSC [PM RepP]]]]].
  exists pure_out; split; [exact In|].
  intros rho RSC RM.
  (** Алгебраическая лемма переносит представление на каждую scoped-модель
      хранилища [R] с тем же остатком [P], скомпонованным с [rho]. *)
  exact (answer_coverage_below rule_out pure_out S (next_id s)
    Scoped (ex_intro _ P (conj PSC (conj PM RepP))) rho RSC RM).
Qed.

(** ** Покрытие из равномерного вывода на повышенной границе

    Требуется именно равномерный вывод исходной чистой секвенции после
    применения канонической подстановки выходного хранилища; существование
    Rule-ответа и его корректность здесь не предполагаются. Граница вывода
    [n] может быть произвольной, если она не меньше исходного счётчика.
    Поиск сначала запускается с повышенным счётчиком, после чего факторизация
    переносит найденный ответ в заданное исходное исполнение. Расширение
    хранилища обеспечивает, что каноническая подстановка моделирует вход. *)
Theorem uniform_answer_coverage : forall B d (e : environment B)
    level (g : goal B) s rule_out
    (S : store_normalizes (store rule_out)) n tr,
  leaf_wf d e level g s ->
  scoped_store (store rule_out) ->
  lookup_extends (store s) (store rule_out) ->
  next_id s <= n ->
  let sigma := normal_substitution (store rule_out) S in
  uniform n level (solution_context sigma d) B
    (solution_environment sigma e) (solution_goal sigma g) ->
  executes (Running (Leaf d e level g s)) tr ->
  exists pure_out, in_stream (Answer pure_out) tr /\
    forall rho, scoped_instance rho -> store_model rho (store rule_out) ->
      represents_below (next_id s) rho pure_out.
Proof.
  intros B d e level g s rule_out S n tr W Scoped Ext Bound sigma U Ex.
  assert (SC : scoped_instance sigma).
  { unfold sigma. intros x.
    destruct (scoped_store_normal_forms (store rule_out) Scoped S x)
      as [u [N U']].
    pose proof (normal_deterministic (store rule_out) (LVar x)
      (normal_substitution (store rule_out) S x) u
      (normal_substitution_correct (store rule_out) S x) N) as E.
    now rewrite E. }
  assert (M : store_model sigma (store s)).
  { eapply store_model_restrict; [exact Ext|].
    unfold sigma. apply normal_substitution_is_model. }
  assert (W' : leaf_wf d e level g (open_raise_state s n)).
  { now apply open_raise_leaf_wf. }
  destruct (structural_execution_exists _ _
    (@leaf_structural_initial B d e level g (open_raise_state s n) W'))
    as [raised_tr RaisedEx].
  destruct (uniform_search_lifting B d e level g (open_raise_state s n)
    sigma raised_tr W' M SC U RaisedEx) as [raised [In Rep]].
  destruct (search_raised_factorization B d e level g s n tr raised_tr
    sigma raised Bound W Ex RaisedEx In Rep) as [pure_out [In' Rep']].
  exists pure_out; split; [exact In'|].
  exact (answer_coverage_below rule_out pure_out S (next_id s) Scoped Rep').
Qed.
