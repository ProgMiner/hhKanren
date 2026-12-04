Require Import Terms Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas Pure.PureSemanticsSolution
  Pure.Search.PureSearchInvariants Pure.Search.PureSearchCompleteness.

(** * Покрытие Rule-ответа по открытой семантической полноте Pure *)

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
    такой модели [rho] построение [fun x => subst_logical rho (P x)] по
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
