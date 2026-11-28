From Stdlib Require Import List.
Require Import Terms Store Streams
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Rule.Search.RuleSearch Rule.Search.RuleSearchSoundness
  Rule.Search.RuleSearchRepresentedSemantic
  HM.Program.HMProgram HM.Declarative.HMDeclarativeEncoding
  HM.Lexical.HMLexical
  HM.Theorem.HMTheoremProgramCompleteness
  HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeKripke
  HM.Declarative.HMDeclarativeTypeCodec
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeContext
  HM.Declarative.Completeness.HMDeclarativeCompletenessCertificate.
Require Import HM.Lexical.HMLexicalSuppliedFrames.

(** * Итог: корректность и полнота открытого запроса HM

    Исходные [env], [e] и [t] — произвольные runtime-термы, не обязательно
    ground. Предоставленные кадры [local], их ключи [keys] и декларативное
    окружение [gamma] — отдельные параметры. Подстановка [rho] одновременно
    раскрывает список ключей, выражение и тип, а также применяется к кадрам.
    Экземпляры списка и кадров должны представлять [gamma]; теоремы
    не утверждают, что поиск сам строит это окружение.

    Корректность отдельного представляющего ответа использует общую
    семантическую корректность Rule. Для полноты и итоговых эквивалентностей
    соединяем [hm_open_context_kripke_iff_declarative_instance] и
    [hm_kripke_valid_iff_represented_answer] через общезначимость
    решённой секвенции и условие сорта результата. Исходная цель атомарна;
    внешний телескоп [forall] разбирается в отдельном модуле. *)

(** Одного фактического ответа достаточно для типизации представляемого
    экземпляра запроса. Применяется общая корректность Rule, поэтому не
    требуются ни инвариант HM, ни полнота поиска, ни сведения о других
    ответах. Условия представимости и сорта характеризуют декодирование,
    а не ограничивают шаги самого поиска. Типовые жёсткие листья в схеме
    и результате могут совпадать с eigen-ключами лексических кадров. *)
Theorem hm_open_context_represented_answer_declarative :
  forall local (env e t : runtime_term) gamma T keys level s rho out tr,
  hm_open_context_representation rho env local gamma keys ->
  Terms.instance rho t = hm_open_eigen_encode_type T ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
    (local ++ hm_context) closed_environment level (typeof e env t) s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  represents_below (next_id s) rho out ->
  exists E, Terms.instance rho e = encode_expr E /\ hm_has_type gamma E T.
Proof.
  intros local env e t gamma T keys level s rho out tr
    Rep TypeEq Root Run Occurs Represents.
  apply (proj1 (hm_open_context_kripke_equivalence local env e t rho gamma T
    keys Rep TypeEq)).
  eapply rule_represented_answer_open_valid; eassumption.
Qed.

(** Сортированный представляемый ответ декодируется без заранее заданного
    декларативного типа. *)
Corollary hm_open_context_sorted_answer_declarative :
  forall local (env e t : runtime_term) gamma keys level s rho out tr,
  hm_open_context_representation rho env local gamma keys ->
  hm_type_code (fun _ => True) (Terms.instance rho t) ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
    (local ++ hm_context) closed_environment level (typeof e env t) s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  represents_below (next_id s) rho out ->
  exists E T, Terms.instance rho e = encode_expr E /\
    Terms.instance rho t = hm_open_eigen_encode_type T /\ hm_has_type gamma E T.
Proof.
  intros local env e t gamma keys level s rho out tr Rep Sort Root Run
    Occurs Represents.
  destruct (hm_open_eigen_decode_type _ Sort) as [T TypeEq].
  destruct (hm_open_context_represented_answer_declarative local env e t gamma
    T keys level s rho out tr Rep TypeEq Root Run Occurs Represents)
    as [E [Expr Typed]].
  now exists E, T.
Qed.

(** Итоговая форма не требует заранее задать ни декларативное выражение,
    ни HM-тип: они существуют ровно тогда, когда экземпляр результата
    сортирован и в каждом исполнении есть представляющий [rho] ответ. *)
Theorem hm_open_context_instance_iff_answer :
  forall local (env e t : runtime_term) gamma keys level s
    (N : store_normalizes (store s)) rho,
  hm_supplied_frames keys local ->
  hm_open_context_representation rho env local gamma keys ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  ((exists E T, Terms.instance rho e = encode_expr E /\
    Terms.instance rho t = hm_open_eigen_encode_type T /\ hm_has_type gamma E T)
   <->
   hm_type_code (fun _ => True) (Terms.instance rho t) /\
   forall tr, RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
     (local ++ hm_context) closed_environment level (typeof e env t) s)) tr ->
   exists out, in_stream (RuleSearch.RAnswer out) tr /\
     represents_below (next_id s) rho out).
Proof.
   intros local env e t gamma keys level s N rho Stack Rep Root Model
    Scoped.
  rewrite <- (hm_open_context_kripke_iff_declarative_instance
    local env e t rho gamma keys Rep).
  now rewrite (hm_kripke_valid_iff_represented_answer local e env t keys level s
     N rho Stack (proj1 Rep) Root Model Scoped).
Qed.
