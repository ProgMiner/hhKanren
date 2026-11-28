From Stdlib Require Import List.
Require Import Terms Store Streams
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Rule.Search.RuleSearch Rule.Search.RuleSearchSoundness
  Rule.Search.RuleSearchRepresentedSemantic
  HM.Program.HMProgram HM.Declarative.HMDeclarativeEncoding
  HM.Positions.HMPositionsIndexed HM.Lexical.HMLexical
  HM.Theorem.HMTheoremProgramCompleteness
  HM.Declarative.HMDeclarativeTyping
  HM.Declarative.Open.HMDeclarativeOpenContextKripke
  HM.Declarative.Open.HMDeclarativeOpenEigen
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeContext
  HM.Declarative.Completeness.HMDeclarativeCompletenessCertificate.

(** * Итог: корректность и полнота открытого запроса HM

    Исходные [env], [e] и [t] — произвольные runtime-термы, не обязательно
    ground. Предоставленные кадры [local], их ключи [keys] и декларативное
    окружение [gamma] — отдельные параметры. Подстановка [rho] одновременно
    раскрывает список ключей, выражение и тип, а также применяется к кадрам.
    Экземпляры списка и кадров должны представлять [gamma]; теоремы
    не утверждают, что поиск сам строит это окружение.

    Корректность отдельного представляющего ответа использует общую
    семантическую корректность Rule. Для полноты и итоговых эквивалентностей
    соединяем [hm_open_context_kripke_equivalence] и
    [hm_kripke_valid_iff_represented_answer] через общезначимость
    решённой секвенции. Исходная цель атомарна; внешний телескоп
    [forall] разбирается в отдельном модуле. *)

(** Решение свободных имён фактного телескопа оставляет его eigen-голову
    буквально неизменной. *)
Local Lemma open_context_supplied_binding : forall B
    (d : RuleFormulas.clause B) key mu,
  hm_decl_eigen_linear key d ->
  hm_supplied_binding key (RulePreparationDerive.sigma_subst_clause mu d).
Proof.
  intros B d. induction d; intros key mu Shape; simpl in *;
    try contradiction.
  - destruct Shape as [-> [typ ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHd.
Qed.

(** Канонические схемы с жёсткими типовыми листьями дают предоставленные
    кадры в порядке ключей; требования свежести листьев нет. *)
Lemma hm_open_context_canonical_supplied_frames : forall gamma keys,
  NoDup keys -> length gamma = length keys ->
  hm_supplied_frames keys (hm_open_context_canonical gamma keys).
Proof.
  intros gamma keys Unique Length. apply hm_supplied_frames_of_stack.
  revert keys Unique Length.
  unfold hm_open_context_canonical.
  induction gamma as [|s rest IH]; intros [|key keys] Unique Length;
    simpl in *; try discriminate.
  - constructor.
  - inversion Unique as [|? ? Fresh Tail]; subst.
    constructor.
    + apply IH; [exact Tail|now injection Length].
    + exact Fresh.
    + apply open_context_supplied_binding, hm_decl_eigen_linear_close_many.
      split; [reflexivity|eexists; reflexivity].
Qed.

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

(** Нормальная подстановка самого ответа в частности представляет себя.
    Если её экземпляр окружения и результирующий тип имеют требуемое
    декларативное представление, выражение декодируется и типизируется. *)
Corollary hm_open_context_normal_answer_declarative :
  forall local (env e t : runtime_term) gamma T keys level s out tr
    (N : store_normalizes (store out)),
  let rho := normal_substitution (store out) N in
  hm_open_context_representation rho env local gamma keys ->
  Terms.instance rho t = hm_open_eigen_encode_type T ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
    (local ++ hm_context) closed_environment level (typeof e env t) s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  exists E, Terms.instance rho e = encode_expr E /\ hm_has_type gamma E T.
Proof.
  intros local env e t gamma T keys level s out tr N rho
    Rep TypeEq Root Run Occurs.
  destruct (represented_answer_state_wf _ _ _ _ _ _ _ _ Root Run Occurs)
    as [_ [_ StoreScoped]].
  eapply hm_open_context_represented_answer_declarative; try eassumption.
  unfold rho. apply model_represents_itself.
  - now apply normal_substitution_scoped.
  - apply normal_substitution_is_model.
Qed.

(** Эквивалентность для предоставленного окружения: подстановка раскрывает
    список ключей и применяется к выражению, типу и схемам. Из состояния
    поиска не требуется заранее читать список; среда, выражение и тип
    могут быть произвольными логическими шаблонами. Порядок клауз в
    фактическом исполнении не обязан совпадать с порядком ключей.
    Подстановка [rho] моделирует исходное хранилище и фиксируется до
    выбора исполнения; ответ может зависеть от него. Для несортированных
    результатов декларативная эквивалентность не утверждается. *)
Theorem hm_open_context_declarative_iff_answer :
  forall local (env e t : runtime_term) gamma T keys level s
    (N : store_normalizes (store s)) rho,
  hm_supplied_frames keys local ->
  hm_open_context_representation rho env local gamma keys ->
  Terms.instance rho t = hm_open_eigen_encode_type T ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  ((exists E, Terms.instance rho e = encode_expr E /\ hm_has_type gamma E T)
   <->
   forall tr, RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
     (local ++ hm_context) closed_environment level (typeof e env t) s)) tr ->
   exists out, in_stream (RuleSearch.RAnswer out) tr /\
     represents_below (next_id s) rho out).
Proof.
   intros local env e t gamma T keys level s N rho Stack
    Rep TypeEq Root Model Scoped.
  rewrite <- (hm_open_context_kripke_equivalence local env e t rho gamma T
    keys Rep TypeEq).
  exact (hm_kripke_valid_iff_represented_answer local e env t keys level s
     N rho Stack (proj1 Rep) Root Model Scoped).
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
