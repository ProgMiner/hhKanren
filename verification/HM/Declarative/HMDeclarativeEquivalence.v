From Stdlib Require Import List.
Require Import Terms Store Streams
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Rule.Search.RuleSearch Rule.Search.RuleSearchSoundness
  Rule.Search.RuleSearchRepresentedSemantic
  HM.Program.HMProgram HM.Declarative.HMDeclarativeEncoding
  HM.Lexical.HMLexical
  HM.Program.HMProgramCompleteness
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

    Общезначимость решённой секвенции — общий член двух эквивалентностей:
    [HMProgramCompleteness] связывает её с поиском, а
    [HMDeclarativeKripke] — при сортированном результате — с типизацией.
    Сначала выделим следствия для одного фактического ответа, затем
    соединим обе эквивалентности для атомарной цели. *)

(** Одного фактического ответа достаточно для типизации представляемого
    экземпляра запроса. Применяется общая корректность Rule, поэтому не
    требуются ни инвариант HM, ни полнота поиска, ни сведения о других
    ответах. Условия представимости и сорта характеризуют декодирование,
    а не ограничивают шаги самого поиска. Типовые жёсткие листья в схеме
    и результате могут совпадать с eigen-ключами лексических кадров. *)
Theorem hm_open_context_represented_answer_declarative :
  forall local (env e t : runtime_term) gamma T keys level s rho out tr,
  hm_open_context_representation rho env local gamma keys ->
  Terms.subst_logical rho t = hm_open_eigen_encode_type T ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
    (local ++ hm_context) closed_environment level (typeof e env t) s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  represents_below (next_id s) rho out ->
  exists E, Terms.subst_logical rho e = encode_expr E /\ hm_has_type gamma E T.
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
  hm_type_code (fun _ => True) (Terms.subst_logical rho t) ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
    (local ++ hm_context) closed_environment level (typeof e env t) s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  represents_below (next_id s) rho out ->
  exists E T, Terms.subst_logical rho e = encode_expr E /\
    Terms.subst_logical rho t = hm_open_eigen_encode_type T /\ hm_has_type gamma E T.
Proof.
  intros local env e t gamma keys level s rho out tr Rep Sort Root Run
    Occurs Represents.
  destruct (hm_open_eigen_decode_type _ Sort) as [T TypeEq].
  destruct (hm_open_context_represented_answer_declarative local env e t gamma
    T keys level s rho out tr Rep TypeEq Root Run Occurs Represents)
    as [E [Expr Typed]].
  now exists E, T.
Qed.

(** Если кадры представляют одно Γ при любой допустимой по уровням
    подстановке, корректный лист с закодированным [E] и явным списком
    ключей позволяет типизировать исправленное чтение фактического ответа.
    Его хранилище нормализуемо, и при любом свидетельстве нормализуемости
    его нормальная подстановка допустима по уровням. Исправляется только
    чтение типового терма: ни само состояние ответа, ни трасса
    не меняются. Сорт неисправленного чтения не предполагается
    и здесь не доказывается. *)
Lemma hm_open_context_actual_answer_repaired :
  forall local E t gamma keys level s out tr,
  (forall rho, scoped_instance rho ->
    hm_open_context_representation rho (hm_names keys) local gamma keys) ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof (encode_expr E) (hm_names keys) t) s ->
  RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
    (local ++ hm_context) closed_environment level
    (typeof (encode_expr E) (hm_names keys) t) s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  exists N : store_normalizes (store out),
    forall N' : store_normalizes (store out),
    let rho := normal_substitution (store out) N' in
    scoped_instance rho /\
    exists A, open_context_repair_type (Terms.subst_logical rho t) =
      hm_open_eigen_encode_type A /\ hm_has_type gamma E A.
Proof.
  intros local E t gamma keys level s out tr Stable Root Run Answer.
  destruct (represented_answer_state_wf _ _ _ _ _ _ _ _ Root Run Answer)
    as [_ [Normal StoreScoped]].
  exists Normal. intros N rho.
  assert (Scoped : scoped_instance rho) by now apply normal_substitution_scoped.
  split; [exact Scoped|].
  eapply (hm_open_context_raw_typable local (hm_names keys)
    (encode_expr E) t rho gamma E keys level s); try eassumption.
  - now apply Stable.
  - apply hm_ground_expression_instance, encode_expr_ground.
  - eapply rule_represented_answer_open_valid; try eassumption.
    apply model_represents_itself; [exact Scoped|].
    apply normal_substitution_is_model.
Qed.

(** Для корректного атомарного листа с предоставленными кадрами
    и нормализуемым хранилищем фиксируем его допустимую модель [rho],
    при которой ключи и кадры представляют Γ. Экземпляры [e] и [t]
    кодируют некоторую пару [E], [T] с типизацией в Γ в точности тогда,
    когда экземпляр [t] сортирован и в каждой трассе встречается ответ,
    представляющий ту же [rho] ниже [next_id s]. Тип и выражение
    заранее не заданы; сорт относится к экземпляру, не к сырой
    нормальной форме ответа. *)
Theorem hm_open_context_instance_iff_answer :
  forall local (env e t : runtime_term) gamma keys level s
    (N : store_normalizes (store s)) rho,
  hm_supplied_frames keys local ->
  hm_open_context_representation rho env local gamma keys ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  ((exists E T, Terms.subst_logical rho e = encode_expr E /\
    Terms.subst_logical rho t = hm_open_eigen_encode_type T /\ hm_has_type gamma E T)
   <->
   hm_type_code (fun _ => True) (Terms.subst_logical rho t) /\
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
