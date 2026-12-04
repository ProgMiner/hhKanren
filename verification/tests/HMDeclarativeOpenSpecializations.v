From Stdlib Require Import List.
Require Import Pure.PureSemanticsSolution.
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
  HM.Declarative.HMDeclarativeForallEquivalence
  HM.Declarative.Completeness.HMDeclarativeCompletenessCertificate
  Pure.PureSolution Rule.RuleTranslation Rule.RuleTranslationContext
  tests.HMDeclarativeOpenEigenEmpty.
Require Import HM.Lexical.HMLexicalSuppliedFrames.

Import ListNotations.

(** * Специализации открытых эквивалентностей

    В двух формах для заданного кода результата декодировать тип не нужно,
    но этот код становится предпосылкой. Отдельная форма с HM-оценками
    фиксирует пустое окружение и оба известных кода. *)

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
  Terms.subst_logical rho t = hm_open_eigen_encode_type T ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  ((exists E, Terms.subst_logical rho e = encode_expr E /\ hm_has_type gamma E T)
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

(** При пустом окружении для заданных кодов одно и то же [E] типизируется
    при всех HM-оценках логических и жёстких листьев результата. Оценки HM
    и допустимые оценки произвольной модели Крипке не отождествляются. *)
Corollary hm_open_forall_kripke_iff_all_type_values :
  forall k e t E T level s rho,
  RuleSearch.leaf_wf hm_context closed_environment level
    (hm_open_forall_query k e hnil t) s ->
  scoped_instance rho ->
  Terms.subst_logical rho e = encode_expr E ->
  Terms.subst_logical rho (hm_open_forall_type k level s t) =
    hm_open_eigen_encode_type T ->
  (open_solution_valid (RuleTranslationContext.translate_context hm_context)
     closed_environment
     (RuleTranslation.translate_goal (hm_open_forall_query k e hnil t)) rho <->
   forall logical eigen,
     hm_has_type nil E (hm_open_eigen_eval_type logical eigen T)).
Proof.
  intros k e t E T level s rho W Scoped Expr Typ.
  rewrite (hm_open_forall_kripke_open k [] e hnil t level s rho W Scoped).
  exact (hm_open_eigen_kripke_iff_all_type_values _ _ _ _ _ _ _
    (hm_open_forall_atomic_root k [] e hnil t level s W) Scoped Expr Typ).
Qed.

(** При заданном коде результата не нужна отдельная проверка сорта.
    Представляющий ответ в каждой трассе равносилен существованию
    кодируемого выражения типа [T] в том же [gamma]. Модель [rho]
    задана до трассы, а ответ выбирается после неё и представляет
    [rho] на границе до раскрытия телескопа. *)
Theorem hm_open_forall_declarative_iff_answer :
  forall k local e env t gamma T keys level s
    (N : store_normalizes (store s)) rho,
  hm_supplied_frames keys local ->
  hm_open_context_representation rho env local gamma keys ->
  Terms.subst_logical rho (hm_open_forall_type k level s t) =
    hm_open_eigen_encode_type T ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  ((exists E, Terms.subst_logical rho e = encode_expr E /\ hm_has_type gamma E T)
   <->
   forall tr, RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
      (local ++ hm_context) closed_environment level
      (hm_open_forall_query k e env t) s)) tr ->
    exists out, in_stream (RuleSearch.RAnswer out) tr /\
       represents_below (next_id s) rho out).
Proof.
  intros k local e env t gamma T keys level s N rho Stack Rep TypeEq
    W Model Scoped.
  rewrite <- (hm_open_context_kripke_equivalence local env e
    (hm_open_forall_type k level s t) rho gamma T keys Rep TypeEq).
  rewrite <- (hm_open_forall_kripke_open k local e env t level s rho W Scoped).
  exact (hm_open_forall_kripke_valid_iff_represented_answer k local e env t
     keys level s N rho Stack (proj1 Rep) W Model Scoped).
Qed.
