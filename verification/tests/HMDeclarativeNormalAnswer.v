From Stdlib Require Import List.
Require Import Terms Store Streams Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics Rule.Search.RuleSearch
  Rule.Search.RuleSearchRepresentedSemantic HM.Program.HMProgram
  HM.Declarative.HMDeclarativeEncoding HM.Lexical.HMLexical
  HM.Program.HMProgramCompleteness HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeKripke HM.Declarative.HMDeclarativeTypeCodec
  HM.Declarative.HMDeclarativeEquivalence
  HM.Declarative.HMDeclarativeTypeEncoding HM.Declarative.HMDeclarativeContext
  HM.Declarative.Completeness.HMDeclarativeCompletenessCertificate.

(** * Декларативная типизация по нормальной подстановке ответа *)

(** Нормальная подстановка самого ответа в частности представляет себя.
    Если её экземпляр окружения и результирующий тип имеют требуемое
    декларативное представление, выражение декодируется и типизируется. *)
Corollary hm_open_context_normal_answer_declarative :
  forall local (env e t : runtime_term) gamma T keys level s out tr
    (N : store_normalizes (store out)),
  let rho := normal_substitution (store out) N in
  hm_open_context_representation rho env local gamma keys ->
  Terms.subst_logical rho t = hm_open_eigen_encode_type T ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
    (local ++ hm_context) closed_environment level (typeof e env t) s)) tr ->
  in_stream (RuleSearch.RAnswer out) tr ->
  exists E, Terms.subst_logical rho e = encode_expr E /\ hm_has_type gamma E T.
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
