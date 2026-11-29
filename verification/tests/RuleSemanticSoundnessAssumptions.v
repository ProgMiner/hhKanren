Require Import Substitution.SubstitutionNormal.
Require Import Rule.RuleTranslationContext.
Require Import Rule.Search.RuleSearchSoundness.
Require Import Terms Kripke Store Streams Substitution.Substitution
  Substitution.SubstitutionSemantics
  Pure.PureSemanticsContext
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch.

(** Проверка предположений итоговой семантической теоремы и её мостов. *)
Print Assumptions normal_substitution_scoped.
Print Assumptions substituted_valuation_admissible.
Print Assumptions store_model_realizes.
Print Assumptions translate_context_semantics.
Print Assumptions rule_execution_semantic_sound.

(** Проверка исходного типа итоговой теоремы клиентом. *)
Example rule_execution_semantic_sound_client :
  forall B (ctx : RuleFormulas.context)
    (env : environment B) level (g : RuleFormulas.goal B) s out
    (trace : @stream RuleSearch.label) (M : kripke_model) w
    (rho : valuation M Empty_set),
  RuleSearch.leaf_wf ctx env level g s ->
  RuleSearch.executes
    (RuleSearch.RRunning (RuleSearch.RLeaf ctx env level g s)) trace ->
  in_stream (RuleSearch.RAnswer out) trace ->
  valuation_in M w rho -> realizes M rho (store out) ->
  rule_forces_context M w rho ctx ->
  RuleSearch.state_wf out /\ realizes M rho (store s) /\
  RuleTranslation.rule_forces_goal M w
    (environment_valuation M rho env) g.
Proof. exact rule_execution_semantic_sound. Qed.
