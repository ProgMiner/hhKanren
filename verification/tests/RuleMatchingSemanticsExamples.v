Require Import tests.RuleForwardSoundCandidates.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke
  Substitution.Substitution Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.Freshness.RuleSearchFreshness.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module MS := MatchingSoundness.
Module MF := RuleSearchFreshness.

Require Import Rule.Preparation.RulePreparationForwardSound tests.RuleForwardSoundExamples.
(** * Контрпример к [sigma_premise_link]

    Формулировка [sigma_premise_link] из [RuleForwardSoundCandidates] не связывает
    посылку [a'] с запросом [q] и не требует ни [dom σX ⊆ vs], ни свежести
    [vs]. Поэтому она ложна уже на простейших данных: достаточно взять
    тождественно истинный запрос и посылку-атом с ложным образом.

    Модель — та же минимальная, что и в контрпримере к
    [derive_forward_sound] ([RuleForwardSoundExamples.counter_model]): один мир,
    носитель [nat], предикат истинен ровно на нуле. *)

Require Import Rule.Preparation.RulePreparationForwardSound.

(** Пустое хранилище реализуется любой оценкой. *)
Lemma realizes_empty_store : forall (M : kripke_model) B
    (rho : valuation M B),
    SubstitutionSemantics.realizes M rho StoreImpl.empty.
Proof.
  intros M B rho x t L. rewrite StoreImpl.lookup_empty in L. discriminate L.
Qed.

Definition empty_state : state :=
  {| store := StoreImpl.empty; next_id := 0 |}.

(** Тождественно истинный запрос [GTrue] выполнен в любой модели. *)
Lemma sigma_link_hyp_true : forall s',
    (forall w (rho : valuation RuleForwardSoundExamples.counter_model Empty_set),
        valuation_in RuleForwardSoundExamples.counter_model w rho ->
        SubstitutionSemantics.realizes RuleForwardSoundExamples.counter_model rho
          (store s') ->
        forces_goal RuleForwardSoundExamples.counter_model w
          (environment_valuation RuleForwardSoundExamples.counter_model rho
             closed_environment)
          (RT.translate_goal RF.GTrue)).
Proof. intros s' w rho V R; exact I. Qed.

(** Заключение ложно: атом [0(1)] требует [1 = 0]. *)
Lemma sigma_link_concl_false :
    ~ (forall w (rho : valuation RuleForwardSoundExamples.counter_model Empty_set),
          valuation_in RuleForwardSoundExamples.counter_model w rho ->
          SubstitutionSemantics.realizes RuleForwardSoundExamples.counter_model rho
            (store empty_state) ->
          forces_goal RuleForwardSoundExamples.counter_model w
            (environment_valuation RuleForwardSoundExamples.counter_model
               (RulePreparationForwardSound.sigma_valuation RuleForwardSoundExamples.counter_model
                  rho (RuleForwardSoundCandidates.derive_sigma StoreImpl.empty))
               closed_environment)
            (RT.translate_goal (RF.GAtom 0 (Cst 1)))).
Proof.
  intro H.
  pose proof (H tt RuleForwardSoundExamples.counter_valuation
    RuleForwardSoundExamples.counter_valuation_in
    (realizes_empty_store _ Empty_set _)) as C.
  cbn [RT.translate_goal forces_goal eval environment_valuation
    RulePreparationForwardSound.sigma_valuation RuleForwardSoundCandidates.derive_sigma
    RuleForwardSoundExamples.counter_valuation constant] in C.
  cbn in C. discriminate C.
Qed.

(** Итог: [sigma_premise_link] ЛОЖНО как утверждение. *)
Theorem sigma_premise_link_false :
  ~ RuleForwardSoundCandidates.sigma_premise_link RuleForwardSoundExamples.counter_model.
Proof.
  intro H.
  pose proof (H Empty_set closed_environment RF.GTrue
    (RF.GAtom 0 (Cst 1)) StoreImpl.empty
    {| store := StoreImpl.empty; next_id := 0 |}
    (sigma_link_hyp_true _)) as C.
  exact (sigma_link_concl_false C).
Qed.

