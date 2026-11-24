Require Import tests.HMReconstructionGuidedInvariantLocalReconstruction
  HM.Reconstruction.HMReconstructionRootResult.

(** * Применение корневой реконструкции к локальному контракту

    Модуль не предполагает готового ответа правила и не использует
    незавершённую теорему из прежнего модуля реконструкции. *)

(** Исправленное локальное обязательство выполняется непосредственно:
    определение линейности стека совпадает с его явной формулировкой
    в контракте, а все остальные предпосылки и ранговый бюджет те же. *)
Theorem hm_application_single_layout_ranked_query_reconstruction :
    hm_single_layout_ranked_query_reconstruction.
Proof.
  unfold hm_single_layout_ranked_query_reconstruction.
  exact hm_final_layout_ranked_query_reconstruction.
Qed.
