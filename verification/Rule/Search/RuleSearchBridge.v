From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Unification.UnificationSoundness Unification.UnificationTermination
  Streams Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness Pure.Search.PureSearchFairness
  Pure.Search.PureSearchOpenCompleteness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerCoverage.


(** * Перевод контекстов поиска и сохранение корректности листа

    Эти определения используются общей теоремой корректности Rule-поиска.
    Симуляция обычного фрагмента находится в тестовом модуле. *)

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RS := RuleSearch.
Module PS := PureSearch.
Module PI := PureSearchInvariants.


(** Замыкание переводится с сохранением окружения и типа связанных имён. *)
Definition translate_closure (c : RF.closure) : PureFormulas.closure :=
  {| PureFormulas.closure_binders := RF.closure_binders c;
     PureFormulas.closure_clause := RT.translate_clause (RF.closure_clause c);
     PureFormulas.closure_env := RF.closure_env c |}.

(** Контекст переводится поточечно. *)
Definition translate_context (d : RF.context) : PureFormulas.context :=
  map translate_closure d.

(** ** Перенос корректности листа

    Корректность состояния и контекста совпадает по определению; перевод
    цели и программных формул сохраняет корректность в обе стороны
    ([RuleTranslation.translate_wf]). *)

(** Корректность состояния задана в обоих файлах одинаково. *)
Lemma rule_state_wf_pure : forall s,
  RS.state_wf s -> PI.state_wf s.
Proof.
  intros s H. unfold RS.state_wf, PI.state_wf in *. exact H.
Qed.

(** Перевод замыкания сохраняет его корректность. *)
Lemma translate_closure_wf : forall bound level (c : RF.closure),
  RF.closure_wf bound level c ->
  PureFormulas.closure_wf bound level (translate_closure c).
Proof.
  intros bound level c [EW CW]. split.
  - exact EW.
  - exact (proj2 ((proj2 RT.translate_wf) (RF.closure_binders c)
      (RF.closure_clause c) bound level) CW).
Qed.

(** Перевод контекста сохраняет его корректность. *)
Lemma translate_context_wf : forall bound level (d : RF.context),
  RF.context_wf bound level d ->
  PureFormulas.context_wf bound level (translate_context d).
Proof.
  intros bound level d. induction d as [|c rest IH]; intros H.
  - constructor.
  - simpl. unfold RF.context_wf in H. simpl in H.
    inversion H as [|? ? Hc Hr]; subst. constructor.
    + exact (translate_closure_wf bound level c Hc).
    + exact (IH Hr).
Qed.

(** Локальная корректность листа переносится на его образ. *)
Lemma rule_leaf_wf_translate : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s,
  RS.leaf_wf ctx env level g s ->
  PI.leaf_wf (translate_context ctx) env level (RT.translate_goal g) s.
Proof.
  intros B ctx env level g s [SW [CW [EW GW]]].
  unfold PI.leaf_wf. split.
  - exact (rule_state_wf_pure s SW).
  - split.
    + exact (translate_context_wf (next_id s) level ctx CW).
    + split; [exact EW|].
      exact (proj2 ((proj1 RT.translate_wf) B g (next_id s) level) GW).
Qed.
