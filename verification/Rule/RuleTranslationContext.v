From Stdlib Require Import List.
Require Import Kripke Pure.PureSemanticsContext.
Require Pure.PureFormulas Rule.RuleFormulas Rule.RuleTranslation
  Rule.RuleTranslationSyntax.

Module RF := RuleFormulas.
Module RT := RuleTranslation.

(** * Перевод лексических контекстов Rule

    Перевод сохраняет типы связанных имён и сохранённые окружения.
    Он сохраняет корректность замыканий и связывает семантику Rule
    с семантикой чистого контекста независимо от исполнения. *)

(** Перевод контекста применяется к замыканиям, а не к формулам без
    их сохранённых окружений. *)
Notation translate_closure :=
  RuleTranslationSyntax.translate_closure (only parsing).
Notation translate_context :=
  RuleTranslationSyntax.translate_context (only parsing).
Notation translate_closure_wf :=
  RuleTranslationSyntax.translate_closure_wf (only parsing).
Notation translate_context_wf :=
  RuleTranslationSyntax.translate_context_wf (only parsing).

(** Контекст Rule — список замыканий программных формул с окружениями.
    Он истинен, когда каждая формула истинна при оценке связанных имён
    вычислением её собственного окружения в исходной оценке. *)
Definition rule_forces_context (M : kripke_model) w
    (rho : valuation M Empty_set) (ctx : RF.context) : Prop :=
  Forall (fun c =>
    RT.rule_forces_clause M w
      (environment_valuation M rho (RF.closure_env c))
      (RF.closure_clause c)) ctx.

(** Поэлементный перевод сохраняет истинность контекста в обе стороны:
    окружения не меняются, а истинность каждой программной формулы
    переносится по семантической теореме перевода. *)
Lemma translate_context_semantics : forall M w rho ctx,
  forces_context M w rho (translate_context ctx) <->
  rule_forces_context M w rho ctx.
Proof.
  intros M w rho ctx. unfold translate_context, rule_forces_context.
  induction ctx as [|c ctx IH]; simpl.
  - split; constructor.
  - unfold forces_context in *. simpl.
    rewrite Forall_cons_iff, Forall_cons_iff, IH.
    unfold forces_closure, translate_closure; simpl.
    rewrite (proj2 (RT.translate_semantics M)). tauto.
Qed.
