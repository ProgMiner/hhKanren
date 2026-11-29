Require Import Terms Substitution.Substitution.
Require Pure.Search.PureSearchInvariants Rule.RuleFormulas
  Rule.RuleTranslationSyntax Rule.Search.RuleSearch.

(** * Сохранение корректности состояния и листа при переводе

    Для переноса корректности нужно чистое исполнение переведённой
    секвенции. Его можно начать с того же состояния и окружения:
    перевод меняет лишь контекст и цель и сохраняет их корректность
    на исходной границе. Это перенос условия на лист, а не
    отождествление переходов двух поисков. *)

Module RF := RuleFormulas.
Module RT := RuleTranslationSyntax.
Module RS := RuleSearch.
Module PI := PureSearchInvariants.
(** ** Перенос корректности листа

    Корректность состояния совпадает по определению. Для контекстов и целей
    используем свойства из [RuleTranslationSyntax]. *)

(** Корректность состояния одинакова в чистом и расширенном поиске. *)
Lemma rule_state_wf_pure : forall s,
  RS.state_wf s -> PI.state_wf s.
Proof. intros s H; exact H. Qed.

(** Локальная корректность листа переносится на его образ. *)
Lemma rule_leaf_wf_translate : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s,
  RS.leaf_wf ctx env level g s ->
  PI.leaf_wf (RT.translate_context ctx)
    env level (RT.translate_goal g) s.
Proof.
  intros B ctx env level g s [SW [CW [EW GW]]].
  unfold PI.leaf_wf. split.
  - exact (rule_state_wf_pure s SW).
  - split.
    + now apply RT.translate_context_wf.
    + split; [exact EW|].
      exact (proj2 ((proj1 RT.translate_wf) B g (next_id s) level) GW).
Qed.
