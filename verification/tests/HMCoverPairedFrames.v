From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexicalStack HM.Lexical.HMLexicalLookup
  HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalGroundReflection
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Парные стеки исходного и производного законов *)

(** Разложение стека для сравнения двух контекстов: поздний префикс и
    сохранённый суффикс общие, а выбранную позицию можно заменить. Само
    определение не требует, чтобы исходное и целевое замыкания различались. *)
Definition hm_cover_paired_context
    (prefix : marked_context) (selected : marked_closure)
    (suffix : marked_context) : marked_context :=
  prefix ++ selected :: suffix.

(** Разбиение является позиционным и не требует различия замыканий:
    совпадающее замыкание может присутствовать и в префиксе. *)
Lemma hm_cover_paired_member :
    forall prefix selected suffix c,
    In c (hm_cover_paired_context prefix selected suffix) ->
    In c prefix \/ c = selected \/ In c suffix.
Proof.
  intros prefix selected suffix c Used.
  unfold hm_cover_paired_context in Used.
  apply in_app_or in Used. destruct Used as [Used|[Equal|Used]]; auto.
Qed.

(** Все невыбранные элементы исходного стека остаются в целевом. *)
Lemma hm_cover_paired_retained :
    forall prefix source target suffix c,
    In c (hm_cover_paired_context prefix source suffix) ->
    c = source \/ In c (hm_cover_paired_context prefix target suffix).
Proof.
  intros prefix source target suffix c Used.
  destruct (hm_cover_paired_member prefix source suffix c Used)
    as [Prefix|[Selected|Suffix]].
  - right. unfold hm_cover_paired_context. apply in_or_app. now left.
  - now left.
  - right. unfold hm_cover_paired_context. apply in_or_app. right. now right.
Qed.

(** Производный закон действительно находится в целевом стеке при любом
    префиксе; это не предполагает различия eigen-ключей. *)
Lemma hm_cover_paired_target_member :
    forall prefix target suffix,
    In target (hm_cover_paired_context prefix target suffix).
Proof.
  intros. unfold hm_cover_paired_context. apply in_or_app. right. now left.
Qed.

(** Непосредственный атомный шаг для реальной замены фокуса: предъявленный
    обратный вывод выбранной производной используется в целевом стеке с тем
    же рангом и границей. Никакого переноса тела старого закона здесь нет. *)
Lemma hm_cover_paired_target_focus :
    forall prefix target suffix h r n level B (env : environment B) p t,
    ranked_uniform_back h r n level
      (hm_cover_paired_context prefix target suffix)
      (marked_binders target) (marked_env target) (marked_body target)
      p (apply_bound_env env t) ->
    ranked_uniform (S h) r n level
      (hm_cover_paired_context prefix target suffix) B env (MGAtom p t).
Proof.
  intros. eapply RU_atom.
  - apply hm_cover_paired_target_member.
  - exact H.
Qed.

(** Одинаковый действительно введённый кадр расширяет оба стека.
    Допустимость конкретного кадра доказывается в HM-индукции отдельно. *)
Lemma hm_cover_paired_push :
    forall prefix selected suffix frame,
    frame :: hm_cover_paired_context prefix selected suffix =
      hm_cover_paired_context (frame :: prefix) selected suffix.
Proof. reflexivity. Qed.

(** Фактный фокус из общей части переносится буквально. В отличие от
    guarded [let]-закона у него нет тела, требующего рекурсии индукции. *)
Lemma hm_cover_paired_retained_fact_focus :
    forall prefix source target suffix h r n level B (env : environment B)
      p t selected,
    (In selected prefix \/ In selected suffix) ->
    hm_marked_fact_only (marked_body selected) ->
    ranked_uniform_back h r n level
      (hm_cover_paired_context prefix source suffix)
      (marked_binders selected) (marked_env selected) (marked_body selected)
      p (apply_bound_env env t) ->
    ranked_uniform (S h) r n level
      (hm_cover_paired_context prefix target suffix) B env (MGAtom p t).
Proof.
  intros prefix source target suffix h r n level B env p t selected
    Retained Fact Back.
  eapply RU_atom with (c := selected).
  - unfold hm_cover_paired_context. apply in_or_app.
    destruct Retained as [Prefix|Suffix]; [now left|right; now right].
  - eapply hm_marked_fact_only_back_replay; eauto.
Qed.

(** Замена корректного выбранного замыкания другим корректным замыканием
    сохраняет корректность полного стека на том же уровне и границе. *)
Lemma hm_cover_paired_context_wf :
    forall prefix source target suffix n level,
    context_wf n level
      (erase_context (hm_cover_paired_context prefix source suffix)) ->
    closure_wf n level (erase_closure target) ->
    context_wf n level
      (erase_context (hm_cover_paired_context prefix target suffix)).
Proof.
  intros prefix source target suffix n level Source Target.
  unfold hm_cover_paired_context, erase_context in *.
  rewrite map_app in *. apply Forall_app in Source as [Prefix Tail].
  inversion Tail; subst.
  apply Forall_app. split; [exact Prefix|]. constructor; assumption.
Qed.

(** Если поздние кадры, старый закон и сохранённый стек имеют ключи,
    исходный вывод типизации отражает ground-синтаксис выражения.
    Подмножество активных имён при этом не обязано быть полным стеком. *)
Lemma hm_cover_paired_source_ground :
    forall prefix law saved rho h r n level B (env : environment B)
      expr names ty,
    (forall c, In c prefix ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (exists key, hm_environment_keyed_tree key (marked_env law) (marked_body law)) ->
    (forall c, In c saved ->
      exists key, hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h r n level
      (hm_cover_paired_context prefix law
        (saved ++ marked_solution_context rho (marked_translate_context hm_context)))
      B env (MGAtom hm_typeof (args3 expr names ty)) ->
    hm_ground_expression (apply_bound_env env expr).
Proof.
  intros prefix law saved rho h r n level B env expr names ty
    Prefix Law Saved Derivation.
  eapply hm_ranked_typeof_ground_reflection with
    (rho := rho) (local := prefix ++ law :: saved).
  - intros c Used. apply in_app_or in Used.
    destruct Used as [Used|[Equal|Used]]; [now apply Prefix| |now apply Saved].
    subst c. exact Law.
  - unfold hm_cover_paired_context in Derivation.
    rewrite <- app_assoc. exact Derivation.
Qed.
