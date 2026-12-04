From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Cover.HMCoverEncoding
  HM.Cover.HMCoverResidual HM.Cover.HMCoverGeneralization
  Rule.Derived.RuleDerivedWitnesses
  Rule.Reduction.Symbolic.RuleReductionSymbolicOpening.
Require Rule.RuleFormulas.

Module RF := RuleFormulas.

(** * Тип головы после раскрытия точного телескопа *)

(** После вычисления фактического списка кванторов нужно восстановить тип
    отдельного обращения. Для закрытых имён выбираются локальные свидетели,
    для остальных сохраняется единая остаточная подстановка. Декодирование
    даёт равенство раскрытых термов при защите исходных констант и
    согласовании свободных имён; перенос через синтаксическое закрытие
    рассматривается отдельно. *)

(** Локальное декодирование двух подстановок совпадает с одновременной
    подстановкой [theta] в исходный тип, если совпадают значения на его
    логических вхождениях и сырые константы типа не кодируются. Это
    равенство термов; глобальной scoped-допустимости [theta] не требуется. *)
Lemma hm_cover_decoded_type_instance :
    forall t gamma epsilon theta base xs,
    (forall x, In x (term_logical_support t) ->
      theta x = hm_cover_decode base xs (subst_logical epsilon (gamma x))) ->
    (forall c, In c (term_constants t) ->
      c < base \/ base + length xs <= c) ->
    subst_logical theta t =
      hm_cover_decode base xs (subst_logical epsilon (subst_logical gamma t)).
Proof.
  induction t as [x|x|x|c|a IHa b IHb];
    intros gamma epsilon theta base xs Agree Fresh; simpl in *.
  - apply Agree. now left.
  - reflexivity.
  - destruct x.
  - symmetry. change (hm_cover_decode base xs (Cst c) = Cst c).
    apply hm_cover_decode_avoids_constants.
    intros k Used. apply Fresh. exact Used.
  - unfold hm_cover_decode in *. simpl. f_equal.
    + apply IHa.
      * intros x Used. apply Agree. apply in_or_app. now left.
      * intros c Used. apply Fresh. apply in_or_app. now left.
    + apply IHb.
      * intros x Used. apply Agree. apply in_or_app. now right.
      * intros c Used. apply Fresh. apply in_or_app. now right.
Qed.

(** Точная подстановка раскрытого телескопа: на закрытых именах берётся
    свидетель соответствующей позиции, на остальных — единая [beta].
    Свидетели построены по одному отображению даже при произвольном
    порядке списка. *)
Definition hm_cover_opened_assignment
    (quantified : list variable) (witness : variable -> runtime_term)
    (beta : variable -> runtime_term) (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x quantified
  then quantified_witness_assignment quantified (map witness quantified) x
  else beta x.

(** Выбранный локальный вектор и доказанное согласование свободных alias
    дают точный тип головы после параллельного раскрытия [quantified].
    Речь идёт именно о смешанной подстановке фактического телескопа,
    а не о замене [beta] локальным преобразованием глобально. *)
Theorem hm_cover_opened_type_exact :
    forall t quantified gamma epsilon beta base xs result,
    hm_cover_decode base xs (subst_logical epsilon (subst_logical gamma t)) = result ->
    (forall c, In c (term_constants t) ->
      c < base \/ base + length xs <= c) ->
    (forall x, In x (term_logical_support t) -> ~ In x quantified ->
      hm_cover_decode base xs (subst_logical epsilon (gamma x)) = beta x) ->
    subst_logical
      (hm_cover_opened_assignment quantified
        (hm_cover_local_vector_witness t gamma epsilon base xs) beta) t = result.
Proof.
  intros t quantified gamma epsilon beta base xs result Output Fresh Free.
  rewrite <- Output. apply hm_cover_decoded_type_instance; [|exact Fresh].
  intros x Used. unfold hm_cover_opened_assignment.
  destruct (in_dec variable_eq_dec x quantified) as [InQuant|NotQuant].
  - rewrite symbolic_quantified_assignment_map by exact InQuant.
    unfold hm_cover_local_vector_witness.
    destruct (in_dec variable_eq_dec x (term_logical_support t)); congruence.
  - symmetry. now apply Free.
Qed.

(** Для точного списка обобщения фактической производной смешанная
    подстановка превращает [mu slot] в выбранный тип использования.
    Свободные имена читаются через одну [beta], а закрытые получают
    локальные свидетели; порядок соответствует вычислению [symbolic_derived].
    Перенос этого равенства через синтаксическое закрытие формулы является
    отдельным обязательством. *)
Theorem hm_cover_actual_derived_opened_type :
    forall B (q a : RF.goal B) (d : RF.clause B) mu matching
      (env : environment B) vs ctx slot gamma epsilon beta base xs result,
    hm_cover_decode base xs (subst_logical epsilon (subst_logical gamma (mu slot))) =
      result ->
    (forall c, In c (term_constants (mu slot)) ->
      c < base \/ base + length xs <= c) ->
    (forall x, In x (term_logical_support (mu slot)) ->
      ~ In x (hm_cover_quantified mu matching env q a d vs ctx) ->
      hm_cover_decode base xs (subst_logical epsilon (gamma x)) = beta x) ->
    subst_logical
      (hm_cover_opened_assignment (hm_cover_quantified mu matching env q a d vs ctx)
        (hm_cover_local_vector_witness (mu slot) gamma epsilon base xs) beta)
      (mu slot) = result.
Proof.
  intros B q a d mu matching env vs ctx slot gamma epsilon beta base xs result
    Output Fresh Free.
  now apply hm_cover_opened_type_exact.
Qed.
