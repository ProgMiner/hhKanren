From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms TermWorldBounds Pure.PureFormulas HM.Lexical.HMLexicalReplay
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive.
Require Import HM.Program.HMProgramMatchingControl.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.

(** * Перенос фактной обратной цепочки на меньшую границу *)

(** Построение индивидуальных свидетелей может сначала потребовать большой
    конечной границы. Для фактной схемы несущественные недопустимые листья
    свидетелей можно заменить константой, если конечная голова допустима на
    требуемой границе. Доказательство не распространяет этот приём на
    произвольные клаузы с посылками. *)

(** В фактной схеме не встречается шаг тела правила: свидетели внешних
    кванторов можно очистить, не меняя допустимую конечную голову.
    Исходная и новая границы никак не сравниваются. *)
Theorem hm_cover_fact_only_rebound_general :
    forall h r b l ctx B (env : environment B) d p t,
    ranked_uniform_back h r b l ctx B env d p t ->
    hm_marked_fact_only d ->
    forall n (env' : environment B),
    runtime_term_wf n l t ->
    (forall x, runtime_term_wf n l (env x) -> env' x = env x) ->
    ranked_uniform_back h r n l ctx B env' d p t.
Proof.
  intros h r b l ctx B env d p t Back.
  induction Back; intros Only k env' Valid Agree; simpl in Only.
  - apply RUB_fact. rewrite (instantiate_valid_agree B head k l e env').
    + assumption.
    + match goal with
      | H : apply_bound_env e head = t |- _ => now rewrite H
      end.
    + exact Agree.
  - contradiction.
  - apply RUB_and_l. eapply IHBack; eauto. exact (proj1 Only).
  - apply RUB_and_r. eapply IHBack; eauto. exact (proj2 Only).
  - eapply RUB_forall with (witness := bound_term k l witness).
    + apply bound_term_valid.
    + eapply IHBack; [exact Only|exact Valid|].
      intros [x|] W; simpl in *.
      * now apply Agree.
      * now apply bound_term_fixed.
Qed.

(** Частный случай сохраняет исходное окружение буквально. *)
Theorem hm_cover_fact_only_rebound :
    forall h r b l ctx B (env : environment B) d p t n,
    hm_marked_fact_only d -> runtime_term_wf n l t ->
    ranked_uniform_back h r b l ctx B env d p t ->
    ranked_uniform_back h r n l ctx B env d p t.
Proof.
  intros. eapply hm_cover_fact_only_rebound_general; eauto.
Qed.

(** Перевод и решение не добавляют посылок в фактную схему. *)
Lemma hm_cover_marked_translate_fact_only :
    forall B (d : RF.clause B), hm_matching_fact_clause d ->
    forall rho,
      hm_marked_fact_only (marked_solution_clause rho (marked_translate_clause d)).
Proof.
  intros B d. induction d; intros Only rho; simpl in *; intuition eauto.
Qed.

(** Любая закрытая атомарная голова остаётся фактной после перевода и
    решения, независимо от длины телескопа. *)
Lemma hm_cover_closed_atom_marked_fact_only :
    forall xs B p (head : term B) rho,
    hm_marked_fact_only
      (marked_solution_clause rho
        (marked_translate_clause (RD.close_many xs (RF.DAtom p head)))).
Proof.
  intros. apply hm_cover_marked_translate_fact_only.
  apply hm_matching_fact_close_many. exact I.
Qed.
