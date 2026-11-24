From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Lexical.HMLexicalReplay
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.

(** * Перенос фактной обратной цепочки на меньшую границу *)

(** Построение индивидуальных свидетелей может сначала потребовать большой
    конечной границы. Для фактной схемы несущественные недопустимые листья
    свидетелей можно заменить константой, если конечная голова допустима на
    требуемой границе. Доказательство не распространяет этот приём на
    произвольные клаузы с посылками. *)

(** Недопустимые листья заменяются константой; допустимые сохраняются. *)
Fixpoint hm_cover_bound_term (n l : nat) (t : runtime_term) : runtime_term :=
  match t with
  | LVar x =>
      if lt_dec (fst x) n then
        if le_dec (snd x) l then LVar x else Cst 0
      else Cst 0
  | EVar x =>
      if lt_dec (fst x) n then
        if le_dec (snd x) l then EVar x else Cst 0
      else Cst 0
  | BVar x => match x with end
  | Cst c => Cst c
  | Con a b => Con (hm_cover_bound_term n l a) (hm_cover_bound_term n l b)
  end.

(** Очистка всегда даёт допустимый свидетель. *)
Lemma hm_cover_bound_term_valid :
    forall n l t, proof_term n l (hm_cover_bound_term n l t).
Proof.
  intros n l t; induction t as [x|x|x|c|a IHa b IHb]; simpl.
  - destruct (lt_dec (fst x) n); [destruct (le_dec (snd x) l)|];
      unfold proof_term, ids_below; simpl; intuition; subst; lia.
  - destruct (lt_dec (fst x) n); [destruct (le_dec (snd x) l)|];
      unfold proof_term, ids_below; simpl; intuition; subst; lia.
  - destruct x.
  - unfold proof_term, ids_below; simpl; intuition.
  - destruct IHa as [A SA], IHb as [B SB].
    split; [apply ids_below_pair; auto|simpl; auto].
Qed.

(** Допустимый свидетель очистка не меняет. *)
Lemma hm_cover_bound_term_fixed :
    forall n l t, proof_term n l t -> hm_cover_bound_term n l t = t.
Proof.
  intros n l t; induction t as [x|x|x|c|a IHa b IHb]; intros [IDs Scope];
    simpl in *.
  - assert (fst x < n) by (apply IDs; now left).
    destruct (lt_dec (fst x) n); [|lia].
    destruct (le_dec (snd x) l); [reflexivity|lia].
  - assert (fst x < n) by (apply IDs; now left).
    destruct (lt_dec (fst x) n); [|lia].
    destruct (le_dec (snd x) l); [reflexivity|lia].
  - destruct x.
  - reflexivity.
  - apply ids_below_pair in IDs as [A B].
    destruct Scope as [SA SB].
    rewrite (IHa (conj A SA)), (IHb (conj B SB)). reflexivity.
Qed.

(** При допустимой раскрытой голове достаточно совпадения окружений на
    допустимых прочитанных значениях. *)
Lemma hm_cover_instantiate_valid_agree :
    forall B (head : term B) n l (env env' : environment B),
    proof_term n l (instantiate env head) ->
    (forall x, proof_term n l (env x) -> env' x = env x) ->
    instantiate env' head = instantiate env head.
Proof.
  intros B head; induction head as [x|x|x|c|a IHa b IHb];
    intros n l env env' Valid Agree; simpl in *; try reflexivity.
  - now apply Agree.
  - destruct Valid as [IDs [SA SB]].
    apply ids_below_pair in IDs as [A BoundB].
    rewrite (IHa n l env env' (conj A SA) Agree).
    rewrite (IHb n l env env' (conj BoundB SB) Agree). reflexivity.
Qed.

(** В фактной схеме не встречается шаг тела правила: свидетели внешних
    кванторов можно очистить, не меняя допустимую конечную голову.
    Исходная и новая границы никак не сравниваются. *)
Theorem hm_cover_fact_only_rebound_general :
    forall h r b l ctx B (env : environment B) d p t,
    ranked_uniform_back h r b l ctx B env d p t ->
    hm_marked_fact_only d ->
    forall n (env' : environment B),
    proof_term n l t ->
    (forall x, proof_term n l (env x) -> env' x = env x) ->
    ranked_uniform_back h r n l ctx B env' d p t.
Proof.
  intros h r b l ctx B env d p t Back.
  induction Back; intros Only k env' Valid Agree; simpl in Only.
  - apply RUB_fact. rewrite (hm_cover_instantiate_valid_agree B head k l e env').
    + assumption.
    + match goal with
      | H : instantiate e head = t |- _ => now rewrite H
      end.
    + exact Agree.
  - contradiction.
  - apply RUB_and_l. eapply IHBack; eauto. exact (proj1 Only).
  - apply RUB_and_r. eapply IHBack; eauto. exact (proj2 Only).
  - eapply RUB_forall with (witness := hm_cover_bound_term k l witness).
    + apply hm_cover_bound_term_valid.
    + eapply IHBack; [exact Only|exact Valid|].
      intros [x|] W; simpl in *.
      * now apply Agree.
      * now apply hm_cover_bound_term_fixed.
Qed.

(** Частный случай сохраняет исходное окружение буквально. *)
Theorem hm_cover_fact_only_rebound :
    forall h r b l ctx B (env : environment B) d p t n,
    hm_marked_fact_only d -> proof_term n l t ->
    ranked_uniform_back h r b l ctx B env d p t ->
    ranked_uniform_back h r n l ctx B env d p t.
Proof.
  intros. eapply hm_cover_fact_only_rebound_general; eauto.
Qed.

(** Фактная грамматика исходного расширенного синтаксиса. *)
Fixpoint hm_cover_raw_fact_only {B} (d : RF.clause B) : Prop :=
  match d with
  | RF.DAtom _ _ => True
  | RF.DImplies _ _ _ => False
  | RF.DForall body => hm_cover_raw_fact_only body
  | RF.DAnd a b => hm_cover_raw_fact_only a /\ hm_cover_raw_fact_only b
  end.

(** Закрытие одной переменной сохраняет фактную грамматику. *)
Lemma hm_cover_close_fact_only :
    forall B (d : RF.clause B), hm_cover_raw_fact_only d ->
    forall x sh ms, hm_cover_raw_fact_only (RD.closeCen x sh ms d).
Proof.
  intros B d. induction d; intros Only x sh ms; simpl in *; intuition eauto.
Qed.

(** Закрытие конечного списка имён оставляет атом фактной схемой. *)
Lemma hm_cover_close_many_fact_only :
    forall xs B (d : RF.clause B),
    hm_cover_raw_fact_only d -> hm_cover_raw_fact_only (RD.close_many xs d).
Proof.
  intros xs. induction xs as [|x xs IH]; intros B d Only.
  - exact Only.
  - cbn [RD.close_many fold_right].
    apply hm_cover_close_fact_only. apply IH. exact Only.
Qed.

(** Перевод и решение не добавляют посылок в фактную схему. *)
Lemma hm_cover_marked_translate_fact_only :
    forall B (d : RF.clause B), hm_cover_raw_fact_only d ->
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
  apply hm_cover_close_many_fact_only. exact I.
Qed.
