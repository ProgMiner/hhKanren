From Stdlib Require Import List.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Lexical.HMLexicalHeads.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Import HM.Lexical.HMLexicalEnvironment.
Require Rule.RuleFormulas Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.

(** * Голова фактической символической производной HM *)

(** Грамматика расширенных клауз с одним неизменяемым eigen-ключом. *)
Fixpoint hm_rule_keyed (key : variable) {B} (c : RF.clause B) : Prop :=
  match c with
  | RF.DAtom p h | RF.DImplies _ p h =>
      p = hm_binding /\ exists t, h = Con (EVar key) t
  | RF.DForall c' => hm_rule_keyed key c'
  | RF.DAnd _ _ => False
  end.

(** Подстановки matching и ответа оставляют жёсткий ключ на месте. *)
Lemma hm_rule_keyed_substitution : forall key B (c : RF.clause B),
    hm_rule_keyed key c -> forall sigma,
    hm_rule_keyed key (RD.sigma_subst_clause sigma c).
Proof.
  intros key B c. induction c; intros H sigma; simpl in *.
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHc.
  - contradiction.
Qed.

(** Закрытие логической переменной не заменяет eigen-ключ, в том числе
    под уже существующими кванторами и при произвольных потоках маркеров. *)
Lemma hm_rule_keyed_close : forall key B (c : RF.clause B),
    hm_rule_keyed key c ->
    forall x sh ms, hm_rule_keyed key (RD.closeCen x sh ms c).
Proof.
  intros key B c. induction c; intros H x sh ms; simpl in *.
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHc.
  - contradiction.
Qed.

(** Произвольное число закрываемых переменных сохраняет ключ головы. *)
Lemma hm_rule_keyed_close_many : forall qs key B (c : RF.clause B),
    hm_rule_keyed key c -> hm_rule_keyed key (RD.close_many qs c).
Proof.
  induction qs as [|x xs IH]; intros key B c H.
  - exact H.
  - unfold RD.close_many in *. simpl.
    unfold RD.close_body. apply hm_rule_keyed_close.
    now apply IH.
Qed.

(** Помеченный перевод сохраняет индекс головы. *)
Lemma hm_rule_keyed_translate : forall key B (c : RF.clause B),
    hm_rule_keyed key c -> hm_marked_keyed key (marked_translate_clause c).
Proof.
  intros key B c. induction c; intros H; simpl in *; auto.
Qed.

(** Символическое [derive] для заключения HM сохраняет его жёсткий ключ.
    Количество обобщённых переменных, совпадение с контекстом и результат
    matcher произвольны: тело и тип не ограничиваются кодами HM. *)
Theorem hm_symbolic_derived_keyed : forall B (q a : RF.goal B)
    (d : RF.clause B) key theta matching env vs ctx,
    hm_rule_keyed key d ->
    hm_marked_keyed key
      (marked_translate_clause
        (SG.symbolic_derived theta matching env q a d vs ctx)).
Proof.
  intros B q a d key theta matching env vs ctx H.
  apply hm_rule_keyed_translate.
  unfold SG.symbolic_derived.
  apply hm_rule_keyed_close_many.
  apply hm_rule_keyed_substitution.
  now apply hm_rule_keyed_substitution.
Qed.

(** В частности, обычное заключение [binding_fact] удовлетворяет гипотезе
    предыдущей теоремы для любого типа связанного имени. *)
Lemma hm_binding_fact_rule_keyed : forall B key (t : term B),
    hm_rule_keyed key (binding_fact (EVar key) t).
Proof. intros; simpl; split; [reflexivity|eauto]. Qed.

(** Грамматика главы с ключом в связанном имени замыкания. Под каждым
    внутренним квантором прежнее имя сдвигается через [Some]. *)
Fixpoint hm_rule_binder_keyed {B} (b : B) (c : RF.clause B) : Prop :=
  match c in RF.clause C return C -> Prop with
  | RF.DAtom p h | RF.DImplies _ p h =>
      fun k => p = hm_binding /\ exists t, h = Con (BVar k) t
  | RF.DForall c' => fun k => hm_rule_binder_keyed (Some k) c'
  | RF.DAnd _ _ => fun _ => False
  end b.

(** Подстановка логических переменных не изменяет связанное имя ключа. *)
Lemma hm_rule_binder_keyed_substitution : forall B (c : RF.clause B) b,
    hm_rule_binder_keyed b c -> forall sigma,
    hm_rule_binder_keyed b (RD.sigma_subst_clause sigma c).
Proof.
  intros B c. induction c; intros b H sigma; simpl in *.
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - now apply IHc.
  - contradiction.
Qed.

(** При закрытии логической переменной связанное имя сдвигается указанным
    отображением; это сохраняется под вложенными кванторами. *)
Lemma hm_rule_binder_keyed_close : forall B (c : RF.clause B) b,
    hm_rule_binder_keyed b c -> forall x sh ms,
    hm_rule_binder_keyed (sh b) (RD.closeCen x sh ms c).
Proof.
  intros B c. induction c; intros b H x sh ms; simpl in *.
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - destruct H as [-> [u ->]]. split; [reflexivity|eexists; reflexivity].
  - exact (IHc (Some b) H x (option_map sh) (RD.ms_lift ms)).
  - contradiction.
Qed.

(** Телескоп обобщения сохраняет исходный ключ замыкания за своими
    кванторами, независимо от выбора и количества обобщённых переменных. *)
Lemma hm_rule_binder_keyed_close_many : forall qs B (c : RF.clause B) b,
    hm_rule_binder_keyed b c -> hm_rule_binder_keyed b (RD.close_many qs c).
Proof.
  induction qs as [|x xs IH]; intros B c b H.
  - exact H.
  - unfold RD.close_many in *. simpl.
    unfold RD.close_body. apply hm_rule_binder_keyed_close.
    now apply IH.
Qed.

(** После помеченного перевода ранговая семантика раскрывает связанный ключ
    через сохранённое окружение; все универсальные свидетели допускаются. *)
Lemma hm_rule_binder_keyed_translate :
    forall B (c : RF.clause B) b (env : environment B) key,
    hm_rule_binder_keyed b c -> env b = EVar key ->
    hm_environment_keyed key env (marked_translate_clause c).
Proof.
  intros B c. induction c; intros b env key H E; simpl in *.
  - destruct H as [-> [u ->]]. simpl. split; [reflexivity|].
    eexists. now cbn [apply_bound_env]; rewrite E.
  - destruct H as [-> [u ->]]. simpl. split; [reflexivity|].
    eexists. now cbn [apply_bound_env]; rewrite E.
  - intros w. apply IHc with (b := Some b); simpl; auto.
  - contradiction.
Qed.

(** Решение, применённое к помеченной формуле, также сохраняет связанный
    ключ при любом окружении, раскрывающем его в заданное eigen-имя. *)
Lemma hm_rule_binder_keyed_translate_solution :
    forall B (c : RF.clause B) b (env : environment B) key rho,
    hm_rule_binder_keyed b c -> env b = EVar key ->
    hm_environment_keyed key env
      (marked_solution_clause rho (marked_translate_clause c)).
Proof.
  intros B c. induction c; intros b env key rho H E; simpl in *.
  - destruct H as [-> [u ->]]. simpl. split; [reflexivity|].
    eexists. now cbn [apply_bound_env]; rewrite E.
  - destruct H as [-> [u ->]]. simpl. split; [reflexivity|].
    eexists. now cbn [apply_bound_env]; rewrite E.
  - intros w. apply IHc with (b := Some b); simpl; auto.
  - contradiction.
Qed.

(** Главный мост формы фактической символической производной: даже если
    имя в исходном заключении — [BVar], оно остаётся тем же eigen-ключом
    окружения после matcher, ответа и обобщения. *)
Theorem hm_symbolic_derived_binder_keyed :
    forall B (q a : RF.goal B) (d : RF.clause B) b key
      theta matching (env : environment B) vs ctx,
    hm_rule_binder_keyed b d -> env b = EVar key ->
    hm_environment_keyed key env
      (marked_translate_clause
        (SG.symbolic_derived theta matching env q a d vs ctx)).
Proof.
  intros B q a d b key theta matching env vs ctx H E.
  apply hm_rule_binder_keyed_translate with (b := b); [|exact E].
  unfold SG.symbolic_derived.
  apply hm_rule_binder_keyed_close_many.
  apply hm_rule_binder_keyed_substitution.
  now apply hm_rule_binder_keyed_substitution.
Qed.

(** Тот же результат после дальнейшей подстановки [beta] к производной и
    её окружению, как в условии на продолжение
    [guided_indexed_local_rule_for]. *)
Theorem hm_symbolic_derived_binder_keyed_solution :
    forall B (q a : RF.goal B) (d : RF.clause B) b key
      theta matching (env : environment B) vs ctx beta,
    hm_rule_binder_keyed b d -> env b = EVar key ->
    hm_environment_keyed key (solution_environment beta env)
      (marked_solution_clause beta (marked_translate_clause
        (SG.symbolic_derived theta matching env q a d vs ctx))).
Proof.
  intros B q a d b key theta matching env vs ctx beta H E.
  apply hm_rule_binder_keyed_translate_solution with (b := b).
  - unfold SG.symbolic_derived. apply hm_rule_binder_keyed_close_many.
    apply hm_rule_binder_keyed_substitution.
    now apply hm_rule_binder_keyed_substitution.
  - now apply hm_environment_key_solution.
Qed.

(** Производная [let] с новым ключом не может служить обратной цепочкой
    для связывания любого имени из сохранённой старой среды. Это включает
    фактические [matching], [theta], [beta] и полный исходный контекст;
    существование ответа запроса здесь не требуется. *)
Theorem hm_derived_cannot_bind_saved_name :
    forall B (q a : RF.goal B) (d : RF.clause B) b key
      theta matching (env : environment B) vs ctx beta
      names i old h r n l mctx ty,
    hm_rule_binder_keyed b d -> env b = EVar key ->
    ~ In key names -> nth_error names i = Some old ->
    ~ ranked_uniform_back h r n l mctx B (solution_environment beta env)
        (marked_solution_clause beta (marked_translate_clause
          (SG.symbolic_derived theta matching env q a d vs ctx)))
        hm_binding (Con (EVar old) ty).
Proof.
  intros B q a d b key theta matching env vs ctx beta names i old h r n l
    mctx ty D Env Fresh N Back.
  pose proof (hm_symbolic_derived_binder_keyed_solution B q a d b key
    theta matching env vs ctx beta D Env) as Keyed.
  apply hm_environment_keyed_back with (key := key) in Back; auto.
  destruct Back as [_ [u E]].
  assert (key = old) by congruence. subst key.
  apply Fresh. eapply nth_error_In; eauto.
Qed.

(** Открытое заключение реального HM [let] соответствует указанной грамматике
    при любом связанном имени и произвольном типовом терме. *)
Lemma hm_binding_fact_binder_keyed : forall B (b : B) (t : term B),
    hm_rule_binder_keyed b (binding_fact (BVar b) t).
Proof. intros; simpl; split; [reflexivity|eauto]. Qed.
