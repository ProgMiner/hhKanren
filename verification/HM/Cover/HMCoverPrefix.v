From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalLookup
  HM.Lexical.HMLexicalStack
  Rule.Reduction.Ranked.RuleReductionRankedUniform.
Require Rule.RuleGuard.

(** * Синтаксический префикс парной индукции *)

(** Во вложенном выводе над заменяемым законом появляются новые локальные
    замыкания. Этот префикс описывает их происхождение и свежесть ключей,
    сохраняя для каждого закона его захваченную подсреду. Он служит
    индукционным описанием контекста, а не новой конструкцией языка HM. *)

(** [base] перечисляет ключ исходного закона и старый стек. Префикс
    содержит только фактные деревья связываний или нерекурсивные законы
    [let]; каждый закон может захватывать подсреду уже введённых имён.
    Порядок ключей соответствует порядку замыканий. *)
Inductive hm_cover_lexical_prefix (base : list variable) :
    list variable -> marked_context -> Prop :=
| hm_cover_prefix_empty : hm_cover_lexical_prefix base [] []
| hm_cover_prefix_fact : forall keys prefix key c,
    hm_cover_lexical_prefix base keys prefix ->
    ~ In key (keys ++ base) ->
    hm_lexical_fact_tree key (marked_env c) (marked_body c) ->
    hm_cover_lexical_prefix base (key :: keys) (c :: prefix)
| hm_cover_prefix_law : forall keys prefix key c captured,
    hm_cover_lexical_prefix base keys prefix ->
    ~ In key (keys ++ base) -> incl captured (keys ++ base) ->
    hm_lexical_law captured key (marked_env c) (marked_body c) ->
    hm_cover_lexical_prefix base (key :: keys) (c :: prefix).

(** Префикс над существующим корректным лексическим хвостом образует
    полный стек, где имена захваченных подсред сохраняются без изменения. *)
Theorem hm_cover_prefix_full_stack :
    forall base keys prefix root,
    hm_cover_lexical_prefix base keys prefix ->
    hm_lexical_stack_incl base root ->
    hm_lexical_stack_incl (keys ++ base) (prefix ++ root).
Proof.
  intros base keys prefix root Prefix. induction Prefix; intros Root; simpl.
  - exact Root.
  - apply hm_lexical_incl_push_fact; auto.
  - eapply hm_lexical_incl_push_law; eauto.
Qed.

(** Каждый кадр префикса имеет жёсткий ключ, свежий относительно всего
    исходного хвоста; это ровно требование replay старого закона. *)
Theorem hm_cover_prefix_keyed_fresh :
    forall base keys prefix,
    hm_cover_lexical_prefix base keys prefix ->
    forall c, In c prefix ->
      exists key, ~ In key base /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c).
Proof.
  intros base keys prefix Prefix. induction Prefix; intros d Used; simpl in Used.
  - contradiction.
  - destruct Used as [Equal|Used].
    + subst d. exists key. split.
      * intro K. apply H. apply in_or_app. now right.
      * now apply hm_lexical_fact_tree_keyed.
    + now apply IHPrefix.
  - destruct Used as [Equal|Used].
    + subst d. exists key. split.
      * intro K. apply H. apply in_or_app. now right.
      * eapply hm_lexical_law_keyed. exact H1.
    + now apply IHPrefix.
Qed.

(** Исходный закон со своим свежим ключом вместе с префиксом образует
    поздний сегмент, необходимый удалению поздних кадров при replay RHS. *)
Theorem hm_cover_prefix_later :
    forall names keys prefix law key,
    hm_cover_lexical_prefix (key :: names) keys prefix ->
    ~ In key names ->
    hm_environment_keyed_tree key (marked_env law) (marked_body law) ->
    forall c, In c (prefix ++ [law]) ->
      exists k, ~ In k names /\
        hm_environment_keyed_tree k (marked_env c) (marked_body c).
Proof.
  intros names keys prefix law key Prefix Fresh Keyed c Used.
  apply in_app_or in Used. destruct Used as [PrefixUsed|LawUsed].
  - destruct (hm_cover_prefix_keyed_fresh _ _ _ Prefix c PrefixUsed)
      as (k & Outside & Tree).
    exists k. split; [|exact Tree].
    intro InNames. apply Outside. now right.
  - simpl in LawUsed. destruct LawUsed as [Equal|Impossible]; [|contradiction].
    subst c. exists key. auto.
Qed.

(** Базовый хвост содержит исходный закон и строгий старый стек. После
    добавления префикса получается полный обобщённый лексический стек. *)
Theorem hm_cover_prefix_source_lexical :
    forall names keys prefix old law key value,
    hm_cover_lexical_prefix (key :: names) keys prefix ->
    hm_lexical_stack names old -> ~ In key names ->
    hm_lexical_law_at names key value (marked_env law) (marked_body law) ->
    hm_lexical_stack_incl (keys ++ key :: names) (prefix ++ law :: old).
Proof.
  intros names keys prefix old law key value Prefix Old Fresh Law.
  apply hm_cover_prefix_full_stack; [exact Prefix|].
  eapply hm_lexical_incl_push_law with (captured := names).
  - now apply hm_lexical_stack_to_incl.
  - exact Fresh.
  - unfold incl. auto.
  - apply (proj2 (hm_lexical_law_iff_at _ _ _ _ _)).
    now exists value.
Qed.

(** Корректность полного исходного контекста даёт свежесть нового eigen
    относительно как префикса, так и фиксированного старого хвоста. *)
Lemma hm_cover_prefix_eigen_fresh :
    forall base keys prefix root suffix n l,
    hm_cover_lexical_prefix base keys prefix ->
    hm_lexical_stack_incl base root ->
    context_wf n l (erase_context (prefix ++ root ++ suffix)) ->
    ~ In (n, S l) (keys ++ base).
Proof.
  intros base keys prefix root suffix n l Prefix Root WF.
  apply hm_lexical_incl_stack_fresh_eigen with (stack := prefix ++ root) (l := l).
  - now apply hm_cover_prefix_full_stack.
  - unfold erase_context in *. rewrite map_app.
    repeat rewrite map_app in WF.
    apply Forall_app in WF as [P Rest].
    apply Forall_app in Rest as [R S].
    apply Forall_app. auto.
Qed.

(** Настоящий мономорфный кадр λ вводится с eigen-ключом, полученным из
    правила [forall]. Его свежесть выводится из корректности исходного
    контекста, а не задаётся отдельным условием. *)
Theorem hm_cover_prefix_push_lambda :
    forall base keys prefix root suffix n l B (env : environment B)
      (argtype : term (option B)),
    hm_cover_lexical_prefix base keys prefix ->
    hm_lexical_stack_incl base root ->
    context_wf n l (erase_context (prefix ++ root ++ suffix)) ->
    let key := (n, S l) in
    let local := {| marked_binders := option B;
      marked_body := MDAtom hm_binding (Con (BVar None) argtype);
      marked_env := extend_environment (EVar key) env |} in
    hm_cover_lexical_prefix base (key :: keys) (local :: prefix).
Proof.
  intros base keys prefix root suffix n l B env argtype Prefix Root WF.
  cbn zeta. apply hm_cover_prefix_fact.
  - exact Prefix.
  - eapply hm_cover_prefix_eigen_fresh; eauto.
  - simpl. split; [reflexivity|]. eexists. reflexivity.
Qed.

(** Фактический закон [let] захватывает раскрытую активную подсреду;
    введённый [forall] даёт собственный свежий eigen-ключ. *)
Theorem hm_cover_prefix_push_let :
    forall base keys prefix root suffix n l B (env : environment B)
      (value names : term (option B)) captured F,
    hm_cover_lexical_prefix base keys prefix ->
    hm_lexical_stack_incl base root ->
    context_wf n l (erase_context (prefix ++ root ++ suffix)) ->
    incl captured (keys ++ base) ->
    apply_bound_env (extend_environment (EVar (n, S l)) env) value = F ->
    hm_ground_expression F ->
    apply_bound_env (extend_environment (EVar (n, S l)) env) names =
      hm_names captured ->
    let key := (n, S l) in
    let localenv := extend_environment (EVar key) env in
    let local := {| marked_binders := option B;
      marked_body := marked_law 1
        (MGAtom hm_typeof
          (args3 (RuleGuard.rename_binders_term Some value)
            (RuleGuard.rename_binders_term Some names) (BVar None)))
        (MDAtom hm_binding (Con (BVar (Some None)) (BVar None)));
      marked_env := localenv |} in
    hm_cover_lexical_prefix base (key :: keys) (local :: prefix).
Proof.
  intros base keys prefix root suffix n l B env value names captured F
    Prefix Root WF Captured Value Ground Names.
  cbn zeta. eapply hm_cover_prefix_law with (captured := captured).
  - exact Prefix.
  - eapply hm_cover_prefix_eigen_fresh; eauto.
  - exact Captured.
  - change (hm_lexical_law captured (n, S l)
      (extend_environment (EVar (n, S l)) env)
      (marked_law 1
        (MGAtom hm_typeof
          (args3 (RuleGuard.rename_binders_term Some value)
            (RuleGuard.rename_binders_term Some names) (BVar None)))
        (MDAtom hm_binding (Con (BVar (Some None)) (BVar None))))).
    eapply hm_marked_rule_law_lexical; eauto.
Qed.
