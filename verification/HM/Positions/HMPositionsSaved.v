From Stdlib Require Import List Arith.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalTelescope
  HM.Positions.HMPositionsFamily HM.Lexical.HMLexicalStack
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleFormulas.
Require Import HM.Lexical.HMLexicalSuppliedFrames.

Module RF := RuleFormulas.

(** * Сохранённая среда в индексированных фазах HM

    Условия чтения параметризованы подстановкой. Для открытой среды
    [HMInvariantTargetNames] применяет их к целевому решению и к оценкам,
    совпадающим с ним ниже границы позиции. *)

(** Для типизации требуется весь активный стек имён. Поиск индекса может
    рекурсивно рассматривать любой суффикс этого стека. Остальные атомы
    не накладывают условия на упаковку своих аргументов. *)
Definition hm_saved_target (names : list variable)
    (alpha : variable -> runtime_term) (p : nat) (target : runtime_term) : Prop :=
  (p = hm_typeof ->
    exists value typ,
      subst_logical alpha target = args3 value (hm_names names) typ) /\
  (p = hm_lookup ->
    exists prefix suffix index name,
      names = prefix ++ suffix /\
      subst_logical alpha target = args3 index (hm_names suffix) name).

(** Ожидающее eigen-имя вводится [forall], но добавляется к активной
    среде только при последующей локальной импликации или продолжении
    правила. Посылка [rule] использует прежний стек. *)
Fixpoint hm_saved_goal {B} (names : list variable) (pending : option variable)
    (env : environment B) (alpha : variable -> runtime_term)
    (g : RF.goal B) : Prop :=
  (match g in RF.goal C return environment C -> Prop with
  | RF.GAtom p target => fun e =>
      hm_saved_target names alpha p (apply_bound_env e target)
  | RF.GAnd a b | RF.GOr a b => fun e =>
      hm_saved_goal names pending e alpha a /\
      hm_saved_goal names pending e alpha b
  | RF.GExists a => fun e =>
      forall w, hm_saved_goal names pending (extend_environment w e) alpha a
  | RF.GForall a => fun e =>
      forall key, hm_saved_goal names (Some key)
        (extend_environment (EVar key) e) alpha a
  | RF.GImplies d k => fun e =>
      exists key b typ, pending = Some key /\
        d = binding_fact (BVar b) typ /\ e b = EVar key /\
        hm_saved_goal (key :: names) None e alpha k
  | RF.GRule q n a d k => fun e =>
      exists key b typ, pending = Some key /\
        d = binding_fact (BVar (RuleFormulas.binders_outer n b)) typ /\
        e b = EVar key /\ hm_saved_goal names None e alpha q /\
        hm_saved_goal (key :: names) None e alpha k
  | _ => fun _ => True
  end) env.

(** Любая локальная клауза сырого стека имеет фактную схему с собственным
    ключом; статический хвост здесь не рассматривается. *)
Lemma hm_saved_raw_member_fact :
    forall names locals, hm_family_raw_fact_stack names locals ->
    forall c, In c locals ->
    (exists b, hm_binder_fact_tree b (RF.closure_clause c)) \/
    (exists key, hm_supplied_binding key (RF.closure_clause c)).
Proof.
  intros names locals Stack. induction Stack; intros selected Member.
  - contradiction.
  - simpl in Member. destruct Member as [Equal|Member].
    + subst selected. simpl. now left; exists b.
    + now apply IHStack.
  - simpl in Member. destruct Member as [<-|Member].
    + now right; exists key.
    + now apply IHStack.
Qed.

(** Поднятие внешнего имени через телескоп инъективно. *)
Lemma hm_saved_telescope_outer_injective :
    forall n B (b c : B),
    RuleFormulas.binders_outer n b = RuleFormulas.binders_outer n c ->
    b = c.
Proof.
  induction n as [|n IH]; intros B b c Equal; simpl in Equal.
  - exact Equal.
  - inversion Equal. now apply IH.
Qed.
