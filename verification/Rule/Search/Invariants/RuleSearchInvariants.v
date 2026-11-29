From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Rule.Search.RuleSearch.
Require Import Terms Store Substitution.Substitution
  Unification.Unification Rule.RuleFormulas Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive Pure.PureFormulas Rule.Search.Invariants.RuleSearchInvariantsSupport.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.

(** * Структурные инварианты поиска с [GRule]

    Структурная корректность проверяет не только активный узел, но и
    сохранённые продолжения произведений. Для [RRuleProduct] инвариант
    продолжения хранит корректность сохранённых формул, лексического
    окружения, свежих имён [rr_fresh] и хранилища образов [rr_match_store];
    из этих данных выводится корректность вычисленной производной
    программной формулы.
    Корректность данных продолжения сама по себе не говорит о наличии
    ответа или семантической корректности поиска. Сохранение структурного
    инварианта на каждом живом шаге ниже даёт будущую готовность, но не
    завершение и не существование ответа. *)

(** Корректность обычного продолжения при заданной нижней границе счётчика. *)
Definition continuation_wf (bound : nat) (k : continuation) : Prop :=
  RF.context_wf bound (rcont_level k) (rcont_context k) /\
  @PureFormulas.environment_wf _ bound (rcont_level k) (rcont_env k) /\
  RF.goal_wf bound (rcont_level k) (rcont_goal k).

(** Корректность сохранённых формул [GRule], свежих имён и хранилища
    образов сопоставления.

    Кроме лексического окружения и формул, инвариант хранит две гарантии
    фазы подготовки, без которых производная программная формула не обязана
    быть корректной:

    - [fresh_names_wf bound (rr_level k) (rr_fresh k)]: все выделенные
      имена лежат ниже границы [bound] и имеют уровень [rr_level k];
    - [match_store_wf bound (rr_level k) (rr_match_store k)]: каждый образ
      хранилища сопоставления корректен на границе [bound] и уровне
      [rr_level k].

    Эти гарантии устанавливаются успешной подготовкой
    ([prepare_rule_continuation_wf]) и монотонны по границе
    ([rule_continuation_wf_mono]); именно они позволяют вывести истинное
    обязательство для производной программной формулы из
    [RulePreparationDerive.derive_wf]. *)
Definition rule_continuation_wf (bound : nat)
    (k : rule_continuation) : Prop :=
  RF.context_wf bound (rr_level k) (rr_context k) /\
  @PureFormulas.environment_wf _ bound (rr_level k) (rr_env k) /\
  RF.goal_wf bound (rr_level k) (rr_query k) /\
  RF.goal_wf bound (rr_level k) (rr_open_premise k) /\
  RF.clause_wf bound (rr_level k) (rr_open_conclusion k) /\
  RF.goal_wf bound (rr_level k) (rr_continuation k) /\
  fresh_names_wf bound (rr_level k) (rr_fresh k) /\
  match_store_wf bound (rr_level k) (rr_match_store k).

(** Явное обязательство для производной: на структурно корректных входных
    данных результат [derive_ctx] является корректной программной формулой.
    В нём нет предположения о наличии ответа, о готовности продолжения или
    о полном ответе поиска.

    В отличие от прежней формулировки, предпосылка
    [rule_continuation_wf] теперь содержит корректность всех образов
    [rr_match_store] и свежих имён [rr_fresh], поэтому обязательство
    истинно; оно доказано ниже в [derive_clause_wf_obligation_holds]
    выведением из уже доказанной [RulePreparationDerive.derive_wf]. Ложность прежней
    формулировки зафиксирована в
    [tests.RuleSearchInvariantsExamples.legacy_derive_clause_wf_obligation_false]. *)
Definition derive_clause_wf_obligation : Prop :=
  forall (k : rule_continuation) (s : state)
    (S : store_normalizes (store s)),
    state_wf s -> rule_continuation_wf (next_id s) k ->
    RF.clause_wf (next_id s) (rr_level k)
      (RD.derive_ctx s S (rr_env k) (rr_query k)
        (rr_open_premise k) (rr_open_conclusion k)
        (rr_fresh k) (rr_match_store k) (rr_context k)).

(** Новое обязательство выполнено: его даёт [RulePreparationDerive.derive_wf].
    Предпосылки [derive_wf] в точности покрываются [state_wf] (ограниченность
    и охваченность хранилища состояния) и усиленным [rule_continuation_wf]
    (корректность образов [sigma] и открытого заключения). *)
Theorem derive_clause_wf_obligation_holds : derive_clause_wf_obligation.
Proof.
  intros k s S SW [CW [EW [QW [AW [DW [KW [FW MW]]]]]]].
  unfold RD.derive_ctx.
  eapply RD.derive_wf.
  - exact (proj1 SW).
  - exact (proj2 (proj2 SW)).
  - exact MW.
  - exact DW.
Qed.

(** Инвариант указывает нижнюю границу всех активных состояний, а в
    произведениях хранит отдельную границу для левой ветви и продолжения. *)
Fixpoint tree_structural (bound : nat) (tree : search_tree) : Prop :=
  match tree with
  | RLeaf ctx env level g s =>
      leaf_wf ctx env level g s /\ bound <= next_id s
  | RSelect ctx rest level _ target s =>
      select_wf ctx rest level target s /\ bound <= next_id s
  | RBackchain ctx env level d _ target s =>
      backchain_wf ctx env level d target s /\ bound <= next_id s
  | RPrepare ctx env level q n a d k s =>
      prepare_wf ctx env level q n a d k s /\ bound <= next_id s
  | RSum lhs rhs =>
      tree_structural bound lhs /\ tree_structural bound rhs
  | RProduct lhs k =>
      exists inner, bound <= inner /\ tree_structural inner lhs /\
        continuation_wf inner k
  | RRuleProduct lhs k =>
      exists inner, bound <= inner /\ tree_structural inner lhs /\
        rule_continuation_wf inner k
  end.

(** Корректность контекста монотонна по счётчику и уровню. *)
Lemma context_wf_mono : forall ctx n m level level',
    n <= m -> level <= level' -> RF.context_wf n level ctx ->
    RF.context_wf m level' ctx.
Proof.
  intros ctx n m level level' N L W.
  unfold RF.context_wf in *.
  eapply Forall_impl; [|exact W].
  intros [B d env] [E D]. simpl in *.
  split.
  - intros x. eapply PureFormulas.runtime_wf_mono; eauto.
  - eapply (proj2 RF.formulas_wf_mono) with
      (n := n) (m := m) (k := level) (l := level'); eauto.
Qed.

(** Корректность окружения монотонна по границе и уровню. *)
Lemma environment_wf_mono : forall B (env : environment B) n m level level',
    n <= m -> level <= level' -> @PureFormulas.environment_wf B n level env ->
    @PureFormulas.environment_wf B m level' env.
Proof.
  intros B env n m level level' N L W x.
  eapply PureFormulas.runtime_wf_mono; eauto.
Qed.

(** Расширение окружения корректно для новой логической переменной и для
    eigen-переменной следующего уровня. *)
Lemma extend_environment_wf : forall B (env : environment B) s level,
    @PureFormulas.environment_wf B (next_id s) level env ->
    @PureFormulas.environment_wf (option B) (S (next_id s)) level
      (extend_environment (fst (fresh level s)) env) /\
    @PureFormulas.environment_wf (option B) (S (next_id s)) (S level)
      (extend_environment (EVar (next_id s, S level)) env).
Proof.
  intros B env s level W. split; intros [x|]; simpl.
  - eapply PureFormulas.runtime_wf_mono with
      (n := next_id s) (m := S (next_id s)) (k := level) (l := level).
    + lia.
    + lia.
    + exact (W x).
  - unfold PureFormulas.runtime_wf, proof_term, ids_below. simpl.
    split; [intros i [<-|[]]; lia|simpl; lia].
  - eapply PureFormulas.runtime_wf_mono with
      (n := next_id s) (m := S (next_id s))
      (k := level) (l := S level).
    + lia.
    + lia.
    + exact (W x).
  - unfold PureFormulas.runtime_wf, proof_term, ids_below. simpl.
    split; [intros i [<-|[]]; lia|simpl; lia].
Qed.

(** Выделение одной свежей переменной сохраняет корректность состояния. *)
Lemma state_wf_fresh : forall s level,
    state_wf s -> state_wf (snd (fresh level s)).
Proof.
  intros s level W. unfold fresh. simpl.
  replace (S (next_id s)) with (next_id s + 1) by lia.
  apply state_wf_grow. exact W.
Qed.

(** Успешная унификация пары корректных термов сохраняет корректность
    состояния и не уменьшает счётчик. *)
Lemma unification_state_wf_pair : forall a b s out,
    state_wf s -> ids_below (next_id s) a -> ids_below (next_id s) b ->
    unify [(a, b)] s (Some out) ->
    state_wf out /\ next_id s <= next_id out.
Proof.
  intros a b s out State A B Unify.
  assert (Bounds : equations_below (next_id s) [(a, b)]).
  { constructor; [simpl; split; assumption|constructor]. }
  eapply unify_state_wf; eauto.
Qed.

(** Раскрытие локальной импликации сохраняет корректность листа. *)
Lemma implies_leaf_wf : forall B ctx (env : environment B) level d g s,
    leaf_wf ctx env level (RF.GImplies d g) s ->
    leaf_wf
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: ctx) env level g s.
Proof.
  intros B ctx env level d g s [State [Ctx [Env [D G]]]].
  split; [exact State|]. split.
  - constructor; [simpl; split; assumption|exact Ctx].
  - split; assumption.
Qed.

(** Квантор существования открывает связанную переменную свежей логической
    переменной [LVar]; корректность окружения сохраняется. *)
Lemma exists_leaf_wf : forall B ctx (env : environment B) level g s,
    leaf_wf ctx env level (RF.GExists g) s ->
    leaf_wf ctx (extend_environment (fst (fresh level s)) env) level g
      (snd (fresh level s)).
Proof.
  intros B ctx env level g s [State [Ctx [Env G]]].
  simpl in G |- *. destruct (extend_environment_wf B env s level Env)
    as [Env' _].
  split; [exact (state_wf_fresh s level State)|]. split.
  - eapply context_wf_mono with
      (n := next_id s) (m := S (next_id s))
      (level := level) (level' := level).
    + lia.
    + lia.
    + exact Ctx.
  - split; [exact Env'|].
    eapply (proj1 RF.formulas_wf_mono) with
      (n := next_id s) (m := S (next_id s))
      (k := level) (l := level).
    + lia.
    + lia.
    + exact G.
Qed.

(** Всеобщий квантор добавляет eigen-переменную и повышает уровень. *)
Lemma forall_leaf_wf : forall B ctx (env : environment B) level g s,
    leaf_wf ctx env level (RF.GForall g) s ->
    leaf_wf ctx
      (extend_environment (EVar (next_id s, S level)) env) (S level) g
      {| store := store s; next_id := S (next_id s) |}.
Proof.
  intros B ctx env level g s [State [Ctx [Env G]]].
  simpl in G |- *. destruct (extend_environment_wf B env s level Env)
    as [_ Env'].
  split.
  - replace (S (next_id s)) with (next_id s + 1) by lia.
    apply state_wf_grow. exact State.
  - split.
    + eapply context_wf_mono with
        (n := next_id s) (m := S (next_id s))
        (level := level) (level' := S level).
      * lia.
      * lia.
      * exact Ctx.
    + split; [exact Env'|].
      eapply (proj1 RF.formulas_wf_mono) with
        (n := next_id s) (m := S (next_id s))
        (k := level) (l := S level).
      * lia.
      * lia.
      * exact G.
Qed.

(** Атом корректного листа переводится в корректный узел выбора. *)
Lemma atom_select_wf : forall B ctx (env : environment B) level p t u s,
    leaf_wf ctx env level (RF.GAtom p t) s ->
    instantiate env t = u -> select_wf ctx ctx level u s.
Proof.
  intros B ctx env level p t u s [State [Ctx [Env T]]] Inst.
  unfold select_wf. split; [exact State|]. split; [exact Ctx|].
  split; [exact Ctx|]. eapply PureFormulas.instantiate_wf; eauto.
Qed.

(** Первый элемент корректного контекста порождает корректный обратный
    вывод и корректный поиск по оставшемуся хвосту. *)
Lemma select_cons_wf : forall ctx B d (env : environment B) rest level
    target s,
    select_wf ctx
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: rest) level target s ->
    backchain_wf ctx env level d target s /\
    select_wf ctx rest level target s.
Proof.
  intros ctx B d env rest level target s
    [State [Ctx [Remaining Target]]].
  inversion Remaining as [|c cs Head Tail]; subst.
  unfold RF.closure_wf in Head. simpl in Head.
  destruct Head as [Env Clause]. split.
  - unfold backchain_wf. split; [exact State|]. split; [exact Ctx|].
    split; [exact Env|]. split; assumption.
  - unfold select_wf. split; [exact State|]. split; [exact Ctx|].
    split; assumption.
Qed.

(** Обратный вывод универсальной программной формулы расширяет окружение. *)
Lemma back_forall_wf : forall B ctx (env : environment B) level d target s,
    backchain_wf ctx env level (RF.DForall d) target s ->
    backchain_wf ctx (extend_environment (fst (fresh level s)) env) level d
      target (snd (fresh level s)).
Proof.
  intros B ctx env level d target s [State [Ctx [Env [Clause Target]]]].
  simpl in Clause |- *.
  destruct (extend_environment_wf B env s level Env) as [Env' _].
  split; [exact (state_wf_fresh s level State)|]. split.
  - eapply context_wf_mono with
      (n := next_id s) (m := S (next_id s))
      (level := level) (level' := level).
    + lia.
    + lia.
    + exact Ctx.
  - split; [exact Env'|]. split.
    + eapply (proj2 RF.formulas_wf_mono) with
        (n := next_id s) (m := S (next_id s))
        (k := level) (l := level).
      * lia.
      * lia.
      * exact Clause.
    + eapply PureFormulas.runtime_wf_mono with
        (n := next_id s) (m := S (next_id s))
        (k := level) (l := level).
      * lia.
      * lia.
      * exact Target.
Qed.

(** Успешное сопоставление головы импликации сохраняет корректность её тела. *)
Lemma back_implies_success_wf : forall B ctx (env : environment B) level
    body p head target s h out,
    backchain_wf ctx env level (RF.DImplies body p head) target s ->
    instantiate env head = h -> unify [(h, target)] s (Some out) ->
    leaf_wf ctx env level body out /\ next_id s <= next_id out.
Proof.
  intros B ctx env level body p head target s h out
    [State [Ctx [Env [[Body Head] Target]]]] Inst Unify.
  destruct (PureFormulas.instantiate_wf head env (next_id s) level h
    Head Env Inst) as [HeadIds HeadScoped].
  destruct Target as [TargetIds TargetScoped].
  destruct (unification_state_wf_pair h target s out State HeadIds TargetIds
    Unify) as [State' Bound].
  split; [|exact Bound]. unfold leaf_wf. split; [exact State'|]. split.
  - eapply context_wf_mono with
      (n := next_id s) (m := next_id out)
      (level := level) (level' := level).
    + lia.
    + lia.
    + exact Ctx.
  - split.
    + intros x. eapply PureFormulas.runtime_wf_mono with
        (n := next_id s) (m := next_id out)
        (k := level) (l := level).
      * lia.
      * lia.
      * exact (Env x).
    + eapply (proj1 RF.formulas_wf_mono) with
        (n := next_id s) (m := next_id out) (k := level) (l := level).
      * lia.
      * lia.
      * exact Body.
Qed.

(** Раскрытие конъюнкции создаёт корректные левый узел и продолжение. *)
Lemma structural_and_successor : forall B ctx (env : environment B) level
    a b s bound,
    tree_structural bound (RLeaf ctx env level (RF.GAnd a b) s) ->
    tree_structural bound
      (RProduct (RLeaf ctx env level a s)
        {| rcont_context := ctx; rcont_binders := B; rcont_env := env;
           rcont_level := level; rcont_goal := b |}).
Proof.
  intros B ctx env level a b s bound [[State [Ctx [Env [A GoalB]]]] Bound].
  simpl. exists (next_id s). split; [exact Bound|]. split.
  - simpl. split.
    + unfold leaf_wf. split; [exact State|]. split; [exact Ctx|].
      split; [exact Env|exact A].
    + lia.
  - unfold continuation_wf. simpl. split; [exact Ctx|].
    split; [exact Env|exact GoalB].
Qed.

(** Раскрытие дизъюнкции сохраняет структуру обеих альтернатив. *)
Lemma structural_or_successor : forall B ctx (env : environment B) level
    a b s bound,
    tree_structural bound (RLeaf ctx env level (RF.GOr a b) s) ->
    tree_structural bound
      (RSum (RLeaf ctx env level a s) (RLeaf ctx env level b s)).
Proof.
  intros B ctx env level a b s bound
    [[State [Ctx [Env [A GoalRight]]]] Bound].
  simpl. split.
  - split.
    + unfold leaf_wf. split; [exact State|]. split; [exact Ctx|].
      split; [exact Env|exact A].
    + exact Bound.
  - split.
    + unfold leaf_wf. split; [exact State|]. split; [exact Ctx|].
      split; [exact Env|exact GoalRight].
    + exact Bound.
Qed.

(** Разложение программной конъюнкции сохраняет корректность обеих ветвей. *)
Lemma structural_back_and_successor : forall B ctx (env : environment B)
    level d e p target s bound,
    tree_structural bound
      (RBackchain ctx env level (RF.DAnd d e) p target s) ->
    tree_structural bound
      (RSum (RBackchain ctx env level d p target s)
        (RBackchain ctx env level e p target s)).
Proof.
  intros B ctx env level d e p target s bound
    [[State [Ctx [Env [Clause Target]]]] Bound].
  simpl in Clause. destruct Clause as [D E].
  assert (BackD : backchain_wf ctx env level d target s).
  { unfold backchain_wf. split; [exact State|]. split; [exact Ctx|].
    split; [exact Env|]. split; assumption. }
  assert (BackE : backchain_wf ctx env level e target s).
  { unfold backchain_wf. split; [exact State|]. split; [exact Ctx|].
    split; [exact Env|]. split; assumption. }
  change (tree_structural bound (RBackchain ctx env level d p target s) /\
    tree_structural bound (RBackchain ctx env level e p target s)).
  split; simpl; split; assumption.
Qed.

(** Обычное продолжение остаётся корректным при увеличении границы;
    сохранённый уровень при этом не меняется. *)
Lemma continuation_wf_mono : forall k n m,
    n <= m -> continuation_wf n k -> continuation_wf m k.
Proof.
  intros k n m N [C [E G]]. unfold continuation_wf. split.
  - eapply context_wf_mono; eauto.
  - split.
    + eapply environment_wf_mono; eauto.
    + eapply (proj1 RF.formulas_wf_mono) with
        (n := n) (m := m) (k := rcont_level k) (l := rcont_level k).
      * exact N.
      * lia.
      * exact G.
Qed.

(** Все компоненты продолжения [GRule] ослабляются по границе. *)
Lemma rule_continuation_wf_mono : forall k n m,
    n <= m -> rule_continuation_wf n k -> rule_continuation_wf m k.
Proof.
  intros k n m N [C [E [Q [A [D [K [F S]]]]]]].
  unfold rule_continuation_wf. split.
  - eapply context_wf_mono with
      (n := n) (m := m) (level := rr_level k) (level' := rr_level k).
    + exact N.
    + lia.
    + exact C.
  - split.
    + eapply environment_wf_mono with
        (n := n) (m := m) (level := rr_level k) (level' := rr_level k).
      * exact N.
      * lia.
      * exact E.
    + split.
      * eapply (proj1 RF.formulas_wf_mono) with
          (n := n) (m := m) (k := rr_level k) (l := rr_level k).
        -- exact N.
        -- lia.
        -- exact Q.
      * split.
        -- eapply (proj1 RF.formulas_wf_mono) with
            (n := n) (m := m) (k := rr_level k) (l := rr_level k).
           ++ exact N.
           ++ lia.
           ++ exact A.
        -- split.
           ++ eapply (proj2 RF.formulas_wf_mono) with
               (n := n) (m := m) (k := rr_level k) (l := rr_level k).
              ** exact N.
              ** lia.
              ** exact D.
           ++ split.
              ** eapply (proj1 RF.formulas_wf_mono) with
                  (n := n) (m := m) (k := rr_level k) (l := rr_level k).
                 --- exact N.
                 --- lia.
                 --- exact K.
              ** split.
                 --- eapply fresh_names_wf_mono; eauto.
                 --- eapply match_store_wf_mono with
                       (sigma := rr_match_store k) (n := n) (m := m)
                       (k := rr_level k) (l := rr_level k);
                       [exact N|lia|exact S].
Qed.

(** Структурная корректность ослабляется при уменьшении нижней границы. *)
Lemma tree_structural_weaken : forall tree n m,
    n <= m -> tree_structural m tree -> tree_structural n tree.
Proof.
  induction tree as
    [B ctx env level g s|ctx rest level p target s|
     B ctx env level d p target s|B ctx env level q arity a d k s|
     lhs IHlhs rhs IHrhs|lhs IHlhs k|lhs IHlhs k];
    simpl; intros n m N W.
  - destruct W as [Leaf Bound]. split; [exact Leaf|lia].
  - destruct W as [Select Bound]. split; [exact Select|lia].
  - destruct W as [Backchain Bound]. split; [exact Backchain|lia].
  - destruct W as [Prepare Bound]. split; [exact Prepare|lia].
  - destruct W as [Left Right]. split; [eauto|eauto].
  - destruct W as [inner [Bound [Left Continue]]].
    exists inner. split; [lia|]. split; assumption.
  - destruct W as [inner [Bound [Left Continue]]].
    exists inner. split; [lia|]. split; assumption.
Qed.

(** Структурный инвариант влечёт локальную готовность активных узлов. *)
Lemma tree_structural_ready : forall tree bound,
    tree_structural bound tree -> tree_ready tree.
Proof.
  induction tree as
    [B ctx env level g s|ctx rest level p target s|
     B ctx env level d p target s|B ctx env level q n a d k s|
     lhs IHlhs rhs IHrhs|lhs IHlhs k|lhs IHlhs k];
    simpl; intros bound W.
  - exact (proj1 W).
  - exact (proj1 W).
  - exact (proj1 W).
  - exact (proj1 W).
  - destruct W as [Left Right]. split; [eauto|eauto].
  - destruct W as [inner [_ [Left _]]]. eauto.
  - destruct W as [inner [_ [Left _]]]. eauto.
Qed.

(** Корректный начальный лист имеет структурный инвариант на своей границе. *)
Lemma leaf_structural_initial : forall B ctx (env : environment B)
    level (g : RF.goal B) s,
    leaf_wf ctx env level g s ->
    tree_structural (next_id s) (RLeaf ctx env level g s).
Proof. intros; simpl; split; auto. Qed.

(** Правильное продолжение даёт структурно корректный возобновлённый лист. *)
Lemma structural_resume : forall k bound s,
    continuation_wf bound k -> state_wf s -> bound <= next_id s ->
    tree_structural bound (resume k s).
Proof.
  intros k bound s [C [E G]] S B. simpl. split; [|exact B].
  unfold leaf_wf. split; [exact S|]. split.
  - eapply context_wf_mono with
      (n := bound) (m := next_id s)
      (level := rcont_level k) (level' := rcont_level k).
    + exact B.
    + lia.
    + exact C.
  - split.
    + intros x. eapply PureFormulas.runtime_wf_mono with
        (n := bound) (m := next_id s)
        (k := rcont_level k) (l := rcont_level k).
      * exact B.
      * lia.
      * exact (E x).
    + eapply (proj1 RF.formulas_wf_mono) with
        (n := bound) (m := next_id s)
        (k := rcont_level k) (l := rcont_level k).
      * exact B.
      * lia.
      * exact G.
Qed.

(** Корректность производной программной формулы позволяет корректно
    возобновить [GRule]. *)
Lemma structural_resume_rule : forall (DeriveWF : derive_clause_wf_obligation)
    k bound s (S : store_normalizes (store s)),
    rule_continuation_wf bound k -> state_wf s -> bound <= next_id s ->
    tree_structural bound (resume_rule k s S).
Proof.
  intros DeriveWF k bound s S K SW B.
  assert (Know : rule_continuation_wf (next_id s) k).
  { eapply rule_continuation_wf_mono; eauto. }
  pose proof (DeriveWF k s S SW Know) as Derived.
  destruct Know as [CW [EW [QW [AW [DW [KW [FW MW]]]]]]].
  unfold resume_rule. simpl. split; [|exact B].
  unfold leaf_wf. split; [exact SW|]. split.
  - constructor.
    + simpl. split; [exact EW|exact Derived].
    + exact CW.
  - split.
    + exact EW.
    + exact KW.
Qed.

(** Продолжение [GRule] после подготовки корректно при новой границе. *)
Lemma prepare_rule_continuation_wf : forall B ctx env level q n a d k s
    (S : store_normalizes (store s)) vs a' d' sigma s',
    prepare_wf ctx env level q n a d k s ->
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
    rule_continuation_wf (next_id s')
      {| rr_context := ctx; rr_binders := B; rr_env := env;
         rr_level := level; rr_query := q; rr_open_premise := a';
         rr_open_conclusion := d'; rr_fresh := vs;
         rr_match_store := sigma; rr_continuation := k |}.
Proof.
  intros B ctx env level q n a d k s S vs a' d' sigma s'
    [State [Ctx [Env [Query [Premise [Conclusion Continuation]]]]]]
    Prepared.
  destruct (prepare_state_invariant B level s S env q n a d vs a' d'
      sigma s' State Prepared) as [State' [Next StoreSame]].
  assert (PrepareWf : prepare_wf ctx env level q n a d k s).
  { exact (conj State (conj Ctx (conj Env
      (conj Query (conj Premise (conj Conclusion Continuation)))))). }
  destruct (prepare_opened_formulas_wf B ctx level s S env q n a d k
      vs a' d' sigma s' PrepareWf Prepared) as [Premise' Conclusion'].
  assert (Bound' : next_id s <= next_id s') by lia.
  unfold rule_continuation_wf. split.
  - eapply context_wf_mono with
      (n := next_id s) (m := next_id s')
      (level := level) (level' := level).
    + exact Bound'.
    + lia.
    + exact Ctx.
  - split.
    + eapply environment_wf_mono with
        (n := next_id s) (m := next_id s')
        (level := level) (level' := level).
      * exact Bound'.
      * lia.
      * exact Env.
    + split.
      * eapply (proj1 RF.formulas_wf_mono) with
          (n := next_id s) (m := next_id s') (k := level) (l := level).
        -- exact Bound'.
        -- lia.
        -- exact Query.
      * split; [rewrite Next; exact Premise'|].
        split; [rewrite Next; exact Conclusion'|].
        split.
        -- eapply (proj1 RF.formulas_wf_mono) with
             (n := next_id s) (m := next_id s') (k := level) (l := level).
           ++ exact Bound'.
           ++ lia.
           ++ exact Continuation.
        -- split.
           ++ exact (prepare_fresh_names_wf B level s S env q n a d
                vs a' d' sigma s' Prepared).
           ++ eapply match_store_wf_mono with
                (sigma := sigma) (n := next_id s) (m := next_id s')
                (k := level) (l := level).
              ** exact Bound'.
              ** lia.
              ** eapply prepare_match_store_wf_of_wf;
                   [exact State|exact Query|exact Env|exact Prepared].
Qed.

(** Успешная подготовка создаёт структурно корректные query и
    rule-continuation узлы с обновлённой границей. *)
Lemma prepare_success_structural : forall B ctx env level q n a d k
    s bound (S : store_normalizes (store s)) vs a' d' sigma s',
    prepare_wf ctx env level q n a d k s ->
    bound <= next_id s ->
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
    tree_structural bound
      (RRuleProduct (RLeaf ctx env level q s')
        {| rr_context := ctx; rr_binders := B; rr_env := env;
           rr_level := level; rr_query := q; rr_open_premise := a';
           rr_open_conclusion := d'; rr_fresh := vs;
           rr_match_store := sigma; rr_continuation := k |}).
Proof.
  intros B ctx env level q n a d k s bound S vs a' d' sigma s'
    [State [Ctx [Env [Query [Premise [Conclusion Continuation]]]]]]
    Bound Prepared.
  destruct (prepare_state_invariant B level s S env q n a d vs a' d'
      sigma s' State Prepared) as [State' [Next StoreSame]].
  assert (Grow : next_id s <= next_id s') by lia.
  pose proof (prepare_rule_continuation_wf B ctx env level q n a d k s S
      vs a' d' sigma s' (conj State (conj Ctx
        (conj Env (conj Query (conj Premise (conj Conclusion Continuation))))))
      Prepared) as RuleWf.
  simpl. exists (next_id s'). split; [lia|]. split.
  - simpl. split; [|lia]. unfold leaf_wf. split; [exact State'|].
    split.
    + eapply context_wf_mono with
        (n := next_id s) (m := next_id s')
        (level := level) (level' := level).
      * exact Grow.
      * lia.
      * exact Ctx.
    + split.
      * eapply environment_wf_mono with
          (n := next_id s) (m := next_id s')
          (level := level) (level' := level).
        -- exact Grow.
        -- lia.
        -- exact Env.
      * eapply (proj1 RF.formulas_wf_mono) with
          (n := next_id s) (m := next_id s') (k := level) (l := level).
        -- exact Grow.
        -- lia.
        -- exact Query.
  - exact RuleWf.
Qed.

(** Ответ безопасен, когда его состояние корректно и его счётчик не ниже
    проверяемой границы. *)
Definition answer_safe (bound : nat) (l : label) : Prop :=
  match l with
  | RAnswer s => state_wf s /\ bound <= next_id s
  | _ => True
  end.

(** Каждый узел, кроме трёх планировщиков, считается атомарным для
    структурной индукции по отношению шага. *)
Definition atomic_tree (tree : search_tree) : Prop :=
  match tree with
  | RSum _ _ | RProduct _ _ | RRuleProduct _ _ => False
  | _ => True
  end.

(** Сумма сохраняет структуру обеих ветвей при каждом непосредственном шаге. *)
Lemma structural_sum_step : forall lhs rhs bound l next,
    tree_structural bound (RSum lhs rhs) ->
    (forall a result, step lhs a result ->
      (match result with
       | RStop => True
       | RRunning t => tree_structural bound t
       end) /\ answer_safe bound a) ->
    step (RSum lhs rhs) l next ->
    (match next with
     | RStop => True
     | RRunning t => tree_structural bound t
     end) /\ answer_safe bound l.
Proof.
  intros lhs rhs bound l next [Left Right] IH Step.
  inversion Step; subst.
  - match goal with H : step lhs l RStop |- _ =>
      destruct (IH l RStop H) as [_ Safe] end.
    simpl. exact (conj Right Safe).
  - match goal with H : step lhs l (RRunning left') |- _ =>
      destruct (IH l (RRunning left') H) as [Ready Safe] end.
    simpl. exact (conj (conj Right Ready) Safe).
Qed.

(** Продолжение обычного произведения и его левая ветвь сохраняют структуру;
    ответы возобновляют продолжение с доказанной границей. *)
Lemma structural_product_step : forall lhs k bound l next,
    tree_structural bound (RProduct lhs k) ->
    (forall inner a result, tree_structural inner lhs ->
      step lhs a result ->
      (match result with
       | RStop => True
       | RRunning t => tree_structural inner t
       end) /\ answer_safe inner a) ->
    step (RProduct lhs k) l next ->
    (match next with
     | RStop => True
     | RRunning t => tree_structural bound t
     end) /\ l = RTick.
Proof.
  intros lhs k bound l next [inner [Bound [Left Continue]]] IH Step.
  inversion Step; subst.
  - simpl. auto.
  - match goal with H : step lhs ?a (RRunning ?u) |- _ =>
      change (tree_structural bound (RProduct u k) /\ RTick = RTick);
      split; [|reflexivity];
      destruct (IH inner a (RRunning u) Left H) as [Left' _];
      exists inner; split; [exact Bound|]; split; assumption end.
  - match goal with H : step lhs (RAnswer ?s) RStop |- _ =>
      change (tree_structural bound (resume k s) /\ RTick = RTick);
      split; [|reflexivity];
      destruct (IH inner (RAnswer s) RStop Left H)
        as [_ [State AnswerBound]];
      eapply tree_structural_weaken with (n := bound) (m := inner);
      [exact Bound|eapply structural_resume; eauto] end.
  - match goal with H : step lhs (RAnswer ?s) (RRunning ?u) |- _ =>
      change (tree_structural bound
        (RSum (resume k s) (RProduct u k)) /\ RTick = RTick);
      split; [|reflexivity]; split;
      [destruct (IH inner (RAnswer s) (RRunning u) Left H)
         as [Left' [State AnswerBound]];
       eapply tree_structural_weaken with (n := bound) (m := inner);
       [exact Bound|eapply structural_resume; eauto]
      |destruct (IH inner (RAnswer s) (RRunning u) Left H)
         as [Left' [State AnswerBound]];
       exists inner; split; [exact Bound|]; split; assumption] end.
Qed.

(** Продолжение [GRule] сохраняет структуру при каждом шаге query; для
    ответа единственное дополнительное обязательство — корректность [derive]. *)
Lemma structural_rule_product_step :
    forall (DeriveWF : derive_clause_wf_obligation) lhs k bound l next,
    tree_structural bound (RRuleProduct lhs k) ->
    (forall inner a result, tree_structural inner lhs ->
      step lhs a result ->
      (match result with
       | RStop => True
       | RRunning t => tree_structural inner t
       end) /\ answer_safe inner a) ->
    step (RRuleProduct lhs k) l next ->
    (match next with
     | RStop => True
     | RRunning t => tree_structural bound t
     end) /\ l = RTick.
Proof.
  intros DeriveWF lhs k bound l next
    [inner [Bound [Left Continue]]] IH Step.
  inversion Step; subst.
  - simpl. auto.
  - match goal with H : step lhs ?a (RRunning ?u) |- _ =>
      change (tree_structural bound (RRuleProduct u k) /\ RTick = RTick);
      split; [|reflexivity];
      destruct (IH inner a (RRunning u) Left H) as [Left' _];
      exists inner; split; [exact Bound|]; split; assumption end.
  - match goal with H : step lhs (RAnswer ?s) RStop |- _ =>
      change (tree_structural bound (resume_rule k s S) /\ RTick = RTick);
      split; [|reflexivity];
      destruct (IH inner (RAnswer s) RStop Left H)
        as [_ [State AnswerBound]];
      eapply tree_structural_weaken with (n := bound) (m := inner);
      [exact Bound|eapply structural_resume_rule; eauto] end.
  - match goal with H : step lhs (RAnswer ?s) (RRunning ?u) |- _ =>
      change (tree_structural bound
        (RSum (resume_rule k s S) (RRuleProduct u k)) /\ RTick = RTick);
      split; [|reflexivity]; split;
      [destruct (IH inner (RAnswer s) (RRunning u) Left H)
         as [Left' [State AnswerBound]];
       eapply tree_structural_weaken with (n := bound) (m := inner);
       [exact Bound|eapply structural_resume_rule; eauto]
      |destruct (IH inner (RAnswer s) (RRunning u) Left H)
         as [Left' [State AnswerBound]];
       exists inner; split; [exact Bound|]; split; assumption] end.
Qed.

(** Атомарный узел сохраняет структурный инвариант; в случае ответа также
    сохраняются корректность состояния и граница счётчика. *)
Lemma structural_atomic_step : forall tree l next bound,
    atomic_tree tree -> tree_structural bound tree -> step tree l next ->
    (match next with
     | RStop => True
     | RRunning u => tree_structural bound u
     end) /\ answer_safe bound l.
Proof.
  intros tree l next bound Atomic W Step.
  inversion Step; subst; simpl in Atomic; try contradiction;
    simpl in W |- *; try tauto.
  all: try solve [split; [apply structural_or_successor; exact W|exact I]].
  all: try solve [split; [apply structural_and_successor; exact W|exact I]].
  all: try solve [split;
    [apply structural_back_and_successor; exact W|exact I]].
  all: try solve [destruct W as [W Bound]; split; [split|];
    eauto using exists_leaf_wf, forall_leaf_wf, implies_leaf_wf,
      atom_select_wf, back_forall_wf; simpl; try lia].
  all: try solve [destruct W as [[State [Ctx [Env [Clause Target]]]] Bound];
    split; [simpl; unfold backchain_wf; tauto|exact I]].
  all: try solve [destruct W as [W Bound];
    match goal with U : unify _ _ (Some _) |- _ =>
      destruct (back_implies_success_wf _ _ _ _ _ _ _ _ _ _ W eq_refl U)
        as [Leaf NextBound] end;
    split; [split; [exact Leaf|lia]|exact I]].
  all: try solve [destruct W as [[State [Ctx [Env [A B]]]] Bound];
    destruct (PureFormulas.instantiate_wf _ _ _ _ _ A Env eq_refl)
      as [IdsA ScopedA];
    destruct (PureFormulas.instantiate_wf _ _ _ _ _ B Env eq_refl)
      as [IdsB ScopedB];
    match goal with U : unify _ _ (Some _) |- _ =>
      destruct (unification_state_wf_pair _ _ _ _ State IdsA IdsB U)
        as [Out NextBound] end;
    split; [exact I|split; [exact Out|lia]]].
  all: try solve [destruct W as [[State [Ctx [Env [Clause Target]]]] Bound];
    destruct (PureFormulas.instantiate_wf _ _ _ _ _ Clause Env eq_refl)
      as [Ids Scoped];
    destruct Target as [TargetIds TargetScoped];
    match goal with U : unify _ _ (Some _) |- _ =>
      destruct (unification_state_wf_pair _ _ _ _ State Ids TargetIds U)
        as [Out NextBound] end;
    split; [exact I|split; [exact Out|lia]]].
  all: try solve [destruct W as [Prepare Bound];
    destruct Prepare as [State [Ctx [Env [Q [A [D K]]]]]];
    split; [exact I|exact I]].
  all: try solve [destruct W as [[State [Ctx [Env [Q [A [D K]]]]]] Bound];
    eapply prepare_success_structural; eauto].
  - destruct W as [Leaf Bound]. destruct Leaf as [State _].
    split; [exact I|]. split; assumption.
  - destruct W as [[State [Ctx [Env [A GoalB]]]] Bound].
    destruct (PureFormulas.instantiate_wf _ _ _ _ _ A Env eq_refl)
      as [IdsA _].
    destruct (PureFormulas.instantiate_wf _ _ _ _ _ GoalB Env eq_refl)
      as [IdsB _].
    match goal with U : unify _ _ (Some _) |- _ =>
      destruct (unification_state_wf_pair _ _ _ _ State IdsA IdsB U)
        as [Out NextBound] end.
    split; [exact I|]. split; [exact Out|lia].
  - destruct W as [Leaf Bound]. split.
    + split; [apply exists_leaf_wf; exact Leaf|]. simpl. lia.
    + exact I.
  - destruct W as [Prepare Bound]. split.
    + eapply prepare_success_structural; eauto.
    + exact I.
  - destruct W as [Select Bound].
    destruct (select_cons_wf _ _ _ _ _ _ _ _ Select) as [Back Rest].
    split.
    + simpl. split.
      * split; [exact Back|exact Bound].
      * split; [exact Rest|exact Bound].
    + exact I.
  - split;
    [apply structural_back_and_successor with (p := p); exact W|exact I].
  - destruct W as [Back Bound]. split.
    + split; [apply back_forall_wf; exact Back|]. simpl. lia.
    + exact I.
  - destruct W as [BackW Bound].
    destruct (@back_implies_success_wf B ctx env level body p head t s
      (instantiate env head) s' BackW eq_refl H0) as [Leaf NextBound].
    split; [split; [exact Leaf|lia]|exact I].
Qed.

(** Структурная индукция переносит доказательство атомарного шага через
    сумму и оба вида произведения. *)
Lemma structural_step_from_atomic :
    derive_clause_wf_obligation ->
    (forall tree l next bound, atomic_tree tree ->
      tree_structural bound tree -> step tree l next ->
      (match next with
       | RStop => True
       | RRunning u => tree_structural bound u
       end) /\ answer_safe bound l) ->
    forall tree l next bound, tree_structural bound tree ->
      step tree l next ->
      (match next with
       | RStop => True
       | RRunning u => tree_structural bound u
       end) /\ answer_safe bound l.
Proof.
  intros DeriveWF Base tree. induction tree as
    [B ctx env level goal s|ctx rest level p target s|
     B ctx env level clause p target s|B ctx env level q n a d k s|
     lhs IHlhs rhs IHrhs|lhs IHlhs k|lhs IHlhs k];
    intros l next bound W Step.
  - eapply (Base (RLeaf ctx env level goal s) l next bound).
    + exact I.
    + exact W.
    + exact Step.
  - eapply (Base (RSelect ctx rest level p target s) l next bound).
    + exact I.
    + exact W.
    + exact Step.
  - eapply (Base (RBackchain ctx env level clause p target s)
      l next bound).
    + exact I.
    + exact W.
    + exact Step.
  - eapply (Base (RPrepare ctx env level q n a d k s) l next bound).
    + exact I.
    + exact W.
    + exact Step.
  - eapply structural_sum_step; [exact W| |exact Step].
    intros a result LeftStep. eapply IHlhs; [exact (proj1 W)|exact LeftStep].
  - destruct (structural_product_step lhs k bound l next W)
      as [NextW Label].
    + intros inner a result LeftW LeftStep.
      eapply IHlhs; [exact LeftW|exact LeftStep].
    + exact Step.
    + subst l. simpl. exact (conj NextW I).
  - destruct (structural_rule_product_step DeriveWF lhs k bound l next W)
      as [NextW Label].
    + intros inner a result LeftW LeftStep.
      eapply IHlhs; [exact LeftW|exact LeftStep].
    + exact Step.
    + subst l. simpl. exact (conj NextW I).
Qed.

(** Один такт структурно корректного дерева сохраняет инвариант каждого
    живого преемника и выдаёт только безопасные ответы. Это вариант с
    явным свидетельством обязательства; безусловная версия —
    [structural_step]. *)
Theorem structural_step_of_obligation :
    forall (DeriveWF : derive_clause_wf_obligation) tree l next bound,
    tree_structural bound tree -> step tree l next ->
    (match next with
     | RStop => True
     | RRunning u => tree_structural bound u
     end) /\ answer_safe bound l.
Proof.
  intros DeriveWF tree l next bound W Step.
  eapply structural_step_from_atomic; [exact DeriveWF| |exact W|exact Step].
  intros t l' next' bound' Atomic Struct Step'.
  eapply structural_atomic_step; eauto.
Qed.

(** Сохранение структурного инварианта на живых шагах гарантирует локальную
    готовность всех конечных продолжений. *)
Lemma structural_preservation_implies_future_ready :
    forall tree bound,
    tree_structural bound tree ->
    (forall u l v, tree_structural bound u ->
      step u l (RRunning v) -> tree_structural bound v) ->
    future_ready tree.
Proof.
  intros tree bound Initial Preserve u Reaches.
  induction Reaches.
  - eapply tree_structural_ready; eauto.
  - apply IHReaches. eapply Preserve; eauto.
Qed.

(** Структурно корректное дерево имеет будущую готовность при явном
    свидетельстве обязательства. *)
Theorem structural_future_ready_of_obligation :
    forall (DeriveWF : derive_clause_wf_obligation) tree bound,
    tree_structural bound tree -> future_ready tree.
Proof.
  intros DeriveWF tree bound W.
  eapply structural_preservation_implies_future_ready.
  - exact W.
  - intros u l v U Step.
    exact (proj1 (structural_step_of_obligation DeriveWF u l (RRunning v)
      bound U Step)).
Qed.

(** Один такт структурно корректного дерева сохраняет структурный инвариант
    и безопасность ответа. Обязательство для производной программной
    формулы здесь уже доказано ([derive_clause_wf_obligation_holds]), поэтому
    никаких недоказанных предпосылок о [derive_ctx] не остаётся. *)
Theorem structural_step : forall tree l next bound,
    tree_structural bound tree -> step tree l next ->
    (match next with
     | RStop => True
     | RRunning u => tree_structural bound u
     end) /\ answer_safe bound l.
Proof.
  intros tree l next bound W Step.
  eapply structural_step_of_obligation;
    [exact derive_clause_wf_obligation_holds|exact W|exact Step].
Qed.

(** Структурно корректное дерево имеет будущую готовность. *)
Theorem structural_future_ready : forall tree bound,
    tree_structural bound tree -> future_ready tree.
Proof.
  intros tree bound W.
  eapply structural_future_ready_of_obligation;
    [exact derive_clause_wf_obligation_holds|exact W].
Qed.

(** Корректный начальный лист имеет будущую готовность без предположения о
    будущих состояниях поиска и без дополнительных обязательств на
    [derive_ctx]. *)
Theorem leaf_future_ready : forall B ctx (env : environment B) level
    (g : RF.goal B) s,
    leaf_wf ctx env level g s -> future_ready (RLeaf ctx env level g s).
Proof.
  intros B ctx env level g s W.
  eapply structural_future_ready.
  apply leaf_structural_initial. exact W.
Qed.

(** Из корректности начального листа получается конструктивный следующий
    такт; его метка не обязана быть ответом. *)
Theorem initial_leaf_progress : forall B ctx (env : environment B) level
    (g : RF.goal B) s,
    leaf_wf ctx env level g s ->
    {l : label & {next : configuration & step
      (RLeaf ctx env level g s) l next /\
      (match l with RAnswer out => state_wf out | _ => True end)}}.
Proof.
  intros B ctx env level g s W.
  apply future_ready_progress. eapply leaf_future_ready; eauto.
Qed.

(** Проверка оснований. Структурные результаты опираются на доказанное
    обязательство [derive_clause_wf_obligation_holds], а оно — на
    [RulePreparationDerive.derive_wf]. Никаких аксиом о корректности [derive_ctx],
    о существовании ответов или о будущей готовности не добавляется. *)
