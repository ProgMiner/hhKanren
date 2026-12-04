From Stdlib Require Import List Arith Lia Sorting.Permutation.
Import ListNotations.
Require Import Terms Store Substitution.SubstitutionNormal
  Pure.PureFormulas Unification.Unification Rule.Search.RuleSearch
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace
  Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerDecomposition.
Require Rule.RuleFormulas Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.
Module RS := RuleSearch.
Module RI := RuleSearchInvariants.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.

(** * Кратность выдач при поиске Rule

    В отличие от бюджета исполнения, который расходуется на каждом шаге,
    эта граница ограничивает только число выдач в конечных префиксах.
    Повторная выдача того же состояния считается отдельно. Бюджет один
    влечёт равенство выданных состояний благодаря однозначности шагов,
    но само равенство не ограничивает число выдач. Бюджет не утверждает
    ни существования ответа, ни завершения поиска. *)

(** ** Конечные префиксы и составные деревья *)

(** Вклад одной метки в число ответов. *)
Definition answer_cost (l : RS.label) : nat :=
  match l with RS.RAnswer _ => 1 | _ => 0 end.

(** Число ответов в произвольном конечном префиксе переходов. Префикс
    необязательно заканчивается остановкой. *)
Inductive answer_prefix : RS.configuration -> nat -> Prop :=
| answer_prefix_nil : forall c, answer_prefix c 0
| answer_prefix_cons : forall t l c n,
    RS.step t l c -> answer_prefix c n ->
    answer_prefix (RS.RRunning t) (answer_cost l + n).

(** Верхняя граница кратности, не требующая завершения поиска. *)
Definition answer_cap (c : RS.configuration) (n : nat) : Prop :=
  forall k, answer_prefix c k -> k <= n.

(** Верхняя граница для активного дерева. *)
Definition tree_cap (t : RS.search_tree) (n : nat) : Prop :=
  answer_cap (RS.RRunning t) n.

(** В остановившейся конфигурации новых ответов нет. *)
Lemma cap_stop : answer_cap RS.RStop 0.
Proof. intros k H. inversion H. lia. Qed.

(** Ослабление верхней границы. *)
Lemma cap_weaken : forall c n m,
  answer_cap c n -> n <= m -> answer_cap c m.
Proof. unfold answer_cap. eauto using Nat.le_trans. Qed.

(** Шаг тратит одну единицу бюджета ровно на отвечающей метке. *)
Lemma cap_after : forall t l c n,
  tree_cap t n -> RS.step t l c ->
  answer_cost l <= n /\ answer_cap c (n - answer_cost l).
Proof.
  intros t l c n Cap Step. split.
  - specialize (Cap _ (answer_prefix_cons _ _ _ _ Step (answer_prefix_nil c))). lia.
  - intros k H. specialize (Cap _ (answer_prefix_cons _ _ _ _ Step H)). lia.
Qed.

(** Для переноса границы назад используется функциональность фактического
    шага, в частности функциональность унификации и независимость
    вычисления [rule] от сертификата нормализуемости. *)
Lemma cap_before : forall t l c n,
  RS.step t l c -> answer_cap c n ->
  tree_cap t (answer_cost l + n).
Proof.
  intros t l c n Step Cap k H. inversion H; subst; [lia|].
  match goal with
  | S : RS.step t ?l' ?c' |- _ =>
      destruct (step_unique _ _ _ _ _ Step S) as [<- <-]
  end.
  apply Nat.add_le_mono_l. now apply Cap.
Qed.

(** Неответный шаг сохраняет границу продолжения. *)
Lemma cap_tick : forall t u n,
  RS.step t RS.RTick (RS.RRunning u) ->
  tree_cap u n -> tree_cap t n.
Proof. intros t u n A B. exact (cap_before _ _ _ _ A B). Qed.

(** Нулевой бюджет эквивалентен отсутствию какой-либо выдачи. *)
Lemma cap_zero : forall t,
  tree_cap t 0 <-> forall out, ~ emits t out.
Proof.
  intro t. split.
  - intros Cap out Em. induction Em as [t out c St|t l u out St Em IH].
    + pose proof (proj1 (cap_after _ _ _ _ Cap St)) as N.
      cbn in N. lia.
    + exact (IH (proj2 (cap_after _ _ _ _ Cap St))).
  - intros No k H. remember (RS.RRunning t) as c eqn:C.
    revert t C No. induction H as [c|t l c n St Pre IH]; intros u E No.
    + lia.
    + injection E as <-. destruct l; simpl in *.
      3: exfalso; eapply No, Emits_answer; eassumption.
      all: destruct c as [|v].
      all: try (exact (cap_stop _ Pre)).
      all: eapply IH; [reflexivity|].
      all: intros out Em; eapply No, Emits_step; eassumption.
Qed.

(** Чередование не копирует ветви: бюджет суммы складывает их бюджеты. *)
Lemma cap_sum : forall l r a b,
  tree_cap l a -> tree_cap r b -> tree_cap (RS.RSum l r) (a + b).
Proof.
  intros l r a b L R k H.
  remember (RS.RRunning (RS.RSum l r)) as c eqn:C.
  revert l r a b C L R.
  induction H as [c|t lab c n St Pre IH]; intros l r a b E L R; [lia|].
  injection E as ->.
  destruct (step_sum_inv _ _ _ _ St) as
    [(l' & S & ->)|(S & ->)]; destruct (cap_after _ _ _ _ L S) as [A Rest].
  - specialize (IH r l' b (a - answer_cost lab) eq_refl R Rest). lia.
  - specialize (R _ Pre). lia.
Qed.

(** Обычное произведение при единичном бюджете слева отдаёт этот бюджет
    единственному возобновлению. При продолжающемся отвечающем шаге
    остаток левой ветви получает нулевой бюджет. *)
Lemma cap_product : forall lhs k a,
  a <= 1 -> tree_cap lhs a ->
  (forall s, emits lhs s -> tree_cap (RS.resume k s) 1) ->
  tree_cap (RS.RProduct lhs k) a.
Proof.
  intros lhs k a A L K n H.
  remember (RS.RRunning (RS.RProduct lhs k)) as c eqn:C.
  revert lhs k a C A L K.
  induction H as [c|t lab c n St Pre IH]; intros lhs k a E A L K; [lia|].
  injection E as ->.
  destruct (step_product_inv _ _ _ _ St) as [-> Cases].
  destruct Cases as
    [(l & Quiet & S & ->)|[(l & lhs' & Quiet & S & ->)|
     [(s & S & ->)|(s & lhs' & S & ->)]]].
  - cbn. pose proof (cap_stop _ Pre). lia.
  - apply (IH lhs' k a eq_refl A).
    + pose proof (proj2 (cap_after _ _ _ _ L S)) as Rem.
      eapply cap_weaken; [exact Rem|lia].
    + intros s Em. apply K. eapply Emits_step; eassumption.
  - pose proof (proj1 (cap_after _ _ _ _ L S)) as B.
    pose proof (K s (Emits_answer _ _ _ S) _ Pre). cbn in *. lia.
  - pose proof (K s (Emits_answer _ _ _ S)) as Res.
    destruct (cap_after _ _ _ _ L S) as [B Rest].
    cbn in B, Rest. assert (E : a = 1) by lia. subst a.
    assert (Tail : tree_cap (RS.RProduct lhs' k) 0).
    { apply (proj2 (cap_zero _)). intros out Em.
      destruct (emits_product_factor _ _ _ Em)
        as (u & Reach & [(mid & Step & _)|(mid & tail & Step & _)]);
        eapply (proj1 (cap_zero _) Rest), reaches_emits; eassumption.
    }
    exact (cap_sum _ _ _ _ Res Tail _ Pre).
Qed.

(** Для [rule] единичный бюджет левой ветви относится именно к ответу RHS,
    по которому вычисляется производная и запускается продолжение. *)
Lemma cap_rule_product : forall lhs k a,
  a <= 1 -> tree_cap lhs a ->
  (forall s S, emits lhs s -> tree_cap (RS.resume_rule k s S) 1) ->
  tree_cap (RS.RRuleProduct lhs k) a.
Proof.
  intros lhs k a A L K n H.
  remember (RS.RRunning (RS.RRuleProduct lhs k)) as c eqn:C.
  revert lhs k a C A L K.
  induction H as [c|t lab c n St Pre IH]; intros lhs k a E A L K; [lia|].
  injection E as ->.
  destruct (step_rule_product_inv _ _ _ _ St) as [-> Cases].
  destruct Cases as
    [(l & Quiet & S & ->)|[(l & lhs' & Quiet & S & ->)|
     [(s & N & S & ->)|(s & N & lhs' & S & ->)]]].
  - cbn. pose proof (cap_stop _ Pre). lia.
  - apply (IH lhs' k a eq_refl A).
    + pose proof (proj2 (cap_after _ _ _ _ L S)) as Rem.
      eapply cap_weaken; [exact Rem|lia].
    + intros s N Em. apply K. eapply Emits_step; eassumption.
  - pose proof (proj1 (cap_after _ _ _ _ L S)) as B.
    pose proof (K s N (Emits_answer _ _ _ S) _ Pre). cbn in *. lia.
  - pose proof (K s N (Emits_answer _ _ _ S)) as Res.
    destruct (cap_after _ _ _ _ L S) as [B Rest].
    cbn in B, Rest. assert (E : a = 1) by lia. subst a.
    assert (Tail : tree_cap (RS.RRuleProduct lhs' k) 0).
    { apply (proj2 (cap_zero _)). intros out Em.
      destruct (emits_rule_product_factor _ _ _ Em)
        as (u & Reach & [(mid & M & Step & _)|(mid & M & tail & Step & _)]);
        eapply (proj1 (cap_zero _) Rest), reaches_emits; eassumption.
    }
    exact (cap_sum _ _ _ _ Res Tail _ Pre).
Qed.

(** ** Состояния ответов и контракты выбора *)

(** Если два сертификата выдачи относятся к дереву с бюджетом один,
    первые отвечающие шаги обязаны совпасть. *)
Lemma emits_single_state : forall t a b,
  tree_cap t 1 -> emits t a -> emits t b -> a = b.
Proof.
  intros t a b C A. revert b C.
  induction A as [t a next SA|t l u a SA EA IH]; intros b C EB;
    destruct EB as [t b next' SB|t l' u' b SB EB].
  - destruct (step_unique _ _ _ _ _ SA SB) as [E _]. now injection E.
  - destruct (step_unique _ _ _ _ _ SA SB) as [<- E].
    assert (CP : tree_cap u' 0).
    { rewrite E in SA. exact (proj2 (cap_after _ _ _ _ C SA)). }
    exfalso. exact (proj1 (cap_zero _) CP _ EB).
  - destruct (step_unique _ _ _ _ _ SA SB) as [-> E].
    assert (CP : tree_cap u 0).
    { exact (proj2 (cap_after _ _ _ _ C SA)). }
    exfalso. exact (proj1 (cap_zero _) CP _ EA).
  - destruct (step_unique _ _ _ _ _ SA SB) as [_ E].
    inversion E; subst u'. apply IH; [|exact EB].
    eapply cap_weaken; [exact (proj2 (cap_after _ _ _ _ C SA))|lia].
Qed.

(** Контракт [answer_spec t n P] ограничивает число выдач [n] в каждом
    конечном префиксе и требует [P] для каждого действительно выданного
    состояния. Он может выполняться и у дерева без ответов. *)
Definition answer_spec (t : RS.search_tree) (n : nat)
    (P : state -> Prop) : Prop :=
  tree_cap t n /\ forall out, emits t out -> P out.

(** Шаг без наблюдаемого ответа переносит весь контракт назад. *)
Lemma spec_tick : forall t u n P,
  RS.step t RS.RTick (RS.RRunning u) ->
  answer_spec u n P -> answer_spec t n P.
Proof.
  intros t u n P S [Cap Post]. split; [exact (cap_tick _ _ _ S Cap)|].
  intros out E. inversion E; subst;
    match goal with
    | T : RS.step t ?l ?next |- _ =>
        first [constr_eq T S; fail 1 |
          destruct (step_unique _ _ _ _ _ S T) as [A B]]
    end; try discriminate.
  inversion B; subst. apply Post. assumption.
Qed.

(** Один завершающий шаг имеет именно вклад своей метки; если ответ
    действительно выдаётся, его состояние видно непосредственно в метке. *)
Lemma spec_terminal : forall t l n P,
  RS.step t l RS.RStop ->
  answer_cost l <= n ->
  (forall out, l = RS.RAnswer out -> P out) ->
  answer_spec t n P.
Proof.
  intros t l n P S Le Post. split.
  - eapply cap_weaken; [exact (cap_before _ _ _ _ S cap_stop)|lia].
  - intros out E. inversion E; subst.
    + eapply Post. eapply step_unique; eassumption.
    + match goal with
      | T : RS.step t _ (RS.RRunning _) |- _ =>
          destruct (step_unique _ _ _ _ _ S T) as [_ B]; discriminate B
      end.
Qed.

(** Для фактной головы бюджет и постусловие проверяются только у
    успешной унификации. Неподходящий предикат не даёт ответа. *)
Lemma spec_back_atom : forall B ctx (env : environment B) level q h p t s
    n P,
  RS.backchain_wf ctx env level (RF.DAtom q h) t s ->
  (forall out, q = p ->
     unify [(apply_bound_env env h, t)] s (Some out) ->
     RS.state_wf out -> 1 <= n /\ P out) ->
  answer_spec (RS.RBackchain ctx env level (RF.DAtom q h) p t s) n P.
Proof.
  intros B ctx env level q h p t s n P W Head.
  destruct (RS.backchain_progress ctx env level (RF.DAtom q h) p t s W)
    as (l & next & St & Safe).
  pose proof (step_graph_of_step _ _ _ St) as G. simpl in G.
  destruct (Nat.eq_dec q p) as [->|Ne].
  - destruct G as ([out|] & U & E); inversion E; subst l next.
    + destruct (Head out eq_refl U Safe) as [N Po].
      eapply spec_terminal; [exact St|exact N|].
      intros ? F. congruence.
    + eapply spec_terminal; [exact St|cbn; lia|discriminate].
  - inversion G; subst l next.
    eapply spec_terminal; [exact St|cbn; lia|discriminate].
Qed.

(** Для головы с телом контракт наследуется от тела именно после
    успешной унификации. Вместе с хранилищем передаются его корректность и
    нижняя граница свежих идентификаторов. *)
Lemma spec_back_rule : forall B ctx (env : environment B) level body
    q h p t s n P,
  RS.backchain_wf ctx env level (RF.DImplies body q h) t s ->
  (forall mid, q = p ->
     unify [(apply_bound_env env h, t)] s (Some mid) ->
     RS.leaf_wf ctx env level body mid -> next_id s <= next_id mid ->
     answer_spec (RS.RLeaf ctx env level body mid) n P) ->
  answer_spec
    (RS.RBackchain ctx env level (RF.DImplies body q h) p t s) n P.
Proof.
  intros B ctx env level body q h p t s n P W Head.
  destruct (RS.backchain_progress ctx env level (RF.DImplies body q h)
    p t s W) as (l & next & St & Safe).
  pose proof (step_graph_of_step _ _ _ St) as G. simpl in G.
  destruct (Nat.eq_dec q p) as [->|Ne].
  - destruct G as ([mid|] & U & E); inversion E; subst l next.
    + eapply spec_tick; [exact St|].
      destruct (RI.back_implies_success_wf _ _ _ _ _ _ _ _ _ _ _
        W eq_refl U) as [W' Bnd].
      exact (Head mid eq_refl U W' Bnd).
    + eapply spec_terminal; [exact St|cbn; lia|discriminate].
  - inversion G; subst l next.
    eapply spec_terminal; [exact St|cbn; lia|discriminate].
Qed.

(** Телескоп клауз открывается одним детерминированным тактом на квантор,
    не меняя входное хранилище и не расходуя бюджет. *)
Lemma spec_back_forall : forall B ctx (env : environment B) level d p t s
    n P,
  RS.backchain_wf ctx env level (RF.DForall d) t s ->
  (RS.backchain_wf ctx (extend_environment (fst (fresh level s)) env)
     level d t (snd (fresh level s)) ->
   answer_spec
     (RS.RBackchain ctx (extend_environment (fst (fresh level s)) env)
       level d p t (snd (fresh level s))) n P) ->
  answer_spec (RS.RBackchain ctx env level (RF.DForall d) p t s) n P.
Proof.
  intros. eapply spec_tick; [constructor|].
  apply H0. now apply RI.back_forall_wf.
Qed.

(** Каждая выбранная клауза вносит свой отдельный вклад в бюджет выбора.
    Два одинаковых замыкания, если они есть, считаются дважды. *)
Inductive select_specs (ctx : RF.context) level p t s (P : state -> Prop)
    : RF.context -> nat -> Prop :=
| select_empty : select_specs ctx level p t s P [] 0
| select_push : forall c cs n m,
    (RS.backchain_wf ctx (RF.closure_env c) level (RF.closure_clause c) t s ->
     answer_spec
       (RS.RBackchain ctx (RF.closure_env c) level (RF.closure_clause c)
         p t s) n P) ->
    select_specs ctx level p t s P cs m ->
    select_specs ctx level p t s P (c :: cs) (n + m).

(** Бюджеты и постусловия суммируются по двум спискам возможных клауз. *)
Lemma select_specs_app : forall ctx level p t s P a b n m,
  select_specs ctx level p t s P a n ->
  select_specs ctx level p t s P b m ->
  select_specs ctx level p t s P (a ++ b) (n + m).
Proof.
  intros ctx level p t s P a b n m A B. induction A; simpl; auto.
  rewrite <- Nat.add_assoc. now econstructor.
Qed.

(** Перестановка кандидатов не влияет на сумму выделенных бюджетов. *)
Lemma select_specs_permute : forall ctx level p t s P a b,
  Permutation a b -> forall n,
  select_specs ctx level p t s P a n ->
  select_specs ctx level p t s P b n.
Proof.
  intros ctx level p t s P a b D. induction D; intros n Spec; auto.
  - inversion Spec; subst. econstructor; eauto.
  - inversion Spec; subst.
    match goal with
    | Tail : select_specs _ _ _ _ _ _ (_ :: l) _ |- _ =>
        inversion Tail; subst
    end.
    match goal with
    | |- select_specs _ _ _ _ _ _ _ (?a + (?b + ?c)) =>
        replace (a + (b + c)) with (b + (a + c)) by lia
    end.
    econstructor; [eassumption|]. econstructor; eassumption.
Qed.

(** Контракты отдельных клауз поднимаются к фактическому узлу выбора. *)
Lemma spec_select : forall ctx level p t s P cs n,
  select_specs ctx level p t s P cs n ->
  RS.select_wf ctx cs level t s ->
  answer_spec (RS.RSelect ctx cs level p t s) n P.
Proof.
  intros ctx level p t s P cs n Spec. induction Spec as
    [|[B d env] cs n m A Tail IH]; intro W.
  - eapply spec_terminal; [constructor|reflexivity|discriminate].
  - destruct (RI.select_cons_wf _ _ _ _ _ _ _ _ W) as [W1 W2].
    specialize (A W1) as [A1 A2]. specialize (IH W2) as [B1 B2].
    eapply spec_tick; [constructor|]. split.
    + now apply cap_sum.
    + intros out E. apply emits_sum_factor in E as [E|[_ E]]; auto.
Qed.

(** Атом сначала открывает терм цели, а затем перебирает реальные клаузы. *)
Lemma spec_atom : forall B ctx (env : environment B) level p t s n P,
  RS.leaf_wf ctx env level (RF.GAtom p t) s ->
  select_specs ctx level p (apply_bound_env env t) s P ctx n ->
  answer_spec (RS.RLeaf ctx env level (RF.GAtom p t) s) n P.
Proof.
  intros. eapply spec_tick; [apply RS.Step_atom; reflexivity|].
  eapply spec_select; [eassumption|]. eapply RI.atom_select_wf; eauto.
Qed.

(** ** Контракты для синтаксических форм целей *)

(** Корректная конъюнкция передаёт актуальный ответ и корректный правый
    лист под индуктивную оценку его кратности. *)
Lemma cap_and : forall B ctx (env : environment B) level a b s,
  RS.leaf_wf ctx env level (RF.GAnd a b) s ->
  (RS.leaf_wf ctx env level a s ->
    tree_cap (RS.RLeaf ctx env level a s) 1) ->
  (forall mid, emits (RS.RLeaf ctx env level a s) mid ->
    RS.leaf_wf ctx env level b mid ->
    tree_cap (RS.RLeaf ctx env level b mid) 1) ->
  tree_cap (RS.RLeaf ctx env level (RF.GAnd a b) s) 1.
Proof.
  intros B ctx env level a b s W A K.
  destruct W as [SW [CW [EW [AW BW]]]].
  assert (Wl : RS.leaf_wf ctx env level a s) by
    exact (conj SW (conj CW (conj EW AW))).
  eapply cap_tick; [constructor|].
  apply cap_product; [lia|now apply A|].
  intros mid E. apply K; [exact E|].
  destruct (leaf_emits_wf _ _ _ _ _ _ _ Wl E) as [Mwf Bnd].
  exact (proj1 (RI.structural_resume
    {| RS.rcont_context := ctx; RS.rcont_binders := B; RS.rcont_env := env;
       RS.rcont_level := level; RS.rcont_goal := b |} (next_id s) mid
    (conj CW (conj EW BW)) Mwf Bnd)).
Qed.

(** Проверка одного уравнения либо завершается без ответа, либо выдаёт
    одно состояние, вычисленное унификацией. *)
Lemma cap_equation : forall B ctx (env : environment B) level a b s,
  RS.leaf_wf ctx env level (RF.GEq a b) s ->
  tree_cap (RS.RLeaf ctx env level (RF.GEq a b) s) 1.
Proof.
  intros B ctx env level a b s W.
  destruct (RS.leaf_progress ctx env level (RF.GEq a b) s W)
    as (l & c & Step & Safe).
  pose proof (step_graph_of_step _ _ _ Step) as G.
  cbn [step_graph] in G. destruct G as ([out|] & U & E);
    injection E as -> ->.
  all: eapply cap_weaken;
    [exact (cap_before _ _ _ _ Step cap_stop)|cbn; lia].
Qed.

(** Существование добавляет новое логическое имя, не меняя хранилище. *)
Lemma cap_exists : forall B ctx (env : environment B) level g s,
  RS.leaf_wf ctx env level (RF.GExists g) s ->
  (RS.leaf_wf ctx (extend_environment (fst (fresh level s)) env)
     level g (snd (fresh level s)) ->
   tree_cap (RS.RLeaf ctx
     (extend_environment (fst (fresh level s)) env)
     level g (snd (fresh level s))) 1) ->
  tree_cap (RS.RLeaf ctx env level (RF.GExists g) s) 1.
Proof.
  intros. eapply cap_tick; [constructor|].
  apply H0. now apply RI.exists_leaf_wf.
Qed.

(** Всеобщая цель добавляет свежее eigen-имя и повышает уровень. *)
Lemma cap_forall : forall B ctx (env : environment B) level g s,
  RS.leaf_wf ctx env level (RF.GForall g) s ->
  (RS.leaf_wf ctx (extend_environment (EVar (next_id s, S level)) env)
     (S level) g {| store := store s; next_id := S (next_id s) |} ->
   tree_cap (RS.RLeaf ctx
     (extend_environment (EVar (next_id s, S level)) env)
     (S level) g {| store := store s; next_id := S (next_id s) |}) 1) ->
  tree_cap (RS.RLeaf ctx env level (RF.GForall g) s) 1.
Proof.
  intros. eapply cap_tick; [constructor|].
  apply H0. now apply RI.forall_leaf_wf.
Qed.

(** Импликация открывает ровно один новый кадр. *)
Lemma cap_implies : forall B ctx (env : environment B) level d g s,
  RS.leaf_wf ctx env level (RF.GImplies d g) s ->
  let c := {| RF.closure_binders := B; RF.closure_clause := d;
              RF.closure_env := env |} in
  (RS.leaf_wf (c :: ctx) env level g s ->
   tree_cap (RS.RLeaf (c :: ctx) env level g s) 1) ->
  tree_cap (RS.RLeaf ctx env level (RF.GImplies d g) s) 1.
Proof.
  intros. eapply cap_tick; [constructor|].
  apply H0. now apply RI.implies_leaf_wf.
Qed.

(** После успешной подготовки запрос запускается из подготовленного
    состояния с прежним хранилищем. Лишь его фактическая выдача запускает
    продолжение: производный кадр строится по выданному состоянию.
    Отказ подготовки не даёт ответа и не запускает продолжение. *)
Lemma cap_rule : forall B ctx (env : environment B) level q n a d k s,
  RS.leaf_wf ctx env level (RF.GRule q n a d k) s ->
  (forall prepared, store prepared = store s ->
    RS.leaf_wf ctx env level q prepared ->
    tree_cap (RS.RLeaf ctx env level q prepared) 1) ->
  (forall S vs a' d' sigma prepared,
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared) ->
    forall mid (M : store_normalizes (store mid)),
      emits (RS.RLeaf ctx env level q prepared) mid ->
      let dd := RD.derive_ctx mid M env q a' d' vs sigma ctx in
      let c := {| RF.closure_binders := B; RF.closure_clause := dd;
                  RF.closure_env := env |} in
      RS.leaf_wf (c :: ctx) env level k mid ->
      tree_cap (RS.RLeaf (c :: ctx) env level k mid) 1) ->
  tree_cap (RS.RLeaf ctx env level (RF.GRule q n a d k) s) 1.
Proof.
  intros B ctx env level q n a d k s W Q K.
  pose proof (proj1 (proj2 (proj1 W))) as N.
  eapply cap_tick; [constructor|].
  destruct (RP.prepare level s N env q n a d)
    as [((((vs & a') & d') & sigma) & prepared)|] eqn:Prep.
  - eapply cap_tick; [eapply RS.Step_prepare_success; exact Prep|].
    pose proof (RI.prepare_success_structural _ _ _ _ _ _ _ _ _ _
      (next_id s) N _ _ _ _ _ W (Nat.le_refl _) Prep) as S.
    assert (WQ : RS.leaf_wf ctx env level q prepared).
    { simpl in S. destruct S as (_ & _ & [WQ _] & _). exact WQ. }
    assert (WK : RI.rule_continuation_wf (next_id prepared)
      {| RS.rr_context := ctx; RS.rr_binders := B; RS.rr_env := env;
         RS.rr_level := level; RS.rr_query := q; RS.rr_open_premise := a';
         RS.rr_open_conclusion := d'; RS.rr_fresh := vs;
         RS.rr_match_store := sigma; RS.rr_continuation := k |}).
    { eapply RI.prepare_rule_continuation_wf; eassumption. }
    apply cap_rule_product; [lia| |].
    + apply Q; [|exact WQ]. eapply prepare_store_same. exact Prep.
    + intros mid M E. eapply K; [exact Prep|exact E|].
      destruct (leaf_emits_wf _ _ _ _ _ _ _ WQ E) as [Safe Bnd].
      exact (proj1 (RI.structural_resume_rule
        RI.derive_clause_wf_obligation_holds _ _ mid M WK Safe Bnd)).
  - eapply cap_weaken with (n := 0); [|lia].
    refine (cap_before _ RS.RPrepareReject RS.RStop 0 _ cap_stop).
    eapply RS.Step_prepare_reject; exact Prep.
Qed.
