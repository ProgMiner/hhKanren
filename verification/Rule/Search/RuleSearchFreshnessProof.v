From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch Rule.Search.RuleSearchFreshness
  Rule.Search.RuleSearchFreshnessSupport.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.
Module RSF := RuleSearchFreshness.

(** * Проверка и закрытие обязательств свежести Rule-поиска

    Файл отвечает на два вопроса раздела свежести
    [Rule.Search.RuleSearchFreshness]:

    1. Истинно ли обязательство [step_fresh_obligation] в том виде, как оно
       сформулировано? Ответ — НЕТ: [tree_fresh] для обычного произведения
       [RProduct] проверяет только левую ветвь и игнорирует сохранённое
       продолжение, поэтому ответ левой ветви может возобновить продолжение
       с формулой, содержащей отслеживаемые имена [vs]. Ниже построен
       полностью конкретный контрпример ([tests.RuleSearchFreshnessExamples.step_fresh_obligation_false]).
    2. Каков корректный инвариант? Ответ — [tree_fresh_strong]: он
       дополнительно проверяет свежесть продолжений обоих произведений
       ([continuation_fresh] и [rule_continuation_fresh_full]), а для
       [RRuleProduct] — также непересечение выделенных имён [rr_fresh] с
       [vs] и свежесть образов [rr_match_store]. Для этого инварианта
       сохранение на каждом шаге доказано полностью и без дополнительных
       гипотез ([step_fresh_strong]), отсюда безусловный перенос по
       достижимости ([tree_fresh_strong_reaches]) и свежесть хранилища
       любого ответа ([answer_store_absent_strong]).

    Свежесть производной программной формулы
    ([RuleSearchFreshness.derived_clause_fresh],
    включая вложенные [GRule]) доказана в
    [Rule.Search.RuleSearchFreshnessSupport.derived_clause_fresh_proof] и здесь
    используется как готовая лемма. Инвариант контролирует отсутствие имён
    в видимых связях и образах, а также в проверяемых формулах и окружениях;
    он не утверждает существование ответа. Допущенный [RulePreparationDerive.close_body_open]
    не используется нигде; FE/Eqdep/равенство доказательств не используются. *)

(** ** Корректный инвариант

    [continuation_fresh] — свежесть сохранённого продолжения обычного
    произведения: контекст, окружение и цель продолжения не содержат [vs]. *)

Definition continuation_fresh (vs : list variable) (k : RS.continuation)
    : Prop :=
  ctx_fresh vs (RS.rcont_context k) /\
  env_fresh vs (RS.rcont_env k) /\
  goal_fresh vs (RS.rcont_goal k).

(** [rule_continuation_fresh_full] — свежесть сохранённого применения
    [GRule]: все сохранённые формулы и окружения чисты, выделенные имена
    [rr_fresh] не пересекаются с отслеживаемыми [vs] (это даёт
    непересечение при вызове [derive] на любом будущем состоянии), а
    образы [rr_match_store] не содержат [vs] (свежесть [σX]). *)

Definition rule_continuation_fresh_full (vs : list variable)
    (k : RS.rule_continuation) : Prop :=
  ctx_fresh vs (RS.rr_context k) /\
  env_fresh vs (RS.rr_env k) /\
  goal_fresh vs (RS.rr_query k) /\
  goal_fresh vs (RS.rr_open_premise k) /\
  clause_fresh vs (RS.rr_open_conclusion k) /\
  goal_fresh vs (RS.rr_continuation k) /\
  (forall v, In v (RS.rr_fresh k) -> ~ In v vs) /\
  match_store_fresh vs (RS.rr_match_store k).

(** [tree_fresh_strong] повторяет [tree_fresh] везде, кроме произведений:
    [RProduct] проверяет также [continuation_fresh], а [RRuleProduct] —
    [rule_continuation_fresh_full]. *)

Fixpoint tree_fresh_strong (vs : list variable) (t : RS.search_tree)
    : Prop :=
  match t with
  | RS.RLeaf ctx env level g s => leaf_fresh vs ctx env g s
  | RS.RSelect ctx rest level _ target s =>
      select_node_fresh vs ctx rest target s
  | RS.RBackchain ctx env level d _ target s =>
      backchain_node_fresh vs ctx env d target s
  | RS.RPrepare ctx env level q n a d k s =>
      prepare_node_fresh vs ctx env q n a d k s
  | RS.RSum lhs rhs => tree_fresh_strong vs lhs /\ tree_fresh_strong vs rhs
  | RS.RProduct lhs k =>
      tree_fresh_strong vs lhs /\ continuation_fresh vs k
  | RS.RRuleProduct lhs k =>
      tree_fresh_strong vs lhs /\ rule_continuation_fresh_full vs k
  end.

(** ** Границы идентификаторов состояний узлов

    [tree_states_below] собирает [vs_below] со всех состояний узлов; она
    следует из сильного инварианта. *)

Fixpoint tree_states_below (vs : list variable) (t : RS.search_tree)
    : Prop :=
  match t with
  | RS.RLeaf _ _ _ _ s => vs_below vs (next_id s)
  | RS.RSelect _ _ _ _ _ s => vs_below vs (next_id s)
  | RS.RBackchain _ _ _ _ _ _ s => vs_below vs (next_id s)
  | RS.RPrepare _ _ _ _ _ _ _ _ s => vs_below vs (next_id s)
  | RS.RSum lhs rhs => tree_states_below vs lhs /\ tree_states_below vs rhs
  | RS.RProduct lhs _ => tree_states_below vs lhs
  | RS.RRuleProduct lhs _ => tree_states_below vs lhs
  end.

Lemma strong_state_below : forall vs t,
  tree_fresh_strong vs t -> tree_states_below vs t.
Proof.
  intros vs t.
  induction t as [B ctx env level g s|ctx rem level p target s|
      B ctx env level d p target s|B ctx env level q n a d k s|
      lhs IHlhs rhs IHrhs|lhs IHlhs k|lhs IHlhs k];
    intro F; simpl in F |- *.
  - exact (proj1 F).
  - exact (proj1 F).
  - exact (proj1 F).
  - exact (proj1 F).
  - destruct F as [Fl Fr]. split; auto.
  - destruct F as [Fl _]. auto.
  - destruct F as [Fl _]. auto.
Qed.

(** ** Ответы не опускают границу идентификаторов

    Вдоль любого вывода шага, завершающегося ответом, [next_id] ответа не
    меньше границы корня: листья отвечают тем же состоянием, унификация
    монотонна ([RuleSearchFreshnessSupport.unify_next_id_mono]), а переходы
    сумм и произведений переносят ответ левой ветви. *)

Lemma step_answer_below : forall vs t l c,
  RS.step t l c ->
  tree_states_below vs t ->
  (match l with
   | RS.RAnswer s => vs_below vs (next_id s)
   | _ => True
   end).
Proof.
  intros vs t l c Step.
  induction Step; intro Below; simpl in Below |- *; try exact I.
  - (* Step_true: ответ — то же состояние *)
    exact Below.
  - (* Step_eq_success: унификация монотонна *)
    exact (vs_below_mono vs _ _ (unify_next_id_mono _ _ _ H1) Below).
  - (* Step_back_atom_success: унификация монотонна *)
    exact (vs_below_mono vs _ _ (unify_next_id_mono _ _ _ H0) Below).
  - (* Step_sum_stop *)
    destruct l as [| |s0|]; try exact I.
    destruct Below as [Bl _]. exact (IHStep Bl).
  - (* Step_sum_more *)
    destruct l as [| |s0|]; try exact I.
    destruct Below as [Bl _]. exact (IHStep Bl).
Qed.

(** ** Сохранение сильного инварианта на шаге

    Каждый переход Rule-поиска сохраняет [tree_fresh_strong]; метка ответа
    несёт чистое хранилище. Ключевые случаи:

    - унификационные переходы покрыты доказанными леммами
      [step_eq_preserves_absent], [step_back_atom_preserves_absent] и
      [step_back_implies_preserves_absent];
    - [Step_prepare_success] получает свежесть открытых форм [a'], [d'] и
      образов [sigma] из лемм о [prepare]
      ([prepare_opened_fresh], [prepare_match_store_absent]) и
      непересечение выделенных имён из [prepare_allocated_disjoint];
    - [Step_rule_product_answer_*] добавляют производную программную формулу
      к контексту:
      её свежесть — [derived_clause_fresh_proof], граница ответа —
      [step_answer_below], чистота хранилища ответа — по индукционному
      предположению о шаге левой ветви. *)

Theorem step_fresh_strong : forall vs t l c,
  RS.step t l c ->
  tree_fresh_strong vs t ->
  (match l with
   | RS.RAnswer s => store_absent vs (store s)
   | _ => True
   end) /\
  (match c with
   | RS.RStop => True
   | RS.RRunning u => tree_fresh_strong vs u
   end).
Proof.
  intros vs t l c Step.
  induction Step; intro Fresh; simpl in Fresh |- *.
  - (* Step_true *)
    split; [|exact I]. exact (proj1 (proj2 Fresh)).
  - (* Step_false *)
    split; exact I.
  - (* Step_eq_success *)
    split; [|exact I].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    apply (step_eq_preserves_absent B env a b a' b' s s' vs B1 B2 B5 B4);
      assumption.
  - (* Step_eq_failure *)
    split; exact I.
  - (* Step_or *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    cbn in B5. destruct B5 as [Fa Fb]. split.
    + split; [|split; [|split; [|split]]]; assumption.
    + split; [|split; [|split; [|split]]]; assumption.
  - (* Step_and *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    cbn in B5. destruct B5 as [Fa Fb]. split.
    + split; [|split; [|split; [|split]]]; assumption.
    + split; [exact B3|]. split; [exact B4|]. exact Fb.
  - (* Step_exists *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    split; [|split; [|split; [|split]]].
    + intros v I. cbn. specialize (B1 v I). lia.
    + exact B2.
    + exact B3.
    + intro b. destruct b as [b'|].
      * exact (B4 b').
      * intros v I O.
        apply (runtime_support_occurs _ v) in O.
        cbn in O. destruct O as [Ew|[]]. subst v.
        specialize (B1 _ I). cbn in B1. lia.
    + cbn in B5. exact B5.
  - (* Step_forall *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    split; [|split; [|split; [|split]]].
    + intros v I. cbn. specialize (B1 v I). lia.
    + exact B2.
    + exact B3.
    + intro b. destruct b as [b'|].
      * exact (B4 b').
      * intros v I O. inversion O.
    + cbn in B5. exact B5.
  - (* Step_implies *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    cbn in B5. destruct B5 as [Fd Fa].
    split; [|split; [|split; [|split]]].
    + exact B1.
    + exact B2.
    + constructor.
      * split; assumption.
      * exact B3.
    + exact B4.
    + exact Fa.
  - (* Step_atom *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    cbn in B5.
    split; [|split; [|split; [|split]]].
    + exact B1.
    + exact B2.
    + exact B3.
    + exact B3.
    + rewrite <- H. apply instantiate_fresh; assumption.
  - (* Step_rule_enter *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    cbn in B5. destruct B5 as [Q [A [D K]]].
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
    split; [exact B4|]. split; [exact Q|]. split; [exact A|].
    split; [exact D|]. exact K.
  - (* Step_prepare_success *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    cbn in B5. destruct B5 as [Q [A [D K]]].
    destruct (RP.prepare_spec B level s S env q n a d vs0 a' d' sigma s'
        H) as [Len [ND [Next [Store' _]]]].
    destruct (prepare_opened_fresh B level s S env q n a d vs0 a' d' sigma
        s' vs H B1 A D) as [Fa' Fd'].
    pose proof (prepare_match_store_absent B level s S env q n a d vs0 a'
      d' sigma s' vs H B2 B1 Q Fa' Fd' B4) as Msig.
    pose proof (prepare_allocated_disjoint B level s S env q n a d vs0 a'
      d' sigma s' vs H B1) as Dj.
    split.
    + split; [|split; [|split; [|split]]].
      * intros v I. specialize (B1 v I). rewrite Next. lia.
      * rewrite Store'. exact B2.
      * exact B3.
      * exact B4.
      * exact Q.
    + simpl. split; [exact B3|]. split; [exact B4|]. split; [exact Q|].
      split; [exact Fa'|]. split; [exact Fd'|]. split; [exact K|].
      split; [exact Dj|]. exact Msig.
  - (* Step_prepare_reject *)
    split; exact I.
  - (* Step_select_nil *)
    split; exact I.
  - (* Step_select_cons *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 B5]]]].
    pose proof (Forall_inv B4) as Hd. destruct Hd as [Cenv Cd].
    pose proof (Forall_inv_tail B4) as Hrest.
    split.
    + split; [|split; [|split; [|split; [|split]]]].
      * exact B1.
      * exact B2.
      * exact B3.
      * exact Cenv.
      * exact Cd.
      * exact B5.
    + split; [|split; [|split; [|split]]].
      * exact B1.
      * exact B2.
      * exact B3.
      * exact Hrest.
      * exact B5.
  - (* Step_back_and *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 [B5 B6]]]]].
    cbn in B5. destruct B5 as [Bd1 Bd2]. split.
    + split; [|split; [|split; [|split; [|split]]]]; assumption.
    + split; [|split; [|split; [|split; [|split]]]]; assumption.
  - (* Step_back_forall *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 [B5 B6]]]]].
    cbn in B5.
    split; [|split; [|split; [|split; [|split]]]].
    + intros v I. cbn. specialize (B1 v I). lia.
    + exact B2.
    + exact B3.
    + intro b. destruct b as [b'|].
      * exact (B4 b').
      * intros v I O.
        apply (runtime_support_occurs _ v) in O.
        cbn in O. destruct O as [Ew|[]]. subst v.
        specialize (B1 _ I). cbn in B1. lia.
    + exact B5.
    + exact B6.
  - (* Step_back_atom_other *)
    split; exact I.
  - (* Step_back_atom_success *)
    split; [|exact I].
    destruct Fresh as [B1 [B2 [B3 [B4 [B5 B6]]]]].
    cbn in B5.
    apply (step_back_atom_preserves_absent B env head h t s s'
      vs B1 B2 B5 B4 B6); assumption.
  - (* Step_back_atom_failure *)
    split; exact I.
  - (* Step_back_implies_other *)
    split; exact I.
  - (* Step_back_implies_success *)
    split; [exact I|].
    destruct Fresh as [B1 [B2 [B3 [B4 [B5 B6]]]]].
    cbn in B5. destruct B5 as [Fg Ft].
    split; [|split; [|split; [|split]]].
    + exact (vs_below_mono vs _ _ (unify_next_id_mono _ _ _ H0) B1).
    + apply (step_back_implies_preserves_absent B env body head h t s s'
        vs B1 B2 Ft B4 B6); assumption.
    + exact B3.
    + exact B4.
    + exact Fg.
  - (* Step_back_implies_failure *)
    split; exact I.
  - (* Step_sum_stop *)
    destruct l as [| |s0|].
    + split; [exact I|exact (proj2 Fresh)].
    + split; [exact I|exact (proj2 Fresh)].
    + destruct Fresh as [Fl Fr].
      split; [|exact Fr]. exact (proj1 (IHStep Fl)).
    + split; [exact I|exact (proj2 Fresh)].
  - (* Step_sum_more *)
    destruct l as [| |s0|].
    + split; [exact I|]. split; [exact (proj2 Fresh)|].
      exact (proj2 (IHStep (proj1 Fresh))).
    + split; [exact I|]. split; [exact (proj2 Fresh)|].
      exact (proj2 (IHStep (proj1 Fresh))).
    + destruct Fresh as [Fl Fr].
      split; [|split; [exact Fr|]].
      * exact (proj1 (IHStep Fl)).
      * exact (proj2 (IHStep Fl)).
    + split; [exact I|]. split; [exact (proj2 Fresh)|].
      exact (proj2 (IHStep (proj1 Fresh))).
  - (* Step_product_nonanswer_stop *)
    destruct l as [| |s0|]; simpl.
    + split; exact I.
    + split; exact I.
    + simpl in H; contradiction.
    + split; exact I.
  - (* Step_product_nonanswer_more *)
    destruct l as [| |s0|]; simpl.
    + split; [exact I|].
      split; [exact (proj2 (IHStep (proj1 Fresh))) | exact (proj2 Fresh)].
    + split; [exact I|].
      split; [exact (proj2 (IHStep (proj1 Fresh))) | exact (proj2 Fresh)].
    + simpl in H; contradiction.
    + split; [exact I|].
      split; [exact (proj2 (IHStep (proj1 Fresh))) | exact (proj2 Fresh)].
  - (* Step_product_answer_stop *)
    split; [exact I|].
    destruct Fresh as [Fl Fk].
    destruct (IHStep Fl) as [Ans _].
    split; [|split; [|split; [|split]]].
    + exact (step_answer_below vs left (RS.RAnswer s) RS.RStop Step
               (strong_state_below vs left Fl)).
    + exact Ans.
    + exact (proj1 Fk).
    + exact (proj1 (proj2 Fk)).
    + exact (proj2 (proj2 Fk)).
  - (* Step_product_answer_more *)
    split; [exact I|].
    split.
    + destruct Fresh as [Fl Fk].
      destruct (IHStep Fl) as [Ans _].
      split; [|split; [|split; [|split]]].
      * exact (step_answer_below vs left (RS.RAnswer s) (RS.RRunning left')
                 Step (strong_state_below vs left Fl)).
      * exact Ans.
      * exact (proj1 Fk).
      * exact (proj1 (proj2 Fk)).
      * exact (proj2 (proj2 Fk)).
    + destruct Fresh as [Fl Fk].
      split; [exact (proj2 (IHStep Fl)) | exact Fk].
  - (* Step_rule_product_nonanswer_stop *)
    destruct l as [| |s0|]; simpl.
    + split; exact I.
    + split; exact I.
    + simpl in H; contradiction.
    + split; exact I.
  - (* Step_rule_product_nonanswer_more *)
    destruct l as [| |s0|]; simpl.
    + split; [exact I|].
      split; [exact (proj2 (IHStep (proj1 Fresh))) | exact (proj2 Fresh)].
    + split; [exact I|].
      split; [exact (proj2 (IHStep (proj1 Fresh))) | exact (proj2 Fresh)].
    + simpl in H; contradiction.
    + split; [exact I|].
      split; [exact (proj2 (IHStep (proj1 Fresh))) | exact (proj2 Fresh)].
  - (* Step_rule_product_answer_stop *)
    split; [exact I|].
    destruct Fresh as [Fl FR].
    destruct (IHStep Fl) as [Ans _].
    destruct FR as [C1 [C2 [C3 [C4 [C5 [C6 [C7 C8]]]]]]].
    split; [|split; [|split; [|split]]].
    + exact (step_answer_below vs left (RS.RAnswer s) RS.RStop Step
               (strong_state_below vs left Fl)).
    + exact Ans.
    + constructor.
      * split; [exact C2|].
        exact (derived_clause_fresh_proof _ _ _ _ _ _ _ _ _ _ _ Ans C3 C4
          C5 C2 C7 C8).
      * exact C1.
    + exact C2.
    + exact C6.
  - (* Step_rule_product_answer_more *)
    split; [exact I|].
    split.
    + destruct Fresh as [Fl FR].
      destruct (IHStep Fl) as [Ans _].
      destruct FR as [C1 [C2 [C3 [C4 [C5 [C6 [C7 C8]]]]]]].
      split; [|split; [|split; [|split]]].
      * exact (step_answer_below vs left (RS.RAnswer s) (RS.RRunning left')
                 Step (strong_state_below vs left Fl)).
      * exact Ans.
      * constructor.
        -- split; [exact C2|].
           exact (derived_clause_fresh_proof _ _ _ _ _ _ _ _ _ _ _ Ans C3
             C4 C5 C2 C7 C8).
        -- exact C1.
      * exact C2.
      * exact C6.
    + destruct Fresh as [Fl FR].
      split; [exact (proj2 (IHStep Fl)) | exact FR].
Qed.

(** ** Перенос инварианта по достижимости

    Безусловный аналог [RuleSearchFreshness.tree_fresh_reaches]: сильный
    инвариант начального листа переходит на каждый достижимый узел. *)

Theorem tree_fresh_strong_reaches : forall vs t u,
  tree_fresh_strong vs t ->
  RS.tree_reaches t u ->
  tree_fresh_strong vs u.
Proof.
  intros vs t u Inv R; revert Inv.
  induction R as [t|t l v w Stp R IH]; intro Inv.
  - exact Inv.
  - apply IH.
    exact (proj2 (step_fresh_strong vs t l (RS.RRunning v) Stp Inv)).
Qed.

(** ** Свежесть хранилища любого ответа трассы

    Если стартовый лист сильно свеж и из него достижим узел, дающий ответ,
    то хранилище ответа не содержит [vs] — ровно тот инвариант, который
    нужен семантике [GRule] (значения выделенных имён не ограничены
    ответом), но теперь без гипотезы об обязательстве шага. *)

Theorem answer_store_absent_strong : forall vs B
    (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    (s : state) (u : RS.search_tree) (out : state)
    (next : RS.configuration),
  tree_fresh_strong vs (RS.RLeaf ctx env level g s) ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  store_absent vs (store out).
Proof.
  intros vs B ctx env level g s u out next Inv R Stp.
  exact (proj1 (step_fresh_strong vs u (RS.RAnswer out) next Stp
    (tree_fresh_strong_reaches vs _ _ Inv R))).
Qed.

(** ** Что доказано, а что нет

    Доказано (все леммы — «Closed under the global context», без аксиом,
    FE, Eqdep и равенства доказательств):

    - [tests.RuleSearchFreshnessExamples.step_fresh_obligation_false]: обязательство
      [RuleSearchFreshness.step_fresh_obligation] в прежнем виде ЛОЖНО;
      приведён полностью конструктивный контрпример;
    - [derived_clause_fresh_proof] (в
      [Rule.Search.RuleSearchFreshnessSupport]): свежесть производной программной
      формулы
      [RulePreparationDerive.derive], включая вложенные [GRule], — истинна и
      доказана через [RulePreparationDerive.derive_structure] без
      [close_body_open];
    - [step_fresh_strong]: корректированный инвариант сохраняется КАЖДЫМ
      переходом; свежесть открытых форм и образов [σX] после [prepare]
      доказана ([prepare_opened_fresh], [prepare_match_store_absent]),
      граница ответа — [step_answer_below];
    - [tree_fresh_strong_reaches], [answer_store_absent_strong]:
      безусловный перенос по достижимости и свежесть хранилища ответа.

    Не доказано здесь (и не постулировано): семантическое согласование
    [σX θ] с запросом и посылкой — оно отнесено к
    [Rule.Preparation.RulePreparationMatchingSemantics]; допущения проекта вне этих файлов
    ([RulePreparationDerive.close_body_open]) на результаты настоящего файла не
    влияют. *)
