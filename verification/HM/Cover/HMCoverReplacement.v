From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Взаимная ранговая замена одного локального закона *)

(** Покрытие продолжения начинается с чисто структурного вопроса: как
    заменить одно замыкание, не меняя остальные обращения вывода?
    Следующая конструкция отделяет перенос всего вывода от доказательства
    для конкретного сфокусированного использования закона. Условие на
    корректность контекстов здесь является предпосылкой переноса, а не
    новым правилом вывода. Позже для HM понадобится вариант, допускающий
    изменение высоты и уменьшение ранга. *)

(** Все исходные замыкания, кроме заменяемого [law], остаются в новом
    контексте. Условие корректности необходимо только для шага [forall]:
    оно не предполагает выводимость какой-либо цели. *)
Definition hm_cover_context_replacement (law : marked_closure)
    (source target : marked_context) : Prop :=
  (forall c, In c source -> c = law \/ In c target) /\
  (forall n level, context_wf n level (erase_context source) ->
    context_wf n level (erase_context target)).

(** Одинаковое локальное предположение можно добавить к обоим контекстам,
    в том числе при вложенных λ и [let]. *)
Lemma hm_cover_context_replacement_cons :
    forall law source target c,
    hm_cover_context_replacement law source target ->
    hm_cover_context_replacement law (c :: source) (c :: target).
Proof.
  intros law source target c [Members WF]. split.
  - intros d [Equal|Member]; [right; now left|].
    destruct (Members d Member) as [Law|Present]; [now left|right; now right].
  - intros n level Context.
    cbn [erase_context] in Context |- *.
    inversion Context; subst. constructor; [assumption|now apply WF].
Qed.

(** Единственное специализированное обязательство замены: каждое реальное
    обратное использование выбранного замыкания может быть преобразовано
    в атомный вывод в целевом контексте с теми же высотой и рангом.
    Это локальное условие не предполагает готового переноса продолжения. *)
Definition hm_cover_focused_replacement (law : marked_closure) : Prop :=
  forall source target,
    hm_cover_context_replacement law source target ->
    forall h r n level B (env : environment B) p arg,
    ranked_uniform_back h r n level source
      (marked_binders law) (marked_env law) (marked_body law)
      p (instantiate env arg) ->
    ranked_uniform (S h) r n level target B env (MGAtom p arg).

(** Совместная индукция заменяет все обращения к [law], сохраняя в
    точности высоту и ранг, включая вложенные кванторы, локальные
    предположения, обе ветви конъюнкции и обратные фокусы. *)
Theorem hm_cover_ranked_replacement_mutual :
    forall law, hm_cover_focused_replacement law ->
    (forall h r n level source B (env : environment B) g,
      ranked_uniform h r n level source B env g ->
      forall target, hm_cover_context_replacement law source target ->
        ranked_uniform h r n level target B env g) /\
    (forall h r n level source B (env : environment B) d p t,
      ranked_uniform_back h r n level source B env d p t ->
      forall target, hm_cover_context_replacement law source target ->
        ranked_uniform_back h r n level target B env d p t).
Proof.
  intros law Focus.
  apply ranked_uniform_mutind; intros.
  - constructor.
  - now apply RU_eq.
  - apply RU_and; [eapply H|eapply H0]; eauto.
  - apply RU_or_l. eapply H; eauto.
  - apply RU_or_r. eapply H; eauto.
  - eapply RU_exists; [exact p|]. eapply H; eauto.
  - apply RU_forall.
    + eapply (proj2 H0); exact c.
    + exact e0.
    + exact g0.
    + eapply H; eauto.
  - apply RU_implies. eapply H.
    now apply hm_cover_context_replacement_cons.
  - destruct (proj1 H0 c i) as [Equal|Present].
    + subst c. eapply Focus; eauto.
    + eapply RU_atom; [exact Present|]. eapply H; eauto.
  - now apply RUB_fact.
  - apply RUB_rule; [exact e0|]. eapply H; eauto.
  - apply RUB_and_l. eapply H; eauto.
  - apply RUB_and_r. eapply H; eauto.
  - eapply RUB_forall; [exact p0|]. eapply H; eauto.
Qed.

(** Увеличение запаса высоты не меняет ранга и исходной секвенции.
    Это позволяет согласовывать высоты двух ветвей конъюнкции после
    независимо выбранных инстанцирований производной. *)
Lemma hm_cover_ranked_height_monotone :
  (forall h r n level ctx B (env : environment B) g,
    ranked_uniform h r n level ctx B env g ->
    forall h', h <= h' -> ranked_uniform h' r n level ctx B env g) /\
  (forall h r n level ctx B (env : environment B) d p t,
    ranked_uniform_back h r n level ctx B env d p t ->
    forall h', h <= h' -> ranked_uniform_back h' r n level ctx B env d p t).
Proof.
  apply ranked_uniform_mutind; intros.
  - constructor.
  - now apply RU_eq.
  - destruct h' as [|height]; [lia|].
    apply RU_and; [eapply H|eapply H0]; eauto; lia.
  - destruct h' as [|height]; [lia|].
    apply RU_or_l. eapply H; eauto; lia.
  - destruct h' as [|height]; [lia|].
    apply RU_or_r. eapply H; eauto; lia.
  - destruct h' as [|height]; [lia|].
    eapply RU_exists; [exact p|]. eapply H; eauto; lia.
  - destruct h' as [|height]; [lia|].
    apply RU_forall; auto. eapply H; eauto; lia.
  - destruct h' as [|height]; [lia|].
    apply RU_implies. eapply H; eauto; lia.
  - destruct h' as [|height]; [lia|].
    eapply RU_atom; [exact i|]. eapply H; eauto; lia.
  - now apply RUB_fact.
  - destruct h' as [|height]; [lia|].
    apply RUB_rule; [exact e0|]. eapply H; eauto; lia.
  - destruct h' as [|height]; [lia|].
    apply RUB_and_l. eapply H; eauto; lia.
  - destruct h' as [|height]; [lia|].
    apply RUB_and_r. eapply H; eauto; lia.
  - destruct h' as [|height]; [lia|].
    eapply RUB_forall; [exact p0|]. eapply H; eauto; lia.
Qed.

(** Локальная замена допускает произвольную новую конечную высоту,
    сохраняя точный ранг каждого конкретного использования закона. *)
Definition hm_cover_focused_replacement_unbounded (law : marked_closure) : Prop :=
  forall source target,
    hm_cover_context_replacement law source target ->
    forall h r n level B (env : environment B) p arg,
    ranked_uniform_back h r n level source
      (marked_binders law) (marked_env law) (marked_body law)
      p (instantiate env arg) ->
    exists h', ranked_uniform h' r n level target B env (MGAtom p arg).

(** Из локальных замен произвольной высоты следует полный перенос с
    сохранением ранга; единой заранее заданной высоты не требуется. *)
Theorem hm_cover_ranked_replacement_unbounded :
    forall law, hm_cover_focused_replacement_unbounded law ->
    (forall h r n level source B (env : environment B) g,
      ranked_uniform h r n level source B env g ->
      forall target, hm_cover_context_replacement law source target ->
        exists h', ranked_uniform h' r n level target B env g) /\
    (forall h r n level source B (env : environment B) d p t,
      ranked_uniform_back h r n level source B env d p t ->
      forall target, hm_cover_context_replacement law source target ->
        exists h', ranked_uniform_back h' r n level target B env d p t).
Proof.
  intros law Focus.
  apply ranked_uniform_mutind; intros.
  - exists h. constructor.
  - exists h. now apply RU_eq.
  - destruct (H _ H1) as [ha A].
    destruct (H0 _ H1) as [hb B0].
    exists (S (Nat.max ha hb)). apply RU_and.
    + eapply (proj1 hm_cover_ranked_height_monotone); [exact A|]. lia.
    + eapply (proj1 hm_cover_ranked_height_monotone); [exact B0|]. lia.
  - destruct (H _ H0) as [height D]. exists (S height). now apply RU_or_l.
  - destruct (H _ H0) as [height D]. exists (S height). now apply RU_or_r.
  - destruct (H _ H0) as [height D]. exists (S height).
    eapply RU_exists; eauto.
  - destruct (H _ H0) as [height D]. exists (S height).
    apply RU_forall; auto. eapply (proj2 H0); exact c.
  - destruct (H _ (hm_cover_context_replacement_cons _ _ _ _ H0))
      as [height D].
    exists (S height). now apply RU_implies.
  - destruct (proj1 H0 c i) as [Equal|Present].
    + subst c. eapply Focus; eauto.
    + destruct (H _ H0) as [height D]. exists (S height).
      eapply RU_atom; eauto.
  - exists h. now apply RUB_fact.
  - destruct (H _ H0) as [height D]. exists (S height).
    apply RUB_rule; assumption.
  - destruct (H _ H0) as [height D]. exists (S height). now apply RUB_and_l.
  - destruct (H _ H0) as [height D]. exists (S height). now apply RUB_and_r.
  - destruct (H _ H0) as [height D]. exists (S height).
    eapply RUB_forall; eauto.
Qed.

(** Замена одного фактического фокуса может уменьшить его ранг:
    например, вместо использования тела закона выбирается фактная схема.
    Новая высота не ограничена заранее. *)
Definition hm_cover_focused_replacement_nonincreasing
    (law : marked_closure) : Prop :=
  forall source target,
    hm_cover_context_replacement law source target ->
    forall h r n level B (env : environment B) p arg,
    ranked_uniform_back h r n level source
      (marked_binders law) (marked_env law) (marked_body law)
      p (instantiate env arg) ->
    exists h' r', r' <= r /\
      ranked_uniform h' r' n level target B env (MGAtom p arg).

(** Для любой метки конъюнкции уменьшение рангов её ветвей не увеличивает
    ранг родителя. В помеченном случае единица сохраняется. *)
Lemma hm_cover_conjunction_rank_mono :
    forall tag a b a' b',
    a' <= a -> b' <= b ->
    conjunction_rank tag a' b' <= conjunction_rank tag a b.
Proof.
  intros tag a b a' b' A B.
  pose proof (Nat.max_le_compat _ _ _ _ A B) as Bound.
  destruct tag; cbn [conjunction_rank]; lia.
Qed.

(** Взаимный перенос при неувеличении ранга каждого отдельного обращения
    к закону. Высоты ветвей выбираются независимо, затем согласуются по
    максимуму; вложенные помеченные правила учитываются точно. *)
Theorem hm_cover_ranked_replacement_nonincreasing :
    forall law, hm_cover_focused_replacement_nonincreasing law ->
    (forall h r n level source B (env : environment B) g,
      ranked_uniform h r n level source B env g ->
      forall target, hm_cover_context_replacement law source target ->
        exists h' r', r' <= r /\ ranked_uniform h' r' n level target B env g) /\
    (forall h r n level source B (env : environment B) d p t,
      ranked_uniform_back h r n level source B env d p t ->
      forall target, hm_cover_context_replacement law source target ->
        exists h' r', r' <= r /\
          ranked_uniform_back h' r' n level target B env d p t).
Proof.
  intros law Focus.
  apply ranked_uniform_mutind; intros.
  - exists h, 0. split; [lia|constructor].
  - exists h, 0. split; [lia|now apply RU_eq].
  - destruct (H _ H1) as (ha & ra & Ra & A).
    destruct (H0 _ H1) as (hb & rb & Rb & B0).
    exists (S (Nat.max ha hb)), (conjunction_rank tag ra rb).
    split; [now apply hm_cover_conjunction_rank_mono|].
    apply RU_and.
    + eapply (proj1 hm_cover_ranked_height_monotone); [exact A|]. lia.
    + eapply (proj1 hm_cover_ranked_height_monotone); [exact B0|]. lia.
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RU_or_l].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RU_or_r].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|]. eapply RU_exists; eauto.
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|].
    apply RU_forall; auto. eapply (proj2 H0); exact c.
  - destruct (H _ (hm_cover_context_replacement_cons _ _ _ _ H0))
      as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RU_implies].
  - destruct (proj1 H0 c i) as [Equal|Present].
    + subst c. eapply Focus; eauto.
    + destruct (H _ H0) as (height & rank & Bound & D).
      exists (S height), rank. split; [exact Bound|].
      eapply RU_atom; eauto.
  - exists h, 0. split; [lia|now apply RUB_fact].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|].
    apply RUB_rule; assumption.
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RUB_and_l].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RUB_and_r].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|]. eapply RUB_forall; eauto.
Qed.

(** Политика задаёт допустимые пары контекстов: она должна поддерживать
    доступ к неизменённым формулам и быть устойчивой при добавлении
    одинаковой локальной гипотезы к обоим контекстам. *)
Definition hm_cover_replacement_policy (law : marked_closure)
    (policy : marked_context -> marked_context -> Prop) : Prop :=
  (forall source target, policy source target ->
    hm_cover_context_replacement law source target) /\
  (forall source target c, policy source target ->
    policy (c :: source) (c :: target)).

(** Локальный контракт инстанцирования проверяется только для пар,
    разрешённых политикой. Он относится к одному фактическому обращению
    к закону и допускает снижение ранга и увеличение высоты. *)
Definition hm_cover_focused_policy (law : marked_closure)
    (policy : marked_context -> marked_context -> Prop) : Prop :=
  forall source target, policy source target ->
    forall h r n level B (env : environment B) p arg,
    ranked_uniform_back h r n level source
      (marked_binders law) (marked_env law) (marked_body law)
      p (instantiate env arg) ->
    exists h' r', r' <= r /\
      ranked_uniform h' r' n level target B env (MGAtom p arg).

(** Вариант взаимной замены с политикой: дополнительные условия на
    контексты, например наличие конкретной [Dμ], сохраняются под вложенными
    локальными предположениями при требуемой устойчивости самой политики.
    Локальный контракт для разрешённых пар остаётся отдельной предпосылкой. *)
Theorem hm_cover_ranked_replacement_with_policy :
    forall law policy,
    hm_cover_replacement_policy law policy ->
    hm_cover_focused_policy law policy ->
    (forall h r n level source B (env : environment B) g,
      ranked_uniform h r n level source B env g ->
      forall target, policy source target ->
        exists h' r', r' <= r /\ ranked_uniform h' r' n level target B env g) /\
    (forall h r n level source B (env : environment B) d p t,
      ranked_uniform_back h r n level source B env d p t ->
      forall target, policy source target ->
        exists h' r', r' <= r /\
          ranked_uniform_back h' r' n level target B env d p t).
Proof.
  intros law policy [Relation Extend] Focus.
  apply ranked_uniform_mutind; intros.
  - exists h, 0. split; [lia|constructor].
  - exists h, 0. split; [lia|now apply RU_eq].
  - destruct (H _ H1) as (ha & ra & Ra & A).
    destruct (H0 _ H1) as (hb & rb & Rb & B0).
    exists (S (Nat.max ha hb)), (conjunction_rank tag ra rb).
    split; [now apply hm_cover_conjunction_rank_mono|].
    apply RU_and.
    + eapply (proj1 hm_cover_ranked_height_monotone); [exact A|]. lia.
    + eapply (proj1 hm_cover_ranked_height_monotone); [exact B0|]. lia.
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RU_or_l].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RU_or_r].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|]. eapply RU_exists; eauto.
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|].
    apply RU_forall; auto. eapply (proj2 (Relation _ _ H0)); exact c.
  - destruct (H _ (Extend _ _ _ H0)) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RU_implies].
  - destruct (proj1 (Relation _ _ H0) c i) as [Equal|Present].
    + subst c. eapply Focus; eauto.
    + destruct (H _ H0) as (height & rank & Bound & D).
      exists (S height), rank. split; [exact Bound|].
      eapply RU_atom; eauto.
  - exists h, 0. split; [lia|now apply RUB_fact].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|].
    apply RUB_rule; assumption.
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RUB_and_l].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|now apply RUB_and_r].
  - destruct (H _ H0) as (height & rank & Bound & D).
    exists (S height), rank. split; [exact Bound|]. eapply RUB_forall; eauto.
Qed.

(** Политика с конкретной производной требует её присутствия в каждом
    целевом контексте, поэтому не требует воспроизведения закона из
    произвольного контекста, не содержащего [derived].

    Это всё ещё только общая схема: она допускает произвольные одинаковые
    дополнительные клаузы. Для фактического HM-покрытия нельзя считать
    [hm_cover_focused_policy] доказанной на этой широкой политике:
    потребуется политика с допустимыми свежими λ-фактами и чистыми
    нерекурсивными [let]-законами и отдельное доказательство replay. *)
Definition hm_cover_derived_policy (law derived : marked_closure)
    (source target : marked_context) : Prop :=
  hm_cover_context_replacement law source target /\ In derived target.

(** Конкретная производная сохраняется при вложенных локальных гипотезах. *)
Lemma hm_cover_derived_policy_valid : forall law derived,
    hm_cover_replacement_policy law (hm_cover_derived_policy law derived).
Proof.
  intros law derived. split.
  - intros source target [Relation _]. exact Relation.
  - intros source target c [Relation Member]. split.
    + now apply hm_cover_context_replacement_cons.
    + now right.
Qed.

(** Конкретная замена одного закона производной в одинаковом лексическом
    окружении удовлетворяет политике, если корректность старого замыкания
    влечёт корректность нового. Префикс произволен и содержит все
    локальные гипотезы, введённые во вложенных целях. *)
Lemma hm_cover_derived_policy_single :
    forall law derived prefix base,
    (forall n level, closure_wf n level (erase_closure law) ->
      closure_wf n level (erase_closure derived)) ->
    hm_cover_derived_policy law derived
      (prefix ++ law :: base) (prefix ++ derived :: base).
Proof.
  intros law derived prefix base Closure. split.
  - split.
    + intros c Member. apply in_app_or in Member.
      destruct Member as [Before|[Equal|After]].
      * right. apply in_or_app. now left.
      * now left.
      * right. apply in_or_app. right. now right.
    + intros n level WF.
      unfold erase_context in *.
      rewrite map_app in WF |- *.
      apply Forall_app in WF. destruct WF as [Before Rest].
      inversion Rest as [|? ? Law Tail]; subst.
      apply Forall_app. split; [exact Before|].
      constructor; [now apply Closure|exact Tail].
  - apply in_or_app. right. now left.
Qed.

(** При локальном инстанцировании каждого обращения к закону целиком
    переносится исходный вывод; итоговый ранг не превышает исходного. *)
Corollary hm_cover_replace_single_context :
    forall law derived prefix base h rank n level B (env : environment B) g,
    (forall n' level', closure_wf n' level' (erase_closure law) ->
      closure_wf n' level' (erase_closure derived)) ->
    hm_cover_focused_policy law (hm_cover_derived_policy law derived) ->
    ranked_uniform h rank n level (prefix ++ law :: base) B env g ->
    exists h' rank', rank' <= rank /\
      ranked_uniform h' rank' n level (prefix ++ derived :: base) B env g.
Proof.
  intros law derived prefix base h rank n level B env g Closure Focus D.
  eapply (proj1 (hm_cover_ranked_replacement_with_policy law
    (hm_cover_derived_policy law derived)
    (hm_cover_derived_policy_valid law derived) Focus)); [exact D|].
  now apply hm_cover_derived_policy_single.
Qed.

(** Полученный ранг строго меньше родительского ранга [rule], даже если
    отдельные ветви продолжения и высота его вывода изменились. *)
Corollary hm_cover_replace_single_rank_bound :
    forall law derived prefix base h rq rk n level B (env : environment B) g,
    (forall n' level', closure_wf n' level' (erase_closure law) ->
      closure_wf n' level' (erase_closure derived)) ->
    hm_cover_focused_policy law (hm_cover_derived_policy law derived) ->
    ranked_uniform h rk n level (prefix ++ law :: base) B env g ->
    exists h' rank', rank' < S (Nat.max rq rk) /\
      ranked_uniform h' rank' n level (prefix ++ derived :: base) B env g.
Proof.
  intros law derived prefix base h rq rk n level B env g WF Focus D.
  destruct (hm_cover_replace_single_context law derived prefix base h rk
    n level B env g WF Focus D) as (h' & rank' & Bound & Result).
  exists h', rank'. split; [|exact Result].
  pose proof (Nat.le_max_r rq rk). lia.
Qed.
