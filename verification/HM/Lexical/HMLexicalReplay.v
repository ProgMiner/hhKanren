From Stdlib Require Import List Lia Sorting.Permutation.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalLookup.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform
  Pure.Uniform.PureUniformStructural.

(** * Перенос рангового вывода и сохранение старого фокуса

    При добавлении корректного позднего контекста любой ранговый вывод
    сохраняет цель, окружение, высоту и ранг. Если ключи поздних связываний
    свежи для сохранённого стека, фокус на старом имени в расширенном контексте
    по-прежнему выбирает старую клаузу. Обратный перенос типизации
    ground-выражений требует устранения использований поздних клауз;
    он доказывается при условиях на стек в [HMLexicalStack.v]. *)

(** Совместимые имена наблюдателей из рангового исчисления. *)
Notation hm_ranked_atomic_focus := ranked_atom_view_valid (only parsing).
Notation hm_ranked_exists_view := ranked_exists_view (only parsing).
Notation hm_ranked_exists_view_valid := ranked_exists_view_valid (only parsing).
Notation hm_ranked_back_forall_view := ranked_back_forall_view (only parsing).
Notation hm_ranked_back_forall_view_valid := ranked_back_forall_view_valid (only parsing).
Notation hm_ranked_back_rule_view := ranked_back_rule_view (only parsing).
Notation hm_ranked_back_rule_view_valid := ranked_back_rule_view_valid (only parsing).
Notation hm_ranked_and_view := ranked_tagged_and_view (only parsing).
Notation hm_ranked_and_view_valid := ranked_tagged_and_view_valid (only parsing).
Notation hm_ranked_forall_view := ranked_wide_forall_view (only parsing).
Notation hm_ranked_forall_view_valid := ranked_wide_forall_view_valid (only parsing).

Notation hm_ranked_eq_view := ranked_eq_view (only parsing).
Notation hm_ranked_eq_view_valid := ranked_eq_view_valid (only parsing).
Notation hm_ranked_eq_rank := ranked_eq_rank (only parsing).
Notation hm_ranked_eq_rank_valid := ranked_eq_rank_valid (only parsing).
Notation hm_ranked_eq_replay := ranked_eq_replay (only parsing).

(** ** Перенос прямого вывода по форме цели *)

(** Индукционный шаг конъюнкции: обе непосредственные ветви переносятся
    отдельно, после чего исходная метка и точный ранг восстанавливаются. *)
Lemma hm_ranked_and_replay_step :
    forall h r n l source target B (env : environment B) tag a b,
    ranked_uniform h r n l source B env (MGAnd tag a b) ->
    (forall hb ra, hb < h ->
      ranked_uniform hb ra n l source B env a ->
      ranked_uniform hb ra n l target B env a) ->
    (forall hb rb, hb < h ->
      ranked_uniform hb rb n l source B env b ->
      ranked_uniform hb rb n l target B env b) ->
    ranked_uniform h r n l target B env (MGAnd tag a b).
Proof.
  intros h r n l source target B env tag a b D IHa IHb.
  pose proof (hm_ranked_and_view_valid h r n l source B env (MGAnd tag a b) D)
    as View.
  simpl in View. destruct View as [hb [ra [rb [H [R [A B0]]]]]].
  subst h r. apply RU_and; [eapply IHa|eapply IHb]; eauto; lia.
Qed.

(** Индукционный шаг существования сохраняет точный свидетель и
    зависимое окружение, а рекурсивная ветвь имеет меньшую высоту. *)
Lemma hm_ranked_exists_replay_step :
    forall h r n l source target B (env : environment B)
      (body : marked_goal (option B)),
    ranked_uniform h r n l source B env (MGExists body) ->
    (forall hb w, hb < h -> runtime_term_wf n l w ->
      ranked_uniform hb r n l source (option B) (extend_environment w env) body ->
      ranked_uniform hb r n l target (option B) (extend_environment w env) body) ->
    ranked_uniform h r n l target B env (MGExists body).
Proof.
  intros h r n l source target B env body D IH.
  pose proof (hm_ranked_exists_view_valid h r n l source B env (MGExists body) D)
    as View.
  simpl in View. destruct View as [hb [w [H [W Body]]]].
  subst h. eapply RU_exists; [exact W|]. eapply IH; eauto; lia.
Qed.

(** Индукционный шаг [forall] оставляет eigen-параметр неизменным;
    корректность сокращённого контекста должна быть получена из
    корректности исходного при удалении его части. *)
Lemma hm_ranked_forall_replay_step :
    forall h r n l source target B (env : environment B)
      (body : marked_goal (option B)),
    ranked_uniform h r n l source B env (MGForall body) ->
    context_wf n l (erase_context target) ->
    (forall hb, hb < h ->
      ranked_uniform hb r (S n) (S l) source (option B)
        (extend_environment (EVar (n, S l)) env) body ->
      ranked_uniform hb r (S n) (S l) target (option B)
        (extend_environment (EVar (n, S l)) env) body) ->
    ranked_uniform h r n l target B env (MGForall body).
Proof.
  intros h r n l source target B env body D WF IH.
  pose proof (hm_ranked_forall_view_valid h r n l source B env (MGForall body) D)
    as View.
  simpl in View. destruct View as [_ [E [G [hb [H Body]]]]].
  subst h. apply RU_forall; [exact WF|exact E|exact G|].
  eapply IH; eauto; lia.
Qed.

(** Удаление префикса сохраняет корректность оставшегося контекста;
    это стандартное боковое условие шага [forall] при replay. *)
Lemma hm_context_wf_remove_prefix : forall n l later old,
    context_wf n l (erase_context (later ++ old)) ->
    context_wf n l (erase_context old).
Proof.
  intros n l later old WF. unfold erase_context in *.
  rewrite map_app in WF. apply Forall_app in WF. tauto.
Qed.

(** Индукционный шаг импликации сохраняет одно и то же зависимое
    замыкание в обеих ветвях контекста. *)
Lemma hm_ranked_implies_replay_step :
    forall h r n l source target B (env : environment B)
      (c : marked_clause B) g,
    ranked_uniform h r n l source B env (MGImplies c g) ->
    (forall hb, hb < h ->
      ranked_uniform hb r n l
        ({| marked_binders := B; marked_body := c; marked_env := env |} :: source)
        B env g ->
      ranked_uniform hb r n l
        ({| marked_binders := B; marked_body := c; marked_env := env |} :: target)
        B env g) ->
    ranked_uniform h r n l target B env (MGImplies c g).
Proof.
  intros h r n l source target B env c g D IH.
  pose proof (ranked_implies_view_valid h r n l source B env (MGImplies c g) D)
    as View.
  simpl in View. destruct View as [hb [H Body]].
  subst h. apply RU_implies. eapply IH; eauto; lia.
Qed.

(** Атом можно перенести между различными типами связанных имён, если
    раскрытые аргументы совпадают. Выбранное замыкание, высота и ранг
    сохраняются; равенство функций окружения не требуется. *)
Lemma hm_ranked_atom_instantiate_transport :
    forall h r n l ctx B C (env : environment B) (env' : environment C)
      p (t : term B) (t' : term C),
    apply_bound_env env t = apply_bound_env env' t' ->
    ranked_uniform h r n l ctx B env (MGAtom p t) ->
    ranked_uniform h r n l ctx C env' (MGAtom p t').
Proof.
  intros h r n l ctx B C env env' p t t' E D.
  pose proof (hm_ranked_atomic_focus h r n l ctx B env (MGAtom p t) D) as F.
  simpl in F. destruct F as [hb [c [Height [Member Back]]]].
  subst h. eapply RU_atom; [exact Member|].
  now rewrite <- E.
Qed.

(** Атом типизации с произвольным зависимым окружением сводится к его
    раскрытой runtime-форме и обратно. Индукционная гипотеза относится
    только к непосредственно рассматриваемой подцели, а не ко всему
    исходному выводу. *)
Lemma hm_ranked_open_typeof_replay :
    forall h r n l source target B (env : environment B)
      (value ns typ : term B) F names,
    apply_bound_env env value = F -> apply_bound_env env ns = hm_names names ->
    (ranked_uniform h r n l source Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names names) (apply_bound_env env typ))) ->
     ranked_uniform h r n l target Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names names) (apply_bound_env env typ)))) ->
    ranked_uniform h r n l source B env (MGAtom hm_typeof (args3 value ns typ)) ->
    ranked_uniform h r n l target B env (MGAtom hm_typeof (args3 value ns typ)).
Proof.
  intros h r n l source target B env value ns typ F names V N IH D.
  assert (Eq : apply_bound_env env (args3 value ns typ) =
      apply_bound_env closed_environment (args3 F (hm_names names) (apply_bound_env env typ))).
  { unfold args3. simpl. rewrite V, N. now repeat rewrite apply_bound_env_runtime. }
  eapply hm_ranked_atom_instantiate_transport; [symmetry; exact Eq|].
  apply IH. eapply hm_ranked_atom_instantiate_transport; eauto.
Qed.

(** ** Обратные цепочки по фактам и телескопам правил *)

(** Фактная клауза может содержать телескопы и конъюнкции, но не имеет
    тел правил, вызывающих подцели. *)
Fixpoint hm_marked_fact_only {B} (c : marked_clause B) : Prop :=
  match c with
  | MDAtom _ _ => True
  | MDImplies _ _ _ => False
  | MDForall d => hm_marked_fact_only d
  | MDAnd a b => hm_marked_fact_only a /\ hm_marked_fact_only b
  end.

(** Одновременная подстановка не добавляет тел правил в фактное дерево. *)
Lemma hm_marked_fact_only_solution :
    forall B (c : marked_clause B) rho,
    hm_marked_fact_only c ->
    hm_marked_fact_only (marked_solution_clause rho c).
Proof.
  intros B c. induction c; intros rho Shape;
    cbn [hm_marked_fact_only marked_solution_clause] in *; auto.
  - destruct Shape. split; auto.
Qed.

(** Фокусирование на фактной клаузе вообще не обращается к контексту,
    поэтому переносится в любой контекст с теми же рангом и высотой. *)
Lemma hm_marked_fact_only_back_replay :
    forall h r n l source B (env : environment B) c p t,
    ranked_uniform_back h r n l source B env c p t ->
    hm_marked_fact_only c ->
    forall target, ranked_uniform_back h r n l target B env c p t.
Proof.
  intros h r n l source B env c p t D.
  induction D; intros Shape target; simpl in Shape.
  - now apply RUB_fact.
  - contradiction.
  - apply RUB_and_l. apply IHD; tauto.
  - apply RUB_and_r. apply IHD; tauto.
  - eapply RUB_forall; [eassumption|]. now apply IHD.
Qed.

(** Условие для тела сфокусированной клаузы после любого количества
    специализаций её всеобщих кванторов. Применяется ко всем пяти
    нефактным клаузам типизации HM; само условие не требует вывода тела. *)
Fixpoint hm_ranked_rule_spine
    (P : forall B, environment B -> marked_goal B -> Prop)
    {B} (env : environment B) (c : marked_clause B) : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDImplies g _ _ => fun e => P _ e g
  | MDForall body => fun e => forall w,
      hm_ranked_rule_spine P (extend_environment w e) body
  | _ => fun _ => False
  end) env.

(** Общий взаимный шаг обратного вывода для телескопа правила.
    Индукционная гипотеза применяется только к телу и только на строго
    меньшей высоте; контекст тела, свидетели, ранг и голова сохраняются.
    Формулировка позволяет задавать [P] чистой синтаксической
    характеристикой всех пяти клауз, не постулируя продуктивность. *)
Lemma hm_ranked_rule_spine_replay :
    forall h r n l source B (env : environment B) c p t,
    ranked_uniform_back h r n l source B env c p t ->
    forall (P : forall C, environment C -> marked_goal C -> Prop) target,
    hm_ranked_rule_spine P env c ->
    (forall C (e : environment C) g k, k < h -> P C e g ->
      ranked_uniform k r n l source C e g ->
      ranked_uniform k r n l target C e g) ->
    ranked_uniform_back h r n l target B env c p t.
Proof.
  intros h r n l source B env c p t D.
  induction D; intros P target Shape IH; simpl in Shape; try contradiction.
  - apply RUB_rule; [exact H|]. eapply IH; eauto; lia.
  - eapply RUB_forall; [eassumption|].
    eapply IHD; [apply Shape|].
    intros C e0 g k Less Policy Body.
    eapply IH; eauto; lia.
Qed.

(** Тот же телескоп, но синтаксическое условие видит и голову правила.
    Это позволяет извлечь ground-подвыражения HM из равенства головы
    сфокусированному атому, не ограничивая произвольные термы-свидетели. *)
Fixpoint hm_ranked_guarded_spine
    (P : forall B, environment B -> marked_goal B -> nat -> term B -> Prop)
    {B} (env : environment B) (c : marked_clause B) : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDImplies g q head => fun e => P _ e g q head
  | MDForall body => fun e => forall w,
      hm_ranked_guarded_spine P (extend_environment w e) body
  | _ => fun _ => False
  end) env.

(** Фокусировка универсального телескопа извлекает его конкретное тело
    на строго меньшей высоте. Условие [P] видит открытую голову и
    сохраняется без равенства зависимых окружений. *)
Lemma hm_guarded_spine_body_observe :
    forall h r n level ctx B (env : environment B) c p target,
    ranked_uniform_back h r n level ctx B env c p target ->
    forall P, hm_ranked_guarded_spine P env c ->
    exists k C (e : environment C) (g : marked_goal C) (head : term C),
      k < h /\ P C e g p head /\ apply_bound_env e head = target /\
      ranked_uniform k r n level ctx C e g.
Proof.
  intros h r n level ctx B env c p target Back.
  induction Back; intros P Shape; simpl in Shape; try contradiction.
  - do 5 eexists. repeat split; eauto; lia.
  - destruct (IHBack P (Shape witness)) as
      (k & C & e0 & g0 & head0 & Less & Policy & Head & Body).
    exists k, C, e0, g0, head0. repeat split; auto; lia.
Qed.

(** Взаимный шаг для сфокусированной нефактной клаузы передаёт
    индукционной гипотезе фактическое равенство головы с целью, а также
    строго меньшую высоту тела. Никаких предположений о форме свободной
    first-order алгебры или об оперативном ответе не добавляется. *)
Lemma hm_ranked_guarded_spine_replay :
    forall h r n l source B (env : environment B) c p t,
    ranked_uniform_back h r n l source B env c p t ->
    forall
      (P : forall C, environment C -> marked_goal C -> nat -> term C -> Prop)
      target,
    hm_ranked_guarded_spine P env c ->
    (forall C (e : environment C) g q head k, k < h ->
      P C e g q head -> q = p -> apply_bound_env e head = t ->
      ranked_uniform k r n l source C e g ->
      ranked_uniform k r n l target C e g) ->
    ranked_uniform_back h r n l target B env c p t.
Proof.
  intros h r n l source B env c p t D.
  induction D; intros P target Shape IH; simpl in Shape; try contradiction.
  - apply RUB_rule; [exact H|]. eapply IH; eauto; lia.
  - eapply RUB_forall; [eassumption|].
    eapply IHD; [apply Shape|].
    intros C e0 g q head k Less Policy Predicate Head Body.
    eapply IH; eauto; lia.
Qed.

(** ** Ослабление, перестановка и добавление позднего префикса *)

(** Ослабление помеченных контекстов сохраняет точные замыкания, а не только
    их стирания; второе условие обеспечивает корректность новых формул под
    eigen-кванторами. *)
Definition hm_marked_context_weaken n l (old new : marked_context) : Prop :=
  (forall c, In c old -> In c new) /\
  context_weaken n l (erase_context old) (erase_context new).

(** Добавление одинаковой локальной формулы в оба контекста сохраняет
    ослабление, не требуя её отдельной корректности. *)
Lemma hm_marked_context_weaken_cons :
    forall n l old new c,
    hm_marked_context_weaken n l old new ->
    hm_marked_context_weaken n l (c :: old) (c :: new).
Proof.
  intros n l old new c [Included W]. split.
  - intros x [E|I]; [left; exact E|right; now apply Included].
  - simpl. now apply context_weaken_cons.
Qed.

(** Ослабление сохраняется при увеличении границы и уровня квантора. *)
Lemma hm_marked_context_weaken_mono :
    forall n m l k old new,
    n <= m -> l <= k -> hm_marked_context_weaken n l old new ->
    hm_marked_context_weaken m k old new.
Proof.
  intros n m l k old new N L [I W]. split; [exact I|].
  eapply context_weaken_mono; eauto.
Qed.

(** Перестановка контекста является ослаблением без дополнительных
    предположений корректности: сохраняются именно те же замыкания. *)
Lemma hm_marked_context_weaken_permutation :
    forall n l old new,
    Permutation old new -> hm_marked_context_weaken n l old new.
Proof.
  intros n l old new P. split.
  - intros c I. eapply Permutation_in; eauto.
  - unfold erase_context. split.
    + intros c I. eapply Permutation_in; [apply Permutation_map; exact P|exact I].
    + intros c I. left.
      eapply Permutation_in with (l := map erase_closure new).
      * apply Permutation_map. now apply Permutation_sym.
      * exact I.
Qed.

(** Взаимное ослабление сохраняет высоту и ранг в точности, включая
    вложенные правила и временные локальные гипотезы. Это направление
    replay переносит старый вывод в расширенный контекст, но не удаляет
    произвольные использованные гипотезы. *)
Theorem hm_ranked_context_weaken_mutual :
  (forall h rank n l old B (env : environment B) g,
    ranked_uniform h rank n l old B env g ->
    forall new, hm_marked_context_weaken n l old new ->
      ranked_uniform h rank n l new B env g) /\
  (forall h rank n l old B (env : environment B) c p t,
    ranked_uniform_back h rank n l old B env c p t ->
    forall new, hm_marked_context_weaken n l old new ->
      ranked_uniform_back h rank n l new B env c p t).
Proof.
  apply ranked_uniform_mutind; intros.
  - constructor.
  - now apply RU_eq.
  - apply RU_and; [eapply H|eapply H0]; eauto.
  - apply RU_or_l. eapply H; eauto.
  - apply RU_or_r. eapply H; eauto.
  - eapply RU_exists; [exact p|]. eapply H; eauto.
  - apply RU_forall.
    + eapply context_weaken_wf; [apply (proj2 H0)|exact c].
    + exact e0.
    + exact g0.
    + eapply H. apply (hm_marked_context_weaken_mono n (S n) l (S l));
        [lia|lia|exact H0].
  - apply RU_implies. eapply H. now apply hm_marked_context_weaken_cons.
  - eapply RU_atom.
    + eapply (proj1 H0); eauto.
    + eapply H; eauto.
  - now apply RUB_fact.
  - apply RUB_rule; [exact e0|]. eapply H; eauto.
  - apply RUB_and_l. eapply H; eauto.
  - apply RUB_and_r. eapply H; eauto.
  - eapply RUB_forall; [exact p0|]. eapply H; eauto.
Qed.

(** Перестановка помеченного контекста сохраняет исходный ранговый вывод
    с точными высотой и рангом, также внутри гипотетических подцелей. *)
Lemma hm_ranked_context_permutation :
    forall h r n l old new B (env : environment B) g,
    Permutation old new -> ranked_uniform h r n l old B env g ->
    ranked_uniform h r n l new B env g.
Proof.
  intros h r n l old new B env g P D.
  eapply (proj1 hm_ranked_context_weaken_mutual); [exact D|].
  now apply hm_marked_context_weaken_permutation.
Qed.

(** Новое локальное предположение, добавленное правилом импликации перед
    удаляемым сегментом, можно переставить за этот сегмент и включить
    в сохраняемый стек. Высота и ранг исходного вывода не меняются. *)
Lemma hm_ranked_move_local_past_later :
    forall h r n l c later old B (env : environment B) g,
    ranked_uniform h r n l (c :: later ++ old) B env g ->
    ranked_uniform h r n l (later ++ c :: old) B env g.
Proof.
  intros h r n l c later old B env g D.
  eapply hm_ranked_context_permutation; [apply Permutation_middle|exact D].
Qed.

(** Добавление любого корректного позднего префикса является помеченным
    ослаблением, независимо от порядка и повторов старого контекста. *)
Lemma hm_marked_context_weaken_later :
    forall n l later old,
    context_wf n l (erase_context later) ->
    hm_marked_context_weaken n l old (later ++ old).
Proof.
  intros n l later old W. split.
  - intros c I. apply in_or_app. auto.
  - unfold erase_context. rewrite map_app. split.
    + intros c I. apply in_or_app. auto.
    + intros c I. apply in_app_or in I. destruct I as [I|I].
      * right. apply Forall_forall with (x := c) in W; auto.
      * auto.
Qed.

(** Любой исходный RHS-вывод переносится в более поздний контекст с
    неизменными целью, подстановкой, высотой и рангом. Обратное направление
    отдельно требует устранения использований поздних клауз. *)
Theorem hm_ranked_replay_to_later :
    forall h rank n l later old B (env : environment B) g,
    context_wf n l (erase_context later) ->
    ranked_uniform h rank n l old B env g ->
    ranked_uniform h rank n l (later ++ old) B env g.
Proof.
  intros h rank n l later old B env g W D.
  eapply (proj1 hm_ranked_context_weaken_mutual); [exact D|].
  now apply hm_marked_context_weaken_later.
Qed.

(** ** Фокус связывания в сохранённой среде *)

(** В расширенном контексте доказательство связывания старого имени
    вынуждено выбрать старое замыкание. Поздние клаузы могут содержать
    произвольные тела, конъюнкции и телескопы кванторов; их ключи лишь
    должны отсутствовать в сохранённом стеке. Ранг и высота обратного
    вывода сохраняются точно. *)
Theorem hm_old_binding_focus :
    forall later oldctx names index oldkey ty h rank n l,
    nth_error names index = Some oldkey ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform h rank n l (later ++ oldctx) Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar oldkey) ty)) ->
    exists hb c, h = S hb /\ In c oldctx /\
      ranked_uniform_back hb rank n l (later ++ oldctx) (marked_binders c)
        (marked_env c) (marked_body c) hm_binding (Con (EVar oldkey) ty).
Proof.
  intros later oldctx names index oldkey ty h rank n l N Later D.
  pose proof (hm_ranked_atomic_focus h rank n l (later ++ oldctx)
    Empty_set closed_environment _ D) as Focus.
  cbn in Focus.
  destruct Focus as [hb [c [Height [Member Back]]]].
  rewrite apply_bound_env_runtime in Back.
  apply in_app_or in Member. destruct Member as [New|Old].
  - destruct (Later c New) as [key [Fresh Keyed]].
    exfalso. eapply hm_environment_keyed_tree_fresh; eauto.
  - exists hb, c. auto.
Qed.

(** Ключевой случай старой переменной: если обе реальные ранговые ветви
    выводят поиск по сохранённому окружению и связывание найденного имени,
    то выбор связывания обязательно относится к прежнему контексту.
    Высота и ранг второй ветви сохраняются, условия на тип и решения не
    накладываются. Это пока не перенос обратной цепочки в старый контекст. *)
Theorem hm_saved_variable_binding_focus :
    forall later oldctx names index name ty
      hlookup rlookup hbinding rbinding n l,
    hm_lookup_context_spec (later ++ oldctx) ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    ranked_uniform hlookup rlookup n l (later ++ oldctx)
      Empty_set closed_environment
      (MGAtom hm_lookup (args3 (hm_index index) (hm_names names) name)) ->
    ranked_uniform hbinding rbinding n l (later ++ oldctx)
      Empty_set closed_environment
      (MGAtom hm_binding (Con name ty)) ->
    exists oldkey hb c, nth_error names index = Some oldkey /\
      name = EVar oldkey /\ hbinding = S hb /\ In c oldctx /\
      ranked_uniform_back hb rbinding n l (later ++ oldctx) (marked_binders c)
        (marked_env c) (marked_body c) hm_binding
        (Con (EVar oldkey) ty).
Proof.
  intros later oldctx names index name ty hlookup rlookup hbinding rbinding
    n l C Later Lookup Binding.
  destruct (hm_ranked_lookup_nth hlookup rlookup n l (later ++ oldctx)
    names index name C Lookup) as [oldkey [N E]].
  subst name.
  destruct (hm_old_binding_focus later oldctx names index oldkey ty
    hbinding rbinding n l N Later Binding) as [hb [c [H [I Back]]]].
  exists oldkey, hb, c. auto.
Qed.

(** Индукционный шаг для атома связывания: если обратная цепочка каждой
    выбранной старой клаузы уже переносится индукционной гипотезой, то
    переносится и сам атом без изменения высоты и ранга. Гипотеза не
    утверждает существования вывода или ответа: она описывает требуемый
    шаг взаимной индукции для тела выбранного старого закона. *)
Theorem hm_old_binding_replay_step :
    forall later oldctx names index oldkey ty h rank n l,
    nth_error names index = Some oldkey ->
    (forall c, In c later ->
      exists key, ~ In key names /\
        hm_environment_keyed_tree key (marked_env c) (marked_body c)) ->
    (forall hb c, In c oldctx ->
      ranked_uniform_back hb rank n l (later ++ oldctx) (marked_binders c)
        (marked_env c) (marked_body c) hm_binding (Con (EVar oldkey) ty) ->
      ranked_uniform_back hb rank n l oldctx (marked_binders c)
        (marked_env c) (marked_body c) hm_binding (Con (EVar oldkey) ty)) ->
    ranked_uniform h rank n l (later ++ oldctx) Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar oldkey) ty)) ->
    ranked_uniform h rank n l oldctx Empty_set closed_environment
      (MGAtom hm_binding (Con (EVar oldkey) ty)).
Proof.
  intros later oldctx names index oldkey ty h rank n l N Later IH D.
  destruct (hm_old_binding_focus later oldctx names index oldkey ty
    h rank n l N Later D) as [hb [c [Height [Member Back]]]].
  subst h. eapply RU_atom.
  - exact Member.
  - rewrite apply_bound_env_runtime. now apply IH.
Qed.
