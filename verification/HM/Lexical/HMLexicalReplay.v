From Stdlib Require Import List Lia Sorting.Permutation.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalLookup.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform
  Pure.Uniform.PureUniformStructural.

(** * Сохранение старого фокуса при добавлении свежих связываний

    Этот слой выделяет из реального рангового вывода выбранную клаузу.
    Перестроение всего RHS-вывода и обработка рекурсивных тел старых
    законов [let] требуют дополнительной взаимной индукции и здесь не
    предполагаются доказанными. В следующем модуле
    [HMLexicalStack.v] перенос типизации доказывается
    для ground-выражений при условиях на лексический стек и свежесть
    ключей поздних связываний с сохранением высоты и ранга вывода. *)

(** Конечные ground-коды выражений программы HM не содержат термовых
    переменных. Однако индекс переменной выражения может быть любым
    натуральным числом: ground здесь не означает замкнутости выражения
    относительно лексических связываний или его типизируемости. *)
Inductive hm_ground_expression : runtime_term -> Prop :=
| hm_ground_int : hm_ground_expression hint
| hm_ground_bool : hm_ground_expression hbool
| hm_ground_var : forall i, hm_ground_expression (hvar (hm_index i))
| hm_ground_lam : forall body,
    hm_ground_expression body -> hm_ground_expression (hlam body)
| hm_ground_app : forall f x,
    hm_ground_expression f -> hm_ground_expression x ->
    hm_ground_expression (happ f x)
| hm_ground_pair : forall x y,
    hm_ground_expression x -> hm_ground_expression y ->
    hm_ground_expression (hpair x y)
| hm_ground_let : forall value body,
    hm_ground_expression value -> hm_ground_expression body ->
    hm_ground_expression (hlet value body).

(** Произвольное одновременное решение, без ограничения уровней и образов,
    не изменяет код фиксированного выражения HM. *)
Lemma hm_ground_expression_instance : forall e,
    hm_ground_expression e -> forall rho, instance rho e = e.
Proof.
  intros e H. induction H; intros rho; simpl; try reflexivity.
  - unfold hvar. simpl. now rewrite hm_index_instance.
  - unfold hlam. simpl. now rewrite IHhm_ground_expression.
  - unfold happ. simpl.
    now rewrite IHhm_ground_expression1, IHhm_ground_expression2.
  - unfold hpair. simpl.
    now rewrite IHhm_ground_expression1, IHhm_ground_expression2.
  - unfold hlet. simpl.
    now rewrite IHhm_ground_expression1, IHhm_ground_expression2.
Qed.

(** Если ground-выражение имеет форму переменной, его аргумент обязательно
    является закодированным натуральным индексом де Брэйна. *)
Lemma hm_ground_variable_index : forall i,
    hm_ground_expression (hvar i) -> exists k, i = hm_index k.
Proof.
  intros i Ground. inversion Ground; subst; try discriminate.
  eexists. reflexivity.
Qed.

(** Ground-применение содержит два ground-подвыражения. *)
Lemma hm_ground_application_parts : forall f x,
    hm_ground_expression (happ f x) ->
    hm_ground_expression f /\ hm_ground_expression x.
Proof.
  intros f x Ground. inversion Ground; subst; try discriminate. auto.
Qed.

(** Ground-пара содержит два ground-подвыражения. *)
Lemma hm_ground_pair_parts : forall x y,
    hm_ground_expression (hpair x y) ->
    hm_ground_expression x /\ hm_ground_expression y.
Proof.
  intros x y Ground. inversion Ground; subst; try discriminate. auto.
Qed.

(** Атомарный ранговый вывод содержит выбранное замыкание и обратный
    вывод с той же мерой [rank]; высота атома на единицу больше высоты
    обратной цепочки. Зависимое сопоставление не требует равенства типов
    окружений или аксиом об их функциях. *)
Lemma hm_ranked_atomic_focus :
    forall h rank n l ctx B (env : environment B) (g : marked_goal B),
    ranked_uniform h rank n l ctx B env g ->
    match g in marked_goal C return environment C -> Prop with
    | MGAtom p t => fun e =>
        exists hb c, h = S hb /\ In c ctx /\
          ranked_uniform_back hb rank n l ctx (marked_binders c)
            (marked_env c) (marked_body c) p (instantiate e t)
    | _ => fun _ => True
    end env.
Proof.
  intros h rank n l ctx B env g D. destruct D; simpl; eauto.
Qed.

(** Наблюдатель существования сохраняет зависимый тип окружения и точный
    свидетель специализации. *)
Definition hm_ranked_exists_view h r n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal C return environment C -> Prop with
  | MGExists body => fun e =>
      exists hb w, h = S hb /\ proof_term n l w /\
        ranked_uniform hb r n l ctx _ (extend_environment w e) body
  | _ => fun _ => True
  end) env.

(** Наблюдатель существования извлекается из конструктора вывода без
    зависимого уничтожения равенств и без аксиом о типах. *)
Lemma hm_ranked_exists_view_valid : forall h r n l ctx B env g,
    ranked_uniform h r n l ctx B env g ->
    hm_ranked_exists_view h r n l ctx B env g.
Proof. intros h r n l ctx B env g D. destruct D; simpl; eauto. Qed.

(** Наблюдатель обратного всеобщего квантора сохраняет свидетель,
    исходный контекст, точные высоту и ранг. *)
Definition hm_ranked_back_forall_view h r n l ctx B (env : environment B)
    (c : marked_clause B) p t : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDForall body => fun e =>
      exists hb w, h = S hb /\ proof_term n l w /\
        ranked_uniform_back hb r n l ctx _ (extend_environment w e) body p t
  | _ => fun _ => True
  end) env.

(** Наблюдатель обратного квантора извлекается из настоящего рангового
    вывода независимо от формы и значений свидетеля. *)
Lemma hm_ranked_back_forall_view_valid : forall h r n l ctx B env c p t,
    ranked_uniform_back h r n l ctx B env c p t ->
    hm_ranked_back_forall_view h r n l ctx B env c p t.
Proof. intros h r n l ctx B env c p t D. destruct D; simpl; eauto. Qed.

(** Наблюдатель обратного применения правила содержит равенство раскрытой
    головы и непосредственный прямой вывод его тела. *)
Definition hm_ranked_back_rule_view h r n l ctx B (env : environment B)
    (c : marked_clause B) p t : Prop :=
  (match c in marked_clause C return environment C -> Prop with
  | MDImplies body q head => fun e =>
      p = q /\ instantiate e head = t /\
      exists hb, h = S hb /\ ranked_uniform hb r n l ctx _ e body
  | _ => fun _ => True
  end) env.

(** Обратный вывод правила раскрывается без потери зависимого окружения. *)
Lemma hm_ranked_back_rule_view_valid : forall h r n l ctx B env c p t,
    ranked_uniform_back h r n l ctx B env c p t ->
    hm_ranked_back_rule_view h r n l ctx B env c p t.
Proof. intros h r n l ctx B env c p t D. destruct D; simpl; eauto. Qed.

(** Наблюдатель произвольной помеченной конъюнкции выделяет обе ветви с
    общей меньшей высотой и точной формулой ранга. *)
Definition hm_ranked_and_view h r n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal C return environment C -> Prop with
  | MGAnd tag a b => fun e =>
      exists hb ra rb, h = S hb /\ r = conjunction_rank tag ra rb /\
        ranked_uniform hb ra n l ctx _ e a /\
        ranked_uniform hb rb n l ctx _ e b
  | _ => fun _ => True
  end) env.

(** Наблюдатель конъюнкции работает как для служебной метки, так и для
    пометки [rule], не ослабляя получаемую оценку ранга. *)
Lemma hm_ranked_and_view_valid : forall h r n l ctx B env g,
    ranked_uniform h r n l ctx B env g ->
    hm_ranked_and_view h r n l ctx B env g.
Proof.
  intros h r n l ctx B env g D. destruct D; simpl; try exact I.
  exists h, r, s. auto.
Qed.

(** Наблюдатель равенства извлекает равенство раскрытых термов, не
    зависящее от программного контекста. *)
Definition hm_ranked_eq_view {B} (env : environment B) (g : marked_goal B)
    : Prop :=
  (match g in marked_goal C return environment C -> Prop with
  | MGEq a b => fun e => instantiate e a = instantiate e b
  | _ => fun _ => True
  end) env.

(** Наблюдатель равенства корректен для настоящего рангового вывода. *)
Lemma hm_ranked_eq_view_valid : forall h r n l ctx B env g,
    ranked_uniform h r n l ctx B env g -> hm_ranked_eq_view env g.
Proof. intros h r n l ctx B env g D. destruct D; simpl; auto. Qed.

(** Ранг корня равенства всегда равен нулю. *)
Definition hm_ranked_eq_rank {B} (r : nat) (g : marked_goal B) : Prop :=
  match g with MGEq _ _ => r = 0 | _ => True end.

(** Нулевой ранг извлекается без зависимого уничтожения равенств. *)
Lemma hm_ranked_eq_rank_valid : forall h r n l ctx B env g,
    ranked_uniform h r n l ctx B env g -> hm_ranked_eq_rank r g.
Proof. intros h r n l ctx B env g D. destruct D; simpl; auto. Qed.

(** Равенство переносится в любой контекст с теми же высотой и рангом.
    Для невозможного ненулевого ранга используется инверсия корня вывода. *)
Lemma hm_ranked_eq_replay :
    forall h r n l source target B (env : environment B) a b,
    ranked_uniform h r n l source B env (MGEq a b) ->
    ranked_uniform h r n l target B env (MGEq a b).
Proof.
  intros h r n l source target B env a b D.
  pose proof (hm_ranked_eq_view_valid h r n l source B env (MGEq a b) D) as E.
  pose proof (hm_ranked_eq_rank_valid h r n l source B env (MGEq a b) D) as R.
  simpl in E, R. subst r. now apply RU_eq.
Qed.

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
    (forall hb w, hb < h -> proof_term n l w ->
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

(** Наблюдатель [forall] сохраняет все три условия корректности и точный
    новый eigen-параметр вместе с меньшей высотой подвывода. *)
Definition hm_ranked_forall_view h r n l ctx B (env : environment B)
    (g : marked_goal B) : Prop :=
  (match g in marked_goal C return environment C -> Prop with
  | MGForall body => fun e =>
      context_wf n l (erase_context ctx) /\ environment_wf n l e /\
      goal_wf n l (GForall (erase_goal body)) /\
      exists hb, h = S hb /\
        ranked_uniform hb r (S n) (S l) ctx _
          (extend_environment (EVar (n, S l)) e) body
  | _ => fun _ => True
  end) env.

(** Наблюдатель извлекается непосредственно из рангового правила [forall]. *)
Lemma hm_ranked_forall_view_valid : forall h r n l ctx B env g,
    ranked_uniform h r n l ctx B env g ->
    hm_ranked_forall_view h r n l ctx B env g.
Proof.
  intros h r n l ctx B env g D. destruct D; simpl; try exact I.
  simpl in H1. split; [exact H|]. split; [exact H0|].
  split; [exact H1|]. now exists h.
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
    instantiate env t = instantiate env' t' ->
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
    instantiate env value = F -> instantiate env ns = hm_names names ->
    (ranked_uniform h r n l source Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names names) (instantiate env typ))) ->
     ranked_uniform h r n l target Empty_set closed_environment
      (MGAtom hm_typeof (args3 F (hm_names names) (instantiate env typ)))) ->
    ranked_uniform h r n l source B env (MGAtom hm_typeof (args3 value ns typ)) ->
    ranked_uniform h r n l target B env (MGAtom hm_typeof (args3 value ns typ)).
Proof.
  intros h r n l source target B env value ns typ F names V N IH D.
  assert (Eq : instantiate env (args3 value ns typ) =
      instantiate closed_environment (args3 F (hm_names names) (instantiate env typ))).
  { unfold args3. simpl. rewrite V, N. now repeat rewrite instantiate_runtime. }
  eapply hm_ranked_atom_instantiate_transport; [symmetry; exact Eq|].
  apply IH. eapply hm_ranked_atom_instantiate_transport; eauto.
Qed.

(** Фактная клауза может содержать телескопы и конъюнкции, но не имеет
    тел правил, вызывающих подцели. *)
Fixpoint hm_marked_fact_only {B} (c : marked_clause B) : Prop :=
  match c with
  | MDAtom _ _ => True
  | MDImplies _ _ _ => False
  | MDForall d => hm_marked_fact_only d
  | MDAnd a b => hm_marked_fact_only a /\ hm_marked_fact_only b
  end.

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
  - eapply RUB_forall; [exact H|]. now apply IHD.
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
  - eapply RUB_forall; [exact H|].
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
      P C e g q head -> q = p -> instantiate e head = t ->
      ranked_uniform k r n l source C e g ->
      ranked_uniform k r n l target C e g) ->
    ranked_uniform_back h r n l target B env c p t.
Proof.
  intros h r n l source B env c p t D.
  induction D; intros P target Shape IH; simpl in Shape; try contradiction.
  - apply RUB_rule; [exact H|]. eapply IH; eauto; lia.
  - eapply RUB_forall; [exact H|].
    eapply IHD; [apply Shape|].
    intros C e0 g q head k Less Policy Predicate Head Body.
    eapply IH; eauto; lia.
Qed.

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
  rewrite instantiate_runtime in Back.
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
  - rewrite instantiate_runtime. now apply IH.
Qed.
