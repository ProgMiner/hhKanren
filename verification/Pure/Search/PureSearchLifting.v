From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination
   Pure.PureFormulas Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchProgress Pure.Search.PureSearchFairness Pure.Uniform.PureUniform.

Require Export Pure.Search.PureSearchPreparation.

(** * Поднятие равномерного вывода в конкретный поиск

    Продолжая подготовку, рассматриваем цели и обратный вывод программных
    формул совместно. Модель хранилища здесь — синтаксическое решение,
    удовлетворяющее [store_model] и [scoped_instance], а не модель Крипке.
    Отдельно нужны корректность начального узла и конечный равномерный
    вывод секвенции после применения решения при входной границе.
    Индукция по высоте вывода строит представляющий ответ в любом
    заданном исполнении. Справедливость сохраняет ответы выбранных
    ветвей, а перенос через остаточную подстановку согласует подвыводы,
    между которыми изменилось хранилище. *)

(** ** Последовательная конъюнкция и остаточное решение *)

(** Конечный ответ корректного листа сохраняет корректность состояния и не
    уменьшает счётчик: контракт структурного поиска применяется к достижимому
    шагу, выдавшему этот ответ. *)
Lemma lifting_answer_state : forall B d (env : environment B) level
    (g : goal B) s tr out,
    leaf_wf d env level g s ->
    executes (Running (Leaf d env level g s)) tr ->
    in_stream (Answer out) tr ->
    state_wf out /\ next_id s <= next_id out.
Proof.
  intros B d env level g s tr out W Ex In.
  destruct (executes_answer_reaches _ _ In _ Ex) as [u [next [Reach Step]]].
  eapply (structural_answer_contract _ _
    (@leaf_structural_initial B d env level g s W)); eauto.
Qed.

(** Перенос правого подвывода конъюнкции. Ответ левой ветви задаёт
    остаточную подстановку и, возможно, больший счётчик. Согласие решений
    ниже старой границы и монотонность вывода по счётчику сохраняют одну
    и ту же оценку высоты [h]. Представление остатка ответом правой ветви
    затем даёт представление исходного решения на исходной границе. *)
Lemma bounded_conjunction_transport : forall h B (a b : goal B)
    d (env : environment B) level s rho lt mid,
    leaf_wf d env level (GAnd a b) s ->
    bounded_uniform h (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho b) ->
    executes (Running (Leaf d env level a s)) lt ->
    in_stream (Answer mid) lt -> represents_below (next_id s) rho mid ->
    exists q, leaf_wf d env level b mid /\
      store_model q (store mid) /\ scoped_instance q /\
      bounded_uniform h (next_id mid) level (solution_context q d) B
        (solution_environment q env) (solution_goal q b) /\
      forall out, represents_below (next_id mid) q out ->
        represents_below (next_id s) rho out.
Proof.
  intros h B a b d env level s rho lt mid W U Ex In Rep.
  assert (WA : leaf_wf d env level a s).
  { unfold leaf_wf in *; simpl in *; tauto. }
  destruct (lifting_answer_state B d env level a s lt mid WA Ex In)
    as [SW Bound].
  destruct (represents_below_residual _ _ _ (proj1 (proj2 SW)) Rep)
    as [q [SC [M Same]]].
  destruct W as [_ [D [E [A G]]]].
  exists q; split.
  - unfold leaf_wf. split; [exact SW|]. split.
    + eapply context_wf_mono; eauto.
    + split.
      * intros x. eapply runtime_wf_mono; eauto.
      * eapply (proj1 formulas_wf_mono); eauto.
  - split; [exact M|]. split; [exact SC|]. split.
    + eapply (proj1 bounded_uniform_bound_mutual); [|exact Bound].
      eapply bounded_solution_uniform_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** ** Выбор замыканий и сопоставление голов *)

(** Справедливый выбор конечного списка не теряет ответ выбранного замыкания:
    на каждом шаге исполнения обе ветви суммы существуют по структурной
    корректности, а наблюдение нужной ветви переносится чередованием. *)
Lemma select_member_fair : forall remaining d level p target s c bt tr r,
    In c remaining -> select_wf d remaining level target s ->
    executes (Running (Backchain d (closure_env c) level
      (closure_clause c) p target s)) bt ->
    executes (Running (Select d remaining level p target s)) tr ->
    in_stream r bt -> in_stream r tr.
Proof.
  induction remaining as [|[B clause env] tail IH];
    intros d level p target s c bt tr r Member W Back Sel In.
  - inversion Member.
  - destruct (select_cons_wf d clause env tail level target s W) as [WB WT].
    destruct (structural_execution_exists (Backchain d env level clause p target s)
      (next_id s) ltac:(simpl; auto)) as [left Left].
    destruct (structural_execution_exists (Select d tail level p target s)
      (next_id s) ltac:(simpl; auto)) as [right Right].
    inversion Sel; subst.
    match goal with
    | H : step (Select d _ level p target s) _ _ |- _ =>
        destruct (step_unique _ _ _ _ _ H
          (Step_select_cons B d clause env tail level p target s)) as [L C];
          subst
    end.
    constructor. apply (proj2 (sum_executes_in _ _ _ _ _ r Left Right H1)).
    destruct Member as [Equal|Member].
    + subst c. left. eapply in_equal_streams; [|exact In].
      eapply executes_unique; eassumption.
    + right. eapply IH; eauto.
Qed.

(** Обратный вывод факта сводится к одной унификации головы с целью.
    Допустимое решение исключает неудачу, а общность унификатора даёт
    представление решения в первом ответе любого исполнения. *)
Lemma backchain_fact_complete : forall B d (env : environment B) level
    p head target s rho tr,
    backchain_wf d env level (DAtom p head) target s ->
    store_model rho (store s) -> scoped_instance rho ->
    subst_logical rho (apply_bound_env env head) = subst_logical rho target ->
    executes (Running (Backchain d env level (DAtom p head) p target s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d env level p head target s rho tr W M SC Eq Ex.
  destruct W as [SW [D [E [Head Target]]]].
  destruct (instantiate_wf head env (next_id s) level (apply_bound_env env head)
    Head E eq_refl) as [HB _].
  destruct (equation_has_representing_unifier _ _ _ _ SW HB (proj1 Target)
    M SC Eq) as [out [U Rep]].
  assert (Step : step (Backchain d env level (DAtom p head) p target s)
      (Answer out) Stop).
  { eapply Step_back_atom_success; [reflexivity|exact U]. }
  inversion Ex; subst.
  match goal with
  | H : step (Backchain d env level (DAtom p head) p target s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ Step H) as [L C]; subst
  end.
  exists out; split; [constructor|exact Rep].
Qed.

(** Оба компонента программной конъюнкции получают справедливую долю шагов;
    любое конечное наблюдение одной ветви присутствует в общем исполнении. *)
Lemma backchain_and_fair : forall B d (env : environment B) level a b p target s
    left right tr r,
    executes (Running (Backchain d env level a p target s)) left ->
    executes (Running (Backchain d env level b p target s)) right ->
    executes (Running (Backchain d env level (DAnd a b) p target s)) tr ->
    (in_stream r left \/ in_stream r right) -> in_stream r tr.
Proof.
  intros B d env level a b p target s left right tr r L R Ex In.
  inversion Ex; subst.
  match goal with
  | H : step (Backchain d env level (DAnd a b) p target s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H
        (Step_back_and B d env level a b p target s)) as [E C]; subst
  end.
  constructor. eapply (proj2 (sum_executes_in _ _ _ _ _ r L R H1)); exact In.
Qed.

(** Сопоставление головы правила сохраняет не только разрешимость тела, но и
    исходную границу его высоты после перехода к остаточной модели. *)
Lemma bounded_backchain_rule_unifier : forall height B d (env : environment B)
    level body p head target s rho,
    backchain_wf d env level (DImplies body p head) target s ->
    store_model rho (store s) -> scoped_instance rho ->
    subst_logical rho (apply_bound_env env head) = subst_logical rho target ->
    bounded_uniform height (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho body) ->
    exists mid q,
      unify [(apply_bound_env env head, target)] s (Some mid) /\
      leaf_wf d env level body mid /\ store_model q (store mid) /\
      scoped_instance q /\
      bounded_uniform height (next_id mid) level (solution_context q d) B
        (solution_environment q env) (solution_goal q body) /\
      forall out, represents_below (next_id mid) q out ->
        represents_below (next_id s) rho out.
Proof.
  intros height B d env level body p head target s rho W M SC Eq U.
  destruct W as [SW [D [E [[Body Head] Target]]]].
  destruct (instantiate_wf head env (next_id s) level (apply_bound_env env head)
    Head E eq_refl) as [HB _].
  destruct (equation_has_representing_unifier _ _ _ _ SW HB (proj1 Target)
    M SC Eq) as [mid [Unify Rep]].
  destruct (unification_state_wf _ _ _ _ SW HB (proj1 Target) Unify)
    as [MW Bound].
  destruct (represents_below_residual _ _ _ (proj1 (proj2 MW)) Rep)
    as [q [QS [QM Same]]].
  exists mid, q. split; [exact Unify|]. split.
  - unfold leaf_wf. split; [exact MW|]. split.
    + eapply context_wf_mono; [exact Bound|apply le_n|exact D].
    + split.
      * intros x. eapply runtime_wf_mono; [exact Bound|apply le_n|apply E].
      * eapply (proj1 formulas_wf_mono); [exact Bound|apply le_n|exact Body].
  - split; [exact QM|]. split; [exact QS|]. split.
    + eapply (proj1 bounded_uniform_bound_mutual); [|exact Bound].
      eapply bounded_solution_uniform_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** Свойство lifting программной формулы параметризовано исходной целью
    обратного вывода: она инстанцируется тем же решением, что и формула. *)
Definition lifting_back_property {B} (c : clause B) : Prop :=
  forall d (env : environment B) level p target s rho tr,
    backchain_wf d env level c target s ->
    store_model rho (store s) -> scoped_instance rho ->
    uniform_back (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_clause rho c) p
      (subst_logical rho target) ->
    executes (Running (Backchain d env level c p target s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.

(** Для факта обратный вывод определяет совпадение предикатов и совпадение
    инстанцированной головы с аргументом цели. *)
Lemma uniform_back_fact_observation : forall n level d B
    (env : environment B) (c : clause B) p t,
    uniform_back n level d B env c p t ->
    match c in clause C return environment C -> Prop with
    | DAtom q head => fun e => q = p /\ apply_bound_env e head = t
    | _ => fun _ => True
    end env.
Proof. intros n level d B env c p t H; destruct H; simpl; auto. Qed.

(** Факт обладает свойством lifting: равенство голов извлекается из
    обратного вывода, после чего применяется полнота унификации. *)
Lemma lifting_back_fact : forall B p (head : term B),
    lifting_back_property (DAtom p head).
Proof.
  intros B p head d env level target_p target s rho tr W M SC U Ex.
  pose proof (uniform_back_fact_observation _ _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct Obs as [P Eq]. subst target_p.
  rewrite apply_bound_env_solution_term in Eq.
  eapply backchain_fact_complete; eassumption.
Qed.

(** ** Разбор прямого и обратного выводов по высоте *)

(** При нулевой высоте прямой вывод может состоять только из истины или
    синтаксического равенства; зависимый разбор сохраняет тип окружения. *)
Lemma bounded_uniform_zero_observation : forall h n l d B
    (e : environment B) g, bounded_uniform h n l d B e g -> h = 0 ->
    match g in goal C return environment C -> Prop with
    | GTrue => fun _ => True
    | GEq a b => fun e' => apply_bound_env e' a = apply_bound_env e' b
    | _ => fun _ => False
    end e.
Proof.
  intros h n l d B e g U. destruct U; simpl; intros Z; try discriminate; auto.
Qed.

(** При высоте [S k] выбранная ветвь дизъюнкции имеет высоту не больше [k]. *)
Lemma bounded_uniform_or_observation : forall h n l d B (e : environment B) g,
    bounded_uniform h n l d B e g ->
    match g in goal C return environment C -> Prop with
    | GOr a b => fun e' => forall k, h = S k ->
        bounded_uniform k n l d _ e' a \/ bounded_uniform k n l d _ e' b
    | _ => fun _ => True
    end e.
Proof.
  intros h n l d B e g U. destruct U; simpl; auto;
    intros k Eq; inversion Eq; subst; auto.
Qed.

(** Оба подвывода конъюнкции имеют строго меньшую общую границу высоты. *)
Lemma bounded_uniform_and_observation : forall h n l d B (e : environment B) g,
    bounded_uniform h n l d B e g ->
    match g in goal C return environment C -> Prop with
    | GAnd a b => fun e' => forall k, h = S k ->
        bounded_uniform k n l d _ e' a /\ bounded_uniform k n l d _ e' b
    | _ => fun _ => True
    end e.
Proof.
  intros h n l d B e g U. destruct U; simpl; auto;
    intros k Eq; inversion Eq; subst; auto.
Qed.

(** Тело гипотетической цели использует на единицу меньшую границу высоты и
    контекст, расширенный соответствующим замыканием. *)
Lemma bounded_uniform_implies_observation : forall h n l d B
    (e : environment B) g, bounded_uniform h n l d B e g ->
    match g in goal C return environment C -> Prop with
    | GImplies c a => fun e' => forall k, h = S k ->
        bounded_uniform k n l
          ({| closure_binders := _; closure_clause := c; closure_env := e' |} :: d)
          _ e' a
    | _ => fun _ => True
    end e.
Proof.
  intros h n l d B e g U. destruct U; simpl; auto;
    intros k Eq; inversion Eq; subst; auto.
Qed.

(** Экзистенциальный подвывод имеет строго меньшую высоту и содержит
    допустимый свидетель на исходной границе. *)
Lemma bounded_uniform_exists_observation : forall h n l d B
    (e : environment B) g, bounded_uniform h n l d B e g ->
    match g in goal C return environment C -> Prop with
    | GExists body => fun e' => forall k, h = S k ->
        exists w, runtime_term_wf n l w /\
          bounded_uniform k n l d _ (extend_environment w e') body
    | _ => fun _ => True
    end e.
Proof.
  intros h n l d B e g U. destruct U; simpl; auto;
    intros k Eq; inversion Eq; subst; eauto.
Qed.

(** Тело всеобщной цели имеет меньшую высоту и раскрыто свежей
    eigen-переменной исходной границы. *)
Lemma bounded_uniform_forall_observation : forall h n l d B
    (e : environment B) g, bounded_uniform h n l d B e g ->
    match g in goal C return environment C -> Prop with
    | GForall body => fun e' => forall k, h = S k ->
        bounded_uniform k (S n) (S l) d _
          (extend_environment (EVar (n, S l)) e') body
    | _ => fun _ => True
    end e.
Proof.
  intros h n l d B e g U. destruct U; simpl; auto;
    intros k Eq; inversion Eq; subst; auto.
Qed.

(** Атомарный шаг выбирает замыкание и обратный вывод меньшей высоты. *)
Lemma bounded_uniform_atom_observation : forall h n l d B
    (e : environment B) g, bounded_uniform h n l d B e g ->
    match g in goal C return environment C -> Prop with
    | GAtom p t => fun e' => forall k, h = S k -> exists c,
        In c d /\ bounded_uniform_back k n l d (closure_binders c)
          (closure_env c) (closure_clause c) p (apply_bound_env e' t)
    | _ => fun _ => True
    end e.
Proof.
  intros h n l d B e g U. destruct U; simpl; auto;
    intros k Eq; inversion Eq; subst; eauto.
Qed.

(** При нулевой высоте обратный вывод может состоять только из факта. *)
Lemma bounded_uniform_back_zero_observation : forall h n l d B
    (e : environment B) c p t, bounded_uniform_back h n l d B e c p t -> h = 0 ->
    match c in clause C return environment C -> Prop with
    | DAtom q head => fun e' => q = p /\ apply_bound_env e' head = t
    | _ => fun _ => False
    end e.
Proof.
  intros h n l d B e c p t U. destruct U; simpl; intros Z;
    try discriminate; auto.
Qed.

(** Обратный вывод программной конъюнкции выбирает один компонент на строго
    меньшей высоте, сохраняя предикат и терм цели. *)
Lemma bounded_uniform_back_and_observation : forall h n l d B
    (e : environment B) c p t, bounded_uniform_back h n l d B e c p t ->
    match c in clause C return environment C -> Prop with
    | DAnd a b => fun e' => forall k, h = S k ->
        bounded_uniform_back k n l d _ e' a p t \/
        bounded_uniform_back k n l d _ e' b p t
    | _ => fun _ => True
    end e.
Proof.
  intros h n l d B e c p t U. destruct U; simpl; auto;
    intros k Eq; inversion Eq; subst; auto.
Qed.

(** Правило обратного вывода раскрывает голову и вывод тела на строго
    меньшей высоте. *)
Lemma bounded_uniform_back_rule_observation : forall h n l d B
    (e : environment B) c p t, bounded_uniform_back h n l d B e c p t ->
    match c in clause C return environment C -> Prop with
    | DImplies body q head => fun e' => forall k, h = S k ->
        q = p /\ apply_bound_env e' head = t /\ bounded_uniform k n l d _ e' body
    | _ => fun _ => True
    end e.
Proof.
  intros h n l d B e c p t U. destruct U; simpl; auto;
    intros k Eq; inversion Eq; subst; auto.
Qed.

(** Специализация всеобщей программной формулы содержит свидетель и подвывод
    строго меньшей высоты. *)
Lemma bounded_uniform_back_forall_observation : forall h n l d B
    (e : environment B) c p t, bounded_uniform_back h n l d B e c p t ->
    match c in clause C return environment C -> Prop with
    | DForall body => fun e' => forall k, h = S k ->
        exists w, runtime_term_wf n l w /\
          bounded_uniform_back k n l d _ (extend_environment w e') body p t
    | _ => fun _ => True
    end e.
Proof.
  intros h n l d B e c p t U. destruct U; simpl; auto;
    intros k Eq; inversion Eq; subst; eauto.
Qed.

(** ** Свежие логические переменные для свидетелей *)

(** Свидетель существования присваивается свежей переменной; поточечный
    перенос и увеличение границы сохраняют высоту вывода тела. *)
Lemma bounded_lifting_exists : forall h B (a : goal (option B)),
    (forall d (env : environment (option B)) level s rho tr,
      leaf_wf d env level a s -> store_model rho (store s) -> scoped_instance rho ->
      bounded_uniform h (next_id s) level (solution_context rho d) _
        (solution_environment rho env) (solution_goal rho a) ->
      executes (Running (Leaf d env level a s)) tr ->
      exists out, in_stream (Answer out) tr /\ represents_below (next_id s) rho out) ->
    forall d (env : environment B) level s rho tr,
      leaf_wf d env level (GExists a) s -> store_model rho (store s) ->
      scoped_instance rho ->
      bounded_uniform (S h) (next_id s) level (solution_context rho d) B
        (solution_environment rho env) (solution_goal rho (GExists a)) ->
      executes (Running (Leaf d env level (GExists a) s)) tr ->
      exists out, in_stream (Answer out) tr /\ represents_below (next_id s) rho out.
Proof.
  intros h B a IH d env level s rho tr W M SC U Ex.
  pose proof (bounded_uniform_exists_observation _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct (Obs h eq_refl) as [w [Witness Body]].
  set (q := fun x => if variable_eq_dec x (next_id s, level) then w else rho x).
  assert (Same : same_below (next_id s) rho q).
  { intros x X. unfold q. destruct (variable_eq_dec x (next_id s, level));
      [subst; simpl in X; lia|reflexivity]. }
  assert (QW : q (next_id s, level) = w).
  { unfold q. destruct (variable_eq_dec (next_id s, level)
      (next_id s, level)); congruence. }
  assert (QS : scoped_instance q).
  { intros x. unfold q. destruct (variable_eq_dec x (next_id s, level));
      [subst x; exact (proj2 Witness)|apply SC]. }
  assert (QM : store_model q (store s)).
  { eapply store_model_transport; [exact (proj1 (proj1 W))|exact Same|exact M]. }
  destruct W as [SW [DW [EW AW]]].
  assert (BQ : bounded_uniform h (next_id s) level (solution_context q d)
      (option B) (solution_environment q (extend_environment
        (fst (fresh level s)) env)) (solution_goal q a)).
  { rewrite <- (proj1 solution_formulas_same_below _ a (next_id s) level
      rho q AW Same).
    eapply (proj1 bounded_uniform_pointwise_mutual); [exact Body| |].
    - eapply solution_context_same_below; eauto.
    - intros [x|]; simpl.
      + eapply subst_logical_same_below; [exact (proj1 (EW x))|exact Same].
      + symmetry. exact QW. }
  assert (WExists : leaf_wf d env level (GExists a) s).
  { unfold leaf_wf; simpl; auto. }
  clear QW. inversion Ex; subst.
  match goal with
  | H : step (Leaf d env level (GExists a) s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H (Step_exists B d env level a s))
        as [L C]; subst
  end.
  destruct (IH d (extend_environment (fst (fresh level s)) env) level
    (snd (fresh level s)) q rest) as [out [In Rep]].
  - now apply exists_leaf_wf.
  - exact QM.
  - exact QS.
  - simpl. eapply (proj1 bounded_uniform_bound_mutual); [exact BQ|lia].
  - exact H1.
  - exists out; split; [now constructor|].
    eapply (represents_below_same_trans (next_id s) (S (next_id s)));
      [lia|exact Same|exact Rep].
Qed.

(** Свежая логическая переменная специализирует всеобщую программную формулу
    без увеличения высоты подвывода и с сохранением исходного решения на старой
    границе. *)
Lemma bounded_lifting_back_forall : forall h B (body : clause (option B)),
    (forall d (env : environment (option B)) level p target s rho tr,
      backchain_wf d env level body target s -> store_model rho (store s) ->
      scoped_instance rho ->
      bounded_uniform_back h (next_id s) level (solution_context rho d) _
        (solution_environment rho env) (solution_clause rho body) p
        (subst_logical rho target) ->
      executes (Running (Backchain d env level body p target s)) tr ->
      exists out, in_stream (Answer out) tr /\ represents_below (next_id s) rho out) ->
    forall d (env : environment B) level p target s rho tr,
      backchain_wf d env level (DForall body) target s ->
      store_model rho (store s) -> scoped_instance rho ->
      bounded_uniform_back (S h) (next_id s) level (solution_context rho d) B
        (solution_environment rho env) (solution_clause rho (DForall body)) p
        (subst_logical rho target) ->
      executes (Running (Backchain d env level (DForall body) p target s)) tr ->
      exists out, in_stream (Answer out) tr /\ represents_below (next_id s) rho out.
Proof.
  intros h B body IH d env level p target s rho tr W M SC U Ex.
  pose proof (bounded_uniform_back_forall_observation _ _ _ _ _ _ _ _ _ U)
    as Obs.
  simpl in Obs. destruct (Obs h eq_refl) as [w [Witness Der]].
  set (q := fun x => if variable_eq_dec x (next_id s, level) then w else rho x).
  assert (Same : same_below (next_id s) rho q).
  { intros x X. unfold q. destruct (variable_eq_dec x (next_id s, level));
      [subst x; simpl in X; lia|reflexivity]. }
  assert (QW : q (next_id s, level) = w).
  { unfold q. destruct (variable_eq_dec (next_id s, level)
      (next_id s, level)); congruence. }
  assert (QS : scoped_instance q).
  { intros x. unfold q. destruct (variable_eq_dec x (next_id s, level));
      [subst x; exact (proj2 Witness)|apply SC]. }
  assert (QM : store_model q (store s)).
  { eapply store_model_transport; [exact (proj1 (proj1 W))|exact Same|exact M]. }
  destruct W as [SW [DW [EW [CW TW]]]].
  assert (BQ : bounded_uniform_back h (next_id s) level (solution_context q d)
      (option B) (solution_environment q (extend_environment
        (fst (fresh level s)) env)) (solution_clause q body) p
      (subst_logical q target)).
  { rewrite <- (proj2 solution_formulas_same_below _ body (next_id s) level
      rho q CW Same).
    rewrite <- (subst_logical_same_below _ _ _ _ (proj1 TW) Same).
    eapply (proj2 bounded_uniform_pointwise_mutual); [exact Der| |].
    - eapply solution_context_same_below; eauto.
    - intros [x|]; simpl.
      + eapply subst_logical_same_below; [exact (proj1 (EW x))|exact Same].
      + symmetry. exact QW. }
  assert (WForall : backchain_wf d env level (DForall body) target s).
  { unfold backchain_wf; simpl; auto. }
  clear QW. inversion Ex; subst.
  match goal with
  | Step : step (Backchain d env level (DForall body) p target s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ Step
        (Step_back_forall B d env level body p target s)) as [L C]; subst
  end.
  destruct (IH d (extend_environment (fst (fresh level s)) env) level p target
    (snd (fresh level s)) q rest) as [out [In Rep]].
  - now apply back_forall_wf.
  - exact QM.
  - exact QS.
  - simpl. eapply (proj2 bounded_uniform_bound_mutual); [exact BQ|lia].
  - exact H1.
  - exists out; split; [now constructor|].
    eapply (represents_below_same_trans (next_id s) (S (next_id s)));
      [lia|exact Same|exact Rep].
Qed.

(** ** Взаимное поднятие выводов в исполнения поиска *)

(** Совместный lifting по числовой высоте: гипотеза индукции относится ко
    всем выводам меньшей высоты, включая заново переименованные и поточечно
    перенесённые выводы, а не только к исходному объекту доказательства. *)
Theorem bounded_uniform_search_lifting_mutual : forall height,
  (forall B d (env : environment B) level (g : goal B) s rho tr,
    leaf_wf d env level g s -> store_model rho (store s) ->
    scoped_instance rho ->
    bounded_uniform height (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho g) ->
    executes (Running (Leaf d env level g s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out) /\
  (forall B d (env : environment B) level (c : clause B) p target s rho tr,
    backchain_wf d env level c target s -> store_model rho (store s) ->
    scoped_instance rho ->
    bounded_uniform_back height (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_clause rho c) p
      (subst_logical rho target) ->
    executes (Running (Backchain d env level c p target s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out).
Proof.
  induction height as [|height [GoalIH BackIH]]; split.
  - intros B d env level g s rho tr W M SC U Ex.
    pose proof (bounded_uniform_zero_observation _ _ _ _ _ _ _ U eq_refl)
      as Obs.
    destruct g; simpl in Obs; try contradiction.
    + repeat rewrite apply_bound_env_solution_term in Obs.
      eapply equality_search_complete; eassumption.
    + eapply true_search_complete; eassumption.
  - intros B d env level c p target s rho tr W M SC U Ex.
    pose proof (bounded_uniform_back_zero_observation _ _ _ _ _ _ _ _ _ U eq_refl)
      as Obs.
    destruct c; simpl in Obs; try contradiction.
    destruct Obs as [P Eq]. subst p. rewrite apply_bound_env_solution_term in Eq.
    eapply backchain_fact_complete; eassumption.
  - intros B d env level g s rho tr W M SC U Ex.
    destruct g as [p t|a b| | |a b|a b|a|a|c a].
    + pose proof (bounded_uniform_atom_observation _ _ _ _ _ _ _ U) as Obs.
      simpl in Obs. destruct (Obs height eq_refl) as [selected [In Der]].
      unfold solution_context in In. apply in_map_iff in In.
      destruct In as [[C selected_clause e] [Eq In]]. subst selected. simpl in Der.
      rewrite apply_bound_env_solution_term in Der.
      assert (BW : backchain_wf d e level selected_clause (apply_bound_env env t0) s).
      { destruct W as [SW [DW [EW TW]]].
        pose proof DW as CW. apply Forall_forall with
          (x := {| closure_binders := C; closure_clause := selected_clause;
                  closure_env := e |}) in CW; [|exact In].
        destruct CW as [CE CP]. unfold backchain_wf. split; [exact SW|].
        split; [exact DW|]. split; [exact CE|]. split; [exact CP|].
        eapply instantiate_wf; eauto. }
      destruct (structural_execution_exists
        (Backchain d e level selected_clause t (apply_bound_env env t0) s) (next_id s)
        ltac:(simpl; auto)) as [bt BT].
      destruct (BackIH C d e level selected_clause t (apply_bound_env env t0) s rho bt
        BW M SC Der BT) as [out [Answer Rep]].
      inversion Ex; subst.
      match goal with
      | Step : step (Leaf d env level (GAtom t t0) s) _ _ |- _ =>
        destruct (step_unique _ _ _ _ _ Step
          (Step_atom _ d env level t t0 (apply_bound_env env t0) s eq_refl)) as [L K];
          subst
      end.
      exists out; split; [|exact Rep]. constructor.
      eapply select_member_fair with
        (c := {| closure_binders := C; closure_clause := selected_clause; closure_env := e |})
        (bt := bt); simpl; eauto using atom_select_wf.
    + pose proof ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U) as UE.
      pose proof (uniform_equality_observation _ _ _ _ _ _ UE) as Eq.
      simpl in Eq. repeat rewrite apply_bound_env_solution_term in Eq.
      eapply equality_search_complete; eassumption.
    + eapply true_search_complete; eassumption.
    + exfalso. eapply (uniform_not_false _ _ _ _ _ _
        ((proj1 bounded_uniform_forget) _ _ _ _ _ _ _ U)).
    + match goal with
      | W0 : leaf_wf d env level (GAnd ?x ?y) s |- _ =>
        assert (WA : leaf_wf d env level x s) by
          (unfold leaf_wf in *; simpl in *; tauto);
        destruct (structural_execution_exists _ _
          (@leaf_structural_initial _ d env level x s WA)) as [lt L];
        pose proof (bounded_uniform_and_observation _ _ _ _ _ _ _ U) as Obs;
        simpl in Obs; destruct (Obs height eq_refl) as [A B0];
        destruct (GoalIH _ d env level x s rho lt WA M SC A L)
          as [mid [In Rep]];
        destruct (bounded_conjunction_transport height _ x y d env level s rho
          lt mid W B0 L In Rep) as [q [WB [MQ [SQ [UQ Preserve]]]]];
        destruct (structural_execution_exists _ _
          (@leaf_structural_initial _ d env level y mid WB)) as [rt R];
        destruct (GoalIH _ d env level y mid q rt WB MQ SQ UQ R)
          as [out [InR RepR]];
        exists out; split;
        [eapply conjunction_fair; eassumption|now apply Preserve]
      end.
    + match goal with
      | W0 : leaf_wf d env level (GOr ?x ?y) s |- _ =>
        assert (WA : leaf_wf d env level x s) by
          (unfold leaf_wf in *; simpl in *; tauto);
        assert (WB : leaf_wf d env level y s) by
          (unfold leaf_wf in *; simpl in *; tauto);
        destruct (structural_execution_exists _ _
          (@leaf_structural_initial _ d env level x s WA)) as [lt L];
        destruct (structural_execution_exists _ _
          (@leaf_structural_initial _ d env level y s WB)) as [rt R];
        pose proof (bounded_uniform_or_observation _ _ _ _ _ _ _ U) as Obs;
        simpl in Obs; destruct (Obs height eq_refl) as [A|B0];
        [ destruct (GoalIH _ d env level x s rho lt WA M SC A L)
            as [out [In Rep]];
          exists out; split; [|exact Rep];
          eapply disjunction_fair; [exact L|exact R|exact Ex|left; exact In]
        | destruct (GoalIH _ d env level y s rho rt WB M SC B0 R)
            as [out [In Rep]];
          exists out; split; [|exact Rep];
          eapply disjunction_fair; [exact L|exact R|exact Ex|right; exact In] ]
      end.
    + match goal with
      | W0 : leaf_wf d env level (GExists ?body) s |- _ =>
        eapply (bounded_lifting_exists height _ body);
        [intros; eapply GoalIH; eassumption|exact W|exact M|exact SC|exact U|exact Ex]
      end.
    + pose proof (bounded_uniform_forall_observation _ _ _ _ _ _ _ U) as Obs.
      simpl in Obs. specialize (Obs height eq_refl).
      inversion Ex; subst.
      match goal with
      | Step : step (Leaf d env level (GForall ?body) s) _ _ |- _ =>
        destruct (step_unique _ _ _ _ _ Step
          (Step_forall _ d env level body s)) as [L K]; subst
      end.
      match goal with
      | W0 : leaf_wf d env level (GForall ?body) s |- _ =>
        destruct (GoalIH _ d
          (extend_environment (EVar (next_id s, S level)) env) (S level)
          body {| store := store s; next_id := S (next_id s) |} rho rest
          ltac:(now apply forall_leaf_wf) M SC) as [out [In Rep]]
      end.
      * simpl. eapply (proj1 bounded_uniform_pointwise_mutual); [exact Obs| |].
        -- split; intros c I; exists c; split; [exact I| |exact I|];
             destruct c as [C selected_clause e]; constructor; reflexivity.
        -- intros [x|]; reflexivity.
      * exact H1.
      * exists out; split; [now constructor|].
        eapply (represents_below_same_trans (next_id s) (S (next_id s)));
          [lia|unfold same_below; reflexivity|exact Rep].
    + pose proof (bounded_uniform_implies_observation _ _ _ _ _ _ _ U) as Obs.
      simpl in Obs. specialize (Obs height eq_refl).
      inversion Ex; subst.
      match goal with
      | Step : step (Leaf d env level (GImplies ?selected_clause ?body) s) _ _ |- _ =>
        destruct (step_unique _ _ _ _ _ Step
          (Step_implies _ d env level selected_clause body s)) as [L K]; subst
      end.
      match goal with
      | W0 : leaf_wf d env level (GImplies ?selected_clause ?body) s |- _ =>
        destruct (GoalIH _
          ({| closure_binders := _; closure_clause := selected_clause;
              closure_env := env |} :: d) env level body s rho rest
          ltac:(now apply implies_leaf_wf) M SC Obs H1) as [out [In Rep]];
        exists out; split; [now constructor|exact Rep]
      end.
  - intros B d env level c p target s rho tr W M SC U Ex.
    destruct c as [q head|body q head|body|a b].
    + eapply lifting_back_fact; try eassumption.
      eapply (proj2 bounded_uniform_forget); exact U.
    + pose proof (bounded_uniform_back_rule_observation _ _ _ _ _ _ _ _ _ U)
        as Obs.
      simpl in Obs. destruct (Obs height eq_refl) as [P [Eq Body]].
      subst p. rewrite apply_bound_env_solution_term in Eq.
      match goal with
      | W0 : backchain_wf d env level (DImplies ?body ?pred ?head) target s |- _ =>
        destruct (bounded_backchain_rule_unifier height _ d env level body pred
          head target s rho W M SC Eq Body)
          as [mid [residual [Unify [WB [MQ [SQ [UQ Preserve]]]]]]];
        assert (Step : step (Backchain d env level (DImplies body pred head)
          pred target s) Tick (Running (Leaf d env level body mid))) by
          (eapply Step_back_implies_success; [reflexivity|exact Unify]);
        inversion Ex; subst;
        match goal with
        | Other : step (Backchain d env level (DImplies body pred head)
            pred target s) _ _ |- _ =>
          destruct (step_unique _ _ _ _ _ Step Other) as [L K]; subst
        end;
        destruct (GoalIH _ d env level body mid residual rest WB MQ SQ UQ H1)
          as [out [In Rep]];
        exists out; split; [now constructor|now apply Preserve]
      end.
    + match goal with
      | W0 : backchain_wf d env level (DForall ?body) target s |- _ =>
        eapply (bounded_lifting_back_forall height _ body);
        [intros; eapply BackIH; eassumption|exact W|exact M|exact SC|exact U|exact Ex]
      end.
    + match goal with
      | W0 : backchain_wf d env level (DAnd ?x ?y) target s |- _ =>
        assert (WA : backchain_wf d env level x target s) by
          (unfold backchain_wf in *; simpl in *; tauto);
        assert (WB : backchain_wf d env level y target s) by
          (unfold backchain_wf in *; simpl in *; tauto);
        destruct (structural_execution_exists
          (Backchain d env level x p target s) (next_id s)
          ltac:(simpl; auto)) as [lt L];
        destruct (structural_execution_exists
          (Backchain d env level y p target s) (next_id s)
          ltac:(simpl; auto)) as [rt R];
        pose proof (bounded_uniform_back_and_observation _ _ _ _ _ _ _ _ _ U)
          as Obs;
        simpl in Obs; destruct (Obs height eq_refl) as [A|B0];
        [ destruct (BackIH _ d env level x p target s rho lt WA M SC A L)
            as [out [In Rep]];
          exists out; split; [|exact Rep];
          eapply backchain_and_fair; [exact L|exact R|exact Ex|left; exact In]
        | destruct (BackIH _ d env level y p target s rho rt WB M SC B0 R)
            as [out [In Rep]];
          exists out; split; [|exact Rep];
          eapply backchain_and_fair; [exact L|exact R|exact Ex|right; exact In] ]
      end.
Qed.

(** Теорема о поднятии прямого вывода. Корректность начального листа,
    допустимость решения и модель входного хранилища остаются явными
    посылками. Равномерный вывод преобразованной секвенции на входной
    границе даёт представляющий ответ в заданном исполнении; числовая
    оценка высоты нужна только для применения взаимной теоремы. *)
Theorem uniform_search_lifting : forall B d (env : environment B) level
    (g : goal B) s rho tr,
    leaf_wf d env level g s -> store_model rho (store s) ->
    scoped_instance rho ->
    uniform (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho g) ->
    executes (Running (Leaf d env level g s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d env level g s rho tr W M SC U Ex.
  destruct (proj1 uniform_has_bounded_height _ _ _ _ _ _ U) as [height Der].
  eapply (proj1 (bounded_uniform_search_lifting_mutual height)); eassumption.
Qed.
