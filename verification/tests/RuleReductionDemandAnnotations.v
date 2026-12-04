From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformTransport.

(** * Аннотированные обращения к программным формулам

    Контекст хранит независимый логический флаг каждого вхождения замыкания.
    В частности, можно пометить только фактическую производную в голове
    контекста, даже если среди остальных замыканий есть такие же.
    Импликация добавляет непомеченное вхождение; обратные цепочки и вложенные
    цели проходят по одному и тому же аннотированному контексту.

    В этой боковой ветви изучается уже данный чистый вывод. Счётчик
    указывает, сколько раз в нём выбраны помеченные вхождения.
    Он не является рангом помеченного Rule-вывода: ни уменьшение счётчика при
    построении другой производной, ни извлечение Rule-сертификата здесь не
    утверждаются. Разметка существует для уже данного чистого вывода, но не
    доказывает существования самого вывода или операционного свидетельства.
    Условная глобальная ранговая полнота использует отдельный контракт. *)

(** Список замыканий с независимыми метками их вхождений. *)
Definition demand_context := list (bool * closure).

(** Неаннотированный контекст: стирание сохраняет порядок и кратность. *)
Definition demand_erase (ctx : demand_context) : context := map snd ctx.

(** Стоимость одного выбранного вхождения. *)
Definition demand_cost (marked : bool) : nat := if marked then 1 else 0.

(** Равномерный вывод с числом обращений к помеченным вхождениям и
    сфокусированный обратный вывод с тем же счётчиком. *)
Inductive demand_uniform : nat -> nat -> demand_context -> forall B,
    environment B -> goal B -> nat -> Prop :=
| DU_true : forall n l ctx B (e : environment B),
    demand_uniform n l ctx B e GTrue 0
| DU_eq : forall n l ctx B (e : environment B) a b,
    apply_bound_env e a = apply_bound_env e b ->
    demand_uniform n l ctx B e (GEq a b) 0
| DU_and : forall n l ctx B (e : environment B) a b da db,
    demand_uniform n l ctx B e a da ->
    demand_uniform n l ctx B e b db ->
    demand_uniform n l ctx B e (GAnd a b) (da + db)
| DU_or_l : forall n l ctx B (e : environment B) a b da,
    demand_uniform n l ctx B e a da ->
    demand_uniform n l ctx B e (GOr a b) da
| DU_or_r : forall n l ctx B (e : environment B) a b db,
    demand_uniform n l ctx B e b db ->
    demand_uniform n l ctx B e (GOr a b) db
| DU_exists : forall n l ctx B (e : environment B) g t count,
    runtime_term_wf n l t ->
    demand_uniform n l ctx (option B) (extend_environment t e) g count ->
    demand_uniform n l ctx B e (GExists g) count
| DU_forall : forall n l ctx B (e : environment B) g count,
    context_wf n l (demand_erase ctx) -> environment_wf n l e ->
    goal_wf n l (GForall g) ->
    demand_uniform (S n) (S l) ctx (option B)
      (extend_environment (EVar (n, S l)) e) g count ->
    demand_uniform n l ctx B e (GForall g) count
| DU_implies : forall n l ctx B (e : environment B) c g count,
    demand_uniform n l
      ((false, {| closure_binders := B; closure_clause := c;
                  closure_env := e |}) :: ctx) B e g count ->
    demand_uniform n l ctx B e (GImplies c g) count
| DU_atom : forall n l ctx B (e : environment B) p t mark c count,
    In (mark, c) ctx ->
    demand_back n l ctx (closure_binders c) (closure_env c)
      (closure_clause c) p (apply_bound_env e t) count ->
    demand_uniform n l ctx B e (GAtom p t) (demand_cost mark + count)
with demand_back : nat -> nat -> demand_context -> forall B,
    environment B -> clause B -> nat -> runtime_term -> nat -> Prop :=
| DB_fact : forall n l ctx B (e : environment B) p h t,
    apply_bound_env e h = t ->
    demand_back n l ctx B e (DAtom p h) p t 0
| DB_rule : forall n l ctx B (e : environment B) g p h t count,
    apply_bound_env e h = t ->
    demand_uniform n l ctx B e g count ->
    demand_back n l ctx B e (DImplies g p h) p t count
| DB_and_l : forall n l ctx B (e : environment B) a b p t count,
    demand_back n l ctx B e a p t count ->
    demand_back n l ctx B e (DAnd a b) p t count
| DB_and_r : forall n l ctx B (e : environment B) a b p t count,
    demand_back n l ctx B e b p t count ->
    demand_back n l ctx B e (DAnd a b) p t count
| DB_forall : forall n l ctx B (e : environment B) c p t witness count,
    runtime_term_wf n l witness ->
    demand_back n l ctx (option B) (extend_environment witness e) c p t count ->
    demand_back n l ctx B e (DForall c) p t count.

(** Схемы взаимной индукции по аннотированным выводам. *)
Scheme demand_uniform_induction := Induction for demand_uniform Sort Prop
with demand_back_induction := Induction for demand_back Sort Prop.
(** Объединённая схема одновременно обрабатывает цели и обратные цепочки. *)
Combined Scheme demand_mutind from demand_uniform_induction, demand_back_induction.

(** Стирание аннотации даёт чистый вывод: взаимная индукция сохраняет все
    правила, а принадлежность выбранной пары переносится через отображение
    второй проекции. *)
Theorem demand_erasure_mutual :
  (forall n l ctx B e g count, demand_uniform n l ctx B e g count ->
    uniform n l (demand_erase ctx) B e g) /\
  (forall n l ctx B e d p t count, demand_back n l ctx B e d p t count ->
    uniform_back n l (demand_erase ctx) B e d p t).
Proof.
  apply demand_mutind; intros; eauto using uniform, uniform_back.
  - eapply U_atom with (c := c).
    + unfold demand_erase. apply in_map_iff.
      exists (mark, c). split; [reflexivity|exact i].
    + exact H.
Qed.

(** Каждому выбранному чистому вхождению соответствует конкретная метка:
    решения равенства замыканий или классической логики не требуется. *)
Lemma demand_member_lift : forall ctx c,
  In c (demand_erase ctx) -> exists mark, In (mark, c) ctx.
Proof.
  intros ctx c InC. unfold demand_erase in InC.
  apply in_map_iff in InC. destruct InC as [[mark d] [Eq InC]].
  simpl in Eq. subst d. now exists mark.
Qed.

(** Для любого чистого вывода и любой разметки его контекста конструктивно
    существует конечный счётчик обращений. Счётчик относится к выбранному
    выводу, а не минимизируется среди всех выводов. В атомарном случае
    принадлежность стёртому контексту поднимается к одной из имеющихся меток;
    конъюнкция складывает полученные счётчики. *)
Theorem demand_annotation_mutual :
  (forall n l ctx B e g, uniform n l ctx B e g ->
    forall tagged, demand_erase tagged = ctx ->
      exists count, demand_uniform n l tagged B e g count) /\
  (forall n l ctx B e d p t, uniform_back n l ctx B e d p t ->
    forall tagged, demand_erase tagged = ctx ->
      exists count, demand_back n l tagged B e d p t count).
Proof.
  apply lifting_uniform_mutind; intros.
  - exists 0. constructor.
  - exists 0. constructor. assumption.
  - destruct (H tagged H1) as [da Da].
    destruct (H0 tagged H1) as [db Db].
    exists (da + db). constructor; assumption.
  - destruct (H tagged H0) as [count D].
    exists count. now apply DU_or_l.
  - destruct (H tagged H0) as [count D].
    exists count. now apply DU_or_r.
  - destruct (H tagged H0) as [count D].
    exists count. eapply DU_exists; eauto.
  - destruct (H tagged H0) as [count D].
    exists count. eapply DU_forall; eauto. now rewrite H0.
  - destruct (H ((false, {| closure_binders := B; closure_clause := c;
       closure_env := e |}) :: tagged)) as [count D].
    + simpl. now rewrite H0.
    + exists count. now apply DU_implies.
  - destruct (demand_member_lift tagged c) as [mark Member].
    { now rewrite H0. }
    destruct (H tagged H0) as [count D].
    exists (demand_cost mark + count).
    eapply DU_atom; eauto.
  - exists 0. constructor. assumption.
  - destruct (H tagged H0) as [count D].
    exists count. eapply DB_rule; eauto.
  - destruct (H tagged H0) as [count D].
    exists count. now apply DB_and_l.
  - destruct (H tagged H0) as [count D].
    exists count. now apply DB_and_r.
  - destruct (H tagged H0) as [count D].
    exists count. eapply DB_forall; eauto.
Qed.

(** Контекст без помеченных вхождений. *)
Definition demand_unmarked (ctx : demand_context) : context :=
  map snd (filter (fun item => negb (fst item)) ctx).

(** Удаление помеченных вхождений сохраняет корректность контекста. *)
Lemma demand_unmarked_wf : forall n l ctx,
  context_wf n l (demand_erase ctx) ->
  context_wf n l (demand_unmarked ctx).
Proof.
  intros n l ctx W. unfold context_wf, demand_unmarked.
  apply Forall_forall. intros c Member.
  apply in_map_iff in Member. destruct Member as [[mark d] [Eq Member]].
  simpl in Eq. subst d. apply filter_In in Member as [Member _].
  apply Forall_forall with (x := c) in W; [exact W|].
  unfold demand_erase. apply in_map_iff.
  exists (mark, c). now split.
Qed.

(** Если число обращений равно нулю, все помеченные вхождения можно
    удалить из контекста, не перестраивая ни одного выбранного шага.
    Утверждение одновременно распространяется на обратные цепочки. В
    атомарном случае нулевая сумма исключает выбор истинной метки, а
    корректность контекста для всеобщей цели наследуется фильтрацией. *)
Theorem demand_zero_elimination_mutual :
  (forall n l ctx B e g count, demand_uniform n l ctx B e g count ->
    count = 0 -> uniform n l (demand_unmarked ctx) B e g) /\
  (forall n l ctx B e d p t count, demand_back n l ctx B e d p t count ->
    count = 0 -> uniform_back n l (demand_unmarked ctx) B e d p t).
Proof.
  apply demand_mutind; intros; eauto using uniform, uniform_back.
  - apply U_and; [apply H; lia|apply H0; lia].
  - eapply U_forall; eauto using demand_unmarked_wf.
  - destruct mark; simpl in H0; [lia|].
    eapply U_atom with (c := c).
    + unfold demand_unmarked. apply in_map_iff.
      exists (false, c). split; [reflexivity|].
      apply filter_In. split; [exact i|reflexivity].
    + apply H. lia.
Qed.

(** Частный случай: помечено только первое вхождение — например,
    производная, лексически добавленная к контексту продолжения. *)
Corollary derived_context_has_demand :
  forall n l derived base B (env : environment B) g,
  uniform n l (derived :: base) B env g ->
  exists count, demand_uniform n l
    ((true, derived) :: map (fun c => (false, c)) base) B env g count.
Proof.
  intros n l derived base B env g U.
  eapply (proj1 demand_annotation_mutual); [exact U|].
  unfold demand_erase. simpl. f_equal.
  rewrite map_map. apply map_id.
Qed.

(** Если помеченное первое вхождение не использовалось, продолжение уже
    выводимо из исходного контекста без производной. *)
Corollary derived_zero_demand_elimination :
  forall n l derived base B (env : environment B) g,
  demand_uniform n l
    ((true, derived) :: map (fun c => (false, c)) base) B env g 0 ->
  uniform n l base B env g.
Proof.
  intros n l derived base B env g D.
  pose proof (proj1 demand_zero_elimination_mutual _ _ _ _ _ _ _ D eq_refl)
    as U.
  assert (Erase : demand_unmarked
    ((true, derived) :: map (fun c => (false, c)) base) = base).
  { unfold demand_unmarked. simpl.
    clear D U.
    induction base as [|c base IH]; simpl; [reflexivity|].
    now rewrite IH. }
  now rewrite Erase in U.
Qed.

(** Закрытый помеченный факт для проверки кратных обращений. *)
Definition demand_example_fact : closure :=
  {| closure_binders := Empty_set; closure_clause := DAtom 0 (Cst 0);
     closure_env := closed_environment |}.

(** Полное бинарное дерево одинаковых атомарных потребностей. *)
Fixpoint demand_example_goal (depth : nat) : goal Empty_set :=
  match depth with
  | 0 => GAtom 0 (Cst 0)
  | S depth' =>
      GAnd (demand_example_goal depth') (demand_example_goal depth')
  end.

(** Число листьев такого дерева; при каждом увеличении глубины оно
    удваивается, как и число обращений в следующем выводе. *)
Fixpoint demand_example_count (depth : nat) : nat :=
  match depth with
  | 0 => 1
  | S depth' => demand_example_count depth' + demand_example_count depth'
  end.

(** Все обращения действительно отмечаются, включая повторы одного и того
    же вхождения в различных подвыводах конъюнкции. *)
Lemma demand_example_annotated : forall depth,
  demand_uniform 0 0 [(true, demand_example_fact)] Empty_set
    closed_environment (demand_example_goal depth) (demand_example_count depth).
Proof.
  induction depth as [|depth IH]; simpl.
  - change (demand_uniform 0 0 [(true, demand_example_fact)] Empty_set
      closed_environment (GAtom 0 (Cst 0)) (demand_cost true + 0)).
    eapply DU_atom with (mark := true) (c := demand_example_fact).
    + now left.
    + unfold demand_example_fact; simpl. constructor. reflexivity.
  - now apply DU_and.
Qed.

(** Число обращений в этих конечных выводах не ограничено одной константой.
    Сам по себе счётчик потому не является доказательством уменьшения при
    замене закона производной. *)
Lemma demand_example_unbounded : forall depth,
  S depth <= demand_example_count depth.
Proof.
  induction depth as [|depth IH]; simpl; lia.
Qed.
