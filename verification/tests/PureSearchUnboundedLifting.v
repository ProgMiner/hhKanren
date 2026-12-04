From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination
  Pure.PureFormulas Pure.Search.PureSearchInvariants Pure.Search.PureSearchSoundness
  Pure.Search.PureSearchProgress Pure.Search.PureSearchFairness Pure.Uniform.PureUniform.

Require Import Pure.Search.PureSearchLifting.

(** * Прежний lifting без индукции по высоте вывода *)

(** Свойство lifting квантифицирует по контексту, окружению, состоянию,
    допустимой модели хранилища [rho] и исполнению. При корректном листе и
    равномерном выводе преобразованной секвенции оно требует конечного
    вхождения представляющего ответа в каждом таком исполнении. *)
Definition lifting_property {B} (g : goal B) : Prop :=
  forall d (env : environment B) level s rho tr,
    leaf_wf d env level g s -> store_model rho (store s) ->
    scoped_instance rho ->
    uniform (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho g) ->
    executes (Running (Leaf d env level g s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.

(** Равномерный вывод преобразованного равенства даёт представляющий ответ
    как частный случай lifting произвольной цели. *)
Theorem uniform_equality_search_complete : forall B d (env : environment B)
    level a b s rho tr,
    leaf_wf d env level (GEq a b) s ->
    store_model rho (store s) -> scoped_instance rho ->
    uniform (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho (GEq a b)) ->
    executes (Running (Leaf d env level (GEq a b) s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d env level a b s rho tr W M SC U Ex.
  exact (uniform_search_lifting B d env level (GEq a b) s rho tr
    W M SC U Ex).
Qed.

(** Полнота дизъюнкции следует из полноты обеих ветвей и справедливости
    чередования, даже при бесконечном исполнении другой ветви. *)
Lemma lifting_or : forall B (a b : goal B),
    lifting_property a -> lifting_property b -> lifting_property (GOr a b).
Proof.
  intros B a b IA IB d env level s rho tr W M SC U Ex.
  assert (WA : leaf_wf d env level a s).
  { unfold leaf_wf in *; simpl in *; tauto. }
  assert (WB : leaf_wf d env level b s).
  { unfold leaf_wf in *; simpl in *; tauto. }
  destruct (structural_execution_exists _ _
    (@leaf_structural_initial B d env level a s WA))
    as [lt L].
  destruct (structural_execution_exists _ _
    (@leaf_structural_initial B d env level b s WB))
    as [rt R].
  pose proof (uniform_or_observation _ _ _ _ _ _ U) as O.
  simpl in O. destruct O as [A|B0].
  - destruct (IA d env level s rho lt WA M SC A L) as [out [In Rep]].
    exists out; split; [|exact Rep].
    eapply disjunction_fair; [exact L|exact R|exact Ex|left; exact In].
  - destruct (IB d env level s rho rt WB M SC B0 R) as [out [In Rep]].
    exists out; split; [|exact Rep].
    eapply disjunction_fair; [exact L|exact R|exact Ex|right; exact In].
Qed.

(** Добавление гипотезы согласуется с преобразованием контекста; после
    единственного служебного шага применяется полнота тела. *)
Lemma lifting_implies : forall B (c : clause B) (a : goal B),
    lifting_property a -> lifting_property (GImplies c a).
Proof.
  intros B c a IH d env level s rho tr W M SC U Ex.
  pose proof (uniform_implies_observation _ _ _ _ _ _ U) as Body.
  simpl in Body.
  inversion Ex; subst.
  match goal with
  | H : step (Leaf d env level (GImplies c a) s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H (Step_implies B d env level c a s))
        as [E C]; subst
  end.
  destruct (IH
    ({| closure_binders := B; closure_clause := c; closure_env := env |} :: d)
    env level s rho rest) as [out [In Rep]].
  - now apply implies_leaf_wf.
  - exact M.
  - exact SC.
  - exact Body.
  - exact H1.
  - exists out; split; [now constructor|exact Rep].
Qed.

(** Обязательство переноса для конъюнкции: после ответа левой ветви находится
    модель выходного хранилища, для которой разрешима правая ветвь и чьё
    остаточное представление сохраняет исходное решение на старой границе.
    Оно не предполагает ограниченности идентификаторов в образах решения. *)
Definition conjunction_transport {B} (a b : goal B) : Prop :=
  forall d (env : environment B) level s rho lt mid,
    leaf_wf d env level (GAnd a b) s ->
    store_model rho (store s) -> scoped_instance rho ->
    uniform (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho b) ->
    executes (Running (Leaf d env level a s)) lt ->
    in_stream (Answer mid) lt -> represents_below (next_id s) rho mid ->
    exists q, leaf_wf d env level b mid /\
      store_model q (store mid) /\ scoped_instance q /\
      uniform (next_id mid) level (solution_context q d) B
        (solution_environment q env) (solution_goal q b) /\
      forall out, represents_below (next_id mid) q out ->
        represents_below (next_id s) rho out.

(** Вся часть переноса конъюнкции, не связанная с увеличением границы вывода:
    остаточная модель совпадает с исходным решением ниже старой границы,
    сохранённый лист корректен, а дальнейшая факторизация транзитивна. *)
Lemma conjunction_transport_before_shift : forall B (a b : goal B)
    d (env : environment B) level s rho lt mid,
    leaf_wf d env level (GAnd a b) s ->
    uniform (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho b) ->
    executes (Running (Leaf d env level a s)) lt ->
    in_stream (Answer mid) lt -> represents_below (next_id s) rho mid ->
    exists q, leaf_wf d env level b mid /\
      store_model q (store mid) /\ scoped_instance q /\
      uniform (next_id s) level (solution_context q d) B
        (solution_environment q env) (solution_goal q b) /\
      forall out, represents_below (next_id mid) q out ->
        represents_below (next_id s) rho out.
Proof.
  intros B a b d env level s rho lt mid W U Ex In Rep.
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
    + eapply solution_uniform_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** Полный конструктивный перенос конъюнкции: после получения остаточной
    модели увеличиваем границу уже доказанной секвенции без ограничений на
    идентификаторы в образах решения. *)
Lemma conjunction_transport_complete : forall B (a b : goal B),
    conjunction_transport a b.
Proof.
  intros B a b d env level s rho lt mid W M SC U Ex In Rep.
  assert (WA : leaf_wf d env level a s).
  { unfold leaf_wf in *; simpl in *; tauto. }
  destruct (lifting_answer_state B d env level a s lt mid WA Ex In)
    as [_ Bound].
  destruct (conjunction_transport_before_shift B a b d env level s rho lt mid
    W U Ex In Rep) as [q [WB [MQ [SQ [UQ Preserve]]]]].
  exists q. split; [exact WB|]. split; [exact MQ|]. split; [exact SQ|].
  split; [|exact Preserve].
  eapply (proj1 lifting_uniform_bound_mutual); eauto.
Qed.

(** Успешное сопоставление головы правила даёт допустимую остаточную модель
    для запуска его тела. Перенос вывода тела использует совпадение на старой
    границе и увеличение границы; ограничения на образы решения не нужны. *)
Lemma backchain_rule_unifier : forall B d (env : environment B) level
    body p head target s rho,
    backchain_wf d env level (DImplies body p head) target s ->
    store_model rho (store s) -> scoped_instance rho ->
    subst_logical rho (apply_bound_env env head) = subst_logical rho target ->
    uniform (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho body) ->
    exists mid q,
      unify [(apply_bound_env env head, target)] s (Some mid) /\
      leaf_wf d env level body mid /\ store_model q (store mid) /\
      scoped_instance q /\
      uniform (next_id mid) level (solution_context q d) B
        (solution_environment q env) (solution_goal q body) /\
      forall out, represents_below (next_id mid) q out ->
        represents_below (next_id s) rho out.
Proof.
  intros B d env level body p head target s rho W M SC Eq U.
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
    + eapply (proj1 lifting_uniform_bound_mutual); [|exact Bound].
      eapply solution_uniform_same_below; eauto.
    + intros out R. eapply represents_below_same_trans; eauto.
Qed.

(** Полнота правила следует из полноты его тела после сопоставления головы;
    первый шаг исполнения однозначно выбирает найденный унификатор. *)
Lemma backchain_rule_complete : forall B d (env : environment B) level
    body p head target s rho tr,
    lifting_property body ->
    backchain_wf d env level (DImplies body p head) target s ->
    store_model rho (store s) -> scoped_instance rho ->
    subst_logical rho (apply_bound_env env head) = subst_logical rho target ->
    uniform (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho body) ->
    executes (Running (Backchain d env level (DImplies body p head) p target s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d env level body p head target s rho tr IH W M SC Eq U Ex.
  destruct (backchain_rule_unifier B d env level body p head target s rho
    W M SC Eq U) as [mid [q [Unify [WB [MQ [SQ [UQ Preserve]]]]]]].
  assert (Step : step (Backchain d env level (DImplies body p head) p target s)
      Tick (Running (Leaf d env level body mid))).
  { eapply Step_back_implies_success; [reflexivity|exact Unify]. }
  inversion Ex; subst.
  match goal with
  | H : step (Backchain d env level (DImplies body p head) p target s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ Step H) as [L C]; subst
  end.
  destruct (IH d env level mid q rest WB MQ SQ UQ H1) as [out [In Rep]].
  exists out; split; [now constructor|now apply Preserve].
Qed.

(** Обратная половина полноты: при [backchain_wf], [store_model] и
    [scoped_instance] конечный равномерный обратный вывод преобразованной
    программной формулы даёт представляющий ответ любого заданного исполнения
    обратного поиска, на границе исходного счётчика. *)
Theorem uniform_back_search_lifting : forall B d (env : environment B) level
    (c : clause B) p target s rho tr,
    backchain_wf d env level c target s -> store_model rho (store s) ->
    scoped_instance rho ->
    uniform_back (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_clause rho c) p
      (subst_logical rho target) ->
    executes (Running (Backchain d env level c p target s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d env level c p target s rho tr W M SC U Ex.
  destruct (proj2 uniform_has_bounded_height _ _ _ _ _ _ _ _ U) as [height Der].
  eapply (proj2 (bounded_uniform_search_lifting_mutual height)); eassumption.
Qed.

Print Assumptions uniform_back_search_lifting.

(** Вывод программной конъюнкции выбирает один из компонентов; зависимый
    разбор сохраняет окружение без аксиомы единственности доказательств. *)
Lemma uniform_back_and_observation : forall n level d B (env : environment B)
    (c : clause B) p t, uniform_back n level d B env c p t ->
    match c in clause C return environment C -> Prop with
    | DAnd a b => fun e => uniform_back n level d _ e a p t \/
        uniform_back n level d _ e b p t
    | _ => fun _ => True
    end env.
Proof. intros n level d B env c p t H; destruct H; simpl; auto. Qed.

(** Полнота программной конъюнкции складывается из полноты её компонентов
    и справедливости обратного поиска по обеим ветвям. *)
Lemma lifting_back_and : forall B (a b : clause B),
    lifting_back_property a -> lifting_back_property b ->
    lifting_back_property (DAnd a b).
Proof.
  intros B a b IA IB d env level p target s rho tr W M SC U Ex.
  assert (WA : backchain_wf d env level a target s).
  { unfold backchain_wf in *; simpl in *; tauto. }
  assert (WB : backchain_wf d env level b target s).
  { unfold backchain_wf in *; simpl in *; tauto. }
  destruct (structural_execution_exists (Backchain d env level a p target s)
    (next_id s) ltac:(simpl; auto)) as [lt L].
  destruct (structural_execution_exists (Backchain d env level b p target s)
    (next_id s) ltac:(simpl; auto)) as [rt R].
  pose proof (uniform_back_and_observation _ _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct Obs as [A|B0].
  - destruct (IA d env level p target s rho lt WA M SC A L) as [out [In Rep]].
    exists out; split; [|exact Rep].
    eapply backchain_and_fair; [exact L|exact R|exact Ex|left; exact In].
  - destruct (IB d env level p target s rho rt WB M SC B0 R) as [out [In Rep]].
    exists out; split; [|exact Rep].
    eapply backchain_and_fair; [exact L|exact R|exact Ex|right; exact In].
Qed.

(** Специализация всеобщей программной формулы содержит допустимый свидетель
    и обратный вывод тела с расширенным окружением. *)
Lemma uniform_back_forall_observation : forall n level d B
    (env : environment B) (c : clause B) p t,
    uniform_back n level d B env c p t ->
    match c in clause C return environment C -> Prop with
    | DForall body => fun e => exists w, runtime_term_wf n level w /\
        uniform_back n level d _ (extend_environment w e) body p t
    | _ => fun _ => True
    end env.
Proof. intros n level d B env c p t H; destruct H; simpl; eauto. Qed.

(** Свежая логическая переменная специализирует всеобщую программную формулу,
    как свидетель обратного вывода. Цель и старый контекст ограничены только
    до применения решения; перенос на новую границу не ограничивает его образы. *)
Lemma lifting_back_forall : forall B (body : clause (option B)),
    lifting_back_property body -> lifting_back_property (DForall body).
Proof.
  intros B body IH d env level p target s rho tr W M SC U Ex.
  pose proof (uniform_back_forall_observation _ _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct Obs as [w [Witness Der]].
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
  assert (BQ : uniform_back (next_id s) level (solution_context q d) (option B)
      (solution_environment q (extend_environment
        (fst (fresh level s)) env)) (solution_clause q body) p
      (subst_logical q target)).
  { rewrite <- (proj2 solution_formulas_same_below _ body (next_id s) level
      rho q CW Same).
    rewrite <- (subst_logical_same_below _ _ _ _ (proj1 TW) Same).
    eapply (proj2 lifting_uniform_pointwise_mutual); [exact Der| |].
    - eapply solution_context_same_below; eauto.
    - intros [x|]; simpl.
      + eapply subst_logical_same_below; [exact (proj1 (EW x))|exact Same].
      + symmetry. exact QW. }
  assert (WForall : backchain_wf d env level (DForall body) target s).
  { unfold backchain_wf; simpl; auto. }
  clear QW. inversion Ex; subst.
  match goal with
  | H : step (Backchain d env level (DForall body) p target s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H
        (Step_back_forall B d env level body p target s)) as [L C]; subst
  end.
  destruct (IH d (extend_environment (fst (fresh level s)) env) level p target
    (snd (fresh level s)) q rest) as [out [In Rep]].
  - now apply back_forall_wf.
  - exact QM.
  - exact QS.
  - simpl. eapply (proj2 lifting_uniform_bound_mutual); [exact BQ|lia].
  - exact H1.
  - exists out; split; [now constructor|].
    eapply (represents_below_same_trans (next_id s) (S (next_id s)));
      [lia|exact Same|exact Rep].
Qed.

(** Для правила обратный вывод дополнительно содержит равномерный вывод тела. *)
Lemma uniform_back_rule_observation : forall n level d B
    (env : environment B) (c : clause B) p t,
    uniform_back n level d B env c p t ->
    match c in clause C return environment C -> Prop with
    | DImplies body q head => fun e => q = p /\ apply_bound_env e head = t /\
        uniform n level d _ e body
    | _ => fun _ => True
    end env.
Proof. intros n level d B env c p t H; destruct H; simpl; auto. Qed.

(** Для конкретного обратного вывода факта достаточно поточечного
    соответствия его окружения решённому исходному окружению. Его граница
    и контекст могут отличаться от границы и контекста поиска. *)
Lemma lifting_back_fact_derivation : forall B p (head : term B)
    d (env : environment B) level target s rho tr n solved_d
    (solved_env : environment B),
    (forall x, solved_env x = solution_environment rho env x) ->
    backchain_wf d env level (DAtom p head) target s ->
    store_model rho (store s) -> scoped_instance rho ->
    uniform_back n level solved_d B solved_env
      (DAtom p (solution_term rho head)) p (subst_logical rho target) ->
    executes (Running (Backchain d env level (DAtom p head) p target s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B p head d env level target s rho tr n solved_d solved_env
    Env W M SC U Ex.
  pose proof (uniform_back_fact_observation _ _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct Obs as [_ Eq].
  rewrite (apply_bound_env_pointwise _ _ _ _ Env) in Eq.
  rewrite apply_bound_env_solution_term in Eq.
  eapply backchain_fact_complete; eassumption.
Qed.

(** Правило обладает свойством lifting, если им обладает его тело: обе
    предпосылки для переноса извлекаются из обратного равномерного вывода. *)
Lemma lifting_back_rule : forall B (body : goal B) p head,
    lifting_property body -> lifting_back_property (DImplies body p head).
Proof.
  intros B body p head IH d env level target_p target s rho tr W M SC U Ex.
  pose proof (uniform_back_rule_observation _ _ _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct Obs as [P [Eq Der]]. subst target_p.
  rewrite apply_bound_env_solution_term in Eq.
  eapply backchain_rule_complete; eassumption.
Qed.

(** Атомарный равномерный вывод выбирает одно конкретное замыкание контекста
    и содержит обратный вывод его программной формулы. *)
Lemma uniform_atom_observation : forall n level d B (env : environment B)
    (g : goal B), uniform n level d B env g ->
    match g in goal C return environment C -> Prop with
    | GAtom p t => fun e => exists c, In c d /\
        uniform_back n level d (closure_binders c) (closure_env c)
          (closure_clause c) p (apply_bound_env e t)
    | _ => fun _ => True
    end env.
Proof. intros n level d B env g H; destruct H; simpl; eauto. Qed.

(** Атомарный узел конкретного вывода сводится только к выбранному дочернему
    обратному выводу, а не к свойству всех программных формул контекста. Исходный и
    решённый контексты и окружения сопоставляются поточечно; граница вывода
    может отличаться от счётчика исходного состояния. *)
Lemma lifting_atom_selected_derivation : forall B p (t : term B)
    d (env : environment B) level s rho tr n solved_d
    (solved_env : environment B),
    lifting_context_rel solved_d (solution_context rho d) ->
    (forall x, solved_env x = solution_environment rho env x) ->
    leaf_wf d env level (GAtom p t) s ->
    uniform n level solved_d B solved_env (GAtom p (solution_term rho t)) ->
    (forall source chosen,
      In source d -> lifting_closure_rel chosen (solution_closure rho source) ->
      uniform_back n level solved_d (closure_binders chosen) (closure_env chosen)
        (closure_clause chosen) p
        (apply_bound_env solved_env (solution_term rho t)) ->
      forall bt,
        executes (Running (Backchain d (closure_env source) level
          (closure_clause source) p (apply_bound_env env t) s)) bt ->
        exists out, in_stream (Answer out) bt /\
          represents_below (next_id s) rho out) ->
    executes (Running (Leaf d env level (GAtom p t) s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B p t d env level s rho tr n solved_d solved_env Rel Env W U IH Ex.
  pose proof (uniform_atom_observation _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct Obs as [c [In Der]].
  destruct (proj1 Rel c In) as [c' [In' R]].
  unfold solution_context in In'. apply in_map_iff in In'.
  destruct In' as [[C selected_clause e] [Eq In']]. subst c'.
  assert (BW : backchain_wf d e level selected_clause (apply_bound_env env t) s).
  { destruct W as [SW [DW [EW TW]]].
    pose proof DW as CW. apply Forall_forall with
      (x := {| closure_binders := C; closure_clause := selected_clause;
              closure_env := e |}) in CW; [|exact In'].
    destruct CW as [CE CP]. unfold backchain_wf. split; [exact SW|].
    split; [exact DW|]. split; [exact CE|]. split; [exact CP|].
    eapply instantiate_wf; eauto. }
  destruct (structural_execution_exists
    (Backchain d e level selected_clause p (apply_bound_env env t) s) (next_id s)
    ltac:(simpl; auto)) as [bt BT].
  destruct (IH {| closure_binders := C; closure_clause := selected_clause;
                  closure_env := e |} c In' R Der bt BT)
    as [out [Answer Rep]].
  inversion Ex; subst.
  match goal with
  | H0 : step (Leaf d env level (GAtom p t) s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H0
        (Step_atom B d env level p t (apply_bound_env env t) s eq_refl)) as [L K];
        subst
  end.
  exists out; split; [|exact Rep]. constructor.
  eapply select_member_fair with
    (c := {| closure_binders := C; closure_clause := selected_clause; closure_env := e |})
    (bt := bt); simpl; eauto using atom_select_wf.
Qed.

(** Атом обладает свойством lifting, если оно установлено для программных формул
    всех исходных замыканий контекста. Выбор преобразованного замыкания
    обращается через принадлежность отображённому списку; справедливость
    обеспечивает достижение найденного обратного вывода. *)
Lemma lifting_atom_from_context : forall B p (t : term B)
    d (env : environment B) level s rho tr,
    (forall c, In c d -> lifting_back_property (closure_clause c)) ->
    leaf_wf d env level (GAtom p t) s ->
    store_model rho (store s) -> scoped_instance rho ->
    uniform (next_id s) level (solution_context rho d) B
      (solution_environment rho env) (solution_goal rho (GAtom p t)) ->
    executes (Running (Leaf d env level (GAtom p t) s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B p t d env level s rho tr Back W M SC U Ex.
  pose proof (uniform_atom_observation _ _ _ _ _ _ U) as Obs.
  simpl in Obs. destruct Obs as [c [In Der]].
  unfold solution_context in In. apply in_map_iff in In.
  destruct In as [[C selected_clause e] [Eq In]]. subst c. simpl in Der.
  rewrite apply_bound_env_solution_term in Der.
  assert (BW : backchain_wf d e level selected_clause (apply_bound_env env t) s).
  { destruct W as [SW [DW [EW TW]]].
    pose proof DW as CW. apply Forall_forall with
      (x := {| closure_binders := C; closure_clause := selected_clause;
              closure_env := e |}) in CW; [|exact In].
    destruct CW as [CE CP]. unfold backchain_wf. split; [exact SW|].
    split; [exact DW|]. split; [exact CE|]. split; [exact CP|].
    eapply instantiate_wf; eauto. }
  destruct (structural_execution_exists
    (Backchain d e level selected_clause p (apply_bound_env env t) s) (next_id s)
    ltac:(simpl; auto)) as [bt BT].
  specialize (Back {| closure_binders := C; closure_clause := selected_clause;
    closure_env := e |} In). simpl in Back.
  destruct (Back d e level p (apply_bound_env env t) s rho bt BW M SC Der BT)
    as [out [Answer Rep]].
  inversion Ex; subst.
  match goal with
  | H : step (Leaf d env level (GAtom p t) s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H
        (Step_atom B d env level p t (apply_bound_env env t) s eq_refl)) as [L C0];
        subst
  end.
  exists out; split; [|exact Rep]. constructor.
  eapply select_member_fair with
    (c := {| closure_binders := C; closure_clause := selected_clause; closure_env := e |})
    (bt := bt); simpl; eauto using atom_select_wf.
Qed.

(** Справедливость произведения и индукционные предпосылки доказывают случай
    конъюнкции при указанном отдельном обязательстве переноса. *)
Lemma lifting_and : forall B (a b : goal B),
    conjunction_transport a b -> lifting_property a -> lifting_property b ->
    lifting_property (GAnd a b).
Proof.
  intros B a b Transport IA IB d env level s rho tr W M SC U Ex.
  assert (WA : leaf_wf d env level a s).
  { unfold leaf_wf in *; simpl in *; tauto. }
  destruct (structural_execution_exists _ _
    (@leaf_structural_initial B d env level a s WA)) as [lt L].
  pose proof (uniform_and_observation _ _ _ _ _ _ U) as Both.
  simpl in Both. destruct Both as [UA UB].
  destruct (IA d env level s rho lt WA M SC UA L) as [mid [In Rep]].
  destruct (Transport d env level s rho lt mid W M SC UB L In Rep)
    as [q [WB [Model [Scoped [UQ Preserve]]]]].
  destruct (structural_execution_exists _ _
    (@leaf_structural_initial B d env level b mid WB)) as [rt R].
  destruct (IB d env level mid q rt WB Model Scoped UQ R)
    as [out [InR RepR]].
  exists out; split.
  - eapply conjunction_fair; eassumption.
  - now apply Preserve.
Qed.
