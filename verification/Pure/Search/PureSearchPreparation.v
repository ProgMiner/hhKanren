From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination
  Pure.PureFormulas Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchFairness Pure.Uniform.PureUniform.
Require Export Pure.PureSolution Pure.Uniform.PureUniformObservations
  Pure.Uniform.PureUniformTransport.

(** * Подготовка lifting поиска

    Цель lifting — перейти от конечного равномерного вывода секвенции,
    преобразованной решением [rho], к ответу любого данного исполнения.
    Ответ должен удовлетворять [represents_below] на исходной границе;
    это условие факторизации не требует буквального равенства ответа [rho].
    Здесь выделены базовые случаи истины и равенства, а также перенос через
    дизъюнкцию и гипотетическую цель. *)

(** Истина немедленно выдаёт исходное состояние, представляющее решение. *)
Theorem true_search_complete : forall B d (env : environment B) level s rho tr,
    store_model rho (store s) -> scoped_instance rho ->
    executes (Running (Leaf d env level GTrue s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d env level s rho tr M SC Ex.
  inversion Ex; subst.
  match goal with
  | H : step (Leaf d env level GTrue s) ?l ?c |- _ =>
      destruct (step_unique _ _ _ _ _ H (Step_true B d env level s))
        as [L C]; subst
  end.
  exists s; split; [constructor|]. now apply model_represents_itself.
Qed.

(** Для одного уравнения существующее допустимое решение исключает отказ;
    завершимость унификации даёт успех, а её теорема общности — факторизацию. *)
Lemma equation_has_representing_unifier : forall a b s rho,
    state_wf s -> ids_below (next_id s) a -> ids_below (next_id s) b ->
    store_model rho (store s) -> scoped_instance rho ->
    instance rho a = instance rho b ->
    exists out, unify [(a, b)] s (Some out) /\
      represents_below (next_id s) rho out.
Proof.
  intros a b s rho [F [N S]] A B M SC E.
  assert (Bound : equations_below (next_id s) [(a, b)]).
  { constructor; [simpl; auto|constructor]. }
  assert (Model : equations_model rho [(a, b)]).
  { constructor; [exact E|constructor]. }
  destruct (unify_terminates [(a, b)] s F N Bound) as [[out|] U].
  - exists out; split; [exact U|].
    eapply unify_factorization; eauto.
  - exfalso. eapply (unify_none_excludes_scoped_solution _ _ _ U F Bound M SC).
    exact Model.
Qed.

(** Базовый случай полноты для равенства не зависит от общей теоремы lifting:
    найденный унификатор совпадает с первым шагом любого исполнения листа. *)
Theorem equality_search_complete : forall B d (env : environment B)
    level a b s rho tr,
    leaf_wf d env level (GEq a b) s ->
    store_model rho (store s) -> scoped_instance rho ->
    instance rho (instantiate env a) = instance rho (instantiate env b) ->
    executes (Running (Leaf d env level (GEq a b) s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d env level a b s rho tr W M SC E Ex.
  destruct W as [SW [D [Env [A B0]]]].
  destruct (instantiate_wf a env (next_id s) level (instantiate env a)
    A Env eq_refl) as [AB _].
  destruct (instantiate_wf b env (next_id s) level (instantiate env b)
    B0 Env eq_refl) as [BB _].
  destruct (equation_has_representing_unifier _ _ _ _ SW AB BB M SC E)
    as [out [U R]].
  assert (S : step (Leaf d env level (GEq a b) s) (Answer out) Stop).
  { eapply Step_eq_success; [reflexivity|reflexivity|exact U]. }
  inversion Ex; subst.
  match goal with
  | H : step (Leaf d env level (GEq a b) s) ?l ?c |- _ =>
      destruct (step_unique _ _ _ _ _ S H) as [L C]; subst
  end.
  exists out; split; [constructor|exact R].
Qed.

(** Равномерный вывод преобразованного равенства непосредственно даёт
    равенство образов исходных термов, необходимое для унификации. *)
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
  eapply equality_search_complete; try eassumption.
  pose proof (uniform_equality_observation _ _ _ _ _ _ U) as E.
  simpl in E. repeat rewrite instantiate_solution_term in E. exact E.
Qed.

(** Любое конечное наблюдение любой из двух ветвей дизъюнкции попадает
    в трассу исходного листа: после первого шага используется справедливое
    чередование, а не предположение о завершении другой ветви. *)
Theorem disjunction_fair : forall B d (env : environment B) level a b s
    left right out r,
    executes (Running (Leaf d env level a s)) left ->
    executes (Running (Leaf d env level b s)) right ->
    executes (Running (Leaf d env level (GOr a b) s)) out ->
    (in_stream r left \/ in_stream r right) -> in_stream r out.
Proof.
  intros B d env level a b s left right out r L R O In.
  inversion O; subst.
  match goal with
  | H : step (Leaf d env level (GOr a b) s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H (Step_or B d env level a b s))
        as [E C]; subst
  end.
  constructor. eapply (proj2 (sum_executes_in _ _ _ _ _ r L R H1)); exact In.
Qed.

(** Пустое начальное состояние имеет свежий счётчик и корректное хранилище. *)
Definition pure_initial_state : state := {| store := StoreImpl.empty; next_id := 0 |}.

(** Замкнутая цель образует корректный начальный лист поиска. *)
Lemma closed_initial_leaf_wf : forall g : goal Empty_set,
    closed_goal g -> leaf_wf [] closed_environment 0 g pure_initial_state.
Proof.
  intros g Closed. unfold leaf_wf. simpl. split.
  - split; [|split]; intros x t H; rewrite StoreImpl.lookup_empty in H; discriminate.
  - split; [constructor|]. split; [intros []|exact Closed].
Qed.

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
