From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Substitution.SubstitutionProjection.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Kripke Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearchInvariants Pure.Search.PureSearchProgress
  Pure.Search.PureSearchSoundness Pure.Uniform.PureUniform
  Pure.Herbrand.PureHerbrandReflection Pure.Search.PureSearchFairness Pure.Search.PureSearchCompleteness
  Pure.Search.PureSearchRenaming.

Require Import tests.PureSearchRaisedCompleteness.

(** * Альтернативные подходы и ограничения открытой полноты *)

(** Для ground-экземпляра мост полностью доказан с исходным произвольным
    контекстом и вычисленной общей границей, без требования пустого store. *)
Theorem open_ground_solution_uniform : forall B d (e : environment B)
    level (g : goal B) s rho,
    leaf_wf d e level g s -> scoped_instance rho ->
    herbrand_ground_context (solution_context rho d) ->
    herbrand_ground_environment (solution_environment rho e) ->
    herbrand_ground_goal (solution_goal rho g) = solution_goal rho g ->
    open_solution_valid d e g rho ->
    uniform (open_rectangle_bound (next_id s) level rho) level
      (solution_context rho d) B (solution_environment rho e)
      (solution_goal rho g).
Proof.
  intros B d e level g s rho [_ [D [E G]]] SC DG EG GG Valid.
  apply open_ground_sequent_reflection; try assumption.
  - now apply open_rectangle_solution_context_wf.
  - now apply open_rectangle_solution_environment_wf.
  - now apply (proj1 open_rectangle_solution_formulas_wf).
Qed.

Print Assumptions open_ground_solution_uniform.

(** Прямая часть моста для применённого решения: контекст и лексическое
    окружение кодируются вместе с целью, а решение ничем не ограничивается
    кроме допустимости уровней. *)
Corollary open_solution_encoded_uniform : forall B d (e : environment B)
    level (g : goal B) s rho,
    leaf_wf d e level g s -> scoped_instance rho ->
    open_solution_valid d e g rho ->
    uniform (2 * open_rectangle_bound (next_id s) level rho) level
      (open_encode_context open_code_logical open_code_eigen (solution_context rho d))
      B (open_encode_environment open_code_logical open_code_eigen
        (solution_environment rho e))
      (open_encode_goal open_code_logical open_code_eigen (solution_goal rho g)).
Proof.
  intros B d e level g s rho [_ [D [E G]]] SC V.
  apply open_encoded_uniform.
  - now apply open_rectangle_solution_context_wf.
  - now apply open_rectangle_solution_environment_wf.
  - now apply (proj1 open_rectangle_solution_formulas_wf).
  - exact V.
Qed.

Print Assumptions open_solution_encoded_uniform.

(** Конечная опора только тех значений окружения, которые реально упомянуты
    формулой; разрешимость равенства на типе связанных имён не требуется. *)
Definition open_environment_support {B} (e : environment B) (used : list B)
    : list variable := flat_map (fun b => term_logical_support (e b)) used.

(** Логические имена программ и используемых частей их окружений собираются
    по конечному списку замыканий, сохраняя общие имена и повторы. *)
Definition open_context_support (d : context) : list variable :=
  flat_map (fun c => clause_logical_support (closure_clause c) ++
    open_environment_support (closure_env c)
      (clause_binder_support (closure_clause c))) d.

(** Опора секвента и видимого входного хранилища. Она конечна даже при
    бесконечном типе связанных имён и не включает неиспользуемые значения. *)
Definition open_relevant_support {B} (d : context) (e : environment B)
    (g : goal B) (s : state) : list variable :=
  goal_logical_support g ++
  open_environment_support e (goal_binder_support g) ++
  open_context_support d ++ store_logical_support (store s).

(** Значение использованного связанного имени покрывается опорой окружения. *)
Lemma open_environment_support_member : forall B (e : environment B) used b x,
    In b used -> In x (term_logical_support (e b)) ->
    In x (open_environment_support e used).
Proof.
  intros B e used b x U X. unfold open_environment_support.
  apply in_flat_map. exists b; auto.
Qed.

(** Опора каждого присутствующего замыкания входит в опору контекста. *)
Lemma open_context_support_member : forall d c x,
    In c d ->
    (In x (clause_logical_support (closure_clause c)) \/
     In x (open_environment_support (closure_env c)
       (clause_binder_support (closure_clause c)))) ->
    In x (open_context_support d).
Proof.
  intros d c x C X. unfold open_context_support.
  apply in_flat_map. exists c; split; [exact C|]. now apply in_or_app.
Qed.

(** И ключ, и логические имена значения каждой видимой связи входят в опору
    хранилища; скрытые записи не рассматриваются. *)
Lemma open_store_support_member : forall s x t,
    StoreImpl.lookup x s = Some t ->
    In x (store_logical_support s) /\
    forall y, In y (term_logical_support t) ->
      In y (store_logical_support s).
Proof.
  intros s x t H. unfold store_logical_support. split.
  - apply in_or_app; left. apply StoreImpl.keys_spec. now exists t.
  - intros y Y. apply in_or_app; right. apply in_flat_map.
    exists x; split; [apply StoreImpl.keys_spec; now exists t|]. now rewrite H.
Qed.

(** Общая опора удовлетворяет существующим интерфейсам поддержки семантики:
    цель, окружение, каждый элемент контекста и хранилище покрыты одновременно. *)
Lemma open_relevant_support_complete : forall B d (e : environment B)
    (g : goal B) s,
    let xs := open_relevant_support d e g s in
    List.incl (goal_logical_support g) xs /\
    environment_support_in e (goal_binder_support g) xs /\
    context_support_in d xs /\ List.incl (store_logical_support (store s)) xs.
Proof.
  intros B d e g s; cbn. unfold open_relevant_support.
  repeat split.
  - intros x X. apply in_or_app; now left.
  - intros b U x X. apply in_or_app; right. apply in_or_app; left.
    eapply open_environment_support_member; eauto.
  - apply Forall_forall. intros c C. split.
    + intros x X. apply in_or_app; right. apply in_or_app; right.
      apply in_or_app; left. eapply open_context_support_member; eauto.
    + intros b U x X. apply in_or_app; right. apply in_or_app; right.
      apply in_or_app; left. eapply open_context_support_member; [exact C|].
      right. eapply open_environment_support_member; eauto.
  - intros x X. apply in_or_app; right. apply in_or_app; right.
    apply in_or_app; now right.
Qed.

(** Явный счётчик покрывает исходную границу и образы релевантной опоры. *)
Definition open_relevant_bound {B} d (e : environment B) (g : goal B) s rho :=
  Nat.max (next_id s) (open_solution_bound (open_relevant_support d e g s) rho).

(** Вычисленный счётчик пригоден для исходного листа и ограничивает каждый
    релевантный образ, не затрагивая уровни и не предполагая конечность [B]. *)
Lemma open_relevant_bound_correct : forall B d (e : environment B)
    level (g : goal B) s rho,
    leaf_wf d e level g s ->
    leaf_wf d e level g (open_raise_state s (open_relevant_bound d e g s rho)) /\
    (forall x, In x (open_relevant_support d e g s) ->
      ids_below (open_relevant_bound d e g s rho) (rho x)).
Proof.
  intros B d e level g s rho W. split.
  - apply open_raise_leaf_wf; [apply Nat.le_max_l|exact W].
  - intros x X. eapply ids_below_mono.
    + apply Nat.le_max_r.
    + now apply open_solution_bound_correct.
Qed.

(** Допустимое решение, в котором идентификатор образа растёт с уровнем. *)
Definition open_level_solution (x : variable) : runtime_term :=
  LVar (snd x, snd x).

(** Уровень образа равен уровню исходной переменной. *)
Lemma open_level_solution_scoped : scoped_instance open_level_solution.
Proof. intros [i l]; simpl; lia. Qed.

(** Даже при одной наблюдаемой позиции идентификатора никакая общая граница
    не покрывает образы всех переменных всех уровней. *)
Lemma open_observed_images_unbounded : forall n,
    exists x, fst x < 1 /\ ~ ids_below n (open_level_solution x).
Proof.
  intro n. exists (0, n). split; [simpl; lia|].
  unfold ids_below, open_level_solution; simpl. intro H.
  assert (n < n) by (apply H; auto). lia.
Qed.

(** Без замены внутренних логических имён прежний перенос свидетелей был бы
    неверен: допустимое имя с ID 3 не помещается в границу 2. *)
Lemma open_naive_witness_counterexample :
    runtime_term_wf 4 0 (LVar (3, 0)) /\ ~ runtime_term_wf 2 0 (LVar (3, 0)).
Proof.
  split.
  - split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
  - intros [H _]. unfold ids_below in H. specialize (H 3).
    simpl in H. assert (3 < 2) by (apply H; auto). lia.
Qed.

(** Обратное преобразование на свежих уровнях не инъективно за пределами
    действительно выделенных имён. Поэтому перенос вывода может использовать
    сохранение равенства, но не обязан отражать произвольное неравенство. *)
Lemma open_decode_not_globally_injective :
    (0, 1) <> (1, 1) /\
    open_decode_eigen 2 0 (0, 1) = open_decode_eigen 2 0 (1, 1).
Proof. split; discriminate || reflexivity. Qed.

(** Семантическая полнота равенства на исходном счётчике не требует
    симуляции: равномерный вывод с увеличенной границей даёт буквальное
    равенство образов, после чего применяется полнота унификации. *)
Theorem open_semantic_equality_search_complete : forall B d
    (e : environment B) level (a b : term B) s rho tr,
    leaf_wf d e level (GEq a b) s -> store_model rho (store s) ->
    scoped_instance rho -> open_solution_valid d e (GEq a b) rho ->
    executes (Running (Leaf d e level (GEq a b) s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d e level a b s rho tr W M SC V Ex.
  eapply equality_search_complete; try eassumption.
  pose proof (open_semantic_uniform_bridge B d e level (GEq a b) s rho
    W SC V) as U.
  pose proof (uniform_equality_observation _ _ _ _ _ _ U) as Eq.
  simpl in Eq. repeat rewrite apply_bound_env_solution_term in Eq. exact Eq.
Qed.

(** В частности, равенство свежего свидетеля заданной старой переменной
    полно для произвольного допустимого решения, в том числе с неограниченным
    ID в образе. Свидетель присваивается свежей переменной непосредственно,
    не требуя его допустимости относительно счётчика. *)
Theorem open_exists_variable_search_complete : forall B d
    (e : environment B) level x s rho tr,
    leaf_wf d e level (GExists (GEq (BVar None) (LVar x))) s ->
    store_model rho (store s) -> scoped_instance rho ->
    executes (Running (Leaf d e level
      (GExists (GEq (BVar None) (LVar x))) s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d e level x s rho tr W M SC Ex.
  destruct W as [SW [DW [EW [_ X]]]].
  set (q := fun z => if variable_eq_dec z (next_id s, level)
    then rho x else rho z).
  assert (Same : same_below (next_id s) rho q).
  { intros z Z. unfold q. destruct (variable_eq_dec z (next_id s, level));
      [subst; simpl in Z; lia|reflexivity]. }
  assert (Fresh : q (next_id s, level) = rho x).
  { unfold q. destruct (variable_eq_dec (next_id s, level)
      (next_id s, level)); congruence. }
  assert (QS : scoped_instance q).
  { intros z. unfold q. destruct (variable_eq_dec z (next_id s, level));
      [subst; simpl; eapply scoped_term_mono; [exact (proj2 X)|apply SC]
      |apply SC]. }
  assert (QM : store_model q (store s)).
  { eapply store_model_transport; [exact (proj1 SW)|exact Same|exact M]. }
  assert (W0 : leaf_wf d e level (GExists (GEq (BVar None) (LVar x))) s).
  { unfold leaf_wf; simpl. split; [exact SW|].
    split; [exact DW|]. split; [exact EW|]. split; [exact I|exact X]. }
  assert (WX : leaf_wf d (extend_environment (fst (fresh level s)) e)
    level (GEq (BVar None) (LVar x)) (snd (fresh level s))).
  { now apply exists_leaf_wf. }
  inversion Ex; subst.
  match goal with
  | H : step (Leaf d e level (GExists (GEq (BVar None) (LVar x))) s) _ _ |- _ =>
      destruct (step_unique _ _ _ _ _ H
        (Step_exists B d e level (GEq (BVar None) (LVar x)) s)) as [L C]; subst
  end.
  destruct (equality_search_complete _ _ _ _ _ _ _ _ _ WX QM QS
    ltac:(simpl; rewrite Fresh; apply Same; exact (proj1 X)) H1)
    as [out [I R]].
  exists out; split; [now constructor|].
  eapply (represents_below_same_trans (next_id s) (S (next_id s)));
    [lia|exact Same|exact R].
Qed.

(** Хранилище, разделяющее две старые переменные одним общим значением. *)
Definition open_shared_store : StoreImpl.t :=
  StoreImpl.set (0, 0) (LVar (1, 0)) StoreImpl.empty.

(** Решение присваивает этим двум переменным разные константы. *)
Definition open_incompatible_solution (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then Cst 0 else Cst 1.

(** У видимого хранилища ровно одна связь; перекрытых связей нет. *)
Lemma open_shared_store_lookup : forall x t,
    StoreImpl.lookup x open_shared_store = Some t -> x = (0, 0) /\ t = LVar (1, 0).
Proof.
  intros x t H. unfold open_shared_store in H.
  destruct (variable_eq_dec x (0, 0)) as [->|N].
  - rewrite StoreImpl.lookup_set_eq in H. inversion H; auto.
  - rewrite StoreImpl.lookup_set_neq in H by exact N. rewrite StoreImpl.lookup_empty in H.
    discriminate.
Qed.

(** Единственная цепочка хранилища заканчивается свободной переменной,
    следовательно хранилище нормализуемо. *)
Lemma open_shared_store_normalizes : store_normalizes open_shared_store.
Proof.
  intros x t L. destruct (open_shared_store_lookup x t L) as [-> ->].
  exists (LVar (1, 0)). eapply normal_bound.
  - apply StoreImpl.lookup_set_eq.
  - apply Normal_variable, Walk_free. unfold open_shared_store.
    rewrite StoreImpl.lookup_set_neq by discriminate. apply StoreImpl.lookup_empty.
Qed.

(** Рассматриваемое состояние корректно: обе переменные старые, связь
    допускается уровнем ключа, а хранилище нормализуемо. *)
Lemma open_shared_state_wf :
    state_wf {| store := open_shared_store; next_id := 2 |}.
Proof.
  unfold state_wf, fresh_state, store_below, scoped_store; simpl.
  split.
  - intros x t L. destruct (open_shared_store_lookup x t L) as [-> ->].
    split; [simpl; lia|unfold ids_below; simpl; intros i [<-|[]]; lia].
  - split; [apply open_shared_store_normalizes|].
    intros x t L. destruct (open_shared_store_lookup x t L) as [-> ->].
    simpl; lia.
Qed.

(** Для каждой переменной по отдельности существует допустимая модель
    хранилища, совпадающая с заданным решением на этой переменной. *)
Lemma open_shared_store_pointwise_models : forall x,
    exists q, scoped_instance q /\ store_model q open_shared_store /\
      q x = open_incompatible_solution x.
Proof.
  intro x. set (q := fun _ : variable => open_incompatible_solution x).
  exists q; split.
  - intros y. unfold q, open_incompatible_solution.
    destruct (variable_eq_dec x (0, 0)); simpl; exact I.
  - split; [|reflexivity]. intros y t H. unfold open_shared_store in H.
    destruct (variable_eq_dec y (0, 0)) as [->|N].
    + rewrite StoreImpl.lookup_set_eq in H. inversion H; subst. reflexivity.
    + rewrite StoreImpl.lookup_set_neq in H by exact N. rewrite StoreImpl.lookup_empty in H.
      discriminate.
Qed.

(** Но единой модели, совпадающей с этим решением на всей границе 2, нет:
    связь хранилища требует равенства значений обеих переменных. Поэтому
    независимые остатки по переменным не доказывают факторизацию ответа. *)
Lemma open_shared_store_no_joint_model :
    ~ exists q, scoped_instance q /\ store_model q open_shared_store /\
      same_below 2 open_incompatible_solution q.
Proof.
  intros [q [_ [M Same]]].
  assert (A : q (0, 0) = Cst 0).
  { symmetry. apply (Same (0, 0)); simpl; lia. }
  assert (B : q (1, 0) = Cst 1).
  { symmetry. apply (Same (1, 0)); simpl; lia. }
  assert (E : q (0, 0) = q (1, 0)).
  { apply (M (0, 0) (LVar (1, 0))). apply StoreImpl.lookup_set_eq. }
  rewrite A, B in E. discriminate.
Qed.

(** На корректном состоянии несовместимое решение не имеет общего остатка,
    хотя поточечные модели из предыдущей леммы существуют. *)
Lemma open_shared_state_no_joint_representation :
    ~ represents_below 2 open_incompatible_solution
        {| store := open_shared_store; next_id := 2 |}.
Proof.
  intro R. apply open_shared_store_no_joint_model.
  exact (represents_below_residual 2 open_incompatible_solution
    {| store := open_shared_store; next_id := 2 |}
    open_shared_store_normalizes R).
Qed.

(** Применение допустимой остаточной подстановки ко всей модели хранилища
    сохраняет её модельность: связанные переменные подставляются одновременно. *)
Lemma open_store_model_compose : forall s q residual,
    store_model q s ->
    store_model (fun x => subst_logical residual (q x)) s.
Proof.
  intros s q residual M x t L.
  rewrite <- subst_logical_compose. now rewrite <- (M x t L).
Qed.

(** Если одно решение получается из другого единой допустимой подстановкой
    на исходной границе, то любой представляющий ответ для второго решения
    представляет и первое. Остатки компонуются одновременно для всех уровней. *)
Lemma open_represents_factor_through : forall bound rho q residual out,
    scoped_instance residual ->
    (forall x, fst x < bound -> rho x = subst_logical residual (q x)) ->
    represents_below bound q out -> represents_below bound rho out.
Proof.
  intros bound rho q residual out SC Factor [r [R [Model Rep]]].
  exists (fun x => subst_logical residual (r x)); split.
  - now apply scoped_instance_compose.
  - split; [now apply open_store_model_compose|].
    intros x u X U. rewrite (Factor x X), (Rep x u X U).
    apply subst_logical_compose.
Qed.

(** Сшивка сохраняет обобщённые значения на конечной опоре и исходное
    решение на всех остальных переменных, включая произвольные уровни. *)
Definition open_support_splice (xs : list variable)
    (q rho : variable -> runtime_term) (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x xs then q x else rho x.

(** Сшивка двух допустимых подстановок допустима поточечно. *)
Lemma open_support_splice_scoped : forall xs q rho,
    scoped_instance q -> scoped_instance rho ->
    scoped_instance (open_support_splice xs q rho).
Proof.
  intros xs q rho Q R x. unfold open_support_splice.
  destruct (in_dec variable_eq_dec x xs); auto.
Qed.

(** Совпадения на логической опоре достаточно для совпадения подстановок
    в целом конечном терме; общие имена обрабатываются одинаково. *)
Lemma open_instance_support_agrees : forall t q r,
    (forall x, In x (term_logical_support t) -> q x = r x) ->
    subst_logical q t = subst_logical r t.
Proof.
  induction t as [b|x|x|c|a IH b JH]; intros q r H; simpl in *;
    try reflexivity.
  - apply H; now left.
  - f_equal; [apply IH|apply JH]; intros x X; apply H;
      apply in_or_app; auto.
Qed.

(** Если конечная опора покрывает видимое хранилище, сшивка наследует
    модельность от обобщённой подстановки, независимо от значений вне опоры. *)
Lemma open_support_splice_store_model : forall xs s q rho,
    List.incl (store_logical_support s) xs -> store_model q s ->
    store_model (open_support_splice xs q rho) s.
Proof.
  intros xs s q rho Cover Model x t L.
  destruct (open_store_support_member s x t L) as [X T].
  assert (A : open_support_splice xs q rho x = q x).
  { unfold open_support_splice. destruct (in_dec variable_eq_dec x xs);
      [reflexivity|exfalso; apply n, Cover, X]. }
  rewrite A, (Model x t L).
  apply open_instance_support_agrees. intros y Y.
  unfold open_support_splice. destruct (in_dec variable_eq_dec y xs);
    [reflexivity|exfalso; apply n, Cover, T, Y].
Qed.

(** Один остаток восстанавливает все старые значения сшивки, если он
    восстанавливает конечную опору и фиксирует исходные образы вне неё.
    Последнее условие относится к самим термам, а не к их идентификаторам. *)
Lemma open_support_splice_factor : forall xs bound q rho residual,
    (forall x, In x xs -> fst x < bound ->
      rho x = subst_logical residual (q x)) ->
    (forall x, ~ In x xs -> fst x < bound ->
      rho x = subst_logical residual (rho x)) ->
    forall x, fst x < bound ->
      rho x = subst_logical residual (open_support_splice xs q rho x).
Proof.
  intros xs bound q rho residual Inside Outside x X.
  unfold open_support_splice. destruct (in_dec variable_eq_dec x xs);
    auto.
Qed.

(** Для конкретной опоры секвента и хранилища одновременно сохраняются
    допустимость, модель входного хранилища и совместная факторизация всех
    старых переменных. Устойчивость неизменённых образов под остатком указана
    явно: сама конечность опоры её не обеспечивает. *)
Lemma open_relevant_splice_model_factor : forall B d (e : environment B)
    (g : goal B) s q rho residual,
    scoped_instance q -> scoped_instance rho -> store_model q (store s) ->
    (forall x, In x (open_relevant_support d e g s) -> fst x < next_id s ->
      rho x = subst_logical residual (q x)) ->
    (forall x, ~ In x (open_relevant_support d e g s) -> fst x < next_id s ->
      rho x = subst_logical residual (rho x)) ->
    scoped_instance (open_support_splice (open_relevant_support d e g s) q rho) /\
    store_model (open_support_splice (open_relevant_support d e g s) q rho)
      (store s) /\
    (forall x, fst x < next_id s -> rho x = subst_logical residual
      (open_support_splice (open_relevant_support d e g s) q rho x)).
Proof.
  intros B d e g s q rho residual Q R M I O.
  split; [now apply open_support_splice_scoped|]. split.
  - apply open_support_splice_store_model; [|exact M].
    exact (proj2 (proj2 (proj2 (open_relevant_support_complete B d e g s)))).
  - now apply open_support_splice_factor.
Qed.

(** Контрпример наивному оставлению образов вне опоры: даже один общий
    заполнитель может уже встречаться в образе старой переменной другого
    уровня. Остаток не может одновременно изменить этот заполнитель и
    зафиксировать такой неизменённый образ. *)
Lemma open_splice_placeholder_collision :
    ~ exists residual : variable -> runtime_term,
      residual (0, 0) = Cst 0 /\
      subst_logical residual (LVar (0, 0)) = LVar (0, 0).
Proof. intros [r [A B]]. simpl in B. rewrite A in B. discriminate. Qed.

(** Конкретное допустимое решение для столкновения: вне опоры [(0,0)]
    старая переменная уровня 1 содержит тот же заполнитель [(0,0)]. *)
Definition open_splice_collision_solution (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then Cst 0 else LVar (0, 0).

(** Решение допустимо на всех уровнях и не ограничивается конечным набором
    наблюдаемых переменных. *)
Lemma open_splice_collision_scoped :
    scoped_instance open_splice_collision_solution.
Proof.
  intros [i l]. unfold open_splice_collision_solution.
  destruct (variable_eq_dec (i, l) (0, 0)); simpl; lia.
Qed.

(** Если на единственном релевантном имени выбрать тождественный заполнитель,
    а все другие старые образы оставить как были, единого остатка не существует.
    Это контрпример именно данному способу сшивки, а не общей полноте. *)
Lemma open_splice_collision_no_factor :
    ~ exists residual : variable -> runtime_term,
      forall x, fst x < 1 ->
        open_splice_collision_solution x = subst_logical residual
          (open_support_splice [(0, 0)] (fun z => LVar z)
            open_splice_collision_solution x).
Proof.
  intros [r F].
  pose proof (F (0, 0) ltac:(simpl; lia)) as F0.
  pose proof (F (0, 1) ltac:(simpl; lia)) as F1.
  change (Cst 0 = r (0, 0)) in F0.
  change (LVar (0, 0) = r (0, 0)) in F1.
  rewrite <- F0 in F1. discriminate.
Qed.

(** Локальный конструктивный критерий обобщения решения: допустимое [q]
    моделирует входное хранилище и имеет равномерный вывод на исходной
    границе, а одна допустимая подстановка восстанавливает все старые образы
    [rho]. Граница ограничивает только наблюдаемые переменные, не их уровни
    и не идентификаторы внутри образов. *)
Definition open_solution_generalizes {B} d (e : environment B) level
    (g : goal B) s (rho q : variable -> runtime_term) : Prop :=
  scoped_instance q /\ store_model q (store s) /\
  uniform (next_id s) level (solution_context q d) B
    (solution_environment q e) (solution_goal q g) /\
  exists residual, scoped_instance residual /\
    forall x, fst x < next_id s -> rho x = subst_logical residual (q x).

(** Для конкретного решения такого обобщения достаточно: прямой lifting и
    композиция единого остатка дают нужный ответ любого исходного исполнения.
    Ни существование обобщения, ни безусловная полнота здесь не предполагаются
    доказанными. *)
Theorem open_search_complete_from_generalization : forall B d
    (e : environment B) level (g : goal B) s rho q tr,
    leaf_wf d e level g s -> open_solution_generalizes d e level g s rho q ->
    executes (Running (Leaf d e level g s)) tr ->
    exists out, in_stream (Answer out) tr /\
      represents_below (next_id s) rho out.
Proof.
  intros B d e level g s rho q tr W [SC [M [U [r [R F]]]]] Ex.
  destruct (uniform_search_lifting B d e level g s q tr W M SC U Ex)
    as [out [In Rep]]. exists out; split; [exact In|].
  eapply open_represents_factor_through; eassumption.
Qed.

(** Альтернативная спецификация требует обобщения для каждого допустимого
    семантического решения. Ниже приведён контрпример: исходной границы имён
    может не хватить для независимых свидетелей равномерного вывода. *)
Definition open_semantic_generalization_property : Prop :=
  forall B d (e : environment B) level (g : goal B) s rho,
    leaf_wf d e level g s -> store_model rho (store s) ->
    scoped_instance rho -> open_solution_valid d e g rho ->
    exists q, open_solution_generalizes d e level g s rho q.

(** Цель требует представить одну старую переменную парой двух свидетелей. *)
Definition open_pair_generalization_goal : goal Empty_set :=
  GExists (GExists (GEq (LVar (0, 0))
    (Con (BVar (Some None)) (BVar None)))).

(** В пустом хранилище исходной является ровно граница идентификатора 1. *)
Definition open_pair_generalization_state : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Образ старой переменной содержит два различных свободных имени уровня 0. *)
Definition open_pair_generalization_solution (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0)
  then Con (LVar (100, 0)) (LVar (101, 0)) else LVar x.

(** Это решение допустимо, включая все переменные высоких уровней. *)
Lemma open_pair_generalization_solution_scoped :
    scoped_instance open_pair_generalization_solution.
Proof.
  intros [i l]. unfold open_pair_generalization_solution.
  destruct (variable_eq_dec (i, l) (0, 0)) as [E|E].
  - inversion E; subst; simpl; lia.
  - simpl; lia.
Qed.

(** Исходный лист корректен; пустое хранилище не создаёт связей. *)
Lemma open_pair_generalization_leaf_wf :
    leaf_wf [] closed_environment 0 open_pair_generalization_goal
      open_pair_generalization_state.
Proof.
  unfold leaf_wf, open_pair_generalization_state; simpl.
  split.
  - split; [|split]; intros x t H; rewrite StoreImpl.lookup_empty in H; discriminate.
  - split; [constructor|]. split; [intros []|].
    unfold open_pair_generalization_goal; simpl; auto; lia.
Qed.

(** Заданное решение моделирует пустое входное хранилище. *)
Lemma open_pair_generalization_model :
    store_model open_pair_generalization_solution
      (store open_pair_generalization_state).
Proof. intros x t H; rewrite StoreImpl.lookup_empty in H; discriminate. Qed.

(** Экземпляр общезначим: обе компоненты пары являются свидетелями. *)
Lemma open_pair_generalization_valid :
    open_solution_valid [] closed_environment open_pair_generalization_goal
      open_pair_generalization_solution.
Proof.
  intros M w v V C.
  cbn [open_pair_generalization_goal solution_goal solution_term lift_runtime
    open_pair_generalization_solution variable_eq_dec].
  assert (V0 : valuation_in M w (environment_valuation M v
    (solution_environment open_pair_generalization_solution closed_environment))).
  { destruct V as [L [E _]]. split; [exact L|]. split; [exact E|intros []]. }
  eapply forces_exists_term with (t := LVar (100, 0)).
  - exact V0.
  - eapply forces_exists_term with (t := LVar (101, 0)).
    + apply valuation_in_extend; [exact V0|]. now apply eval_in_domain.
    + reflexivity.
Qed.

(** Доступный на границе 1 и уровне 0 терм, который после подстановки стал
    логической переменной, обязательно сам равен единственному доступному
    логическому имени [(0,0)]. Подстановка не меняет конструкторы терма. *)
Lemma open_one_placeholder_preimage : forall t residual x,
    runtime_term_wf 1 0 t -> subst_logical residual t = LVar x -> t = LVar (0, 0).
Proof.
  intros t residual x [Ids Scope] Eq.
  destruct t as [[i l]|y|b|c|a b]; simpl in Eq; try discriminate.
  - unfold ids_below in Ids. simpl in Ids, Scope.
    assert (i < 1) by (apply Ids; auto).
    assert (l = 0) by lia. assert (i = 0) by lia. now subst.
  - destruct b.
Qed.

(** Невозможно одновременно получить две различные логические компоненты из
    двух свидетелей на исходной границе: оба были бы одним заполнителем. *)
Lemma open_pair_generalization_no_generalizer : forall q,
    ~ open_solution_generalizes [] closed_environment 0
      open_pair_generalization_goal open_pair_generalization_state
      open_pair_generalization_solution q.
Proof.
  intros q [_ [_ [U [r [_ Factor]]]]].
  pose proof (uniform_exists_observation _ _ _ _ _ _ U) as O1.
  cbn [open_pair_generalization_goal solution_goal] in O1.
  destruct O1 as [a [A U1]].
  pose proof (uniform_exists_observation _ _ _ _ _ _ U1) as O2.
  simpl in O2. destruct O2 as [b [B U2]].
  pose proof (uniform_equality_observation _ _ _ _ _ _ U2) as Eq.
  cbn [apply_bound_env extend_environment solution_term lift_runtime] in Eq.
  rewrite apply_bound_env_lift_runtime in Eq. simpl in Eq.
  pose proof (Factor (0, 0) ltac:(simpl; lia)) as F.
  cbn [open_pair_generalization_solution open_pair_generalization_state] in F.
  rewrite Eq in F. simpl in F. injection F as F1 F2.
  symmetry in F1, F2.
  pose proof (open_one_placeholder_preimage a r (100, 0) A F1) as EA.
  pose proof (open_one_placeholder_preimage b r (101, 0) B F2) as EB.
  subst a b. simpl in F1, F2. rewrite F1 in F2. discriminate.
Qed.

(** Свойство общего обобщения ложно; контрпример не затрагивает полноту
    поиска, который вправе выделить новые имена при обработке существований. *)
Theorem open_semantic_generalization_property_false :
    ~ open_semantic_generalization_property.
Proof.
  intro Gen.
  destruct (Gen Empty_set [] closed_environment 0
    open_pair_generalization_goal open_pair_generalization_state
    open_pair_generalization_solution open_pair_generalization_leaf_wf
    open_pair_generalization_model open_pair_generalization_solution_scoped
    open_pair_generalization_valid) as [q Q].
  exact (open_pair_generalization_no_generalizer q Q).
Qed.

(** Для цели [exists z, z = x] тождественная подстановка уже является
    общим решением: один и тот же остаток [rho] восстанавливает все старые
    переменные всех уровней, а не только переменную [x]. Тождественная модель
    входного хранилища указывается явно и, например, есть у пустого store. *)
Lemma open_exists_variable_generalization : forall B d (e : environment B)
    level x s rho,
    fst x < next_id s -> snd x <= level -> scoped_instance rho ->
    store_model (fun z => LVar z) (store s) ->
    open_solution_generalizes d e level
      (GExists (GEq (BVar None) (LVar x))) s rho (fun z => LVar z).
Proof.
  intros B d e level x s rho X Level SC M.
  split; [apply scoped_identity|]. split; [exact M|]. split.
  - rewrite (proj1 solution_formula_identity B
      (GExists (GEq (BVar None) (LVar x)))).
    eapply U_exists with (t := LVar x).
    + split; [unfold ids_below; simpl; intros i [<-|[]]; exact X|exact Level].
    + apply U_eq. reflexivity.
  - exists rho; split; [exact SC|]. intros z Z. reflexivity.
Qed.

(** Ограничение только ID при сохранении решения существенно: уже для
    одного ID можно изменить значение переменной более высокого старого
    уровня, не затронув ни одну переменную уровня 0. *)
Lemma open_old_levels_are_observable :
    exists q r : variable -> runtime_term,
      scoped_instance q /\ scoped_instance r /\
      (forall x, fst x < 1 -> snd x <= 0 -> q x = r x) /\
      ~ same_below 1 q r.
Proof.
  exists (fun _ => Cst 0),
    (fun x => if snd x <=? 0 then Cst 0 else Cst 1).
  split; [intros x; simpl; exact I|].
  split; [intros x; destruct (snd x <=? 0); simpl; exact I|].
  split.
  - intros x X Level. rewrite (proj2 (Nat.leb_le _ _) Level). reflexivity.
  - intro Same. specialize (Same (0, 1) ltac:(simpl; lia)). discriminate.
Qed.

(** Формальная условная интеграция через конкретное решение: её глобальная
    предпосылка опровергнута выше, поэтому как способ доказательства общей
    полноты этот результат неприменим. Локальная лемма для конкретного
    существующего обобщения остаётся полезной. *)
Theorem open_search_complete_if_generalization :
    open_semantic_generalization_property ->
    forall B d (e : environment B) level (g : goal B) s rho tr,
      leaf_wf d e level g s -> store_model rho (store s) ->
      scoped_instance rho -> open_solution_valid d e g rho ->
      executes (Running (Leaf d e level g s)) tr ->
      exists out, in_stream (Answer out) tr /\
        represents_below (next_id s) rho out.
Proof.
  intros Gen B d e level g s rho tr W M SC V Ex.
  destruct (Gen B d e level g s rho W M SC V) as [q Q].
  eapply open_search_complete_from_generalization; eauto.
Qed.

(** Семантическое уточнение ответов относительно наблюдаемой границы:
    каждый остаток решения, представимый первым ответом, представим и вторым.
    Условие квантифицирует все решения, а не только одно решение задачи. *)
Definition open_answer_refines (bound : nat) (raised original : state) : Prop :=
  forall rho, represents_below bound rho raised ->
    represents_below bound rho original.

(** Модельный критерий уточнения: всякая допустимая модель первого выходного
    хранилища продолжается в допустимую модель второго, совпадающую на всех
    исходных переменных, независимо от уровня и идентификаторов внутри образов. *)
Definition open_answer_model_refines (bound : nat) (raised original : state) : Prop :=
  forall q, scoped_instance q -> store_model q (store raised) ->
    exists r, scoped_instance r /\ store_model r (store original) /\
      same_below bound q r.

(** Модельный критерий достаточен для переноса факторизации любого решения;
    нормализуемость требуется только для извлечения модели первого ответа. *)
Lemma open_model_refines_answer : forall bound raised original,
    store_normalizes (store raised) ->
    open_answer_model_refines bound raised original ->
    open_answer_refines bound raised original.
Proof.
  intros bound raised original N Ref rho Rep.
  destruct (represents_below_residual bound rho raised N Rep)
    as [q [Q [M Same]]].
  destruct (Ref q Q M) as [r [R [MR Same']]].
  exists r; split; [exact R|]. split; [exact MR|].
  intros x u X U. rewrite (Same x X), (Same' x X).
  exact (normal_instance _ _ _ _ U MR).
Qed.

(** При нормализуемости второго ответа уточнение факторизаций также влечёт
    модельный критерий: модель первого хранилища представляет сама себя. *)
Lemma open_answer_refines_model : forall bound raised original,
    store_normalizes (store original) ->
    open_answer_refines bound raised original ->
    open_answer_model_refines bound raised original.
Proof.
  intros bound raised original N Ref q Q M.
  apply (represents_below_residual bound q original N), Ref.
  now apply model_represents_itself.
Qed.

(** Для нормализуемых выходных хранилищ оба контракта эквивалентны; это
    позволяет доказывать симуляцию, явно преобразуя допустимые модели. *)
Lemma open_answer_refinement_iff : forall bound raised original,
    store_normalizes (store raised) -> store_normalizes (store original) ->
    (open_answer_refines bound raised original <->
      open_answer_model_refines bound raised original).
Proof.
  intros; split; [now apply open_answer_refines_model|
    now apply open_model_refines_answer].
Qed.

(** Контракт будущей симуляции счётчика формулируется независимо от [rho],
    семантической общезначимости и lifting: каждый наблюдаемый ответ любого
    исполнения с увеличенной границей имеет в исходном исполнении ответ,
    уточняющий его на всех старых переменных всех уровней. Хранилище и весь
    исходный секвент остаются теми же; затрагивается лишь [next_id]. *)
Definition open_counter_answer_simulation : Prop :=
  forall B d (e : environment B) level (g : goal B) s n tr raised_tr,
    leaf_wf d e level g s -> next_id s <= n ->
    executes (Running (Leaf d e level g s)) tr ->
    executes (Running (Leaf d e level g (open_raise_state s n))) raised_tr ->
    forall raised, in_stream (Answer raised) raised_tr ->
    exists original, in_stream (Answer original) tr /\
      open_answer_refines (next_id s) raised original.

(** Модельный интерфейс той же симуляции пригоден для доказательства через
    переименование хранилищ и обратное преобразование их допустимых моделей. *)
Definition open_counter_model_simulation : Prop :=
  forall B d (e : environment B) level (g : goal B) s n tr raised_tr,
    leaf_wf d e level g s -> next_id s <= n ->
    executes (Running (Leaf d e level g s)) tr ->
    executes (Running (Leaf d e level g (open_raise_state s n))) raised_tr ->
    forall raised, in_stream (Answer raised) raised_tr ->
    exists original, in_stream (Answer original) tr /\
      open_answer_model_refines (next_id s) raised original.

(** При неизменной границе поднятие не меняет состояние. *)
Lemma open_raise_state_same : forall s,
    open_raise_state s (next_id s) = s.
Proof. intros [store0 next0]; reflexivity. Qed.

(** Контракт симуляции доказуем без переименования, когда граница не
    увеличилась: детерминированность даёт поэлементно одинаковые исполнения. *)
Lemma open_counter_same_model_simulation : forall B d (e : environment B)
    level (g : goal B) s tr raised_tr,
    executes (Running (Leaf d e level g s)) tr ->
    executes (Running (Leaf d e level g
      (open_raise_state s (next_id s)))) raised_tr ->
    forall raised, in_stream (Answer raised) raised_tr ->
    exists original, in_stream (Answer original) tr /\
      open_answer_model_refines (next_id s) raised original.
Proof.
  intros B d e level g s tr raised_tr Ex RaisedEx raised I.
  rewrite open_raise_state_same in RaisedEx.
  exists raised; split.
  - eapply in_equal_streams; [eapply executes_unique; eauto|exact I].
  - intros q Q M. exists q; repeat split; try assumption.
Qed.

(** Модельная симуляция влечёт симуляцию факторизаций: корректность поднятого
    листа и нормализуемость его ответов уже следуют из инвариантов поиска. *)
Theorem open_counter_model_simulation_suffices :
    open_counter_model_simulation -> open_counter_answer_simulation.
Proof.
  intros Sim B d e level g s n tr raised_tr W N Ex RaisedEx raised I.
  destruct (Sim B d e level g s n tr raised_tr W N Ex RaisedEx raised I)
    as [original [In Ref]]. exists original; split; [exact In|].
  apply open_model_refines_answer; [|exact Ref].
  assert (W' : leaf_wf d e level g (open_raise_state s n)).
  { now apply open_raise_leaf_wf. }
  destruct (lifting_answer_state B d e level g (open_raise_state s n)
    raised_tr raised W' RaisedEx I) as [[_ [Norm _]] _].
  exact Norm.
Qed.

(** Модельный и факторизационный контракты симуляции эквивалентны на
    исполнениях корректных листьев: нормализуемость обоих ответов доказана
    общим инвариантом поиска, а не добавлена как новая предпосылка. *)
Theorem open_counter_simulation_iff :
    open_counter_answer_simulation <-> open_counter_model_simulation.
Proof.
  split; [|apply open_counter_model_simulation_suffices].
  intros Sim B d e level g s n tr raised_tr W N Ex RaisedEx raised I.
  destruct (Sim B d e level g s n tr raised_tr W N Ex RaisedEx raised I)
    as [original [In Ref]]. exists original; split; [exact In|].
  apply open_answer_refines_model; [|exact Ref].
  destruct (lifting_answer_state B d e level g s tr original W Ex In)
    as [[_ [Norm _]] _]. exact Norm.
Qed.

(** Условная интеграция не ограничивает решения: если доказать независимый
    контракт симуляции счётчика, открытая полнота следует для любого исходного
    корректного состояния, контекста, исполнения и допустимого решения. *)
Theorem open_search_complete_if_counter_simulation :
    open_counter_answer_simulation ->
    forall B d (e : environment B) level (g : goal B) s rho tr,
      leaf_wf d e level g s -> store_model rho (store s) ->
      scoped_instance rho -> open_solution_valid d e g rho ->
      executes (Running (Leaf d e level g s)) tr ->
      exists out, in_stream (Answer out) tr /\
        represents_below (next_id s) rho out.
Proof.
  intros Sim B d e level g s rho tr W M SC V Ex.
  set (n := open_rectangle_bound (next_id s) level rho).
  assert (N : next_id s <= n).
  { unfold n, open_rectangle_bound. apply Nat.le_max_l. }
  assert (W' : leaf_wf d e level g (open_raise_state s n)).
  { now apply open_raise_leaf_wf. }
  destruct (structural_execution_exists _ _
    (@leaf_structural_initial B d e level g (open_raise_state s n) W'))
    as [raised_tr RaisedEx].
  destruct (pure_raised_search_completeness B d e level g s rho raised_tr
    W M SC V RaisedEx) as [raised [I R]].
  destruct (Sim B d e level g s n tr raised_tr W N Ex RaisedEx raised I)
    as [out [Out Refines]].
  exists out; split; [exact Out|now apply Refines].
Qed.

(** Та же условная полнота через равносильный модельный контракт, более
    непосредственно связанный с переименованием выходного хранилища. *)
Corollary open_search_complete_if_model_simulation :
    open_counter_model_simulation ->
    forall B d (e : environment B) level (g : goal B) s rho tr,
      leaf_wf d e level g s -> store_model rho (store s) ->
      scoped_instance rho -> open_solution_valid d e g rho ->
      executes (Running (Leaf d e level g s)) tr ->
      exists out, in_stream (Answer out) tr /\
        represents_below (next_id s) rho out.
Proof.
  intro Sim. apply open_search_complete_if_counter_simulation.
  now apply open_counter_model_simulation_suffices.
Qed.

(** Цель с одной свободной переменной и существующим равным ей элементом. *)
Definition open_exists_equal : goal Empty_set :=
  GExists (GEq (BVar None) (LVar (0, 0))).

(** Допустимое решение подставляет имя с большим идентификатором. *)
Definition open_large_solution (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then LVar (100, 0) else LVar x.

(** Большой идентификатор не нарушает ограничение уровней. *)
Lemma open_large_solution_scoped : scoped_instance open_large_solution.
Proof.
  intros x; unfold open_large_solution.
  destruct (variable_eq_dec x (0, 0)) as [->|H]; simpl; lia.
Qed.

(** Экземпляр общезначим: свидетелем служит значение свободного имени. *)
Lemma open_exists_equal_valid :
    open_solution_valid [] closed_environment open_exists_equal
      open_large_solution.
Proof.
  intros M w v V C.
  cbn [open_exists_equal solution_goal solution_term lift_runtime].
  eapply forces_exists_term with (t := LVar (100, 0)).
  - destruct V as [L [E _]]. split; [exact L|]. split; [exact E|intros []].
  - reflexivity.
Qed.

(** При границе 1 равномерного вывода этого экземпляра нет: равенство
    принуждает выбрать свидетелем имя 100, недоступное при данной границе.
    Это опровергает только непосредственное сведение к lifting, а не поиск. *)
Lemma open_exists_equal_no_uniform :
    ~ uniform 1 0 [] Empty_set
      (solution_environment open_large_solution closed_environment)
      (solution_goal open_large_solution open_exists_equal).
Proof.
  intro U.
  pose proof (uniform_exists_observation _ _ _ _ _ _ U) as H.
  cbn [open_exists_equal solution_goal solution_term lift_runtime
    open_large_solution variable_eq_dec] in H.
  destruct H as [t [[Ids Scope] Body]].
  pose proof (uniform_equality_observation _ _ _ _ _ _ Body) as E.
  cbn [apply_bound_env extend_environment] in E.
  change (t = LVar (100, 0)) in E.
  subst t. unfold ids_below in Ids. specialize (Ids 100).
  simpl in Ids. assert (100 < 1) by (apply Ids; auto). lia.
Qed.

(** Печать предположений исследовательских результатов. *)
Print Assumptions open_pair_generalization_leaf_wf.
Print Assumptions open_pair_generalization_model.
Print Assumptions open_pair_generalization_solution_scoped.
Print Assumptions open_pair_generalization_valid.
Print Assumptions open_one_placeholder_preimage.
Print Assumptions open_pair_generalization_no_generalizer.
Print Assumptions open_semantic_generalization_property_false.
Print Assumptions open_semantic_equality_search_complete.
Print Assumptions open_exists_variable_search_complete.
Print Assumptions open_shared_state_wf.
Print Assumptions open_shared_store_pointwise_models.
Print Assumptions open_shared_state_no_joint_representation.
Print Assumptions open_represents_factor_through.
Print Assumptions open_instance_support_agrees.
Print Assumptions open_support_splice_store_model.
Print Assumptions open_support_splice_factor.
Print Assumptions open_relevant_splice_model_factor.
Print Assumptions open_splice_collision_scoped.
Print Assumptions open_splice_collision_no_factor.
Print Assumptions open_search_complete_from_generalization.
Print Assumptions open_search_complete_if_generalization.
Print Assumptions open_exists_variable_generalization.
Print Assumptions open_old_levels_are_observable.
Print Assumptions open_exists_equal_valid.
Print Assumptions open_exists_equal_no_uniform.
Print Assumptions open_relevant_support_complete.
Print Assumptions open_store_support_member.
Print Assumptions open_relevant_bound_correct.
Print Assumptions open_observed_images_unbounded.
Print Assumptions open_naive_witness_counterexample.
Print Assumptions open_decode_not_globally_injective.
Print Assumptions open_search_complete_if_counter_simulation.
Print Assumptions open_answer_refinement_iff.
Print Assumptions open_counter_model_simulation_suffices.
Print Assumptions open_counter_simulation_iff.
Print Assumptions open_search_complete_if_model_simulation.
Print Assumptions open_counter_same_model_simulation.
