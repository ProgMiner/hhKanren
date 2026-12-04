From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Unification.Unification
  Unification.UnificationSoundness Unification.UnificationCompleteness
  Unification.UnificationTermination
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.HMDeclarativeTypeCodec HM.W.HMWSolver.
Require Utils.

(** * Операционный унификатор алгоритма W

    Внутренний код [hm_w_encode] размещает листья на уровне ноль
    и различает их по списку жёстких имён. Здесь не используется
    кодирование жёстких параметров экземпляра открытого запроса FOHH.
    [unify] начинает с пустого хранилища; результат — таблица нормальных
    форм гибких имён входа, декодированных обратно в монотипы. *)

(** ** Кодирование системы уравнений и начальное состояние *)

(** Список имён, для которых считываются нормальные формы. *)
Definition hm_w_work_flex (p : list nat) (work : list (hm_type * hm_type)) :
    list nat :=
  Utils.list_minus Nat.eq_dec (hm_equations_fv work) p.

(** Вычитание даёт тот же список, что и булев фильтр: сохраняются
    порядок и кратность имён, а не только их принадлежность списку. *)
Lemma hm_w_work_flex_filter : forall p work,
  hm_w_work_flex p work =
    filter (fun x => negb (existsb (Nat.eqb x) p)) (hm_equations_fv work).
Proof.
  intros p work. unfold hm_w_work_flex, Utils.list_minus.
  apply filter_ext. intro x.
  destruct (in_dec Nat.eq_dec x p) as [InP|NotInP];
    destruct (existsb (Nat.eqb x) p) eqn:E; try reflexivity.
  - apply existsb_nat_eqb_spec in InP. congruence.
  - apply existsb_nat_eqb_spec in E. contradiction.
Qed.

(** Гибкое имя — ровно незакреплённое имя входной системы. *)
Lemma hm_w_work_flex_spec : forall p work x,
  In x (hm_w_work_flex p work) <->
  In x (hm_equations_fv work) /\ ~ In x p.
Proof. intros p work x. apply Utils.list_minus_spec. Qed.

(** Перевод списка уравнений без добавления новых уравнений. *)
Definition hm_w_encode_work p (work : list (hm_type * hm_type)) :
    list equation :=
  map (fun ab => (hm_w_encode p (fst ab), hm_w_encode p (snd ab))) work.

(** В начале все имена системы ниже счётчика, хранилище пусто. *)
Definition hm_w_unify_start work : state :=
  {| store := StoreImpl.empty;
     next_id := open_ids_bound (hm_equations_fv work) |}.

(** В пустом хранилище нет имён, нарушающих свежесть счётчика. *)
Lemma hm_w_start_fresh : forall work, fresh_state (hm_w_unify_start work).
Proof.
  intros work x t Lookup. simpl in Lookup.
  rewrite StoreImpl.lookup_empty in Lookup. discriminate.
Qed.

(** Пустое хранилище не ограничивает начальную модель. *)
Lemma hm_w_start_model : forall work rho,
  store_model rho (store (hm_w_unify_start work)).
Proof.
  intros work rho x t Lookup. simpl in Lookup.
  rewrite StoreImpl.lookup_empty in Lookup. discriminate.
Qed.

(** Начальный счётчик действительно покрывает исходные уравнения. *)
Lemma hm_w_work_below : forall p work,
  equations_below (next_id (hm_w_unify_start work))
    (hm_w_encode_work p work).
Proof.
  intros p work. unfold equations_below, hm_w_encode_work.
  rewrite Forall_map, Forall_forall. intros [a b] W. simpl.
  split; apply hm_w_encode_below; intros x X; apply open_ids_bound_member,
    (hm_equations_fv_member work a b W), in_or_app; auto.
Qed.

(** Входные листья допустимы для инварианта поддержки. *)
Lemma hm_w_work_local : forall p work,
  equations_leaves_in (hm_w_flex p (hm_equations_fv work))
    (hm_w_rigid p (hm_equations_fv work)) (hm_w_encode_work p work).
Proof.
  intros p work. unfold equations_leaves_in, hm_w_encode_work.
  rewrite Forall_map, Forall_forall. intros [a b] W. simpl.
  split; apply hm_w_encode_local; intros x X;
    apply (hm_equations_fv_member work a b W), in_or_app; auto.
Qed.

(** Гибкое имя начальной системы лежит ниже счётчика. *)
Lemma hm_w_flex_below : forall p work x,
  In x (hm_w_work_flex p work) -> x < next_id (hm_w_unify_start work).
Proof.
  intros p work x X. apply hm_w_work_flex_spec in X as [X _].
  simpl. apply open_ids_bound_member, X.
Qed.

(** ** Решения HM и перевод моделей в термы *)

(** Подстановка решает систему HM одновременной заменой переменных. *)
Definition hm_w_equations (work : list (hm_type * hm_type)) theta : Prop :=
  Forall (fun ab => type_subst theta (fst ab) = type_subst theta (snd ab))
    work.

(** Интерпретация произвольной HM-подстановки на логических листьях.
    Прочие уровни не участвуют во входных уравнениях. *)
Definition hm_w_runtime p theta (x : variable) : runtime_term :=
  if Nat.eqb (snd x) 0
  then hm_w_encode p (type_subst theta (TVar (fst x)))
  else LVar x.

(** Интерпретация любой конечной HM-подстановки допустима по уровням. *)
Lemma hm_w_runtime_scoped : forall p theta,
  scoped_instance (hm_w_runtime p theta).
Proof.
  intros p theta [x [|k]]; [apply hm_w_encode_scoped|].
  unfold hm_w_runtime. simpl. lia.
Qed.

(** Модели HM, уважающие жёсткие имена, являются моделями кодирования. *)
Lemma hm_w_runtime_model : forall p work theta,
  hm_subst_fixes p theta -> hm_w_equations work theta ->
  equations_model (hm_w_runtime p theta) (hm_w_encode_work p work).
Proof.
  intros p work theta Fixed Model.
  unfold equations_model, hm_w_encode_work. rewrite Forall_map.
  unfold hm_w_equations in Model. rewrite Forall_forall in *.
  intros [a b] W. specialize (Model _ W). simpl in Model |- *.
  assert (Commutes : forall t, Terms.subst_logical (hm_w_runtime p theta)
      (hm_w_encode p t) = hm_w_encode p (type_subst theta t)).
  { intros t. apply hm_w_encode_instance; [auto|reflexivity]. }
  now rewrite !Commutes, Model.
Qed.

(** ** Чтение нормальных форм на гибких именах *)

(** Чтение результата не назначает значений за пределами гибких имён. *)
Definition hm_w_readback p work (sigma : variable -> runtime_term) :
    hm_subst :=
  subst_assign (hm_w_work_flex p work)
    (fun x => hm_w_decode (sigma (x, 0))) [].

(** За пределами списка чтения подстановка тождественна даже на уровне
    поиска записи: результат поиска равен [None]. *)
Lemma hm_w_readback_outside : forall p work sigma x,
  ~ In x (hm_w_work_flex p work) ->
  subst_lookup x (hm_w_readback p work sigma) = None.
Proof.
  intros p work sigma x X. unfold hm_w_readback. rewrite subst_assign_lookup.
  destruct (in_dec Nat.eq_dec x (hm_w_work_flex p work)); intuition.
Qed.

(** В области чтения образом является декодированная нормальная форма. *)
Lemma hm_w_readback_inside : forall p work sigma x,
  In x (hm_w_work_flex p work) ->
  type_subst (hm_w_readback p work sigma) (TVar x) =
    hm_w_decode (sigma (x, 0)).
Proof.
  intros p work sigma x X. unfold hm_w_readback. rewrite type_subst_assign_var.
  destruct (in_dec Nat.eq_dec x (hm_w_work_flex p work)); intuition.
Qed.

(** Чтение не меняет жёстких имён. *)
Lemma hm_w_readback_fixed : forall p work sigma,
  hm_subst_fixes p (hm_w_readback p work sigma).
Proof.
  intros p work sigma x X. cbn [type_subst hm_type_fold hm_subst_leaf].
  rewrite hm_w_readback_outside; [reflexivity|].
  rewrite hm_w_work_flex_spec. tauto.
Qed.

(** Локальные нормальные формы при чтении дают только имена системы. *)
Lemma hm_w_readback_support : forall p work st sigma,
  store_leaves_in (hm_w_flex p (hm_equations_fv work))
    (hm_w_rigid p (hm_equations_fv work)) st ->
  normalizes_variables st sigma ->
  forall x, In x (hm_w_work_flex p work) ->
  incl (type_fv (type_subst (hm_w_readback p work sigma) (TVar x)))
    (hm_equations_fv work).
Proof.
  intros p work st sigma Store N x X. rewrite hm_w_readback_inside by exact X.
  apply hm_w_decode_local with (p := p).
  eapply normal_leaves_in; [apply N|exact Store|].
  apply hm_w_work_flex_spec in X. cbn. now split.
Qed.

(** При декодировании образов сторон получается решение системы HM. *)
Lemma hm_w_readback_model : forall p work sigma,
  equations_model sigma (hm_w_encode_work p work) ->
  hm_w_equations work (hm_w_readback p work sigma).
Proof.
  intros p work sigma Model. unfold equations_model, hm_w_encode_work in Model.
  rewrite Forall_map, Forall_forall in Model.
  unfold hm_w_equations. apply Forall_forall. intros [a b] W.
  specialize (Model _ W). simpl in Model |- *.
  assert (Commutes : forall t, incl (type_fv t) (hm_equations_fv work) ->
      hm_w_decode (Terms.subst_logical sigma (hm_w_encode p t)) =
      type_subst (hm_w_readback p work sigma) t).
  { intros t Cover. apply hm_w_decode_instance.
    - intros x _. apply hm_w_readback_fixed.
    - intros x X N. symmetry. apply hm_w_readback_inside, hm_w_work_flex_spec.
      auto. }
  apply (f_equal hm_w_decode) in Model.
  rewrite !Commutes in Model; [exact Model| |];
    intros x X; apply (hm_equations_fv_member work a b W), in_or_app; auto.
Qed.

(** ** Операционное решение: общность, полнота и однозначность *)

(** Для успешного шага нужны вывод реальной унификации и его нормальные
    формы; ответ вычисляется из этих форм, а не выбирается среди моделей. *)
Definition hm_w_solve p work (theta : hm_subst) : Prop :=
  exists out,
    unify (hm_w_encode_work p work) (hm_w_unify_start work) (Some out) /\
    exists N : store_normalizes (store out),
      theta = hm_w_readback p work (normal_substitution (store out) N).

(** В алгоритме W требуется частный случай из одного уравнения. *)
Definition hm_w_unify p a b theta : Prop :=
  hm_w_solve p [(a,b)] theta.

(** Успешный шаг решает систему, фиксирует жёсткие имена и имеет
    конечную поддержку. Любой другой решатель с теми же жёсткими именами
    факторизуется с одним конечным остатком на всех именах, а не только
    на входных листьях. Вне этих листьев остаток сохраняет старые образы
    исходного решателя. *)
Theorem hm_w_solve_spec : forall p work theta,
  hm_w_solve p work theta ->
  hm_w_equations work theta /\
  hm_subst_fixes p theta /\
  (forall x t, subst_lookup x theta = Some t ->
    In x (hm_w_work_flex p work) /\ incl (type_fv t) (hm_equations_fv work)) /\
  (forall solution, hm_subst_fixes p solution ->
    hm_w_equations work solution -> exists residual,
      hm_subst_fixes p residual /\
      forall x, type_subst solution (TVar x) =
        type_subst residual (type_subst theta (TVar x))).
Proof.
  intros p work theta [out [Run [N ->]]].
  set (s := hm_w_unify_start work) in *.
  set (sigma := normal_substitution (store out) N).
  set (xs := hm_w_work_flex p work).
  set (principal := hm_w_readback p work sigma).
  pose proof (hm_w_start_fresh work) as Fresh.
  pose proof (hm_w_start_model work) as Empty.
  assert (Local : store_leaves_in (hm_w_flex p (hm_equations_fv work))
      (hm_w_rigid p (hm_equations_fv work)) (store out)).
  { eapply unify_leaves_in_zero; [intros x [Level _]; exact Level| |
      apply hm_w_work_local|exact Run].
    intros x t Lookup. simpl in Lookup.
    rewrite StoreImpl.lookup_empty in Lookup. discriminate. }
  assert (Normal : normalizes_variables (store out) sigma).
  { intros x. apply normal_substitution_correct. }
  destruct (relational_scoped_mgu _ _ _ _ Run Fresh (hm_w_work_below p work)
    Normal) as [_ [_ [Model Factor]]].
  assert (Solved : hm_w_equations work principal).
  { now apply hm_w_readback_model. }
  assert (Fixed : hm_subst_fixes p principal).
  { apply hm_w_readback_fixed. }
  assert (Support : forall x, In x xs ->
    incl (type_fv (type_subst principal (TVar x))) (hm_equations_fv work)).
  { intros x X. eapply hm_w_readback_support; eassumption. }
  assert (Image : forall x, In x xs ->
    hm_w_encode p (type_subst principal (TVar x)) = sigma (x, 0)).
  { intros x X.
    destruct (Factor (hm_w_runtime p principal) (Empty _)
      (hm_w_runtime_scoped p principal) (hm_w_runtime_model p work _ Fixed Solved))
      as [delta [_ [_ F]]].
    specialize (F (x, 0) (hm_w_flex_below p work x X)).
    change (hm_w_encode p (type_subst principal (TVar x)) =
      Terms.subst_logical delta (sigma (x, 0))) in F.
    unfold principal in F |- *. rewrite hm_w_readback_inside in F |- *
      by exact X.
    eapply hm_w_repair_reflect; [|symmetry; exact F].
    eapply normal_leaves_in; [apply Normal|exact Local|].
    apply hm_w_work_flex_spec in X. cbn. now split. }
  split; [exact Solved|]. split; [exact Fixed|]. split.
  - intros x t Lookup.
    destruct (in_dec Nat.eq_dec x xs) as [X|X].
    + split; [exact X|].
      specialize (Support x X).
      cbn [type_subst hm_type_fold hm_subst_leaf] in Support.
      now rewrite Lookup in Support.
    + unfold principal in Lookup.
      rewrite hm_w_readback_outside in Lookup by exact X. discriminate.
  - intros solution SolutionFixed SolutionWork.
    destruct (Factor (hm_w_runtime p solution) (Empty _)
      (hm_w_runtime_scoped p solution)
      (hm_w_runtime_model p work _ SolutionFixed SolutionWork))
      as [delta [_ [_ F]]].
    set (residual := subst_assign xs (fun x => hm_w_decode (delta (x, 0)))
      solution).
    assert (ResidualFixed : hm_subst_fixes p residual).
    { intros x X. unfold residual. rewrite type_subst_assign_var.
      destruct (in_dec Nat.eq_dec x xs) as [Y|Y]; [|now apply SolutionFixed].
      apply hm_w_work_flex_spec in Y. tauto. }
    exists residual. split; [exact ResidualFixed|]. intros x.
    destruct (in_dec Nat.eq_dec x xs) as [X|X].
    + specialize (F (x, 0) (hm_w_flex_below p work x X)).
      change (hm_w_encode p (type_subst solution (TVar x)) =
        Terms.subst_logical delta (sigma (x, 0))) in F.
      rewrite <- (Image x X) in F.
      apply (f_equal hm_w_decode) in F.
      rewrite hm_w_decode_encode in F. rewrite F.
      apply hm_w_decode_instance.
      * intros y _. apply ResidualFixed.
      * intros y Y NotP. symmetry. unfold residual. rewrite type_subst_assign_var.
        destruct (in_dec Nat.eq_dec y xs) as [InXs|NotXs]; [reflexivity|].
        exfalso. apply NotXs, hm_w_work_flex_spec. split; [eapply Support|];
          eassumption.
    + assert (Identity : type_subst principal (TVar x) = TVar x).
      { unfold principal. cbn [type_subst hm_type_fold hm_subst_leaf].
        now rewrite hm_w_readback_outside. }
      rewrite Identity. unfold residual. rewrite type_subst_assign_var.
      destruct (in_dec Nat.eq_dec x xs); intuition.
Qed.

(** Любая совместная система даёт успешный операционный вывод.
    Завершение и исключение ложного отказа берутся из слоя [Unification]. *)
Theorem hm_w_solver_complete : forall p work solution,
  hm_subst_fixes p solution -> hm_w_equations work solution ->
  exists theta, hm_w_solve p work theta.
Proof.
  intros p work solution Fixed Model.
  set (s := hm_w_unify_start work).
  pose proof (hm_w_start_fresh work) as Fresh.
  assert (N : store_normalizes (store s)) by apply empty_store_normalizes.
  pose proof (hm_w_work_below p work) as Below.
  destruct (unify_terminates (hm_w_encode_work p work) s Fresh N Below)
    as [[out|] Run].
  - destruct (unify_preserves_store_normalization _ _ _ Run Fresh Below N)
      as [_ [_ [OutNormal _]]].
    eexists. exists out. split; [exact Run|]. exists OutNormal. reflexivity.
  - exfalso. eapply (unify_none_excludes_scoped_solution _ _ _
      Run Fresh Below); cycle 1.
    + apply hm_w_runtime_scoped.
    + apply hm_w_runtime_model; eassumption.
    + apply hm_w_start_model.
Qed.

(** Два вывода одного шага дают буквально одну таблицу. Свидетель
    нормализуемости не влияет на выбранную нормальную форму. *)
Theorem hm_w_solver_deterministic : forall p work theta theta',
  hm_w_solve p work theta -> hm_w_solve p work theta' -> theta = theta'.
Proof.
  intros p work theta theta' [out [U [N ->]]] [out' [U' [N' ->]]].
  pose proof (unify_deterministic _ _ _ _ U U') as E. inversion E; subst out'.
  unfold hm_w_readback, subst_assign. f_equal.
  apply map_ext. intros x. f_equal. f_equal.
  eapply normal_deterministic; apply normal_substitution_correct.
Qed.

(** ** Специализация на одном уравнении: законы решателя W *)

(** Успешный шаг W уравнивает два входных типа. *)
Corollary hm_w_unify_sound : forall p a b theta,
  hm_w_unify p a b theta -> type_subst theta a = type_subst theta b.
Proof.
  intros p a b theta U. apply (Forall_inv (proj1 (hm_w_solve_spec _ _ _ U))).
Qed.

(** Успешный шаг W оставляет закреплённые имена неподвижными. *)
Corollary hm_w_unify_fixed : forall p a b theta,
  hm_w_unify p a b theta -> hm_subst_fixes p theta.
Proof.
  intros p a b theta U. exact (proj1 (proj2 (hm_w_solve_spec _ _ _ U))).
Qed.

(** Каждая запись шага W относится к незакреплённому имени из входных
    типов; в значении этой записи встречаются только входные имена. *)
Corollary hm_w_unify_lookup : forall p a b theta,
  hm_w_unify p a b theta -> forall x t, subst_lookup x theta = Some t ->
  (In x (type_fv a ++ type_fv b) /\ ~ In x p) /\
    incl (type_fv t) (type_fv a ++ type_fv b).
Proof.
  intros p a b theta U x t Lookup.
  destruct (hm_w_solve_spec _ _ _ U) as [_ [_ [Support _]]].
  destruct (Support x t Lookup) as [X T].
  apply hm_w_work_flex_spec in X.
  cbn [hm_equations_fv flat_map fst snd] in X, T.
  now rewrite app_nil_r in X, T.
Qed.

(** Шаг W не вводит новых имён ни в одном образе переменной. *)
Corollary hm_w_unify_support : forall p a b theta,
  hm_w_unify p a b theta ->
  forall x y, In y (type_fv (type_subst theta (TVar x))) ->
    y = x \/ In y (type_fv a ++ type_fv b).
Proof.
  intros p a b theta U x y. cbn [type_subst hm_type_fold hm_subst_leaf].
  destruct (subst_lookup x theta) as [t|] eqn:Lookup.
  - intros Y. right. apply (proj2 (hm_w_unify_lookup _ _ _ _ U _ _ Lookup)).
    exact Y.
  - simpl. intros [->|[]]. auto.
Qed.

(** На имени вне входных типов шаг W действует тождественно. *)
Corollary hm_w_unify_outside : forall p a b theta,
  hm_w_unify p a b theta -> forall x, ~ In x (type_fv a ++ type_fv b) ->
  type_subst theta (TVar x) = TVar x.
Proof.
  intros p a b theta U x X. cbn [type_subst hm_type_fold hm_subst_leaf].
  destruct (subst_lookup x theta) as [t|] eqn:Lookup; [|reflexivity].
  apply hm_w_unify_lookup with (x := x) (t := t) in U; tauto.
Qed.

(** Один и тот же остаток факторизует модель шага W на всех именах,
    включая произвольный конечный набор внешних портов. *)
Corollary hm_w_unify_factor : forall p a b theta,
  hm_w_unify p a b theta ->
  forall solution, hm_subst_fixes p solution ->
    type_subst solution a = type_subst solution b ->
    exists residual, hm_subst_fixes p residual /\
      forall x, type_subst solution (TVar x) =
        type_subst residual (type_subst theta (TVar x)).
Proof.
  intros p a b theta U solution Fixed Model.
  destruct (hm_w_solve_spec _ _ _ U) as [_ [_ [_ Factor]]].
  apply Factor; [exact Fixed|]. repeat constructor. exact Model.
Qed.

(** Модель с закреплёнными именами гарантирует успешный шаг W. *)
Corollary hm_w_unify_complete : forall p a b solution,
  hm_subst_fixes p solution ->
  type_subst solution a = type_subst solution b ->
  exists theta, hm_w_unify p a b theta.
Proof.
  intros p a b solution Fixed Model.
  apply (hm_w_solver_complete p [(a,b)] solution); [exact Fixed|].
  repeat constructor. exact Model.
Qed.

(** Ответ шага W однозначен как конечная таблица. *)
Corollary hm_w_unify_deterministic : forall p a b theta theta',
  hm_w_unify p a b theta -> hm_w_unify p a b theta' -> theta = theta'.
Proof.
  intros p a b theta theta' U U'.
  eapply hm_w_solver_deterministic; eassumption.
Qed.

(** Операционный унификатор удовлетворяет всем требованиям W. *)
Lemma hm_w_unify_laws : hm_w_solver_laws hm_w_unify.
Proof.
  constructor.
  - exact hm_w_unify_sound.
  - exact hm_w_unify_fixed.
  - exact hm_w_unify_support.
  - exact hm_w_unify_outside.
  - exact hm_w_unify_factor.
  - exact hm_w_unify_complete.
  - exact hm_w_unify_deterministic.
Qed.

(** ** Вычислимый решатель и смысл отказа *)

(** Сертифицированный вычислитель унификации термов реализует правила
    [unify], включая понижение [Lower]. Это не поиск целей [Rule].
    При отказе возвращается [None], при успехе читается конечная таблица
    из нормальной подстановки полученного хранилища. *)
Definition hm_w_solve_result (p : list nat) (work : list (hm_type * hm_type)) :
    option hm_subst.
Proof.
  set (s := hm_w_unify_start work).
  pose proof (hm_w_start_fresh work) as Fresh.
  pose proof empty_store_normalizes as Normalizes.
  pose proof (hm_w_work_below p work) as Below.
  destruct (unify_terminates (hm_w_encode_work p work) s Fresh Normalizes
    Below) as [[out|] Run]; [|exact None].
  pose proof (unify_preserves_store_normalization _ _ _ Run Fresh Below
    Normalizes) as Preserved.
  exact (Some (hm_w_readback p work (normal_substitution (store out)
    (proj1 (proj2 (proj2 Preserved)))))).
Defined.

(** Успех функции равносилен операционному отношению. *)
Theorem hm_w_solve_result_spec : forall p work theta,
  hm_w_solve_result p work = Some theta <-> hm_w_solve p work theta.
Proof.
  intros p work theta. unfold hm_w_solve_result. cbn zeta.
  destruct (unify_terminates _ _ _ _ _) as [[out|] Run].
  - match goal with
    | |- Some ?computed = Some _ <-> _ =>
        assert (Solved : hm_w_solve p work computed)
          by (exists out; split; [exact Run|eexists; reflexivity])
    end.
    split.
    + intros E. inversion E; subst. exact Solved.
    + intros U. f_equal. eapply hm_w_solver_deterministic; eassumption.
  - split; [discriminate|].
    intros [out [U _]]. pose proof (unify_deterministic _ _ _ _ Run U).
    discriminate.
Qed.

(** Вычислительная версия частного шага W с одним уравнением. *)
Definition hm_w_unify_result p a b : option hm_subst :=
  hm_w_solve_result p [(a,b)].

(** Вычислительный ответ и операционный шаг W совпадают. *)
Corollary hm_w_unify_result_spec : forall p a b theta,
  hm_w_unify_result p a b = Some theta <-> hm_w_unify p a b theta.
Proof. intros; apply hm_w_solve_result_spec. Qed.

(** Отказ означает отсутствие унификатора, фиксирующего закреплённые имена,
    и наоборот. *)
Corollary hm_w_unify_result_none : forall p a b,
  hm_w_unify_result p a b = None <->
  ~ exists theta, hm_subst_fixes p theta /\
    type_subst theta a = type_subst theta b.
Proof.
  intros p a b. split.
  - intros Fail [theta [Fixed Model]].
    destruct (hm_w_unify_complete _ _ _ _ Fixed Model) as [s Run].
    apply hm_w_unify_result_spec in Run. congruence.
  - intros NoModel. destruct (hm_w_unify_result p a b) as [s|] eqn:E;
      [|reflexivity].
    exfalso. apply hm_w_unify_result_spec in E. apply NoModel.
    exists s. split; eauto using hm_w_unify_fixed, hm_w_unify_sound.
Qed.
