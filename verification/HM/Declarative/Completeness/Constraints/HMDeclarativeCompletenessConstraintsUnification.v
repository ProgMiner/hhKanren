From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Unification.Unification HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeTypeEncoding HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecode
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeInstance
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRelative
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsPrincipal.

(** * Принципиальные решения конечных уравнений HM

    Уравнения самих декларативных монотипов переводятся на нулевой
    уровень FOHH. Сортированное решение декодируется обратно; это
    используется для построения общей декларативной схемы, а не
    для сортировки вычисляемых ответов программы. *)

(** Все декларативные имена кодируются логическими переменными уровня ноль. *)
Definition hm_unify_names (x : nat) : variable := (x, 0).

(** Кодирование имён уровня ноль инъективно. *)
Lemma hm_unify_names_injective : forall x y,
  hm_unify_names x = hm_unify_names y -> x = y.
Proof. intros x y E. now injection E. Qed.

(** Каждый код монотипа допустим на уровне ноль. *)
Lemma hm_unify_code_scoped : forall t,
  scoped_term 0 (encode_type hm_unify_names t).
Proof.
  induction t; simpl; try lia; try exact I;
    unfold tarrow, tpair in *; simpl; auto.
Qed.

(** Сортированный допустимый на нуле терм декодируется без расширения
    отображения имён: каждый его логический лист имеет уровень ноль. *)
Lemma hm_unify_decode_level_zero : forall t,
  hm_type_code (fun _ => False) t -> scoped_term 0 t ->
  exists a, encode_type hm_unify_names a = t.
Proof.
  intros t Sorted Scope. apply hm_decl_decode_sorted_type; [exact Sorted|].
  intros [i l] Occ. exists i. unfold hm_unify_names.
  pose proof (occurs_scoped t 0 (i, l) Scope Occ) as Level.
  simpl in Level. f_equal. lia.
Qed.

(** Конечная подстановка HM интерпретируется во всей алгебре FOHH:
    на нулевом уровне применяются образы HM, прочие имена неподвижны. *)
Definition hm_unify_runtime_subst (theta : hm_subst) (v : variable) :
    runtime_term :=
  if Nat.eqb (snd v) 0
  then encode_type hm_unify_names (type_subst theta (TVar (fst v)))
  else LVar v.

(** Полученная FOHH-подстановка допустима на всех уровнях. *)
Lemma hm_unify_runtime_scoped : forall theta,
  scoped_instance (hm_unify_runtime_subst theta).
Proof.
  intros theta [i l]. unfold hm_unify_runtime_subst. simpl.
  destruct (Nat.eqb l 0) eqn:E.
  - apply Nat.eqb_eq in E. subst l. apply hm_unify_code_scoped.
  - simpl. lia.
Qed.

(** Интерпретация коммутирует с применением конечной подстановки HM. *)
Lemma hm_unify_runtime_commutes : forall theta t,
  Terms.instance (hm_unify_runtime_subst theta) (encode_type hm_unify_names t) =
    encode_type hm_unify_names (type_subst theta t).
Proof.
  intros theta t. apply hm_decl_type_subst_encoded_agree.
  intros x _. unfold hm_unify_runtime_subst, hm_unify_names. reflexivity.
Qed.

(** Конечная система HM переводится в буквальный список типовых FOHH
    уравнений без дополнительных тегов выражений или окружений. *)
Definition hm_unify_encode_work (work : list (hm_type * hm_type)) :
    list equation :=
  map (fun ab => (encode_type hm_unify_names (fst ab),
                  encode_type hm_unify_names (snd ab))) work.

(** Модель HM является scoped-моделью её кодирования и наоборот для
    фиксированной интерпретации конечной подстановки. *)
Lemma hm_unify_encode_model : forall work theta,
  Forall (fun ab => type_subst theta (fst ab) = type_subst theta (snd ab))
    work <->
  equations_model (hm_unify_runtime_subst theta) (hm_unify_encode_work work).
Proof.
  intros work theta. unfold equations_model, hm_unify_encode_work.
  rewrite Forall_map.
  split; intros H; apply Forall_forall; intros [a b] Member;
    apply Forall_forall with (x := (a, b)) in H; [|exact Member| |exact Member].
  - change (Terms.instance (hm_unify_runtime_subst theta)
      (encode_type hm_unify_names a) =
      Terms.instance (hm_unify_runtime_subst theta)
      (encode_type hm_unify_names b)).
    rewrite !hm_unify_runtime_commutes. simpl in H. now rewrite H.
  - change (Terms.instance (hm_unify_runtime_subst theta)
      (encode_type hm_unify_names a) =
      Terms.instance (hm_unify_runtime_subst theta)
      (encode_type hm_unify_names b)) in H.
    rewrite !hm_unify_runtime_commutes in H. simpl.
    eapply encode_type_injective; [apply hm_unify_names_injective|exact H].
Qed.

(** Типовые уравнения после кодирования сортированы независимо от их
    разрешимости. *)
Lemma hm_unify_encode_work_sorted : forall work,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) (hm_unify_encode_work work).
Proof.
  intros work. unfold hm_unify_encode_work. apply Forall_forall.
  intros [a b] Member. apply in_map_iff in Member as [[x y] [E _]].
  simpl in E. inversion E; subst. split; apply encode_type_sorted.
Qed.

(** Совместная конечная система HM имеет сортированное scoped-решение
    FOHH, через которое факторизуется каждая конечная HM-подстановка.
    На всех старых именах нулевого уровня решение уже декодируется в HM;
    остальные уровни по-прежнему учитываются исходной факторизацией. *)
Theorem hm_unify_encoded_principal :
  forall work base,
  (exists theta,
    Forall (fun ab => type_subst theta (fst ab) = type_subst theta (snd ab))
      work) ->
  exists bound sigma,
    base <= bound /\ scoped_instance sigma /\
    equations_model sigma (hm_unify_encode_work work) /\
    (forall x, x < bound ->
      exists t, encode_type hm_unify_names t = sigma (hm_unify_names x)) /\
    (forall theta,
      Forall (fun ab => type_subst theta (fst ab) = type_subst theta (snd ab))
        work ->
      exists delta, scoped_instance delta /\
        forall v, fst v < bound ->
          hm_unify_runtime_subst theta v = Terms.instance delta (sigma v)).
Proof.
  intros work base [theta Model].
  destruct (hm_decl_empty_store_sorted_principal (hm_unify_encode_work work) base
    (hm_unify_encode_work_sorted work)
    ltac:(exists (hm_unify_runtime_subst theta); split;
      [apply hm_unify_runtime_scoped|now apply hm_unify_encode_model]))
    as [bound [out [sigma [Above [_ [Scoped [Equations [Sorted Principal]]]]]]]].
  exists bound, sigma. split; [exact Above|]. split; [exact Scoped|].
  split; [exact Equations|]. split.
  - intros x X. apply hm_unify_decode_level_zero.
    + apply Sorted. exact X.
    + exact (Scoped (hm_unify_names x)).
  - intros solution Solution.
    destruct (Principal (hm_unify_runtime_subst solution)
      (hm_unify_runtime_scoped solution)
      (proj1 (hm_unify_encode_model work solution) Solution))
      as [delta [D [_ Factor]]].
    exists delta. auto.
Qed.

(** Значения конечной старой области FOHH собираются в одну конечную
    подстановку HM; все уровни используемых здесь имён равны нулю. *)
Lemma hm_unify_collect_principal : forall bound sigma,
  (forall x, x < bound ->
    exists t, encode_type hm_unify_names t = sigma (hm_unify_names x)) ->
  exists theta,
    forall x, x < bound ->
      sigma (hm_unify_names x) =
        encode_type hm_unify_names (type_subst theta (TVar x)).
Proof.
  intros bound sigma Decode.
  destruct (hm_decl_finite_decoded_substitution (encode_type hm_unify_names)
    (fun x => sigma (hm_unify_names x)) (seq 0 bound))
    as [theta [Present _]].
  { intros x X. apply Decode. apply in_seq in X. lia. }
  exists theta. intros x X.
  destruct (Present x ltac:(apply in_seq; lia)) as [t [Lookup Equal]].
  simpl. rewrite Lookup. symmetry. exact Equal.
Qed.

(** Если FOHH-остаток факторизует закодированные HM-образы на конечной
    области, его реально используемые типовые листья можно собрать в одну
    конечную HM-подстановку. Остаток вне этой конечной поддержки произволен. *)
Lemma hm_unify_factor_decodes :
  forall bound sigma principal delta solution,
  (forall x, x < bound ->
    sigma (hm_unify_names x) =
      encode_type hm_unify_names (type_subst principal (TVar x))) ->
  (forall v, fst v < bound ->
    hm_unify_runtime_subst solution v = Terms.instance delta (sigma v)) ->
  exists residual,
    forall x, x < bound ->
      type_subst solution (TVar x) =
        type_subst residual (type_subst principal (TVar x)).
Proof.
  intros bound sigma principal delta solution Images Factor.
  set (support := flat_map
    (fun x => type_fv (type_subst principal (TVar x))) (seq 0 bound)).
  assert (Decode : forall y, In y support ->
    exists t, encode_type hm_unify_names t = delta (hm_unify_names y)).
  { intros y Y. unfold support in Y.
    apply in_flat_map in Y as [x [X Y]]. apply in_seq in X.
    assert (Equal :
      Terms.instance delta
        (encode_type hm_unify_names (type_subst principal (TVar x))) =
      encode_type hm_unify_names (type_subst solution (TVar x))).
    { rewrite <- (Images x ltac:(lia)), <- (Factor (hm_unify_names x) ltac:(simpl; lia)).
      unfold hm_unify_runtime_subst, hm_unify_names. reflexivity. }
    eapply hm_decl_principal_images_encoded_result; eauto. }
  destruct (hm_decl_finite_decoded_substitution (encode_type hm_unify_names)
    (fun x => delta (hm_unify_names x)) support Decode)
    as [residual [Present _]].
  exists residual. intros x X.
  assert (Image : Terms.instance delta
      (encode_type hm_unify_names (type_subst principal (TVar x))) =
      encode_type hm_unify_names
        (type_subst residual (type_subst principal (TVar x)))).
  { apply hm_decl_type_subst_encoded_agree.
    intros y Y. assert (Member : In y support).
    { unfold support. apply in_flat_map. exists x. split.
      - apply in_seq. lia.
      - exact Y. }
    destruct (Present y Member) as [t [Lookup Equal]].
    simpl. rewrite Lookup. symmetry. exact Equal. }
  apply (encode_type_injective hm_unify_names hm_unify_names_injective).
  rewrite <- Image, <- (Images x X), <- (Factor (hm_unify_names x) ltac:(simpl; lia)).
  unfold hm_unify_runtime_subst, hm_unify_names. reflexivity.
Qed.

(** Конечная поддержка декларативной системы содержит свободные имена
    обеих сторон каждого уравнения. *)
Definition hm_unify_work_fv (work : list (hm_type * hm_type)) : list nat :=
  flat_map (fun ab => type_fv (fst ab) ++ type_fv (snd ab)) work.

(** Любое имя стороны любого уравнения входит в общую поддержку системы. *)
Lemma hm_unify_work_fv_member : forall work a b x,
  In (a, b) work -> In x (type_fv a) \/ In x (type_fv b) ->
  In x (hm_unify_work_fv work).
Proof.
  intros work a b x Equation Side. unfold hm_unify_work_fv.
  apply in_flat_map. exists (a, b). simpl. split; [exact Equation|].
  apply in_or_app. exact Side.
Qed.

(** Принципиальное решение конечной совместной системы уравнений HM.
    Результат является конечной HM-подстановкой и сам решает систему.
    Любое другое конечное решение факторизуется через него на всех именах
    ниже единой границы; эта граница покрывает и систему, и произвольную
    заранее заданную конечную область окружения.

    Доказательство использует общую принципиальность FOHH и декодирование
    конечного остатка. Оно не определяет операционный алгоритм вывода типов
    и не предполагает принципиальности декларативной типизации. *)
Theorem hm_unify_finite_principal :
  forall work initial,
  (exists theta,
    Forall (fun ab => type_subst theta (fst ab) = type_subst theta (snd ab))
      work) ->
  exists bound principal,
    initial <= bound /\
    (forall x, In x (hm_unify_work_fv work) -> x < bound) /\
    Forall (fun ab =>
      type_subst principal (fst ab) = type_subst principal (snd ab)) work /\
    (forall solution,
      Forall (fun ab =>
        type_subst solution (fst ab) = type_subst solution (snd ab)) work ->
      exists residual,
        forall x, x < bound ->
          type_subst solution (TVar x) =
            type_subst residual (type_subst principal (TVar x))).
Proof.
  intros work initial HasModel.
  set (base := S (Nat.max initial (names_bound (hm_unify_work_fv work)))).
  destruct (hm_unify_encoded_principal work base HasModel)
    as [bound [sigma [Above [Scoped [Model [Decode Factor]]]]]].
  destruct (hm_unify_collect_principal bound sigma Decode) as [principal Images].
  assert (VarBound : forall x, In x (hm_unify_work_fv work) -> x < bound).
  { intros x X. pose proof (names_bound_spec _ _ X). unfold base in Above. lia. }
  assert (WorkModel : Forall (fun ab =>
    type_subst principal (fst ab) = type_subst principal (snd ab)) work).
  { apply Forall_forall. intros [a b] Equation. simpl.
    assert (E : Terms.instance sigma (encode_type hm_unify_names a) =
                Terms.instance sigma (encode_type hm_unify_names b)).
    { unfold equations_model in Model. apply Forall_forall
        with (x := (encode_type hm_unify_names a, encode_type hm_unify_names b))
        in Model.
      - exact Model.
      - unfold hm_unify_encode_work. apply in_map_iff.
        exists (a, b). simpl. auto. }
    assert (A : Terms.instance sigma (encode_type hm_unify_names a) =
                encode_type hm_unify_names (type_subst principal a)).
    { apply hm_decl_type_subst_encoded_agree. intros x X. apply Images, VarBound.
      eapply hm_unify_work_fv_member; eauto. }
    assert (B : Terms.instance sigma (encode_type hm_unify_names b) =
                encode_type hm_unify_names (type_subst principal b)).
    { apply hm_decl_type_subst_encoded_agree. intros x X. apply Images, VarBound.
      eapply hm_unify_work_fv_member; eauto. }
    rewrite A, B in E.
    eapply encode_type_injective; [exact hm_unify_names_injective|exact E]. }
  exists bound, principal. split; [unfold base in Above; lia|].
  split; [exact VarBound|]. split; [exact WorkModel|].
  intros solution Solution.
  destruct (Factor solution Solution) as [delta [_ Delta]].
  eapply hm_unify_factor_decodes; eauto.
Qed.

(** Принципиальная конечная HM-подстановка относительно закреплённых имён.
    Любая модель, фиксирующая те же имена, имеет один остаток, который тоже
    фиксирует их. Ограничения на остальные образы модели не накладываются. *)
Theorem hm_unify_finite_relative_principal :
  forall work protected initial,
  (exists fixed,
    Forall (fun ab =>
      type_subst fixed (fst ab) = type_subst fixed (snd ab)) work /\
    (forall x, In x protected -> type_subst fixed (TVar x) = TVar x)) ->
  exists bound principal,
    initial <= bound /\
    (forall x, In x (hm_unify_work_fv work ++ protected) -> x < bound) /\
    Forall (fun ab =>
      type_subst principal (fst ab) = type_subst principal (snd ab)) work /\
    (forall x, In x protected ->
      type_subst principal (TVar x) = TVar x) /\
    forall solution,
      Forall (fun ab =>
        type_subst solution (fst ab) = type_subst solution (snd ab)) work ->
      (forall x, In x protected ->
        type_subst solution (TVar x) = TVar x) ->
      exists residual,
        (forall x, In x protected ->
          type_subst residual (TVar x) = TVar x) /\
        (forall x, x < bound ->
          type_subst solution (TVar x) =
            type_subst residual (type_subst principal (TVar x))).
Proof.
  intros work protected initial [fixed [Model Fixed]].
  set (base := S (Nat.max initial
    (names_bound (hm_unify_work_fv work ++ protected)))).
  set (ports := map hm_unify_names protected).
  destruct (hm_decl_relative_empty_above (hm_unify_encode_work work) ports
    (hm_unify_runtime_subst fixed) base (hm_unify_encode_work_sorted work)
    (hm_unify_runtime_scoped fixed)
    (proj1 (hm_unify_encode_model work fixed) Model)
    ltac:(intros v V; unfold ports in V; apply in_map_iff in V;
      destruct V as [x [<- X]];
      change (hm_type_code (fun _ => False)
        (encode_type hm_unify_names (type_subst fixed (TVar x))));
      rewrite (Fixed x X); constructor))
    as [bound [pi [Above [Scoped [Equations [Ports [Sorted Relative]]]]]]].
  assert (Below : forall x, In x (hm_unify_work_fv work ++ protected) ->
    x < bound).
  { intros x X. pose proof (names_bound_spec _ _ X). unfold base in Above. lia. }
  destruct (hm_unify_collect_principal bound pi) as [principal Images].
  { intros x X. apply hm_unify_decode_level_zero.
    - apply Sorted. exact X.
    - exact (Scoped (hm_unify_names x)). }
  assert (PrincipalFixed : forall x, In x protected ->
    type_subst principal (TVar x) = TVar x).
  { intros x X. apply (encode_type_injective hm_unify_names
      hm_unify_names_injective).
    rewrite <- (Images x ltac:(apply Below, in_or_app; now right)).
    destruct (Ports (hm_unify_names x)) as [_ E].
    - unfold ports. now apply in_map.
    - rewrite E.
      change (encode_type hm_unify_names (type_subst fixed (TVar x)) =
        encode_type hm_unify_names (TVar x)).
      now rewrite (Fixed x X). }
  assert (WorkModel : Forall (fun ab =>
    type_subst principal (fst ab) = type_subst principal (snd ab)) work).
  { apply Forall_forall. intros [a b] Equation. simpl.
    assert (E : Terms.instance pi (encode_type hm_unify_names a) =
                Terms.instance pi (encode_type hm_unify_names b)).
    { unfold equations_model in Equations. apply Forall_forall
        with (x := (encode_type hm_unify_names a, encode_type hm_unify_names b))
        in Equations.
      - exact Equations.
      - unfold hm_unify_encode_work. apply in_map_iff.
        exists (a, b). simpl. auto. }
    assert (Agree : forall t,
      (forall x, In x (type_fv t) -> In x (hm_unify_work_fv work)) ->
      Terms.instance pi (encode_type hm_unify_names t) =
      encode_type hm_unify_names (type_subst principal t)).
    { intros t Support. apply hm_decl_type_subst_encoded_agree.
      intros x X. apply Images, Below, in_or_app. left. now apply Support. }
    rewrite (Agree a), (Agree b) in E.
    - eapply encode_type_injective; [exact hm_unify_names_injective|exact E].
    - intros x X. eapply hm_unify_work_fv_member; eauto.
    - intros x X. eapply hm_unify_work_fv_member; eauto. }
  exists bound, principal. split; [unfold base in Above; lia|].
  split; [exact Below|]. split; [exact WorkModel|].
  split; [exact PrincipalFixed|].
  intros solution Solution SolutionFixed.
  destruct (Relative (hm_unify_runtime_subst solution)
    (hm_unify_runtime_scoped solution)
    (proj1 (hm_unify_encode_model work solution) Solution))
    as [delta [_ Factor]].
  { intros v V. unfold ports in V. apply in_map_iff in V as [x [<- X]].
    change (encode_type hm_unify_names (type_subst solution (TVar x)) =
      encode_type hm_unify_names (type_subst fixed (TVar x))).
    now rewrite (Fixed x X), (SolutionFixed x X). }
  destruct (hm_unify_factor_decodes bound pi principal delta solution Images Factor)
    as [residual Residual].
  exists residual. split; [|exact Residual].
  intros x X. specialize (Residual x ltac:(apply Below, in_or_app; now right)).
  rewrite (SolutionFixed x X), (PrincipalFixed x X) in Residual.
  symmetry. exact Residual.
Qed.

(** Поточечная факторизация на конечной области переносится на любой
    монотип, все свободные имена которого находятся в этой области. Это
    позволяет одной подстановкой согласовывать тип результата и конечное
    семейство мономорфных параметров окружения. *)
Lemma hm_unify_factor_type :
  forall t bound solution principal residual,
  (forall x, x < bound ->
    type_subst solution (TVar x) =
      type_subst residual (type_subst principal (TVar x))) ->
  (forall x, In x (type_fv t) -> x < bound) ->
  type_subst solution t = type_subst residual (type_subst principal t).
Proof.
  intros t. induction t; intros bound solution principal residual Factor Below;
    simpl in *.
  - apply Factor. apply Below. now left.
  - reflexivity.
  - reflexivity.
  - f_equal.
    + apply IHt1 with (bound := bound); auto.
      intros x X. apply Below, in_or_app. now left.
    + apply IHt2 with (bound := bound); auto.
      intros x X. apply Below, in_or_app. now right.
  - f_equal.
    + apply IHt1 with (bound := bound); auto.
      intros x X. apply Below, in_or_app. now left.
    + apply IHt2 with (bound := bound); auto.
      intros x X. apply Below, in_or_app. now right.
Qed.

(** У одного принципиального решения общий остаток факторизует целый
    конечный вектор типов, включая параметры Γ и тип результата. *)
Corollary hm_unify_finite_principal_vector :
  forall work initial,
  (exists theta,
    Forall (fun ab => type_subst theta (fst ab) = type_subst theta (snd ab))
      work) ->
  exists bound principal,
    initial <= bound /\
    Forall (fun ab =>
      type_subst principal (fst ab) = type_subst principal (snd ab)) work /\
    (forall solution,
      Forall (fun ab =>
        type_subst solution (fst ab) = type_subst solution (snd ab)) work ->
      exists residual,
        forall t, (forall x, In x (type_fv t) -> x < bound) ->
          type_subst solution t =
            type_subst residual (type_subst principal t)).
Proof.
  intros work initial Model.
  destruct (hm_unify_finite_principal work initial Model)
    as [bound [principal [Above [_ [Equations Factor]]]]].
  exists bound, principal. split; [exact Above|]. split; [exact Equations|].
  intros solution Solution.
  destruct (Factor solution Solution) as [residual F].
  exists residual. intros t Below. eapply hm_unify_factor_type; eauto.
Qed.

(** Одна факторизация одновременно охватывает все свободные параметры Γ
    и заданный результат. Связанные имена схем не считаются свободными;
    перенос самих полиморфных схем остаётся отдельной задачей. *)
Corollary hm_unify_principal_context_ports :
  forall g result work,
  (exists theta,
    Forall (fun ab => type_subst theta (fst ab) = type_subst theta (snd ab))
      work) ->
  exists principal,
    Forall (fun ab =>
      type_subst principal (fst ab) = type_subst principal (snd ab)) work /\
    (forall solution,
      Forall (fun ab =>
        type_subst solution (fst ab) = type_subst solution (snd ab)) work ->
      exists residual,
        (forall x, In x (env_fv g) ->
          type_subst solution (TVar x) =
            type_subst residual (type_subst principal (TVar x))) /\
        type_subst solution result =
          type_subst residual (type_subst principal result)).
Proof.
  intros g result work HasModel.
  set (initial := S (names_bound (env_fv g ++ type_fv result))).
  destruct (hm_unify_finite_principal_vector work initial HasModel)
    as [bound [principal [Above [Equations Factor]]]].
  exists principal. split; [exact Equations|].
  intros solution Solution. destruct (Factor solution Solution) as [residual F].
  exists residual. split.
  - intros x X. apply F. intros y Y. simpl in Y. destruct Y as [E|[]]. subst y.
    pose proof (names_bound_spec (env_fv g ++ type_fv result) x
      ltac:(apply in_or_app; now left)). unfold initial in Above. lia.
  - apply F. intros x X.
    pose proof (names_bound_spec (env_fv g ++ type_fv result) x
      ltac:(apply in_or_app; now right)). unfold initial in Above. lia.
Qed.
