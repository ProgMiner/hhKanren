From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Unification.UnificationSoundness Unification.UnificationCompleteness
  Unification.UnificationTermination HM.Constraints.HMConstraintsPrincipalSolution
  Rule.Reduction.Symbolic.RuleReductionSymbolicMGU
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.Preparation.RulePreparationSymbolicInterface.

Module SI := RulePreparationSymbolicInterface.

(** * Условный принципиальный вход индексированного правила

    Нормализация уравнений подставляет канонический вход; унификация
    полученной системы даёт композицию входа с решением. Совместная
    scoped-модель и её поглощение входа остаются гипотезами, а не следуют
    только из конечности системы. Этот переход сам по себе не строит
    вывод запроса и не утверждает теорему о типизации HM. *)

(** Одновременное применение фиксированного входа к обеим сторонам
    каждого уравнения конечной системы. *)
Definition hm_local_normalize_work (alpha : variable -> runtime_term)
    (work : list equation) : list equation :=
  map (fun ab => (instance alpha (fst ab), instance alpha (snd ab))) work.

(** Модель нормализованной системы в точности соответствует модели
    исходной системы при композиции оценок. Все runtime-термы, включая
    произвольные конструкторы и уровни, рассматриваются без ограничений. *)
Lemma hm_local_normalized_model_compose :
    forall work alpha sigma,
    equations_model sigma (hm_local_normalize_work alpha work) <->
    equations_model (fun x => instance sigma (alpha x)) work.
Proof.
  intros work alpha sigma. induction work as [|[a b] work IH].
  - split; intros; constructor.
  - split; intros H.
    + change (Forall (fun ab => instance sigma (fst ab) = instance sigma (snd ab))
        ((instance alpha a, instance alpha b) ::
        hm_local_normalize_work alpha work)) in H.
      inversion H as [|? ? Head Tail]; subst.
      constructor.
      * simpl in *. now rewrite <- !instance_compose.
      * now apply IH.
    + change (Forall (fun ab =>
        instance (fun x => instance sigma (alpha x)) (fst ab) =
        instance (fun x => instance sigma (alpha x)) (snd ab))
        ((a, b) :: work)) in H.
      inversion H as [|? ? Head Tail]; subst.
      change (Forall (fun ab => instance sigma (fst ab) = instance sigma (snd ab))
        ((instance alpha a, instance alpha b) ::
        hm_local_normalize_work alpha work)).
      constructor.
      * simpl in *. now rewrite !instance_compose.
      * now apply IH.
Qed.

(** Модель исходной системы, глобально поглощающая [alpha], решает и
    нормализованную систему. Её образы не обязаны быть ограниченными по ID. *)
Lemma hm_local_absorbing_model_normalized :
    forall work alpha model,
    guided_absorbs model alpha ->
    equations_model model work ->
    equations_model model (hm_local_normalize_work alpha work).
Proof.
  intros work alpha model Abs Model.
  unfold equations_model, hm_local_normalize_work in *.
  apply Forall_forall. intros [a b] Member.
  apply in_map_iff in Member. destruct Member as [[x y] [Equal InWork]].
  simpl in Equal. inversion Equal; subst a b.
  apply Forall_forall with (x := (x, y)) in Model; [|exact InWork].
  simpl in *. rewrite !(symbolic_satisfies_instance alpha model Abs).
  exact Model.
Qed.

(** Каждый конечный runtime-терм имеет конечную границу идентификаторов;
    это относится ко всей алгебре FOHH, а не только к типам HM. *)
Lemma hm_local_runtime_has_bound :
    forall t : runtime_term, exists limit, ids_below limit t.
Proof.
  induction t as [x|x|x|c|a [na A] b [nb B]].
  - exists (S (fst x)). unfold ids_below. simpl. intros i [E|[]]. lia.
  - exists (S (fst x)). unfold ids_below. simpl. intros i [E|[]]. lia.
  - destruct x.
  - exists 0. unfold ids_below. simpl. intros i [].
  - exists (Nat.max na nb). unfold ids_below in *.
    simpl. intros i Member. apply in_app_or in Member.
    destruct Member; [specialize (A i H)|specialize (B i H)]; lia.
Qed.

(** Конечная система и заранее заданная граница допускают общую большую
    границу; это свойство синтаксиса не предполагает существования модели. *)
Lemma hm_local_equations_choose_bound :
    forall work base, exists limit,
      base <= limit /\ equations_below limit work.
Proof.
  induction work as [|[a b] work IH]; intros base.
  - exists base. split; [lia|constructor].
  - destruct (hm_local_runtime_has_bound a) as [na A].
    destruct (hm_local_runtime_has_bound b) as [nb B].
    destruct (IH (Nat.max base (Nat.max na nb))) as [limit [Bound Work]].
    exists limit. split; [lia|]. constructor; [|exact Work].
    split.
    + eapply (ids_below_mono na limit); [lia|exact A].
    + eapply (ids_below_mono nb limit); [lia|exact B].
Qed.

(** Если граница системы не меньше границы входа и выделенных имён, образы
    всех имён ниже неё ограничены этой границей. Каноничность фиксирует
    имена за старой границей; значения внешней модели не ограничиваются. *)
Lemma hm_local_canonical_images_below :
    forall old limit alpha,
    old <= limit -> symbolic_canonical_shape old alpha ->
    forall x, fst x < limit -> ids_below limit (alpha x).
Proof.
  intros old limit alpha Old [_ [Below [Fresh _]]] x X.
  destruct (Nat.lt_ge_cases (fst x) old) as [Earlier|Later].
  - eapply ids_below_mono; [exact Old|now apply Below].
  - rewrite Fresh by exact Later.
    unfold ids_below. simpl. intros i [Equal|[]]. subst. exact X.
Qed.

(** Можно совместно ограничить конечные уравнения и образы всех имён
    ниже [old + n] для канонического входа, независимо от уровней имён. *)
Theorem hm_local_choose_constraint_bound :
    forall work old n alpha,
    symbolic_canonical_shape old alpha ->
    exists limit,
      old + n <= limit /\ equations_below limit work /\
      forall x, fst x < old + n -> ids_below limit (alpha x).
Proof.
  intros work old n alpha Canon.
  destruct (hm_local_equations_choose_bound work (old + n))
    as [limit [Bound Work]].
  exists limit. split; [exact Bound|]. split; [exact Work|].
  intros x X.
  apply (hm_local_canonical_images_below old limit alpha); auto; lia.
Qed.

(** Композиция произвольной подстановки с каноническим входом поглощает
    этот вход глобально; используется идемпотентность [alpha], не равенство
    функций и не ограничение образов внешней модели. *)
Lemma hm_local_compose_absorbs_input :
    forall old alpha sigma,
    symbolic_canonical_shape old alpha ->
    guided_absorbs (fun x => instance sigma (alpha x)) alpha.
Proof.
  intros old alpha sigma [_ [_ [_ Idem]]] x.
  rewrite <- instance_compose. now rewrite Idem.
Qed.

(** Если одна остаточная оценка факторизует модель на границе поддержки
    входа, то она факторизует эту же модель через [sigma ∘ alpha] для
    всех заданных старых имён и всех уровней. *)
Lemma hm_local_compose_factor :
    forall old limit alpha sigma rho delta,
    old <= limit ->
    symbolic_canonical_shape old alpha ->
    guided_absorbs rho alpha ->
    (forall x, fst x < limit -> rho x = instance delta (sigma x)) ->
    SI.symbolic_factor limit rho
      (fun x => instance sigma (alpha x)) delta.
Proof.
  intros old limit alpha sigma rho delta Old Canon Abs Factor x X.
  rewrite instance_compose.
  rewrite <- (instance_same_below limit rho
    (fun y => instance delta (sigma y)) (alpha x)).
  - apply Abs.
  - exact (hm_local_canonical_images_below old limit alpha Old Canon x X).
  - exact Factor.
Qed.

(** Условный мост от конечной совместной системы к принципиальному входу
    [pi = sigma ∘ alpha]. Свидетель совместной scoped-модели [rho] задан
    явно; наличие модели из HM-вывода и восстановление [Q pi] являются
    отдельными обязательствами, не скрытыми в этой теореме.

    Граница исходного состояния покрывает [old + n] и конечную систему;
    ограничения на идентификаторы внутри образов [rho] не требуются. *)
Theorem hm_local_finite_principal_input :
    forall work s old n alpha rho,
    old + n <= next_id s ->
    symbolic_canonical_shape old alpha ->
    guided_absorbs rho alpha ->
    fresh_state s -> equations_below (next_id s) work ->
    scoped_store (store s) -> store_normalizes (store s) ->
    scoped_instance rho -> store_model rho (store s) ->
    equations_model rho work ->
    exists out sigma delta pi,
      unify work s (Some out) /\
      scoped_instance sigma /\ store_model sigma (store out) /\
      store_model sigma (store s) /\ equations_model sigma work /\
      scoped_instance delta /\ store_model delta (store out) /\
      scoped_instance pi /\ guided_absorbs pi alpha /\
      SI.symbolic_factor (old + n) rho pi delta /\
      (forall x, pi x = instance sigma (alpha x)) /\
      (forall model, store_model model (store s) -> scoped_instance model ->
        equations_model model work ->
        exists residual, scoped_instance residual /\ store_model residual (store out) /\
          forall x, fst x < next_id s ->
            model x = instance residual (sigma x)) /\
      (forall model, store_model model (store s) -> scoped_instance model ->
        equations_model model work -> guided_absorbs model alpha ->
        exists residual, scoped_instance residual /\ store_model residual (store out) /\
          SI.symbolic_factor (old + n) model pi residual).
Proof.
  intros work s old n alpha rho Limit Canon Abs Fresh Below Scope Normal
    Scoped Model Equations.
  destruct (hm_finite_constraints_scoped_principal work s Fresh Below Scope
    Normal ltac:(exists rho; auto))
    as (out & sigma & Run & SigmaScoped & SigmaOut & SigmaIn & SigmaEq & Principal).
  destruct (Principal rho Model Scoped Equations)
    as (delta & DeltaScoped & DeltaOut & Factor).
  exists out, sigma, delta, (fun x => instance sigma (alpha x)).
  split; [exact Run|].
  split; [exact SigmaScoped|].
  split; [exact SigmaOut|].
  split; [exact SigmaIn|].
  split; [exact SigmaEq|].
  split; [exact DeltaScoped|].
  split; [exact DeltaOut|].
  split.
  - apply scoped_instance_compose; [exact SigmaScoped|exact (proj1 Canon)].
  - split; [now apply hm_local_compose_absorbs_input with (old := old)|].
    split.
    + intros x X.
      eapply (hm_local_compose_factor old (next_id s) alpha sigma rho delta);
        eauto; lia.
    + split; [reflexivity|]. split; [exact Principal|].
      intros model Model' Scoped' Equations' Abs'.
      destruct (Principal model Model' Scoped' Equations')
        as (residual & ResidualScoped & ResidualOut & ModelFactor).
      exists residual. split; [exact ResidualScoped|].
      split; [exact ResidualOut|]. intros x X.
      eapply (hm_local_compose_factor old (next_id s) alpha sigma model residual);
        eauto; lia.
Qed.

(** Принципиальный вход для нормализованной системы решает исходную
    систему, а всякая её scoped-модель, поглощающая [alpha] и моделирующая
    исходное хранилище, факторизуется через тот же [pi] до [old+n].
    Предпосылка модели [rho] явно задаёт условную границу с извлечением. *)
Theorem hm_local_normalized_principal_input :
    forall work s old n alpha rho,
    old + n <= next_id s ->
    symbolic_canonical_shape old alpha -> guided_absorbs rho alpha ->
    fresh_state s ->
    equations_below (next_id s) (hm_local_normalize_work alpha work) ->
    scoped_store (store s) -> store_normalizes (store s) ->
    scoped_instance rho -> store_model rho (store s) ->
    equations_model rho work ->
    exists out sigma delta pi,
      unify (hm_local_normalize_work alpha work) s (Some out) /\
      scoped_instance sigma /\ scoped_instance delta /\ scoped_instance pi /\
      guided_absorbs pi alpha /\ SI.symbolic_factor (old + n) rho pi delta /\
      (forall x, pi x = instance sigma (alpha x)) /\
      equations_model pi work /\
      (forall model, store_model model (store s) -> scoped_instance model ->
        guided_absorbs model alpha -> equations_model model work ->
        exists residual, scoped_instance residual /\ store_model residual (store out) /\
          SI.symbolic_factor (old + n) model pi residual).
Proof.
  intros work s old n alpha rho Limit Canon Abs Fresh Below Scope Normal
    Scoped Model Equations.
  assert (Normalized : equations_model rho (hm_local_normalize_work alpha work)).
  { now apply hm_local_absorbing_model_normalized. }
  destruct (hm_local_finite_principal_input
    (hm_local_normalize_work alpha work) s old n alpha rho
    Limit Canon Abs Fresh Below Scope Normal Scoped Model Normalized)
    as (out & sigma & delta & pi & Run & SigmaScoped & SigmaOut & SigmaIn &
      SigmaEq & DeltaScoped & DeltaOut & PiScoped & PiAbs & Factor &
      PiDef & Principal & PrincipalInput).
  exists out, sigma, delta, pi.
  split; [exact Run|].
  split; [exact SigmaScoped|].
  split; [exact DeltaScoped|].
  split; [exact PiScoped|].
  split; [exact PiAbs|].
  split; [exact Factor|].
  split; [exact PiDef|].
  split.
  - assert (ModelPi : equations_model (fun x => instance sigma (alpha x)) work).
    { apply (proj1 (hm_local_normalized_model_compose work alpha sigma)).
      exact SigmaEq. }
    unfold equations_model in *.
    eapply Forall_impl; [|exact ModelPi].
    intros [a b] Equal. simpl in *.
    rewrite !(symbolic_runtime_instance_pointwise pi
      (fun x => instance sigma (alpha x)) PiDef).
    exact Equal.
  - intros model Model' Scoped' Abs' Equations'.
    apply PrincipalInput; auto.
    now apply hm_local_absorbing_model_normalized.
Qed.
