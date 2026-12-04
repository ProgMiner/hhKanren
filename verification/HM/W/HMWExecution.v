From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Terms.
Require Import HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.HMDeclarativeTyping
  HM.Declarative.Completeness.HMDeclarativeCompletenessCommon
  HM.W.HMWAlgorithm HM.W.HMWUnification.

(** * Вычислимый алгоритм W в фиксированном окружении

    Реляционные правила W задают успешные шаги при контракте решателя.
    С вычислимым решателем получаем функцию и доказываем соответствие
    её успеха этим правилам. Во внешнем запуске закрепляем свободные
    имена Γ, поэтому главность и точность отказа относятся к тому же Γ,
    а не к его уточнению. Эти результаты не используют поиск Rule. *)

(** ** Вычислитель и его операционная спецификация *)

(** Результат содержит подстановку, тип и новый счётчик. Отказ означает
    неудачу поиска переменной или унификации. Рекурсия идёт по строгим
    подвыражениям; запас шагов исполнителю не передаётся. *)
Fixpoint hm_w_eval (rigid : list nat) (g : hm_env) (e : hm_expr) (n : nat)
    {struct e} : option (hm_subst * hm_type * nat) :=
  match e with
  | EVar x =>
      match nth_error g x with
      | None => None
      | Some sch =>
          let t := hm_w_var_type n sch in Some ([], t, hm_w_next n t)
      end
  | EInt => Some ([], TInt, n)
  | EBool => Some ([], TBool, n)
  | ELam body =>
      match hm_w_eval rigid (mono (TVar n) :: g) body (S n) with
      | None => None
      | Some (s, b, m) => Some (s, TArrow (type_subst s (TVar n)) b, m)
      end
  | EApp f a =>
      match hm_w_eval rigid g f n with
      | None => None
      | Some (s, t, m) =>
          match hm_w_eval rigid (env_subst s g) a m with
          | None => None
          | Some (d, u, k) =>
              match hm_w_unify_result rigid (type_subst d t)
                (TArrow u (TVar k)) with
              | None => None
              | Some w => Some (subst_compose w (subst_compose d s),
                  type_subst w (TVar k), S k)
              end
          end
      end
  | EPair a b =>
      match hm_w_eval rigid g a n with
      | None => None
      | Some (s, t, m) =>
          match hm_w_eval rigid (env_subst s g) b m with
          | None => None
          | Some (d, u, k) => Some (subst_compose d s,
              TPair (type_subst d t) u, k)
          end
      end
  | ELet rhs body =>
      match hm_w_eval rigid g rhs n with
      | None => None
      | Some (s, t, m) =>
          let h := env_subst s g in
          match hm_w_eval rigid (Gen h t :: h) body m with
          | None => None
          | Some (d, u, k) => Some (subst_compose d s, u, k)
          end
      end
  end.

(** Результат [Some (s, t, m)] в точности соответствует успешному
    [hm_w_run] с унификатором [hm_w_unify]: совпадают подстановка, тип
    и итоговый счётчик. *)
Theorem hm_w_eval_spec : forall rigid g e n s t m,
  hm_w_eval rigid g e n = Some (s, t, m) <->
  hm_w_run hm_w_unify rigid g e n s t m.
Proof.
  intros rigid g e n s t m. split.
  - revert g n s t m.
    induction e as [x| | |e IH|f IHf a IHa|a IHa b IHb|a IHa b IHb];
      intros g n s t m R; cbn [hm_w_eval] in R.
    + destruct (nth_error g x) eqn:At; inversion R; subst. now constructor.
    + inversion R; constructor.
    + inversion R; constructor.
    + destruct (hm_w_eval rigid (mono (TVar n) :: g) e (S n))
        as [[[q b] k]|] eqn:Run; inversion R; subst.
      constructor. now apply IH.
    + destruct (hm_w_eval rigid g f n) as [[[q v] j]|] eqn:Fn;
        try discriminate.
      destruct (hm_w_eval rigid (env_subst q g) a j)
        as [[[d u] k]|] eqn:Arg; try discriminate.
      destruct (hm_w_unify_result rigid (type_subst d v)
        (TArrow u (TVar k))) as [w|] eqn:Un; inversion R; subst.
      eapply HMW_App with (s := q) (t := v) (m := j) (d := d)
        (u := u) (k := k) (w := w); [now apply IHf|now apply IHa|].
      now apply hm_w_unify_result_spec.
    + destruct (hm_w_eval rigid g a n) as [[[q v] j]|] eqn:Left;
        try discriminate.
      destruct (hm_w_eval rigid (env_subst q g) b j)
        as [[[d u] k]|] eqn:Right; inversion R; subst.
      eapply HMW_Pair with (s := q) (t := v) (m := j) (d := d);
        [now apply IHa|now apply IHb].
    + destruct (hm_w_eval rigid g a n) as [[[q v] j]|] eqn:Rhs;
        try discriminate.
      destruct (hm_w_eval rigid (Gen (env_subst q g) v :: env_subst q g)
        b j) as [[[d u] k]|] eqn:Body; inversion R; subst.
      eapply HMW_Let with (s := q) (t := v) (m := j) (d := d);
        [now apply IHa|now apply IHb].
  - intro Run. induction Run; cbn [hm_w_eval].
    + now rewrite H.
    + reflexivity.
    + reflexivity.
    + now rewrite IHRun.
    + now rewrite IHRun1, IHRun2, (proj2
        (hm_w_unify_result_spec _ _ _ _) H).
    + now rewrite IHRun1, IHRun2.
    + now rewrite IHRun1, IHRun2.
Qed.

(** ** Начальный запас имён и запуск в фиксированном окружении *)

(** Начальный счётчик строго больше каждого свободного имени Γ. *)
Definition hm_w_initial (g : hm_env) : nat := Utils.open_ids_bound (env_fv g).

(** Стартовое состояние удовлетворяет инварианту запаса и областей. *)
Lemma hm_w_initial_ok : forall g,
  hm_w_ok (env_fv g) g [] (hm_w_initial g).
Proof.
  intros g. unfold hm_w_ok, hm_w_initial. split.
  - intros x X. split; [now apply Utils.open_ids_bound_member|intros []].
  - split.
    + rewrite app_nil_r. exact (fun x X => Utils.open_ids_bound_member _ x X).
    + intros s S. left. intros x X. unfold env_fv.
      apply in_flat_map. exists s. auto.
Qed.

(** Внешний запуск закрепляет все свободные имена Γ; подстановка запуска
    оставляет и само Γ буквально неизменным ([hm_w_run_initial_env]).
    При успехе возвращается только монотип; схема строится через [Gen]. *)
Definition hm_w_infer (g : hm_env) (e : hm_expr) : option hm_type :=
  match hm_w_eval (env_fv g) g e (hm_w_initial g) with
  | None => None
  | Some (_, t, _) => Some t
  end.

(** Результат внешнего запуска совпадает с типом операционного вывода. *)
Lemma hm_w_infer_spec : forall g e t,
  hm_w_infer g e = Some t <->
  exists s m, hm_w_run hm_w_unify (env_fv g) g e (hm_w_initial g) s t m.
Proof.
  intros g e t. unfold hm_w_infer. split.
  - destruct (hm_w_eval (env_fv g) g e (hm_w_initial g))
      as [[[s u] m]|] eqn:R; [|discriminate].
    intro Eq. inversion Eq; subst. exists s, m. now apply hm_w_eval_spec.
  - intros [s [m R]]. apply hm_w_eval_spec in R. now rewrite R.
Qed.

(** Жёсткие параметры оставляют внешнее окружение буквально неизменным. *)
Lemma hm_w_run_initial_env : forall g e s t m,
  hm_w_run hm_w_unify (env_fv g) g e (hm_w_initial g) s t m ->
  env_subst s g = g.
Proof.
  intros g e s t m R.
  destruct (hm_w_run_meta _ hm_w_unify_laws _ _ _ _ _ _ _ R []
    (hm_w_initial_ok g)) as [_ _ _ Fixed _ _ Safe _].
  pose proof (hm_decl_factor_env_equal g s [] [] Safe) as Env.
  rewrite !hm_decl_env_subst_empty in Env.
  apply Env. intros x X. rewrite type_subst_empty, type_subst_empty.
  symmetry. now apply Fixed.
Qed.

(** ** Выводимость главного типа и отсутствие типа при отказе *)

(** В исходном Γ выводится именно вычисленный тип, без инстанцирования. *)
Theorem hm_w_infer_sound : forall g e t,
  hm_w_infer g e = Some t -> hm_has_type g e t.
Proof.
  intros g e t R. apply hm_w_infer_spec in R as [s [m Run]].
  rewrite <- (hm_w_run_initial_env _ _ _ _ _ Run).
  exact (hm_w_run_sound _ hm_w_unify_laws _ _ _ _ _ _ _ Run []
    (hm_w_initial_ok g)).
Qed.

(** Декларативный вывод задаёт успешное исполнение с одним остатком,
    фиксирующим свободные имена заданного Γ. *)
Local Lemma hm_w_infer_factor : forall g e u,
  hm_has_type g e u ->
  exists t delta, hm_w_infer g e = Some t /\
    hm_subst_fixes (env_fv g) delta /\ u = type_subst delta t.
Proof.
  intros g e u D.
  destruct (hm_w_run_complete _ hm_w_unify_laws e (env_fv g) g g
    (hm_w_initial g) [] [] u (hm_w_initial_ok g) (hm_w_model_identity g)
    (fun _ _ => eq_refl) D) as [s [t [m [Run [delta [Fixed [_ Eq]]]]]]].
  exists t, delta. split; [|auto].
  apply hm_w_infer_spec. now exists s, m.
Qed.

(** Если выражение типизируется в заданном Γ, W возвращает монотип.
    Заданный декларативный тип не обязан совпадать с ним: он получается
    подстановкой, фиксирующей свободные имена Γ ([hm_w_infer_factor]). *)
Theorem hm_w_infer_complete : forall g e u,
  hm_has_type g e u -> exists t, hm_w_infer g e = Some t.
Proof.
  intros g e u D. destruct (hm_w_infer_factor g e u D) as [t [d [R _]]].
  now exists t.
Qed.

(** Возвращённый W монотип выводим в заданном Γ; любой другой выводимый
    тип есть экземпляр его обобщения в Γ. Этот результат вместе с
    полнотой используется в [HMDeclarativeCompletenessPrincipal];
    сертификат использует ту обёртку, не являясь предпосылкой W. *)
Theorem hm_w_infer_principal : forall g e t,
  hm_w_infer g e = Some t -> hm_decl_principal_type g e t.
Proof.
  intros g e t R. split; [now apply hm_w_infer_sound|].
  intros u D.
  destruct (hm_w_infer_factor g e u D) as [p [d [R' [Fixed Eq]]]].
  assert (p = t) by congruence. subst p.
  set (d' := filter (fun p => negb (existsb (Nat.eqb (fst p)) (env_fv g))) d).
  apply Gen_instance_iff. exists d'. split.
  - intros x X. unfold d'. rewrite subst_lookup_exclude.
    assert (E : existsb (Nat.eqb x) (env_fv g) = true).
    { apply existsb_exists. exists x. now rewrite Nat.eqb_refl. }
    now rewrite E.
  - rewrite Eq. apply hm_decl_type_subst_values_ext. intros x _.
    unfold d'. cbn [type_subst hm_type_fold hm_subst_leaf].
    rewrite subst_lookup_exclude.
    destruct (existsb (Nat.eqb x) (env_fv g)) eqn:B; [|reflexivity].
    symmetry. change (type_subst d (TVar x) = TVar x). apply Fixed.
    apply existsb_exists in B as [y [Y XY]]. apply Nat.eqb_eq in XY.
    now subst y.
Qed.

(** Неуспех W равносилен отсутствию декларативного типа.
    Это конечное решение W, а не утверждение об остановке поиска FOHH. *)
Theorem hm_w_infer_failure : forall g e,
  hm_w_infer g e = None <-> ~ exists t, hm_has_type g e t.
Proof.
  intros g e. split.
  - intros R [u D]. destruct (hm_w_infer_complete _ _ _ D) as [t S].
    congruence.
  - intro NoType. destruct (hm_w_infer g e) as [t|] eqn:R; [|easy].
    exfalso. apply NoType. exists t. now apply hm_w_infer_sound.
Qed.

(** Неуспех вычисления исключает любую успешную операционную ветвь W. *)
Corollary hm_w_eval_none : forall rigid g e n,
  hm_w_eval rigid g e n = None <->
  ~ exists s t m, hm_w_run hm_w_unify rigid g e n s t m.
Proof.
  intros rigid g e n. split.
  - intros Failed [s [t [m Run]]]. apply hm_w_eval_spec in Run.
    congruence.
  - intro Failed.
    destruct (hm_w_eval rigid g e n) as [[[s t] m]|] eqn:Run;
      [exfalso; apply Failed; exists s, t, m; now apply hm_w_eval_spec|easy].
Qed.
