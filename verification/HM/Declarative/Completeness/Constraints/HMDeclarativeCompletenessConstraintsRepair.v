From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Unification.UnificationEquations HM.Program.HMProgram.
Require Export HM.Declarative.HMDeclarativeTypeEncoding.

(** * Сортирующее стирание модели типовых уравнений

    Преобразование применяется к уже вычисленным образам модели, а не
    выдаётся за подстановку внутри произвольного вывода FOHH. Оно даёт
    новую модель тех же типовых уравнений, сохраняющую уже сортированные
    наблюдения. *)

(** ** Сортирующее стирание и наблюдаемые термы *)

Section TypeModelRepair.
  Context (repair : runtime_term -> runtime_term).
  Hypotheses (RepairInt : repair tint = tint)
    (RepairBool : repair tbool = tbool)
    (RepairArrow : forall a b,
      repair (tarrow a b) = tarrow (repair a) (repair b))
    (RepairPair : forall a b,
      repair (tpair a b) = tpair (repair a) (repair b)).

  (** На шаблоне без жёстких листьев достаточно сохранять конструкторы:
      политика обработки листьев в образах модели не ограничена. *)
  Lemma hm_type_model_repair_instance : forall t,
    hm_type_code (fun _ => False) t -> forall rho,
    repair (Terms.subst_logical rho t) =
      Terms.subst_logical (fun x => repair (rho x)) t.
  Proof.
    intros t Sort. induction Sort; intros rho.
    - reflexivity.
    - contradiction.
    - exact RepairInt.
    - exact RepairBool.
    - change (repair (tarrow (Terms.subst_logical rho a) (Terms.subst_logical rho b)) =
        tarrow (Terms.subst_logical (fun x => repair (rho x)) a)
          (Terms.subst_logical (fun x => repair (rho x)) b)).
      now rewrite RepairArrow, IHSort1, IHSort2.
    - change (repair (tpair (Terms.subst_logical rho a) (Terms.subst_logical rho b)) =
        tpair (Terms.subst_logical (fun x => repair (rho x)) a)
          (Terms.subst_logical (fun x => repair (rho x)) b)).
      now rewrite RepairPair, IHSort1, IHSort2.
  Qed.

  (** Тот же закон переносит равенство образов каждого уравнения. *)
  Lemma hm_type_model_repair_equations : forall work rho,
    Forall (fun ab =>
      hm_type_code (fun _ => False) (fst ab) /\
      hm_type_code (fun _ => False) (snd ab)) work ->
    equations_model rho work ->
    equations_model (fun x => repair (rho x)) work.
  Proof.
    intros work rho Sorted Model.
    unfold equations_model in *.
    induction Sorted as [|[a b] rest [A B] Sorted IH];
      inversion Model as [|? ? Equal Tail]; subst; constructor.
    - simpl in *. rewrite <- (hm_type_model_repair_instance a A rho),
        <- (hm_type_model_repair_instance b B rho). now rewrite Equal.
    - now apply IH.
  Qed.
End TypeModelRepair.

(** Если исходная модель допустима по уровням, допустима и её сортированная
    модель; дополнительные свежие имена здесь не выделяются. *)
Lemma hm_repair_scoped_instance : forall rho,
  scoped_instance rho ->
  scoped_instance (fun x => hm_repair_type (rho x)).
Proof.
  intros rho Scoped x. apply hm_repair_scoped, Scoped.
Qed.

(** На сортированном шаблоне стирание коммутирует с одновременной
    подстановкой, включая произвольные несортированные её образы. *)
Lemma hm_repair_instance : forall t,
  hm_type_code (fun _ => False) t -> forall rho,
  hm_repair_type (Terms.subst_logical rho t) =
    Terms.subst_logical (fun x => hm_repair_type (rho x)) t.
Proof.
  apply hm_type_model_repair_instance; reflexivity.
Qed.

(** Подстановка после стирания сохраняет каждое уравнение между сортированными
    шаблонами, которое выполняла исходная, возможно несортированная модель. *)
Theorem hm_repair_equations_model : forall work rho,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  equations_model rho work ->
  equations_model (fun x => hm_repair_type (rho x)) work.
Proof.
  apply hm_type_model_repair_equations; reflexivity.
Qed.

(** Сортированный наблюдаемый результат исходной модели не изменяется. *)
Lemma hm_repair_observed : forall t rho,
  hm_type_code (fun _ => False) t ->
  hm_type_code (fun _ => False) (Terms.subst_logical rho t) ->
  Terms.subst_logical (fun x => hm_repair_type (rho x)) t =
    Terms.subst_logical rho t.
Proof.
  intros t rho T Result. rewrite <- (hm_repair_instance t T rho).
  now apply hm_repair_sorted_identity.
Qed.

(** Общая модель сортированных ограничений сохраняет заданный конечный
    набор сортированных наблюдений буквально; все её образы сортированы,
    а допустимость уровней наследуется от исходной модели. *)
Theorem hm_repair_model_preserves_observations :
  forall work observations rho,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  Forall (hm_type_code (fun _ => False)) observations ->
  Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.subst_logical rho t)) observations ->
  equations_model rho work ->
  scoped_instance rho ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    equations_model sigma work /\
    (forall t, In t observations ->
      Terms.subst_logical sigma t = Terms.subst_logical rho t).
Proof.
  intros work observations rho Work Obs Results Model Scoped.
  exists (fun x => hm_repair_type (rho x)).
  split; [now apply hm_repair_scoped_instance|].
  split; [intros; apply hm_repair_sorted|].
  split; [now apply hm_repair_equations_model|].
  intros t InObs. apply hm_repair_observed.
  - now apply Forall_forall with (x := t) in Obs.
  - now apply Forall_forall with (x := t) in Results.
Qed.

(** ** Защищённые имена и конечная модель *)

(** Все имена вне конечного защищённого списка заменяются на [tint];
    защищённые имена остаются теми же логическими переменными. *)
Definition hm_repair_prune (protected : list variable) (x : variable) :
    runtime_term :=
  if in_dec variable_eq_dec x protected then LVar x else tint.

(** Операция не изменяет терм, все логические листья которого защищены. *)
Lemma hm_repair_prune_fixed : forall t protected,
  (forall x, In x (term_logical_support t) -> In x protected) ->
  Terms.subst_logical (hm_repair_prune protected) t = t.
Proof.
  induction t as [x|x|x|c|a IHa b IHb]; intros protected Cover; simpl in *.
  - unfold hm_repair_prune. destruct (in_dec variable_eq_dec x protected).
    + reflexivity.
    + exfalso. apply n, Cover. now left.
  - reflexivity.
  - destruct x.
  - reflexivity.
  - f_equal.
    + apply IHa. intros x X. apply Cover, in_or_app. now left.
    + apply IHb. intros x X. apply Cover, in_or_app. now right.
Qed.

(** Защищающий фильтр допустим и отображает все имена в типовые коды. *)
Lemma hm_repair_prune_scoped : forall protected,
  scoped_instance (hm_repair_prune protected).
Proof.
  intros protected x. unfold hm_repair_prune.
  destruct (in_dec variable_eq_dec x protected); simpl; auto.
Qed.

(** Фильтр сохраняет типовой сорт независимо от исходного списка имён. *)
Lemma hm_repair_prune_sorted : forall protected t,
  hm_type_code (fun _ => False) t ->
  hm_type_code (fun _ => False)
    (Terms.subst_logical (hm_repair_prune protected) t).
Proof.
  intros protected t T. eapply hm_type_code_instance; [exact T|].
  intros x _. unfold hm_repair_prune.
  destruct (in_dec variable_eq_dec x protected); constructor.
Qed.

(** После фильтра все логические имена результата входят в защищённый
    конечный список, даже если исходный терм был произвольным. *)
Lemma hm_repair_prune_support : forall t protected x,
  In x (term_logical_support (Terms.subst_logical (hm_repair_prune protected) t)) ->
  In x protected.
Proof.
  induction t as [v|v|v|c|a IHa b IHb]; intros protected x H; simpl in H.
  - unfold hm_repair_prune in H.
    destruct (in_dec variable_eq_dec v protected); simpl in H.
    + destruct H as [E|[]]. now subst.
    + contradiction.
  - contradiction.
  - destruct v.
  - contradiction.
  - apply in_app_or in H as [A|B]; eauto.
Qed.

(** Из любой допустимой модели сортированных уравнений можно получить
    сортированную модель, использующую только конечный список логических
    имён, если этот список покрывает наблюдаемые результаты. Равенства
    результатов сохраняются буквально, а не лишь с точностью до изоморфизма. *)
Theorem hm_repair_finite_model :
  forall work observations rho protected,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  Forall (hm_type_code (fun _ => False)) observations ->
  Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.subst_logical rho t)) observations ->
  (forall t x, In t observations ->
    In x (term_logical_support (Terms.subst_logical rho t)) -> In x protected) ->
  equations_model rho work -> scoped_instance rho ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    (forall x y, In y (term_logical_support (sigma x)) -> In y protected) /\
    equations_model sigma work /\
    (forall t, In t observations ->
      Terms.subst_logical sigma t = Terms.subst_logical rho t).
Proof.
  intros work observations rho protected Work Obs Results Cover Model Scoped.
  destruct (hm_repair_model_preserves_observations work observations rho
    Work Obs Results Model Scoped) as [sigma [S [Sorted [Equations Same]]]].
  exists (fun x => Terms.subst_logical (hm_repair_prune protected) (sigma x)).
  split.
  - apply scoped_instance_compose; [apply hm_repair_prune_scoped|exact S].
  - split.
    + intros x. apply hm_repair_prune_sorted, Sorted.
    + split.
      * intros x y H. eapply hm_repair_prune_support; eauto.
      * split.
        -- unfold equations_model in *. apply Forall_forall.
           intros [a b] InWork.
           apply Forall_forall with (x := (a, b)) in Equations; [|exact InWork].
           simpl in *. rewrite <- !subst_logical_compose. now rewrite Equations.
        -- intros t Member. rewrite <- subst_logical_compose, (Same t Member).
           apply hm_repair_prune_fixed. intros x X. now apply (Cover t x).
Qed.

(** Защищённый список можно построить из конечного списка наблюдений;
    дополнительных свежих имён и условия конечности модели не требуется. *)
Corollary hm_repair_canonical_finite_model :
  forall work observations rho,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  Forall (hm_type_code (fun _ => False)) observations ->
  Forall (fun t =>
    hm_type_code (fun _ => False) (Terms.subst_logical rho t)) observations ->
  equations_model rho work -> scoped_instance rho ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    (forall x y, In y (term_logical_support (sigma x)) ->
      In y (flat_map
        (fun t => term_logical_support (Terms.subst_logical rho t)) observations)) /\
    equations_model sigma work /\
    (forall t, In t observations ->
      Terms.subst_logical sigma t = Terms.subst_logical rho t).
Proof.
  intros work observations rho Work Obs Results Model Scoped.
  eapply hm_repair_finite_model; eauto.
  intros t x InObs InSupport. apply in_flat_map.
  exists t. auto.
Qed.
