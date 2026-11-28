From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Unification.Unification HM.Program.HMProgram
  HM.Declarative.HMDeclarativeTypeEncoding.

(** * Сортирующее стирание модели типовых уравнений

    Преобразование применяется к уже вычисленным образам модели, а не
    выдаётся за подстановку внутри произвольного вывода FOHH. Оно даёт
    новую модель тех же типовых уравнений, сохраняющую уже сортированные
    наблюдения. *)

(** Логические переменные и типовые конструкторы сохраняются; все остальные
    атомы и неверно сформированные конструкторы заменяются на [tint]. *)
Fixpoint hm_repair_type (t : runtime_term) : runtime_term :=
  match t with
  | LVar x => LVar x
  | EVar _ => tint
  | BVar x => match x with end
  | Cst 11 => tint
  | Cst 12 => tbool
  | Cst _ => tint
  | Con (Cst 13) (Con a b) =>
      tarrow (hm_repair_type a) (hm_repair_type b)
  | Con (Cst 14) (Con a b) =>
      tpair (hm_repair_type a) (hm_repair_type b)
  | Con _ _ => tint
  end.

(** Стирание не меняет уже сортированный терм без eigen-листьев. *)
Lemma hm_repair_sorted_identity : forall t,
  hm_type_code (fun _ => False) t -> hm_repair_type t = t.
Proof.
  intros t H. induction H; simpl; try contradiction; try reflexivity;
    unfold tarrow, tpair in *; simpl; now rewrite ?IHhm_type_code1,
      ?IHhm_type_code2.
Qed.

(** Результат стирания всегда является сортированным типовым кодом. *)
Lemma hm_repair_sorted : forall t,
  hm_type_code (fun _ => False) (hm_repair_type t).
Proof.
  fix IH 1. intros t.
  destruct t as [x|x|x|c|a b].
  - simpl. constructor.
  - simpl. constructor.
  - destruct x.
  - destruct c as [|[|[|[|[|[|[|[|[|[|[|[|[|c]]]]]]]]]]]]];
      simpl; constructor.
  - destruct a as [x|x|x|c|a1 a2].
    + destruct b; simpl; constructor.
    + destruct b; simpl; constructor.
    + destruct x.
    + destruct b as [y|y|y|d|b1 b2].
      * do 15 (destruct c as [|c]; [simpl; constructor|]).
        simpl; constructor.
      * do 15 (destruct c as [|c]; [simpl; constructor|]).
        simpl; constructor.
      * destruct y.
      * do 15 (destruct c as [|c]; [simpl; constructor|]).
        simpl; constructor.
      * destruct c as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|c]]]]]]]]]]]]]]];
          simpl; try (constructor; apply IH); constructor.
    + destruct b; simpl; constructor.
Qed.

(** Стирание не вводит переменных и потому сохраняет ограничение уровня,
    в том числе для произвольного исходного терма. *)
Lemma hm_repair_scoped : forall t level,
  scoped_term level t -> scoped_term level (hm_repair_type t).
Proof.
  fix IH 1. intros t level Scope.
  destruct t as [x|x|x|c|a b].
  - exact Scope.
  - simpl. exact I.
  - destruct x.
  - destruct c as [|[|[|[|[|[|[|[|[|[|[|[|[|c]]]]]]]]]]]]];
      simpl; exact I.
  - destruct a as [x|x|x|c|a1 a2].
    + destruct b; simpl; exact I.
    + destruct b; simpl; exact I.
    + destruct x.
    + destruct b as [y|y|y|d|b1 b2].
      * do 15 (destruct c as [|c]; [simpl; exact I|]). simpl; exact I.
      * do 15 (destruct c as [|c]; [simpl; exact I|]). simpl; exact I.
      * destruct y.
      * do 15 (destruct c as [|c]; [simpl; exact I|]). simpl; exact I.
      * destruct c as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|c]]]]]]]]]]]]]]];
          simpl; try exact I;
          simpl in Scope; destruct Scope as [_ [A B]];
          repeat split; try exact I; apply IH; assumption.
    + destruct b; simpl; exact I.
Qed.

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
  hm_repair_type (Terms.instance rho t) =
    Terms.instance (fun x => hm_repair_type (rho x)) t.
Proof.
  intros t H. induction H; intros rho; simpl; try contradiction;
    try reflexivity; unfold tarrow, tpair in *; simpl;
    now rewrite ?IHhm_type_code1, ?IHhm_type_code2.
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
  intros work rho Sorted Model.
  unfold equations_model in *.
  induction Sorted as [|[a b] rest [A B] Sorted IH];
    inversion Model as [|? ? Equal Tail]; subst; constructor.
  - simpl in *. rewrite <- (hm_repair_instance a A rho).
    rewrite <- (hm_repair_instance b B rho). now rewrite Equal.
  - now apply IH.
Qed.

(** Сортированный наблюдаемый результат исходной модели не изменяется. *)
Lemma hm_repair_observed : forall t rho,
  hm_type_code (fun _ => False) t ->
  hm_type_code (fun _ => False) (Terms.instance rho t) ->
  Terms.instance (fun x => hm_repair_type (rho x)) t =
    Terms.instance rho t.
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
    hm_type_code (fun _ => False) (Terms.instance rho t)) observations ->
  equations_model rho work ->
  scoped_instance rho ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    equations_model sigma work /\
    (forall t, In t observations ->
      Terms.instance sigma t = Terms.instance rho t).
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

(** Все имена вне конечного защищённого списка заменяются на [tint];
    защищённые имена остаются теми же логическими переменными. *)
Definition hm_repair_prune (protected : list variable) (x : variable) :
    runtime_term :=
  if in_dec variable_eq_dec x protected then LVar x else tint.

(** Операция не изменяет терм, все логические листья которого защищены. *)
Lemma hm_repair_prune_fixed : forall t protected,
  (forall x, In x (term_logical_support t) -> In x protected) ->
  Terms.instance (hm_repair_prune protected) t = t.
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
    (Terms.instance (hm_repair_prune protected) t).
Proof.
  intros protected t T. eapply hm_type_code_instance; [exact T|].
  intros x _. unfold hm_repair_prune.
  destruct (in_dec variable_eq_dec x protected); constructor.
Qed.

(** После фильтра все логические имена результата входят в защищённый
    конечный список, даже если исходный терм был произвольным. *)
Lemma hm_repair_prune_support : forall t protected x,
  In x (term_logical_support (Terms.instance (hm_repair_prune protected) t)) ->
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
    hm_type_code (fun _ => False) (Terms.instance rho t)) observations ->
  (forall t x, In t observations ->
    In x (term_logical_support (Terms.instance rho t)) -> In x protected) ->
  equations_model rho work -> scoped_instance rho ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    (forall x y, In y (term_logical_support (sigma x)) -> In y protected) /\
    equations_model sigma work /\
    (forall t, In t observations ->
      Terms.instance sigma t = Terms.instance rho t).
Proof.
  intros work observations rho protected Work Obs Results Cover Model Scoped.
  destruct (hm_repair_model_preserves_observations work observations rho
    Work Obs Results Model Scoped) as [sigma [S [Sorted [Equations Same]]]].
  exists (fun x => Terms.instance (hm_repair_prune protected) (sigma x)).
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
           simpl in *. rewrite <- !instance_compose. now rewrite Equations.
        -- intros t Member. rewrite <- instance_compose, (Same t Member).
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
    hm_type_code (fun _ => False) (Terms.instance rho t)) observations ->
  equations_model rho work -> scoped_instance rho ->
  exists sigma,
    scoped_instance sigma /\
    (forall x, hm_type_code (fun _ => False) (sigma x)) /\
    (forall x y, In y (term_logical_support (sigma x)) ->
      In y (flat_map
        (fun t => term_logical_support (Terms.instance rho t)) observations)) /\
    equations_model sigma work /\
    (forall t, In t observations ->
      Terms.instance sigma t = Terms.instance rho t).
Proof.
  intros work observations rho Work Obs Results Model Scoped.
  eapply hm_repair_finite_model; eauto.
  intros t x InObs InSupport. apply in_flat_map.
  exists t. auto.
Qed.
