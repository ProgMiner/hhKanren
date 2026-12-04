From Stdlib Require Import List.
Require Import Terms HM.Program.HMProgram.

(** * Сортированные коды мономорфных типов

    Алгебра FOHH не сортирована. Логические листья обозначают переменные
    типов, а жёсткие eigen-листья допускаются только по заданной политике.
    В частности, допустимость уровня подстановки не означает сохранения
    этого сорта. Этот предикат отделяет промежуточные термы поиска от
    результатов, допускающих декларативное декодирование; сортированность
    произвольных ответов не утверждается. *)

(** ** Типовой сорт и его сохранение подстановкой *)

(** Внутреннее описание кодов не зависит от внешнего синтаксиса HM. *)
Inductive hm_type_code (rigid : variable -> Prop) : runtime_term -> Prop :=
| HTC_var : forall x, hm_type_code rigid (LVar x)
| HTC_rigid : forall x, rigid x -> hm_type_code rigid (EVar x)
| HTC_int : hm_type_code rigid tint
| HTC_bool : hm_type_code rigid tbool
| HTC_arrow : forall a b, hm_type_code rigid a -> hm_type_code rigid b ->
    hm_type_code rigid (tarrow a b)
| HTC_pair : forall a b, hm_type_code rigid a -> hm_type_code rigid b ->
    hm_type_code rigid (tpair a b).

(** Стрелка инъективна независимо от сортировки её аргументов. *)
Lemma hm_tarrow_injective : forall a b c d : runtime_term,
    tarrow a b = tarrow c d -> a = c /\ b = d.
Proof. intros; unfold tarrow in H; injection H; auto. Qed.

(** Произведение инъективно независимо от сортировки его аргументов. *)
Lemma hm_tpair_injective : forall a b c d : runtime_term,
    tpair a b = tpair c d -> a = c /\ b = d.
Proof. intros; unfold tpair in H; injection H; auto. Qed.

(** Различные теги стрелки и произведения не пересекаются. *)
Lemma hm_tarrow_not_tpair : forall a b c d : runtime_term,
    tarrow a b <> tpair c d.
Proof. intros a b c d H; discriminate H. Qed.

(** Код выражения целочисленной константы не является кодом типа. *)
Lemma hm_hint_not_type : forall rigid, ~ hm_type_code rigid hint.
Proof. intros rigid H; inversion H. Qed.

(** Подстановка сохраняет сорт, если сортированы образы только тех
    логических переменных, которые действительно входят в исходный тип.
    Ограничений на остальные образы и их уровни не требуется. *)
Lemma hm_type_code_instance : forall rigid t,
    hm_type_code rigid t -> forall rho,
    (forall x, occurs x t -> hm_type_code rigid (rho x)) ->
    hm_type_code rigid (subst_logical rho t).
Proof.
  intros rigid t H; induction H; intros rho S; simpl.
  - apply S; constructor.
  - now constructor.
  - constructor.
  - constructor.
  - apply HTC_arrow; [apply IHhm_type_code1|apply IHhm_type_code2];
      intros x O; apply S; unfold tarrow;
      [apply Occurs_right, Occurs_left|apply Occurs_right, Occurs_right];
      assumption.
  - apply HTC_pair; [apply IHhm_type_code1|apply IHhm_type_code2];
      intros x O; apply S; unfold tpair;
      [apply Occurs_right, Occurs_left|apply Occurs_right, Occurs_right];
      assumption.
Qed.

(** Каждое вхождение переменной исходного типа имеет сортированный образ,
    если сортирован результат подстановки; обратное следует из предыдущей
    леммы. Это отражение не требует допустимости уровней. *)
Lemma hm_type_code_instance_reflect : forall rigid t,
    hm_type_code rigid t -> forall rho,
    hm_type_code rigid (subst_logical rho t) ->
    forall x, occurs x t -> hm_type_code rigid (rho x).
Proof.
  intros rigid t H; induction H; intros rho R z O; simpl in R.
  - inversion O; subst; assumption.
  - inversion O.
  - inversion O.
  - inversion O.
  - unfold tarrow in O, R; inversion R; subst.
    inversion O; subst; [match goal with
      | Hc : occurs _ (Cst _) |- _ => inversion Hc end|].
    match goal with Hc : occurs _ (Con _ _) |- _ =>
      inversion Hc; subst end; eauto.
  - unfold tpair in O, R; inversion R; subst.
    inversion O; subst; [match goal with
      | Hc : occurs _ (Cst _) |- _ => inversion Hc end|].
    match goal with Hc : occurs _ (Con _ _) |- _ =>
      inversion Hc; subst end; eauto.
Qed.

(** Точный критерий сохранения сорта при одновременной подстановке. *)
Lemma hm_type_code_instance_iff : forall rigid t rho,
    hm_type_code rigid t ->
    (hm_type_code rigid (subst_logical rho t) <->
     forall x, occurs x t -> hm_type_code rigid (rho x)).
Proof.
  intros; split; [eapply hm_type_code_instance_reflect |
                  eapply hm_type_code_instance]; eauto.
Qed.

(** ** Стирание нетиповых подтермов *)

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
