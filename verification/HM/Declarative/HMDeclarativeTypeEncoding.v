From Stdlib Require Import List.
Require Import Terms HM.Program.HMProgram.

(** * Сортированные коды мономорфных типов

    Алгебра FOHH не сортирована. Логические листья обозначают переменные
    типов, а жёсткие eigen-листья допускаются только по заданной политике.
    В частности, допустимость уровня подстановки не означает сохранения
    этого сорта. Этот предикат отделяет промежуточные термы поиска от
    результатов, допускающих декларативное декодирование; сортированность
    произвольных ответов не утверждается. *)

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
    hm_type_code rigid (instance rho t).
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
    hm_type_code rigid (instance rho t) ->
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
    (hm_type_code rigid (instance rho t) <->
     forall x, occurs x t -> hm_type_code rigid (rho x)).
Proof.
  intros; split; [eapply hm_type_code_instance_reflect |
                  eapply hm_type_code_instance]; eauto.
Qed.
