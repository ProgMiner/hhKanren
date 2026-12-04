From Stdlib Require Import List.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeContext
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Декодирование сортированных типов и образов подстановки

    Этот вариант без eigen-листьев используется в альтернативном
    декларативном маршруте. Открытый кодек основного маршрута сохраняет
    оба сорта имён.

    Декодирование читает только листья рассматриваемого типа. Это
    позволяет использовать конечное расширение кодирования вместо
    требования сюръективности на всей алгебре имён. *)

(** Если каждый логический лист сортированного терма имеет прообраз в
    кодировании имён, а eigen-листья запрещены, терм является кодом
    декларативного монотипа. Условие требуется только на встречающихся
    листьях и не предполагает глобальной сюръективности кодирования. *)
Lemma hm_decl_decode_sorted_type :
  forall names t,
  hm_type_code (fun _ => False) t ->
  (forall v, occurs v t -> exists x, names x = v) ->
  exists a, encode_type names a = t.
Proof.
  intros names t Sorted.
  induction Sorted; intros Cover.
  - assert (O : occurs x (LVar x)) by constructor.
    destruct (Cover x O) as [a E].
    exists (TVar a). simpl. now rewrite E.
  - contradiction.
  - exists TInt. reflexivity.
  - exists TBool. reflexivity.
  - destruct IHSorted1 as [ta A].
    { intros v V. apply Cover. unfold tarrow.
      now apply Occurs_right, Occurs_left. }
    destruct IHSorted2 as [tb B].
    { intros v V. apply Cover. unfold tarrow.
      now apply Occurs_right, Occurs_right. }
    exists (TArrow ta tb). simpl. now rewrite A, B.
  - destruct IHSorted1 as [ta A].
    { intros v V. apply Cover. unfold tpair.
      now apply Occurs_right, Occurs_left. }
    destruct IHSorted2 as [tb B].
    { intros v V. apply Cover. unfold tpair.
      now apply Occurs_right, Occurs_right. }
    exists (TPair ta tb). simpl. now rewrite A, B.
Qed.

(** Лист образа действительно используемой переменной встречается и в
    результате одновременной подстановки в код принципального типа. *)
Lemma hm_decl_principal_image_occurs :
  forall names principal rho x v,
  In x (type_fv principal) -> occurs v (rho (names x)) ->
  occurs v (Terms.subst_logical rho (encode_type names principal)).
Proof.
  intros names principal. induction principal; intros rho x v InType Occ;
    simpl in *.
  - destruct InType as [E|[]]. now subst.
  - contradiction.
  - contradiction.
  - apply in_app_or in InType as [L|R]; unfold tarrow; simpl;
      apply Occurs_right.
    + apply Occurs_left. eapply IHprincipal1; eauto.
    + apply Occurs_right. eapply IHprincipal2; eauto.
  - apply in_app_or in InType as [L|R]; unfold tpair; simpl;
      apply Occurs_right.
    + apply Occurs_left. eapply IHprincipal1; eauto.
    + apply Occurs_right. eapply IHprincipal2; eauto.
Qed.

(** Любой логический лист кода типа является образом одного из имён этого
    типа; инъективность кодирования для данного направления не требуется. *)
Lemma hm_decl_encoded_leaf :
  forall names t v, occurs v (encode_type names t) ->
    exists x, names x = v.
Proof.
  intros names t. induction t; intros v Occ; simpl in Occ.
  - inversion Occ; subst. exists n. reflexivity.
  - inversion Occ.
  - inversion Occ.
  - unfold tarrow in Occ. inversion Occ; subst.
    + match goal with H : occurs _ (Cst _) |- _ => inversion H end.
    + match goal with H : occurs _ (Con _ _) |- _ =>
        inversion H; subst end; eauto.
  - unfold tpair in Occ. inversion Occ; subst.
    + match goal with H : occurs _ (Cst _) |- _ => inversion H end.
    + match goal with H : occurs _ (Con _ _) |- _ =>
        inversion H; subst end; eauto.
Qed.

(** Если принципальный код после остаточной подстановки сортирован, то
    сортирован каждый образ имени, действительно входящего в этот код.
    При покрытии его листьев теми же именами HM образ также декодируется.
    Условий на неиспользуемые образы подстановки нет. *)
Lemma hm_decl_principal_images_decode :
  forall names principal rho,
  hm_type_code (fun _ => False)
    (Terms.subst_logical rho (encode_type names principal)) ->
  (forall v, occurs v (Terms.subst_logical rho (encode_type names principal)) ->
    exists y, names y = v) ->
  forall x, In x (type_fv principal) ->
    exists a, encode_type names a = rho (names x).
Proof.
  intros names principal rho Sorted Cover x InType.
  apply hm_decl_decode_sorted_type.
  - eapply hm_type_code_instance_reflect.
    + apply encode_type_sorted.
    + exact Sorted.
    + clear Sorted Cover. induction principal; simpl in *.
      * destruct InType as [E|[]]. subst. constructor.
      * contradiction.
      * contradiction.
      * apply in_app_or in InType as [L|R]; unfold tarrow;
          apply Occurs_right;
          [apply Occurs_left, IHprincipal1|apply Occurs_right, IHprincipal2];
          assumption.
      * apply in_app_or in InType as [L|R]; unfold tpair;
          apply Occurs_right;
          [apply Occurs_left, IHprincipal1|apply Occurs_right, IHprincipal2];
          assumption.
  - intros v V. apply Cover.
    eapply hm_decl_principal_image_occurs; eauto.
Qed.

(** При факторизации в точно закодированный результат все используемые
    образы принципального типа декодируются. Это локальный шаг отражения:
    существование самого принципального вывода здесь не утверждается. *)
Corollary hm_decl_principal_images_encoded_result :
  forall names principal result rho,
  Terms.subst_logical rho (encode_type names principal) =
    encode_type names result ->
  forall x, In x (type_fv principal) ->
    exists a, encode_type names a = rho (names x).
Proof.
  intros names principal result rho Equal x InType.
  eapply hm_decl_principal_images_decode; [| |exact InType].
  - rewrite Equal. apply encode_type_sorted.
  - intros v Occ. rewrite Equal in Occ.
    now apply hm_decl_encoded_leaf in Occ.
Qed.
