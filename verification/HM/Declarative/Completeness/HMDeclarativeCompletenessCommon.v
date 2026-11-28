From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeTyping HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.Completeness.HMDeclarativeCompletenessSchemeTransfer
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsUnification.

(** * Общая схема для семейства декларативных выводов

    Принципиальный тип даёт одну схему для разных применений правой части
    [let]. В отражении через конечное свидетельство это позволяет собрать
    отдельные использования в один вывод под общим связыванием. *)

(** Вспомогательное отношение требует одного типизируемого тела, схема
    обобщения которого покрывает все указанные типы. Это не предположение
    об исходной FOHH-выводимости и не алгоритм вывода типов. *)
Definition hm_decl_common_types (g : hm_env) (e : hm_expr)
    (types : list hm_type) : Prop :=
  exists principal, hm_has_type g e principal /\
    forall t, In t types -> instance (Gen g principal) t.

(** Принципиальный тип должен сам иметь вывод; его схема покрывает каждый
    другой декларативный результат того же выражения. *)
Definition hm_decl_principal_type (g : hm_env) (e : hm_expr)
    (principal : hm_type) : Prop :=
  hm_has_type g e principal /\
  forall t, hm_has_type g e t -> instance (Gen g principal) t.

(** Обобщение сохраняет порядок «быть экземпляром» после повторного
    обобщения в том же окружении. Композиция локальных подстановок не
    затрагивает свободные имена Γ. *)
Lemma hm_decl_gen_instance_transitive : forall g a b c,
  instance (Gen g a) b -> instance (Gen g b) c ->
  instance (Gen g a) c.
Proof.
  intros g a b c AB BC.
  apply Gen_instance_iff in AB as [sigma [SigmaFixed Sigma]].
  apply Gen_instance_iff in BC as [theta [ThetaFixed Theta]].
  apply Gen_instance_iff. exists (subst_compose theta sigma). split.
  - intros x X. rewrite subst_lookup_compose, (SigmaFixed x X).
    now apply ThetaFixed.
  - rewrite <- type_subst_compose, Sigma. exact Theta.
Qed.

(** Если тип RHS принципиален, каждая схема, полученная обобщением другого
    его типа, допускается общей схемой. Это именно включение всех
    экземпляров, необходимое при переносе продолжения под вложенными [let]. *)
Lemma hm_decl_rhs_scheme_dominates : forall g rhs principal old,
  hm_decl_principal_type g rhs principal ->
  hm_has_type g rhs old ->
  forall t, instance (Gen g old) t -> instance (Gen g principal) t.
Proof.
  intros g rhs principal old [_ Covers] Old t Inst.
  eapply hm_decl_gen_instance_transitive with (b := old).
  - exact (Covers old Old).
  - exact Inst.
Qed.

(** Любой экземпляр обобщённого выведенного типа тоже выводится в том же
    окружении. Подстановка фиксирует свободные имена Γ; безопасный перенос
    под кванторами и вложенными [let] обеспечивается общей теоремой
    [hm_typing_transfer], без ограничения формы произвольных образов. *)
Theorem hm_decl_gen_instance_typable : forall g e principal t,
  hm_has_type g e principal ->
  instance (Gen g principal) t ->
  hm_has_type g e t.
Proof.
  intros g e principal t Typed Instance.
  apply Gen_instance_iff in Instance as [theta [Fixed Equal]].
  assert (Transfer : typing_transfer_env (fun x => x) theta g g).
  { intros x s Lookup. exists s. split; [exact Lookup|].
    eapply scheme_transfer_ext; [|apply scheme_transfer_refl].
    intros y Y. simpl. symmetry. apply Fixed.
    unfold env_fv. apply in_flat_map. exists s. split; [|exact Y].
    now apply nth_error_In in Lookup. }
  pose proof (hm_typing_transfer g e principal Typed g (fun x => x) theta Transfer)
    as Result.
  rewrite expr_rename_identity, Equal in Result. exact Result.
Qed.

(** Базовый случай переменной: одна свежая копия тела выбранной схемы
    покрывает все её экземпляры. Связанные имена исходной схемы могут
    совпадать со свободными именами других схем окружения; они сначала
    переименовываются за пределы всего конечного носителя. *)
Theorem hm_decl_variable_common_scheme :
  forall g index s,
  nth_error g index = Some s ->
  exists principal,
    hm_has_type g (EVar index) principal /\
    forall t, instance s t -> instance (Gen g principal) t.
Proof.
  intros g index s Lookup.
  set (xs := scheme_bound s).
  set (body := scheme_body s).
  set (avoid := env_fv g ++ type_fv body).
  set (fresh := subst_freshen xs avoid []).
  set (principal := type_subst fresh body).
  assert (FreshInstance : instance s principal).
  { exists fresh. unfold instantiate.
    change (instantiate_type xs fresh body = type_subst fresh body).
    apply instantiate_type_as_subst. intros x X NotBound.
    unfold fresh. rewrite subst_lookup_freshen.
    destruct (existsb (Nat.eqb x) xs) eqn:E; [|reflexivity].
    apply hm_mem_spec in E. contradiction. }
  exists principal. split.
  - eapply HT_Var; eauto.
  - intros t [local Equal].
    assert (Transfer :
      instantiate_type xs local body =
      type_subst (subst_unfreshen xs avoid local) principal).
    { unfold principal, fresh.
      rewrite <- (transfer_type_freshen body xs avoid [] local).
      - symmetry. apply transfer_type_empty.
      - intros x y X Y. simpl in Y. destruct Y as [E|[]]. subst y.
        unfold avoid. apply in_or_app. now right. }
    assert (SubstFixed : forall x, In x (env_fv g) ->
      subst_lookup x (subst_unfreshen xs avoid local) = None).
    { intros x X. apply subst_unfreshen_avoids.
      unfold avoid. apply in_or_app. now left. }
    pose proof (Gen_instance_subst g principal
      (subst_unfreshen xs avoid local) SubstFixed) as Instance.
    unfold instantiate in Equal. change (instantiate_type xs local body = t) in Equal.
    rewrite <- Transfer in Instance. now rewrite Equal in Instance.
Qed.

(** Для произвольного непустого семейства выводов переменной один и тот же
    построенный тип покрывает каждый результат; предположение о главном
    типе семейства не используется. *)
Theorem hm_decl_variable_finite_common :
  forall g index types,
  types <> [] ->
  Forall (hm_has_type g (EVar index)) types ->
  hm_decl_common_types g (EVar index) types.
Proof.
  intros g index types Nonempty All.
  destruct types as [|first rest]; [contradiction|].
  inversion All as [|? ? First Tail]; subst.
  inversion First as [g' x s t Lookup Inst| | | | | |]; subst.
  destruct (hm_decl_variable_common_scheme g index s Lookup)
    as [principal [Typed Covers]].
  exists principal. split; [exact Typed|].
  intros t [Equal|Member].
  - subst t. now apply Covers.
  - apply Forall_forall with (x := t) in Tail; [|exact Member].
    inversion Tail as [g' x s' t' Lookup' Inst'| | | | | |]; subst.
    rewrite Lookup in Lookup'. inversion Lookup'. subst s'. now apply Covers.
Qed.

(** Для выбранной переменной полученная схема характеризует множество всех
    её декларативных типов в обе стороны, а не только конечное семейство. *)
Theorem hm_decl_variable_principal :
  forall g index s, nth_error g index = Some s ->
  exists principal,
    hm_has_type g (EVar index) principal /\
    forall t, hm_has_type g (EVar index) t <->
      instance (Gen g principal) t.
Proof.
  intros g index s Lookup.
  destruct (hm_decl_variable_common_scheme g index s Lookup)
    as [principal [Typed Covers]].
  exists principal. split; [exact Typed|].
  intros t. split.
  - intros Derivation.
    inversion Derivation as [g' x s' t' Lookup' Inst| | | | | |]; subst.
    rewrite Lookup in Lookup'. inversion Lookup'. subst s'. now apply Covers.
  - now apply hm_decl_gen_instance_typable.
Qed.

(** Для каждого атомарного выражения с допустимым индексом существует
    декларативный принципиальный тип; им покрываются все типы этого
    выражения, включая произвольные инстанцирования полиморфной схемы. *)
Theorem hm_decl_atomic_principal :
  forall g e,
  (e = EInt \/ e = EBool \/
    exists index s, e = EVar index /\ nth_error g index = Some s) ->
  exists principal,
    hm_has_type g e principal /\
    forall t, hm_has_type g e t <-> instance (Gen g principal) t.
Proof.
  intros g e [Int|[Bool|[index [s [Var Lookup]]]]]; subst e.
  - exists TInt. split; [constructor|]. intros t; split.
    + intros D. inversion D; subst. apply instance_body.
    + apply hm_decl_gen_instance_typable. constructor.
  - exists TBool. split; [constructor|]. intros t; split.
    + intros D. inversion D; subst. apply instance_body.
    + apply hm_decl_gen_instance_typable. constructor.
  - now apply (hm_decl_variable_principal g index s).
Qed.

(** Структурный шаг [let] для принципиальной типизации. Принципиальная
    схема RHS выбрана один раз; схема каждого другого его вывода вложена в
    неё, поэтому продолжение переносится в единое окружение. Поскольку
    обобщённый тип не добавляет свободных имён к Γ, результирующее
    обобщение тела эквивалентно обобщению во внешнем окружении.

    Гипотезы индукции относятся только к строгим подвыражениям; существование
    исходного вывода [let] требуется лишь для типизируемости продолжения. *)
Theorem hm_decl_principal_let_step :
  forall g rhs body a,
  hm_decl_principal_type g rhs a ->
  (forall h, (exists t, hm_has_type h body t) ->
    exists b, hm_decl_principal_type h body b) ->
  (exists t, hm_has_type g (ELet rhs body) t) ->
  exists b, hm_decl_principal_type g (ELet rhs body) b.
Proof.
  intros g rhs body a [RhsTyped RhsPrincipal] BodyIH [t Derivation].
  inversion Derivation as [| | | | | |g' rhs' body' old result OldRhs OldBody];
    subst.
  assert (BodyTyped : hm_has_type (Gen g a :: g) body t).
  { eapply hm_decl_body_more_general_scheme; [|exact OldBody].
    intros u Inst. eapply hm_decl_gen_instance_transitive with (b := old).
    - now apply RhsPrincipal.
    - exact Inst. }
  destruct (BodyIH (Gen g a :: g) ltac:(exists t; exact BodyTyped))
    as [b [Typed Covers]].
  exists b. split.
  - eapply HT_Let with (a := a); eauto.
  - intros u D.
    inversion D as [| | | | | |g' rhs' body' a' result Rhs' Body']; subst.
    assert (NewBody : hm_has_type (Gen g a :: g) body u).
    { eapply hm_decl_body_more_general_scheme; [|exact Body'].
      intros v Inst. eapply hm_decl_gen_instance_transitive with (b := a').
      - now apply RhsPrincipal.
      - exact Inst. }
    eapply scheme_equiv_instance; [|exact (Covers u NewBody)].
    apply Gen_equiv. intros x. apply Gen_env_fv.
Qed.

(** Конечное семейство выводов [let] переносится в одно окружение тела,
    если принципиальная схема правой части уже построена. Достаточно общего
    обобщения именно данного семейства типов тела; существование отдельного
    вывода [let] не предполагается. *)
Theorem hm_decl_finite_common_let_step :
  forall g rhs body types principal,
  hm_decl_principal_type g rhs principal ->
  (forall ts, ts <> [] ->
    Forall (hm_has_type (Gen g principal :: g) body) ts ->
    hm_decl_common_types (Gen g principal :: g) body ts) ->
  types <> [] ->
  Forall (hm_has_type g (ELet rhs body)) types ->
  hm_decl_common_types g (ELet rhs body) types.
Proof.
  intros g rhs body types principal [RhsTyped RhsPrincipal] BodyCommon
    Nonempty All.
  assert (Bodies : Forall (hm_has_type (Gen g principal :: g) body) types).
  { apply Forall_forall. intros t Member.
    apply Forall_forall with (x := t) in All; [|exact Member].
    inversion All as [| | | | | |g' rhs' body' old result OldRhs OldBody];
      subst.
    eapply hm_decl_body_more_general_scheme; [|exact OldBody].
    intros u Inst. eapply hm_decl_gen_instance_transitive with (b := old).
    - now apply RhsPrincipal.
    - exact Inst. }
  destruct (BodyCommon types Nonempty Bodies) as [b [Typed Covers]].
  exists b. split.
  - eapply HT_Let; eauto.
  - intros t Member.
    eapply scheme_equiv_instance; [|exact (Covers t Member)].
    apply Gen_equiv. intros x. apply Gen_env_fv.
Qed.

(** Пустая подстановка не меняет схемы и окружение буквально. *)
Lemma hm_decl_env_subst_empty : forall g, env_subst [] g = g.
Proof.
  intros g. unfold env_subst.
  induction g as [|[bound body nodup] rest IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. unfold scheme_subst. simpl.
  now rewrite type_subst_empty.
Qed.

(** Поиск в конкатенации конечных подстановок сохраняет приоритет левой. *)
Lemma hm_decl_subst_lookup_app : forall left right x,
  subst_lookup x (left ++ right) =
  match subst_lookup x left with
  | Some t => Some t
  | None => subst_lookup x right
  end.
Proof.
  induction left as [|[y t] rest IH]; intros right x; simpl; [reflexivity|].
  destruct (Nat.eqb x y); simpl; auto.
Qed.

(** Свежие копии кванторов и хвостовая подстановка для свободных имён
    совместно воспроизводят смешанное инстанцирование схемы. *)
Lemma hm_decl_freshen_transfer_append :
  forall body bound avoid theta local,
  (forall x, In x (type_fv body) -> In x avoid) ->
  transfer_type bound theta local body =
  type_subst (subst_unfreshen bound avoid local ++ theta)
    (type_subst (subst_freshen bound avoid []) body).
Proof.
  induction body; intros bound avoid theta local Covered; simpl; try reflexivity.
  - rewrite subst_lookup_freshen.
    destruct (existsb (Nat.eqb n) bound) eqn:E.
    + apply hm_mem_spec in E. simpl. rewrite hm_decl_subst_lookup_app.
      rewrite subst_lookup_unfreshen by exact E. reflexivity.
    + simpl. rewrite hm_decl_subst_lookup_app.
      rewrite subst_unfreshen_avoids by (apply Covered; now left). reflexivity.
  - f_equal; [apply IHbody1|apply IHbody2]; intros x X; apply Covered;
      apply in_or_app; auto.
  - f_equal; [apply IHbody1|apply IHbody2]; intros x X; apply Covered;
      apply in_or_app; auto.
Qed.

(** Если композиция двух подстановок восстанавливает тип, она
    восстанавливает каждую встречающуюся в нём переменную. *)
Lemma hm_decl_type_recovery_variables : forall t forward backward,
  type_subst backward (type_subst forward t) = t ->
  forall x, In x (type_fv t) ->
    type_subst backward (type_subst forward (TVar x)) = TVar x.
Proof.
  induction t; intros forward backward Equal x X; simpl in *.
  - destruct X as [<-|[]]. exact Equal.
  - contradiction.
  - contradiction.
  - injection Equal as A B. apply in_app_or in X as [X|X]; eauto.
  - injection Equal as A B. apply in_app_or in X as [X|X]; eauto.
Qed.

(** Обратимая на имени типовая подстановка посылает его в переменную,
    а не в составной тип. Два восстанавливаемых имени с одинаковым образом
    совпадают без функциональной экстенсиональности. *)
Lemma hm_decl_type_recovery_name : forall forward backward x,
  type_subst backward (type_subst forward (TVar x)) = TVar x ->
  exists y, type_subst forward (TVar x) = TVar y /\
    type_subst backward (TVar y) = TVar x.
Proof.
  intros forward backward x Equal.
  destruct (type_subst forward (TVar x)) eqn:E; simpl in Equal;
    try discriminate.
  exists n. auto.
Qed.

(** Обратимость на двух именах исключает их отождествление. *)
Lemma hm_decl_type_recovery_injective : forall forward backward x y,
  type_subst backward (type_subst forward (TVar x)) = TVar x ->
  type_subst backward (type_subst forward (TVar y)) = TVar y ->
  type_subst forward (TVar x) = type_subst forward (TVar y) ->
  x = y.
Proof.
  intros forward backward x y X Y Equal.
  rewrite Equal in X. rewrite Y in X. now inversion X.
Qed.

(** Имя образа для обратимого на данном имени переименования. *)
Definition hm_decl_rename_image (theta : hm_subst) (x : nat) : nat :=
  match type_subst theta (TVar x) with TVar y => y | _ => x end.

(** Поиск по инъективно переименованным ключам находит связанное значение. *)
Lemma hm_decl_lookup_renamed_map :
  forall (xs : list nat) (key : nat -> nat) (value : nat -> hm_type) x,
  In x xs ->
  (forall y, In y xs -> key y = key x -> y = x) ->
  subst_lookup (key x) (map (fun y => (key y, value y)) xs) = Some (value x).
Proof.
  induction xs as [|a rest IH]; intros key value x X Inject; simpl in *.
  - contradiction.
  - destruct (Nat.eqb (key x) (key a)) eqn:E.
    + apply Nat.eqb_eq in E. assert (a = x).
      { apply Inject; [now left|now symmetry]. }
      now subst a.
    + apply IH; [|intros y Y Eq; apply Inject; auto].
      destruct X as [Equal|X]; [subst a; rewrite Nat.eqb_refl in E; discriminate|].
      exact X.
Qed.

(** Локальная подстановка по переименованным кванторам воспроизводит
    смешанное инстанцирование старого тела. *)
Lemma hm_decl_rename_transfer_type :
  forall t bound ren local mapped key,
  (forall x, In x (type_fv t) ->
    type_subst ren (TVar x) = TVar (key x)) ->
  (forall x, In x (type_fv t) -> In x bound ->
    subst_lookup (key x) mapped =
      Some (match subst_lookup x local with Some v => v | None => TVar x end)) ->
  (forall x, In x (type_fv t) -> ~ In x bound ->
    subst_lookup (key x) mapped = None) ->
  type_subst mapped (type_subst ren t) = transfer_type bound ren local t.
Proof.
  induction t; intros bound ren local mapped key Names Bound Free; simpl in *;
    try reflexivity.
  - change (type_subst mapped (type_subst ren (TVar n)) =
      transfer_type bound ren local (TVar n)).
    assert (Nm : type_subst ren (TVar n) = TVar (key n)).
    { apply Names. now left. }
    rewrite Nm. simpl.
    destruct (existsb (Nat.eqb n) bound) eqn:E.
    + apply hm_mem_spec in E. rewrite Bound by auto. reflexivity.
    + assert (NotBound : ~ In n bound).
      { intro H. apply hm_mem_spec in H. congruence. }
      rewrite Free by auto. symmetry. exact Nm.
  - f_equal; [apply (IHt1 bound ren local mapped key)|
      apply (IHt2 bound ren local mapped key)];
      intros; eauto using in_or_app.
  - f_equal; [apply (IHt1 bound ren local mapped key)|
      apply (IHt2 bound ren local mapped key)];
      intros; eauto using in_or_app.
Qed.

(** Все свободные индексы выражения находятся в конечном префиксе;
    у лямбды и тела [let] глубина увеличивается на единицу. *)
Fixpoint hm_decl_expr_scoped (depth : nat) (e : hm_expr) : Prop :=
  match e with
  | EVar x => x < depth
  | EInt | EBool => True
  | ELam body => hm_decl_expr_scoped (S depth) body
  | EApp f a | EPair f a =>
      hm_decl_expr_scoped depth f /\ hm_decl_expr_scoped depth a
  | ELet rhs body =>
      hm_decl_expr_scoped depth rhs /\ hm_decl_expr_scoped (S depth) body
  end.

(** Любой типизируемый индекс относится к окружению его связываний. *)
Lemma hm_decl_typing_scoped : forall g e t,
  hm_has_type g e t -> hm_decl_expr_scoped (length g) e.
Proof.
  intros g e t D. induction D; simpl in *; auto.
  apply nth_error_Some. congruence.
Qed.

(** Добавленные в хвост кадры не меняют индексы существующих переменных.
    Перенос разрешает новые свободные типовые имена в хвосте и вложенные
    [let], переименовывая связанные типовые переменные по необходимости. *)
Lemma hm_decl_typing_append : forall g extra e t,
  hm_has_type g e t -> hm_has_type (g ++ extra) e t.
Proof.
  intros g extra e t Typed.
  pose proof (hm_typing_transfer g e t Typed (g ++ extra)
    (fun x => x) []) as Transfer.
  rewrite expr_rename_identity, type_subst_empty in Transfer.
  apply Transfer. intros x s Lookup. exists s. split.
  - rewrite nth_error_app1; [exact Lookup|].
    apply nth_error_Some. congruence.
  - apply scheme_transfer_refl.
Qed.

(** Удаление хвоста расширяет множество обобщаемых переменных, поэтому
    каждый экземпляр прежней схемы обобщения остаётся допустимым. *)
Lemma hm_decl_gen_append_instance : forall g extra a t,
  instance (Gen (g ++ extra) a) t -> instance (Gen g a) t.
Proof.
  intros g extra a t Inst.
  apply Gen_instance_iff in Inst as [theta [Fixed Equal]].
  apply Gen_instance_iff. exists theta. split; [|exact Equal].
  intros x X. apply Fixed. rewrite env_fv_app, in_app_iff. now left.
Qed.

(** Удаление неиспользуемого хвоста сохраняет типизацию. При [let] схема
    RHS сначала заменяется более общей схемой для укороченного окружения;
    затем индукция удаляет хвост под новым связыванием. *)
Lemma hm_decl_typing_remove_tail : forall e g extra t,
  hm_decl_expr_scoped (length g) e ->
  hm_has_type (g ++ extra) e t -> hm_has_type g e t.
Proof.
  induction e as [x| | |body BodyIH|f FnIH a ArgIH|
    left LeftIH right RightIH|rhs RhsIH body BodyIH];
    intros g extra t Scope Typed; simpl in Scope.
  - inversion Typed as [g' x' s t' Lookup Inst| | | | | |]; subst.
    eapply HT_Var; [|exact Inst].
    rewrite nth_error_app1 in Lookup by exact Scope. exact Lookup.
  - inversion Typed; subst. constructor.
  - inversion Typed; subst. constructor.
  - inversion Typed as [| | |g' body' a b Body| | |]; subst.
    apply HT_Lam. eapply BodyIH with (extra := extra); [exact Scope|].
    exact Body.
  - inversion Typed as [| | | |g' f' a' dom cod Fn Arg| |]; subst.
    eapply HT_App with (a := dom).
    + eapply FnIH with (extra := extra); [exact (proj1 Scope)|exact Fn].
    + eapply ArgIH with (extra := extra); [exact (proj2 Scope)|exact Arg].
  - inversion Typed as [| | | | |g' l r a b Left Right|]; subst.
    apply HT_Pair.
    + eapply LeftIH with (extra := extra); [exact (proj1 Scope)|exact Left].
    + eapply RightIH with (extra := extra); [exact (proj2 Scope)|exact Right].
  - inversion Typed as [| | | | | |g' rhs' body' a b Rhs Body]; subst.
    assert (BodyGeneral :
      hm_has_type (Gen g a :: (g ++ extra)) body t).
    { eapply hm_decl_body_more_general_scheme; [|exact Body].
      intros u Inst. now apply hm_decl_gen_append_instance with (extra := extra). }
    eapply HT_Let.
    + eapply RhsIH with (extra := extra); [exact (proj1 Scope)|exact Rhs].
    + eapply BodyIH with (extra := extra); [exact (proj2 Scope)|].
      exact BodyGeneral.
Qed.

(** Добавление образа имени, отсутствующего в свободных именах окружения,
    не меняет подстановку в схемах и не нарушает её безопасность. *)
Lemma hm_decl_env_subst_extend_fresh : forall g theta p a,
  ~ In p (env_fv g) ->
  env_subst ((p, a) :: theta) g = env_subst theta g /\
  (env_subst_safe theta g -> env_subst_safe ((p, a) :: theta) g).
Proof.
  intros g theta p a Fresh. split.
  - unfold env_subst. apply map_ext_in. intros s S.
    destruct s as [bound body nodup]. unfold scheme_subst. simpl.
    f_equal. apply type_subst_ext. intros x X.
    change (subst_lookup x
      (filter (fun q => negb (existsb (Nat.eqb (fst q)) bound))
        ((p, a) :: theta)) =
      subst_lookup x
        (filter (fun q => negb (existsb (Nat.eqb (fst q)) bound)) theta)).
    repeat rewrite subst_lookup_exclude.
    destruct (existsb (Nat.eqb x) bound) eqn:Bound; [reflexivity|].
    simpl. destruct (Nat.eqb x p) eqn:Equal; [|reflexivity].
    apply Nat.eqb_eq in Equal. subst x. exfalso. apply Fresh.
    unfold env_fv. apply in_flat_map.
    exists {| scheme_bound := bound; scheme_body := body;
      scheme_bound_nodup := nodup |}. split; [exact S|].
    apply scheme_fv_spec. simpl. split; [exact X|].
    intro InBound. apply hm_mem_spec in InBound. congruence.
  - intros Safe s S x u y X Lookup Y.
    assert (NotEqual : x <> p).
    { intro Equal. subst x. apply Fresh. unfold env_fv.
      apply in_flat_map. exists s. auto. }
    simpl in Lookup. apply Nat.eqb_neq in NotEqual.
    rewrite NotEqual in Lookup. eapply Safe; eauto.
Qed.

(** Если общий остаток факторизует на свободных именах Γ безопасную
    подстановку [theta], он безопасен и для уже подставленного окружения.
    Это важно при последовательном согласовании двух подвыводов: безопасность
    остатка не требуется как дополнительная гипотеза. *)
Lemma hm_decl_factor_env_safe : forall g sigma theta delta,
  env_subst_safe theta g ->
  (forall x, In x (env_fv g) ->
    type_subst theta (TVar x) =
      type_subst delta (type_subst sigma (TVar x))) ->
  env_subst_safe delta (env_subst sigma g).
Proof.
  intros g sigma theta delta Safe Factor r R.
  unfold env_subst in R. apply in_map_iff in R as [s [<- S]].
  intros y u z Y Lookup Z.
  apply scheme_fv_spec in Y as [Y YBound].
  unfold scheme_subst in Y, YBound. simpl in Y, YBound.
  apply type_subst_fv_spec in Y as [x [X Image]].
  assert (Free : ~ In x (scheme_bound s)).
  { intro Bound.
    assert (B : existsb (Nat.eqb x) (scheme_bound s) = true).
    { apply hm_mem_spec. exact Bound. }
    simpl in Image. rewrite subst_lookup_exclude, B in Image.
    simpl in Image. destruct Image as [E|[]]. subst y. contradiction. }
  assert (XFree : In x (scheme_fv s)).
  { apply scheme_fv_spec. auto. }
  assert (ImageSigma : In y (type_fv (type_subst sigma (TVar x)))).
  { simpl in Image |- *.
    rewrite subst_lookup_exclude in Image.
    destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:B.
    - apply hm_mem_spec in B. contradiction.
    - exact Image. }
  assert (ZImage : In z
    (type_fv (type_subst delta (type_subst sigma (TVar x))))).
  { apply type_subst_fv_spec. exists y. split; [exact ImageSigma|].
    simpl. now rewrite Lookup. }
  assert (XEnv : In x (env_fv g)).
  { unfold env_fv. apply in_flat_map. exists s. auto. }
  rewrite <- (Factor x XEnv) in ZImage.
  simpl in ZImage.
  destruct (subst_lookup x theta) as [v|] eqn:E.
  - exact (Safe s S x v z XFree E ZImage).
  - simpl in ZImage. destruct ZImage as [Equal|[]]. subst z. exact Free.
Qed.

(** Каждый лист образа свободного имени Γ входит в FV подставленного Γ,
    если первая подстановка не захватывает кванторы. *)
Lemma hm_decl_env_subst_image_fv : forall g sigma x y,
  env_subst_safe sigma g -> In x (env_fv g) ->
  In y (type_fv (type_subst sigma (TVar x))) ->
  In y (env_fv (env_subst sigma g)).
Proof.
  intros g sigma x y Safe X Y.
  unfold env_fv in X. apply in_flat_map in X as [s [S X]].
  apply scheme_fv_spec in X as [XBody XBound].
  assert (Free : In y (scheme_fv (scheme_subst sigma s))).
  { apply scheme_fv_spec. split.
    - unfold scheme_subst. simpl. apply type_subst_fv_spec.
      exists x. split; [exact XBody|].
      simpl in Y |- *. rewrite subst_lookup_exclude.
      destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E.
      + apply hm_mem_spec in E. contradiction.
      + exact Y.
    - unfold scheme_subst. simpl. simpl in Y.
      destruct (subst_lookup x sigma) as [v|] eqn:E.
      + eapply Safe; eauto. apply scheme_fv_spec. auto.
      + simpl in Y. destruct Y as [<-|[]]. exact XBound. }
  unfold env_fv. apply in_flat_map. exists (scheme_subst sigma s).
  split; [|exact Free]. unfold env_subst. now apply in_map.
Qed.

(** Защищённый лист не может оказаться захваченным в принципиальном образе,
    если факторизуемая фактическая модель безопасна. Это верно даже когда
    защищённое имя совпадает с квантором одной из схем окружения. *)
Lemma hm_decl_protected_leaf_avoids_capture :
  forall g principal model residual protected,
  env_subst_safe model g ->
  (forall x, In x (env_fv g) ->
    type_subst model (TVar x) =
      type_subst residual (type_subst principal (TVar x))) ->
  (forall y, In y protected -> type_subst residual (TVar y) = TVar y) ->
  forall s x y, In s g -> In x (scheme_fv s) -> In y protected ->
    In y (scheme_bound s) ->
    ~ In y (type_fv (type_subst principal (TVar x))).
Proof.
  intros g principal model residual protected Safe Factor Fixed s x y S X Y
    Bound Leaf.
  assert (XEnv : In x (env_fv g)).
  { unfold env_fv. apply in_flat_map. exists s. auto. }
  assert (Occurs : In y (type_fv (type_subst model (TVar x)))).
  { rewrite (Factor x XEnv). apply type_subst_fv_spec.
    exists y. split; [exact Leaf|]. rewrite (Fixed y Y). simpl. now left. }
  simpl in Occurs. destruct (subst_lookup x model) as [u|] eqn:Lookup.
  - exact (Safe s S x u y X Lookup Occurs Bound).
  - simpl in Occurs. destruct Occurs as [Equal|[]]. subst y.
    apply scheme_fv_spec in X. exact (proj2 X Bound).
Qed.

(** Свежее переименование всех незащищённых листьев образов делает
    подстановку безопасной для схем Γ. Защищённые листья отдельно проверяются
    на отсутствие захвата; переименованные уходят за пределы всех кванторов. *)
Lemma hm_decl_freshen_images_safe :
  forall g principal protected avoid xs,
  (forall x, In x (env_fv g) -> forall y,
    In y (type_fv (type_subst principal (TVar x))) ->
    ~ In y protected -> In y xs) ->
  (forall s y, In s g -> In y (scheme_bound s) -> In y avoid) ->
  (forall s x y, In s g -> In x (scheme_fv s) -> In y protected ->
    In y (scheme_bound s) ->
    ~ In y (type_fv (type_subst principal (TVar x)))) ->
  env_subst_safe (subst_compose (subst_freshen xs avoid []) principal) g.
Proof.
  intros g principal protected avoid xs Cover Avoid Protected s S x u y X
    Lookup Y Bound.
  assert (XEnv : In x (env_fv g)).
  { unfold env_fv. apply in_flat_map. exists s. auto. }
  assert (Image : In y (type_fv
    (type_subst (subst_freshen xs avoid [])
      (type_subst principal (TVar x))))).
  { rewrite type_subst_compose. simpl. now rewrite Lookup. }
  apply type_subst_fv_spec in Image as [z [Z FreshImage]].
  simpl in FreshImage. rewrite subst_lookup_freshen in FreshImage.
  destruct (existsb (Nat.eqb z) xs) eqn:Zs.
  - simpl in FreshImage. destruct FreshImage as [Equal|[]]. subst y.
    exact (fresh_name_not_in avoid z (Avoid s (fresh_name avoid z) S Bound)).
  - simpl in FreshImage. destruct FreshImage as [Equal|[]]. subst y.
    destruct (in_dec Nat.eq_dec z protected) as [InProtected|NotProtected].
    + exact (Protected s x z S X InProtected Bound Z).
    + assert (InXs : In z xs) by (eapply Cover; eauto).
      apply hm_mem_spec in InXs. congruence.
Qed.

(** Обращение свежего переименования одной конечной подстановкой на всём
    типе. Листья вне переименованного множества должны фиксироваться
    исходным остатком и находиться в запрещённой области. *)
Lemma hm_decl_freshen_residual_type :
  forall t xs avoid residual,
  (forall x, In x (type_fv t) -> ~ In x xs ->
    type_subst residual (TVar x) = TVar x /\ In x avoid) ->
  type_subst residual t =
    type_subst (subst_unfreshen xs avoid residual)
      (type_subst (subst_freshen xs avoid []) t).
Proof.
  induction t; intros xs avoid residual Fixed; simpl in *; try reflexivity.
  - rewrite subst_lookup_freshen.
    destruct (existsb (Nat.eqb n) xs) eqn:E.
    + apply hm_mem_spec in E. simpl. rewrite subst_lookup_unfreshen by exact E.
      destruct (subst_lookup n residual); reflexivity.
    + assert (NotIn : ~ In n xs).
      { intro In. apply hm_mem_spec in In. congruence. }
      destruct (Fixed n ltac:(now left) NotIn) as [Identity InAvoid].
      simpl. rewrite subst_unfreshen_avoids by exact InAvoid. exact Identity.
  - f_equal; [apply IHt1|apply IHt2]; intros x X N; apply Fixed;
      [apply in_or_app; now left|exact N|apply in_or_app; now right|exact N].
  - f_equal; [apply IHt1|apply IHt2]; intros x X N; apply Fixed;
      [apply in_or_app; now left|exact N|apply in_or_app; now right|exact N].
Qed.

(** Произвольную модель можно свежо переиндексировать в безопасную для Γ,
    если её защищённые листья не захватываются кванторами. Один конечный
    обратный остаток восстанавливает исходную модель на всей заранее
    выбранной конечной области и заданные типы. Переименование безопасно
    также для отдельного фактического окружения. *)
Theorem hm_decl_safe_model_reindex :
  forall g actual protected model initial types,
  (forall x, In x protected -> type_subst model (TVar x) = TVar x) ->
  (forall s x y, In s g -> In x (scheme_fv s) -> In y protected ->
    In y (scheme_bound s) -> ~ In y (type_fv (type_subst model (TVar x)))) ->
  exists bound safe_model residual fresh,
    initial <= bound /\
    (forall x, In x (env_fv g) -> x < bound) /\
    env_subst_safe safe_model g /\
    env_subst_safe fresh actual /\
    (forall x, type_subst safe_model (TVar x) =
      type_subst fresh (type_subst model (TVar x))) /\
    (forall x, In x protected -> type_subst safe_model (TVar x) = TVar x) /\
    (forall x, In x protected -> type_subst residual (TVar x) = TVar x) /\
    (forall t, In t types -> type_subst residual (type_subst fresh t) = t) /\
    (forall x, x < bound ->
      type_subst model (TVar x) =
        type_subst residual (type_subst safe_model (TVar x))).
Proof.
  intros g actual protected model initial types Fixed ProtectedAvoid.
  set (bound := S (Nat.max initial (names_bound (env_fv g)))).
  set (avoid := protected ++ flat_map scheme_bound g ++
    flat_map scheme_bound actual).
  set (leaves := flat_map
    (fun x => type_fv (type_subst model (TVar x))) (seq 0 bound) ++
    flat_map type_fv types).
  set (rename := filter (fun x => negb (existsb (Nat.eqb x) protected)) leaves).
  set (fresh := subst_freshen rename avoid []).
  set (safe_model := subst_compose fresh model).
  set (residual := subst_unfreshen rename avoid []).
  assert (Below : forall x, In x (env_fv g) -> x < bound).
  { intros x X. pose proof (names_bound_spec _ _ X). unfold bound. lia. }
  assert (Cover : forall x, In x (env_fv g) -> forall y,
    In y (type_fv (type_subst model (TVar x))) ->
    ~ In y protected -> In y rename).
  { intros x X y Y NotProtected. unfold rename. apply filter_In. split.
    - unfold leaves. apply in_or_app. left. apply in_flat_map. exists x.
      split; [|exact Y].
      apply in_seq. specialize (Below x X). lia.
    - apply Bool.negb_true_iff.
      destruct (existsb (Nat.eqb y) protected) eqn:E; [|reflexivity].
      apply hm_mem_spec in E. contradiction. }
  assert (Safe : env_subst_safe safe_model g).
  { unfold safe_model, fresh. eapply hm_decl_freshen_images_safe.
    - exact Cover.
    - intros s y S Y. unfold avoid. apply in_or_app. right.
      apply in_or_app. left. apply in_flat_map. exists s. auto.
    - exact ProtectedAvoid. }
  assert (ActualSafe : env_subst_safe fresh actual).
  { intros s S x u y X Lookup Y Bound.
    unfold fresh in Lookup. rewrite subst_lookup_freshen in Lookup.
    destruct (existsb (Nat.eqb x) rename) eqn:E; [|discriminate].
    inversion Lookup; subst u. simpl in Y. destruct Y as [<-|[]].
    apply (fresh_name_not_in avoid x). unfold avoid.
    apply in_or_app. right. apply in_or_app. right.
    apply in_flat_map. exists s. auto. }
  assert (FreshFixed : forall x, In x protected ->
    type_subst safe_model (TVar x) = TVar x).
  { intros x X. unfold safe_model. rewrite <- type_subst_compose.
    rewrite (Fixed x X). unfold fresh. simpl. rewrite subst_lookup_freshen.
    destruct (existsb (Nat.eqb x) rename) eqn:E; [|reflexivity].
    apply hm_mem_spec in E. unfold rename in E. apply filter_In in E as [_ E].
    apply Bool.negb_true_iff in E. apply hm_mem_spec in X. congruence. }
  assert (ResidualFixed : forall x, In x protected ->
    type_subst residual (TVar x) = TVar x).
  { intros x X. unfold residual. simpl. rewrite subst_unfreshen_avoids.
    - reflexivity.
    - unfold avoid. apply in_or_app. now left. }
  assert (Recover : forall t, In t types ->
    type_subst residual (type_subst fresh t) = t).
  { intros t T. symmetry. rewrite <- (type_subst_empty t) at 1.
    unfold residual, fresh. apply hm_decl_freshen_residual_type.
    intros y Y NotRenamed.
    assert (YLeaves : In y leaves).
    { unfold leaves. apply in_or_app. right. apply in_flat_map.
      exists t. auto. }
    assert (YProtected : In y protected).
    { destruct (in_dec Nat.eq_dec y protected); [assumption|].
      exfalso. apply NotRenamed. unfold rename. apply filter_In. split.
      - exact YLeaves.
      - apply Bool.negb_true_iff.
        destruct (existsb (Nat.eqb y) protected) eqn:E; [|reflexivity].
        apply hm_mem_spec in E. contradiction. }
    split; [reflexivity|]. unfold avoid. apply in_or_app. now left. }
  exists bound, safe_model, residual, fresh.
  split; [unfold bound; lia|]. split; [exact Below|]. split; [exact Safe|].
  split; [exact ActualSafe|]. split.
  - intros x. unfold safe_model. now rewrite <- type_subst_compose.
  - split; [exact FreshFixed|].
    split; [exact ResidualFixed|]. split; [exact Recover|].
    intros x X. unfold safe_model. rewrite <- type_subst_compose.
    rewrite <- (type_subst_empty (type_subst model (TVar x))) at 1.
    unfold residual, fresh. apply hm_decl_freshen_residual_type.
    intros y Y NotRenamed.
    assert (YLeaves : In y leaves).
    { unfold leaves. apply in_or_app. left. apply in_flat_map. exists x.
      split; [|exact Y].
      apply in_seq. lia. }
    assert (YProtected : In y protected).
    { destruct (in_dec Nat.eq_dec y protected); [assumption|].
      exfalso. apply NotRenamed. unfold rename. apply filter_In. split.
      - exact YLeaves.
      - apply Bool.negb_true_iff.
        destruct (existsb (Nat.eqb y) protected) eqn:E; [|reflexivity].
        apply hm_mem_spec in E. contradiction. }
    split; [reflexivity|]. unfold avoid. apply in_or_app. now left.
Qed.

(** Композиция двух безопасных подстановок безопасна: вторая проверяется
    уже относительно образа окружения после первой. *)
Lemma hm_decl_env_subst_compose_safe : forall g sigma delta,
  env_subst_safe sigma g ->
  env_subst_safe delta (env_subst sigma g) ->
  env_subst_safe (subst_compose delta sigma) g.
Proof.
  intros g sigma delta SigmaSafe DeltaSafe s S x u y X Lookup Y.
  assert (XBody : In x (type_fv (scheme_body s)) /\
    ~ In x (scheme_bound s)) by (now apply scheme_fv_spec).
  assert (ImageFree : forall z, In z (type_fv (type_subst sigma (TVar x))) ->
    In z (scheme_fv (scheme_subst sigma s))).
  { intros z Z. apply scheme_fv_spec. split.
    - unfold scheme_subst. simpl. apply type_subst_fv_spec.
      exists x. split; [exact (proj1 XBody)|].
      simpl in Z |- *. rewrite subst_lookup_exclude.
      destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:B.
      + apply hm_mem_spec in B. exfalso. exact (proj2 XBody B).
      + exact Z.
    - unfold scheme_subst. simpl.
      simpl in Z. destruct (subst_lookup x sigma) as [v|] eqn:E.
      + eapply SigmaSafe; eauto.
      + simpl in Z. destruct Z as [<-|[]]. exact (proj2 XBody). }
  assert (Z : In y (type_fv
    (type_subst delta (type_subst sigma (TVar x))))).
  { rewrite type_subst_compose. simpl. now rewrite Lookup. }
  apply type_subst_fv_spec in Z as [z [Z D]].
  assert (Free : In z (scheme_fv (scheme_subst sigma s))) by now apply ImageFree.
  assert (Member : In (scheme_subst sigma s) (env_subst sigma g)).
  { unfold env_subst. now apply in_map. }
  simpl in D. destruct (subst_lookup z delta) as [v|] eqn:E.
  - exact (DeltaSafe (scheme_subst sigma s) Member z v y Free E D).
  - simpl in D. destruct D as [<-|[]].
    apply scheme_fv_spec in Free. exact (proj2 Free).
Qed.

(** Совпадения значений переменных достаточно для совпадения подстановок
    на типе, в том числе если одно из значений задано явно тождественно. *)
Lemma hm_decl_type_subst_values_ext : forall t sigma theta,
  (forall x, In x (type_fv t) ->
    type_subst sigma (TVar x) = type_subst theta (TVar x)) ->
  type_subst sigma t = type_subst theta t.
Proof.
  induction t; intros sigma theta Agree; simpl in *; try reflexivity.
  - apply Agree. now left.
  - f_equal; [apply IHt1|apply IHt2]; intros x X; apply Agree;
      apply in_or_app; auto.
  - f_equal; [apply IHt1|apply IHt2]; intros x X; apply Agree;
      apply in_or_app; auto.
Qed.

(** При безопасной первой подстановке факторизация на свободных именах
    совпадает с последовательной подстановкой во всём окружении. Кванторы
    обеих стадий защищаются буквально, без равенства доказательств. *)
Lemma hm_decl_factor_env_equal : forall g sigma theta delta,
  env_subst_safe sigma g ->
  (forall x, In x (env_fv g) ->
    type_subst theta (TVar x) =
      type_subst delta (type_subst sigma (TVar x))) ->
  env_subst delta (env_subst sigma g) = env_subst theta g.
Proof.
  intros g sigma theta delta Safe Factor.
  unfold env_subst. rewrite map_map. apply map_ext_in. intros s S.
  destruct s as [bound body nodup].
  assert (SSafe : scheme_subst_safe sigma
    {| scheme_bound := bound; scheme_body := body;
       scheme_bound_nodup := nodup |}) by (apply Safe; exact S).
  unfold scheme_subst. simpl.
  f_equal. rewrite type_subst_compose.
  apply hm_decl_type_subst_values_ext. intros x X.
  simpl. rewrite subst_lookup_compose.
  repeat rewrite subst_lookup_exclude.
  destruct (existsb (Nat.eqb x) bound) eqn:B.
  - reflexivity.
  - assert (XFree : In x (scheme_fv
      {| scheme_bound := bound; scheme_body := body;
         scheme_bound_nodup := nodup |})).
    { apply scheme_fv_spec. simpl. split; [exact X|].
      intro I. apply hm_mem_spec in I. congruence. }
    assert (XEnv : In x (env_fv g)).
    { unfold env_fv. apply in_flat_map.
      exists {| scheme_bound := bound; scheme_body := body;
        scheme_bound_nodup := nodup |}. auto. }
    specialize (Factor x XEnv). simpl in Factor.
    destruct (subst_lookup x sigma) as [v|] eqn:Lookup.
    + assert (Avoid : forall y, In y (type_fv v) -> ~ In y bound).
      { intros y Y. exact (SSafe x v y XFree Lookup Y). }
      assert (Same : type_subst
        (filter (fun q => negb (existsb (Nat.eqb (fst q)) bound)) delta) v =
        type_subst delta v).
      { apply type_subst_ext. intros y Y. rewrite subst_lookup_exclude.
        destruct (existsb (Nat.eqb y) bound) eqn:E; [|reflexivity].
        apply hm_mem_spec in E. exfalso. exact (Avoid y Y E). }
      rewrite Same. exact (eq_sym Factor).
    + exact (eq_sym Factor).
Qed.

(** Перенос второго подвывода после факторизации первого: остаток безопасен,
    композиция пригодна для исходного окружения, а типизация переносится
    общей теоремой подстановки. *)
Theorem hm_decl_factor_typing_transfer : forall g e t sigma theta delta,
  env_subst_safe sigma g ->
  env_subst_safe theta g ->
  (forall x, In x (env_fv g) ->
    type_subst theta (TVar x) =
      type_subst delta (type_subst sigma (TVar x))) ->
  hm_has_type (env_subst sigma g) e t ->
  env_subst_safe (subst_compose delta sigma) g /\
  hm_has_type (env_subst theta g) e (type_subst delta t).
Proof.
  intros g e t sigma theta delta SigmaSafe Safe Factor Typed.
  assert (DeltaSafe : env_subst_safe delta (env_subst sigma g)).
  { eapply hm_decl_factor_env_safe; eauto. }
  split.
  - now apply hm_decl_env_subst_compose_safe.
  - rewrite <- (hm_decl_factor_env_equal g sigma theta delta SigmaSafe Factor).
    now apply hm_typing_type_subst.
Qed.

(** Совместная принципиальность для семейства безопасных подстановок Γ. *)
Definition hm_decl_family_property (e : hm_expr) : Prop :=
  forall g protected,
  (exists theta t,
    env_subst_safe theta g /\
    (forall x, In x protected -> type_subst theta (TVar x) = TVar x) /\
    hm_has_type (env_subst theta g) e t) ->
  exists principal result,
    env_subst_safe principal g /\
    (forall x, In x protected ->
      type_subst principal (TVar x) = TVar x) /\
    hm_has_type (env_subst principal g) e result /\
    forall theta t,
      env_subst_safe theta g ->
      (forall x, In x protected -> type_subst theta (TVar x) = TVar x) ->
      hm_has_type (env_subst theta g) e t ->
      exists residual,
        (forall x, In x protected ->
          type_subst residual (TVar x) = TVar x) /\
        (forall x, In x (env_fv g) ->
          type_subst theta (TVar x) =
            type_subst residual (type_subst principal (TVar x))) /\
        t = type_subst residual result.

(** Семейная принципиальность влечёт обычную принципиальность при
    фиксированном Γ: его свободные имена включаются в защищённые порты,
    а остаток ограничивается переменными обобщения. *)
Theorem hm_decl_family_to_principal : forall e,
  hm_decl_family_property e ->
  forall g, (exists t, hm_has_type g e t) ->
  exists principal, hm_decl_principal_type g e principal.
Proof.
  intros e Family g [t Typed].
  assert (EmptySafe : env_subst_safe [] g).
  { unfold env_subst_safe, scheme_subst_safe. simpl. congruence. }
  assert (FamilyTyped : exists theta u,
    env_subst_safe theta g /\
    (forall x, In x (env_fv g) -> type_subst theta (TVar x) = TVar x) /\
    hm_has_type (env_subst theta g) e u).
  { exists [], t. split; [exact EmptySafe|]. split; [intros; reflexivity|].
    now rewrite hm_decl_env_subst_empty. }
  destruct (Family g (env_fv g) FamilyTyped)
    as [sigma [principal [SigmaSafe [SigmaFixed [Principal Factor]]]]].
  assert (EnvFixed : env_subst sigma g = g).
  { pose proof (hm_decl_factor_env_equal g [] [] sigma EmptySafe) as Equal.
    assert (Ports : forall x, In x (env_fv g) ->
      type_subst [] (TVar x) =
        type_subst sigma (type_subst [] (TVar x))).
    { intros x X. simpl. symmetry. exact (SigmaFixed x X). }
    specialize (Equal Ports). now rewrite !hm_decl_env_subst_empty in Equal. }
  exists principal. split.
  - now rewrite EnvFixed in Principal.
  - intros u U.
    assert (U' : hm_has_type (env_subst [] g) e u).
    { now rewrite hm_decl_env_subst_empty. }
    destruct (Factor [] u EmptySafe ltac:(intros; reflexivity) U')
      as [delta [DeltaFixed [_ Result]]].
    apply Gen_instance_iff. exists (subst_restrict (gen_vars g principal) delta).
    split.
    + intros x X. rewrite subst_lookup_restrict.
      destruct (existsb (Nat.eqb x) (gen_vars g principal)) eqn:E;
        [|reflexivity].
      apply hm_mem_spec, gen_vars_spec in E. tauto.
    + rewrite Result. apply hm_decl_type_subst_values_ext. intros x X.
      simpl. rewrite subst_lookup_restrict.
      destruct (existsb (Nat.eqb x) (gen_vars g principal)) eqn:E;
        [reflexivity|].
      assert (InEnv : In x (env_fv g)).
      { destruct (in_dec Nat.eq_dec x (env_fv g)); [assumption|].
        assert (InGen : In x (gen_vars g principal)).
        { apply gen_vars_spec. auto. }
        apply hm_mem_spec in InGen. congruence. }
      symmetry. exact (DeltaFixed x InEnv).
Qed.

(** Свежая копия обобщаемых имён принципиального RHS остаётся
    принципиальной. Множество запрета может дополнительно содержать
    защищённые имена и поддержку конкретного остатка. *)
Lemma hm_decl_principal_freshen : forall g e principal avoid,
  hm_decl_principal_type g e principal ->
  (forall x, In x (env_fv g) -> In x avoid) ->
  (forall x, In x (type_fv principal) -> In x avoid) ->
  hm_decl_principal_type g e
    (type_subst (subst_freshen (gen_vars g principal) avoid []) principal).
Proof.
  intros g e principal avoid [Typed Covers] EnvAvoid TypeAvoid.
  set (xs := gen_vars g principal).
  set (fresh := subst_freshen xs avoid []).
  set (renamed := type_subst fresh principal).
  assert (Forward : instance (Gen g principal) renamed).
  { apply Gen_instance_subst. intros x X. unfold fresh, xs.
    symmetry. apply (subst_freshen_Gen_env g principal avoid [] x X). }
  assert (Backward : instance (Gen g renamed) principal).
  { assert (Equal : type_subst (subst_unfreshen xs avoid []) renamed =
      principal).
    { unfold renamed, fresh.
      rewrite <- (transfer_type_freshen principal xs avoid [] []).
      - rewrite transfer_type_empty. apply instantiate_type_identity.
      - intros x y X Y. simpl in Y. destruct Y as [E|[]]. subst y.
        now apply TypeAvoid. }
    rewrite <- Equal. apply Gen_instance_subst. intros x X.
    apply subst_unfreshen_avoids. now apply EnvAvoid. }
  split.
  - eapply hm_decl_gen_instance_typable; eauto.
  - intros t D. eapply hm_decl_gen_instance_transitive with (b := principal).
    + exact Backward.
    + now apply Covers.
Qed.

(** Кванторы свежо обобщённого типа не встречаются в конечном множестве
    запрета, если оно покрывает свободные имена окружения. *)
Lemma hm_decl_freshen_gen_bounds_avoid : forall g principal avoid,
  (forall x, In x (env_fv g) -> In x avoid) ->
  forall y, In y (gen_vars g
    (type_subst (subst_freshen (gen_vars g principal) avoid []) principal)) ->
    ~ In y avoid.
Proof.
  intros g principal avoid EnvAvoid y Bound InAvoid.
  apply gen_vars_spec in Bound as [InType NotEnv].
  apply type_subst_fv_spec in InType as [z [Z Image]].
  simpl in Image. rewrite subst_lookup_freshen in Image.
  destruct (existsb (Nat.eqb z) (gen_vars g principal)) eqn:E.
  - simpl in Image. destruct Image as [<-|[]].
    now apply (fresh_name_not_in avoid z).
  - simpl in Image. destruct Image as [<-|[]]. apply NotEnv.
    destruct (in_dec Nat.eq_dec z (env_fv g)); [assumption|].
    assert (InXs : In z (gen_vars g principal)) by (apply gen_vars_spec; auto).
    apply hm_mem_spec in InXs. congruence.
Qed.

(** Если свежие имена обобщения выбраны вне Γ и образов переменных RHS,
    произвольный данный остаток не захватывается свежей схемой. *)
Lemma hm_decl_freshen_gen_safe : forall g principal theta avoid,
  (forall x, In x (env_fv g) -> In x avoid) ->
  (forall x, In x (subst_type_support theta principal) -> In x avoid) ->
  scheme_subst_safe theta
    (Gen g (type_subst
      (subst_freshen (gen_vars g principal) avoid []) principal)).
Proof.
  intros g principal theta avoid EnvAvoid SupportAvoid.
  set (xs := gen_vars g principal).
  set (renamed := type_subst (subst_freshen xs avoid []) principal).
  assert (BoundAvoid : forall y, In y (gen_vars g renamed) -> ~ In y avoid).
  { unfold renamed, xs. now apply hm_decl_freshen_gen_bounds_avoid. }
  intros x u y Free Lookup Y Bound.
  apply Gen_fv_spec in Free as [InType XEnv].
  assert (Original : In x (type_fv principal)).
  { unfold renamed in InType.
    apply type_subst_fv_spec in InType as [z [Z Image]].
    simpl in Image. rewrite subst_lookup_freshen in Image.
    destruct (existsb (Nat.eqb z) xs) eqn:E.
    - simpl in Image. destruct Image as [<-|[]].
      exfalso. apply (fresh_name_not_in avoid z). now apply EnvAvoid.
    - simpl in Image. destruct Image as [<-|[]]. exact Z. }
  apply (BoundAvoid y Bound). apply SupportAvoid.
  unfold subst_type_support. apply in_flat_map. exists x. split; [exact Original|].
  simpl. now rewrite Lookup.
Qed.

(** Обобщение экземпляра не выходит за схему, свободные имена которой
    принадлежат окружению: внешняя подстановка их не изменяет. *)
Lemma hm_decl_instance_gen_dominates : forall g s a,
  (forall x, In x (scheme_fv s) -> In x (env_fv g)) ->
  instance s a ->
  forall t, instance (Gen g a) t -> instance s t.
Proof.
  intros g s a Support Inst t General.
  apply Gen_instance_iff in General as [theta [Fixed Equal]].
  assert (Transfer : scheme_transfer theta s s).
  { eapply scheme_transfer_ext; [|apply scheme_transfer_refl].
    intros x X. simpl. symmetry. apply Fixed, Support, X. }
  pose proof (scheme_transfer_instance theta s s a Transfer Inst) as Result.
  now rewrite Equal in Result.
Qed.

(** При безопасной подстановке каждый экземпляр полученной схемы является
    смешанным экземпляром исходной; поэтому произвольный перенос схемы
    допускает все экземпляры подставленной схемы. *)
Lemma hm_decl_subst_scheme_transfer_dominates : forall theta s target,
  scheme_subst_safe theta s ->
  scheme_transfer theta s target ->
  forall t, instance (scheme_subst theta s) t -> instance target t.
Proof.
  intros theta s target Safe Transfer t [local Equal].
  specialize (Transfer local).
  unfold instantiate, scheme_subst in Equal. simpl in Equal.
  rewrite scheme_subst_instantiate_type in Equal.
  - now rewrite Equal in Transfer.
  - intros x u y X NotBound Lookup Y.
    eapply Safe; [|exact Lookup|exact Y].
    apply scheme_fv_spec. auto.
Qed.

(** Свободные имена безопасно подставленной схемы, зависевшей только от Γ,
    входят в свободные имена подставленного Γ. *)
Lemma hm_decl_scheme_subst_fv_env : forall g s theta,
  env_subst_safe theta g ->
  (forall x, In x (scheme_fv s) -> In x (env_fv g)) ->
  forall y, In y (scheme_fv (scheme_subst theta s)) ->
    In y (env_fv (env_subst theta g)).
Proof.
  intros g s theta Safe Support y Y.
  apply scheme_fv_spec in Y as [Body NotBound].
  unfold scheme_subst in Body, NotBound. simpl in Body, NotBound.
  apply type_subst_fv_spec in Body as [x [X Image]].
  assert (Free : ~ In x (scheme_bound s)).
  { intro B. apply hm_mem_spec in B. simpl in Image.
    rewrite subst_lookup_exclude, B in Image.
    simpl in Image. destruct Image as [<-|[]].
    apply NotBound. now apply hm_mem_spec. }
  assert (XFree : In x (scheme_fv s)).
  { apply scheme_fv_spec. auto. }
  apply (hm_decl_env_subst_image_fv g theta x y Safe (Support x XFree)).
  simpl in Image |- *. rewrite subst_lookup_exclude in Image.
  destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E.
  - apply hm_mem_spec in E. contradiction.
  - exact Image.
Qed.

(** Каждый свободный лист подставленного окружения происходит от образа
    одного из свободных имён исходного окружения, а не от квантора схемы. *)
Lemma hm_decl_env_subst_fv_origin : forall g theta y,
  In y (env_fv (env_subst theta g)) ->
  exists x, In x (env_fv g) /\
    In y (type_fv (type_subst theta (TVar x))).
Proof.
  intros g theta y Y. unfold env_fv in Y. apply in_flat_map in Y as [r [R Y]].
  unfold env_subst in R. apply in_map_iff in R as [s [<- S]].
  apply scheme_fv_spec in Y as [Body NotBound].
  unfold scheme_subst in Body, NotBound. simpl in Body, NotBound.
  apply type_subst_fv_spec in Body as [x [X Image]].
  assert (Free : ~ In x (scheme_bound s)).
  { intro B. apply hm_mem_spec in B. simpl in Image.
    rewrite subst_lookup_exclude, B in Image.
    simpl in Image. destruct Image as [<-|[]].
    apply NotBound. now apply hm_mem_spec. }
  exists x. split.
  - unfold env_fv. apply in_flat_map. exists s. split; [exact S|].
    apply scheme_fv_spec. auto.
  - simpl in Image |- *. rewrite subst_lookup_exclude in Image.
    destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E.
    + apply hm_mem_spec in E. contradiction.
    + exact Image.
Qed.

(** Конечное переименование, обратимое на FV окружения и RHS, переносит
    любой экземпляр подставленной схемы обобщения в обобщение
    переименованного RHS. Буквальное равенство списков кванторов не нужно. *)
Theorem hm_decl_gen_rename_instance :
  forall g old ren back t,
  scheme_subst_safe ren (Gen g old) ->
  (forall x, In x (type_fv old ++ env_fv g) ->
    type_subst back (type_subst ren (TVar x)) = TVar x) ->
  instance (scheme_subst ren (Gen g old)) t ->
  instance (Gen (env_subst ren g) (type_subst ren old)) t.
Proof.
  intros g old ren back t Safe Recover [local Equal].
  set (bound := gen_vars g old).
  set (key := hm_decl_rename_image ren).
  set (value := fun x =>
    match subst_lookup x local with Some v => v | None => TVar x end).
  set (mapped := map (fun x => (key x, value x)) bound).
  assert (Names : forall x, In x (type_fv old ++ env_fv g) ->
    type_subst ren (TVar x) = TVar (key x)).
  { intros x X. destruct (hm_decl_type_recovery_name ren back x (Recover x X))
      as [y [Image _]].
    unfold key, hm_decl_rename_image. now rewrite Image. }
  assert (Inject : forall x y,
    In x (type_fv old ++ env_fv g) ->
    In y (type_fv old ++ env_fv g) -> key x = key y -> x = y).
  { intros x y X Y Key.
    eapply hm_decl_type_recovery_injective; [apply Recover; exact X|
      apply Recover; exact Y|].
    now rewrite (Names x X), (Names y Y), Key. }
  assert (BoundType : forall x, In x bound -> In x (type_fv old)).
  { intros x X. unfold bound in X. apply gen_vars_spec in X. tauto. }
  assert (BoundNotEnv : forall x, In x bound -> ~ In x (env_fv g)).
  { intros x X. unfold bound in X. apply gen_vars_spec in X. tauto. }
  assert (Disjoint : forall x, In x bound ->
    ~ In (key x) (env_fv (env_subst ren g))).
  { intros x X Y. apply hm_decl_env_subst_fv_origin in Y as [z [Z Image]].
    rewrite (Names z ltac:(apply in_or_app; now right)) in Image.
    simpl in Image. destruct Image as [EqLeaf|[]].
    assert (x = z).
    { apply Inject; [apply in_or_app; left; now apply BoundType|
        apply in_or_app; now right|].
      symmetry. exact EqLeaf. }
    subst z. exact (BoundNotEnv x X Z). }
  assert (BoundLookup : forall x, In x bound ->
    subst_lookup (key x) mapped = Some (value x)).
  { intros x X. unfold mapped. apply hm_decl_lookup_renamed_map; [exact X|].
    intros y Y E. apply Inject; [apply in_or_app; left; now apply BoundType|
      apply in_or_app; left; now apply BoundType|exact E]. }
  assert (OutsideLookup : forall x, In x (type_fv old) -> ~ In x bound ->
    subst_lookup (key x) mapped = None).
  { intros x X NotBound.
    destruct (subst_lookup (key x) mapped) as [u|] eqn:E; [|reflexivity].
    apply subst_lookup_in_domain in E. unfold mapped in E.
    rewrite map_map in E. apply in_map_iff in E as [y [Key Y]].
    simpl in Key. exfalso. apply NotBound.
    assert (x = y).
    { apply Inject; [apply in_or_app; now left|
        apply in_or_app; left; now apply BoundType|].
      symmetry. exact Key. }
    now subst y. }
  apply Gen_instance_iff. exists mapped. split.
  - intros y Y. destruct (subst_lookup y mapped) as [u|] eqn:E; [|reflexivity].
    apply subst_lookup_in_domain in E. unfold mapped in E.
    rewrite map_map in E. apply in_map_iff in E as [x [Key X]].
    simpl in Key. subst y. exact (False_rect _ (Disjoint x X Y)).
  - unfold instantiate, scheme_subst in Equal. simpl in Equal.
    rewrite scheme_subst_instantiate_type in Equal.
    + rewrite <- Equal. apply hm_decl_rename_transfer_type with (key := key).
      * intros x X. apply Names, in_or_app. now left.
      * intros x X B. exact (BoundLookup x B).
      * exact OutsideLookup.
    + intros x v y X NotBound Lookup Y.
      eapply Safe; [|exact Lookup|exact Y].
      apply scheme_fv_spec. simpl. auto.
Qed.

(** Структурный случай переменной для семейства окружений: связанные
    переменные выбранной схемы копируются свежо один раз, а произвольный
    экземпляр и подстановка Γ факторизуются одним конечным остатком. *)
Theorem hm_decl_family_variable : forall index,
  hm_decl_family_property (EVar index).
Proof.
  intros index g protected [theta [t [Safe [Fixed Typed]]]].
  inversion Typed as [g' index' s' t' Lookup Inst| | | | | |]; subst.
  unfold env_subst in Lookup. rewrite nth_error_map in Lookup.
  destruct (nth_error g index) as [s|] eqn:Selected; [|discriminate].
  inversion Lookup; subst s'.
  set (bound := scheme_bound s).
  set (body := scheme_body s).
  set (avoid := protected ++ env_fv g ++ type_fv body).
  set (principal := type_subst (subst_freshen bound avoid []) body).
  assert (Instance : instance s principal).
  { exists (subst_freshen bound avoid []). unfold instantiate.
    change (instantiate_type bound (subst_freshen bound avoid []) body =
      type_subst (subst_freshen bound avoid []) body).
    apply instantiate_type_as_subst. intros x X NotBound.
    rewrite subst_lookup_freshen.
    destruct (existsb (Nat.eqb x) bound) eqn:E; [|reflexivity].
    apply hm_mem_spec in E. contradiction. }
  exists [], principal. split.
  - unfold env_subst_safe, scheme_subst_safe. simpl. congruence.
  - split; [intros; reflexivity|]. split.
    + rewrite hm_decl_env_subst_empty. eapply HT_Var; eauto.
    + intros rho u RSafe RFixed Derivation.
      inversion Derivation as [g' index' s'' u' At Use| | | | | |]; subst.
      unfold env_subst in At. rewrite nth_error_map, Selected in At.
      inversion At; subst s''.
      destruct Use as [local Equal].
      assert (Transfer : instantiate (scheme_subst rho s) local =
        transfer_type bound rho local body).
      { unfold instantiate, scheme_subst, bound, body. simpl.
        apply scheme_subst_instantiate_type.
        intros x v y X NotBound V Y.
        eapply RSafe; [eapply nth_error_In; exact Selected| |exact V|exact Y].
        apply scheme_fv_spec. auto. }
      set (residual := subst_unfreshen bound avoid local ++ rho).
      exists residual. split.
      * intros x X. unfold residual. simpl. rewrite hm_decl_subst_lookup_app.
        rewrite subst_unfreshen_avoids.
        -- apply RFixed. exact X.
        -- unfold avoid. apply in_or_app. now left.
      * split.
        -- intros x X. unfold residual. simpl. rewrite hm_decl_subst_lookup_app.
           rewrite subst_unfreshen_avoids.
           ++ reflexivity.
           ++ unfold avoid. apply in_or_app. right.
              apply in_or_app. now left.
        -- unfold principal, residual.
           rewrite <- hm_decl_freshen_transfer_append.
           ++ rewrite <- Transfer. exact (eq_sym Equal).
           ++ intros x X. unfold avoid. apply in_or_app. right.
              apply in_or_app. now right.
Qed.

(** Структурный шаг λ для семейства окружений. Свежий параметр служит
    дополнительным портом тела; одно остаточное отображение факторизует и
    этот порт, и все свободные имена исходного окружения. *)
Theorem hm_decl_family_lambda_step : forall body,
  hm_decl_family_property body -> hm_decl_family_property (ELam body).
Proof.
  intros body BodyIH g protected Typable.
  destruct Typable as [theta [t [Safe [Fixed Typed]]]].
  inversion Typed as [| | |g' e' arg output Body| | |]; subst.
  set (p := fresh_name (protected ++ env_fv g) 0).
  assert (FreshProtected : ~ In p protected).
  { intro P. unfold p in P.
    apply (fresh_name_not_in (protected ++ env_fv g) 0).
    apply in_or_app. now left. }
  assert (FreshEnv : ~ In p (env_fv g)).
  { intro P. unfold p in P.
    apply (fresh_name_not_in (protected ++ env_fv g) 0).
    apply in_or_app. now right. }
  assert (Extended : forall rho a,
    env_subst rho g = env_subst ((p, a) :: rho) g /\
    (env_subst_safe rho g ->
      env_subst_safe ((p, a) :: rho) (mono (TVar p) :: g)) /\
    ((forall x, In x protected ->
      type_subst rho (TVar x) = TVar x) ->
     (forall x, In x protected ->
      type_subst ((p, a) :: rho) (TVar x) = TVar x))).
  { intros rho a.
    destruct (hm_decl_env_subst_extend_fresh g rho p a FreshEnv)
      as [Same SafeExtend].
    split; [symmetry; exact Same|]. split.
    - intros RSafe s [Equal|Member].
      + subst s. apply scheme_subst_safe_mono.
      + apply SafeExtend; assumption.
    - intros RFixed x X. simpl.
      assert (x <> p) by (intro E; subst x; contradiction).
      apply Nat.eqb_neq in H. rewrite H. apply RFixed. exact X. }
  assert (BodyTypable : exists rho u,
    env_subst_safe rho (mono (TVar p) :: g) /\
    (forall x, In x protected -> type_subst rho (TVar x) = TVar x) /\
    hm_has_type (env_subst rho (mono (TVar p) :: g)) body u).
  { exists ((p, arg) :: theta), output.
    destruct (Extended theta arg) as [Same [SafeExt FixedExt]].
    split; [now apply SafeExt|]. split; [now apply FixedExt|].
    simpl. rewrite scheme_subst_mono. simpl. rewrite Nat.eqb_refl.
    rewrite <- Same. exact Body. }
  destruct (BodyIH (mono (TVar p) :: g) protected BodyTypable)
    as [sigma [b [SigmaSafe [SigmaFixed [BodyPrincipal Factor]]]]].
  exists sigma, (TArrow (type_subst sigma (TVar p)) b).
  split.
  - intros s S. apply SigmaSafe. now right.
  - split; [exact SigmaFixed|]. split.
    + apply HT_Lam. simpl in BodyPrincipal.
      now rewrite scheme_subst_mono in BodyPrincipal.
    + intros rho t RSafe RFixed Derivation.
      inversion Derivation as [| | |g' e' a u Body'| | |]; subst.
      destruct (Extended rho a) as [Same [SafeExt FixedExt]].
      assert (BodyInstance :
        hm_has_type (env_subst ((p, a) :: rho) (mono (TVar p) :: g))
          body u).
      { simpl. rewrite scheme_subst_mono. simpl. rewrite Nat.eqb_refl.
        rewrite <- Same. exact Body'. }
      destruct (Factor ((p, a) :: rho) u (SafeExt RSafe)
        (FixedExt RFixed) BodyInstance) as [delta [DeltaFixed [Ports Out]]].
      exists delta. split; [exact DeltaFixed|]. split.
      * intros x X. specialize (Ports x).
        assert (InEnv : In x (env_fv (mono (TVar p) :: g))).
        { simpl. now right. }
        specialize (Ports InEnv). simpl in Ports.
        assert (x <> p) by (intro E; subst x; contradiction).
        apply Nat.eqb_neq in H. rewrite H in Ports. exact Ports.
      * simpl. f_equal; [|exact Out].
        specialize (Ports p).
        assert (InEnv : In p (env_fv (mono (TVar p) :: g))).
        { simpl. now left. }
        specialize (Ports InEnv). simpl in Ports.
        now rewrite Nat.eqb_refl in Ports.
Qed.

(** Структурный шаг пары: мономорфный хвостовой порт заставляет остаток
    второй индукционной гипотезы факторизовать весь результат первой ветви. *)
Theorem hm_decl_family_pair_step : forall left right,
  hm_decl_family_property left -> hm_decl_family_property right ->
  hm_decl_family_property (EPair left right).
Proof.
  intros left right LeftIH RightIH g protected Typable.
  destruct Typable as [theta [t [Safe [Fixed Typed]]]].
  inversion Typed as [| | | | |g' l r a b LeftTyped RightTyped|]; subst.
  destruct (LeftIH g protected
    ltac:(exists theta, a; repeat split; assumption))
    as [sigma [first [SigmaSafe [SigmaFixed [FirstTyped FirstFactor]]]]].
  destruct (FirstFactor theta a Safe Fixed LeftTyped)
    as [delta [DeltaFixed [FirstPorts FirstResult]]].
  assert (DeltaSafe : env_subst_safe delta (env_subst sigma g)).
  { exact (hm_decl_factor_env_safe g sigma theta delta Safe FirstPorts). }
  assert (EnvEqual : env_subst delta (env_subst sigma g) = env_subst theta g).
  { exact (hm_decl_factor_env_equal g sigma theta delta SigmaSafe FirstPorts). }
  set (port_env := env_subst sigma g ++ [mono first]).
  assert (PortEnv : forall rho,
    env_subst rho port_env =
    env_subst rho (env_subst sigma g) ++ [mono (type_subst rho first)]).
  { intros rho. unfold port_env, env_subst. rewrite map_app. simpl.
    now rewrite scheme_subst_mono. }
  assert (ExtendSafe : forall rho,
    env_subst_safe rho (env_subst sigma g) -> env_subst_safe rho port_env).
  { intros rho RSafe s S. unfold port_env in S. apply in_app_or in S.
    destruct S as [S|[<-|[]]]; [now apply RSafe|apply scheme_subst_safe_mono]. }
  assert (RightScope : hm_decl_expr_scoped (length (env_subst sigma g)) right).
  { pose proof (hm_decl_typing_scoped _ _ _ RightTyped) as Scope.
    unfold env_subst in *. now rewrite !length_map in *. }
  assert (SecondTypable : exists rho u,
    env_subst_safe rho port_env /\
    (forall x, In x protected -> type_subst rho (TVar x) = TVar x) /\
    hm_has_type (env_subst rho port_env) right u).
  { exists delta, b. split; [now apply ExtendSafe|].
    split; [exact DeltaFixed|]. rewrite PortEnv, EnvEqual.
    now apply hm_decl_typing_append. }
  destruct (RightIH port_env protected SecondTypable)
    as [tau [second [TauSafePort [TauFixed [SecondTypedPort SecondFactor]]]]].
  assert (TauSafe : env_subst_safe tau (env_subst sigma g)).
  { intros s S. apply TauSafePort. unfold port_env.
    apply in_or_app. now left. }
  assert (SecondTyped :
    hm_has_type (env_subst tau (env_subst sigma g)) right second).
  { rewrite PortEnv in SecondTypedPort.
    eapply hm_decl_typing_remove_tail; [|exact SecondTypedPort].
    unfold env_subst. rewrite length_map. exact RightScope. }
  set (combined := subst_compose tau sigma).
  assert (CombinedSafe : env_subst_safe combined g).
  { unfold combined. now apply hm_decl_env_subst_compose_safe. }
  assert (CombinedFixed : forall x, In x protected ->
    type_subst combined (TVar x) = TVar x).
  { intros x X. unfold combined. rewrite <- type_subst_compose.
    rewrite (SigmaFixed x X). now apply TauFixed. }
  assert (CombinedEnv :
    env_subst tau (env_subst sigma g) = env_subst combined g).
  { apply hm_decl_factor_env_equal; [exact SigmaSafe|].
    intros x X. unfold combined. now rewrite <- type_subst_compose. }
  assert (FirstCombined :
    hm_has_type (env_subst combined g) left (type_subst tau first)).
  { destruct (hm_decl_factor_typing_transfer g left first sigma combined tau
      SigmaSafe CombinedSafe
      ltac:(intros x X; unfold combined; now rewrite <- type_subst_compose)
      FirstTyped) as [_ D]. exact D. }
  exists combined, (TPair (type_subst tau first) second).
  split; [exact CombinedSafe|]. split; [exact CombinedFixed|]. split.
  - apply HT_Pair; [exact FirstCombined|]. now rewrite <- CombinedEnv.
  - intros rho u RSafe RFixed Derivation.
    inversion Derivation as [| | | | |g' l r x y L R|]; subst.
    destruct (FirstFactor rho x RSafe RFixed L)
      as [eta [EtaFixed [EtaPorts EtaResult]]].
    assert (EtaSafe : env_subst_safe eta (env_subst sigma g)).
    { exact (hm_decl_factor_env_safe g sigma rho eta RSafe EtaPorts). }
    assert (EtaEnv :
      env_subst eta (env_subst sigma g) = env_subst rho g).
    { exact (hm_decl_factor_env_equal g sigma rho eta SigmaSafe EtaPorts). }
    assert (R' : hm_has_type (env_subst eta (env_subst sigma g)) right y).
    { now rewrite EtaEnv. }
    assert (RPort : hm_has_type (env_subst eta port_env) right y).
    { rewrite PortEnv. now apply hm_decl_typing_append. }
    destruct (SecondFactor eta y (ExtendSafe eta EtaSafe) EtaFixed RPort)
      as [epsilon [EpsilonFixed [EpsilonPorts EpsilonResult]]].
    exists epsilon. split; [exact EpsilonFixed|]. split.
    + intros z Z. rewrite (EtaPorts z Z). unfold combined.
      rewrite <- type_subst_compose.
      assert (Equal :
        type_subst eta (type_subst sigma (TVar z)) =
        type_subst (subst_compose epsilon tau)
          (type_subst sigma (TVar z))).
      { apply hm_decl_type_subst_values_ext. intros v V.
        rewrite <- type_subst_compose. apply EpsilonPorts.
        unfold port_env. rewrite env_fv_app, in_app_iff. left.
        eapply hm_decl_env_subst_image_fv; eauto. }
      rewrite Equal, <- type_subst_compose. reflexivity.
    + simpl. f_equal; [|exact EpsilonResult].
      rewrite EtaResult.
      rewrite type_subst_compose.
      apply hm_decl_type_subst_values_ext. intros v V.
      rewrite <- type_subst_compose. apply EpsilonPorts.
      unfold port_env. rewrite env_fv_app, in_app_iff. right.
      simpl. apply in_or_app. left. now apply mono_fv_spec.
Qed.

(** Структурный шаг применения: относительный унификатор освежается вне
    кванторов схем, а его факторизация сохраняет все защищённые порты. *)
Theorem hm_decl_family_application_step : forall f a,
  hm_decl_family_property f -> hm_decl_family_property a ->
  hm_decl_family_property (EApp f a).
Proof.
  intros f a FnIH ArgIH g protected Typable.
  - destruct Typable as [theta [t [Safe [Fixed Typed]]]].
    inversion Typed as [| | | |g' f' a' arg output FnTyped ArgTyped| |]; subst.
    assert (PairTyped :
      hm_has_type (env_subst theta g) (EPair f a) (TPair (TArrow arg t) arg)).
    { now apply HT_Pair. }
    destruct (hm_decl_family_pair_step f a FnIH ArgIH g protected
      ltac:(exists theta, (TPair (TArrow arg t) arg);
        repeat split; assumption))
      as [sigma [pair_type [SigmaSafe [SigmaFixed [PairPrincipal PairFactor]]]]].
    inversion PairPrincipal as [| | | | |g' f' a' fn_type arg_type Fn Arg|];
      subst.
    destruct (PairFactor theta (TPair (TArrow arg t) arg) Safe Fixed PairTyped)
      as [delta [DeltaFixed [DeltaPorts DeltaResult]]].
    simpl in DeltaResult. injection DeltaResult as FnEqual ArgEqual.
    set (p := fresh_name
      (protected ++ type_fv fn_type ++ type_fv arg_type ++
        env_fv (env_subst sigma g)) 0).
    assert (Fresh : ~ In p
      (protected ++ type_fv fn_type ++ type_fv arg_type ++
        env_fv (env_subst sigma g))).
    { unfold p. apply fresh_name_not_in. }
    assert (Same : forall u, (forall x, In x (type_fv u) -> x <> p) ->
      type_subst ((p, t) :: delta) u = type_subst delta u).
    { intros u NotP. apply type_subst_ext. intros x X. simpl.
      assert (x <> p) by now apply NotP.
      apply Nat.eqb_neq in H. now rewrite H. }
    assert (Model : Forall (fun ab =>
      type_subst ((p, t) :: delta) (fst ab) =
      type_subst ((p, t) :: delta) (snd ab))
      [(fn_type, TArrow arg_type (TVar p))]).
    { constructor; [|constructor]. simpl. rewrite Same.
      - rewrite Same.
        + simpl. rewrite Nat.eqb_refl. now rewrite <- FnEqual, <- ArgEqual.
        + intros x X Equal. subst x. apply Fresh, in_or_app. right.
          apply in_or_app. right. apply in_or_app. now left.
      - intros x X Equal. subst x. apply Fresh, in_or_app. right.
        apply in_or_app. now left. }
    assert (ModelFixed : forall x, In x protected ->
      type_subst ((p, t) :: delta) (TVar x) = TVar x).
    { intros x X. simpl. assert (x <> p).
      { intro E. subst x. apply Fresh, in_or_app. now left. }
      apply Nat.eqb_neq in H. rewrite H. apply DeltaFixed. exact X. }
    assert (DeltaSafe : env_subst_safe delta (env_subst sigma g)).
    { exact (hm_decl_factor_env_safe g sigma theta delta Safe DeltaPorts). }
    assert (ModelSafe : env_subst_safe ((p, t) :: delta) (env_subst sigma g)).
    { destruct (hm_decl_env_subst_extend_fresh (env_subst sigma g) delta p t)
        as [_ Extend]; [|now apply Extend].
      intro P. apply Fresh, in_or_app. right. apply in_or_app. right.
      apply in_or_app. now right. }
    assert (FixedModel : exists rho,
      Forall (fun ab =>
        type_subst rho (fst ab) = type_subst rho (snd ab))
        [(fn_type, TArrow arg_type (TVar p))] /\
      (forall x, In x protected -> type_subst rho (TVar x) = TVar x)).
    { exists ((p, t) :: delta). auto. }
    destruct (hm_unify_finite_relative_principal
      [(fn_type, TArrow arg_type (TVar p))] protected
      (S (names_bound (env_fv (env_subst sigma g) ++
        type_fv fn_type ++ type_fv arg_type ++ [p]))) FixedModel)
      as [bound [unifier [Above [Below [Equations [UnifierFixed Principal]]]]]].
    destruct (Principal ((p, t) :: delta) Model ModelFixed)
      as [witness [WitnessFixed WitnessFactor]].
    assert (ProtectedAvoid : forall s x y,
      In s (env_subst sigma g) -> In x (scheme_fv s) -> In y protected ->
      In y (scheme_bound s) ->
      ~ In y (type_fv (type_subst unifier (TVar x)))).
    { eapply hm_decl_protected_leaf_avoids_capture; [exact ModelSafe| |exact WitnessFixed].
      intros x X. apply WitnessFactor.
      pose proof (names_bound_spec
        (env_fv (env_subst sigma g) ++ type_fv fn_type ++
          type_fv arg_type ++ [p]) x ltac:(apply in_or_app; now left)).
      lia. }
    set (avoid := protected ++ flat_map scheme_bound (env_subst sigma g)).
    set (leaves := flat_map
      (fun x => type_fv (type_subst unifier (TVar x))) (seq 0 bound)).
    set (rename := filter (fun x => negb (existsb (Nat.eqb x) protected)) leaves).
    set (freshener := subst_freshen rename avoid []).
    set (safe_unifier := subst_compose freshener unifier).
    assert (RenameCover : forall x, In x (env_fv (env_subst sigma g)) ->
      forall y, In y (type_fv (type_subst unifier (TVar x))) ->
      ~ In y protected -> In y rename).
    { intros x X y Y NotProtected. unfold rename. apply filter_In. split.
      - unfold leaves. apply in_flat_map. exists x. split; [|exact Y].
        apply in_seq. pose proof (names_bound_spec
          (env_fv (env_subst sigma g) ++ type_fv fn_type ++
            type_fv arg_type ++ [p]) x ltac:(apply in_or_app; now left)).
        lia.
      - apply Bool.negb_true_iff.
        destruct (existsb (Nat.eqb y) protected) eqn:E; [|reflexivity].
        apply hm_mem_spec in E. contradiction. }
    assert (SafeUnifier : env_subst_safe safe_unifier (env_subst sigma g)).
    { unfold safe_unifier, freshener. eapply hm_decl_freshen_images_safe.
      - exact RenameCover.
      - intros s y S Y. unfold avoid. apply in_or_app. right.
        apply in_flat_map. exists s. auto.
      - exact ProtectedAvoid. }
    assert (SafeUnifierFixed : forall x, In x protected ->
      type_subst safe_unifier (TVar x) = TVar x).
    { intros x X. unfold safe_unifier. rewrite <- type_subst_compose.
      rewrite (UnifierFixed x X). unfold freshener. simpl.
      rewrite subst_lookup_freshen.
      destruct (existsb (Nat.eqb x) rename) eqn:E; [|reflexivity].
      apply hm_mem_spec in E. unfold rename in E. apply filter_In in E as [_ E].
      apply Bool.negb_true_iff in E. apply hm_mem_spec in X. congruence. }
    assert (SafeEquations : Forall (fun ab =>
      type_subst safe_unifier (fst ab) = type_subst safe_unifier (snd ab))
      [(fn_type, TArrow arg_type (TVar p))]).
    { unfold safe_unifier. inversion Equations as [|? ? E _]; subst.
      change (type_subst unifier fn_type =
        type_subst unifier (TArrow arg_type (TVar p))) in E.
      constructor; [|constructor].
      change (type_subst (subst_compose freshener unifier) fn_type =
        type_subst (subst_compose freshener unifier)
          (TArrow arg_type (TVar p))).
      rewrite <- !type_subst_compose. now rewrite E. }
    assert (SafePrincipal : forall model,
      Forall (fun ab =>
        type_subst model (fst ab) = type_subst model (snd ab))
        [(fn_type, TArrow arg_type (TVar p))] ->
      (forall x, In x protected -> type_subst model (TVar x) = TVar x) ->
      exists residual,
        (forall x, In x protected -> type_subst residual (TVar x) = TVar x) /\
        forall x, x < bound ->
          type_subst model (TVar x) =
            type_subst residual (type_subst safe_unifier (TVar x))).
    { intros model Work ModelProtected.
      destruct (Principal model Work ModelProtected) as [rho [RhoFixed RhoFactor]].
      exists (subst_unfreshen rename avoid rho). split.
      - intros x X. simpl. rewrite subst_unfreshen_avoids; [reflexivity|].
        unfold avoid. apply in_or_app. now left.
      - intros x X. rewrite (RhoFactor x X).
        unfold safe_unifier. rewrite <- type_subst_compose.
        unfold freshener. apply hm_decl_freshen_residual_type.
        intros y Y NotRenamed.
        assert (YLeaves : In y leaves).
        { unfold leaves. apply in_flat_map. exists x. split; [|exact Y].
          apply in_seq. lia. }
        assert (YProtected : In y protected).
        { destruct (in_dec Nat.eq_dec y protected); [assumption|].
          exfalso. apply NotRenamed. unfold rename. apply filter_In. split.
          - exact YLeaves.
          - apply Bool.negb_true_iff.
            destruct (existsb (Nat.eqb y) protected) eqn:E; [|reflexivity].
            apply hm_mem_spec in E. contradiction. }
        split; [now apply RhoFixed|].
        unfold avoid. apply in_or_app. now left. }
    set (combined := subst_compose safe_unifier sigma).
    assert (CombinedSafe : env_subst_safe combined g).
    { unfold combined. now apply hm_decl_env_subst_compose_safe. }
    assert (CombinedFixed : forall x, In x protected ->
      type_subst combined (TVar x) = TVar x).
    { intros x X. unfold combined. rewrite <- type_subst_compose.
      rewrite (SigmaFixed x X). now apply SafeUnifierFixed. }
    assert (CombinedEnv :
      env_subst safe_unifier (env_subst sigma g) = env_subst combined g).
    { apply hm_decl_factor_env_equal; [exact SigmaSafe|].
      intros x X. unfold combined. now rewrite <- type_subst_compose. }
    assert (FnCombined :
      hm_has_type (env_subst combined g) f (type_subst safe_unifier fn_type)).
    { destruct (hm_decl_factor_typing_transfer g f fn_type sigma combined
        safe_unifier SigmaSafe CombinedSafe
        ltac:(intros x X; unfold combined; now rewrite <- type_subst_compose)
        Fn) as [_ D]. exact D. }
    assert (ArgCombined :
      hm_has_type (env_subst combined g) a (type_subst safe_unifier arg_type)).
    { rewrite <- CombinedEnv. now apply hm_typing_type_subst. }
    assert (Solved :
      type_subst safe_unifier fn_type =
      TArrow (type_subst safe_unifier arg_type)
        (type_subst safe_unifier (TVar p))).
    { inversion SafeEquations as [|? ? E _]. exact E. }
    exists combined, (type_subst safe_unifier (TVar p)).
    split; [exact CombinedSafe|]. split; [exact CombinedFixed|]. split.
    + eapply HT_App; [rewrite <- Solved; exact FnCombined|exact ArgCombined].
    + intros rho u RSafe RFixed Derivation.
      inversion Derivation as [| | | |g' f' a' v u' Fn' Arg'| |]; subst.
      assert (Pair' :
        hm_has_type (env_subst rho g) (EPair f a) (TPair (TArrow v u) v)).
      { now apply HT_Pair. }
      destruct (PairFactor rho (TPair (TArrow v u) v) RSafe RFixed Pair')
        as [eta [EtaFixed [EtaPorts EtaResult]]].
      simpl in EtaResult. injection EtaResult as EtaFn EtaArg.
      assert (OtherSame : forall q,
        (forall x, In x (type_fv q) -> x <> p) ->
        type_subst ((p, u) :: eta) q = type_subst eta q).
      { intros q NotP. apply type_subst_ext. intros x X. simpl.
        assert (x <> p) by now apply NotP.
        apply Nat.eqb_neq in H. now rewrite H. }
      assert (OtherModel : Forall (fun ab =>
        type_subst ((p, u) :: eta) (fst ab) =
        type_subst ((p, u) :: eta) (snd ab))
        [(fn_type, TArrow arg_type (TVar p))]).
      { constructor; [|constructor]. simpl. rewrite OtherSame.
        - rewrite OtherSame.
          + simpl. rewrite Nat.eqb_refl. now rewrite <- EtaFn, <- EtaArg.
          + intros x X Equal. subst x. apply Fresh, in_or_app. right.
            apply in_or_app. right. apply in_or_app. now left.
        - intros x X Equal. subst x. apply Fresh, in_or_app. right.
          apply in_or_app. now left. }
      assert (OtherFixed : forall x, In x protected ->
        type_subst ((p, u) :: eta) (TVar x) = TVar x).
      { intros x X. simpl. assert (x <> p).
        { intro E. subst x. apply Fresh, in_or_app. now left. }
        apply Nat.eqb_neq in H. rewrite H. now apply EtaFixed. }
      destruct (SafePrincipal ((p, u) :: eta) OtherModel OtherFixed)
        as [residual [ResidualFixed ResidualFactor]].
      exists residual. split; [exact ResidualFixed|]. split.
      * intros x X. rewrite (EtaPorts x X). unfold combined.
        rewrite <- type_subst_compose.
        rewrite (hm_decl_type_subst_values_ext
          (type_subst sigma (TVar x)) eta ((p, u) :: eta)).
        -- rewrite (type_subst_compose (type_subst sigma (TVar x))
             residual safe_unifier).
           apply hm_decl_type_subst_values_ext. intros y Y.
           rewrite <- type_subst_compose. apply ResidualFactor.
           pose proof (names_bound_spec
             (env_fv (env_subst sigma g) ++ type_fv fn_type ++
               type_fv arg_type ++ [p]) y
             ltac:(apply in_or_app; left;
               eapply hm_decl_env_subst_image_fv; eauto)).
           lia.
        -- intros y Y. simpl. assert (y <> p).
           { intro E. subst y. apply Fresh, in_or_app. right.
             apply in_or_app. right. apply in_or_app. right.
             eapply hm_decl_env_subst_image_fv; eauto. }
           apply Nat.eqb_neq in H. now rewrite H.
      * specialize (ResidualFactor p).
        assert (PBound : p < bound).
        { pose proof (names_bound_spec
            (env_fv (env_subst sigma g) ++ type_fv fn_type ++
              type_fv arg_type ++ [p]) p
            ltac:(apply in_or_app; right; apply in_or_app; right;
              apply in_or_app; right; now left)).
          lia. }
        specialize (ResidualFactor PBound). simpl in ResidualFactor.
        now rewrite Nat.eqb_refl in ResidualFactor.
Qed.

(** Семейство окружений получается безопасными подстановками в исходное Γ.
    Одна остаточная подстановка одновременно факторизует свободные имена
    Γ и тип результата; защищённые имена неподвижны. *)
Theorem hm_decl_family_environment_inference :
  forall e g protected,
  (exists theta t,
    env_subst_safe theta g /\
    (forall x, In x protected -> type_subst theta (TVar x) = TVar x) /\
    hm_has_type (env_subst theta g) e t) ->
  exists principal result,
    env_subst_safe principal g /\
    (forall x, In x protected ->
      type_subst principal (TVar x) = TVar x) /\
    hm_has_type (env_subst principal g) e result /\
    forall theta t,
      env_subst_safe theta g ->
      (forall x, In x protected -> type_subst theta (TVar x) = TVar x) ->
      hm_has_type (env_subst theta g) e t ->
      exists residual,
        (forall x, In x protected ->
          type_subst residual (TVar x) = TVar x) /\
        (forall x, In x (env_fv g) ->
          type_subst theta (TVar x) =
            type_subst residual (type_subst principal (TVar x))) /\
        t = type_subst residual result.
Proof.
  induction e as [index| | |body BodyIH|f FnIH a ArgIH|
    left LeftIH right RightIH|rhs RhsIH body BodyIH];
    intros g protected Typable.
  - exact (hm_decl_family_variable index g protected Typable).
  - exists [], TInt. split.
    + unfold env_subst_safe, scheme_subst_safe. simpl. congruence.
    + split; [intros; reflexivity|]. split; [constructor|].
      intros theta t Safe Fixed Typed.
      inversion Typed; subst t. exists theta. repeat split; auto.
  - exists [], TBool. split.
    + unfold env_subst_safe, scheme_subst_safe. simpl. congruence.
    + split; [intros; reflexivity|]. split; [constructor|].
      intros theta t Safe Fixed Typed.
      inversion Typed; subst t. exists theta. repeat split; auto.
  - exact (hm_decl_family_lambda_step body BodyIH g protected Typable).
  - exact (hm_decl_family_application_step f a FnIH ArgIH g protected Typable).
  - exact (hm_decl_family_pair_step left right LeftIH RightIH g protected Typable).
  - destruct Typable as [theta [t [Safe [Fixed Typed]]]].
    inversion Typed as [| | | | | |g' rhs' body' a b Rhs Body]; subst.
    destruct (RhsIH g protected
      ltac:(exists theta, a; repeat split; assumption))
      as [sigma [principal [SigmaSafe [SigmaFixed [RhsPrincipal RhsFactor]]]]].
    destruct (RhsFactor theta a Safe Fixed Rhs)
      as [delta [DeltaFixed [DeltaPorts DeltaResult]]].
    assert (DeltaSafe : env_subst_safe delta (env_subst sigma g)).
    { exact (hm_decl_factor_env_safe g sigma theta delta Safe DeltaPorts). }
    assert (EnvEqual :
      env_subst delta (env_subst sigma g) = env_subst theta g).
    { exact (hm_decl_factor_env_equal g sigma theta delta SigmaSafe DeltaPorts). }
    assert (InstantiatedRhs :
      hm_has_type (env_subst theta g) rhs (type_subst delta principal)).
    { rewrite <- EnvEqual. now apply hm_typing_type_subst. }
    destruct (hm_decl_family_to_principal rhs RhsIH (env_subst sigma g)
      ltac:(exists principal; exact RhsPrincipal))
      as [rhs_principal RhsFixedPrincipal].
    set (avoid := protected ++ env_fv (env_subst sigma g) ++
      type_fv rhs_principal ++ subst_type_support delta rhs_principal).
    assert (FreshRhsPrincipal :
      hm_decl_principal_type (env_subst sigma g) rhs
        (type_subst
          (subst_freshen (gen_vars (env_subst sigma g) rhs_principal) avoid [])
          rhs_principal)).
    { apply hm_decl_principal_freshen; [exact RhsFixedPrincipal| |].
      - intros x X. unfold avoid. apply in_or_app. right.
        apply in_or_app. now left.
      - intros x X. unfold avoid. apply in_or_app. right.
        apply in_or_app. right. apply in_or_app. now left. }
    set (fresh_rhs := type_subst
      (subst_freshen (gen_vars (env_subst sigma g) rhs_principal) avoid [])
      rhs_principal).
    set (fresh_scheme := Gen (env_subst sigma g) fresh_rhs).
    assert (FreshSchemeSafe : scheme_subst_safe delta fresh_scheme).
    { unfold fresh_scheme, fresh_rhs. apply hm_decl_freshen_gen_safe.
      - intros x X. unfold avoid. apply in_or_app. right.
        apply in_or_app. now left.
      - intros x X. unfold avoid. apply in_or_app. right.
        apply in_or_app. right. apply in_or_app. now right. }
    assert (OldInstance : instance (scheme_subst delta fresh_scheme) a).
    { rewrite DeltaResult. apply scheme_subst_instance; [exact FreshSchemeSafe|].
      unfold fresh_scheme, fresh_rhs.
      apply (proj2 FreshRhsPrincipal). exact RhsPrincipal. }
    assert (SchemeSupport : forall x,
      In x (scheme_fv (scheme_subst delta fresh_scheme)) ->
      In x (env_fv (env_subst theta g))).
    { intros x X. rewrite <- EnvEqual.
      eapply hm_decl_scheme_subst_fv_env; [exact DeltaSafe| |exact X].
      intros y Y. unfold fresh_scheme in Y. apply Gen_fv_spec in Y. tauto. }
    assert (BodyTransferred :
      hm_has_type (scheme_subst delta fresh_scheme :: env_subst theta g) body t).
    { eapply hm_decl_body_more_general_scheme; [|exact Body].
      intros u U. eapply hm_decl_instance_gen_dominates; eauto. }
    assert (BodyTypable : exists rho u,
      env_subst_safe rho (fresh_scheme :: env_subst sigma g) /\
      (forall x, In x protected -> type_subst rho (TVar x) = TVar x) /\
      hm_has_type (env_subst rho (fresh_scheme :: env_subst sigma g)) body u).
    { exists delta, t. split.
      - intros s [<-|S]; [exact FreshSchemeSafe|now apply DeltaSafe].
      - split; [exact DeltaFixed|]. simpl. now rewrite EnvEqual. }
    destruct (BodyIH (fresh_scheme :: env_subst sigma g) protected BodyTypable)
      as [body_subst [body_result
        [BodySafe [BodyFixed [BodyPrincipal BodyFactor]]]]].
    assert (BodyTailSafe : env_subst_safe body_subst (env_subst sigma g)).
    { intros s S. apply BodySafe. now right. }
    assert (BodyHeadSafe : scheme_subst_safe body_subst fresh_scheme).
    { apply BodySafe. now left. }
    set (combined := subst_compose body_subst sigma).
    assert (CombinedSafe : env_subst_safe combined g).
    { unfold combined. now apply hm_decl_env_subst_compose_safe. }
    assert (CombinedFixed : forall x, In x protected ->
      type_subst combined (TVar x) = TVar x).
    { intros x X. unfold combined. rewrite <- type_subst_compose.
      rewrite (SigmaFixed x X). now apply BodyFixed. }
    assert (CombinedEnv :
      env_subst body_subst (env_subst sigma g) = env_subst combined g).
    { apply hm_decl_factor_env_equal; [exact SigmaSafe|].
      intros x X. unfold combined. now rewrite <- type_subst_compose. }
    destruct (transfer_let_fresh (env_subst sigma g) (env_subst combined g)
      body_subst fresh_rhs) as [rhs_subst [RhsAgree HeadTransfer]].
    assert (RhsTarget : hm_has_type (env_subst combined g) rhs
      (type_subst rhs_subst fresh_rhs)).
    { pose proof (hm_typing_transfer (env_subst sigma g) rhs fresh_rhs
        (proj1 FreshRhsPrincipal) (env_subst combined g) (fun x => x)
        rhs_subst) as Transfer.
      rewrite expr_rename_identity in Transfer. apply Transfer.
      intros index s At. exists (scheme_subst body_subst s). split.
      - rewrite <- CombinedEnv.
        change (nth_error (env_subst body_subst (env_subst sigma g)) index =
          Some (scheme_subst body_subst s)).
        unfold env_subst at 1. now rewrite nth_error_map, At.
      - eapply scheme_transfer_ext; [|apply scheme_subst_transfer].
        + intros x X. apply RhsAgree. unfold env_fv. apply in_flat_map.
          exists s. split; [eapply nth_error_In; exact At|exact X].
        + apply BodyTailSafe. eapply nth_error_In. exact At. }
    assert (BodyTarget :
      hm_has_type
        (Gen (env_subst combined g) (type_subst rhs_subst fresh_rhs) ::
          env_subst combined g) body body_result).
    { simpl in BodyPrincipal. rewrite CombinedEnv in BodyPrincipal.
      eapply hm_decl_body_more_general_scheme; [|exact BodyPrincipal].
      eapply hm_decl_subst_scheme_transfer_dominates.
      - exact BodyHeadSafe.
      - exact HeadTransfer. }
    exists combined, body_result.
    split; [exact CombinedSafe|]. split; [exact CombinedFixed|]. split.
    + eapply HT_Let; eauto.
    + intros rho u RSafe RFixed Derivation.
      inversion Derivation as [| | | | | |g' rhs' body' old u' Rhs' Body'];
        subst.
      destruct (RhsFactor rho old RSafe RFixed Rhs')
        as [eta [EtaFixed [EtaPorts EtaResult]]].
      assert (EtaSafe : env_subst_safe eta (env_subst sigma g)).
      { exact (hm_decl_factor_env_safe g sigma rho eta RSafe EtaPorts). }
      assert (EtaEnv :
        env_subst eta (env_subst sigma g) = env_subst rho g).
      { exact (hm_decl_factor_env_equal g sigma rho eta SigmaSafe EtaPorts). }
      assert (ProtectedAvoid : forall s x y,
        In s (fresh_scheme :: env_subst sigma g) ->
        In x (scheme_fv s) -> In y protected -> In y (scheme_bound s) ->
        ~ In y (type_fv (type_subst eta (TVar x)))).
      { intros s x y [Head|Tail] X Y Bound.
        - subst s. exfalso. unfold fresh_scheme, fresh_rhs in Bound. simpl in Bound.
          eapply (hm_decl_freshen_gen_bounds_avoid
            (env_subst sigma g) rhs_principal avoid).
          + intros z Z. unfold avoid. apply in_or_app. right.
            apply in_or_app. now left.
          + exact Bound.
          + unfold avoid. apply in_or_app. now left.
        - eapply (hm_decl_protected_leaf_avoids_capture
            (env_subst sigma g) eta eta [] protected).
          + exact EtaSafe.
          + intros z Z. now rewrite type_subst_empty.
          + intros z Z. reflexivity.
          + exact Tail.
          + exact X.
          + exact Y.
          + exact Bound. }
      destruct (hm_decl_safe_model_reindex
        (fresh_scheme :: env_subst sigma g)
        (Gen (env_subst rho g) old :: env_subst rho g) protected eta
        (S (names_bound (type_fv principal ++ type_fv fresh_rhs ++ type_fv u)))
        ([u; old] ++ map TVar (env_fv (env_subst rho g)))
        EtaFixed ProtectedAvoid)
        as (bound & safe_eta & back & rename_model & Above & PortsBound &
          SafeEta & RenameSafe & RenameFactor & SafeEtaFixed & BackFixed &
          Recover & BackFactor).
      assert (RenamedBody : hm_has_type
        (env_subst rename_model (Gen (env_subst rho g) old :: env_subst rho g))
        body (type_subst rename_model u)).
      { now apply hm_typing_type_subst. }
      assert (RecoverResult :
        type_subst back (type_subst rename_model u) = u).
      { apply Recover. simpl. now left. }
      assert (RecoverOld :
        type_subst back (type_subst rename_model old) = old).
      { apply Recover. simpl. now right; left. }
      assert (RecoverEnv : forall x, In x (env_fv (env_subst rho g)) ->
        type_subst back (type_subst rename_model (TVar x)) = TVar x).
      { intros x X. apply Recover. simpl. right. right. now apply in_map. }
      assert (RecoverSupport : forall x,
        In x (type_fv old ++ env_fv (env_subst rho g)) ->
        type_subst back (type_subst rename_model (TVar x)) = TVar x).
      { intros x X. apply in_app_or in X as [X|X].
        - eapply hm_decl_type_recovery_variables; eauto.
        - now apply RecoverEnv. }
      assert (SafeEtaTail : env_subst_safe safe_eta (env_subst sigma g)).
      { intros s S. apply SafeEta. now right. }
      assert (RenamedTail :
        env_subst rename_model (env_subst rho g) =
        env_subst safe_eta (env_subst sigma g)).
      { rewrite <- EtaEnv.
        eapply hm_decl_factor_env_equal; [exact EtaSafe|].
        intros x X. apply RenameFactor. }
      assert (SafeScheme : scheme_subst_safe safe_eta fresh_scheme).
      { apply SafeEta. now left. }
      assert (ModelValue :
        type_subst safe_eta principal =
        type_subst rename_model old).
      { rewrite EtaResult. rewrite type_subst_compose.
        apply hm_decl_type_subst_values_ext. intros x X.
        rewrite <- type_subst_compose. apply RenameFactor. }
      assert (SafeSchemeInstance :
        instance (scheme_subst safe_eta fresh_scheme)
          (type_subst rename_model old)).
      { rewrite <- ModelValue. apply scheme_subst_instance; [exact SafeScheme|].
        unfold fresh_scheme, fresh_rhs.
        apply (proj2 FreshRhsPrincipal). exact RhsPrincipal. }
      assert (SafeSchemeSupport : forall x,
        In x (scheme_fv (scheme_subst safe_eta fresh_scheme)) ->
        In x (env_fv (env_subst safe_eta (env_subst sigma g)))).
      { intros x X. eapply hm_decl_scheme_subst_fv_env; [exact SafeEtaTail| |exact X].
        intros y Y. unfold fresh_scheme in Y. apply Gen_fv_spec in Y. tauto. }
      assert (HeadMore : forall z,
        instance (scheme_subst rename_model (Gen (env_subst rho g) old)) z ->
        instance (scheme_subst safe_eta fresh_scheme) z).
      { intros z Z. eapply hm_decl_instance_gen_dominates.
        - exact SafeSchemeSupport.
        - exact SafeSchemeInstance.
        - rewrite <- RenamedTail.
          eapply hm_decl_gen_rename_instance; [|exact RecoverSupport|exact Z].
          apply RenameSafe. now left. }
      assert (SafeBody : hm_has_type
        (env_subst safe_eta (fresh_scheme :: env_subst sigma g))
        body (type_subst rename_model u)).
      { simpl in *. rewrite RenamedTail in RenamedBody.
        eapply hm_decl_body_more_general_scheme; [exact HeadMore|exact RenamedBody]. }
      destruct (BodyFactor safe_eta (type_subst rename_model u)
        SafeEta SafeEtaFixed SafeBody)
        as [body_residual [BodyResidualFixed [BodyPorts BodyResult]]].
      exists (subst_compose back body_residual). split.
      * intros x X. rewrite <- type_subst_compose.
        rewrite (BodyResidualFixed x X). now apply BackFixed.
      * split.
        -- intros x X. rewrite (EtaPorts x X).
           rewrite <- !type_subst_compose. unfold combined.
           rewrite <- type_subst_compose.
           assert (EtaBack :
             type_subst eta (type_subst sigma (TVar x)) =
             type_subst back (type_subst safe_eta (type_subst sigma (TVar x)))).
           { rewrite (type_subst_compose (type_subst sigma (TVar x)) back safe_eta).
             apply hm_decl_type_subst_values_ext. intros y Y.
             rewrite <- type_subst_compose. apply BackFactor, PortsBound.
             simpl. apply in_or_app. right.
             eapply hm_decl_env_subst_image_fv; eauto. }
           rewrite EtaBack. f_equal.
           rewrite (type_subst_compose (type_subst sigma (TVar x))
             body_residual body_subst).
           apply hm_decl_type_subst_values_ext. intros y Y.
           rewrite <- type_subst_compose. apply BodyPorts.
           simpl. apply in_or_app. right.
           eapply hm_decl_env_subst_image_fv; eauto.
        -- rewrite <- type_subst_compose. rewrite <- BodyResult. symmetry.
           exact RecoverResult.
Qed.

(** Любое типизируемое выражение имеет декларативный принципиальный тип;
    это следствие семейной теоремы с защищёнными свободными именами Γ. *)
Theorem hm_decl_typable_has_principal :
  forall e g, (exists t, hm_has_type g e t) ->
  exists principal, hm_decl_principal_type g e principal.
Proof.
  intros e. apply hm_decl_family_to_principal.
  exact (hm_decl_family_environment_inference e).
Qed.

(** Один принципиальный вывод покрывает любое непустое конечное семейство
    декларативных результатов того же выражения. *)
Theorem hm_decl_finite_common_generalization :
  forall g e types,
  types <> [] ->
  Forall (hm_has_type g e) types ->
  hm_decl_common_types g e types.
Proof.
  intros g e types Nonempty All.
  destruct types as [|first rest]; [contradiction|].
  assert (First : hm_has_type g e first) by (inversion All; assumption).
  destruct (hm_decl_typable_has_principal e g ltac:(exists first; exact First))
    as [principal [Typed Covers]].
  exists principal. split; [exact Typed|].
  intros t Member. apply Covers.
  now apply Forall_forall with (x := t) in All.
Qed.
