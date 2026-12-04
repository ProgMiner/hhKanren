From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeTyping HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.Completeness.HMDeclarativeCompletenessSchemeTransfer.

(** * Отношения принципиальности и алгебра подстановок HM

    Здесь собраны определения и общие леммы для переноса типизации,
    подстановок окружений и обобщения. *)

(** ** Замкнутость типизации относительно экземпляров обобщения *)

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

(** ** Тождественная подстановка и переименование кванторов *)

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
  unfold subst_lookup.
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
    + apply existsb_nat_eqb_spec in E.
       cbn [type_subst hm_type_fold hm_subst_leaf].
       rewrite hm_decl_subst_lookup_app.
      rewrite (subst_lookup_unfreshen bound avoid local n E). reflexivity.
    + change (type_subst theta (TVar n) =
        type_subst (subst_unfreshen bound avoid local ++ theta) (TVar n)).
       cbn [type_subst hm_type_fold hm_subst_leaf].
       rewrite hm_decl_subst_lookup_app.
      rewrite subst_unfreshen_avoids by (apply Covered; now left). reflexivity.
  - f_equal; [apply IHbody1|apply IHbody2]; intros x X; apply Covered;
      apply in_or_app; auto.
  - f_equal; [apply IHbody1|apply IHbody2]; intros x X; apply Covered;
      apply in_or_app; auto.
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
    + apply existsb_nat_eqb_spec in E. rewrite Bound by auto. reflexivity.
    + assert (NotBound : ~ In n bound).
      { intro H. apply existsb_nat_eqb_spec in H. congruence. }
      rewrite Free by auto. symmetry. exact Nm.
  - f_equal; [apply (IHt1 bound ren local mapped key)|
      apply (IHt2 bound ren local mapped key)];
      intros; eauto using in_or_app.
  - f_equal; [apply (IHt1 bound ren local mapped key)|
      apply (IHt2 bound ren local mapped key)];
      intros; eauto using in_or_app.
Qed.

(** ** Добавление и удаление хвоста окружения *)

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

(** ** Безопасная композиция и факторизация окружения *)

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
    intro InBound. apply existsb_nat_eqb_spec in InBound. congruence.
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
    { apply existsb_nat_eqb_spec. exact Bound. }
    simpl in Image. rewrite subst_lookup_exclude, B in Image.
    simpl in Image. destruct Image as [E|[]]. subst y. contradiction. }
  assert (XFree : In x (scheme_fv s)).
  { apply scheme_fv_spec. auto. }
  assert (ImageSigma : In y (type_fv (type_subst sigma (TVar x)))).
  { simpl in Image |- *.
    rewrite subst_lookup_exclude in Image.
    destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:B.
    - apply existsb_nat_eqb_spec in B. contradiction.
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
      + apply existsb_nat_eqb_spec in E. contradiction.
      + exact Y.
    - unfold scheme_subst. simpl. simpl in Y.
      destruct (subst_lookup x sigma) as [v|] eqn:E.
      + eapply Safe; eauto. apply scheme_fv_spec. auto.
      + simpl in Y. destruct Y as [<-|[]]. exact XBound. }
  unfold env_fv. apply in_flat_map. exists (scheme_subst sigma s).
  split; [|exact Free]. unfold env_subst. now apply in_map.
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
      + apply existsb_nat_eqb_spec in B. exfalso. exact (proj2 XBody B).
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
      intro I. apply existsb_nat_eqb_spec in I. congruence. }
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
        apply existsb_nat_eqb_spec in E. exfalso. exact (Avoid y Y E). }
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

(** ** Сравнение схем и происхождение свободных имён *)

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
  { intro B. apply existsb_nat_eqb_spec in B. simpl in Image.
    rewrite subst_lookup_exclude, B in Image.
    simpl in Image. destruct Image as [<-|[]].
    apply NotBound. now apply existsb_nat_eqb_spec. }
  assert (XFree : In x (scheme_fv s)).
  { apply scheme_fv_spec. auto. }
  apply (hm_decl_env_subst_image_fv g theta x y Safe (Support x XFree)).
  simpl in Image |- *. rewrite subst_lookup_exclude in Image.
  destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E.
  - apply existsb_nat_eqb_spec in E. contradiction.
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
  { intro B. apply existsb_nat_eqb_spec in B. simpl in Image.
    rewrite subst_lookup_exclude, B in Image.
    simpl in Image. destruct Image as [<-|[]].
    apply NotBound. now apply existsb_nat_eqb_spec. }
  exists x. split.
  - unfold env_fv. apply in_flat_map. exists s. split; [exact S|].
    apply scheme_fv_spec. auto.
  - simpl in Image |- *. rewrite subst_lookup_exclude in Image.
    destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E.
    + apply existsb_nat_eqb_spec in E. contradiction.
    + exact Image.
Qed.
