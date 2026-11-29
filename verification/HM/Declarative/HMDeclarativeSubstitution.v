From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
Require Terms.
Require Import HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeTyping.

(** * Свободные переменные и подстановки декларативной системы

    Подстановка одновременная: её образы не обрабатываются повторно.
    При прохождении под квантором связанные имена защищены; отдельное
    условие свежести запрещает захват имён из образов. Перенос типизации
    по схемам, допускающим требуемые экземпляры, позволяет заменить
    схему в продолжении, в том числе под вложенными [let]. *)

(** Булева принадлежность натурального имени конечному списку. *)
Definition hm_mem (x : nat) (xs : list nat) : bool :=
  existsb (Nat.eqb x) xs.

(** Проверка принадлежности натурального имени конечному списку. *)
Lemma hm_mem_spec : forall x xs,
  existsb (Nat.eqb x) xs = true <-> In x xs.
Proof.
  intros x xs. rewrite existsb_exists. split.
  - intros [y [H E]]. apply Nat.eqb_eq in E. subst; exact H.
  - intros H. exists x. split; [exact H|apply Nat.eqb_refl].
Qed.

(** Конечная поддержка обеих сторон системы уравнений, с повторами. *)
Definition hm_equations_fv (work : list (hm_type * hm_type)) : list nat :=
  flat_map (fun ab => type_fv (fst ab) ++ type_fv (snd ab)) work.

(** Каждый лист стороны уравнения входит в поддержку системы. *)
Lemma hm_equations_fv_member : forall work a b,
  In (a, b) work -> incl (type_fv a ++ type_fv b) (hm_equations_fv work).
Proof.
  intros work a b W x X. unfold hm_equations_fv.
  apply in_flat_map. exists (a, b). auto.
Qed.

(** Записи конечной таблицы имеют приоритет над остаточной подстановкой. *)
Definition subst_assign (xs : list nat) (value : nat -> hm_type)
    (tail : hm_subst) : hm_subst :=
  map (fun x => (x, value x)) xs ++ tail.

(** Вне табулируемой области поиск переходит к остатку. *)
Lemma subst_assign_lookup : forall xs value tail x,
  subst_lookup x (subst_assign xs value tail) =
    if in_dec Nat.eq_dec x xs then Some (value x) else subst_lookup x tail.
Proof.
  induction xs as [|y ys IH]; intros value tail x; [reflexivity|].
  unfold subst_assign in *. simpl.
  destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst y.
    destruct (Nat.eq_dec x x) as [_|N]; [reflexivity|contradiction].
  - rewrite IH. apply Nat.eqb_neq in E.
    destruct (Nat.eq_dec y x); [congruence|].
    now destruct (in_dec Nat.eq_dec x ys).
Qed.

(** Свободные имена схемы — свободные имена тела за вычетом кванторов. *)
Lemma scheme_fv_spec : forall s x,
  In x (scheme_fv s) <->
  In x (type_fv (scheme_body s)) /\ ~ In x (scheme_bound s).
Proof.
  intros s x. unfold scheme_fv. rewrite filter_In, Bool.negb_true_iff.
  destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E.
  - apply hm_mem_spec in E. split; intros [A B]; [discriminate|contradiction].
  - assert (~ In x (scheme_bound s)) as N.
    { intros H. apply hm_mem_spec in H. congruence. }
    split; intros [A B]; split; auto.
Qed.

(** Свободные переменные обобщённой схемы — пересечение свободных
    переменных типа и окружения. *)
Lemma Gen_fv_spec : forall g t x,
  In x (scheme_fv (Gen g t)) <->
  In x (type_fv t) /\ In x (env_fv g).
Proof.
  intros g t x. rewrite scheme_fv_spec. simpl.
  rewrite gen_vars_spec.
  destruct (in_dec Nat.eq_dec x (env_fv g)); intuition.
Qed.

(** Обобщение не добавляет свободных имён в окружение. *)
Lemma Gen_env_fv : forall g t x,
  In x (env_fv (Gen g t :: g)) <-> In x (env_fv g).
Proof.
  intros g t x. simpl. rewrite in_app_iff, Gen_fv_spec. tauto.
Qed.

(** Свободные имена мономорфной схемы совпадают с именами её тела. *)
Lemma mono_fv_spec : forall t x,
  In x (scheme_fv (mono t)) <-> In x (type_fv t).
Proof.
  intros t x. rewrite scheme_fv_spec. simpl. tauto.
Qed.

(** Тип параметра лямбды в нулевой позиции остаётся строго мономорфным. *)
Lemma lambda_head_instance : forall g a t,
  nth_error (mono a :: g) 0 = Some (mono a) /\
  (instance (mono a) t <-> t = a).
Proof. intros; split; [reflexivity|apply instance_mono]. Qed.

(** Одновременное применение конечной подстановки к монотипу. *)
Fixpoint type_subst (theta : hm_subst) (t : hm_type) : hm_type :=
  match t with
  | TVar x => match subst_lookup x theta with
              | Some u => u | None => TVar x end
  | TInt => TInt
  | TBool => TBool
  | TArrow a b => TArrow (type_subst theta a) (type_subst theta b)
  | TPair a b => TPair (type_subst theta a) (type_subst theta b)
  end.

(** Действие таблицы на переменной вычисляется одним поиском
    по [subst_assign_lookup]. *)
Lemma type_subst_assign_var : forall xs value tail x,
  type_subst (subst_assign xs value tail) (TVar x) =
    if in_dec Nat.eq_dec x xs then value x else type_subst tail (TVar x).
Proof.
  intros. cbn [type_subst]. rewrite subst_assign_lookup.
  now destruct (in_dec Nat.eq_dec x xs).
Qed.

(** Подстановка фиксирует каждое закреплённое имя по значению. *)
Definition hm_subst_fixes (xs : list nat) (theta : hm_subst) : Prop :=
  forall x, In x xs -> type_subst theta (TVar x) = TVar x.

(** Подстановка вне тела не меняет тип. *)
Lemma type_subst_irrelevant : forall t theta,
  (forall x, In x (type_fv t) -> subst_lookup x theta = None) ->
  type_subst theta t = t.
Proof.
  induction t; intros theta H; simpl in *; try reflexivity.
  - rewrite H; [reflexivity|left; reflexivity].
  - rewrite IHt1, IHt2; auto; intros; apply H; apply in_app_iff; auto.
  - rewrite IHt1, IHt2; auto; intros; apply H; apply in_app_iff; auto.
Qed.

(** Пустая подстановка является тождественной. *)
Lemma type_subst_empty : forall t, type_subst [] t = t.
Proof. intros; apply type_subst_irrelevant; reflexivity. Qed.

(** Подстановки, совпадающие на свободных переменных типа, дают
    одинаковый результат; равенство функций здесь не требуется. *)
Lemma type_subst_ext : forall t theta sigma,
  (forall x, In x (type_fv t) ->
    subst_lookup x theta = subst_lookup x sigma) ->
  type_subst theta t = type_subst sigma t.
Proof.
  induction t; intros theta sigma E; simpl in *; try reflexivity.
  - rewrite E; auto.
  - f_equal; [apply IHt1|apply IHt2]; intros x I; apply E;
      apply in_app_iff; auto.
  - f_equal; [apply IHt1|apply IHt2]; intros x I; apply E;
      apply in_app_iff; auto.
Qed.

(** Свободные имена результата — объединение свободных имён образов
    переменных, действительно встречающихся в исходном типе. *)
Lemma type_subst_fv_spec : forall t theta x,
  In x (type_fv (type_subst theta t)) <->
  exists y, In y (type_fv t) /\
    In x (type_fv (type_subst theta (TVar y))).
Proof.
  induction t; intros theta x; simpl.
  - split.
    + intros H. exists n. split; [left; reflexivity|exact H].
    + intros [y [[E|F] H]]; [subst y; exact H|contradiction].
  - split; [contradiction|intros [y [H _]]; contradiction].
  - split; [contradiction|intros [y [H _]]; contradiction].
  - rewrite in_app_iff, IHt1, IHt2. split.
    + intros [[y [I F]]|[y [I F]]].
      * exists y. split; [apply in_app_iff; auto|exact F].
      * exists y. split; [apply in_app_iff; auto|exact F].
    + intros [y [I F]]. apply in_app_iff in I.
      destruct I; [left|right]; exists y; auto.
  - rewrite in_app_iff, IHt1, IHt2. split.
    + intros [[y [I F]]|[y [I F]]].
      * exists y. split; [apply in_app_iff; auto|exact F].
      * exists y. split; [apply in_app_iff; auto|exact F].
    + intros [y [I F]]. apply in_app_iff in I.
      destruct I; [left|right]; exists y; auto.
Qed.

(** Верхняя граница конечного множества имён. *)
Definition names_bound := Terms.finite_nat_max.

(** Любое имя из списка не превосходит вычисленной границы. *)
Lemma names_bound_spec : forall xs x,
  In x xs -> x <= names_bound xs.
Proof. exact Terms.finite_nat_max_member. Qed.

(** Бесконечное инъективное семейство имён, свежих относительно данного
    конечного списка; оно вычисляется без выбора и функциональной
    экстенсиональности. *)
Definition fresh_name (avoid : list nat) (x : nat) : nat :=
  S (names_bound avoid) + x.

(** Полученное имя отсутствует в заданном конечном множестве. *)
Lemma fresh_name_not_in : forall avoid x,
  ~ In (fresh_name avoid x) avoid.
Proof.
  intros avoid x I. apply names_bound_spec in I.
  unfold fresh_name in I. lia.
Qed.

(** Разные индексы дают разные свежие имена. *)
Lemma fresh_name_injective : forall avoid x y,
  fresh_name avoid x = fresh_name avoid y -> x = y.
Proof. intros; unfold fresh_name in *; lia. Qed.

(** Конечная поддержка всех образов переменных заданного типа. *)
Definition subst_type_support (theta : hm_subst) (t : hm_type) : list nat :=
  flat_map (fun x => type_fv (type_subst theta (TVar x))) (type_fv t).

(** Поддержка точно покрывает свободные имена результата подстановки. *)
Lemma subst_type_support_spec : forall theta t x,
  In x (subst_type_support theta t) <->
  In x (type_fv (type_subst theta t)).
Proof.
  intros theta t x. unfold subst_type_support.
  rewrite in_flat_map, type_subst_fv_spec. tauto.
Qed.

(** Сохранение прежней подстановки вне конечного набора имён и назначение
    свежей переменной каждому имени внутри набора. *)
Definition subst_freshen (xs avoid : list nat) (theta : hm_subst) : hm_subst :=
  map (fun x => (x, TVar (fresh_name avoid x))) xs ++ theta.

(** Поиск в подстановке свежих имён. *)
Lemma subst_lookup_freshen : forall xs avoid theta x,
  subst_lookup x (subst_freshen xs avoid theta) =
  if existsb (Nat.eqb x) xs then Some (TVar (fresh_name avoid x))
  else subst_lookup x theta.
Proof.
  intros xs. induction xs as [|y ys IH]; intros avoid theta x; simpl.
  - reflexivity.
  - unfold subst_freshen in *. simpl.
    destruct (Nat.eqb x y) eqn:E.
    + apply Nat.eqb_eq in E. subst y. reflexivity.
    + apply IH.
Qed.

(** Обновление имён вне свободных переменных окружения сохраняет действие
    подстановки на всём окружении. *)
Lemma subst_freshen_env : forall g xs avoid theta,
  (forall x, In x xs -> ~ In x (env_fv g)) ->
  forall x, In x (env_fv g) ->
    subst_lookup x theta = subst_lookup x (subst_freshen xs avoid theta).
Proof.
  intros g xs avoid theta Disjoint x Env.
  rewrite subst_lookup_freshen.
  destruct (existsb (Nat.eqb x) xs) eqn:E; [|reflexivity].
  apply hm_mem_spec in E. specialize (Disjoint x E). contradiction.
Qed.

(** Кванторы [Gen] находятся вне свободных переменных окружения;
    поэтому их можно свежо переименовать, не меняя подстановку
    на окружении. *)
Lemma subst_freshen_Gen_env : forall g t avoid theta x,
  In x (env_fv g) ->
  subst_lookup x theta =
  subst_lookup x (subst_freshen (gen_vars g t) avoid theta).
Proof.
  intros g t avoid theta x Env.
  eapply (subst_freshen_env g); [|exact Env].
  intros y I. apply gen_vars_spec in I. tauto.
Qed.

(** Конечная подстановка, назначающая свежим именам произвольные
    локальные экземпляры; отсутствующий образ означает исходную переменную. *)
Definition subst_unfreshen (xs avoid : list nat) (local : hm_subst)
    : hm_subst :=
  map (fun x =>
    (fresh_name avoid x,
     match subst_lookup x local with Some t => t | None => TVar x end)) xs.

(** Равенство свежих имён отражает равенство их индексов. *)
Lemma fresh_name_eqb : forall avoid x y,
  Nat.eqb (fresh_name avoid x) (fresh_name avoid y) = Nat.eqb x y.
Proof.
  intros avoid x y.
  destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst y. apply Nat.eqb_refl.
  - apply Nat.eqb_neq in E. apply Nat.eqb_neq.
    intros Eq. apply fresh_name_injective in Eq. contradiction.
Qed.

(** Каждый выбранный квантор переименовывается обратно в его заданный
    локальный экземпляр. *)
Lemma subst_lookup_unfreshen : forall xs avoid local x,
  In x xs ->
  subst_lookup (fresh_name avoid x) (subst_unfreshen xs avoid local) =
  Some (match subst_lookup x local with Some t => t | None => TVar x end).
Proof.
  induction xs as [|y ys IH]; intros avoid local x I; simpl in I;
    [contradiction|].
  unfold subst_unfreshen in *. simpl.
  assert ((names_bound avoid + x =? names_bound avoid + y) =
    (x =? y)) as B.
  { destruct (x =? y) eqn:E.
    - apply Nat.eqb_eq in E. subst y. apply Nat.eqb_refl.
    - apply Nat.eqb_neq in E. apply Nat.eqb_neq. lia. }
  rewrite B.
  destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst y. reflexivity.
  - apply IH. destruct I as [I|I]; auto. subst y.
    rewrite Nat.eqb_refl in E. discriminate.
Qed.

(** Если поиск успешен, найденное имя присутствует в области
    конечной подстановки. *)
Lemma subst_lookup_in_domain : forall theta x t,
  subst_lookup x theta = Some t -> In x (map fst theta).
Proof.
  induction theta as [|[y u] rest IH]; intros x t H; simpl in *;
    [discriminate|].
  destruct (Nat.eqb x y) eqn:E.
  - apply Nat.eqb_eq in E. subst y. auto.
  - right. eapply IH. exact H.
Qed.

(** Свежая локальная подстановка не действует на заранее запрещённые
    имена, в частности на свободные имена целевого окружения. *)
Lemma subst_unfreshen_avoids : forall xs avoid local x,
  In x avoid -> subst_lookup x (subst_unfreshen xs avoid local) = None.
Proof.
  intros xs avoid local x I.
  destruct (subst_lookup x (subst_unfreshen xs avoid local)) eqn:E;
    [|reflexivity].
  apply subst_lookup_in_domain in E.
  unfold subst_unfreshen in E. rewrite map_map in E.
  apply in_map_iff in E. destruct E as [y [Eq _]].
  simpl in Eq. subst x. exfalso. eapply fresh_name_not_in; exact I.
Qed.

(** Композиция одновременных конечных подстановок: сначала [sigma],
    затем [theta]. *)
Definition subst_compose (theta sigma : hm_subst) : hm_subst :=
  map (fun p => (fst p, type_subst theta (snd p))) sigma ++ theta.

(** Поиск в композиции учитывает приоритет первого вхождения имени. *)
Lemma subst_lookup_compose : forall theta sigma x,
  subst_lookup x (subst_compose theta sigma) =
  match subst_lookup x sigma with
  | Some t => Some (type_subst theta t)
  | None => subst_lookup x theta
  end.
Proof.
  intros theta sigma. induction sigma as [|[y t] rest IH]; intros x; simpl.
  - reflexivity.
  - unfold subst_compose in *. simpl.
    destruct (Nat.eqb x y); simpl; auto.
Qed.

(** Композиция подстановок на монотипах. *)
Lemma type_subst_compose : forall t theta sigma,
  type_subst theta (type_subst sigma t) =
  type_subst (subst_compose theta sigma) t.
Proof.
  induction t; intros theta sigma; simpl; try reflexivity.
  - rewrite subst_lookup_compose.
    destruct (subst_lookup n sigma); simpl; reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
Qed.

(** Подстановка защищает все кванторы схемы, даже если её область с ними
    пересекается. *)
Definition scheme_subst (theta : hm_subst) (s : hm_scheme) : hm_scheme :=
  {| scheme_bound := scheme_bound s;
     scheme_body :=
       type_subst
         (filter (fun p =>
           negb (existsb (Nat.eqb (fst p)) (scheme_bound s))) theta)
         (scheme_body s);
     scheme_bound_nodup := scheme_bound_nodup s |}.

(** Достаточное условие отсутствия захвата: образы свободных имён,
    действительно присутствующих в схеме, не содержат её кванторов.
    Связанные имена в области подстановки игнорируются. *)
Definition scheme_subst_safe (theta : hm_subst) (s : hm_scheme) : Prop :=
  forall x u y, In x (scheme_fv s) ->
    subst_lookup x theta = Some u ->
    In y (type_fv u) -> ~ In y (scheme_bound s).

(** Подстановка в окружении выполняется покомпонентно. *)
Definition env_subst (theta : hm_subst) (g : hm_env) : hm_env :=
  map (scheme_subst theta) g.

(** Подстановка в мономорфную схему совпадает с подстановкой в её тип. *)
Lemma scheme_subst_mono : forall theta t,
  scheme_subst theta (mono t) = mono (type_subst theta t).
Proof.
  intros theta t. unfold scheme_subst, mono. simpl.
  induction theta as [|[x u] rest IH]; simpl in *; [reflexivity|].
  change (filter (fun _ : nat * hm_type => true) rest) with
    (filter (fun _ : nat * hm_type => true) rest) in *.
  f_equal. now rewrite filter_true in *.
Qed.

(** Мономорфная схема безопасна для любой подстановки. *)
Lemma scheme_subst_safe_mono : forall theta t,
  scheme_subst_safe theta (mono t).
Proof. unfold scheme_subst_safe; simpl; intuition. Qed.

(** Экземпляры мономорфного параметра согласованы с подстановкой. *)
Lemma instance_subst_mono : forall theta a t,
  instance (mono a) t ->
  instance (scheme_subst theta (mono a)) (type_subst theta t).
Proof.
  intros theta a t H. apply instance_mono in H. subst t.
  rewrite scheme_subst_mono. apply instance_mono. reflexivity.
Qed.

(** Если подстановка не действует на свободные имена вне кванторов,
    её обычное применение совпадает с инстанцированием. *)
Lemma instantiate_type_as_subst : forall t bound theta,
  (forall x, In x (type_fv t) -> ~ In x bound ->
             subst_lookup x theta = None) ->
  instantiate_type bound theta t = type_subst theta t.
Proof.
  induction t; intros bound theta H; simpl in *; try reflexivity.
  - destruct (existsb (Nat.eqb n) bound) eqn:E; [reflexivity|].
    assert (~ In n bound) as N.
    { intros I. apply hm_mem_spec in I. congruence. }
    rewrite (H n); auto.
  - f_equal.
    + apply IHt1. intros x I N. apply H; auto.
      apply in_app_iff; auto.
    + apply IHt2. intros x I N. apply H; auto.
      apply in_app_iff; auto.
  - f_equal.
    + apply IHt1. intros x I N. apply H; auto.
      apply in_app_iff; auto.
    + apply IHt2. intros x I N. apply H; auto.
      apply in_app_iff; auto.
Qed.

(** Подстановка, фиксирующая свободные переменные окружения, даёт
    экземпляр обобщения соответствующего типа. *)
Lemma Gen_instance_subst : forall g t theta,
  (forall x, In x (env_fv g) -> subst_lookup x theta = None) ->
  instance (Gen g t) (type_subst theta t).
Proof.
  intros g t theta Fixed. exists theta. unfold instantiate; simpl.
  apply instantiate_type_as_subst. intros x T N.
  apply Fixed. destruct (in_dec Nat.eq_dec x (env_fv g)); auto.
  exfalso. apply N. apply gen_vars_spec. auto.
Qed.

(** Ограничение конечной подстановки заданным множеством имён. *)
Definition subst_restrict (xs : list nat) (theta : hm_subst) : hm_subst :=
  filter (fun p => hm_mem (fst p) xs) theta.

(** Поиск в ограниченной подстановке сохраняет ровно разрешённые имена. *)
Lemma subst_lookup_restrict : forall xs theta x,
  subst_lookup x (subst_restrict xs theta) =
  if existsb (Nat.eqb x) xs then subst_lookup x theta else None.
Proof.
  intros xs theta. induction theta as [|[y u] rest IH]; intros x; simpl.
  - destruct (existsb (Nat.eqb x) xs); reflexivity.
  - unfold subst_restrict, hm_mem in *. simpl.
    destruct (existsb (Nat.eqb y) xs) eqn:Y; simpl.
    + destruct (Nat.eqb x y) eqn:E.
      * apply Nat.eqb_eq in E. subst. rewrite Y. reflexivity.
      * rewrite IH. destruct (existsb (Nat.eqb x) xs); reflexivity.
    + destruct (Nat.eqb x y) eqn:E.
      * apply Nat.eqb_eq in E. subst. rewrite Y, IH, Y. reflexivity.
      * rewrite IH. destruct (existsb (Nat.eqb x) xs); reflexivity.
Qed.

(** Инстанцирование эквивалентно применению подстановки,
    ограниченной кванторами схемы. *)
Lemma instantiate_as_restricted_subst : forall t xs theta,
  instantiate_type xs theta t = type_subst (subst_restrict xs theta) t.
Proof.
  induction t; intros xs theta; simpl; try reflexivity.
  - rewrite subst_lookup_restrict.
    destruct (existsb (Nat.eqb n) xs); destruct (subst_lookup n theta);
      reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
Qed.

(** Экземпляры [Gen] — в точности результаты конечных подстановок,
    фиксирующих свободные переменные окружения. *)
Theorem Gen_instance_iff : forall g t u,
  instance (Gen g t) u <->
  exists theta,
    (forall x, In x (env_fv g) -> subst_lookup x theta = None) /\
    type_subst theta t = u.
Proof.
  intros g t u. split.
  - intros [theta E].
    exists (subst_restrict (gen_vars g t) theta). split.
    + intros x I. rewrite subst_lookup_restrict.
      destruct (existsb (Nat.eqb x) (gen_vars g t)) eqn:B;
        [|reflexivity].
      apply hm_mem_spec, gen_vars_spec in B. tauto.
    + unfold instantiate in E. simpl in E.
      rewrite instantiate_as_restricted_subst in E. exact E.
  - intros [theta [Fixed E]]. subst u. apply Gen_instance_subst. exact Fixed.
Qed.

(** Подстановка безопасна для всего окружения, если она безопасна для
    каждой входящей в него схемы. *)
Definition env_subst_safe (theta : hm_subst) (g : hm_env) : Prop :=
  forall s, In s g -> scheme_subst_safe theta s.

(** Смешанное инстанцирование: связанные имена получают значения из
    [local], свободные — из [theta]; замена одновременная. *)
Fixpoint transfer_type (bound : list nat) (theta local : hm_subst)
    (t : hm_type) : hm_type :=
  match t with
  | TVar x =>
      let subst := if existsb (Nat.eqb x) bound then local else theta in
      match subst_lookup x subst with Some u => u | None => TVar x end
  | TInt => TInt
  | TBool => TBool
  | TArrow a b => TArrow (transfer_type bound theta local a)
                           (transfer_type bound theta local b)
  | TPair a b => TPair (transfer_type bound theta local a)
                        (transfer_type bound theta local b)
  end.

(** Смешанное инстанцирование зависит только от значений свободных
    имён: явная тождественная запись неотличима от отсутствующей. *)
Lemma transfer_type_values_ext : forall t bound theta sigma local,
  (forall x, In x (type_fv t) -> ~ In x bound ->
    type_subst theta (TVar x) = type_subst sigma (TVar x)) ->
  transfer_type bound theta local t = transfer_type bound sigma local t.
Proof.
  intros t bound theta sigma local.
  induction t; intros Agree; simpl; try reflexivity.
  - destruct (existsb (Nat.eqb n) bound) eqn:B; [reflexivity|].
    apply Agree; [now left|].
    intro X. apply hm_mem_spec in X. congruence.
  - f_equal; [apply IHt1|apply IHt2]; intros x X N; apply Agree;
      [apply in_or_app; now left|exact N|apply in_or_app; now right|exact N].
  - f_equal; [apply IHt1|apply IHt2]; intros x X N; apply Agree;
      [apply in_or_app; now left|exact N|apply in_or_app; now right|exact N].
Qed.

(** Исключение связанных имён из области подстановки не меняет поиск
    свободного имени и полностью защищает связанное имя. *)
Lemma subst_lookup_exclude : forall xs theta x,
  subst_lookup x
    (filter (fun p => negb (existsb (Nat.eqb (fst p)) xs)) theta) =
  if existsb (Nat.eqb x) xs then None else subst_lookup x theta.
Proof.
  intros xs theta. induction theta as [|[y u] rest IH]; intros x; simpl.
  - destruct (existsb (Nat.eqb x) xs); reflexivity.
  - destruct (existsb (Nat.eqb y) xs) eqn:Y; simpl.
    + destruct (Nat.eqb x y) eqn:E.
      * apply Nat.eqb_eq in E. subst y. rewrite Y, IH, Y. reflexivity.
      * rewrite IH. destruct (existsb (Nat.eqb x) xs); reflexivity.
    + destruct (Nat.eqb x y) eqn:E.
      * apply Nat.eqb_eq in E. subst y. rewrite Y. reflexivity.
      * rewrite IH. destruct (existsb (Nat.eqb x) xs); reflexivity.
Qed.

(** Инстанцирование не изменяет тип, не содержащий связанных имён. *)
Lemma instantiate_type_disjoint : forall t xs local,
  (forall x, In x (type_fv t) -> ~ In x xs) ->
  instantiate_type xs local t = t.
Proof.
  induction t; intros xs local Disjoint; simpl in *; try reflexivity.
  - apply instantiate_free_var. apply Disjoint. auto.
  - f_equal; [apply IHt1|apply IHt2]; intros x I; apply Disjoint;
      apply in_app_iff; auto.
  - f_equal; [apply IHt1|apply IHt2]; intros x I; apply Disjoint;
      apply in_app_iff; auto.
Qed.

(** Защищённая подстановка под квантором и последующее инстанцирование
    совпадают со смешанным инстанцированием при отсутствии захвата. *)
Lemma scheme_subst_instantiate_type : forall t xs theta local,
  (forall x u y, In x (type_fv t) -> ~ In x xs ->
    subst_lookup x theta = Some u -> In y (type_fv u) -> ~ In y xs) ->
  instantiate_type xs local
    (type_subst
      (filter (fun p => negb (existsb (Nat.eqb (fst p)) xs)) theta) t) =
  transfer_type xs theta local t.
Proof.
  induction t; intros xs theta local Safe; simpl in *; try reflexivity.
  - rewrite subst_lookup_exclude.
    destruct (existsb (Nat.eqb n) xs) eqn:B.
    + simpl. rewrite B. reflexivity.
    + destruct (subst_lookup n theta) eqn:E.
      * apply instantiate_type_disjoint. intros y I.
        eapply Safe; [left; reflexivity| |exact E|exact I].
        intros J. apply hm_mem_spec in J. congruence.
      * simpl. rewrite B. reflexivity.
  - f_equal.
    + apply IHt1. intros x u y I N E F. eapply Safe; eauto.
      apply in_app_iff; auto.
    + apply IHt2. intros x u y I N E F. eapply Safe; eauto.
      apply in_app_iff; auto.
  - f_equal.
    + apply IHt1. intros x u y I N E F. eapply Safe; eauto.
      apply in_app_iff; auto.
    + apply IHt2. intros x u y I N E F. eapply Safe; eauto.
      apply in_app_iff; auto.
Qed.

(** Свежее переименование кванторов с последующей локальной подстановкой
    воспроизводит смешанное инстанцирование, если исходные образы внешней
    подстановки входят в множество запрещённых имён. *)
Lemma transfer_type_freshen : forall t xs avoid theta local,
  (forall x y, In x (type_fv t) ->
    In y (type_fv (type_subst theta (TVar x))) -> In y avoid) ->
  transfer_type xs theta local t =
  type_subst (subst_unfreshen xs avoid local)
    (type_subst (subst_freshen xs avoid theta) t).
Proof.
  induction t; intros xs avoid theta local Safe; simpl in *; try reflexivity.
  - rewrite subst_lookup_freshen.
    destruct (existsb (Nat.eqb n) xs) eqn:B.
    + apply hm_mem_spec in B. simpl. rewrite subst_lookup_unfreshen by exact B.
      destruct (subst_lookup n local); reflexivity.
    + assert (type_subst (subst_unfreshen xs avoid local)
          (type_subst theta (TVar n)) = type_subst theta (TVar n)) as Fixed.
      { apply type_subst_irrelevant. intros y I.
        apply subst_unfreshen_avoids. eapply Safe; [left; reflexivity|exact I]. }
      simpl in Fixed. exact (eq_sym Fixed).
  - f_equal.
    + apply IHt1. intros x y I F. eapply Safe; [|exact F].
      apply in_app_iff; auto.
    + apply IHt2. intros x y I F. eapply Safe; [|exact F].
      apply in_app_iff; auto.
  - f_equal.
    + apply IHt1. intros x y I F. eapply Safe; [|exact F].
      apply in_app_iff; auto.
    + apply IHt2. intros x y I F. eapply Safe; [|exact F].
      apply in_app_iff; auto.
Qed.

(** Схема назначения допускает все смешанные экземпляры исходной схемы.
    Экземпляры связанных переменных выбираются независимо от [theta]. *)
Definition scheme_transfer (theta : hm_subst) (s r : hm_scheme) : Prop :=
  forall local,
    instance r (transfer_type (scheme_bound s) theta local (scheme_body s)).

(** Применение внешней подстановки к обычному экземпляру выражается
    смешанным инстанцированием с композицией локальной подстановки. *)
Lemma transfer_type_instance : forall t bound theta local,
  transfer_type bound theta (subst_compose theta local) t =
  type_subst theta (instantiate_type bound local t).
Proof.
  induction t; intros bound theta local; simpl; try reflexivity.
  - destruct (existsb (Nat.eqb n) bound); simpl.
    + rewrite subst_lookup_compose.
      destruct (subst_lookup n local); simpl; reflexivity.
    + reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
Qed.

(** Вложение схем переносит любой данный экземпляр после внешней
    подстановки. *)
Lemma scheme_transfer_instance : forall theta s r t,
  scheme_transfer theta s r -> instance s t ->
  instance r (type_subst theta t).
Proof.
  intros theta s r t Transfer [local E].
  specialize (Transfer (subst_compose theta local)).
  rewrite transfer_type_instance in Transfer.
  unfold instantiate in E. rewrite E in Transfer. exact Transfer.
Qed.

(** Безопасная подстановка схемы допускает все её смешанные экземпляры:
    образы свободных переменных не захватываются её кванторами. *)
Lemma scheme_subst_transfer : forall theta s,
  scheme_subst_safe theta s ->
  scheme_transfer theta s (scheme_subst theta s).
Proof.
  intros theta s Safe local. exists local.
  unfold instantiate, scheme_subst. simpl.
  apply scheme_subst_instantiate_type.
  intros x u y T N E F. eapply Safe; [|exact E|exact F].
  apply scheme_fv_spec. auto.
Qed.

(** Безопасная подстановка сохраняет отношение экземпляра схемы. *)
Lemma scheme_subst_instance : forall theta s t,
  scheme_subst_safe theta s ->
  instance s t ->
  instance (scheme_subst theta s) (type_subst theta t).
Proof.
  intros theta s t Safe Inst.
  eapply scheme_transfer_instance; [apply scheme_subst_transfer|]; eauto.
Qed.

(** При пустой внешней подстановке смешанное инстанцирование совпадает
    с обычным. *)
Lemma transfer_type_empty : forall t bound local,
  transfer_type bound [] local t = instantiate_type bound local t.
Proof.
  induction t; intros bound local; simpl; try reflexivity.
  - destruct (existsb (Nat.eqb n) bound); reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
Qed.

(** При пустой внешней подстановке каждая схема переносится в саму себя.
    Этого достаточно для сохранения прежних схем при ослаблении. *)
Lemma scheme_transfer_refl : forall s,
  scheme_transfer [] s s.
Proof.
  intros s local. rewrite transfer_type_empty.
  exists local. reflexivity.
Qed.

(** Параметр лямбды переносится с подстановкой в его мономорфном типе. *)
Lemma scheme_transfer_mono : forall theta t,
  scheme_transfer theta (mono t) (mono (type_subst theta t)).
Proof.
  intros theta t local. apply instance_mono.
  assert (transfer_type [] theta local t = type_subst theta t) as E.
  { induction t; simpl; try reflexivity;
      rewrite IHt1, IHt2; reflexivity. }
  exact E.
Qed.

(** Равенство найденных записей достаточно для равенства значений
    внешних подстановок на свободных именах. *)
Lemma transfer_type_ext : forall t bound theta sigma local,
  (forall x, In x (type_fv t) -> ~ In x bound ->
    subst_lookup x theta = subst_lookup x sigma) ->
  transfer_type bound theta local t = transfer_type bound sigma local t.
Proof.
  intros t bound theta sigma local E.
  apply transfer_type_values_ext. intros x X N.
  cbn [type_subst]. now rewrite (E x X N).
Qed.

(** Совпадение внешних подстановок на [FV(s)] сохраняет отношение
    переноса схемы. Это условие нужно для выбора свежих имён в [let]. *)
Lemma scheme_transfer_ext : forall theta sigma s r,
  (forall x, In x (scheme_fv s) ->
    subst_lookup x theta = subst_lookup x sigma) ->
  scheme_transfer theta s r -> scheme_transfer sigma s r.
Proof.
  intros theta sigma s r E Transfer local.
  rewrite <- (transfer_type_ext (scheme_body s) (scheme_bound s)
    theta sigma local).
  - apply Transfer.
  - intros x T N. apply E. apply scheme_fv_spec. auto.
Qed.

(** Вложение окружений для переноса типизации: каждая доступная схема
    назначения допускает смешанные экземпляры соответствующей исходной. *)
Definition typing_transfer_env (rho : nat -> nat) (theta : hm_subst)
    (g h : hm_env) : Prop :=
  forall x s, nth_error g x = Some s ->
    exists r, nth_error h (rho x) = Some r /\ scheme_transfer theta s r.

(** Добавление связанных схем переносит вложение под новый термовый
    индекс де Брейна. *)
Lemma typing_transfer_env_cons : forall rho theta g h s r,
  typing_transfer_env rho theta g h -> scheme_transfer theta s r ->
  typing_transfer_env (fun x => match x with
    | 0 => 0 | S n => S (rho n) end) theta (s :: g) (r :: h).
Proof.
  intros rho theta g h s r Env Head [|x] q Lookup; simpl in *.
  - inversion Lookup; subst q. exists r. auto.
  - destruct (Env x q Lookup) as [v [L T]]. exists v. auto.
Qed.

(** Поменять подстановку вне свободных переменных исходного окружения
    можно, не нарушая вложение окружений. *)
Lemma typing_transfer_env_ext : forall rho theta sigma g h,
  (forall x, In x (env_fv g) ->
    subst_lookup x theta = subst_lookup x sigma) ->
  typing_transfer_env rho theta g h ->
  typing_transfer_env rho sigma g h.
Proof.
  intros rho theta sigma g h E Transfer x s At.
  destruct (Transfer x s At) as [r [Lookup S]].
  exists r. split; [exact Lookup|].
  eapply scheme_transfer_ext; [|exact S].
  intros y FV. apply E. unfold env_fv. apply in_flat_map.
  exists s. split; [eapply nth_error_In; exact At|exact FV].
Qed.

(** Экстенсиональная эквивалентность схем не сравнивает доказательства
    отсутствия повторов и допускает разный порядок кванторов. *)
Definition scheme_equiv (s r : hm_scheme) : Prop :=
  scheme_body s = scheme_body r /\
  forall x, In x (scheme_bound s) <-> In x (scheme_bound r).

(** Эквивалентные списки имён дают одинаковый результат инстанцирования. *)
Lemma instantiate_equiv : forall t xs ys theta,
  (forall x, In x xs <-> In x ys) ->
  instantiate_type xs theta t = instantiate_type ys theta t.
Proof.
  induction t; intros xs ys theta H; simpl; try reflexivity.
  - assert (existsb (Nat.eqb n) xs = existsb (Nat.eqb n) ys) as E.
    { destruct (existsb (Nat.eqb n) xs) eqn:X,
        (existsb (Nat.eqb n) ys) eqn:Y; auto;
        apply hm_mem_spec in X || apply hm_mem_spec in Y;
        try (apply H in X; apply hm_mem_spec in X; congruence);
        try (apply H in Y; apply hm_mem_spec in Y; congruence). }
    now rewrite E.
  - rewrite (IHt1 xs ys theta H), (IHt2 xs ys theta H). reflexivity.
  - rewrite (IHt1 xs ys theta H), (IHt2 xs ys theta H). reflexivity.
Qed.

(** Эквивалентные схемы имеют одинаковые экземпляры. *)
Lemma scheme_equiv_instance : forall s r t,
  scheme_equiv s r -> instance s t -> instance r t.
Proof.
  intros s r t [Body Bound] [theta E]. exists theta.
  unfold instantiate in *. rewrite <- Body.
  rewrite <- (instantiate_equiv (scheme_body s)
    (scheme_bound s) (scheme_bound r) theta Bound). exact E.
Qed.

(** Эквивалентные схемы имеют одинаковые свободные имена. *)
Lemma scheme_equiv_fv : forall s r x,
  scheme_equiv s r -> (In x (scheme_fv s) <-> In x (scheme_fv r)).
Proof.
  intros s r x [Body Bound]. rewrite !scheme_fv_spec, Body, Bound. tauto.
Qed.

(** При одинаковых свободных именах окружений обобщения эквивалентны. *)
Lemma Gen_equiv : forall g h t,
  (forall x, In x (env_fv g) <-> In x (env_fv h)) ->
  scheme_equiv (Gen g t) (Gen h t).
Proof.
  intros g h t FV. split; [reflexivity|].
  intros x. simpl. rewrite !gen_vars_spec, FV. tauto.
Qed.

(** Переименование индексов под одним новым связыванием. *)
Definition rename_under (rho : nat -> nat) (x : nat) : nat :=
  match x with 0 => 0 | S n => S (rho n) end.

(** Переименование свободных термовых переменных без захвата. *)
Fixpoint expr_rename (rho : nat -> nat) (e : hm_expr) : hm_expr :=
  match e with
  | EVar x => EVar (rho x)
  | EInt => EInt
  | EBool => EBool
  | ELam b => ELam (expr_rename (rename_under rho) b)
  | EApp f a => EApp (expr_rename rho f) (expr_rename rho a)
  | EPair a b => EPair (expr_rename rho a) (expr_rename rho b)
  | ELet r b => ELet (expr_rename rho r) (expr_rename (rename_under rho) b)
  end.

(** Алгебраический шаг [let]: новая подстановка совпадает со старой
    на окружении, а обобщение результата допускает все смешанные
    экземпляры исходного обобщения. Это свойство не содержит типизации;
    ниже оно доказывается выбором свежих имён. *)
Definition transfer_let_property : Prop :=
  forall g h theta a,
  exists theta',
    (forall x, In x (env_fv g) ->
      subst_lookup x theta = subst_lookup x theta') /\
    scheme_transfer theta (Gen g a) (Gen h (type_subst theta' a)).

(** Существование свежих имён доказывает алгебраический шаг [let].
    Запрещены свободные имена целевого окружения и всех образов
    переменных исходного типа. *)
Theorem transfer_let_fresh : transfer_let_property.
Proof.
  intros g h theta a.
  set (xs := gen_vars g a).
  set (avoid := env_fv h ++ subst_type_support theta a).
  exists (subst_freshen xs avoid theta). split.
  - intros x I. unfold xs. apply subst_freshen_Gen_env. exact I.
  - intros local.
    change (instance (Gen h (type_subst (subst_freshen xs avoid theta) a))
      (transfer_type xs theta local a)).
    rewrite (transfer_type_freshen a xs avoid theta local).
    + apply Gen_instance_subst. intros x I.
      apply subst_unfreshen_avoids. unfold avoid.
      apply in_app_iff. auto.
    + intros x y X Y. unfold avoid. apply in_app_iff. right.
      unfold subst_type_support. apply in_flat_map.
      exists x. auto.
Qed.

(** При алгебраическом шаге свежести выполняется перенос произвольного
    вывода типизации; в случае [let] тело переносится со старой
    подстановкой, а правая часть — с обновлённой. *)
Theorem hm_typing_transfer_if_let : transfer_let_property ->
  forall g e t, hm_has_type g e t ->
  forall h rho theta, typing_transfer_env rho theta g h ->
  hm_has_type h (expr_rename rho e) (type_subst theta t).
Proof.
  intros Let g e t Deriv.
  induction Deriv; intros h rho theta Env; simpl.
  - destruct (Env x s H) as [r [Lookup Transfer]].
    eapply HT_Var; [exact Lookup|].
    eapply scheme_transfer_instance; eauto.
  - constructor.
  - constructor.
  - apply HT_Lam. apply IHDeriv.
    apply typing_transfer_env_cons; auto using scheme_transfer_mono.
  - eapply HT_App; eauto.
  - apply HT_Pair; auto.
  - destruct (Let g h theta a) as [theta' [Agree Head]].
    eapply HT_Let.
    + apply IHDeriv1. eapply typing_transfer_env_ext; eauto.
    + apply IHDeriv2. apply typing_transfer_env_cons; auto.
Qed.

(** Общий перенос типизации требует от новых схем принимать смешанные
    экземпляры старых, а не совпадать с ними по множеству свободных имён.
    При [let] свежесть обобщённых имён обеспечивается в правой части;
    в продолжении остаётся исходная внешняя подстановка. *)
Theorem hm_typing_transfer : forall g e t,
  hm_has_type g e t ->
  forall h rho theta, typing_transfer_env rho theta g h ->
  hm_has_type h (expr_rename rho e) (type_subst theta t).
Proof.
  intros g e t Deriv h rho theta Env.
  eapply hm_typing_transfer_if_let; eauto using transfer_let_fresh.
Qed.

(** Вложение окружений сохраняет доступные схемы и множество свободных
    переменных типов; первое условие допускает перестановку кванторов. *)
Definition env_embedding (rho : nat -> nat) (g h : hm_env) : Prop :=
  (forall x s, nth_error g x = Some s ->
    exists r, nth_error h (rho x) = Some r /\ scheme_equiv s r) /\
  (forall x, In x (env_fv g) <-> In x (env_fv h)).

(** Вложение сохраняется при добавлении эквивалентных схем. *)
Lemma env_embedding_cons : forall rho g h s r,
  env_embedding rho g h -> scheme_equiv s r ->
  env_embedding (rename_under rho) (s :: g) (r :: h).
Proof.
  intros rho g h s r [Lookup FV] Eq. split.
  - intros [|x] q E; simpl in *.
    + inversion E; subst. exists r. auto.
    + destruct (Lookup x q E) as [v [A B]]. exists v. auto.
  - intros x. simpl. rewrite !in_app_iff.
    rewrite (scheme_equiv_fv s r x Eq), FV. tauto.
Qed.

(** Перенос вывода по вложению: это структурная лемма с явным
    переименованием индексов и эквивалентностью свободных имён. *)
Theorem hm_typing_embedding : forall g e t,
  hm_has_type g e t -> forall h rho,
  env_embedding rho g h -> hm_has_type h (expr_rename rho e) t.
Proof.
  intros g e t D. induction D; intros h rho Emb; simpl.
  - destruct Emb as [Lookup FV].
    destruct (Lookup x s H) as [r [L Eq]].
    eapply HT_Var; [exact L|eapply scheme_equiv_instance; eauto].
  - constructor.
  - constructor.
  - apply HT_Lam. apply IHD. apply env_embedding_cons; auto.
    split; [reflexivity|tauto].
  - eapply HT_App; eauto.
  - apply HT_Pair; auto.
  - eapply HT_Let.
    + apply IHD1. exact Emb.
    + apply IHD2. apply env_embedding_cons; auto.
      apply Gen_equiv. exact (proj2 Emb).
Qed.

(** Подъём свободных индексов при вставке [amount] связываний на глубине
    [cutoff]; в правой части [let] его собственное связывание не видно. *)
Fixpoint expr_lift (cutoff amount : nat) (e : hm_expr) : hm_expr :=
  match e with
  | EVar x => EVar (if x <? cutoff then x else amount + x)
  | EInt => EInt
  | EBool => EBool
  | ELam body => ELam (expr_lift (S cutoff) amount body)
  | EApp f a => EApp (expr_lift cutoff amount f)
                     (expr_lift cutoff amount a)
  | EPair a b => EPair (expr_lift cutoff amount a)
                       (expr_lift cutoff amount b)
  | ELet rhs body => ELet (expr_lift cutoff amount rhs)
                           (expr_lift (S cutoff) amount body)
  end.

(** Два поточечно одинаковых переименования одинаково действуют на
    выражение, без предположения функциональной экстенсиональности. *)
Lemma expr_rename_ext : forall e rho sigma,
  (forall x, rho x = sigma x) -> expr_rename rho e = expr_rename sigma e.
Proof.
  induction e; intros rho sigma E; simpl; try reflexivity.
  - now rewrite E.
  - f_equal. apply IHe. intros [|x]; simpl; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto. apply IHe2. intros [|x]; simpl; auto.
Qed.

(** Тождественное переименование сохраняет выражение. *)
Lemma expr_rename_identity : forall e,
  expr_rename (fun x => x) e = e.
Proof.
  induction e; simpl; try reflexivity.
  - rewrite (expr_rename_ext e (rename_under (fun x => x)) (fun x => x)).
    + now rewrite IHe.
    + intros [|x]; reflexivity.
  - now rewrite IHe1, IHe2.
  - now rewrite IHe1, IHe2.
  - rewrite (expr_rename_ext e2 (rename_under (fun x => x)) (fun x => x)).
    + now rewrite IHe1, IHe2.
    + intros [|x]; reflexivity.
Qed.

(** Переименование, сдвигающее индексы начиная с указанной глубины. *)
Definition lift_index (cutoff amount x : nat) : nat :=
  if x <? cutoff then x else amount + x.

(** Сдвиг выражения совпадает с соответствующим переименованием. *)
Lemma expr_lift_rename : forall e cutoff amount,
  expr_lift cutoff amount e = expr_rename (lift_index cutoff amount) e.
Proof.
  induction e; intros cutoff amount; simpl; try reflexivity.
  - rewrite IHe. f_equal. apply expr_rename_ext.
    intros [|x]; unfold lift_index, rename_under; simpl; [reflexivity|].
    change ((if x <? cutoff then S x else amount + S x) =
      S (if x <? cutoff then x else amount + x)).
    destruct (x <? cutoff); simpl; lia.
  - rewrite IHe1, IHe2. reflexivity.
  - rewrite IHe1, IHe2. reflexivity.
  - rewrite IHe1, IHe2. f_equal. apply expr_rename_ext.
    intros [|x]; unfold lift_index, rename_under; simpl; [reflexivity|].
    change ((if x <? cutoff then S x else amount + S x) =
      S (if x <? cutoff then x else amount + x)).
    destruct (x <? cutoff); simpl; lia.
Qed.

(** Список свободных имён конкатенации окружений. *)
Lemma env_fv_app : forall g h, env_fv (g ++ h) = env_fv g ++ env_fv h.
Proof. intros; unfold env_fv; apply flat_map_app. Qed.

(** Добавление окружения, не вводящего новых свободных имён типов,
    является вложением с обычным сдвигом индексов. *)
Lemma env_embedding_insert : forall pre g extra,
  (forall x, In x (env_fv extra) -> In x (env_fv (pre ++ g))) ->
  env_embedding (lift_index (length pre) (length extra))
    (pre ++ g) (pre ++ extra ++ g).
Proof.
  intros pre g extra Sub. split.
  - intros x s At. unfold lift_index.
    destruct (x <? length pre) eqn:E.
    + apply Nat.ltb_lt in E. exists s. split; [|split; [reflexivity|tauto]].
      rewrite !nth_error_app1 in * by exact E. exact At.
    + apply Nat.ltb_ge in E. exists s. split; [|split; [reflexivity|tauto]].
      rewrite nth_error_app2 in At by lia.
      rewrite nth_error_app2 by lia.
      rewrite nth_error_app2 by lia.
      replace (length extra + x - length pre - length extra)
        with (x - length pre) by lia. exact At.
  - intros x. rewrite !env_fv_app, !in_app_iff.
    specialize (Sub x). rewrite env_fv_app, in_app_iff in Sub. tauto.
Qed.

(** Конструктивное ослабление для вставки окружения без новых свободных
    переменных типов, с корректным сдвигом индексов де Брейна. *)
Theorem hm_typing_weakening_fv : forall pre g extra e t,
  (forall x, In x (env_fv extra) -> In x (env_fv (pre ++ g))) ->
  hm_has_type (pre ++ g) e t ->
  hm_has_type (pre ++ extra ++ g) (expr_lift (length pre) (length extra) e) t.
Proof.
  intros pre g extra e t Sub Typ. rewrite expr_lift_rename.
  eapply hm_typing_embedding; [exact Typ|].
  apply env_embedding_insert. exact Sub.
Qed.

(** Структурное ослабление со сдвигом индексов де Брейна допускает и
    новые свободные имена типов. Их пересечение с исходными кванторами
    [Gen] обрабатывает общий перенос, заново выбирая обобщаемые имена
    в правых частях [let]. *)
Theorem hm_typing_weakening : forall pre g extra e t,
  hm_has_type (pre ++ g) e t ->
  hm_has_type (pre ++ extra ++ g) (expr_lift (length pre) (length extra) e) t.
Proof.
  intros pre g extra e t Deriv.
  rewrite expr_lift_rename.
  replace t with (type_subst [] t) by apply type_subst_empty.
  eapply hm_typing_transfer; [exact Deriv|].
  intros x s At. exists s. split; [|apply scheme_transfer_refl].
  unfold lift_index.
  destruct (x <? length pre) eqn:E.
  - apply Nat.ltb_lt in E.
    rewrite !nth_error_app1 in * by exact E. exact At.
  - apply Nat.ltb_ge in E.
    rewrite nth_error_app2 in At by lia.
    rewrite nth_error_app2 by lia.
    rewrite nth_error_app2 by lia.
    replace (length extra + x - length pre - length extra)
      with (x - length pre) by lia. exact At.
Qed.

(** Сохранение типизации безопасной подстановкой. Без условия
    [env_subst_safe] свободное имя из образа может быть захвачено
    квантором существующей схемы; при [let] требуется также доказать
    перенос обобщения с переименованием связанных имён. *)
Theorem hm_typing_type_subst : forall g e t theta,
  env_subst_safe theta g ->
  hm_has_type g e t ->
  hm_has_type (env_subst theta g) e (type_subst theta t).
Proof.
  intros g e t theta Safe Deriv.
  pose proof (hm_typing_transfer g e t Deriv (env_subst theta g)
    (fun x => x) theta) as Transfer.
  rewrite expr_rename_identity in Transfer. apply Transfer.
  intros x s Lookup. exists (scheme_subst theta s). split.
  - unfold env_subst. rewrite nth_error_map, Lookup. reflexivity.
  - apply scheme_subst_transfer. apply Safe.
    eapply nth_error_In. exact Lookup.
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

(** Переименование действует только на листьях и не меняет конструкторы. *)
Fixpoint hm_w_rename_type (f : nat -> nat) (t : hm_type) : hm_type :=
  match t with
  | TVar x => TVar (f x)
  | TInt => TInt
  | TBool => TBool
  | TArrow a b => TArrow (hm_w_rename_type f a) (hm_w_rename_type f b)
  | TPair a b => TPair (hm_w_rename_type f a) (hm_w_rename_type f b)
  end.

(** Поточечное действие отображения имён продолжается на целый тип. *)
Lemma hm_w_rename_from_leaves : forall f t s,
  (forall x, In x (type_fv t) -> type_subst s (TVar x) = TVar (f x)) ->
  hm_w_rename_type f t = type_subst s t.
Proof.
  intros f t. induction t; intros s On; try reflexivity.
  - symmetry. apply On. now left.
  - cbn [hm_w_rename_type type_subst]. f_equal.
    + apply IHt1. intros x X. apply On, in_or_app. now left.
    + apply IHt2. intros x X. apply On, in_or_app. now right.
  - cbn [hm_w_rename_type type_subst]. f_equal.
    + apply IHt1. intros x X. apply On, in_or_app. now left.
    + apply IHt2. intros x X. apply On, in_or_app. now right.
Qed.

(** Равенство типов с точностью до взаимно обратного переименования
    на их поддержках. Оба направления фиксируют все свободные имена Γ,
    включая те, которые не встречаются в результате. *)
Definition hm_w_same_type_up_to_names gamma A B : Prop :=
  exists f g,
    hm_w_rename_type f A = B /\ hm_w_rename_type g B = A /\
    (forall x, In x (type_fv A) -> g (f x) = x) /\
    (forall y, In y (type_fv B) -> f (g y) = y) /\
    (forall x, In x (env_fv gamma) -> f x = x /\ g x = x).

(** Подстановка, обратимая на листе, переводит его в лист, после чего
    оба отображения имён обращают друг друга. *)
Local Lemma hm_w_recovered_leaf : forall s d x,
  type_subst d (type_subst s (TVar x)) = TVar x ->
  type_subst s (TVar x) = TVar (hm_decl_rename_image s x) /\
  hm_decl_rename_image d (hm_decl_rename_image s x) = x.
Proof.
  intros s d x Recover.
  destruct (hm_decl_type_recovery_name _ _ _ Recover) as [y [S D]].
  unfold hm_decl_rename_image. now rewrite S, D.
Qed.

(** Взаимные экземпляры различаются только выбором имён. Обратная
    подстановка не может превратить конструктор в переменную, поэтому
    она вынуждает каждый изменённый лист остаться листом. *)
Theorem hm_w_mutual_instance_renaming : forall gamma A B,
  HMDeclarativeSyntax.instance (Gen gamma A) B ->
  HMDeclarativeSyntax.instance (Gen gamma B) A ->
  hm_w_same_type_up_to_names gamma A B.
Proof.
  intros gamma A B InstA InstB.
  apply Gen_instance_iff in InstA as [s [FS ES]].
  apply Gen_instance_iff in InstB as [d [FD ED]].
  assert (Aback : forall x, In x (type_fv A) ->
    type_subst s (TVar x) = TVar (hm_decl_rename_image s x) /\
    hm_decl_rename_image d (hm_decl_rename_image s x) = x).
  { intros x X. apply hm_w_recovered_leaf.
    eapply hm_decl_type_recovery_variables; [|exact X].
    now rewrite ES. }
  assert (Bback : forall x, In x (type_fv B) ->
    type_subst d (TVar x) = TVar (hm_decl_rename_image d x) /\
    hm_decl_rename_image s (hm_decl_rename_image d x) = x).
  { intros x X. apply hm_w_recovered_leaf.
    eapply hm_decl_type_recovery_variables; [|exact X].
    now rewrite ED. }
  exists (hm_decl_rename_image s), (hm_decl_rename_image d).
  split.
  - rewrite <- ES. apply hm_w_rename_from_leaves.
    intros x X. exact (proj1 (Aback x X)).
  - split.
    + rewrite <- ED. apply hm_w_rename_from_leaves.
      intros x X. exact (proj1 (Bback x X)).
    + split.
      * intros x X. exact (proj2 (Aback x X)).
      * split.
        -- intros x X. exact (proj2 (Bback x X)).
        -- intros x X. unfold hm_decl_rename_image. simpl.
           now rewrite (FS x X), (FD x X).
Qed.
