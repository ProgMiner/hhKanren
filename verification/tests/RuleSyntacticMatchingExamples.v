From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleInstantiation
  Rule.Preparation.RulePreparation.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module M := Matching.Matching.
Module MS := Matching.MatchingSoundness.

Require Import Rule.Reduction.Syntactic.RuleReductionSyntacticMatching.

(** ** Дополнительные формы синтаксического моста *)

(** Если [inst_tree] вернул дерево [t], то [inst_pure] от перевода той же
    цели в том же окружении возвращает [tree_to_goal t]. Вторая компонента
    утверждения для программных формул есть [True]; она служит предикатом
    совместной индукции и не утверждает соответствия для этих формул. *)
Theorem inst_tree_inst_pure_both :
  (forall B (g : RF.goal B) (env : environment B)
      (t : RP.goal_tree Empty_set),
     RP.inst_tree env g = Some t ->
     inst_pure env (RT.translate_goal g) = Some (tree_to_goal t)) /\
  (forall B (d : RF.clause B), True).
Proof.
  apply (RF.formula_mutual_ind
    (fun B (g : RF.goal B) =>
       forall (env : environment B) (t : RP.goal_tree Empty_set),
         RP.inst_tree env g = Some t ->
         inst_pure env (RT.translate_goal g) = Some (tree_to_goal t))
    (fun B (d : RF.clause B) => True)).
  - intros B0 n u env t I. simpl in I |- *. injection I as <-. reflexivity.
  - intros B0 a b env t I. simpl in I |- *. injection I as <-. reflexivity.
  - intros B0 env t I. simpl in I |- *. injection I as <-. reflexivity.
  - intros B0 env t I. simpl in I |- *. injection I as <-. reflexivity.
  - intros B0 a Ha b Hb env t I. simpl in I |- *.
    destruct (RP.inst_tree env a) as [ta|] eqn:Ea; [|discriminate].
    destruct (RP.inst_tree env b) as [tb|] eqn:Eb; [|discriminate].
    injection I as <-.
    rewrite (Ha env ta Ea), (Hb env tb Eb). reflexivity.
  - intros B0 a Ha b Hb env t I. simpl in I |- *.
    destruct (RP.inst_tree env a) as [ta|] eqn:Ea; [|discriminate].
    destruct (RP.inst_tree env b) as [tb|] eqn:Eb; [|discriminate].
    injection I as <-.
    rewrite (Ha env ta Ea), (Hb env tb Eb). reflexivity.
  - intros B0 a Ha env t I. simpl in I |- *. discriminate I.
  - intros B0 a Ha env t I. simpl in I |- *. discriminate I.
  - intros B0 d Hd a Ha env t I. simpl in I |- *. discriminate I.
  - intros B0 q Hq n a Ha d Hd k Hk env t I. simpl in I |- *. discriminate I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
Qed.

(** Целевая компонента предыдущей теоремы: успешное построение дерева
    определяет результат инстанцирования перевода цели. *)
Corollary inst_tree_inst_pure : forall B (env : environment B)
    (g : RF.goal B) (t : RP.goal_tree Empty_set),
  RP.inst_tree env g = Some t ->
  inst_pure env (RT.translate_goal g) = Some (tree_to_goal t).
Proof.
  intros B env g t I. exact (proj1 inst_tree_inst_pure_both B g env t I).
Qed.

(** Итоговая форма чтения: для успешной подготовки [match_image vs sigma]
    есть обычное чтение хранилища [sigma]. *)
Corollary prepare_match_image_store_read : forall B (level : nat) (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) (n : nat)
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  forall x, M.match_image vs sigma x = store_read sigma x.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' H x.
  apply match_image_reads_store.
  exact (prepare_sigma_domain B level s S env q n a d vs a' d' sigma s' H).
Qed.

(** ** 7. Контрпримеры: нормализация и подстановка существенны

    Нормализация может менять листья: ниже
    строится конкретное хранилище [cx ↦ Cst 1] и два различных дерева,
    нормализованные образы которых равны. Это опровергает вывод о равенстве
    исходных деревьев только из равенства нормализованных, но не является
    контрпримером с успешным вызовом [prepare]. Отдельный пример показывает,
    что произвольные нормализация и подстановка не коммутируют; поэтому
    менять их порядок в общей теореме без дополнительных условий нельзя. *)

Section Counterexample.

(** Логическая переменная, связанная в хранилище контрпримера. *)
Definition cx : variable := (0, 0).

(** Логическая переменная, отличная от [cx] и свободная в [cstore]. *)
Definition cy : variable := (1, 0).

(** Хранилище [cx ↦ Cst 1]. *)
Definition cstore : StoreImpl.t :=
  StoreImpl.set cx (Cst 1) StoreImpl.empty.

(** Оно нормализуется: единственная связь ведёт в константу. *)
Lemma cstore_normalizes : store_normalizes cstore.
Proof.
  intros y t L. destruct (variable_eq_dec y cx) as [E|NE].
  - subst y. unfold cstore in L. rewrite StoreImpl.lookup_set_eq in L.
    injection L as <-.
    exists (Cst 1). eapply normal_bound;
      [unfold cstore; apply StoreImpl.lookup_set_eq|
       apply Normal_constant, Walk_constant].
  - unfold cstore in L. rewrite StoreImpl.lookup_set_neq in L by congruence.
    rewrite StoreImpl.lookup_empty in L. discriminate L.
Qed.

(** У логической переменной [cy] нет связи в хранилище: его единственный
    ключ — отличная от неё переменная [cx]. *)
Lemma cstore_cy_free : StoreImpl.lookup cy cstore = None.
Proof.
  unfold cstore. rewrite StoreImpl.lookup_set_neq.
  - apply StoreImpl.lookup_empty.
  - intros E. unfold cx, cy in E. discriminate E.
Qed.

(** Нормализация [cx] равна константе [1]. *)
Lemma cstore_normal_cx : normal cstore (LVar cx) (Cst 1).
Proof.
  eapply normal_bound.
  - unfold cstore. apply StoreImpl.lookup_set_eq.
  - apply Normal_constant, Walk_constant.
Qed.

(** Нормализация свободной [cy] оставляет её собой. *)
Lemma cstore_normal_cy : normal cstore (LVar cy) (LVar cy).
Proof.
  eapply Normal_variable. apply Walk_free. exact cstore_cy_free.
Qed.

(** Нормализация переменной [cx] даёт константу, а не саму переменную:
    [norm_term] не тождествен. *)
Lemma norm_not_identity :
  RP.norm_term (B := Empty_set) cstore cstore_normalizes (LVar cx) = Cst 1.
Proof.
  assert (E : normal_form cstore cstore_normalizes (LVar cx) = Cst 1).
  { apply (proj1 (normal_iff_normal_form cstore cstore_normalizes
      (LVar cx) (Cst 1))). exact cstore_normal_cx. }
  cbn [RP.norm_term]. unfold RP.norm_var. rewrite E. reflexivity.
Qed.

(** Первое дерево: равенство с переменной [cx]. *)
Definition cta : RP.goal_tree Empty_set :=
  RP.GTEq (B := Empty_set) (LVar cx) (Cst 0).

(** Второе дерево: равенство с константой [1] — нормализованный образ
    первого дерева. *)
Definition ctq : RP.goal_tree Empty_set :=
  RP.GTEq (B := Empty_set) (Cst 1) (Cst 0).

(** Нормализованные деревья совпадают. *)
Lemma cta_norm_eq_ctq : RP.tree_map_term
    (RP.norm_term (B := Empty_set) cstore cstore_normalizes) cta =
  RP.tree_map_term (RP.norm_term (B := Empty_set) cstore cstore_normalizes) ctq.
Proof.
  unfold cta, ctq.
  change (RP.GTEq (B := Empty_set)
            (RP.norm_term (B := Empty_set) cstore cstore_normalizes (LVar cx))
            (RP.norm_term (B := Empty_set) cstore cstore_normalizes (Cst 0)) =
          RP.GTEq (B := Empty_set)
            (RP.norm_term (B := Empty_set) cstore cstore_normalizes (Cst 1))
            (RP.norm_term (B := Empty_set) cstore cstore_normalizes (Cst 0))).
  rewrite norm_not_identity. reflexivity.
Qed.

(** Исходные деревья различны: подстановка, тождественная на переменных,
    их не уравнивает. *)
Lemma cta_not_ctq : RP.tree_instance (fun v => LVar v) cta <> ctq.
Proof.
  unfold cta, ctq.
  change (RP.GTEq (B := Empty_set) (LVar cx) (Cst 0) <>
          RP.GTEq (B := Empty_set) (Cst 1) (Cst 0)).
  intros E. inversion E.
Qed.

(** КОНТРПРИМЕР. Существует нормализуемое хранилище и два дерева, у которых
    совпадают нормализованные образы, но не совпадают исходные. Поэтому
    из равенства нормализованных деревьев одного этого вывода об исходных
    деревьях сделать нельзя. Пример не предъявляет отдельный успешный вызов
    [prepare]; он показывает ограничение рассуждения по деревьям. *)
Theorem unnormalized_form_fails :
  exists (s : StoreImpl.t) (S : store_normalizes s)
    (ta tq : RP.goal_tree Empty_set),
    RP.tree_instance (fun v => LVar v)
      (RP.tree_map_term (RP.norm_term (B := Empty_set) s S) ta) =
    RP.tree_map_term (RP.norm_term (B := Empty_set) s S) tq /\
    RP.tree_instance (fun v => LVar v) ta <> tq.
Proof.
  exists cstore, cstore_normalizes, cta, ctq.
  split.
  - (* тождественная подстановка не меняет нормализованный образ *)
    assert (Hid : RP.tree_instance (fun v => LVar v)
        (RP.tree_map_term (RP.norm_term (B := Empty_set) cstore
          cstore_normalizes) cta) =
        RP.tree_map_term (RP.norm_term (B := Empty_set) cstore
          cstore_normalizes) cta).
    { apply tree_instance_identity. intros v O. reflexivity. }
    rewrite Hid. exact cta_norm_eq_ctq.
  - exact cta_not_ctq.
Qed.

(** Нормализация не коммутирует с произвольной подстановкой: [cy] не связана
    в [cstore], но подстановка [cy ↦ LVar cx] вводит связанную в этом
    хранилище переменную [cx]. Поэтому нормализация перед подстановкой даёт
    [LVar cx], а нормализация после подстановки — [Cst 1]. Данный пример не
    утверждает, что эта подстановка получена успешной подготовкой правила. *)
Theorem norm_instance_do_not_commute :
  exists (s : StoreImpl.t) (S : store_normalizes s)
    (rho : variable -> runtime_term),
    instance rho (RP.norm_term (B := Empty_set) s S (LVar cy)) = LVar cx /\
    RP.norm_term (B := Empty_set) s S (instance rho (LVar cy)) = Cst 1.
Proof.
  exists cstore, cstore_normalizes,
    (fun v => if variable_eq_dec v cy then LVar cx else LVar v).
  split.
  - (* нормализация свободной [cy] оставляет её собой *)
    assert (N1 : RP.norm_term (B := Empty_set) cstore cstore_normalizes
        (LVar cy) = LVar cy).
    { assert (E : normal_form cstore cstore_normalizes (LVar cy) = LVar cy).
      { apply (proj1 (normal_iff_normal_form cstore cstore_normalizes
          (LVar cy) (LVar cy))). exact cstore_normal_cy. }
      cbn [RP.norm_term]. unfold RP.norm_var. rewrite E. reflexivity. }
    rewrite N1. unfold instance. simpl.
    destruct (variable_eq_dec cy cy) as [E|NE]; [|congruence].
    destruct (variable_eq_dec cy cy) as [E2|NE2]; [|congruence].
    reflexivity.
  - (* подстановка даёт [cx], нормализация — константу *)
    unfold instance. simpl.
    destruct (variable_eq_dec cy cy) as [E|NE]; [|congruence].
    destruct (variable_eq_dec cy cy) as [E2|NE2]; [|congruence].
    exact norm_not_identity.
Qed.

End Counterexample.

