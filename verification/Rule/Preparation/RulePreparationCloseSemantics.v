From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke
  Substitution.Substitution Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Preparation.RulePreparationForwardSound.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.

(** * Семантика [∀]-замыкания производной программной формулы: корректный мост

    Свойство [close_many_bridge] ложно: его гипотеза
    распространяется лишь на текущий мир и лишь на значения из его области,
    тогда как [DForall] квантифицирует по ВСЕМ будущим
    мирам и ВСЕМ элементам их (возрастающих) областей. Этот семантический
    дефект следует отличать от старой формулировки синтаксической леммы
    [RulePreparationDerive.close_body_open]. Настоящий файл доказывает достаточный
    конструктивный мост:

    - гипотеза квантифицируется по базовым оценкам, всем [v] с
      [future M w v] и всем семействам [assign], дающим элемент области
      [domain M v] каждому замыкаемому имени; список имён не имеет повторов
      и не пересекается со списком логических имён тела;
    - заключение — истинность [close_many qs d] в мире [w] при оценке
      [rho];
    - внутри используются доказанный [RulePreparationDerive.close_subst_fusion],
      семантика [rename_open] ([rename_open_semantics] через [open_agree])
      и семантика подстановки [RulePreparationForwardSound.sigma_subst_rule_forces];
      ключевой синтаксический факт — замыкаемое имя исчезает из списка
      логических имён [closeGen]/[closeCen] ([close_gen_supp_avoid]), что даёт
      переоценочную инвариантность ([rule_forces_supp_agrees]).

    Истинность замкнутой программной формулы как закона НЕ предполагается: мост —
    достаточное условие: тело истинно при всех указанных переоценках в
    будущих мирах, а замыкаемые имена отсутствуют в списке его логических имён.
    Предполагается также отсутствие повторов и истинность для любой базовой
    оценки. Обратное направление здесь не доказывается. Общая корректность
    поиска не заявляется. *)

(** ** Списки логических имён формул с [GRule]

    Синтаксический список логических имён формулы строится по спискам имён
    её термов; связанные имена [BVar] не входят. Переоценочная инвариантность
    формулируется по принадлежности этому списку. *)

Fixpoint goal_supp {B} (g : RF.goal B) : list variable :=
  match g with
  | RF.GAtom _ t => term_logical_support t
  | RF.GEq a b => (term_logical_support a ++ term_logical_support b)%list
  | RF.GTrue | RF.GFalse => []%list
  | RF.GAnd a b | RF.GOr a b => (goal_supp a ++ goal_supp b)%list
  | RF.GExists a | RF.GForall a => goal_supp a
  | RF.GImplies d a => (clause_supp d ++ goal_supp a)%list
  | RF.GRule q _ a d k =>
      (goal_supp q ++
       (goal_supp a ++ (clause_supp d ++ goal_supp k)))%list
  end
with clause_supp {B} (d : RF.clause B) : list variable :=
  match d with
  | RF.DAtom _ t => term_logical_support t
  | RF.DImplies g _ t => (goal_supp g ++ term_logical_support t)%list
  | RF.DForall d => clause_supp d
  | RF.DAnd d e => (clause_supp d ++ clause_supp e)%list
  end.

(** Вхождение в левую или правую часть конкатенации даёт вхождение в список
    имён надструктуры. *)

Lemma supp_mono_app_l : forall (y : variable) (l1 l2 : list variable),
  In y l1 -> In y (l1 ++ l2).
Proof. intros y l1 l2 I. apply in_app_iff. left. exact I. Qed.

Lemma supp_mono_app_r : forall (y : variable) (l1 l2 : list variable),
  In y l2 -> In y (l1 ++ l2).
Proof. intros y l1 l2 I. apply in_app_iff. right. exact I. Qed.

(** Перенос вхождения из списка имён подформулы в список имён надформулы:
    поиск пути через конкатенации с возвратами. *)

Ltac supp_any h := first
  [ exact h
  | apply supp_mono_app_l; supp_any h
  | apply supp_mono_app_r; supp_any h ].

Ltac supp_side L :=
  intros y I; apply (L y); supp_any I.

(** Противоречие из условий членства: либо отрицание вхождения в конс
    опровергается явным вхождением ([left; reflexivity]), либо вхождения
    разбираются [in_inv] и ищется пара [P]/[~ P]. *)

Section CloseSemantics.
  Context (M : kripke_model).

  (** ** Переоценки логических имён

      [reassign_logical] заменяет значение одного логического имени;
      [reassign_many] — значения всех имён списка (поэлементно, через
      разрешимое вхождение). Связанные и eigen-компоненты не трогаются. *)

  Definition reassign_logical {B} (rho : valuation M B) (x : variable)
      (a : individual M) : valuation M B :=
    {| logical_value := fun y =>
         if variable_eq_dec y x then a else logical_value M rho y;
       eigen_value := eigen_value M rho;
       bound_value := bound_value M rho |}.

  Fixpoint reassign_many {B} (rho : valuation M B)
      (assign : variable -> individual M) (qs : list variable)
      : valuation M B :=
    match qs with
    | [] => rho
    | x :: qs' =>
        reassign_logical (reassign_many rho assign qs') x (assign x)
    end.

  (** ** Оценка термов по списку имён

      Если оценки согласованы на логических именах терма, на
      всех eigen-переменных и на всех связанных переменных, терм вычисляется
      одинаково. Индукция по терму с разбором вхождений. *)

  (** [binders_valuation] строит границу связанных имён только из [f] и
      внешней границы, поэтому при согласованных внешних границах границы
      двух телескопических оценок совпадают. *)

  Lemma binders_valuation_eigen_agree : forall n (f : nat -> individual M)
      B (rho1 rho2 : valuation M B),
    (forall x, eigen_value M rho1 x = eigen_value M rho2 x) ->
    forall x, eigen_value M (RT.binders_valuation M n f rho1) x =
              eigen_value M (RT.binders_valuation M n f rho2) x.
  Proof.
    intros n; induction n as [|n IH]; intros f B rho1 rho2 Ag x.
    - exact (Ag x).
    - simpl. apply IH. exact Ag.
  Qed.

  Lemma binders_valuation_bound_agree : forall n (f : nat -> individual M)
      B (rho1 rho2 : valuation M B),
    (forall b, bound_value M rho1 b = bound_value M rho2 b) ->
    forall b : RF.binders n B,
      bound_value M (RT.binders_valuation M n f rho1) b =
      bound_value M (RT.binders_valuation M n f rho2) b.
  Proof.
    intros n; induction n as [|n IH]; intros f B rho1 rho2 Ag b.
    - exact (Ag b).
    - destruct b as [b'|].
      + simpl. apply IH. exact Ag.
      + reflexivity.
  Qed.

  Lemma term_eval_supp_agrees : forall B (t : term B)
      (rho1 rho2 : valuation M B),
    (forall y, In y (term_logical_support t) ->
       logical_value M rho1 y = logical_value M rho2 y) ->
    (forall x, eigen_value M rho1 x = eigen_value M rho2 x) ->
    (forall b, bound_value M rho1 b = bound_value M rho2 b) ->
    eval M rho1 t = eval M rho2 t.
  Proof.
    intros B t; induction t as [x|x|b|c|a IHa b0 IHb]; intros rho1 rho2 L E Bd;
      simpl.
    - apply (L x). left. reflexivity.
    - apply E.
    - apply Bd.
    - reflexivity.
    - rewrite (IHa rho1 rho2 (fun y I => L y (supp_mono_app_l y _ _ I)) E Bd),
        (IHb rho1 rho2 (fun y I => L y (supp_mono_app_r y _ _ I)) E Bd).
      reflexivity.
  Qed.

  (** ** Переоценочная инвариантность истинности

      Если две оценки согласованы на логических именах формулы (и на
      всех eigen-переменных и связанных переменных), истинность формулы в любом
      мире совпадает. Взаимная индукция по формулам; квантификаторы
      используют, что [extend] копирует логическую и eigen-компоненты, а
      [binders_valuation] строит общую телескопическую границу. *)

  Lemma rule_forces_supp_agrees :
    (forall B (g : RF.goal B),
       forall w (rho1 rho2 : valuation M B),
         (forall y, In y (goal_supp g) ->
            logical_value M rho1 y = logical_value M rho2 y) ->
         (forall x, eigen_value M rho1 x = eigen_value M rho2 x) ->
         (forall b, bound_value M rho1 b = bound_value M rho2 b) ->
         RT.rule_forces_goal M w rho1 g <->
         RT.rule_forces_goal M w rho2 g) /\
    (forall B (d : RF.clause B),
       forall w (rho1 rho2 : valuation M B),
         (forall y, In y (clause_supp d) ->
            logical_value M rho1 y = logical_value M rho2 y) ->
         (forall x, eigen_value M rho1 x = eigen_value M rho2 x) ->
         (forall b, bound_value M rho1 b = bound_value M rho2 b) ->
         RT.rule_forces_clause M w rho1 d <->
         RT.rule_forces_clause M w rho2 d).
  Proof.
    apply (RF.formula_mutual_ind
      (fun B (g : RF.goal B) =>
         forall w (rho1 rho2 : valuation M B),
         (forall y, In y (goal_supp g) ->
            logical_value M rho1 y = logical_value M rho2 y) ->
         (forall x, eigen_value M rho1 x = eigen_value M rho2 x) ->
         (forall b, bound_value M rho1 b = bound_value M rho2 b) ->
         RT.rule_forces_goal M w rho1 g <->
         RT.rule_forces_goal M w rho2 g)
      (fun B (d : RF.clause B) =>
         forall w (rho1 rho2 : valuation M B),
         (forall y, In y (clause_supp d) ->
            logical_value M rho1 y = logical_value M rho2 y) ->
         (forall x, eigen_value M rho1 x = eigen_value M rho2 x) ->
         (forall b, bound_value M rho1 b = bound_value M rho2 b) ->
         RT.rule_forces_clause M w rho1 d <->
         RT.rule_forces_clause M w rho2 d));
      intros; cbn [RT.rule_forces_goal RT.rule_forces_clause].
    - (* GAtom *)
      rewrite (term_eval_supp_agrees _ t rho1 rho2);
        try (intros y I; apply (H y); supp_any I); try exact H0; try exact H1;
        try (apply iff_refl).
    - (* GEq *)
      rewrite (term_eval_supp_agrees _ t rho1 rho2),
        (term_eval_supp_agrees _ t0 rho1 rho2);
        try (intros y I; apply (H y); supp_any I); try exact H0; try exact H1;
        try (apply iff_refl).
    - (* GTrue *) reflexivity.
    - (* GFalse *) reflexivity.
    - (* GAnd *)
      assert (HA : RT.rule_forces_goal M w rho1 g <->
                   RT.rule_forces_goal M w rho2 g)
        by (apply (H _ rho1 rho2); [supp_side H1 | exact H2 | exact H3]).
      assert (HB : RT.rule_forces_goal M w rho1 g0 <->
                   RT.rule_forces_goal M w rho2 g0)
        by (apply (H0 _ rho1 rho2); [supp_side H1 | exact H2 | exact H3]).
      rewrite HA, HB. apply iff_refl.
    - (* GOr *)
      assert (HA : RT.rule_forces_goal M w rho1 g <->
                   RT.rule_forces_goal M w rho2 g)
        by (apply (H _ rho1 rho2); [supp_side H1 | exact H2 | exact H3]).
      assert (HB : RT.rule_forces_goal M w rho1 g0 <->
                   RT.rule_forces_goal M w rho2 g0)
        by (apply (H0 _ rho1 rho2); [supp_side H1 | exact H2 | exact H3]).
      rewrite HA, HB. apply iff_refl.
    - (* GExists *)
      split.
      + intros [x0 [Dx Hx]]. exists x0. split; [exact Dx|].
        exact (proj1 (H _ (Kripke.extend M x0 rho1) (Kripke.extend M x0 rho2)
          (fun y I => H0 y I) H1
          (fun b => match b with Some b0 => H2 b0 | None => eq_refl end)) Hx).
      + intros [x0 [Dx Hx]]. exists x0. split; [exact Dx|].
        exact (proj2 (H _ (Kripke.extend M x0 rho1) (Kripke.extend M x0 rho2)
          (fun y I => H0 y I) H1
          (fun b => match b with Some b0 => H2 b0 | None => eq_refl end)) Hx).
    - (* GForall *)
      split; intros Hv v x0 Fv Dx.
      + exact (proj1 (H _ (Kripke.extend M x0 rho1) (Kripke.extend M x0 rho2)
          (fun y I => H0 y I) H1
          (fun b => match b with Some b0 => H2 b0 | None => eq_refl end))
          (Hv v x0 Fv Dx)).
      + exact (proj2 (H _ (Kripke.extend M x0 rho1) (Kripke.extend M x0 rho2)
          (fun y I => H0 y I) H1
          (fun b => match b with Some b0 => H2 b0 | None => eq_refl end))
          (Hv v x0 Fv Dx)).
    - (* GImplies *)
      assert (IHc : forall w', RT.rule_forces_clause M w' rho1 c <->
        RT.rule_forces_clause M w' rho2 c)
        by (intro w'; apply (H _ rho1 rho2);
            [supp_side H1 | exact H2 | exact H3]).
      assert (IHg : forall w', RT.rule_forces_goal M w' rho1 g <->
        RT.rule_forces_goal M w' rho2 g)
        by (intro w'; apply (H0 _ rho1 rho2);
            [supp_side H1 | exact H2 | exact H3]).
      split.
      + intros Hv v Fv Hc.
        exact (proj1 (IHg v) (Hv v Fv (proj2 (IHc v) Hc))).
      + intros Hv v Fv Hc.
        exact (proj2 (IHg v) (Hv v Fv (proj1 (IHc v) Hc))).
    - (* GRule *)
      assert (IHq : forall w', RT.rule_forces_goal M w' rho1 query <->
        RT.rule_forces_goal M w' rho2 query)
        by (intro w'; apply (H _ rho1 rho2);
            [supp_side H3 | exact H4 | exact H5]).
      assert (IHa : forall w' (f : nat -> individual M),
        RT.rule_forces_goal M w' (RT.binders_valuation M n f rho1) g <->
        RT.rule_forces_goal M w' (RT.binders_valuation M n f rho2) g)
        by (intros w' f; apply (H0 _ _ _);
            [intros y I; rewrite !(RulePreparationForwardSound.binders_valuation_logical M);
             apply (H3 y); supp_any I
            | apply binders_valuation_eigen_agree; exact H4
            | apply binders_valuation_bound_agree; exact H5]).
      assert (IHd : forall w' (f : nat -> individual M),
        RT.rule_forces_clause M w' (RT.binders_valuation M n f rho1) c <->
        RT.rule_forces_clause M w' (RT.binders_valuation M n f rho2) c)
        by (intros w' f; apply (H1 _ _ _);
            [intros y I; rewrite !(RulePreparationForwardSound.binders_valuation_logical M);
             apply (H3 y); supp_any I
            | apply binders_valuation_eigen_agree; exact H4
            | apply binders_valuation_bound_agree; exact H5]).
      assert (IHk : forall w', RT.rule_forces_goal M w' rho1 g0 <->
        RT.rule_forces_goal M w' rho2 g0)
        by (intro w'; apply (H2 _ rho1 rho2);
            [supp_side H3 | exact H4 | exact H5]).
      split.
      + intros [Q K]. split.
        * exact (proj1 (IHq w) Q).
        * intros v Fv HL. apply (proj1 (IHk v)).
          apply (K v Fv). intros u f Fu Ds A0.
          apply (proj2 (IHd u f)).
          apply (HL u f Fu Ds).
          exact (proj1 (IHa u f) A0).
      + intros [Q K]. split.
        * exact (proj2 (IHq w) Q).
        * intros v Fv HL. apply (proj2 (IHk v)).
          apply (K v Fv). intros u f Fu Ds A0.
          apply (proj1 (IHd u f)).
          apply (HL u f Fu Ds).
          exact (proj2 (IHa u f) A0).
    - (* DAtom *)
      rewrite (term_eval_supp_agrees _ t rho1 rho2);
        try (intros y I; apply (H y); supp_any I); try exact H0; try exact H1;
        try (apply iff_refl).
    - (* DImplies *)
      assert (IHg : forall w', RT.rule_forces_goal M w' rho1 g <->
        RT.rule_forces_goal M w' rho2 g)
        by (intro w'; apply (H _ rho1 rho2);
            [supp_side H0 | exact H1 | exact H2]).
      split.
      + intros Hv v Fv Hg'.
        rewrite <- (term_eval_supp_agrees _ t rho1 rho2);
          try (intros y I; apply (H0 y); supp_any I);
          try exact H1; try exact H2.
        exact (Hv v Fv (proj2 (IHg v) Hg')).
      + intros Hv v Fv Hg'.
        rewrite (term_eval_supp_agrees _ t rho1 rho2);
          try (intros y I; apply (H0 y); supp_any I);
          try exact H1; try exact H2.
        exact (Hv v Fv (proj1 (IHg v) Hg')).
    - (* DForall *)
      split; intros Hv v x0 Fv Dx.
      + exact (proj1 (H _ (Kripke.extend M x0 rho1) (Kripke.extend M x0 rho2)
          (fun y I => H0 y I) H1
          (fun b => match b with Some b0 => H2 b0 | None => eq_refl end))
          (Hv v x0 Fv Dx)).
      + exact (proj2 (H _ (Kripke.extend M x0 rho1) (Kripke.extend M x0 rho2)
          (fun y I => H0 y I) H1
          (fun b => match b with Some b0 => H2 b0 | None => eq_refl end))
          (Hv v x0 Fv Dx)).
    - (* DAnd *)
      assert (HD : RT.rule_forces_clause M w rho1 c <->
                   RT.rule_forces_clause M w rho2 c)
        by (apply (H _ rho1 rho2); [supp_side H1 | exact H2 | exact H3]).
      assert (HE : RT.rule_forces_clause M w rho1 c0 <->
                   RT.rule_forces_clause M w rho2 c0)
        by (apply (H0 _ rho1 rho2); [supp_side H1 | exact H2 | exact H3]).
      rewrite HD, HE. apply iff_refl.
  Qed.

  (** ** Списки имён при [rename_open]

      При тотальном отображении связанных имён [rename_open_term] сохраняет
      список логических имён: [LVar] проходит неизменной, а каждая [BVar]
      переименовывается и не заменяется термом по умолчанию. Без тотальности
      терм замены может привнести новые логические имена. *)

  Lemma rename_open_term_supp : forall B C (pm : B -> option C)
      (t0 : runtime_term),
    (forall b, pm b <> None) ->
    forall u : term B,
      term_logical_support (RI.rename_open_term pm t0 u) =
      term_logical_support u.
  Proof.
    intros B C pm t0 Tot u; induction u as [x|x|b|c|a IHa b0 IHb]; simpl;
      try reflexivity.
    - destruct (pm b) as [c0|] eqn:E.
      + reflexivity.
      + exfalso. exact (Tot b E).
    - rewrite IHa, IHb. reflexivity.
  Qed.

  Lemma lift_pmap_total : forall B C (pm : B -> option C),
    (forall b, pm b <> None) -> forall b, RI.lift_pmap pm b <> None.
  Proof.
    intros B C pm Tot [b'|]; intro A; cbn in A.
    - destruct (pm b') as [c0|] eqn:E; cbn in A.
      + discriminate A.
      + exact (Tot b' E).
    - discriminate A.
  Qed.

  Lemma binders_pmap_total : forall n B C (pm : B -> option C),
    (forall b, pm b <> None) -> forall b, RI.binders_pmap n pm b <> None.
  Proof.
    intros n; induction n as [|n IH]; intros B C pm Tot b.
    - exact (Tot b).
    - destruct b as [b'|]; intro A; cbn in A.
      + destruct (RI.binders_pmap n pm b') as [c0|] eqn:E; cbn in A.
        * discriminate A.
        * exact (IH B C pm Tot b' E).
      + discriminate A.
  Qed.

  Lemma rename_open_supp :
    (forall B (g : RF.goal B) C (pm : B -> option C) (t0 : runtime_term),
       (forall b, pm b <> None) ->
       goal_supp (RI.rename_open_goal pm t0 g) = goal_supp g) /\
    (forall B (d : RF.clause B) C (pm : B -> option C) (t0 : runtime_term),
       (forall b, pm b <> None) ->
       clause_supp (RI.rename_open_clause pm t0 d) = clause_supp d).
  Proof.
    apply (RF.formula_mutual_ind
      (fun B (g : RF.goal B) =>
         forall C (pm : B -> option C) (t0 : runtime_term),
         (forall b, pm b <> None) ->
         goal_supp (RI.rename_open_goal pm t0 g) = goal_supp g)
      (fun B (d : RF.clause B) =>
         forall C (pm : B -> option C) (t0 : runtime_term),
         (forall b, pm b <> None) ->
         clause_supp (RI.rename_open_clause pm t0 d) = clause_supp d));
      intros; simpl.
    - rewrite (rename_open_term_supp _ _ _ _ H). reflexivity.
    - rewrite (rename_open_term_supp _ _ _ _ H),
        (rename_open_term_supp _ _ _ _ H). reflexivity.
    - reflexivity.
    - reflexivity.
    - rewrite (H _ _ _ H1), (H0 _ _ _ H1). reflexivity.
    - rewrite (H _ _ _ H1), (H0 _ _ _ H1). reflexivity.
    - rewrite (H _ _ _ (lift_pmap_total _ _ _ H0)). reflexivity.
    - rewrite (H _ _ _ (lift_pmap_total _ _ _ H0)). reflexivity.
    - rewrite (H _ _ _ H1), (H0 _ _ _ H1). reflexivity.
    - rewrite (H _ _ _ H3),
        (H0 _ _ _ (binders_pmap_total _ _ _ _ H3)),
        (H1 _ _ _ (binders_pmap_total _ _ _ _ H3)),
        (H2 _ _ _ H3).
      reflexivity.
    - rewrite (rename_open_term_supp _ _ _ _ H). reflexivity.
    - rewrite (H _ _ _ H0), (rename_open_term_supp _ _ _ _ H0). reflexivity.
    - rewrite (H _ _ _ (lift_pmap_total _ _ _ H0)). reflexivity.
    - rewrite (H _ _ _ H1), (H0 _ _ _ H1). reflexivity.
  Qed.

  (** ** Список имён при [closeTerm]

      Замыкаемое имя исчезает: в единственном месте, где [closeTerm] мог
      бы его сохранить ([LVar y] при [y <> x]), имя остаётся, но само [x]
      заменяется связанной переменной, не содержащей логических имён. *)

  Lemma closeTerm_supp_avoid : forall B x sh ms (t : term B),
    ~ In x (term_logical_support (RD.closeTerm x sh ms t)).
  Proof.
    intros B x sh ms t; induction t as [y|y|b|c|a IHa b0 IHb]; simpl.
    - destruct (variable_eq_dec y x) as [E|E].
      + intro I. exact I.
      + intro I. destruct I as [E0|[]]. exact (E E0).
    - intro I. exact I.
    - intro I. exact I.
    - intro I. exact I.
    - intro I. apply in_app_iff in I. destruct I as [I|I].
      + exact (IHa I).
      + exact (IHb I).
  Qed.

  (** ** Списки имён при [closeGen]/[closeCen]

      Главный синтаксический факт моста: замыкаемое имя [x] не входит в
      список логических имён результата закрытия при любых [sh], [ms].
      Взаимная индукция по формулам; случай [GRule] использует
      сохранение списка имён при [rename_open]. *)

  Lemma swap_rep_total : forall n B (b : option (RF.binders n B)),
    (fun b0 => Some (RD.swapRep n b0)) b <> None.
  Proof. intros n B b Abs. discriminate Abs. Qed.

  Lemma close_gen_supp_avoid :
    (forall B (g : RF.goal B),
       forall x sh ms, ~ In x (goal_supp (RD.closeGen x sh ms g))) /\
    (forall B (d : RF.clause B),
       forall x sh ms, ~ In x (clause_supp (RD.closeCen x sh ms d))).
  Proof.
    apply (RF.formula_mutual_ind
      (fun B (g : RF.goal B) =>
         forall x sh ms, ~ In x (goal_supp (RD.closeGen x sh ms g)))
      (fun B (d : RF.clause B) =>
         forall x sh ms, ~ In x (clause_supp (RD.closeCen x sh ms d))));
      intros; simpl.
    - exact (closeTerm_supp_avoid _ x sh ms t).
    - intro I. apply in_app_iff in I. destruct I as [I|I].
      + exact (closeTerm_supp_avoid _ x sh ms t I).
      + exact (closeTerm_supp_avoid _ x sh ms t0 I).
    - intro I. exact I.
    - intro I. exact I.
    - intro I. apply in_app_iff in I. destruct I as [I|I].
      + exact (H _ _ _ I).
      + exact (H0 _ _ _ I).
    - intro I. apply in_app_iff in I. destruct I as [I|I].
      + exact (H _ _ _ I).
      + exact (H0 _ _ _ I).
    - intro I. exact (H _ _ _ I).
    - intro I. exact (H _ _ _ I).
    - intro I. apply in_app_iff in I. destruct I as [I|I].
      + exact (H _ _ _ I).
      + exact (H0 _ _ _ I).
    - rewrite (proj1 rename_open_supp _ _ _ _ _
        (swap_rep_total n B)),
        (proj2 rename_open_supp _ _ _ _ _ (swap_rep_total n B)).
      intro I.
      apply in_app_iff in I. destruct I as [I|I].
      + exact (H _ _ _ I).
      + apply in_app_iff in I. destruct I as [I|I].
        * exact (H0 _ _ _ I).
        * apply in_app_iff in I. destruct I as [I|I].
          -- exact (H1 _ _ _ I).
          -- exact (H2 _ _ _ I).
    - exact (closeTerm_supp_avoid _ x sh ms t).
    - intro I. apply in_app_iff in I. destruct I as [I|I].
      + exact (H _ _ _ I).
      + exact (closeTerm_supp_avoid _ x sh ms t I).
    - intro I. exact (H _ _ _ I).
    - intro I. apply in_app_iff in I. destruct I as [I|I].
      + exact (H _ _ _ I).
      + exact (H0 _ _ _ I).
  Qed.

  (** ** Тождественная подстановка

      [sigma_subst] с тождественной подстановкой — сама формула. *)

  Lemma solution_term_identity : forall B (t : term B),
    Terms.solution_term (B := B) (fun y => LVar y) t = t.
  Proof.
    intros B t; induction t as [x|x|b|c|a IHa b0 IHb]; simpl;
      try reflexivity.
    rewrite IHa, IHb. reflexivity.
  Qed.

  Lemma sigma_subst_identity :
    (forall B (g : RF.goal B),
       RD.sigma_subst_goal (fun y => LVar y) g = g) /\
    (forall B (d : RF.clause B),
       RD.sigma_subst_clause (fun y => LVar y) d = d).
  Proof.
    apply (RF.formula_mutual_ind
      (fun B (g : RF.goal B) =>
         RD.sigma_subst_goal (fun y => LVar y) g = g)
      (fun B (d : RF.clause B) =>
         RD.sigma_subst_clause (fun y => LVar y) d = d));
      intros; simpl; try reflexivity.
    - rewrite solution_term_identity. reflexivity.
    - rewrite solution_term_identity, solution_term_identity. reflexivity.
    - rewrite H, H0. reflexivity.
    - rewrite H, H0. reflexivity.
    - rewrite H. reflexivity.
    - rewrite H. reflexivity.
    - rewrite H, H0. reflexivity.
    - rewrite H, H0, H1, H2. reflexivity.
    - rewrite solution_term_identity. reflexivity.
    - rewrite H, solution_term_identity. reflexivity.
    - rewrite H. reflexivity.
    - rewrite H, H0. reflexivity.
  Qed.

  (** ** Мост для одного закрытия [close_body]

      Если тело [d] истинно в любом будущем мире [v] при любой
      переоценке замыкаемого имени [x] на элемент области [v], то
      [close_body x d] истинен в [w]. Схема: переоценочная инвариантность
      переносит значение [x] на [a]; затем [close_subst_fusion] с
      [det := id], семантика [rename_open] с [open_agree] и тождественная
      подстановка сводят замкнутую формулу к телу. *)

  Lemma sigma_valuation_reassign_id : forall B x (rho : valuation M B)
      a y,
    logical_value M (RulePreparationForwardSound.sigma_valuation M
        (reassign_logical rho x a)
        (fun z => if variable_eq_dec z x then LVar x else LVar z)) y =
    logical_value M (reassign_logical rho x a) y.
  Proof.
    intros B x rho a y. cbn.
    destruct (variable_eq_dec y x) as [E|E].
    - subst y. cbn. destruct (variable_eq_dec x x) as [E2|NE2].
      + reflexivity.
      + exfalso. exact (NE2 eq_refl).
    - cbn. destruct (variable_eq_dec y x) as [E2|NE2].
      + exfalso. exact (E E2).
      + reflexivity.
  Qed.

  Lemma open_agree_id_close : forall B x (rho : valuation M B) a,
    RI.open_agree M (fun o : option B => o) (LVar x)
      (Kripke.extend M a (reassign_logical rho x a))
      (reassign_logical rho x a).
  Proof.
    intros B x rho a. unfold RI.open_agree; simpl. split; [|split].
    - intro y. reflexivity.
    - intro y. reflexivity.
    - intro b0. destruct b0 as [b1|].
      + reflexivity.
      + cbn. destruct (variable_eq_dec x x) as [E|NE].
        * reflexivity.
        * exfalso. exact (NE eq_refl).
  Qed.

  Lemma close_body_subst_fusion : forall B x v (d : RF.clause B),
    RI.rename_open_clause (fun o : option B => o) v (RD.close_body x d) =
    RD.sigma_subst_clause (fun y => if variable_eq_dec y x then v else LVar y)
      d.
  Proof.
    intros B x v d.
    exact (proj2 (RD.close_subst_fusion) B d (@Some B) RD.ms_root
      (fun o : option B => o) (fun b => eq_refl) eq_refl x v).
  Qed.

  Lemma close_body_rule_forces : forall B x (d : RF.clause B) w
      (rho : valuation M B),
    (forall v a, future M w v -> domain M v a ->
       RT.rule_forces_clause M v (reassign_logical rho x a) d) ->
    forall v a, future M w v -> domain M v a ->
      RT.rule_forces_clause M v (Kripke.extend M a rho) (RD.close_body x d).
  Proof.
    intros B x d w rho Hyp v a Fv Da.
    (* Инвариантность: перенос значения логической переменной [x] на [a]. *)
    rewrite (proj2 (rule_forces_supp_agrees) (option B)
      (RD.close_body x d) v (Kripke.extend M a rho)
      (Kripke.extend M a (reassign_logical rho x a)));
      [|intros y I | intro y | intro b].
    - (* семантика [rename_open] с [det := id] и [t := LVar x] *)
      rewrite <- (proj2 (RI.rename_open_semantics M) (option B)
        (RD.close_body x d) B (fun o : option B => o) (LVar x) _ _
        (open_agree_id_close B x rho a) v).
      rewrite (close_body_subst_fusion B x (LVar x) d).
      rewrite (proj2 (RulePreparationForwardSound.sigma_subst_rule_forces M) B d
        (fun y => if variable_eq_dec y x then LVar x else LVar y) v
        (reassign_logical rho x a)).
      rewrite (proj2 (rule_forces_supp_agrees) B d v
        (RulePreparationForwardSound.sigma_valuation M (reassign_logical rho x a)
          (fun y => if variable_eq_dec y x then LVar x else LVar y))
        (reassign_logical rho x a));
        [|intros y I; exact (sigma_valuation_reassign_id B x rho a y)
        | intro y; reflexivity | intro b; reflexivity].
      exact (Hyp v a Fv Da).
    - cbn. destruct (variable_eq_dec y x) as [E|E].
      + subst y. exfalso.
        exact (proj2 (close_gen_supp_avoid) B d x (@Some B) RD.ms_root I).
      + reflexivity.
    - reflexivity.
    - destruct b as [b0|]; reflexivity.
  Qed.

  (** ** Мост для [close_many]

      Индукция по списку замыкаемых имён. Гипотеза универсальна по
      базовой оценке: на шаге свёртки тело уже есть [close_many qs d] при
      переоценённой базе. *)

  (** Коммутация переоценки внешнего имени с шагом свёртки: при
      [x ∉ qs] переоценка базы на [x] и последующая свёртка [qs]
      совпадают поточечно со свёрткой списка [x :: qs] с согласованным
      семейством значений. Без непересечения неверно. *)

  Lemma reassign_many_eigen : forall B (rho : valuation M B)
      (assign : variable -> individual M) (qs : list variable) y,
    eigen_value M (reassign_many rho assign qs) y = eigen_value M rho y.
  Proof.
    intros B rho assign qs; induction qs as [|q qs IH]; intro y.
    - reflexivity.
    - simpl. exact (IH y).
  Qed.

  Lemma reassign_many_bound : forall B (rho : valuation M B)
      (assign : variable -> individual M) (qs : list variable) b,
    bound_value M (reassign_many rho assign qs) b = bound_value M rho b.
  Proof.
    intros B rho assign qs; induction qs as [|q qs IH]; intro b.
    - reflexivity.
    - simpl. exact (IH b).
  Qed.

  Lemma reassign_many_base_reassign : forall B (x : variable) a
      (qs : list variable) (rho : valuation M B)
      (assign : variable -> individual M),
    (forall y, y <> x ->
       logical_value M rho y = logical_value M (reassign_logical rho x a) y) ->
    forall y, y <> x ->
      logical_value M (reassign_many rho assign qs) y =
      logical_value M (reassign_many (reassign_logical rho x a) assign qs) y.
  Proof.
    intros B x a qs. induction qs as [|q qs IH]; intros rho assign Ag y Ny.
    - exact (Ag y Ny).
    - simpl. destruct (variable_eq_dec y q) as [E|E].
      + subst y. reflexivity.
      + exact (IH rho assign Ag y Ny).
  Qed.

  Lemma reassign_many_commute : forall B (x : variable) (qs : list variable)
      (rho : valuation M B) (assign : variable -> individual M) a,
    ~ In x qs ->
    forall y,
      logical_value M (reassign_many (reassign_logical rho x a) assign qs) y =
      logical_value M (reassign_many rho
        (fun y0 => if variable_eq_dec y0 x then a else assign y0) (x :: qs)) y.
  Proof.
    intros B x qs. induction qs as [|q qs IH]; intros rho assign a Nd y.
    - simpl. destruct (variable_eq_dec y x) as [E|E].
      + subst y. destruct (variable_eq_dec x x) as [E2|NE2].
        * reflexivity.
        * exfalso. exact (NE2 eq_refl).
      + reflexivity.
    - simpl.
      assert (Nd' : x <> q /\ ~ In x qs) by
        (split; intro C; apply Nd; [left; exact (eq_sym C) | right; exact C]).
      destruct Nd' as [NdQ Nd0].
      destruct (variable_eq_dec y q) as [Eq|NEq].
      + subst y. destruct (variable_eq_dec q x) as [Ex|NEx].
        * subst q. exfalso. exact (NdQ eq_refl).
        * destruct (variable_eq_dec q q) as [Eqq|NEqq].
          -- reflexivity.
          -- exfalso. exact (NEqq eq_refl).
      + destruct (variable_eq_dec y x) as [Ex|NEx0].
        * subst y. pose proof (IH rho assign a Nd0 x) as IHx. cbn in IHx.
          destruct (variable_eq_dec x x) as [Exx|NExx].
          -- exact IHx.
          -- exfalso. exact (NExx eq_refl).
        * pose proof (IH rho assign a Nd0 y) as IHy. cbn in IHy.
          destruct (variable_eq_dec y x) as [Ex|NEx].
          -- exfalso. exact (NEx0 Ex).
          -- exact IHy.
  Qed.

  (** ** Мост для [close_many]

      Индукция по списку замыкаемых имён; [NoDup] необходим для
      разложения переоценок. Гипотеза универсальна по базовой оценке и по
      будущим мирам. *)

  Lemma close_many_rule_forces : forall B (qs : list variable)
      (d : RF.clause B) w (rho : valuation M B),
    NoDup qs ->
    (forall x, In x qs -> ~ In x (clause_supp d)) ->
    (forall (rho' : valuation M B) v assign,
       future M w v ->
       (forall x, In x qs -> domain M v (assign x)) ->
       RT.rule_forces_clause M v (reassign_many rho' assign qs) d) ->
    RT.rule_forces_clause M w rho (RD.close_many qs d).
  Proof.
    intros B qs d. induction qs as [|x qs IH]; intros w rho Nd FreshD Hyp.
    - simpl.
      exact (proj2 (proj2 (rule_forces_supp_agrees) B d w rho rho
          (fun y I => eq_refl) (fun y => eq_refl) (fun b => eq_refl))
        (Hyp rho w (fun y => logical_value M rho y) (future_refl M w)
          (fun y I => False_rect _ (I)))).
    - inversion Nd as [|x0 qs0 Nx Nd0 Eq]; subst qs0 x0.
      assert (FreshD0 : forall x0, In x0 qs -> ~ In x0 (clause_supp d))
        by (intros x0 I; exact (FreshD x0 (or_intror I))).
      simpl.
      apply (close_body_rule_forces B x (RD.close_many qs d) w rho).
      intros v a Fv Da.
      apply (IH v (reassign_logical rho x a) Nd0 FreshD0).
      intros rho2 v2 assign2 Fv2 D2.
      rewrite (proj2 (rule_forces_supp_agrees) B d v2
        (reassign_many rho2 assign2 qs)
        (reassign_many (reassign_logical rho2 x a) assign2 qs));
        [|intros y I'; destruct (variable_eq_dec y x) as [E|E]
        | intro y; rewrite !reassign_many_eigen; reflexivity
        | intro b; rewrite !reassign_many_bound; reflexivity].
      * rewrite (proj2 (rule_forces_supp_agrees) B d v2
          (reassign_many (reassign_logical rho2 x a) assign2 qs)
          (reassign_many rho2
            (fun y0 => if variable_eq_dec y0 x then a else assign2 y0)
            (x :: qs)));
          [|intros y I'; exact (reassign_many_commute B x qs rho2 assign2 a Nx y)
          | intro y; rewrite !reassign_many_eigen; reflexivity
          | intro b; rewrite !reassign_many_bound; reflexivity].
        exact (Hyp rho2 v2
          (fun y0 => if variable_eq_dec y0 x then a else assign2 y0)
          (future_trans M w v v2 Fv Fv2)
          (fun y0 I' =>
            match in_inv I' with
            | or_introl E =>
                eq_ind x
                  (fun z => domain M v2
                    (if variable_eq_dec z x then a else assign2 z))
                  (match variable_eq_dec x x as s0
                     return (domain M v2
                       (match s0 with
                        | left _ => a
                        | right _ => assign2 x
                        end))
                   with
                   | left _ => domain_future M v v2 a Fv2 Da
                   | right NE0 => False_rect _ (NE0 eq_refl)
                   end)
                  y0 E
            | or_intror I0 =>
                match variable_eq_dec y0 x as s1
                  return (domain M v2
                    (match s1 with
                     | left _ => a
                     | right _ => assign2 y0
                     end))
                with
                | left E0 =>
                    False_rect _ (Nx (match E0 in _ = z return In z qs with
                                      | eq_refl => I0
                                      end))
                | right _ => D2 y0 I0
                end
            end)).
      * subst y. exfalso. exact (FreshD x (or_introl eq_refl) I').
      * exact (reassign_many_base_reassign B x a qs rho2 assign2
          (fun y0 NE =>
             match variable_eq_dec y0 x as s0
               return (logical_value M rho2 y0 =
                       match s0 with
                       | left _ => a
                       | right _ => logical_value M rho2 y0
                       end)
             with
             | left E0 => False_rect _ (NE E0)
             | right _ => eq_refl
             end) y E).
  Qed.

End CloseSemantics.

(** ** Чистый уровень: корректный мост [∀]-замыкания

    Форма для переведённых формул: при том же условии свежести тела
    относительно замыкаемых имён ([forall x, In x qs -> ~ In x (clause_supp d)])
    и квантификации гипотезы по будущим мирам и элементам областей истинность
    [close_many qs d] следует из истинности тела при всех переоценках. Это
    достаточный семантический мост с более сильными предпосылками, чем у
    ложного [close_many_bridge]. Гипотеза требует истинности тела при всех
    указанных базовых оценках и переоценках в будущих мирах; в частности,
    из неё следует истинность тела в исходном мире при [rho]. Заключение
    моста утверждает истинность закрытой формулы. *)

Theorem close_many_bridge_pure : forall (M : kripke_model) B
    (qs : list variable) (d : RF.clause B) w (rho : valuation M B),
  NoDup qs ->
  (forall x, In x qs -> ~ In x (clause_supp d)) ->
  (forall (rho' : valuation M B) v assign,
     future M w v ->
     (forall x, In x qs -> domain M v (assign x)) ->
     forces_clause M v (reassign_many M rho' assign qs)
       (RT.translate_clause d)) ->
  forces_clause M w rho (RT.translate_clause (RD.close_many qs d)).
Proof.
  intros M B qs d w rho Nd FreshD Hyp.
  exact (proj2 (proj2 (RT.translate_semantics M) B (RD.close_many qs d) w rho)
    (close_many_rule_forces M B qs d w rho Nd FreshD
      (fun rho' v assign Fv Doms =>
        proj1 (proj2 (RT.translate_semantics M) B d v
          (reassign_many M rho' assign qs))
          (Hyp rho' v assign Fv Doms)))).
Qed.

(** ** Отчёт об основаниях

    Доказано полностью ([Qed]), без аксиом, функциональной
    экстенсиональности, [Eqdep] и равенства доказательств; доказанная
    [RulePreparationDerive.close_body_open] не используется (вместо неё — доказанный
    [RulePreparationDerive.close_subst_fusion] с [det := id] и семантика
    [rename_open]). Истинность закрытой программной формулы следует из
    предъявленной гипотезы об истинности тела: мост редукционный, гипотеза квантифицируется по всем
    будущим мирам и элементам их областей; корректность области переоценок
    ([domain_future]) используется явно. Общая soundness не заявляется. *)
