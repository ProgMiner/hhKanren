Require Import Terms Rule.RuleClosing Rule.RuleInstantiation.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.

(** * Открытие после закрытия *)

(** ** Закон композиции закрытия и открытия

    Открытие закрытия есть [rename_open] с детектором [det], а закрытие
    — обход с носителями (сдвиг [sh], маркер [ms]). При инвариантах
    [det (sh b) = Some b] (сдвиг отменяется детектором) и [det (ms O) =
    None] (маркер детектируется) открытие закрытия в точности
    подставляет значение вместо связанной переменной. Подъёмы носителей
    сохраняют инварианты, поэтому индукция идёт по формуле с
    произвольными носителями — без переносов типов. *)

(** Подъём инварианта сдвига через квантор: [lift_pmap det] отменяет
    [shLift sh]. *)
Lemma shLift_pmap : forall B (det : option B -> option B)
    (sh : B -> option B),
  (forall b, det (sh b) = Some b) ->
  forall ob, RI.lift_pmap det (shLift sh ob) = Some ob.
Proof.
  intros B det sh H [b|]; simpl.
  - rewrite (H b). reflexivity.
  - reflexivity.
Qed.

(** Подъём инварианта маркера через квантор. *)
Lemma ms_lift_pmap : forall B (det : option B -> option B)
    (ms : mstream B),
  det (ms O) = None ->
  RI.lift_pmap det (ms_lift ms O) = None.
Proof.
  intros B det ms H. unfold ms_lift. simpl. rewrite H. reflexivity.
Qed.

(** Сдвиг под телескопом после реассоциации [swapRep] отменяется
    [binders_pmap n det]: телескопные связанные имена сохраняются,
    свободное ядро возвращается. *)
Lemma shTele_swapRep_pmap : forall n B (det : option B -> option B)
    (sh : B -> option B),
  (forall c, det (sh c) = Some c) ->
  forall b : RF.binders n B,
    RI.binders_pmap n det (swapRep n (shTele n sh b)) = Some b.
Proof.
  induction n as [|n IHn]; intros B det sh H b; simpl.
  - apply H.
  - destruct b as [b'|]; simpl.
    + rewrite IHn; auto.
    + reflexivity.
Qed.

(** Маркер у ядра телескопа после реассоциации детектируется
    [binders_pmap n det]: ядро [ms O] даёт [None], распространяясь
    наружу. *)
Lemma teleOpt_swapRep_pmap : forall n B (det : option B -> option B)
    (x : option B),
  det x = None ->
  RI.binders_pmap n det (swapRep n (teleOpt n x)) = None.
Proof.
  induction n as [|n IHn]; intros B det x H; simpl.
  - exact H.
  - rewrite IHn; auto.
Qed.

(** ** Открытие единичного закрытия

    Ключевая алгебраическая зависимость фазы derive: открытие тела
    единичного закрытия восстанавливает замену [x ↦ v] на исходной
    программной формуле. Фузия доказывается индукцией по формуле с произвольными
    носителями закрытия (сдвиг [sh], маркер [ms]) и детектором
    открытия [det : option X -> option X] при инвариантах
    [det (sh b) = Some b] (сдвиг отменяется) и [det (ms O) = None]
    (маркер детектируется). Под кванторами носители поднимаются
    ([shLift], [ms_lift], [lift_pmap det]), инварианты сохраняются;
    под телескопом [GRule] композиция [rename_open] через
    [rename_open_comp] сводит открытие к детектору на внутреннем
    типе, а [swapRep]/[shTele]/[ms_tele] переставляют слои option. *)

(** Термовая фузия: открытие закрытого терма подставляет [v] вместо
    [LVar x] и сохраняет прочие листья. *)
Lemma closeTerm_subst : forall B (sh : B -> option B) (ms : mstream B)
    (det : option B -> option B),
  (forall b, det (sh b) = Some b) ->
  det (ms O) = None ->
  forall (x : variable) (v : runtime_term) (t : term B),
    RI.rename_open_term det v (closeTerm x sh ms t) =
    Terms.solution_term (fun y => if variable_eq_dec y x then v else LVar y) t.
Proof.
  intros B sh ms det Hsh Hms x v t.
  induction t as [y|y|b|c|a IHa b0 IHb]; simpl; auto.
  - destruct (variable_eq_dec y x) as [->|N]; simpl.
    + rewrite Hms. reflexivity.
    + reflexivity.
  - rewrite Hsh. reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** Маркер [ms_tele n ms O] при открытии детектируется: после
    реассоциации [swapRep] образ [binders_pmap n det] даёт [None]. *)
Lemma ms_tele_marker : forall n B (det : option B -> option B)
    (ms : mstream B),
  det (ms O) = None ->
  RI.binders_pmap n det (swapRep n (ms_tele n ms O)) = None.
Proof.
  intros n B det ms H. unfold ms_tele.
  change (iterTele O (teleOpt n (ms O))) with (teleOpt n (ms O)).
  apply teleOpt_swapRep_pmap. exact H.
Qed.

(** Фузия для целей и программных формул: открытие закрытия совпадает
    с подстановкой при указанных условиях на сдвиг и маркер. *)
Theorem close_subst_fusion :
  (forall B (g : RF.goal B), forall (sh : B -> option B)
      (ms : mstream B) (det : option B -> option B),
    (forall b, det (sh b) = Some b) ->
    det (ms O) = None ->
    forall x v,
      RI.rename_open_goal det v (closeGen x sh ms g) =
      sigma_subst_goal (fun y => if variable_eq_dec y x then v else LVar y) g) /\
  (forall B (d : RF.clause B), forall (sh : B -> option B)
      (ms : mstream B) (det : option B -> option B),
    (forall b, det (sh b) = Some b) ->
    det (ms O) = None ->
    forall x v,
      RI.rename_open_clause det v (closeCen x sh ms d) =
      sigma_subst_clause (fun y => if variable_eq_dec y x then v else LVar y) d).
Proof.
  apply RF.formula_mutual_ind.
  - intros B p u sh ms det Hsh Hms x v; simpl.
    rewrite closeTerm_subst; auto.
  - intros B a b sh ms det Hsh Hms x v; simpl.
    rewrite !closeTerm_subst; auto.
  - intros B sh ms det Hsh Hms x v. reflexivity.
  - intros B sh ms det Hsh Hms x v. reflexivity.
  - intros B a Ha b Hb sh ms det Hsh Hms x v; simpl.
    rewrite (Ha sh ms det), (Hb sh ms det); auto.
  - intros B a Ha b Hb sh ms det Hsh Hms x v; simpl.
    rewrite (Ha sh ms det), (Hb sh ms det); auto.
  - intros B a Ha sh ms det Hsh Hms x v; simpl.
    rewrite (Ha (shLift sh) (ms_lift ms) (RI.lift_pmap det));
      auto using shLift_pmap, ms_lift_pmap.
  - intros B a Ha sh ms det Hsh Hms x v; simpl.
    rewrite (Ha (shLift sh) (ms_lift ms) (RI.lift_pmap det));
      auto using shLift_pmap, ms_lift_pmap.
  - intros B d Hd a Ha sh ms det Hsh Hms x v; simpl.
    rewrite (Hd sh ms det), (Ha sh ms det); auto.
  - intros B q Hq n a Ha d Hd k0 Hk0 sh ms det Hsh Hms x v; simpl.
    rewrite (Hq sh ms det), (Hk0 sh ms det); auto.
    assert (E1 : forall (A' : RF.goal (option (RF.binders n B))),
      RI.rename_open_goal (fun b => Some (swapRep n b)) (Cst 0) A' =
      RI.rename_open_goal (fun b => Some (swapRep n b)) v A').
    { intros A'. apply (proj1 rename_open_default_irrel).
      intros b Hb. discriminate. }
    assert (E2 : forall (D' : RF.clause (option (RF.binders n B))),
      RI.rename_open_clause (fun b => Some (swapRep n b)) (Cst 0) D' =
      RI.rename_open_clause (fun b => Some (swapRep n b)) v D').
    { intros D'. apply (proj2 rename_open_default_irrel).
      intros b Hb. discriminate. }
    rewrite E1, E2, (proj1 rename_open_comp), (proj2 rename_open_comp).
    rewrite (Ha (shTele n sh) (ms_tele n ms)
      (fun b => RI.binders_pmap n det (swapRep n b))),
      (Hd (shTele n sh) (ms_tele n ms)
        (fun b => RI.binders_pmap n det (swapRep n b))); auto.
    + intros b; simpl. apply shTele_swapRep_pmap. exact Hsh.
    + apply ms_tele_marker. exact Hms.
    + intros b; simpl. apply shTele_swapRep_pmap. exact Hsh.
    + apply ms_tele_marker. exact Hms.
  - intros B p u sh ms det Hsh Hms x v; simpl.
    rewrite closeTerm_subst; auto.
  - intros B g Hg p u sh ms det Hsh Hms x v; simpl.
    rewrite (Hg sh ms det); auto.
    rewrite closeTerm_subst; auto.
  - intros B d Hd sh ms det Hsh Hms x v; simpl.
    rewrite (Hd (shLift sh) (ms_lift ms) (RI.lift_pmap det));
      auto using shLift_pmap, ms_lift_pmap.
  - intros B d Hd e He sh ms det Hsh Hms x v; simpl.
    rewrite (Hd sh ms det), (He sh ms det); auto.
Qed.


(** Открытие тела закрытия равно подстановке вместо логической переменной.
    Это корневой случай фузии с тождественным детектором и маркером [None]. *)
Lemma close_body_open : forall B (x : variable) (v : runtime_term)
    (d : RF.clause B),
  RI.open_clause v (close_body x d) =
  sigma_subst_clause (fun y => if variable_eq_dec y x then v else LVar y) d.
Proof.
  intros B x v d.
  exact (proj2 close_subst_fusion B d (@Some B) ms_root
    (fun b : option B => b) (fun b => eq_refl) (eq_refl : (fun b : option B => b) (@None B) = None)
    x v).
Qed.

(** Это равенство позволяет работать с выбранным свидетелем квантора как
    с подстановкой в исходное тело производной формулы. *)
