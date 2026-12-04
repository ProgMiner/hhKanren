From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Unification.Unification
  Pure.PureFormulas Rule.RuleFormulas Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.
Module M := Matching.Matching.
Module FI := RuleMatchingSyntaxFullInvariant.

(** * Вспомогательные результаты о свежести формулы и инварианта трассы

    Чтобы перенести свежесть через [rule], проверяем этапы, на которых
    появляются новые термы: открытие, сопоставление и построение
    производной. Нужны следующие свойства:

    - свежесть решения [Terms.solution_term] (подстановка образов [σX]);
    - сохранение синтаксической свежести [goal_fresh]/[clause_fresh]
      подстановкой [RulePreparationDerive.sigma_subst] (включая вложенные [GRule]),
      нормализацией [RulePreparation.norm_goal]/[norm_clause], открытием
      телескопов [RuleInstantiation.open_telescope] и свёрткой
      [RulePreparationDerive.close_many] (включая [closeGen]/[closeCen] и внутренний
      [rename_open] при вложенных [GRule]);
    - свежесть хранилища образов полного сопоставителя при подготовке:
      [prepare_match_store_absent] использует инвариант
      [RuleMatchingSyntaxFullInvariant.match_closed_goal_good] для закрытого
      нормализованного запроса и пустого начального хранилища;
      леммы для [match_tree] рассматривают частный древовидный фрагмент;
    - монотонность [next_id] вдоль [lower] и [unify], не требующая
      гипотез о свежести;
    - итоговое доказательство [derived_clause_fresh] через
      [RulePreparationDerive.derive_structure].

    Списки встречающихся логических имён не содержат связанных переменных
    [BVar]. Новые переменные [LVar] сопоставления не следует смешивать с
    eigen-переменными [EVar].

    Ничего из этого не использует [RulePreparationDerive.close_body_open],
    функциональное расширение, Eqdep или равенство доказательств.
    Лемма [RulePreparationDerive.close_body_open] доказана. *)

(** ** Свежесть [solution_term]

    Если подстановка [ρ] даёт чистые образы на всех именах вне [vs], то и
    решение [solution_term ρ t] чисто: [LVar x] переходит в [ρ x] (чистый
    по гипотезе, поскольку [x ∉ vs] из свежести [t]), связанные переменные
    [BVar] не входят в список логических имён. *)

Lemma solution_term_fresh : forall vs B (rho : variable -> runtime_term)
    (t : term B),
  (forall x, ~ In x vs -> rt_absent vs (rho x)) ->
  term_fresh vs t ->
  term_fresh vs (Terms.solution_term rho t).
Proof.
  intros vs B rho t; induction t as [y|y|b|c|a IHa b IHb];
    intros Hr Ft; unfold term_fresh in *; intros v I K.
  - (* LVar *)
    cbn in K. rewrite lift_runtime_logical_support in K.
    apply (Terms.runtime_support_occurs (rho y) v) in K.
    exact (Hr y (fun Iy => Ft y Iy (or_introl eq_refl)) v I K).
  - (* [EVar] не добавляет имён в список логических переменных *)
    cbn in K. exact K.
  - (* [BVar] не добавляет имён в список логических переменных *)
    cbn in K. exact K.
  - (* [Cst] не добавляет имён в список логических переменных *)
    cbn in K. exact K.
  - (* [Con]: списки встречающихся логических имён объединяются *)
    cbn in K. apply in_app_iff in K.
    destruct (term_fresh_con vs B a b Ft) as [Fa Fb].
    destruct K as [K|K].
    + exact (IHa Hr Fa v I K).
    + exact (IHb Hr Fb v I K).
Qed.

(** ** Свежесть [rename_open_term] и [closeTerm]

    Переименование связанных переменных не меняет логических имён: [LVar]
    сохраняется, [BVar] либо переименовывается, либо заменяется данным
    чистым runtime-термом. Значит, [rename_open_term] сохраняет свежесть. *)

Lemma rename_open_term_fresh : forall vs B C (pm : B -> option C)
    (t0 : runtime_term) (u : term B),
  rt_absent vs t0 ->
  term_fresh vs u ->
  term_fresh vs (RI.rename_open_term pm t0 u).
Proof.
  intros vs B C pm t0 u; induction u as [x|x|b|c|a IHa b IHb];
    intros Ht Ft; unfold term_fresh in *; intros v I K.
  - (* LVar сохраняется *)
    exact (Ft v I K).
  - (* EVar *)
    cbn in K. exact K.
  - (* BVar: переименование или чистая замена *)
    cbn in K. destruct (pm b) as [c0|]; cbn in K.
    + exact K.
    + rewrite lift_runtime_logical_support in K.
      exact (proj1 (rt_absent_term_fresh vs t0) Ht v I K).
  - (* Cst *)
    cbn in K. exact K.
  - (* Con *)
    cbn in K. apply in_app_iff in K.
    destruct (term_fresh_con vs B a b Ft) as [Ta Tb].
    destruct K as [K|K].
    + exact (IHa Ht Ta v I K).
    + exact (IHb Ht Tb v I K).
Qed.

(** [closeTerm] заменяет вхождения закрываемого имени на связанную
    переменную [BVar] (не входящую в список логических имён), прочие имена
    сохраняются, значит свежесть сохраняется безусловно. *)

Lemma closeTerm_fresh : forall B (t : term B) vs x
    (sh : B -> option B) (ms : RuleClosing.mstream B),
  term_fresh vs t ->
  term_fresh vs (RD.closeTerm x sh ms t).
Proof.
  intros B t; induction t as [y|y|b|c|a IHa b IHb]; intros vs x sh ms F;
    unfold term_fresh in *; intros v I K.
  - cbn in K. destruct (variable_eq_dec y x) as [E2|E2]; cbn in K.
    + exact K.
    + destruct K as [E0|[]]. subst v. exact (F y I (or_introl eq_refl)).
  - cbn in K. exact K.
  - cbn in K. exact K.
  - cbn in K. exact K.
  - cbn in K. apply in_app_iff in K.
    destruct (term_fresh_con vs B a b F) as [Fa Fb].
    destruct K as [K|K].
    + exact (IHa vs x sh ms Fa v I K).
    + exact (IHb vs x sh ms Fb v I K).
Qed.

(** ** Сохранение свежести подстановкой [sigma_subst]

    Взаимная индукция по структуре формул: подстановка [σX] образов
    сопоставления сохраняет [goal_fresh]/[clause_fresh], если на каждом
    имени вне [vs] она даёт чистый образ. Случай [GRule] рекурсирует по
    всем четырём компонентам, поэтому вложенные правила сохраняют свежесть
    автоматически. *)

Lemma sigma_subst_fresh : forall vs,
  (forall B (g : RF.goal B) (sigma : variable -> runtime_term),
     (forall x, ~ In x vs -> rt_absent vs (sigma x)) ->
     goal_fresh vs g ->
     goal_fresh vs (RD.sigma_subst_goal sigma g)) /\
  (forall B (d : RF.clause B) (sigma : variable -> runtime_term),
     (forall x, ~ In x vs -> rt_absent vs (sigma x)) ->
     clause_fresh vs d ->
     clause_fresh vs (RD.sigma_subst_clause sigma d)).
Proof.
  intros vs.
  apply (RF.formula_mutual_ind
    (fun B (g : RF.goal B) =>
       forall sigma, (forall x, ~ In x vs -> rt_absent vs (sigma x)) ->
       goal_fresh vs g ->
       goal_fresh vs (RD.sigma_subst_goal sigma g))
    (fun B (d : RF.clause B) =>
       forall sigma, (forall x, ~ In x vs -> rt_absent vs (sigma x)) ->
       clause_fresh vs d ->
       clause_fresh vs (RD.sigma_subst_clause sigma d))).
  - intros B n t sigma Hs F. simpl. apply solution_term_fresh;
      assumption.
  - intros B a b sigma Hs F. simpl. destruct F as [Fa Fb]. split;
      apply solution_term_fresh; assumption.
  - intros B sigma Hs F. exact I.
  - intros B sigma Hs F. exact I.
  - intros B a IHa b IHb sigma Hs F. simpl. destruct F as [Fa Fb].
    split; [apply IHa | apply IHb]; assumption.
  - intros B a IHa b IHb sigma Hs F. simpl. destruct F as [Fa Fb].
    split; [apply IHa | apply IHb]; assumption.
  - intros B a IHa sigma Hs F. simpl. apply IHa; assumption.
  - intros B a IHa sigma Hs F. simpl. apply IHa; assumption.
  - intros B d IHd a IHa sigma Hs F. simpl. destruct F as [Fd Fa].
    split; [apply IHd | apply IHa]; assumption.
  - intros B q IHq n a IHa d IHd k IHk sigma Hs F.
    simpl. destruct F as [Q [A [D K]]].
    repeat split; [apply IHq | apply IHa | apply IHd | apply IHk];
      assumption.
  - intros B n t sigma Hs F. simpl. apply solution_term_fresh;
      assumption.
  - intros B g IHg n t sigma Hs F. simpl. destruct F as [Fg Ft].
    split; [apply IHg | apply solution_term_fresh]; assumption.
  - intros B d IHd sigma Hs F. simpl. apply IHd; assumption.
  - intros B d IHd e IHe sigma Hs F. simpl. destruct F as [Fd Fe].
    split; [apply IHd | apply IHe]; assumption.
Qed.

(** ** Сохранение свежести нормализацией

    [RulePreparation.norm_goal]/[norm_clause] нормализуют каждый терм листа
    через [RulePreparation.norm_term]; по
    [RuleSearchFreshness.norm_term_absent] нормализация терма сохраняет
    отсутствие [vs], если их нет в хранилище. Взаимная индукция повторяет
    структуру нормализации, включая вложенные [GRule]. *)

Lemma norm_fresh : forall vs s (S : store_normalizes s),
  store_absent vs s ->
  (forall B (g : RF.goal B),
     goal_fresh vs g -> goal_fresh vs (RP.norm_goal s S g)) /\
  (forall B (d : RF.clause B),
     clause_fresh vs d -> clause_fresh vs (RP.norm_clause s S d)).
Proof.
  intros vs s S A.
  apply (RF.formula_mutual_ind
    (fun B (g : RF.goal B) =>
       goal_fresh vs g -> goal_fresh vs (RP.norm_goal s S g))
    (fun B (d : RF.clause B) =>
       clause_fresh vs d -> clause_fresh vs (RP.norm_clause s S d))).
  - intros B n t F. simpl. apply (norm_term_absent s S _ _ _ F A).
  - intros B a b F. simpl. destruct F as [Fa Fb]. split.
    + apply (norm_term_absent s S _ _ _ Fa A).
    + apply (norm_term_absent s S _ _ _ Fb A).
  - intros B F. exact I.
  - intros B F. exact I.
  - intros B a IHa b IHb F. simpl. destruct F as [Fa Fb].
    split; [apply IHa | apply IHb]; assumption.
  - intros B a IHa b IHb F. simpl. destruct F as [Fa Fb].
    split; [apply IHa | apply IHb]; assumption.
  - intros B a IHa F. simpl. apply IHa; assumption.
  - intros B a IHa F. simpl. apply IHa; assumption.
  - intros B d IHd a IHa F. simpl. destruct F as [Fd Fa].
    split; [apply IHd | apply IHa]; assumption.
  - intros B q IHq n a IHa d IHd k IHk F.
    simpl. destruct F as [Q [A' [D K]]].
    repeat split; [apply IHq | apply IHa | apply IHd | apply IHk];
      assumption.
  - intros B n t F. simpl. apply (norm_term_absent s S _ _ _ F A).
  - intros B g IHg n t F. simpl. destruct F as [Fg Ft].
    split; [apply IHg; exact Fg | apply (norm_term_absent s S _ _ _ Ft A)].
  - intros B d IHd F. simpl. apply IHd; assumption.
  - intros B d IHd e IHe F. simpl. destruct F as [Fd Fe].
    split; [apply IHd | apply IHe]; assumption.
Qed.

(** ** Сохранение свежести [rename_open] и открытием телескопов

    [rename_open_goal]/[rename_open_clause] меняют только связанные
    переменные, поэтому при чистом runtime-терме замены свежесть наследуется. *)

Lemma rename_open_fresh : forall vs (t0 : runtime_term),
  rt_absent vs t0 ->
  (forall B (g : RF.goal B) C (pm : B -> option C),
     goal_fresh vs g ->
     goal_fresh vs (RI.rename_open_goal pm t0 g)) /\
  (forall B (d : RF.clause B) C (pm : B -> option C),
     clause_fresh vs d ->
     clause_fresh vs (RI.rename_open_clause pm t0 d)).
Proof.
  intros vs t0 Ht0.
  apply (RF.formula_mutual_ind
    (fun B (g : RF.goal B) =>
       forall C (pm : B -> option C), goal_fresh vs g ->
       goal_fresh vs (RI.rename_open_goal pm t0 g))
    (fun B (d : RF.clause B) =>
       forall C (pm : B -> option C), clause_fresh vs d ->
       clause_fresh vs (RI.rename_open_clause pm t0 d))).
  - intros B n t C pm F. simpl. apply rename_open_term_fresh; assumption.
  - intros B a b C pm F. simpl. destruct F as [Fa Fb]. split;
      apply rename_open_term_fresh; assumption.
  - intros B C pm F. exact I.
  - intros B C pm F. exact I.
  - intros B a IHa b IHb C pm F. simpl. destruct F as [Fa Fb].
    split; [apply IHa | apply IHb]; assumption.
  - intros B a IHa b IHb C pm F. simpl. destruct F as [Fa Fb].
    split; [apply IHa | apply IHb]; assumption.
  - intros B a IHa C pm F. simpl. apply IHa; assumption.
  - intros B a IHa C pm F. simpl. apply IHa; assumption.
  - intros B d IHd a IHa C pm F. simpl. destruct F as [Fd Fa].
    split; [apply IHd | apply IHa]; assumption.
  - intros B q IHq n a IHa d IHd k IHk C pm F.
    simpl. destruct F as [Q [A [D K]]].
    repeat split; [apply IHq | apply IHa | apply IHd | apply IHk];
      assumption.
  - intros B n t C pm F. simpl. apply rename_open_term_fresh; assumption.
  - intros B g IHg n t C pm F. simpl. destruct F as [Fg Ft].
    split; [apply IHg | apply rename_open_term_fresh]; assumption.
  - intros B d IHd C pm F. simpl. apply IHd; assumption.
  - intros B d IHd e IHe C pm F. simpl. destruct F as [Fd Fe].
    split; [apply IHd | apply IHe]; assumption.
Qed.

(** [open_goal]/[open_clause] — частные случаи [rename_open] с
    тождественным отображением связанных переменных. *)

Lemma open_goal_fresh : forall B (t0 : runtime_term)
    (g : RF.goal (option B)) vs,
  rt_absent vs t0 ->
  goal_fresh vs g ->
  goal_fresh vs (RI.open_goal t0 g).
Proof.
  intros B t0 g vs Ht Fg.
  exact (proj1 (rename_open_fresh vs t0 Ht) (option B) g B
    (fun x : option B => x) Fg).
Qed.

(** Открытие свежей программной формулы свежим runtime-термом сохраняет
    её свежесть относительно списка имён [vs]. *)
Lemma open_clause_fresh : forall B (t0 : runtime_term)
    (d : RF.clause (option B)) vs,
  rt_absent vs t0 ->
  clause_fresh vs d ->
  clause_fresh vs (RI.open_clause t0 d).
Proof.
  intros B t0 d vs Ht Fd.
  exact (proj2 (rename_open_fresh vs t0 Ht) (option B) d B
    (fun x : option B => x) Fd).
Qed.

(** Итерация открытия по телескопу сохраняет свежесть: каждый шаг заменяет
    очередную связанную переменную либо головой списка (чистой по гипотезе),
    либо runtime-термом по умолчанию (чистым по гипотезе). *)

Lemma open_telescope_goal_fresh : forall B (dflt : runtime_term)
    (ts : list runtime_term) (n : nat) (g : RF.goal (RF.binders n B)) vs,
  rt_absent vs dflt ->
  Forall (rt_absent vs) ts ->
  goal_fresh vs g ->
  goal_fresh vs (RI.open_telescope_goal dflt ts n g).
Proof.
  intros B dflt ts n g vs Hd.
  revert ts g.
  induction n as [|n IH]; intros ts g Hts Fg.
  - simpl. exact Fg.
  - simpl.
    destruct ts as [|t0 ts'] eqn:E.
    + apply IH.
      * constructor.
      * apply open_goal_fresh; [|exact Fg]. exact Hd.
    + inversion Hts as [|x l Hx Hl Eq']; subst.
      apply IH.
      * exact Hl.
      * apply open_goal_fresh; [|exact Fg]. exact Hx.
Qed.

Lemma open_telescope_clause_fresh : forall B (dflt : runtime_term)
    (ts : list runtime_term) (n : nat) (d : RF.clause (RF.binders n B)) vs,
  rt_absent vs dflt ->
  Forall (rt_absent vs) ts ->
  clause_fresh vs d ->
  clause_fresh vs (RI.open_telescope_clause dflt ts n d).
Proof.
  intros B dflt ts n d vs Hd.
  revert ts d.
  induction n as [|n IH]; intros ts d Hts Fd.
  - simpl. exact Fd.
  - simpl.
    destruct ts as [|t0 ts'] eqn:E.
    + apply IH.
      * constructor.
      * apply open_clause_fresh; [|exact Fd]. exact Hd.
    + inversion Hts as [|x l Hx Hl Eq']; subst.
      apply IH.
      * exact Hl.
      * apply open_clause_fresh; [|exact Fd]. exact Hx.
Qed.

(** ** Сохранение свежести свёрткой [close_many]

    [RulePreparationDerive.closeGen]/[closeCen] заменяют вхождения закрываемого имени
    на связанную переменную [BVar], все прочие логические имена сохраняются;
    в случае [GRule] внутренние компоненты дополнительно проходят
    [rename_open] с чистым [Cst 0]. Значит, свёртка сохраняет
    [clause_fresh] безо всяких условий на закрываемые имена. *)

Lemma close_fresh : forall vs,
  (forall B (g : RF.goal B) x sh ms,
     goal_fresh vs g ->
     goal_fresh vs (RD.closeGen x sh ms g)) /\
  (forall B (d : RF.clause B) x sh ms,
     clause_fresh vs d ->
     clause_fresh vs (RD.closeCen x sh ms d)).
Proof.
  intros vs.
  apply (RF.formula_mutual_ind
    (fun B (g : RF.goal B) =>
       forall x sh ms, goal_fresh vs g ->
       goal_fresh vs (RD.closeGen x sh ms g))
    (fun B (d : RF.clause B) =>
       forall x sh ms, clause_fresh vs d ->
       clause_fresh vs (RD.closeCen x sh ms d))).
  - intros B n t x sh ms F. simpl. apply closeTerm_fresh; exact F.
  - intros B a b x sh ms F. simpl. destruct F as [Fa Fb]. split;
      apply closeTerm_fresh; assumption.
  - intros B x sh ms F. exact I.
  - intros B x sh ms F. exact I.
  - intros B a IHa b IHb x sh ms F. simpl. destruct F as [Fa Fb].
    split; [apply IHa | apply IHb]; assumption.
  - intros B a IHa b IHb x sh ms F. simpl. destruct F as [Fa Fb].
    split; [apply IHa | apply IHb]; assumption.
  - intros B a IHa x sh ms F. simpl. apply IHa; assumption.
  - intros B a IHa x sh ms F. simpl. apply IHa; assumption.
  - intros B d IHd a IHa x sh ms F. simpl. destruct F as [Fd Fa].
    split; [apply IHd | apply IHa]; assumption.
  - intros B q IHq n a IHa d IHd k IHk x sh ms F.
    simpl. destruct F as [Q [A [D K]]].
    assert (Hc : rt_absent vs (Cst 0)) by (intros v0 I0 O0; inversion O0).
    repeat split.
    + apply IHq. exact Q.
    + apply (proj1 (rename_open_fresh vs (Cst 0) Hc)).
      apply IHa. exact A.
    + apply (proj2 (rename_open_fresh vs (Cst 0) Hc)).
      apply IHd. exact D.
    + apply IHk. exact K.
  - intros B n t x sh ms F. simpl. apply closeTerm_fresh; exact F.
  - intros B g IHg n t x sh ms F. simpl. destruct F as [Fg Ft].
    split.
    * apply IHg. exact Fg.
    * apply closeTerm_fresh. exact Ft.
  - intros B d IHd x sh ms F. simpl. apply IHd; assumption.
  - intros B d IHd e IHe x sh ms F. simpl. destruct F as [Fd Fe].
    split; [apply IHd | apply IHe]; assumption.
Qed.

(** [close_body] — частный случай [closeCen] с [Some] и [markerN]. *)

Lemma close_body_fresh : forall B (d : RF.clause B) vs x,
  clause_fresh vs d ->
  clause_fresh vs (RD.close_body x d).
Proof.
  intros B d vs x Fd.
  exact (proj2 (close_fresh vs) B d x (@Some B) RuleClosing.markerN Fd).
Qed.

(** [close_many] — свёртка [close_body]; свежесть сохраняется на каждом
    шаге, поскольку [DForall] не меняет список логических имён. *)

Lemma close_many_fresh : forall (qs : list variable) B (d : RF.clause B) vs,
  clause_fresh vs d ->
  clause_fresh vs (RD.close_many qs d).
Proof.
  intros qs B d vs Fd.
  induction qs as [|x qs IH].
  - simpl. exact Fd.
  - simpl. apply close_body_fresh. exact IH.
Qed.

(** ** Свежесть хранилища образов в частном древовидном фрагменте

    Сопоставление [Matching.match_term] образца [a] с субъектом [b] либо
    сохраняет прежние связи, либо добавляет связь к голове [LVar x] с
    образом [b] (или его частью), причём [x] обязан лежать в списке
    связываемых имён. Если [vs] не пересекаются со связываемыми именами,
    отсутствуют в [b] и в старом хранилище, то итоговое хранилище чисто.
    Доказательство повторяет рекурсию [match_term] по образцу. Для
    фактической подготовки используется полный сопоставитель и инвариант
    [prepare_match_store_absent] ниже. *)

Lemma match_term_preserves_absent : forall bindable (a b : runtime_term)
    (s out : StoreImpl.t) vs,
  (forall v, In v bindable -> ~ In v vs) ->
  M.match_term bindable a b s = Some out ->
  rt_absent vs b ->
  store_absent vs s ->
  store_absent vs out.
Proof.
  induction a as [x|x|z|c|a1 IH1 a2 IH2]; intros b s out vs Disj Mat Tb As;
    cbn [M.match_term] in Mat; try discriminate.
  - destruct (in_dec variable_eq_dec x bindable) as [X|X].
    + destruct (StoreImpl.lookup x s) as [c0|] eqn:E.
      * destruct (runtime_term_eq_dec c0 b) as [Ecb|Ecb]; try discriminate.
        subst c0. inversion Mat; subst. exact As.
      * inversion Mat; subst out; clear Mat.
        apply store_absent_set.
        -- exact As.
        -- apply Disj. exact X.
        -- exact Tb.
    + destruct (runtime_term_eq_dec (LVar x) b) as [E|E]; try discriminate.
      inversion Mat; subst. exact As.
  - destruct (runtime_term_eq_dec (EVar x) b) as [E|E]; try discriminate.
    inversion Mat; subst. exact As.
  - destruct z.
  - destruct (runtime_term_eq_dec (Cst c) b) as [E|E]; try discriminate.
    inversion Mat; subst. exact As.
  - destruct b as [x'|x'|z'|c'|b1 b2]; try discriminate.
    destruct (M.match_term bindable a1 b1 s) as [s'|] eqn:E1;
      try discriminate.
    destruct (rt_absent_con vs b1 b2 Tb) as [Tb1 Tb2].
    exact (IH2 b2 s' out vs Disj Mat Tb2 (IH1 b1 s s' vs Disj E1 Tb1 As)).
Qed.

(** Обход дерева [RulePreparation.match_tree] сохраняет то же свойство:
    листья сводятся к [match_term] с чистым листом субъекта, ветви
    рекурсируют с чистыми поддеревьями. *)

Lemma match_tree_preserves_absent : forall bindable
    (x y : RP.goal_tree Empty_set) (s out : StoreImpl.t) vs,
  (forall v, In v bindable -> ~ In v vs) ->
  RP.match_tree bindable x y s = Some out ->
  tree_absent vs x ->
  tree_absent vs y ->
  store_absent vs s ->
  store_absent vs out.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s out vs Disj Mat Tx Ty As;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in Mat;
    try discriminate; try solve [injection Mat as <-; exact As].
  - destruct (Nat.eq_dec p p') as [E|E]; [|discriminate].
    apply (match_term_preserves_absent bindable t t' s out vs Disj Mat).
    + intros v I O. exact (Ty v I O).
    + exact As.
  - (* GTEq: два сопоставления термов, рекурсии по дереву нет *)
    destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate.
    assert (Tb1 : rt_absent vs b1)
      by (intros w Iw Ow; exact (Ty w Iw (or_introl Ow))).
    assert (Tb2 : rt_absent vs b2)
      by (intros w Iw Ow; exact (Ty w Iw (or_intror Ow))).
    apply (match_term_preserves_absent bindable a2 b2 mid out vs Disj Mat).
    + exact Tb2.
    + exact (match_term_preserves_absent bindable a1 b1 s mid vs Disj E1 Tb1 As).
  - destruct (RP.match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate.
    apply (IH2 y2 mid out vs Disj Mat).
    + intros v I O. exact (Tx v I (or_intror O)).
    + intros v I O. exact (Ty v I (or_intror O)).
    + apply (IH1 y1 s mid vs Disj E1).
      * intros v I O. exact (Tx v I (or_introl O)).
      * intros v I O. exact (Ty v I (or_introl O)).
      * exact As.
  - destruct (RP.match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate.
    apply (IH2 y2 mid out vs Disj Mat).
    + intros v I O. exact (Tx v I (or_intror O)).
    + intros v I O. exact (Ty v I (or_intror O)).
    + apply (IH1 y1 s mid vs Disj E1).
      * intros v I O. exact (Tx v I (or_introl O)).
      * intros v I O. exact (Ty v I (or_introl O)).
      * exact As.
Qed.

(** ** Форма результата [prepare]

    Развёртка определения [RulePreparation.prepare]: список выделенных имён —
    ровно [allocate_fresh], открытые формы — ровно открытие телескопа
    подстановкой [LVar] выделенных имён, а [sigma] — результат полного
    формульного сопоставления. *)

Lemma prepare_full_shape : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs (a' : RF.goal B)
    (d' : RF.clause B) sigma (s' : state),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  vs = fst (RP.allocate_fresh level n s) /\
  a' = RI.open_telescope_goal (Cst 0)
         (map (fun v => LVar v) (fst (RP.allocate_fresh level n s))) n a /\
  d' = RI.open_telescope_clause (Cst 0)
         (map (fun v => LVar v) (fst (RP.allocate_fresh level n s))) n d /\
  RP.match_closed_goals (store s) S env vs a' q = Some sigma.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' P.
  unfold RP.prepare in P.
  destruct (RP.allocate_fresh level n s) as [vs0 s0] eqn:E.
  destruct (RP.match_closed_goals (store s) S env vs0
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) vs0) n a) q)
    as [sg|] eqn:Im; [|discriminate].
  injection P as Ev Ea Ed Es Es'. subst vs a' d' sigma.
  repeat split; assumption.
Qed.

(** ** Свежесть результата [prepare] относительно внешних [vs]

    Выделенные имена лежат не ниже [next_id s], поэтому при
    [vs_below vs (next_id s)] они не входят во внешние [vs]. Открытые формы
    получаются заменой связанных переменных на [LVar] этих имён, значит,
    свежесть исходных [a], [d] переходит на [a'], [d']. *)

Lemma prepare_allocated_disjoint : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs (a' : RF.goal B)
    (d' : RF.clause B) sigma (s' : state) (outer : list variable),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  vs_below outer (next_id s) ->
  (forall v, In v vs -> ~ In v outer).
Proof.
  intros B level s S env q n a d vs a' d' sigma s' outer P Below v I InV.
  destruct (prepare_full_shape B level s S env q n a d vs a' d' sigma s' P)
    as [Ev _].
  rewrite Ev in I.
  pose proof (allocate_fresh_above level n s v I) as A.
  pose proof (Below v InV) as Bw. lia.
Qed.

Lemma prepare_opened_fresh : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs (a' : RF.goal B)
    (d' : RF.clause B) sigma (s' : state) (outer : list variable),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  vs_below outer (next_id s) ->
  goal_fresh outer a ->
  clause_fresh outer d ->
  goal_fresh outer a' /\ clause_fresh outer d'.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' outer P Below Fa Fd.
  destruct (prepare_full_shape B level s S env q n a d vs a' d' sigma s' P)
    as [Ev [Ea [Ed _]]].
  split.
  - rewrite Ea. apply open_telescope_goal_fresh.
    + intros v I O; inversion O.
    + apply Forall_forall. intros v I.
      apply in_map_iff in I. destruct I as [v0 [Ev0 Iv0]]. subst v.
      intros w Iw O.
      apply (Terms.runtime_support_occurs (LVar v0) w) in O.
      cbn in O. destruct O as [Ew|[]]. subst w.
      pose proof (allocate_fresh_above level n s v0 Iv0) as A.
      pose proof (Below v0 Iw) as Bw. lia.
    + exact Fa.
  - rewrite Ed. apply open_telescope_clause_fresh.
    + intros v I O; inversion O.
    + apply Forall_forall. intros v I.
      apply in_map_iff in I. destruct I as [v0 [Ev0 Iv0]]. subst v.
      intros w Iw O.
      apply (Terms.runtime_support_occurs (LVar v0) w) in O.
      cbn in O. destruct O as [Ew|[]]. subst w.
      pose proof (allocate_fresh_above level n s v0 Iv0) as A.
      pose proof (Below v0 Iw) as Bw. lia.
    + exact Fd.
Qed.

(** Общий инвариант логических имён совпадает со свежестью терма;
    eigen-имена при этом не ограничиваются. *)
Lemma term_good_fresh : forall B (t : term B) vs,
  FI.term_good (fun x => ~ In x vs) (fun _ => True) t <->
  term_fresh vs t.
Proof.
  intros B t; induction t; intros vs; unfold term_fresh in *;
    cbn [FI.term_good term_fold] in *.
  - firstorder congruence.
  - firstorder.
  - firstorder.
  - firstorder.
  - setoid_rewrite in_app_iff. firstorder.
Qed.

(** Эквивалентность свежести и общего инварианта на полном синтаксисе. *)
Lemma formula_good_fresh :
  (forall B (g : RF.goal B) vs,
    FI.goal_good (fun x => ~ In x vs) (fun _ => True) g <->
    goal_fresh vs g) /\
  (forall B (d : RF.clause B) vs,
    FI.clause_good (fun x => ~ In x vs) (fun _ => True) d <->
    clause_fresh vs d).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [FI.goal_good FI.clause_good goal_fresh clause_fresh];
    rewrite ?term_good_fresh; firstorder.
Qed.

(** Хранилище образов полного matcher свежо относительно внешних имён:
    достаточно свежести закрытого нормализованного запроса. *)

Lemma prepare_match_store_absent : forall B level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs (a' : RF.goal B)
    (d' : RF.clause B) sigma (s' : state) (outer : list variable),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
  store_absent outer (store s) ->
  vs_below outer (next_id s) ->
  goal_fresh outer q ->
  goal_fresh outer a' ->
  clause_fresh outer d' ->
  env_fresh outer env ->
  match_store_fresh outer sigma.
Proof.
  intros B level s S env q n a d vs a' d' sigma s' outer
    Prep Store Below Q A D Env.
  assert (Closed : goal_fresh outer (RP.close_goal env q)).
  { apply (proj1 (proj1 formula_good_fresh _ _ _)).
    unfold RP.close_goal.
    eapply (proj1 FI.subst_binders_formulas_good B q).
    - intros b. apply (proj2 (term_good_fresh _ _ _)).
      unfold term_fresh.
      exact (proj1 (rt_absent_term_fresh outer (env b)) (Env b)).
    - apply (proj2 (proj1 formula_good_fresh _ _ _)); exact Q. }
  assert (Query : FI.goal_good (fun x => ~ In x outer) (fun _ => True)
    (RP.norm_goal (store s) S (RP.close_goal env q))).
  { apply (proj2 (proj1 formula_good_fresh _ _ _)).
    eapply (proj1 (norm_fresh outer (store s) S Store)); eauto. }
  unfold RP.prepare in Prep.
  destruct (RP.allocate_fresh level n s) as [allocated state'] eqn:Alloc.
  destruct (RP.match_closed_goals (store s) S env allocated
    (RI.open_telescope_goal (Cst 0) (map (fun v => LVar v) allocated) n a) q)
    as [result|] eqn:Match; try discriminate.
  inversion Prep; subst.
  unfold RP.match_closed_goals in Match.
  assert (Good : FI.store_good (fun x => ~ In x outer)
    (fun _ => True) sigma).
  { eapply FI.match_closed_goal_good; [exact Match|exact Query|].
    intros x t Lookup. rewrite StoreImpl.lookup_empty in Lookup.
    discriminate. }
  intros x t Lookup.
  apply (proj2 (rt_absent_term_fresh outer t)).
  change (term_fresh outer t).
  apply (proj1 (term_good_fresh _ _ _)). eapply Good; exact Lookup.
Qed.

(** ** Монотонность [next_id] вдоль [lower] и [unify]

    Ни [lower], ни [unify] не уменьшают [next_id]: единственные изменения
    состояния — [put] (та же граница идентификаторов) и рекурсивные вызовы.
    Леммы без аксиом и без гипотез о свежести. *)

Lemma lower_next_id_mutual : forall x,
  (forall r s o, lower x r s o ->
     forall u out, o = Some (u, out) -> next_id s <= next_id out) /\
  (forall r s o, lower_head x r s o ->
     forall u out, o = Some (u, out) -> next_id s <= next_id out).
Proof.
  intros x.
  apply lower_mutind.
  - (* Lower_walk: состояние не меняется *)
    intros t0 s0 u0 result w l IH u out E. eapply IH; eauto.
  - (* Lower_occurs: отказ *)
    intros s0 u out E; discriminate.
  - (* Lower_variable: состояние сохраняется *)
    intros y s0 n l u out E. inversion E; subst. lia.
  - (* Lower_younger: [put] над состоянием с увеличенным счётчиком *)
    intros y s0 n l u out E. inversion E; subst.
    unfold put; simpl. lia.
  - (* Lower_eigen: состояние сохраняется *)
    intros y s0 l u out E. inversion E; subst. lia.
  - (* Lower_escape: отказ *)
    intros y s0 l u out E; discriminate.
  - (* Lower_constant: состояние сохраняется *)
    intros c s0 u out E. inversion E; subst. lia.
  - (* Lower_pair_left_failure: отказ *)
    intros a b s0 l IH u out E; discriminate.
  - (* Lower_pair_right_failure: отказ *)
    intros a b s0 a' s' l IH l0 IH0 u out E; discriminate.
  - (* Lower_pair_success: транзитивность двух шагов *)
    intros a b s0 a' b' s' s'' l IH l0 IH0 u out E.
    pose proof (IH a' s' eq_refl) as N1.
    pose proof (IH0 b' s'' eq_refl) as N2.
    inversion E; subst. lia.
Qed.

Lemma unify_next_id_mono : forall work s out,
  unify work s (Some out) -> next_id s <= next_id out.
Proof.
  intros work s out U.
  destruct U as [_ UW].
  assert (MM : (forall w s0 o, unify_work w s0 o ->
       forall st, o = Some st -> next_id s0 <= next_id st) /\
     (forall a b w s0 o, unify_heads a b w s0 o ->
       forall st, o = Some st -> next_id s0 <= next_id st)).
  { apply unify_mutind.
    - (* Unify_done *)
      intros s0 st E. inversion E; subst. lia.
    - (* Unify_walk *)
      intros a b todo s0 a' b' result w w0 u IH st E. eapply IH; eauto.
    - (* Unify_equal *)
      intros t todo s0 result u IH st E. eapply IH; eauto.
    - (* Unify_left_failure *)
      intros x t todo s0 n l st E; discriminate.
    - (* Unify_left_success *)
      intros x t todo s0 u s' result n l u0 IH st E.
      pose proof (IH st E) as Np.
      pose proof (proj1 (lower_next_id_mutual x) t s0 (Some (u, s')) l
        u s' eq_refl) as N.
      unfold put in Np; simpl in Np. lia.
    - (* Unify_right_failure *)
      intros t x todo s0 n l st E; discriminate.
    - (* Unify_right_success *)
      intros t x todo s0 u s' result n l u0 IH st E.
      pose proof (IH st E) as Np.
      pose proof (proj1 (lower_next_id_mutual x) t s0 (Some (u, s')) l
        u s' eq_refl) as N.
      unfold put in Np; simpl in Np. lia.
    - (* Unify_pair *)
      intros a b c d todo s0 result n u IH st E. eapply IH; eauto.
    - (* Unify_clash *)
      intros a b todo s0 c st E; discriminate. }
  exact (proj1 MM work s (Some out) UW out eq_refl).
Qed.

(** ** Доказательство [derived_clause_fresh]

    Производная программная формула по [RulePreparationDerive.derive_structure] есть
    [close_many quantified (norm_clause (sigma_subst_clause σX d'))].
    Подстановка [σX] чиста на именах [d'] (образы [sigma] чисты по
    [match_store_fresh], а вне [dom σ] подстановка тождественна и применяется
    лишь к именам вне [vs]); нормализация сохраняет чистоту
    ([store_absent]); свёртка [close_many] сохраняет чистоту безусловно.
    Гипотезы о запросе, посылке и непересечении [match_vs] для самой
    формулы избыточны — они нужны для семантических обязательств
    согласования [σX] с запросом, а не для синтаксической свежести. *)

Theorem derived_clause_fresh_proof : derived_clause_fresh.
Proof.
  intros B s S env q a' d' match_vs sigma vsx progs HA HQ HA' HD' HE Disj MF.
  assert (Hs : forall x, ~ In x vsx ->
      rt_absent vsx
        (match StoreImpl.lookup x sigma with
         | Some t => t
         | None => LVar x
         end)).
  { intros x Nx v I O. destruct (StoreImpl.lookup x sigma) as [t|] eqn:E.
    - exact (MF x t E v I O).
    - inversion O; subst v. exact (Nx I). }
  destruct (RD.derive_structure B s S env q a' d' match_vs sigma progs)
    as [EqD _].
  rewrite EqD.
  apply close_many_fresh.
  apply (proj2 (norm_fresh vsx (store s) S HA)).
  apply (proj2 (sigma_subst_fresh vsx)).
  - exact Hs.
  - exact HD'.
Qed.

(** Свежесть производной нужна в момент смены фаз: после ответа запроса
    она становится частью активного контекста продолжения. *)
