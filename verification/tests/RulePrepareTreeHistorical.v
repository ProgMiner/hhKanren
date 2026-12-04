From Stdlib Require Import List Arith.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching Matching.MatchingSoundness
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Search.Freshness.RuleSearchFreshnessSupport.

Module M := Matching.
Module MS := MatchingSoundness.

(** * Историческое сопоставление деревьев целей

    Прежняя подготовка сопоставляла только древовидный фрагмент. Этот
    обход и его свойства сохранены для регрессионных примеров и проверки
    аксиоматических зависимостей. Действующая подготовка использует
    [RulePreparation.match_closed_goals] и сопоставляет полные формулы.
    Дерево и его общие операции остаются рабочим интерфейсом для свойств
    фрагмента, независимо от способа сопоставления. *)

(** Деревья сравниваются по конструкторам. Листья-термы передаются в
    [Matching.match_term], а накопленные связи — следующему шагу слева
    направо. Связывать можно только имена из [bindable]; отказ любого
    шага обрывает обход. *)
Fixpoint match_tree (bindable : list variable)
    (x y : goal_tree Empty_set) (s : StoreImpl.t) : option StoreImpl.t :=
  match x, y with
  | GTAtom p t, GTAtom p' t' =>
      if Nat.eq_dec p p' then M.match_term bindable t t' s else None
  | GTEq a1 a2, GTEq b1 b2 =>
      match M.match_term bindable a1 b1 s with
      | Some s' => M.match_term bindable a2 b2 s'
      | None => None
      end
  | GTTrue, GTTrue => Some s
  | GTFalse, GTFalse => Some s
  | GTAnd x1 x2, GTAnd y1 y2 =>
      match match_tree bindable x1 y1 s with
      | Some s' => match_tree bindable x2 y2 s'
      | None => None
      end
  | GTOr x1 x2, GTOr y1 y2 =>
      match match_tree bindable x1 y1 s with
      | Some s' => match_tree bindable x2 y2 s'
      | None => None
      end
  | _, _ => None
  end.

(** ** Семантическое условие листьев

    [tree_pairs_hold rho x y] — условие, выражающее успешное сопоставление
    деревьев через образы термов: совпадение предикатов атомов и равенство
    образов листьев рекурсивно по конструкторам; несовпадение конструкторов
    делает условие ложным. *)
Fixpoint tree_pairs_hold (rho : variable -> runtime_term)
    (x y : goal_tree Empty_set) : Prop :=
  match x, y with
  | GTAtom p t, GTAtom p' t' =>
      p = p' /\ subst_logical rho t = subst_logical rho t'
  | GTEq a1 a2, GTEq b1 b2 =>
      subst_logical rho a1 = subst_logical rho b1 /\ subst_logical rho a2 = subst_logical rho b2
  | GTTrue, GTTrue => True
  | GTFalse, GTFalse => True
  | GTAnd x1 x2, GTAnd y1 y2 =>
      tree_pairs_hold rho x1 y1 /\ tree_pairs_hold rho x2 y2
  | GTOr x1 x2, GTOr y1 y2 =>
      tree_pairs_hold rho x1 y1 /\ tree_pairs_hold rho x2 y2
  | _, _ => False
  end.

(** Нормализация сохраняет условие листьев в каждой модели хранилища:
    образы термов не меняются по [norm_term_instance_closed]. *)
Lemma tree_pairs_hold_map_norm : forall s (S : store_normalizes s) rho x y,
  store_model rho s ->
  (tree_pairs_hold rho (tree_map_term (norm_term s S) x)
     (tree_map_term (norm_term s S) y) <->
   tree_pairs_hold rho x y).
Proof.
  intros s S rho x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y M; destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2];
      simpl; try tauto.
  - rewrite (norm_term_instance_closed s S rho t M),
      (norm_term_instance_closed s S rho t' M). tauto.
  - rewrite (norm_term_instance_closed s S rho a1 M),
      (norm_term_instance_closed s S rho b1 M),
      (norm_term_instance_closed s S rho a2 M),
      (norm_term_instance_closed s S rho b2 M). tauto.
  - rewrite (IH1 y1 M), (IH2 y2 M). tauto.
  - rewrite (IH1 y1 M), (IH2 y2 M). tauto.
Qed.

(** Успешный обход дерева расширяет хранилище: всякая прежняя видимая
    запись сохраняется. Листы — [match_term_extends] слоя [Matching],
    промежуточные хранилища связываются [lookup_extends_trans]. *)
Lemma match_tree_extends : forall bindable x y s s',
  match_tree bindable x y s = Some s' -> lookup_extends s s'.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate;
    try solve [destruct (Nat.eq_dec p p') as [E|E]; try discriminate;
      exact (M.match_term_extends bindable t t' s s' H)];
    try solve [destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate;
      exact (lookup_extends_trans s mid s'
        (M.match_term_extends bindable a1 b1 s mid E1)
        (M.match_term_extends bindable a2 b2 mid s' H))];
    try solve [injection H as <-; unfold lookup_extends; auto];
    try solve [destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate;
      exact (lookup_extends_trans s mid s' (IH1 y1 s mid E1)
        (IH2 y2 mid s' H))].
Qed.

(** Успешный обход сохраняет модели исходного хранилища: модель результата
    ограничивается на исходное хранилище через расширение. *)
Lemma match_tree_store_restrict : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  forall rho, store_model rho s' -> store_model rho s.
Proof.
  intros bindable x y s s' H rho M.
  exact (store_model_restrict rho s s'
    (match_tree_extends bindable x y s s' H) M).
Qed.

(** Всякая выделенная переменная, встречающаяся в образце дерева, связана
    в результате: лист — [match_term_occurs_bound] слоя [Matching],
    составные случаи — индукция с протаскиванием хранилища. *)
Lemma match_tree_occurs_bound : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  forall v, In v bindable -> tree_occurs v x ->
  exists t, StoreImpl.lookup v s' = Some t.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H v X O;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate; try solve [simpl in O; contradiction].
  - destruct (Nat.eq_dec p p') as [E|E]; try discriminate.
    exact (M.match_term_occurs_bound bindable t t' s s' H v X O).
  - destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate.
    destruct O as [O|O].
    + destruct (M.match_term_occurs_bound bindable a1 b1 s mid E1 v X O)
        as [u Lu].
      exact (ex_intro _ u
        (M.match_term_extends bindable a2 b2 mid s' H v u Lu)).
    + exact (M.match_term_occurs_bound bindable a2 b2 mid s' H v X O).
  - destruct O as [O|O].
    + destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
        try discriminate.
      destruct (IH1 y1 s mid E1 v X O) as [u Lu].
      exact (ex_intro _ u
        (match_tree_extends bindable x2 y2 mid s' H v u Lu)).
    + destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
        try discriminate.
      exact (IH2 y2 mid s' H v X O).
  - destruct O as [O|O].
    + destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
        try discriminate.
      destruct (IH1 y1 s mid E1 v X O) as [u Lu].
      exact (ex_intro _ u
        (match_tree_extends bindable x2 y2 mid s' H v u Lu)).
    + destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
        try discriminate.
      exact (IH2 y2 mid s' H v X O).
Qed.

(** Считывающие подстановки двух хранилищ, связанных расширением,
    совпадают на связанной в меньшем переменной: расширение сохраняет
    связь, остальные выделенные и прочие имена читаются одинаково. *)
Lemma match_image_agree_bindable : forall bindable v mid out,
  lookup_extends mid out ->
  (exists u, StoreImpl.lookup v mid = Some u) ->
  M.match_image bindable out v = M.match_image bindable mid v.
Proof.
  intros bindable v mid out EXT [u Lu].
  unfold M.match_image.
  destruct (in_dec variable_eq_dec v bindable) as [X|X].
  - rewrite (EXT v u Lu), Lu. reflexivity.
  - reflexivity.
Qed.

(** Считывающие подстановки результата и промежуточного хранилища
    совпадают на терме, все выделенные вхождения которого связаны
    промежуточным хранилищем. Следствие для переноса образа с листа
    первого шага на результат всего обхода. *)
Lemma match_image_agree_occurs : forall bindable t mid out,
  lookup_extends mid out ->
  (forall v, occurs v t -> In v bindable ->
    exists u, StoreImpl.lookup v mid = Some u) ->
  subst_logical (M.match_image bindable out) t =
  subst_logical (M.match_image bindable mid) t.
Proof.
  intros bindable t mid out EXT BOUND.
  apply MS.instance_occurs_agree. intros v O.
  destruct (in_dec variable_eq_dec v bindable) as [X|X].
  - exact (match_image_agree_bindable bindable v mid out EXT
      (BOUND v O X)).
  - unfold M.match_image.
    destruct (in_dec variable_eq_dec v bindable) as [X'|X'];
      [contradiction|reflexivity].
Qed.

(** Образ первой ветви сохраняется после обхода второй: первая уже
    связала все свои выделенные вхождения, и вторая сохраняет эти связи. *)
Lemma match_tree_image_component : forall bindable x1 x2 y1 y2 s mid s',
  match_tree bindable x1 y1 s = Some mid ->
  match_tree bindable x2 y2 mid = Some s' ->
  (forall y s0 s0', match_tree bindable x1 y s0 = Some s0' ->
     tree_instance (M.match_image bindable s0') x1 = y) ->
  tree_instance (M.match_image bindable s') x1 = y1.
Proof.
  intros bindable x1 x2 y1 y2 s mid s' E1 E2 IH1.
  rewrite <- (IH1 y1 s mid E1).
  apply (tree_instance_agree
    (M.match_image bindable s') (M.match_image bindable mid) x1).
  intros v O.
  destruct (in_dec variable_eq_dec v bindable) as [X|X].
  - exact (match_image_agree_bindable bindable v mid s'
      (match_tree_extends bindable x2 y2 mid s' E2)
      (match_tree_occurs_bound bindable x1 y1 s mid E1 v X O)).
  - unfold M.match_image.
    destruct (in_dec variable_eq_dec v bindable) as [X'|X'];
      [contradiction|reflexivity].
Qed.

(** Весь успешный обход даёт синтаксическое равенство образа первого дерева
    второму. Индукция использует предыдущий перенос результата первого
    прохода через хранилище, полученное на втором проходе. *)
Lemma match_tree_image : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  tree_instance (M.match_image bindable s') x = y.
Proof.
  unfold tree_instance, tree_map_term.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate;
    try solve [destruct (Nat.eq_dec p p') as [E|E]; try discriminate;
      exact (f_equal2 (@GTAtom Empty_set) E
        (MS.match_term_sound bindable t t' s s' H))];
    try solve [destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate;
      simpl; f_equal;
      [rewrite <- (MS.match_term_sound bindable a1 b1 s mid E1);
       apply (match_image_agree_occurs bindable a1 mid s');
       [exact (M.match_term_extends bindable a2 b2 mid s' H)|
        intros v O X;
        exact (M.match_term_occurs_bound bindable a1 b1 s mid E1 v X O)]
      |exact (MS.match_term_sound bindable a2 b2 mid s' H)]];
    try solve [injection H as <-; reflexivity];
    try solve [destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate;
      simpl; f_equal;
      [exact (match_tree_image_component bindable x1 x2 y1 y2 s mid s'
         E1 H IH1)
      |exact (IH2 y2 mid s' H)]].
Qed.

(** Успешный обход сопоставляет посылку с запросом: в любой модели
    результата выполнено условие листьев. Шаги листьев —
    [match_term_model_sound] слоя [MatchingSoundness], дающая и сохранение
    модели, и равенство образов; промежуточные модели ограничиваются
    расширением обхода. *)
Lemma match_tree_hold : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  forall rho, store_model rho s' -> tree_pairs_hold rho x y.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H rho M;
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate;
    try solve [destruct (Nat.eq_dec p p') as [E|E]; try discriminate;
      split; [exact E|];
      exact (proj2 (MS.match_term_model_sound bindable t t' s s' H rho M))];
    try solve [destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate;
      split;
      [exact (proj2 (MS.match_term_model_sound bindable a1 b1 s mid E1
          rho (store_model_restrict rho mid s'
            (M.match_term_extends bindable a2 b2 mid s' H) M)))
      |exact (proj2 (MS.match_term_model_sound bindable a2 b2 mid s'
          H rho M))]];
    try exact I;
    try solve [destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate;
      split;
      [exact (IH1 y1 s mid E1 rho
          (store_model_restrict rho mid s'
            (match_tree_extends bindable x2 y2 mid s' H) M))
      |exact (IH2 y2 mid s' H rho M)]].
Qed.

(** Новые связи успешного обхода касаются только выделенных переменных:
    свободный в исходном хранилище ключ, занятый в результате, обязан
    лежать в [bindable]. Шаги листьев — [match_term_domain] слоя
    [Matching]. *)
Lemma match_tree_domain : forall bindable x y s s',
  match_tree bindable x y s = Some s' ->
  forall z t, StoreImpl.lookup z s = None ->
  StoreImpl.lookup z s' = Some t -> In z bindable.
Proof.
  intros bindable x; induction x as
    [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s s' H z0 w Ls Ls';
    destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2]; simpl in H;
    try discriminate;
    try solve [destruct (Nat.eq_dec p p') as [E|E]; try discriminate;
      exact (M.match_term_domain bindable t t' s s' H z0 w Ls Ls')];
    try solve [destruct (M.match_term bindable a1 b1 s) as [mid|] eqn:E1;
      try discriminate;
      destruct (StoreImpl.lookup z0 mid) as [u|] eqn:Lm;
      [exact (M.match_term_domain bindable a1 b1 s mid E1 z0 u Ls Lm)
      |exact (M.match_term_domain bindable a2 b2 mid s' H z0 w Lm Ls')]];
    try solve [injection H as <-; rewrite Ls in Ls'; discriminate];
    try solve [destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate;
      destruct (StoreImpl.lookup z0 mid) as [u|] eqn:Lm;
      [exact (IH1 y1 s mid E1 z0 u Ls Lm)
      |exact (IH2 y2 mid s' H z0 w Lm Ls')]].
Qed.

(** Деревное сопоставление сохраняет wf-инвариант: на атомах и
    равенствах — по лемме для термов, на ветвях — по гипотезе индукции
    с корректными листьями противного дерева. *)
Lemma match_tree_preserves_wf : forall bindable (x y : goal_tree Empty_set)
    (s out : StoreImpl.t) n level,
  match_tree bindable x y s = Some out ->
  tree_wf_leaves n level y ->
  store_wf_invariant n level s ->
  store_wf_invariant n level out.
Proof.
  induction x as [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
    intros y s out n level M Wy Ws; cbn [match_tree] in M;
    destruct y; cbn [match_tree] in M; try discriminate;
    try (destruct (Nat.eq_dec p _); try discriminate; cbn in M;
          apply (match_term_preserves_wf _ _ _ _ _ _ _ M);
          [exact Wy | exact Ws]);
    try (inversion M; subst; exact Ws);
    try destruct (M.match_term _ _ _ _) as [s'|] eqn:E1 in M;
    try destruct (match_tree _ _ _ _) as [s'|] eqn:E1 in M;
    try discriminate;
    try (destruct Wy as [Wb1 Wb2];
         apply (match_term_preserves_wf _ _ _ _ _ _ _ M);
         [exact Wb2 |
          apply (match_term_preserves_wf _ _ _ _ _ _ _ E1);
          [exact Wb1 | exact Ws]]);
    try (destruct Wy as [Wy1 Wy2];
         apply (IH2 y2 s' out n level M Wy2);
         apply (IH1 y1 s s' n level E1 Wy1); exact Ws).
Qed.

(** Обход дерева [match_tree] сохраняет то же свойство:
    листья сводятся к [match_term] с чистым листом субъекта, ветви
    рекурсируют с чистыми поддеревьями. *)

Lemma match_tree_preserves_absent : forall bindable
    (x y : goal_tree Empty_set) (s out : StoreImpl.t) vs,
  (forall v, In v bindable -> ~ In v vs) ->
  match_tree bindable x y s = Some out ->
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
    + exact (match_term_preserves_absent bindable a1 b1 s mid vs
        Disj E1 Tb1 As).
  - destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate.
    apply (IH2 y2 mid out vs Disj Mat).
    + intros v I O. exact (Tx v I (or_intror O)).
    + intros v I O. exact (Ty v I (or_intror O)).
    + apply (IH1 y1 s mid vs Disj E1).
      * intros v I O. exact (Tx v I (or_introl O)).
      * intros v I O. exact (Ty v I (or_introl O)).
      * exact As.
  - destruct (match_tree bindable x1 y1 s) as [mid|] eqn:E1;
      try discriminate.
    apply (IH2 y2 mid out vs Disj Mat).
    + intros v I O. exact (Tx v I (or_intror O)).
    + intros v I O. exact (Ty v I (or_intror O)).
    + apply (IH1 y1 s mid vs Disj E1).
      * intros v I O. exact (Tx v I (or_introl O)).
      * intros v I O. exact (Ty v I (or_introl O)).
      * exact As.
Qed.
