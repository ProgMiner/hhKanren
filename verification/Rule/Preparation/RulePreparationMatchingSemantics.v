From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke
  Substitution.Substitution Substitution.SubstitutionNormal
  Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.Freshness.RuleSearchFreshness.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module MS := MatchingSoundness.
Module MF := RuleSearchFreshness.

(** * Семантика сопоставления: от [σX GX = G] к истинности посылки

    После определения поиска используется его инвариант свежести
    [RuleSearchFreshness]; поэтому семантическая часть подготовки следует
    за первыми результатами о поиске. Историческое определение
    sigma_premise_link находится в тестовом исследовании. Здесь
    доказано, что при явно заданных условиях, включая успешное сопоставление
    [prepare], истинность запроса [q] эквивалентна истинности открытой
    посылки [a'] в [σX]-инстанциации. Для соответствующего следствия
    отдельно предполагаются результаты [inst_tree] для обеих формул и
    равенство их нормализованных образов после сопоставления.

    Формулировка [sigma_premise_link] из тестового исследования ложна: она не
    связывает [a'] с [q] и не требует ни [dom σX ⊆ vs], ни свежести [vs].
    Отдельный контрпример демонстрирует недостаточность этих предпосылок.
    Корректная формулировка ([matching_premise_link]) предъявляет условия,
    связанные с подготовкой и инвариантами поиска:

    - существование деревьев [inst_tree] для запроса и открытой посылки и
      синтаксическое уравнение [σX(θ a') = θ q] на их нормализованных
      образах; эти условия явно предъявляются в следствии для [prepare];
    - [dom σX ⊆ vs];
    - свежесть [vs] в запросе: [vs] не встречаются в дереве [θ q]
      (следствие [goal_wf] и [RuleSearchFreshness.prepare_*]);
    - отсутствие [vs] в хранилище [store s] времени подготовки
      (следствие [fresh_state] и [prepare_store_absent]);
    - реализация [store s] оценкой [ρ] (её даёт любая реализация
      хранилища ответа запроса через [lookup_extends]).

    При этих условиях доказывается эквивалентность истинности [a'] при
    [σX]-оценке и истинности [q] при исходной оценке. Свежесть [vs] в
    хранилище нужна именно для того, чтобы нормализация не «втянула» [vs] в
    дерево запроса: без неё [normal_form] могла бы вернуть [LVar v] для
    [v ∈ vs] из образа связи, и переключение подстановки [match_image → id]
    на запросе стало бы неверным. Здесь [LVar] обозначает логическую
    переменную, [EVar] — eigen-переменную, а [BVar] — связанную переменную;
    список имён дерева состоит из логических имён его runtime-термов. *)

Section TreeSemantics.
  Context (M : kripke_model).

  (** Семантическая подстановка [τ]: значения переменных заменяются
      значениями их образов. *)
  Definition eval_subst {B} (rho : valuation M B)
      (tau : variable -> runtime_term) (t : runtime_term) : individual M :=
    eval_runtime M (substituted_valuation M rho tau) t.

  (** Вычисление [eval_subst] совпадает с вычислением подставленного терма
      в исходной оценке. *)
  Lemma eval_subst_instance : forall B (rho : valuation M B) tau t,
      eval_subst rho tau t = eval_runtime M rho (instance tau t).
  Proof.
    intros B rho tau t. unfold eval_subst.
    symmetry. apply eval_runtime_instance.
  Qed.

  (** Подстановка тождественна: [eval_subst] — это просто вычисление. *)
  Lemma eval_subst_id : forall B (rho : valuation M B) t,
      eval_subst rho (fun v => LVar v) t = eval_runtime M rho t.
  Proof.
    intros B rho t. unfold eval_subst.
    apply eval_runtime_logical_agrees; reflexivity.
  Qed.

  (** Вычисления согласуются, если оценки согласованы на вхождениях терма. *)
  Lemma eval_runtime_occurs_agree : forall B C (rho : valuation M B)
      (sigma : valuation M C) t,
      (forall x, occurs x t -> logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      eval_runtime M rho t = eval_runtime M sigma t.
  Proof.
    intros B C rho sigma t; induction t as [x|x|z|c|a IHa b IHb];
      intros L E; simpl.
    - apply L; constructor.
    - apply E.
    - destruct z.
    - reflexivity.
    - unfold eval_runtime; simpl. f_equal.
      + apply IHa; [intros y O; apply L|exact E]; now apply Occurs_left.
      + apply IHb; [intros y O; apply L|exact E]; now apply Occurs_right.
  Qed.

  (** [eval_subst] зависит только от значений подстановки на вхождениях. *)
  Lemma eval_subst_agree : forall B (rho : valuation M B) tau1 tau2 t,
      (forall x, occurs x t -> tau1 x = tau2 x) ->
      eval_subst rho tau1 t = eval_subst rho tau2 t.
  Proof.
    intros B rho tau1 tau2 t A.
    rewrite !eval_subst_instance.
    apply f_equal. apply MS.instance_occurs_agree. intros x O. apply A; exact O.
  Qed.

  (** ** Истинность в мире деревьев поддерживаемого фрагмента *)

  Fixpoint tree_forces (w : world M) {B} (rho : valuation M B)
      (tau : variable -> runtime_term)
      (x : RP.goal_tree Empty_set) : Prop :=
    match x with
    | RP.GTAtom p t => predicate M p (eval_subst rho tau t) w
    | RP.GTEq a b => eval_subst rho tau a = eval_subst rho tau b
    | RP.GTTrue => True
    | RP.GTFalse => False
    | RP.GTAnd x1 x2 => tree_forces w rho tau x1 /\ tree_forces w rho tau x2
    | RP.GTOr x1 x2 => tree_forces w rho tau x1 \/ tree_forces w rho tau x2
    end.

  (** Согласие подстановок на вхождениях дерева сохраняет истинность. *)
  Lemma tree_forces_agree : forall w {B} (rho : valuation M B) tau1 tau2 x,
      (forall v, RP.tree_occurs v x -> tau1 v = tau2 v) ->
      (tree_forces w rho tau1 x <-> tree_forces w rho tau2 x).
  Proof.
    intros w B rho tau1 tau2 x; induction x as
      [p t|a b| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2]; intros A; simpl.
    - split; intro H.
      + rewrite <- (eval_subst_agree B rho tau1 tau2 t (fun v O => A v O)).
        exact H.
      + rewrite <- (eval_subst_agree B rho tau2 tau1 t
            (fun v O => eq_sym (A v O))).
        exact H.
    - split; intro H.
      + rewrite <- (eval_subst_agree B rho tau1 tau2 a
            (fun v O => A v (or_introl O))).
        rewrite <- (eval_subst_agree B rho tau1 tau2 b
            (fun v O => A v (or_intror O))).
        exact H.
      + rewrite <- (eval_subst_agree B rho tau2 tau1 a
            (fun v O => eq_sym (A v (or_introl O)))).
        rewrite <- (eval_subst_agree B rho tau2 tau1 b
            (fun v O => eq_sym (A v (or_intror O)))).
        exact H.
    - tauto.
    - tauto.
    - split; intros [H1 H2]; split.
      + exact (proj1 (IH1 (fun v O => A v (or_introl O))) H1).
      + exact (proj1 (IH2 (fun v O => A v (or_intror O))) H2).
      + exact (proj2 (IH1 (fun v O => A v (or_introl O))) H1).
      + exact (proj2 (IH2 (fun v O => A v (or_intror O))) H2).
    - split; intros [H1|H2].
      + left. exact (proj1 (IH1 (fun v O => A v (or_introl O))) H1).
      + right. exact (proj1 (IH2 (fun v O => A v (or_intror O))) H2).
      + left. exact (proj2 (IH1 (fun v O => A v (or_introl O))) H1).
      + right. exact (proj2 (IH2 (fun v O => A v (or_intror O))) H2).
  Qed.

  (** Условие согласования деревьев: образ ЛЕВОГО листа под [tau] равен
      правому листу. Это в точности содержание [tree_instance tau x = y],
      сформулированное рекурсивно и удобное для семантики. *)
  Fixpoint tree_holds (tau : variable -> runtime_term)
      (x y : RP.goal_tree Empty_set) : Prop :=
    match x, y with
    | RP.GTAtom p t, RP.GTAtom p' t' => p = p' /\ instance tau t = t'
    | RP.GTEq a1 a2, RP.GTEq b1 b2 =>
        instance tau a1 = b1 /\ instance tau a2 = b2
    | RP.GTTrue, RP.GTTrue => True
    | RP.GTFalse, RP.GTFalse => True
    | RP.GTAnd x1 x2, RP.GTAnd y1 y2 =>
        tree_holds tau x1 y1 /\ tree_holds tau x2 y2
    | RP.GTOr x1 x2, RP.GTOr y1 y2 =>
        tree_holds tau x1 y1 /\ tree_holds tau x2 y2
    | _, _ => False
    end.

  (** Синтаксическое уравнение сопоставления даёт [tree_holds]. *)
  Lemma tree_holds_of_instance : forall tau x y,
      RP.tree_instance tau x = y -> tree_holds tau x y.
  Proof.
    intros tau x; induction x as
      [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
      intros y E; destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2];
      simpl in E; try discriminate; simpl.
    - injection E as Ep Et. split; [exact Ep|exact Et].
    - injection E as E1 E2. split; assumption.
    - exact I.
    - exact I.
    - injection E as E1 E2. split; [exact (IH1 y1 E1)|exact (IH2 y2 E2)].
    - injection E as E1 E2. split; [exact (IH1 y1 E1)|exact (IH2 y2 E2)].
  Qed.

  (** Согласование деревьев влечёт эквивалентность истинности: слева
      подстановка [tau] применяется к листьям, справа — тождественная, но
      листья уже содержат [tau]-образы. *)
  Lemma tree_holds_forces : forall w {B} (rho : valuation M B) tau x y,
      tree_holds tau x y ->
      (tree_forces w rho tau x <->
       tree_forces w rho (fun v => LVar v) y).
  Proof.
    intros w B rho tau x; induction x as
      [p t|a1 a2| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
      intros y H; destruct y as [p' t'|b1 b2| | |y1 y2|y1 y2];
      simpl in H; simpl; try tauto; try discriminate.
    - destruct H as [Ep E]. subst p'.
      rewrite !eval_subst_instance. rewrite !instance_identity.
      rewrite E. tauto.
    - destruct H as [E1 E2].
      rewrite !eval_subst_instance. rewrite !instance_identity.
      rewrite E1, E2. tauto.
    - destruct H as [H1 H2]; split; intros [J1 J2]; split.
      + exact (proj1 (IH1 y1 H1) J1).
      + exact (proj1 (IH2 y2 H2) J2).
      + exact (proj2 (IH1 y1 H1) J1).
      + exact (proj2 (IH2 y2 H2) J2).
    - destruct H as [H1 H2]; split; intros [J1|J2].
      + left. exact (proj1 (IH1 y1 H1) J1).
      + right. exact (proj1 (IH2 y2 H2) J2).
      + left. exact (proj2 (IH1 y1 H1) J1).
      + right. exact (proj2 (IH2 y2 H2) J2).
  Qed.

  (** ** Связь [inst_tree] с семантикой перевода *)

  (** Вычисление терма в оценке окружения равно вычислению его
      инстанцированного образа. *)
  Lemma eval_environment_instantiate : forall B (rho : valuation M Empty_set)
      (env : environment B) t,
      eval M (environment_valuation M rho env) t =
      eval_runtime M rho (instantiate env t).
  Proof.
    intros B rho env t.
    exact (instantiate_semantics M B t env (environment_valuation M rho env)
      (environment_valuation_agrees M B rho env)).
  Qed.

  (** Истинность дерева при тождественной подстановке совпадает с
      истинностью перевода исходной цели. *)
  Lemma inst_tree_forces :
    (forall B (g : RF.goal B) (env : environment B)
        (x : RP.goal_tree Empty_set) w (rho : valuation M Empty_set),
        RP.inst_tree env g = Some x ->
        (tree_forces w rho (fun v => LVar v) x <->
         forces_goal M w (environment_valuation M rho env)
           (RT.translate_goal g))) /\
    (forall B (d : RF.clause B), True).
  Proof.
    apply (RF.formula_mutual_ind
      (fun B (g : RF.goal B) =>
         forall (env : environment B) (x : RP.goal_tree Empty_set) w
           (rho : valuation M Empty_set),
           RP.inst_tree env g = Some x ->
           (tree_forces w rho (fun v => LVar v) x <->
            forces_goal M w (environment_valuation M rho env)
              (RT.translate_goal g)))
      (fun B (d : RF.clause B) => True)).
    - intros B0 p u env x w rho I. simpl in I. injection I as <-. simpl.
      rewrite eval_subst_id. rewrite eval_environment_instantiate. tauto.
    - intros B0 a b env x w rho I. simpl in I. injection I as <-. simpl.
      rewrite eval_subst_id. rewrite !eval_environment_instantiate. tauto.
    - intros B0 env x w rho I. simpl in I. injection I as <-. simpl. tauto.
    - intros B0 env x w rho I. simpl in I. injection I as <-. simpl. tauto.
    - intros B0 g Hg h Hh env x w rho I. simpl in I.
      destruct (RP.inst_tree env g) as [tg|] eqn:Eg; [|discriminate].
      destruct (RP.inst_tree env h) as [th|] eqn:Eh; [|discriminate].
      injection I as <-. simpl.
      rewrite (Hg env tg w rho Eg), (Hh env th w rho Eh). tauto.
    - intros B0 g Hg h Hh env x w rho I. simpl in I.
      destruct (RP.inst_tree env g) as [tg|] eqn:Eg; [|discriminate].
      destruct (RP.inst_tree env h) as [th|] eqn:Eh; [|discriminate].
      injection I as <-. simpl.
      rewrite (Hg env tg w rho Eg), (Hh env th w rho Eh). tauto.
    - intros B0 a Ha env x w rho I. simpl in I. discriminate I.
    - intros B0 a Ha env x w rho I. simpl in I. discriminate I.
    - intros B0 d Hd a Ha env x w rho I. simpl in I. discriminate I.
    - intros B0 q Hq n a Ha d Hd k Hk env x w rho I. simpl in I. discriminate I.
    - intros; exact I.
    - intros; exact I.
    - intros; exact I.
    - intros; exact I.
  Qed.
End TreeSemantics.

  (** * Согласование сопоставления и семантика посылки

    Продолжение раздела: семантика нормализации под подстановкой [σX],
    реализация хранилища чтением [match_image] и главный результат
    [matching_premise_link]. *)

Module MT := Matching.

Section MatchingLink.
  Context (M : kripke_model).

  (** ** Нормализация под подстановкой [τ] *)

  (** Если оценка, индуцированная [τ], реализует хранилище, то нормализация
      не меняет значения терма при [eval_subst]. *)
  (** [norm_term] на runtime-термах — это в точности [normal_form]:
      нормализация применяется к листьям-переменным, а пары собираются из
      нормальных компонент, что совпадает с единственной нормальной формой. *)
  Lemma lift_runtime_identity : forall (t : runtime_term),
      lift_runtime (B := Empty_set) t = t.
  Proof.
    intros t; induction t as [x|x|z|c|a IHa b IHb]; simpl.
    - reflexivity.
    - reflexivity.
    - destruct z.
    - reflexivity.
    - rewrite IHa, IHb. reflexivity.
  Qed.

  Lemma norm_term_normal_form : forall s S (t : runtime_term),
      RP.norm_term s S t = normal_form s S t.
  Proof.
    intros s S t; induction t as [x|x|z|c|a IHa b IHb]; simpl.
    - rewrite lift_runtime_identity. reflexivity.
    - symmetry. apply (proj1 (normal_iff_normal_form s S (EVar x) (EVar x))).
      apply Normal_eigen, Walk_eigen.
    - destruct z.
    - symmetry. apply (proj1 (normal_iff_normal_form s S (Cst c) (Cst c))).
      apply Normal_constant, Walk_constant.
    - rewrite IHa, IHb.
      symmetry.
      apply (proj1 (normal_iff_normal_form s S (Con a b)
        (Con (normal_form s S a) (normal_form s S b)))).
      eapply Normal_pair; [apply Walk_pair|apply normal_form_correct|
        apply normal_form_correct].
  Qed.

  Lemma eval_subst_norm : forall s S (rho : valuation M Empty_set)
      (tau : variable -> runtime_term) (t : runtime_term),
      SubstitutionSemantics.realizes M
        (substituted_valuation M rho tau) s ->
      eval_subst M rho tau (RP.norm_term s S t) = eval_subst M rho tau t.
  Proof.
    intros s S rho tau t R.
    rewrite norm_term_normal_form.
    unfold eval_subst.
    symmetry.
    apply (SubstitutionSemantics.normal_realizes M Empty_set
      (substituted_valuation M rho tau) s t
      (normal_form s S t) (normal_form_correct s S t) R).
  Qed.

  (** Нормализация листьев не меняет истинности дерева. *)
  Lemma tree_forces_map_norm : forall s S x w (rho : valuation M Empty_set)
      (tau : variable -> runtime_term),
      SubstitutionSemantics.realizes M
        (substituted_valuation M rho tau) s ->
      (tree_forces M w rho tau (RP.tree_map_term (RP.norm_term s S) x) <->
       tree_forces M w rho tau x).
  Proof.
    intros s S x; induction x as
      [p t|a b| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2];
      intros w rho tau R; simpl.
    - rewrite !(eval_subst_norm s S rho tau t R). tauto.
    - rewrite !(eval_subst_norm s S rho tau a R),
        !(eval_subst_norm s S rho tau b R). tauto.
    - tauto.
    - tauto.
    - rewrite (IH1 w rho tau R), (IH2 w rho tau R). tauto.
    - rewrite (IH1 w rho tau R), (IH2 w rho tau R). tauto.
  Qed.

  (** Истинность дерева под оценкой, индуцированной подстановкой, совпадает
      с истинностью при самой подстановке. *)
  (** Значение терма под оценкой, индуцированной [σ], при тождественной
      подстановке равно значению при [σ]. *)
  Lemma eval_subst_valuation : forall B (rho : valuation M B) sigma t,
      eval_subst M (substituted_valuation M rho sigma)
        (fun v => LVar v) t = eval_subst M rho sigma t.
  Proof.
    intros B rho sigma t. unfold eval_subst.
    apply eval_runtime_logical_agrees.
    - intros x. reflexivity.
    - reflexivity.
  Qed.

  Lemma tree_forces_substituted : forall w (rho : valuation M Empty_set)
      sigma x,
      (tree_forces M w (substituted_valuation M rho sigma)
         (fun v => LVar v) x <->
       tree_forces M w rho sigma x).
  Proof.
    intros w rho sigma x; induction x as
      [p t|a b| | |x1 IH1 x2 IH2|x1 IH1 x2 IH2]; simpl.
    - rewrite eval_subst_valuation. tauto.
    - rewrite !eval_subst_valuation. tauto.
    - tauto.
    - tauto.
    - rewrite IH1, IH2. tauto.
    - rewrite IH1, IH2. tauto.
  Qed.

  (** ** Чтение [match_image] реализует исходное хранилище

      Если [vs] отсутствуют в [store s], а домен [σ] лежит в [vs], то
      оценка, индуцированная [match_image vs σ], реализует [store s]:
      на невыделенных ключах [match_image] тождественна, а образы связей
      не содержат [vs]. *)

  Lemma match_image_of_notin : forall vs sigma x,
      ~ In x vs -> MT.match_image vs sigma x = LVar x.
  Proof.
    intros vs sigma x N. unfold MT.match_image.
    destruct (in_dec variable_eq_dec x vs) as [I|I]; [contradiction|reflexivity].
  Qed.

  Lemma realizes_match_image : forall s (rho : valuation M Empty_set) vs sigma,
      SubstitutionSemantics.realizes M rho s ->
      MF.store_absent vs s ->
      (forall x t, StoreImpl.lookup x sigma = Some t -> In x vs) ->
      SubstitutionSemantics.realizes M
        (substituted_valuation M rho (MT.match_image vs sigma)) s.
  Proof.
    intros s rho vs sigma R Abs Dom x t L.
    unfold SubstitutionSemantics.realizes in R.
    destruct Abs as [Keys Imgs].
    assert (X : ~ In x vs).
    { intro I; rewrite (Keys x I) in L; discriminate L. }
    assert (LX : MT.match_image vs sigma x = LVar x)
      by (apply match_image_of_notin; exact X).
    simpl. rewrite LX.
    change (logical_value M rho x =
      eval_runtime M (substituted_valuation M rho (MT.match_image vs sigma)) t).
    rewrite (R x t L).
    apply (eval_runtime_occurs_agree M).
    - intros y O. simpl.
      assert (Y : ~ In y vs) by (intro I; exact (Imgs x t L y I O)).
      rewrite (match_image_of_notin vs sigma y Y). reflexivity.
    - reflexivity.
  Qed.

  (** ** Подстановка [σX] и [match_image] *)

  Definition derive_sigma (sigma : StoreImpl.t) : variable -> runtime_term :=
    fun x => match StoreImpl.lookup x sigma with
             | Some t => t
             | None => LVar x
             end.

  Lemma derive_sigma_match_image : forall vs sigma,
      (forall x t, StoreImpl.lookup x sigma = Some t -> In x vs) ->
      forall x, derive_sigma sigma x = MT.match_image vs sigma x.
  Proof.
    intros vs sigma Dom x. unfold derive_sigma, MT.match_image.
    destruct (in_dec variable_eq_dec x vs) as [I|I].
    - reflexivity.
    - destruct (StoreImpl.lookup x sigma) as [t|] eqn:E; [|reflexivity].
      exfalso; exact (I (Dom x t E)).
  Qed.

  (** [σX], прочитанная из хранилища, совпадает с [match_image], а истинность
      дерева при этих подстановках одна и та же. *)
  Lemma tree_forces_derive_sigma : forall w (rho : valuation M Empty_set)
      vs sigma x,
      (forall y t, StoreImpl.lookup y sigma = Some t -> In y vs) ->
      (tree_forces M w rho (derive_sigma sigma) x <->
       tree_forces M w rho (MT.match_image vs sigma) x).
  Proof.
    intros w rho vs sigma x Dom.
    apply (tree_forces_agree M w rho). intros v _.
    apply derive_sigma_match_image; exact Dom.
  Qed.

  (** Согласие [match_image] и тождественной подстановки на дереве, все
      вхождения которого не лежат в [vs]. *)
  Lemma tree_forces_match_image_id : forall w (rho : valuation M Empty_set)
      vs sigma x,
      MF.tree_absent vs x ->
      (tree_forces M w rho (MT.match_image vs sigma) x <->
       tree_forces M w rho (fun v => LVar v) x).
  Proof.
    intros w rho vs sigma x Abs.
    apply (tree_forces_agree M w rho). intros v O.
    apply match_image_of_notin. intro I.
    exact (Abs v I O).
  Qed.

  (** ** Главный результат: связь посылки с запросом

      Условия включают синтаксическое уравнение
      сопоставления, [dom σX ⊆ vs], свежесть [vs] в дереве запроса,
      отсутствие [vs] в хранилище подготовки и реализацию этого хранилища.
      В данной теореме они предъявлены явно; последующее следствие для
      [prepare] тоже отдельно предполагает деревья и уравнение. Никакой
      гипотезы о будущем ответе запроса не предполагается. *)

  Theorem matching_premise_link : forall B (env : environment B) s
      (S : store_normalizes (store s)) (q a' : RF.goal B) vs sigma
      (tq ta : RP.goal_tree Empty_set) w (rho : valuation M Empty_set),
    RP.inst_tree env q = Some tq ->
    RP.inst_tree env a' = Some ta ->
    (forall x t, StoreImpl.lookup x sigma = Some t -> In x vs) ->
    (forall v, In v vs -> ~ In v (MF.tree_support tq)) ->
    MF.store_absent vs (store s) ->
    SubstitutionSemantics.realizes M rho (store s) ->
    RP.tree_instance (MT.match_image vs sigma)
      (RP.tree_map_term (RP.norm_term (store s) S) ta) =
    RP.tree_map_term (RP.norm_term (store s) S) tq ->
    (forces_goal M w
       (environment_valuation M
         (substituted_valuation M rho (derive_sigma sigma)) env)
       (RT.translate_goal a') <->
     forces_goal M w (environment_valuation M rho env)
       (RT.translate_goal q)).
  Proof.
    intros B env s S q a' vs sigma tq ta w rho
      Iq Ia Dom FreshQ Abs R Hmatch.
    pose (psi := MT.match_image vs sigma).
    assert (Rpsi : SubstitutionSemantics.realizes M
        (substituted_valuation M rho psi) (store s)).
    { unfold psi. apply realizes_match_image; assumption. }
    assert (AbsTq : MF.tree_absent vs tq).
    { apply (proj2 (MF.tree_absent_iff_support vs tq)).
      intros v I J. apply (FreshQ v I). exact J. }
    assert (AbsNorm : MF.tree_absent vs
        (RP.tree_map_term (RP.norm_term (store s) S) tq)).
    { apply MF.tree_map_norm_absent; assumption. }
    assert (H1 : forces_goal M w
        (environment_valuation M
          (substituted_valuation M rho (derive_sigma sigma)) env)
        (RT.translate_goal a') <->
        tree_forces M w
          (substituted_valuation M rho (derive_sigma sigma))
          (fun v => LVar v) ta).
    { symmetry. exact (proj1 (inst_tree_forces M) B a' env ta w
        (substituted_valuation M rho (derive_sigma sigma)) Ia). }
    assert (H2 : tree_forces M w
          (substituted_valuation M rho (derive_sigma sigma))
          (fun v => LVar v) ta <->
        tree_forces M w rho (derive_sigma sigma) ta).
    { apply tree_forces_substituted. }
    assert (H3 : tree_forces M w rho (derive_sigma sigma) ta <->
        tree_forces M w rho psi ta).
    { unfold psi. apply tree_forces_derive_sigma; exact Dom. }
    assert (H4 : tree_forces M w rho psi ta <->
        tree_forces M w rho psi
          (RP.tree_map_term (RP.norm_term (store s) S) ta)).
    { symmetry. apply (tree_forces_map_norm (store s) S ta w rho psi Rpsi). }
    assert (H5 : tree_forces M w rho psi
          (RP.tree_map_term (RP.norm_term (store s) S) ta) <->
        tree_forces M w rho (fun v => LVar v)
          (RP.tree_map_term (RP.norm_term (store s) S) tq)).
    { apply (tree_holds_forces M w rho psi _ _
        (tree_holds_of_instance psi _ _ Hmatch)). }
    assert (H6 : tree_forces M w rho (fun v => LVar v)
          (RP.tree_map_term (RP.norm_term (store s) S) tq) <->
        tree_forces M w rho psi
          (RP.tree_map_term (RP.norm_term (store s) S) tq)).
    { symmetry. unfold psi.
      apply tree_forces_match_image_id; exact AbsNorm. }
    assert (H7 : tree_forces M w rho psi
          (RP.tree_map_term (RP.norm_term (store s) S) tq) <->
        tree_forces M w rho psi tq).
    { apply (tree_forces_map_norm (store s) S tq w rho psi Rpsi). }
    assert (H8 : tree_forces M w rho psi tq <->
        tree_forces M w rho (fun v => LVar v) tq).
    { unfold psi. apply tree_forces_match_image_id; exact AbsTq. }
    assert (H9 : tree_forces M w rho (fun v => LVar v) tq <->
        forces_goal M w (environment_valuation M rho env)
          (RT.translate_goal q)).
    { exact (proj1 (inst_tree_forces M) B q env tq w rho Iq). }
    exact (iff_trans H1 (iff_trans H2 (iff_trans H3 (iff_trans H4
      (iff_trans H5 (iff_trans H6 (iff_trans H7 (iff_trans H8 H9)))))))).
  Qed.

  (** ** Форма для фактического ответа запроса

      Добавляем только тот шаг, который действительно даёт исполнение:
      хранилище ответа [s'] расширяет хранилище подготовки [s]
      ([lookup_extends]), поэтому любая реализация ответа реализует и [s].
      Этим [matching_premise_link] подключается к конечному ответу
      query-поиска без какой-либо гипотезы о его устройстве. *)

  Lemma realizes_of_extends : forall (s s' : StoreImpl.t)
      (rho : valuation M Empty_set),
      lookup_extends s s' ->
      SubstitutionSemantics.realizes M rho s' ->
      SubstitutionSemantics.realizes M rho s.
  Proof.
    intros s s' rho EXT R x t L.
    apply R. apply EXT. exact L.
  Qed.

  Corollary matching_premise_link_from_answer :
    forall B (env : environment B) (s : state) (s' : StoreImpl.t)
      (S : store_normalizes (store s)) (q a' : RF.goal B) vs sigma
      (tq ta : RP.goal_tree Empty_set) w (rho : valuation M Empty_set),
    lookup_extends (store s) s' ->
    RP.inst_tree env q = Some tq ->
    RP.inst_tree env a' = Some ta ->
    (forall x t, StoreImpl.lookup x sigma = Some t -> In x vs) ->
    (forall v, In v vs -> ~ In v (MF.tree_support tq)) ->
    MF.store_absent vs (store s) ->
    SubstitutionSemantics.realizes M rho s' ->
    RP.tree_instance (MT.match_image vs sigma)
      (RP.tree_map_term (RP.norm_term (store s) S) ta) =
    RP.tree_map_term (RP.norm_term (store s) S) tq ->
    (forces_goal M w
       (environment_valuation M
         (substituted_valuation M rho (derive_sigma sigma)) env)
       (RT.translate_goal a') <->
     forces_goal M w (environment_valuation M rho env)
       (RT.translate_goal q)).
  Proof.
    intros B env s s' S q a' vs sigma tq ta w rho EXT Iq Ia Dom FreshQ Abs
      R Hmatch.
    exact (matching_premise_link B env s S q a' vs sigma tq ta w rho
      Iq Ia Dom FreshQ Abs (realizes_of_extends (store s) s' rho EXT R) Hmatch).
  Qed.

  (** ** Достижимость предпосылок: форма прямо из [prepare]

      Успешная подготовка при указанных условиях корректности входа даёт
      часть гипотез [matching_premise_link]: [dom σX ⊆ vs] —
      [prepare_sigma_domain]; отсутствие [vs] в хранилище —
      [prepare_store_absent]; свежесть [vs] в дереве запроса —
      [inst_tree_absent] из [goal_fresh_wf]/[env_fresh_of_wf] (для чего
      нужно лишь [next_id s <= fst v], что даёт [prepare_vs_above]).
      Результаты [inst_tree] для запроса и открытой посылки, а также
      уравнение их нормализованных образов после сопоставления следствие
      предполагает отдельно. Реализация [store s'] переносится на
      хранилище подготовки равенством [store s' = store s] из
      [prepare_spec]. *)

  Corollary matching_premise_link_prepare :
    forall B (env : environment B) level (s : state)
      (S : store_normalizes (store s)) (q a' : RF.goal B) n
      (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
      vs sigma (d' : RF.clause B) (s' : state)
      (tq ta : RP.goal_tree Empty_set) w (rho : valuation M Empty_set),
    RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s') ->
    fresh_state s ->
    RF.goal_wf (next_id s) level q ->
    @PureFormulas.environment_wf B (next_id s) level env ->
    RP.inst_tree env q = Some tq ->
    RP.inst_tree env a' = Some ta ->
    SubstitutionSemantics.realizes M rho (store s') ->
    RP.tree_instance (MT.match_image vs sigma)
      (RP.tree_map_term (RP.norm_term (store s) S) ta) =
    RP.tree_map_term (RP.norm_term (store s) S) tq ->
    (forces_goal M w
       (environment_valuation M
         (substituted_valuation M rho (derive_sigma sigma)) env)
       (RT.translate_goal a') <->
     forces_goal M w (environment_valuation M rho env)
       (RT.translate_goal q)).
  Proof.
    intros B env level s S q a' n a d vs sigma d' s' tq ta w rho
      P FS Wq We Iq Ia R Hmatch.
    pose proof (RP.prepare_spec B level s S env q n a d vs a' d' sigma s' P)
      as SP.
    destruct SP as [Len [ND [Next [Same _]]]].
    pose proof (MF.prepare_sigma_domain B level s S env q n a d vs a' d'
      sigma s' P) as Dom.
    pose proof (MF.prepare_store_absent B level s S env q n a d vs a' d'
      sigma s' P FS) as Abs.
    rewrite Same in Abs.
    rewrite Same in R.
    assert (Above : forall v, In v vs -> next_id s <= fst v).
    { exact (MF.prepare_vs_above B level s S env q n a d vs a' d'
        sigma s' P). }
    assert (GQ : MF.goal_fresh vs q).
    { exact (proj1 (MF.goal_fresh_wf vs) B q (next_id s) level Above Wq). }
    assert (EF : MF.env_fresh vs env).
    { exact (MF.env_fresh_of_wf vs B (next_id s) level env Above We). }
    assert (TA : MF.tree_absent vs tq).
    { exact (proj1 (MF.inst_tree_absent vs) B q GQ env tq EF Iq). }
    assert (TQ : forall v, In v vs -> ~ In v (MF.tree_support tq)).
    { intros v I J. exact (proj1 (MF.tree_absent_iff_support vs tq) TA v I J). }
    exact (matching_premise_link B env s S q a' vs sigma tq ta w rho
      Iq Ia Dom TQ Abs R Hmatch).
  Qed.

End MatchingLink.
