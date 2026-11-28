From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms HM.Declarative.HMDeclarativeTypeEncoding
  Pure.PureFormulas Unification.Unification HM.Program.HMProgram
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Constraints.HMConstraintsExtraction HM.Constraints.HMConstraintsLayout
  HM.Constraints.HMConstraintsObservation HM.Constraints.HMConstraintsCanonical
  HM.Constraints.HMConstraintsModelInduction
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  HM.Constraints.HMConstraintsWitness
  Rule.Search.Freshness.RuleSearchFreshness
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsPrincipal.

(** * Принципиальность относительно зафиксированных портов

    При одинаковых значениях портов факторизующие остатки совпадают
    на именах, захваченных их образами. За пределами этой поддержки
    остаток может меняться; это разделение нужно для инстанцирования
    схемы без изменения окружения. *)

(** Конечная поддержка образов заданных портов. *)
Definition hm_relative_support (rho : variable -> runtime_term)
    (ports : list variable) : list variable :=
  flat_map (fun x => term_logical_support (rho x)) ports.

(** Равенство одновременно инстанцированных термов отражается на каждом
    встречающемся в шаблоне логическом имени. *)
Lemma hm_relative_instance_leaf_agree : forall t rho sigma x,
  Terms.instance rho t = Terms.instance sigma t ->
  In x (term_logical_support t) -> rho x = sigma x.
Proof.
  induction t as [y|y|y|c|a IHa b IHb];
    intros rho sigma x Equal Used; simpl in *.
  - destruct Used as [E|[]]. now subst.
  - contradiction.
  - destruct y.
  - contradiction.
  - injection Equal as A B. apply in_app_or in Used as [L|R]; eauto.
Qed.

(** Модель системы сохраняется при произвольной последующей подстановке:
    равенства проверяются после одной общей композиции. *)
Lemma hm_relative_equations_postcompose : forall work rho theta,
  equations_model rho work ->
  equations_model (fun x => Terms.instance theta (rho x)) work.
Proof.
  intros work rho theta Model.
  unfold equations_model in *.
  apply Forall_forall. intros [a b] Member.
  apply Forall_forall with (x := (a, b)) in Model; [|exact Member].
  simpl in *. rewrite <- !instance_compose. now rewrite Model.
Qed.

(** Каждое имя образа используемого листа входит в поддержку полного
    инстанцированного терма. *)
Lemma hm_relative_instance_leaf_support : forall t rho x y,
  In x (term_logical_support t) ->
  In y (term_logical_support (rho x)) ->
  In y (term_logical_support (Terms.instance rho t)).
Proof.
  induction t as [z|z|z|c|a IHa b IHb];
    intros rho x y Used Leaf; simpl in *.
  - destruct Used as [E|[]]. now subst.
  - contradiction.
  - destruct z.
  - contradiction.
  - apply in_app_or in Used as [L|R]; apply in_or_app;
      [left; eapply IHa|right; eapply IHb]; eauto.
Qed.

(** Свободные листья принципиального шаблона каждого захваченного порта
    получают одинаковое значение во всех факторизующих остатках, если
    значения самих портов совпадают. *)
Lemma hm_relative_captured_agreement :
  forall ports principal delta0 delta,
  (forall x, In x ports ->
    Terms.instance delta (principal x) =
      Terms.instance delta0 (principal x)) ->
  forall u, In u (hm_relative_support principal ports) ->
    delta u = delta0 u.
Proof.
  intros ports principal delta0 delta Agree u Used.
  unfold hm_relative_support in Used.
  apply in_flat_map in Used as [x [Port Leaf]].
  eapply hm_relative_instance_leaf_agree; eauto.
Qed.

(** Образы листьев захваченных портов не содержат логических имён вне
    поддержки фактических значений этих портов. *)
Lemma hm_relative_captured_image_support :
  forall ports principal delta0 fixed,
  (forall x, In x ports ->
    Terms.instance delta0 (principal x) = fixed x) ->
  forall u v, In u (hm_relative_support principal ports) ->
    In v (term_logical_support (delta0 u)) ->
    In v (hm_relative_support fixed ports).
Proof.
  intros ports principal delta0 fixed Eq u v Used Leaf.
  unfold hm_relative_support in *.
  apply in_flat_map in Used as [x [Port InType]].
  apply in_flat_map. exists x. split; [exact Port|].
  rewrite <- (Eq x Port). eapply hm_relative_instance_leaf_support; eauto.
Qed.

(** Переименование увеличивает только идентификатор; уровни не меняются. *)
Definition hm_relative_shift (offset : nat) (x : variable) : variable :=
  (offset + fst x, snd x).

(** Инъективность действует одновременно на всех уровнях имён. *)
Lemma hm_relative_shift_injective : forall offset x y,
  hm_relative_shift offset x = hm_relative_shift offset y -> x = y.
Proof.
  intros offset [i l] [j k] Equal.
  unfold hm_relative_shift in Equal. simpl in Equal.
  injection Equal as A B. f_equal; lia.
Qed.

(** Для любого конечного множества защищённых имён выбирается один сдвиг,
    диапазон которого не пересекается с этим множеством. *)
Lemma hm_relative_shift_fresh : forall protected,
  exists offset, forall x, ~ In (hm_relative_shift offset x) protected.
Proof.
  induction protected as [|[i l] rest [offset Fresh]].
  - exists 0. simpl. auto.
  - exists (S (Nat.max i offset)). intros [j k] [Equal|Member].
    + unfold hm_relative_shift in Equal. simpl in Equal.
      injection Equal as E _. lia.
    + apply (Fresh (Nat.max i offset - offset + S j, k)).
      replace (hm_relative_shift offset
        (Nat.max i offset - offset + S j, k)) with
        (hm_relative_shift (S (Nat.max i offset)) (j, k)).
      * exact Member.
      * unfold hm_relative_shift. simpl. f_equal. lia.
Qed.

(** Листья захваченных портов получают фактический остаток, остальные
    переносятся инъективным сдвигом без изменения уровня. *)
Definition hm_relative_theta (used : list variable) (offset : nat)
    (delta0 : variable -> runtime_term) (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x used
  then delta0 x else LVar (hm_relative_shift offset x).

(** Остаток сохраняет защищённые имена и обращает сдвиг на его диапазоне;
    за пределами обоих множеств он тождественен. *)
Definition hm_relative_residual (protected : list variable) (offset : nat)
    (delta : variable -> runtime_term) (x : variable) : runtime_term :=
  if in_dec variable_eq_dec x protected then LVar x
  else if Nat.leb offset (fst x)
       then delta (fst x - offset, snd x)
       else LVar x.

(** Построенный сдвиг сохраняет допустимость подстановки на каждом уровне. *)
Lemma hm_relative_theta_scoped : forall used offset delta0,
  scoped_instance delta0 ->
  scoped_instance (hm_relative_theta used offset delta0).
Proof.
  intros used offset delta0 Scoped x. unfold hm_relative_theta.
  destruct (in_dec variable_eq_dec x used); [apply Scoped|].
  unfold hm_relative_shift. simpl. lia.
Qed.

(** Обратное переименование сохраняет уровни и не влияет на допустимость
    полученного остатка, в том числе на именах вне диапазона сдвига. *)
Lemma hm_relative_residual_scoped : forall protected offset delta,
  scoped_instance delta ->
  scoped_instance (hm_relative_residual protected offset delta).
Proof.
  intros protected offset delta Scoped [i l].
  unfold hm_relative_residual. simpl.
  destruct (in_dec variable_eq_dec (i, l) protected).
  - simpl. lia.
  - destruct (Nat.leb offset i).
    + exact (Scoped (i - offset, l)).
    + simpl; lia.
Qed.

(** Защищённый конечный носитель фиксируется остатком буквально. *)
Lemma hm_relative_residual_fixed : forall protected offset delta t,
  (forall x, In x (term_logical_support t) -> In x protected) ->
  Terms.instance (hm_relative_residual protected offset delta) t = t.
Proof.
  intros protected offset delta t Cover.
  transitivity (Terms.instance (fun x => LVar x) t).
  - apply hm_fact_instance_support. intros x Used.
    unfold hm_relative_residual.
    destruct (in_dec variable_eq_dec x protected); [reflexivity|].
    exfalso. apply n, Cover, Used.
  - apply instance_identity.
Qed.

(** На незахваченных параметрах остаток обращает именно тот сдвиг, который
    использовался при построении относительного принципиального решения. *)
Lemma hm_relative_residual_shift : forall protected offset delta x,
  ~ In (hm_relative_shift offset x) protected ->
  hm_relative_residual protected offset delta (hm_relative_shift offset x) =
    delta x.
Proof.
  intros protected offset delta [i l] Fresh.
  unfold hm_relative_residual, hm_relative_shift in *. simpl in *.
  destruct (in_dec variable_eq_dec (offset + i, l) protected); [contradiction|].
  assert (E : Nat.leb offset (offset + i) = true) by (apply Nat.leb_le; lia).
  rewrite E. f_equal. f_equal. lia.
Qed.

(** На захваченных листьях образы остатка сортированы: каждый из них
    встречается в сортированном фактическом типе соответствующего порта. *)
Lemma hm_relative_theta_sorted : forall ports principal delta0 bound offset,
  (forall x, In x ports -> fst x < bound) ->
  (forall x, fst x < bound ->
    hm_type_code (fun _ => False) (principal x)) ->
  (forall x, In x ports ->
    hm_type_code (fun _ => False) (Terms.instance delta0 (principal x))) ->
  forall u,
    hm_type_code (fun _ => False)
      (hm_relative_theta (hm_relative_support principal ports) offset delta0 u).
Proof.
  intros ports principal delta0 bound offset Old Sorted Images u.
  unfold hm_relative_theta.
  destruct (in_dec variable_eq_dec u (hm_relative_support principal ports))
    as [Used|Unused].
  - unfold hm_relative_support in Used.
    apply in_flat_map in Used as [x [Port Leaf]].
    eapply hm_type_code_instance_reflect.
    + apply Sorted, Old, Port.
    + now apply Images.
    + apply runtime_support_occurs. exact Leaf.
  - constructor.
Qed.

(** Относительная факторизация для произвольного семейства моделей.
    На листьях захваченных портов специализация [theta] берёт образы
    из выбранного остатка, а остальные листья сдвигает за пределы
    поддержки закреплённых значений. Любая модель с теми же значениями
    портов имеет такой же остаток на захваченных листьях. Её новый
    остаток фиксирует закреплённые значения и обращает сдвиг, обеспечивая
    факторизацию на всех уровнях для идентификаторов ниже границы. *)
Theorem hm_relative_principal_factor :
  forall (models : (variable -> runtime_term) -> Prop)
    ports principal fixed delta0 bound,
  scoped_instance principal -> scoped_instance delta0 ->
  (forall x, In x ports -> fst x < bound) ->
  (forall x, fst x < bound ->
    hm_type_code (fun _ => False) (principal x)) ->
  (forall x, In x ports ->
    Terms.instance delta0 (principal x) = fixed x) ->
  (forall x, In x ports -> hm_type_code (fun _ => False) (fixed x)) ->
  (forall model, models model -> scoped_instance model ->
    exists delta, scoped_instance delta /\
      forall x, fst x < bound ->
        model x = Terms.instance delta (principal x)) ->
  exists theta,
    scoped_instance theta /\
    (forall u, hm_type_code (fun _ => False) (theta u)) /\
    (forall x, In x ports ->
      Terms.instance theta (principal x) = fixed x) /\
    (forall model, models model -> scoped_instance model ->
      (forall x, In x ports -> model x = fixed x) ->
      exists epsilon, scoped_instance epsilon /\
        forall x, fst x < bound ->
          model x = Terms.instance epsilon
            (Terms.instance theta (principal x))).
Proof.
  intros models ports principal fixed delta0 bound PrincipalScoped DeltaScoped
    Old Sorted Fixed FixedSorted Principal.
  set (used := hm_relative_support principal ports).
  set (protected := hm_relative_support fixed ports).
  destruct (hm_relative_shift_fresh protected) as [offset Fresh].
  exists (hm_relative_theta used offset delta0).
  split; [now apply hm_relative_theta_scoped|].
  split.
  - unfold used. eapply hm_relative_theta_sorted; eauto.
    intros x Port. rewrite (Fixed x Port). now apply FixedSorted.
  - split.
    + intros x Port. rewrite <- (Fixed x Port).
      apply hm_fact_instance_support. intros u Leaf.
      unfold hm_relative_theta.
      destruct (in_dec variable_eq_dec u used) as [InUsed|NotUsed]; auto.
      exfalso. apply NotUsed. unfold used, hm_relative_support.
      apply in_flat_map. exists x. auto.
    + intros model Model ModelScoped Matches.
      destruct (Principal model Model ModelScoped) as [delta [Delta Factor]].
      assert (Agree : forall u, In u used -> delta u = delta0 u).
      { unfold used. eapply hm_relative_captured_agreement.
        intros x Port. rewrite <- (Factor x (Old x Port)).
        now rewrite Matches, Fixed. }
      assert (ImageSupport : forall u v, In u used ->
        In v (term_logical_support (delta0 u)) -> In v protected).
      { unfold used, protected. eapply hm_relative_captured_image_support.
        exact Fixed. }
      exists (hm_relative_residual protected offset delta).
      split; [now apply hm_relative_residual_scoped|].
      intros x X. rewrite (Factor x X), instance_compose.
      symmetry. apply hm_fact_instance_support. intros u Leaf.
      unfold hm_relative_theta.
      destruct (in_dec variable_eq_dec u used) as [InUsed|NotUsed].
      * rewrite (Agree u InUsed).
        apply hm_relative_residual_fixed. intros v V.
        now apply (ImageSupport u v InUsed).
      * simpl. now apply hm_relative_residual_shift.
Qed.

(** Принципиальное решение конечной системы можно специализировать на
    произвольное конечное множество захваченных портов без потери
    относительной принципиальности. Зафиксированная модель и все другие
    модели могут содержать несортированные образы вне портов.

    Итоговая модель типизирована на всей старой области, буквально совпадает
    с заданной моделью на портах, решает исходную систему и факторизует
    каждую scoped-модель системы с теми же значениями портов. *)
Theorem hm_relative_equations_principal :
  forall work ports sigma fixed bound,
  scoped_instance sigma -> equations_model sigma work ->
  (forall x, fst x < bound ->
    hm_type_code (fun _ => False) (sigma x)) ->
  (forall x, In x ports -> fst x < bound) ->
  scoped_instance fixed -> equations_model fixed work ->
  (forall x, In x ports -> hm_type_code (fun _ => False) (fixed x)) ->
  (forall model, scoped_instance model -> equations_model model work ->
    exists delta, scoped_instance delta /\
      forall x, fst x < bound ->
        model x = Terms.instance delta (sigma x)) ->
  exists pi,
    scoped_instance pi /\ equations_model pi work /\
    (forall x, fst x < bound ->
      hm_type_code (fun _ => False) (pi x)) /\
    (forall x, In x ports -> pi x = fixed x) /\
    (forall model, scoped_instance model -> equations_model model work ->
      (forall x, In x ports -> model x = fixed x) ->
      exists epsilon, scoped_instance epsilon /\
        forall x, fst x < bound ->
          model x = Terms.instance epsilon (pi x)).
Proof.
  intros work ports sigma fixed bound SigmaScoped SigmaModel Sorted Old
    FixedScoped FixedModel FixedSorted Principal.
  destruct (Principal fixed FixedScoped FixedModel) as [delta0 [D0 Factor0]].
  assert (OnPorts : forall x, In x ports ->
    Terms.instance delta0 (sigma x) = fixed x).
  { intros x X. symmetry. now apply Factor0, Old. }
  destruct (hm_relative_principal_factor
    (fun model => equations_model model work) ports sigma fixed delta0 bound
    SigmaScoped D0 Old Sorted OnPorts FixedSorted
    ltac:(intros model M S; now apply Principal))
    as [theta [Theta [ThetaSorted [Ports Universal]]]].
  exists (fun x => Terms.instance theta (sigma x)).
  split; [now apply scoped_instance_compose|].
  split; [now apply hm_relative_equations_postcompose|].
  split.
  - intros x X. eapply hm_type_code_instance; [now apply Sorted|].
    intros u _. apply ThetaSorted.
  - split; [exact Ports|].
    intros model S M Agree. now apply Universal.
Qed.

(** Конечный список портов всегда помещается ниже одной числовой границы,
    независимо от их уровней. *)
Lemma hm_relative_ports_bound : forall (ports : list variable),
  exists bound, forall x, In x ports -> fst x < bound.
Proof.
  induction ports as [|[i l] ports [bound Bound]].
  - exists 0. intros x [].
  - exists (S (Nat.max i bound)). intros x [Equal|Member].
    + subst x. simpl. lia.
    + specialize (Bound x Member). lia.
Qed.

(** Для любой совместной системы сортированных уравнений и любых конечных
    сортированных захваченных значений строится относительное
    принципиальное решение непосредственно из пустого хранилища.
    Другим моделям не навязывается сортировка вне захваченных портов. *)
Theorem hm_relative_empty_store_principal :
  forall work ports fixed,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  scoped_instance fixed -> equations_model fixed work ->
  (forall x, In x ports -> hm_type_code (fun _ => False) (fixed x)) ->
  exists bound pi,
    scoped_instance pi /\ equations_model pi work /\
    (forall x, In x ports -> fst x < bound /\ pi x = fixed x) /\
    (forall x, fst x < bound -> hm_type_code (fun _ => False) (pi x)) /\
    (forall model, scoped_instance model -> equations_model model work ->
      (forall x, In x ports -> model x = fixed x) ->
      exists epsilon, scoped_instance epsilon /\
        forall x, fst x < bound ->
          model x = Terms.instance epsilon (pi x)).
Proof.
  intros work ports fixed Work Scoped Model FixedSorted.
  destruct (hm_relative_ports_bound ports) as [base Below].
  destruct (hm_decl_empty_store_sorted_principal work base Work
    ltac:(exists fixed; auto))
    as [bound [out [sigma [Above [_ [SigmaScoped [SigmaModel
      [SigmaSorted Principal]]]]]]]].
  assert (Old : forall x, In x ports -> fst x < bound).
  { intros x X. specialize (Below x X). lia. }
  assert (Factor : forall model, scoped_instance model ->
    equations_model model work -> exists delta, scoped_instance delta /\
      forall x, fst x < bound ->
        model x = Terms.instance delta (sigma x)).
  { intros model S M. destruct (Principal model S M) as [d [D [_ F]]].
    exists d. auto. }
  destruct (hm_relative_equations_principal work ports sigma fixed bound
    SigmaScoped SigmaModel SigmaSorted Old Scoped Model FixedSorted Factor)
    as [pi [PiScoped [PiModel [PiSorted [PiFixed Relative]]]]].
  exists bound, pi. split; [exact PiScoped|]. split; [exact PiModel|].
  split.
  - intros x X. split; [now apply Old|now apply PiFixed].
  - split; assumption.
Qed.

(** Действительный ранговый вывод даёт совместную модель [W] и поэтому
    относительное принципиальное решение, фиксирующее старые захваченные
    порты исходной оценки. Модель и свежие свидетели извлекаются из вывода,
    а не постулируются как декларативное свидетельство. *)
Theorem hm_relative_ranked_layout_principal :
  forall source h r proof_bound level rho names frames local e target start out
    ports,
  scoped_instance rho ->
  hm_observed_stack rho names frames local ->
  hm_lexical_stack names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  ids_below start target ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names names) (Terms.instance rho target))) ->
  hm_layout_expr frames e target start level out ->
  hm_type_code (fun _ => False) target ->
  (forall x, In x ports -> fst x < start) ->
  (forall x, In x ports -> hm_type_code (fun _ => False) (rho x)) ->
  exists bound pi,
    scoped_instance pi /\ equations_model pi (hm_layout_work out) /\
    (forall x, In x ports -> fst x < bound /\ pi x = rho x) /\
    (forall x, fst x < bound -> hm_type_code (fun _ => False) (pi x)) /\
    (forall model, scoped_instance model ->
      equations_model model (hm_layout_work out) ->
      (forall x, In x ports -> model x = rho x) ->
      exists epsilon, scoped_instance epsilon /\
        forall x, fst x < bound ->
          model x = Terms.instance epsilon (pi x)).
Proof.
  intros source h r proof_bound level rho names frames local e target start out
    ports Scoped Stack Lexical Linear Frames Ground TargetBound FrameBound
    Derivation Layout TargetSorted Old Sorted.
  destruct (hm_observed_canonical_layout_model source h r proof_bound level rho
    names frames local e target start out Scoped Stack Lexical Linear Ground
    TargetBound FrameBound Derivation Layout)
    as [table [_ [_ [ExtendedScoped [Same [_ Model]]]]]].
  assert (Agree : forall x, In x ports ->
    hm_constraint_extend table rho x = rho x).
  { intros x X. apply Same, Old, X. }
  assert (Work : Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) (hm_layout_work out)).
  { eapply hm_decl_layout_sorted; eauto. }
  destruct (hm_relative_empty_store_principal (hm_layout_work out) ports
    (hm_constraint_extend table rho) Work ExtendedScoped Model
    ltac:(intros x X; rewrite (Agree x X); now apply Sorted))
    as [bound [pi [S [P [Ports [Types Relative]]]]]].
  exists bound, pi. split; [exact S|]. split; [exact P|].
  split.
  - intros x X. destruct (Ports x X) as [B E].
    split; [exact B|]. now rewrite E, Agree.
  - split; [exact Types|].
    intros model MScoped MModel Matches.
    apply Relative; auto. intros x X. rewrite Agree by exact X.
    now apply Matches.
Qed.
