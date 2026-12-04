From Stdlib Require Import List Bool Arith.
Import ListNotations.
Require Import Terms Pure.PureFormulas HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.HMDeclarativeContext
  HM.Declarative.HMDeclarativeContextPoly
  HM.Cover.HMCoverOpening
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Symbolic.RuleReductionSymbolicOpening
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization.

Module SG := RulePreparationSymbolicGeneralization.
Module RD := RulePreparationDerive.

(** * Экземпляры обобщения и поддержка лексического контекста

    Инстанцирование [Gen] изменяет только обобщённые имена. На стороне
    FOHH это выражается подстановкой, неподвижной на свободных именах
    представленного Γ; допустимость её образов в конкретном мире —
    отдельное условие. *)

(** ** Конечное декодирование и реализация экземпляра [Gen] *)

(** Поиск обратного имени только на конечном наборе; вне него результат
    не используется и может быть неопределён. *)
Definition hm_decl_decode_finite (names : nat -> variable)
    (vars : list nat) (v : variable) : option nat :=
  find (fun x => if variable_eq_dec (names x) v then true else false) vars.

(** На заданном конечном наборе инъективный код имеет вычислимый обратный
    образ; повторения в списке не мешают. *)
Lemma hm_decl_decode_finite_spec : forall names vars x,
  (forall a b, names a = names b -> a = b) ->
  In x vars -> hm_decl_decode_finite names vars (names x) = Some x.
Proof.
  intros names vars. induction vars as [|y ys IH]; intros x Inject InX;
    simpl in InX; [contradiction|].
  unfold hm_decl_decode_finite in *. simpl.
  destruct (variable_eq_dec (names y) (names x)) as [Same|Different].
  - apply Inject in Same. now subst y.
  - apply IH; [exact Inject|].
    destruct InX as [E|InX]; [subst y; contradiction|exact InX].
Qed.

(** Каждый декларативный экземпляр [Gen] реализуется подстановкой на
    коде типа, которая поточечно фиксирует свободные имена окружения.
    Равенство поддержек учитывает произвольные полиморфные кадры.
    Допустимость по уровням здесь не утверждается. *)
Theorem hm_decl_Gen_instance_context_bridge :
  forall names g keys ctx t u,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  instance (Gen g t) u ->
  exists rho,
    Terms.subst_logical rho (encode_type names t) = encode_type names u /\
    (forall x, In x (env_fv g) -> rho (names x) = LVar (names x)) /\
    SG.symbolic_context_support rho ctx =
      SG.symbolic_context_support (fun v => LVar v) ctx.
Proof.
  intros names g keys ctx t u Inject Rep [theta E].
  set (decode := hm_decl_decode_finite names (type_fv t ++ env_fv g)).
  assert (Decode : forall x, In x (type_fv t ++ env_fv g) ->
    decode (names x) = Some x).
  { intros x X. unfold decode. now apply hm_decl_decode_finite_spec. }
  exists (encode_substitution names decode (gen_vars g t) theta).
  assert (Fixed : forall x, In x (env_fv g) ->
    encode_substitution names decode (gen_vars g t) theta (names x) =
      LVar (names x)).
  { intros x Env. unfold encode_substitution.
    rewrite Decode by (apply in_or_app; auto).
    destruct (existsb (Nat.eqb x) (gen_vars g t)) eqn:B; [|reflexivity].
    apply existsb_nat_eqb_spec, gen_vars_spec in B. tauto. }
  split.
  - rewrite (encode_type_instance_agree names t (gen_vars g t) theta
      (encode_substitution names decode (gen_vars g t) theta)).
    + unfold instantiate in E. simpl in E. now rewrite E.
    + intros x X. unfold encode_substitution.
      rewrite Decode by (apply in_or_app; auto). simpl.
      destruct (existsb (Nat.eqb x) (gen_vars g t));
        destruct (subst_lookup x theta); reflexivity.
  - split; [exact Fixed|].
    rewrite (hm_decl_context_support_images names _ g keys ctx Inject Rep).
    rewrite (hm_decl_context_support_images names _ g keys ctx Inject Rep).
    generalize (env_fv g) Fixed. intros xs.
    induction xs as [|x xs IH]; intros F; simpl; [reflexivity|].
    rewrite F by now left. simpl. f_equal.
    apply IH. intros y Y. apply F. now right.
Qed.

(** ** Типовые свидетели и раскрытие кадра схемы *)

(** Если связанное имя не встречается в теле, достаточно константы;
    остальные свидетели вычисляются из экземпляра под общей оценкой. *)
Definition hm_decl_local_witness names (decode : variable -> option nat)
    body bound theta rho v :=
  match decode v with
  | Some x =>
      if in_dec Nat.eq_dec x (type_fv body) then
        Terms.subst_logical rho
          (encode_type names (instantiate_type bound theta (TVar x)))
      else Cst 0
  | None => Cst 0
  end.

(** Поточечное согласие на именах типа достаточно для согласия его кода. *)
Lemma hm_decl_encode_type_instance_ext :
  forall t names rho sigma,
  (forall x, In x (type_fv t) -> rho (names x) = sigma (names x)) ->
  Terms.subst_logical rho (encode_type names t) =
  Terms.subst_logical sigma (encode_type names t).
Proof.
  induction t; intros names rho sigma Agree; simpl in *; try reflexivity.
  - apply Agree. now left.
  - unfold tarrow; simpl. f_equal; f_equal;
      [apply IHt1|apply IHt2]; intros x X; apply Agree;
      apply in_or_app; auto.
  - unfold tpair; simpl. f_equal; f_equal;
      [apply IHt1|apply IHt2]; intros x X; apply Agree;
      apply in_or_app; auto.
Qed.

(** Допустимость результата инстанцирования ограничивает каждый образ
    реально встречающейся переменной исходного типа. *)
Lemma hm_decl_instance_image_proof_term :
  forall t names bound theta rho n level x,
  In x (type_fv t) ->
  runtime_term_wf n level
    (Terms.subst_logical rho (encode_type names (instantiate_type bound theta t))) ->
  runtime_term_wf n level
    (Terms.subst_logical rho
      (encode_type names (instantiate_type bound theta (TVar x)))).
Proof.
  induction t; intros names bound theta rho lim level x Occ Valid; simpl in Occ.
  - destruct Occ as [E|[]]. now subst x.
  - contradiction.
  - contradiction.
  - apply in_app_iff in Occ. simpl in Valid.
    unfold tarrow, runtime_term_wf in Valid. simpl in Valid.
    rewrite !ids_below_pair in Valid.
    destruct Occ as [Occ|Occ].
    + eapply IHt1; [exact Occ|]. unfold runtime_term_wf. tauto.
    + eapply IHt2; [exact Occ|]. unfold runtime_term_wf. tauto.
  - apply in_app_iff in Occ. simpl in Valid.
    unfold tpair, runtime_term_wf in Valid. simpl in Valid.
    rewrite !ids_below_pair in Valid.
    destruct Occ as [Occ|Occ].
    + eapply IHt1; [exact Occ|]. unfold runtime_term_wf. tauto.
    + eapply IHt2; [exact Occ|]. unfold runtime_term_wf. tauto.
Qed.

(** Конечный вектор экземпляра сохраняет текущую границу мира. Подстановка
    в свободных именах равна общей оценке, а на кванторах — свидетелям. *)
Theorem hm_decl_instance_witness_vector :
  forall names decode s t rho n level,
  (forall x, In x (scheme_bound s ++ type_fv (scheme_body s)) ->
    decode (names x) = Some x) ->
  instance s t ->
  runtime_term_wf n level (Terms.subst_logical rho (encode_type names t)) ->
  exists ws,
    length ws = length (scheme_bound s) /\
    Forall (runtime_term_wf n level) ws /\
    Terms.subst_logical
      (fun v =>
        if in_dec variable_eq_dec v (map names (scheme_bound s)) then
          RuleDerivedWitnesses.quantified_witness_assignment
            (map names (scheme_bound s)) ws v
        else rho v)
      (encode_type names (scheme_body s)) =
    Terms.subst_logical rho (encode_type names t).
Proof.
  intros names decode s t rho n level Decode [theta E] Valid.
  set (bound := scheme_bound s).
  set (body := scheme_body s).
  set (f := hm_decl_local_witness names decode body bound theta rho).
  set (ws := map f (map names bound)).
  exists ws. split.
  - unfold ws. now rewrite !length_map.
  - split.
    + unfold ws. apply Forall_forall. intros w W.
      apply in_map_iff in W as [v [<- V]].
      apply in_map_iff in V as [x [<- X]].
      unfold f, hm_decl_local_witness.
      rewrite Decode by (unfold bound in X; apply in_or_app; auto).
      destruct (in_dec Nat.eq_dec x (type_fv body)) as [Occurs|Absent].
      * apply (hm_decl_instance_image_proof_term body names bound theta rho
          n level x Occurs).
        unfold body, bound. unfold instantiate in E. now rewrite E.
      * unfold runtime_term_wf, ids_below. simpl. split; [intros; inversion H|auto].
    + unfold instantiate in E.
      change (instantiate_type bound theta body = t) in E.
      assert (Code :
        Terms.subst_logical (encode_substitution names decode bound theta)
          (encode_type names body) =
        encode_type names (instantiate_type bound theta body)).
      { apply encode_type_instance_agree. intros x X.
        unfold encode_substitution.
        rewrite Decode by (unfold body in X; apply in_or_app; auto).
        simpl. destruct (existsb (Nat.eqb x) bound);
          destruct (subst_lookup x theta); reflexivity. }
      rewrite <- E, <- Code.
      rewrite subst_logical_compose.
      apply hm_decl_encode_type_instance_ext. intros x Occurs.
      destruct (in_dec variable_eq_dec (names x) (map names bound))
        as [InBound|OutBound].
      * unfold ws.
        rewrite symbolic_quantified_assignment_map by exact InBound.
        unfold f, hm_decl_local_witness.
        rewrite Decode by (unfold body in Occurs; apply in_or_app; auto).
        destruct (in_dec Nat.eq_dec x (type_fv body)); [|contradiction].
        unfold encode_substitution.
        rewrite Decode by (unfold body in Occurs; apply in_or_app; auto).
        simpl. destruct (existsb (Nat.eqb x) bound);
          destruct (subst_lookup x theta); reflexivity.
      * unfold encode_substitution.
        rewrite Decode by (unfold body in Occurs; apply in_or_app; auto).
        destruct (existsb (Nat.eqb x) bound) eqn:B.
        -- apply existsb_nat_eqb_spec in B. exfalso.
           apply OutBound. now apply in_map.
        -- simpl. reflexivity.
Qed.

(** Инъективное кодирование сохраняет отсутствие повторов кванторов. *)
Lemma hm_decl_bound_codes_nodup :
  forall (names : nat -> variable) (decode : variable -> option nat) xs,
  (forall x, In x xs -> decode (names x) = Some x) ->
  NoDup xs -> NoDup (map names xs).
Proof.
  intros names decode xs Decode Unique. induction Unique; simpl; constructor.
  - intros InCode. apply in_map_iff in InCode as [y [Eq InY]].
    apply H. assert (decode (names y) = decode (names x)) by now rewrite Eq.
    rewrite (Decode y), (Decode x) in H0 by (simpl; auto).
    inversion H0. now subst y.
  - apply IHUnique. intros y Y. apply Decode. simpl; auto.
Qed.

(** Настоящая обратная цепочка кадра схемы раскрывается построенным
    вектором в том же мире и выдаёт код декларативного экземпляра.
    Вывод правой части [let] эта лемма не предполагает и не строит. *)
Theorem hm_decl_instance_binding_back :
  forall names decode s t rho n level ctx key,
  (forall x, In x (scheme_bound s ++ type_fv (scheme_body s)) ->
    decode (names x) = Some x) ->
  instance s t ->
  runtime_term_wf n level (Terms.subst_logical rho (encode_type names t)) ->
  exists ws,
    length ws = length (scheme_bound s) /\
    Forall (runtime_term_wf n level) ws /\
    ranked_uniform_back (length ws) 0 n level ctx Empty_set closed_environment
      (marked_solution_clause rho
        (marked_translate_clause
          (RD.close_many (map names (scheme_bound s))
            (binding_fact (Terms.EVar key)
              (lift_runtime (encode_type names (scheme_body s)))))))
      hm_binding
      (Con (Terms.EVar key) (Terms.subst_logical rho (encode_type names t))).
Proof.
  intros names decode s t rho n level ctx key Decode Inst Valid.
  destruct (hm_decl_instance_witness_vector names decode s t rho n level
    Decode Inst Valid) as [ws [Length [Well Equal]]].
  exists ws. repeat split; try assumption.
  pose proof (hm_cover_close_many_atomic_back
    (map names (scheme_bound s)) ws n level ctx Empty_set closed_environment
    (Con (Terms.EVar key) (lift_runtime (encode_type names (scheme_body s))))
    hm_binding rho) as Back.
  assert (Unique : NoDup (map names (scheme_bound s))).
  { apply (hm_decl_bound_codes_nodup names decode).
    - intros x X. apply Decode. apply in_or_app. now left.
    - apply scheme_bound_nodup. }
  specialize (Back Unique ltac:(now rewrite length_map) Well).
  cbn [solution_term instantiate] in Back.
  rewrite solution_term_lift_runtime in Back.
  cbn [Terms.apply_bound_env] in Back.
  rewrite apply_bound_env_lift_runtime in Back.
  now rewrite Equal in Back.
Qed.

(** Вектор строится для любого инъективного кодирования имён без
    предположения о глобальном обратном отображении. *)
Corollary hm_decl_instance_witness_vector_injective :
  forall names s t rho n level,
  (forall x y, names x = names y -> x = y) ->
  instance s t ->
  runtime_term_wf n level (Terms.subst_logical rho (encode_type names t)) ->
  exists ws,
    length ws = length (scheme_bound s) /\
    Forall (runtime_term_wf n level) ws /\
    Terms.subst_logical
      (fun v =>
        if in_dec variable_eq_dec v (map names (scheme_bound s)) then
          RuleDerivedWitnesses.quantified_witness_assignment
            (map names (scheme_bound s)) ws v
        else rho v)
      (encode_type names (scheme_body s)) =
    Terms.subst_logical rho (encode_type names t).
Proof.
  intros names s t rho n level Inject Inst Valid.
  eapply (hm_decl_instance_witness_vector names
    (hm_decl_decode_finite names
      (scheme_bound s ++ type_fv (scheme_body s)))).
  - intros x X. now apply hm_decl_decode_finite_spec.
  - exact Inst.
  - exact Valid.
Qed.

(** Инъективность кодирования достаточна и для фактической обратной
    цепочки; глобальная обратимость отображения имён не требуется. *)
Corollary hm_decl_instance_binding_back_injective :
  forall names s t rho n level ctx key,
  (forall x y, names x = names y -> x = y) ->
  instance s t ->
  runtime_term_wf n level (Terms.subst_logical rho (encode_type names t)) ->
  exists ws,
    length ws = length (scheme_bound s) /\
    Forall (runtime_term_wf n level) ws /\
    ranked_uniform_back (length ws) 0 n level ctx Empty_set closed_environment
      (marked_solution_clause rho
        (marked_translate_clause
          (RD.close_many (map names (scheme_bound s))
            (binding_fact (Terms.EVar key)
              (lift_runtime (encode_type names (scheme_body s)))))))
      hm_binding
      (Con (Terms.EVar key) (Terms.subst_logical rho (encode_type names t))).
Proof.
  intros names s t rho n level ctx key Inject Inst Valid.
  eapply (hm_decl_instance_binding_back names
    (hm_decl_decode_finite names
      (scheme_bound s ++ type_fv (scheme_body s)))).
  - intros x X. now apply hm_decl_decode_finite_spec.
  - exact Inst.
  - exact Valid.
Qed.

(** ** Точный список кванторов и код обобщённого кадра *)

(** Удаление повторов коммутирует с инъективным кодированием, сохраняя
    именно порядок, выбранный стандартной функцией [nodup]. *)
Lemma hm_decl_nodup_map : forall names xs,
  (forall x y, names x = names y -> x = y) ->
  nodup variable_eq_dec (map names xs) = map names (nodup Nat.eq_dec xs).
Proof.
  intros names xs. induction xs as [|x xs IH]; intros Inject; simpl; auto.
  destruct (in_dec variable_eq_dec (names x) (map names xs)) as [A|A];
    destruct (in_dec Nat.eq_dec x xs) as [B|B]; simpl.
  - apply IH. exact Inject.
  - exfalso. apply B. apply in_map_iff in A as [y [E Y]].
    apply Inject in E. now subst y.
  - exfalso. apply A. now apply in_map.
  - now rewrite IH.
Qed.

(** Вычитание кодированной поддержки окружения сохраняет исходный порядок
    переменных типа, в том числе повторения. *)
Lemma hm_decl_list_minus_map : forall names xs ys,
  (forall x y, names x = names y -> x = y) ->
  RD.list_minus (map names xs) (map names ys) =
    map names
      (filter (fun x => negb (existsb (Nat.eqb x) ys)) xs).
Proof.
  intros names xs ys Inject. induction xs as [|x xs IH]; simpl; auto.
  unfold Utils.list_minus in *. simpl in *.
  destruct (in_dec variable_eq_dec (names x) (map names ys)) as [A|A];
    destruct (existsb (Nat.eqb x) ys) eqn:B; simpl in *.
  - exact IH.
  - apply in_map_iff in A as [y [E Y]]. apply Inject in E. subst y.
    apply existsb_nat_eqb_spec in Y. congruence.
  - apply existsb_nat_eqb_spec in B. exfalso. apply A. now apply in_map.
  - now rewrite IH.
Qed.

(** В полном старом контексте, включая статическую программу, буквальный
    список кванторов символического [let] совпадает с кодом [Gen].
    Условие переименования охватывает только переменные типа и окружения;
    совпадение списков сохраняет порядок, а не только множество имён. *)
Theorem hm_decl_generalization_quantified_exact :
  forall names renamed mu g keys ctx t,
  (forall x y, names x = names y -> x = y) ->
  (forall x y, renamed x = renamed y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  (forall x, In x (type_fv t) -> mu (names x) = LVar (renamed x)) ->
  (forall x, In x (env_fv g) -> mu (names x) = LVar (renamed x)) ->
  nodup variable_eq_dec
    (RD.list_minus
      (term_logical_support (Terms.subst_logical mu (encode_type names t)))
      (SG.symbolic_context_support mu (ctx ++ hm_context))) =
  map renamed (scheme_bound (Gen g t)).
Proof.
  intros names renamed mu g keys ctx t InjectNames InjectRenamed Rep Typ Env.
  rewrite hm_decl_context_with_base_support.
  rewrite (hm_decl_context_support_renamed names renamed mu g keys ctx
    InjectNames Rep Env).
  rewrite (hm_decl_type_solution_support names renamed mu t Typ).
  rewrite hm_decl_list_minus_map by exact InjectRenamed.
  rewrite hm_decl_nodup_map by exact InjectRenamed.
  reflexivity.
Qed.

(** Переименование всех встречающихся типовых переменных коммутирует
    с кодированием типа, без равенства функций оценок. *)
Lemma hm_decl_encode_type_renamed :
  forall t names renamed mu,
  (forall x, In x (type_fv t) -> mu (names x) = LVar (renamed x)) ->
  Terms.subst_logical mu (encode_type names t) = encode_type renamed t.
Proof.
  induction t; intros names renamed mu Agree; simpl in *; try reflexivity.
  - apply Agree. now left.
  - unfold tarrow; simpl. f_equal; f_equal;
      [apply IHt1|apply IHt2]; intros x X; apply Agree;
      apply in_or_app; auto.
  - unfold tpair; simpl. f_equal; f_equal;
      [apply IHt1|apply IHt2]; intros x X; apply Agree;
      apply in_or_app; auto.
Qed.

(** Синтаксическая голова фактической производной [let] буквально равна
    закрытию кодированного [Gen]; одновременно фиксируется поддержка
    всего старого контекста. Ключ может быть произвольным термом нужного
    индекса, в частности связанным ключом фактического правила. *)
Theorem hm_decl_generalization_frame_exact :
  forall names renamed mu g keys ctx t B (key : term B),
  (forall x y, names x = names y -> x = y) ->
  (forall x y, renamed x = renamed y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  (forall x, In x (type_fv t) -> mu (names x) = LVar (renamed x)) ->
  (forall x, In x (env_fv g) -> mu (names x) = LVar (renamed x)) ->
  let quantified := nodup variable_eq_dec
    (RD.list_minus
      (term_logical_support (Terms.subst_logical mu (encode_type names t)))
      (SG.symbolic_context_support mu (ctx ++ hm_context))) in
  RD.close_many quantified
    (binding_fact key
      (lift_runtime (Terms.subst_logical mu (encode_type names t)))) =
  RD.close_many (map renamed (scheme_bound (Gen g t)))
    (binding_fact key (lift_runtime (encode_type renamed t))) /\
  SG.symbolic_context_support mu (ctx ++ hm_context) =
    map renamed (env_fv g).
Proof.
  intros names renamed mu g keys ctx t B key
    InjectNames InjectRenamed Rep Typ Env.
  cbn zeta. split.
  - rewrite (hm_decl_generalization_quantified_exact names renamed mu
      g keys ctx t InjectNames InjectRenamed Rep Typ Env).
    now rewrite (hm_decl_encode_type_renamed t names renamed mu Typ).
  - rewrite hm_decl_context_with_base_support.
    now apply (hm_decl_context_support_renamed names renamed mu g keys ctx).
Qed.

(** ** Неподвижность старого контекста при открытии обобщения *)

(** Локальные свидетели перекрывают только явно закрытые имена; все
    остальные имена читаются из старой оценки. Это одновременная
    подстановка, не применяемая повторно к самим свидетелям. *)
Definition hm_decl_open_assignment (xs : list variable)
    (ws : list runtime_term) (rho : variable -> runtime_term)
    (v : variable) : runtime_term :=
  if in_dec variable_eq_dec v xs then
    RuleDerivedWitnesses.quantified_witness_assignment xs ws v
  else rho v.

(** Совпадение оценок на свободных именах декларативного окружения
    сохраняет поддержку его произвольных полиморфных кадров. *)
Lemma hm_decl_context_support_agree :
  forall names g keys ctx rho sigma,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  (forall x, In x (env_fv g) -> rho (names x) = sigma (names x)) ->
  SG.symbolic_context_support rho ctx = SG.symbolic_context_support sigma ctx.
Proof.
  intros names g keys ctx rho sigma Inject Rep Agree.
  rewrite (hm_decl_context_support_images names rho g keys ctx Inject Rep).
  rewrite (hm_decl_context_support_images names sigma g keys ctx Inject Rep).
  generalize (env_fv g) Agree. intros xs.
  induction xs as [|x xs IH]; intros Same; simpl; [reflexivity|].
  rewrite Same by now left. f_equal.
  apply IH. intros y Y. apply Same. now right.
Qed.

(** Свежий набор кванторов [Gen] не содержит кодов свободных переменных
    старого окружения. Это относится к исходным именам, поэтому не
    зависит от совпадений или строения образов старой оценки. *)
Lemma hm_decl_Gen_open_preserves_env :
  forall names g t ws rho x,
  (forall a b, names a = names b -> a = b) ->
  In x (env_fv g) ->
  hm_decl_open_assignment (map names (gen_vars g t)) ws rho (names x) =
    rho (names x).
Proof.
  intros names g t ws rho x Inject Env.
  unfold hm_decl_open_assignment.
  destruct (in_dec variable_eq_dec (names x) (map names (gen_vars g t)))
    as [InCode|NotInCode]; [|reflexivity].
  apply in_map_iff in InCode as [y [Equal InY]].
  apply Inject in Equal. subst y. apply gen_vars_spec in InY. tauto.
Qed.

(** Любой допустимый в текущем мире конечный вектор открывает ровно
    закодированную схему [Gen]. Оценка свободных имён старого окружения
    и его полная поддержка остаются неизменными, даже если образы старой
    оценки совпадают или содержат составные термы. Глобальная допустимость
    локально обновлённой оценки не предполагается и не утверждается. *)
Theorem hm_decl_Gen_open_back_preserves_context :
  forall names g t keys local rho ws n level proof_ctx B
    (env : environment B) (head : term B) pred,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys local ->
  length ws = length (gen_vars g t) ->
  Forall (runtime_term_wf n level) ws ->
  let xs := map names (gen_vars g t) in
  let opened := hm_decl_open_assignment xs ws rho in
  (forall x, In x (env_fv g) -> opened (names x) = rho (names x)) /\
  SG.symbolic_context_support opened (local ++ hm_context) =
    SG.symbolic_context_support rho (local ++ hm_context) /\
  ranked_uniform_back (length ws) 0 n level proof_ctx B env
    (marked_solution_clause rho
      (marked_translate_clause
        (RD.close_many xs (RuleFormulas.DAtom pred head))))
    pred (Terms.apply_bound_env env (solution_term opened head)).
Proof.
  intros names g t keys local rho ws n level proof_ctx B env head pred
    Inject Rep Length Valid. cbn zeta.
  assert (Fixed : forall x, In x (env_fv g) ->
    hm_decl_open_assignment (map names (gen_vars g t)) ws rho (names x) =
      rho (names x)).
  { intros x X. now apply hm_decl_Gen_open_preserves_env. }
  split; [exact Fixed|]. split.
  - rewrite !hm_decl_context_with_base_support.
    apply (hm_decl_context_support_agree names g keys local); auto.
  - apply hm_cover_close_many_atomic_back.
    + apply (hm_decl_bound_codes_nodup names
        (hm_decl_decode_finite names (gen_vars g t))).
      * intros x X. now apply hm_decl_decode_finite_spec.
      * apply NoDup_nodup.
    + now rewrite length_map.
    + exact Valid.
Qed.

(** Каждый декларативный экземпляр [Gen] открывается допустимым вектором
    без изменения свободной части исходного окружения и его поддержки.
    Старые образы могут быть произвольными runtime-термами; требуется
    только допустимость самого конечного целевого типа в данном мире. *)
Theorem hm_decl_Gen_instance_back_context :
  forall names g t u keys local rho n level proof_ctx key,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys local ->
  instance (Gen g t) u ->
  runtime_term_wf n level (Terms.subst_logical rho (encode_type names u)) ->
  exists ws,
    length ws = length (gen_vars g t) /\
    Forall (runtime_term_wf n level) ws /\
    (forall x, In x (env_fv g) ->
      hm_decl_open_assignment (map names (gen_vars g t)) ws rho (names x) =
        rho (names x)) /\
    SG.symbolic_context_support
      (hm_decl_open_assignment (map names (gen_vars g t)) ws rho)
      (local ++ hm_context) =
      SG.symbolic_context_support rho (local ++ hm_context) /\
    ranked_uniform_back (length ws) 0 n level proof_ctx
      Empty_set closed_environment
      (marked_solution_clause rho
        (marked_translate_clause
          (RD.close_many (map names (gen_vars g t))
            (binding_fact (Terms.EVar key) (lift_runtime (encode_type names t))))))
      hm_binding
      (Con (Terms.EVar key) (Terms.subst_logical rho (encode_type names u))).
Proof.
  intros names g t u keys local rho n level proof_ctx key Inject Rep Inst Valid.
  destruct (hm_decl_instance_binding_back_injective names (Gen g t) u rho
    n level proof_ctx key Inject Inst Valid) as [ws [Length [Well Back]]].
  exists ws. simpl in Length, Back.
  split; [exact Length|]. split; [exact Well|].
  assert (Fixed : forall x, In x (env_fv g) ->
    hm_decl_open_assignment (map names (gen_vars g t)) ws rho (names x) =
      rho (names x)).
  { intros x X. now apply hm_decl_Gen_open_preserves_env. }
  split; [exact Fixed|]. split; [|exact Back].
  rewrite !hm_decl_context_with_base_support.
  apply (hm_decl_context_support_agree names g keys local); auto.
Qed.
