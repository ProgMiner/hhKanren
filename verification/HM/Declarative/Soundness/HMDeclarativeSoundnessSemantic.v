From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniformStructural
  HM.Program.HMProgram
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeEncoding
  HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeContext HM.Declarative.HMDeclarativeLetBridge
  HM.Declarative.HMDeclarativeSubstitutionBridge
  HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay HM.Lexical.HMLexicalStack
  HM.Cover.HMCoverReplacement HM.Reconstruction.HMReconstructionCost
  Rule.Reduction.Symbolic.RuleReductionSymbolicOpening
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Семантические оценки декларативных переменных типов

    Оценка действует непосредственно на имена HM. Её образы являются
    произвольными runtime-термами; условие [scoped_instance] на логических
    переменных FOHH и предположение о различности образов не вводятся.
    Это синтаксическая интерпретация типов runtime-термами, не оценка
    модели Крипке; её допустимость проверяется на используемых именах. *)

(** Интерпретация монотипа в произвольной runtime-оценке. *)
Fixpoint hm_sem_type (nu : nat -> runtime_term) (t : hm_type) : runtime_term :=
  match t with
  | TVar x => nu x
  | TInt => tint
  | TBool => tbool
  | TArrow a b => tarrow (hm_sem_type nu a) (hm_sem_type nu b)
  | TPair a b => tpair (hm_sem_type nu a) (hm_sem_type nu b)
  end.

(** Интерпретация зависит только от свободных имён типа. *)
Lemma hm_sem_type_ext : forall t nu mu,
  (forall x, In x (type_fv t) -> nu x = mu x) ->
  hm_sem_type nu t = hm_sem_type mu t.
Proof.
  induction t; intros nu mu Agree; simpl in *; try reflexivity.
  - apply Agree. now left.
  - unfold tarrow. f_equal. f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
  - unfold tpair. f_equal. f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
Qed.

(** Интерпретация совпадает с применением FOHH-оценки к закодированному
    типу при поточечном совпадении лишь на его свободных именах. *)
Lemma hm_sem_type_encode : forall t names nu rho,
  (forall x, In x (type_fv t) -> nu x = rho (names x)) ->
  hm_sem_type nu t = Terms.instance rho (encode_type names t).
Proof.
  induction t; intros names nu rho Agree; simpl in *; try reflexivity.
  - apply Agree. now left.
  - unfold tarrow. simpl. f_equal. f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
  - unfold tpair. simpl. f_equal. f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
Qed.

(** Если образы свободных имён допустимы, то и интерпретация типа
    является допустимым свидетелем в том же мире. *)
Lemma hm_sem_type_wf : forall t nu bound level,
  (forall x, In x (type_fv t) -> proof_term bound level (nu x)) ->
  proof_term bound level (hm_sem_type nu t).
Proof.
  induction t; intros nu bound level Valid; simpl in *.
  - apply Valid. now left.
  - unfold proof_term, ids_below, tint. simpl. firstorder.
  - unfold proof_term, ids_below, tbool. simpl. firstorder.
  - unfold tarrow. repeat apply hm_synth_con_witness.
    + unfold proof_term, ids_below. simpl. firstorder.
    + apply IHt1. intros x X. apply Valid, in_or_app. now left.
    + apply IHt2. intros x X. apply Valid, in_or_app. now right.
  - unfold tpair. repeat apply hm_synth_con_witness.
    + unfold proof_term, ids_below. simpl. firstorder.
    + apply IHt1. intros x X. apply Valid, in_or_app. now left.
    + apply IHt2. intros x X. apply Valid, in_or_app. now right.
Qed.

(** Допустимость интерпретации обратно ограничивает образ каждого реально
    встречающегося имени; неиспользуемые образы остаются произвольными. *)
Lemma hm_sem_type_occurs_wf : forall t nu bound level x,
  In x (type_fv t) ->
  proof_term bound level (hm_sem_type nu t) ->
  proof_term bound level (nu x).
Proof.
  induction t; intros nu bound level x Occ Valid; simpl in *.
  - destruct Occ as [E|[]]. now subst x.
  - contradiction.
  - contradiction.
  - destruct (in_app_or _ _ _ Occ) as [Left|Right];
      unfold tarrow, proof_term in Valid; simpl in Valid;
      rewrite !ids_below_pair in Valid.
    + eapply IHt1; [exact Left|]. unfold proof_term. tauto.
    + eapply IHt2; [exact Right|]. unfold proof_term. tauto.
  - destruct (in_app_or _ _ _ Occ) as [Left|Right];
      unfold tpair, proof_term in Valid; simpl in Valid;
      rewrite !ids_below_pair in Valid.
    + eapply IHt1; [exact Left|]. unfold proof_term. tauto.
    + eapply IHt2; [exact Right|]. unfold proof_term. tauto.
Qed.

(** Значение переменной после декларативного инстанцирования: замена
    одновременна и внутри выбранного образа повторно не применяется. *)
Definition hm_sem_instance_assignment nu bound theta x :=
  if existsb (Nat.eqb x) bound then
    match subst_lookup x theta with
    | Some t => hm_sem_type nu t
    | None => nu x
    end
  else nu x.

(** Интерпретация коммутирует с декларативным инстанцированием без
    требования глобальной корректности или scoped-свойства оценки. *)
Lemma hm_sem_instance_type : forall t nu bound theta,
  hm_sem_type nu (instantiate_type bound theta t) =
  hm_sem_type (hm_sem_instance_assignment nu bound theta) t.
Proof.
  induction t; intros nu bound theta; simpl; try reflexivity.
  - unfold hm_sem_instance_assignment.
    destruct (existsb (Nat.eqb n) bound); [destruct (subst_lookup n theta)|];
      reflexivity.
  - now rewrite IHt1, IHt2.
  - now rewrite IHt1, IHt2.
Qed.

(** Локальное открытие заменяет именно указанный конечный набор имён;
    остальные образы остаются общими для всего захваченного окружения. *)
Definition hm_sem_override (xs : list nat) (nu witness : nat -> runtime_term)
    (x : nat) : runtime_term :=
  if in_dec Nat.eq_dec x xs then witness x else nu x.

(** Образы при локальном открытии допустимы, если обе исходные оценки
    допустимы в текущем мире. *)
Lemma hm_sem_override_wf : forall xs nu witness bound level,
  (forall x, proof_term bound level (nu x)) ->
  (forall x, In x xs -> proof_term bound level (witness x)) ->
  forall x, proof_term bound level (hm_sem_override xs nu witness x).
Proof.
  intros xs nu witness bound level Valid Witness x.
  unfold hm_sem_override. destruct (in_dec Nat.eq_dec x xs); auto.
Qed.

(** Свободные имена старого окружения не меняются при открытии именно
    кванторов декларативного обобщения, независимо от образов оценки. *)
Lemma hm_sem_generalization_fixed : forall g t nu witness x,
  In x (env_fv g) ->
  hm_sem_override (gen_vars g t) nu witness x = nu x.
Proof.
  intros g t nu witness x Env. unfold hm_sem_override.
  destruct (in_dec Nat.eq_dec x (gen_vars g t)) as [InGen|Out]; auto.
  apply gen_vars_spec in InGen. tauto.
Qed.

(** Открытие схемы использует отдельные значения её связанных имён,
    не затрагивая исходную оценку свободной части. *)
Definition hm_sem_scheme (nu witness : nat -> runtime_term) (s : hm_scheme) :=
  hm_sem_type (hm_sem_override (scheme_bound s) nu witness) (scheme_body s).

(** Любой декларативный экземпляр схемы реализуется конкретными
    допустимыми свидетелями связанных имён. Неиспользуемые кванторы
    получают константу; образы переменных в результате могут быть
    произвольными runtime-термами. *)
Theorem hm_sem_instance_witness :
  forall s t nu bound level,
  instance s t ->
  proof_term bound level (hm_sem_type nu t) ->
  exists witness,
    (forall x, In x (scheme_bound s) -> proof_term bound level (witness x)) /\
    hm_sem_scheme nu witness s = hm_sem_type nu t.
Proof.
  intros s t nu bound level [theta Equal] Valid.
  unfold instantiate in Equal. rewrite <- Equal in Valid.
  rewrite hm_sem_instance_type in Valid.
  set (sigma := hm_sem_instance_assignment nu (scheme_bound s) theta).
  set (witness := fun x =>
    if in_dec Nat.eq_dec x (type_fv (scheme_body s)) then sigma x else tint).
  exists witness. split.
  - intros x Bound. unfold witness.
    destruct (in_dec Nat.eq_dec x (type_fv (scheme_body s))) as [Occ|Absent].
    + eapply hm_sem_type_occurs_wf; eauto.
    + unfold proof_term, ids_below, tint. simpl. firstorder.
  - unfold hm_sem_scheme. rewrite <- Equal, hm_sem_instance_type.
    change (hm_sem_type
      (hm_sem_override (scheme_bound s) nu witness) (scheme_body s) =
      hm_sem_type sigma (scheme_body s)).
    apply hm_sem_type_ext. intros x Occ.
    unfold hm_sem_override, witness.
    destruct (in_dec Nat.eq_dec x (scheme_bound s)) as [Bound|Free].
    + destruct (in_dec Nat.eq_dec x (type_fv (scheme_body s)));
        [reflexivity|contradiction].
    + unfold sigma, hm_sem_instance_assignment.
      destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E; [|reflexivity].
      apply existsb_exists in E as [y [Y E]]. apply Nat.eqb_eq in E.
      subst y. contradiction.
Qed.

(** Декларативный фактный кадр раскрывается произвольным допустимым
    набором runtime-свидетелей в том же мире. Значения могут содержать
    молодые eigen-имена и не обязаны происходить из scoped-подстановки. *)
Theorem hm_sem_fact_binding_back :
  forall names nu rho s witness key n level ctx,
  (forall x y, names x = names y -> x = y) ->
  (forall x, In x (scheme_fv s) -> nu x = rho (names x)) ->
  (forall x, In x (scheme_bound s) -> proof_term n level (witness x)) ->
  exists height,
    ranked_uniform_back height 0 n level ctx Empty_set closed_environment
      (marked_solution_clause rho
        (marked_translate_clause
          (RuleFormulas.closure_clause (hm_decl_scheme_frame names key s))))
      hm_binding (Con (Terms.EVar key) (hm_sem_scheme nu witness s)).
Proof.
  intros names nu rho s witness key n level ctx Inject Agree Valid.
  set (xs := map names (scheme_bound s)).
  set (decode := hm_decl_decode_finite names (scheme_bound s)).
  set (f := fun v => match decode v with
    | Some x => witness x | None => tint end).
  set (ws := map f xs).
  assert (Unique : NoDup xs).
  { unfold xs. apply (hm_decl_bound_codes_nodup names decode).
    - intros x X. unfold decode. now apply hm_decl_decode_finite_spec.
    - apply scheme_bound_nodup. }
  assert (Witnesses : Forall (proof_term n level) ws).
  { unfold ws, xs. apply Forall_forall. intros w W.
    apply in_map_iff in W as [v [<- V]].
    apply in_map_iff in V as [x [<- X]].
    unfold f, decode. rewrite hm_decl_decode_finite_spec by assumption.
    now apply Valid. }
  pose proof (hm_declarative_let_instantiate xs ws n level ctx
    Empty_set closed_environment
    (Con (Terms.EVar key) (lift_runtime (encode_type names (scheme_body s))))
    hm_binding rho Unique ltac:(unfold ws; now rewrite length_map) Witnesses)
    as Back.
  set (opened := fun v =>
    if in_dec variable_eq_dec v xs then
      RuleDerivedWitnesses.quantified_witness_assignment xs ws v
    else rho v).
  assert (Equal : hm_sem_scheme nu witness s =
    Terms.instance opened (encode_type names (scheme_body s))).
  { unfold hm_sem_scheme. apply hm_sem_type_encode. intros x Occ.
    unfold hm_sem_override, opened.
    destruct (in_dec Nat.eq_dec x (scheme_bound s)) as [InBound|OutBound].
    - assert (InCode : In (names x) xs) by (unfold xs; now apply in_map).
      destruct (in_dec variable_eq_dec (names x) xs); [|contradiction].
      unfold ws. rewrite symbolic_quantified_assignment_map by exact InCode.
      unfold f, decode. now rewrite hm_decl_decode_finite_spec.
    - assert (OutCode : ~ In (names x) xs).
      { unfold xs. intros I. apply in_map_iff in I as [y [E Y]].
        apply Inject in E. subst y. contradiction. }
      destruct (in_dec variable_eq_dec (names x) xs); [contradiction|].
      apply Agree. unfold scheme_fv. apply filter_In. split; [exact Occ|].
      apply Bool.negb_true_iff.
      destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E; [|reflexivity].
      apply existsb_exists in E as [y [Y E]]. apply Nat.eqb_eq in E.
      subst y. contradiction. }
  exists (length ws). cbn [hm_decl_scheme_frame].
  cbn [solution_term instantiate] in Back.
  rewrite solution_term_lift_runtime in Back.
  cbn [Terms.instantiate] in Back.
  rewrite instantiate_lift_runtime in Back.
  unfold opened in Equal.
  now rewrite <- Equal in Back.
Qed.

(** Открытая схема зависит от исходной оценки только на своих свободных
    именах; совпадения и составная структура образов несущественны. *)
Lemma hm_sem_scheme_ext : forall s nu mu witness,
  (forall x, In x (scheme_fv s) -> nu x = mu x) ->
  hm_sem_scheme nu witness s = hm_sem_scheme mu witness s.
Proof.
  intros s nu mu witness Agree. unfold hm_sem_scheme.
  apply hm_sem_type_ext. intros x X.
  unfold hm_sem_override.
  destruct (in_dec Nat.eq_dec x (scheme_bound s)) as [Bound|Free]; auto.
  apply Agree. unfold scheme_fv. apply filter_In. split; [exact X|].
  apply Bool.negb_true_iff.
  destruct (existsb (Nat.eqb x) (scheme_bound s)) eqn:E; [|reflexivity].
  apply existsb_exists in E as [y [Y E]]. apply Nat.eqb_eq in E.
  subst y. contradiction.
Qed.

(** Переоценка обобщённых переменных сохраняет любую старую схему из Γ
    при каждом выборе её собственных связанных свидетелей. *)
Lemma hm_sem_generalization_preserves_scheme :
  forall g t s nu general_witness scheme_witness,
  In s g ->
  hm_sem_scheme (hm_sem_override (gen_vars g t) nu general_witness)
    scheme_witness s =
  hm_sem_scheme nu scheme_witness s.
Proof.
  intros g t s nu general_witness scheme_witness InS.
  apply hm_sem_scheme_ext. intros x X.
  apply hm_sem_generalization_fixed.
  unfold env_fv. apply in_flat_map. exists s. auto.
Qed.

(** Доступ к кадрам — контракт о чистых выводах, не об исполнении.
    Схема и ключ выбираются по одному индексу. Для любой большей
    границы и уровня, корректного расширения контекста и допустимого
    открытия схемы требуется равномерный вывод связывания. Высота
    и ранг могут зависеть от конкретного обращения. *)
Definition hm_sem_frame_access (nu : nat -> runtime_term) (g : hm_env)
    (keys : list variable) (ctx : marked_context) (bound level : nat) : Prop :=
  length g = length keys /\
  forall i s key,
    nth_error g i = Some s -> nth_error keys i = Some key ->
    forall n l later witness,
      bound <= n -> level <= l -> incl ctx later ->
      context_wf n l (erase_context later) ->
      (forall x, In x (scheme_bound s) -> proof_term n l (witness x)) ->
      proof_term n l (hm_sem_scheme nu witness s) ->
      exists height rank,
        ranked_uniform height rank n l later Empty_set closed_environment
          (MGAtom hm_binding
            (Con (Terms.EVar key) (hm_sem_scheme nu witness s))).

(** Изменение оценки вне свободных имён Γ сохраняет все её возможности:
    связанные имена каждой схемы выбираются заново самим обращением.
    Равенство функций оценок и ограничение на их образы не используются. *)
Theorem hm_sem_frame_access_ext : forall nu mu g keys ctx bound level,
  hm_sem_frame_access nu g keys ctx bound level ->
  (forall x, In x (env_fv g) -> mu x = nu x) ->
  hm_sem_frame_access mu g keys ctx bound level.
Proof.
  intros nu mu g keys ctx bound level [Length Access] Agree.
  split; [exact Length|].
  intros i s key At Key n l later witness N L Includes WF Witness TypeWF.
  assert (InS : In s g) by (eapply nth_error_In; eauto).
  assert (Equal : hm_sem_scheme mu witness s = hm_sem_scheme nu witness s).
  { apply hm_sem_scheme_ext. intros x X. apply Agree.
    unfold env_fv. apply in_flat_map. exists s. auto. }
  rewrite Equal in TypeWF |- *.
  eapply Access; eauto.
Qed.

(** Возможности старого окружения сохраняются в любом расширенном мире и
    контексте: каждый последующий вызов остаётся вызовом старой возможности. *)
Lemma hm_sem_frame_access_mono :
  forall nu g keys ctx bound level n l later,
  hm_sem_frame_access nu g keys ctx bound level ->
  bound <= n -> level <= l -> incl ctx later ->
  hm_sem_frame_access nu g keys later n l.
Proof.
  intros nu g keys ctx bound level n l later [Length Access] N L Included.
  split; [exact Length|].
  intros i s key At Key n' l' target witness N' L' Include' WF Witness TypeWF.
  eapply Access; eauto; try lia.
  unfold incl in *. intros c InC. apply Include', Included, InC.
Qed.

(** Добавление ближайшей схемы сводится к отдельному доказательству доступа
    именно к ней; возможности хвоста сохраняются при расширении контекста.
    Условие головы — локальное обязательство соответствующего правила,
    а не готовый вывод типизации тела. *)
Lemma hm_sem_frame_access_cons :
  forall nu g keys ctx bound level s key,
  hm_sem_frame_access nu g keys ctx bound level ->
  (forall n l later witness,
    bound <= n -> level <= l -> incl ctx later ->
    context_wf n l (erase_context later) ->
    (forall x, In x (scheme_bound s) -> proof_term n l (witness x)) ->
    proof_term n l (hm_sem_scheme nu witness s) ->
    exists height rank,
      ranked_uniform height rank n l later Empty_set closed_environment
        (MGAtom hm_binding
          (Con (Terms.EVar key) (hm_sem_scheme nu witness s)))) ->
  hm_sem_frame_access nu (s :: g) (key :: keys) ctx bound level.
Proof.
  intros nu g keys ctx bound level s key [Length Access] Head.
  split; [simpl; now f_equal|].
  intros [|i] selected selected_key At Key n l later witness N L Includes WF
    Witness TypeWF.
  - simpl in At, Key. inversion At; inversion Key; subst.
    eapply Head; eauto.
  - simpl in At, Key. eapply Access; eauto.
Qed.

(** Открытие обобщения в [let] сохраняет доступ ко всем старым кадрам,
    даже когда новые образы являются составными термами или совпадают. *)
Corollary hm_sem_frame_access_generalization :
  forall nu g keys ctx bound level t witness,
  hm_sem_frame_access nu g keys ctx bound level ->
  hm_sem_frame_access (hm_sem_override (gen_vars g t) nu witness)
    g keys ctx bound level.
Proof.
  intros nu g keys ctx bound level t witness Access.
  eapply hm_sem_frame_access_ext; [exact Access|].
  intros x X. now apply hm_sem_generalization_fixed.
Qed.

(** Исходное декларативное представление действительно обладает всеми
    семантическими возможностями: каждый запрошенный факт раскрывается
    собственным вектором свидетелей в произвольном позднем контексте. *)
Theorem hm_sem_represented_frame_access :
  forall names nu rho g keys local bound level,
  (forall x y, names x = names y -> x = y) ->
  (forall x, In x (env_fv g) -> nu x = rho (names x)) ->
  hm_decl_context_representation names g keys local ->
  hm_sem_frame_access nu g keys
    (marked_solution_context rho
      (marked_translate_context (local ++ hm_context))) bound level.
Proof.
  intros names nu rho g keys local bound level Inject Agree Rep.
  destruct Rep as [Unique [Length Context]].
  split; [exact Length|].
  intros i s key At Key n l later witness N L Includes WF Witness TypeWF.
  assert (InS : In s g) by (eapply nth_error_In; eauto).
  assert (InFrame : In (hm_decl_scheme_frame names key s) local).
  { rewrite Context. apply nth_error_In with (n := i). rewrite nth_error_map.
    assert (Pair : nth_error (combine g keys) i = Some (s, key)).
    { clear Length Unique Context InS Agree Includes WF TypeWF N L Witness.
      revert g keys At Key. induction i as [|i IH];
        intros [|a g] [|b keys] At Key; simpl in *; try discriminate.
      - inversion At; inversion Key; reflexivity.
      - now apply IH. }
    now rewrite Pair. }
  destruct (hm_sem_fact_binding_back names nu rho s witness key n l later
    Inject) as [height Back].
  - intros x X. apply Agree. unfold env_fv. apply in_flat_map.
    exists s. auto.
  - exact Witness.
  - exists (S height), 0.
    eapply RU_atom with (c := marked_solution_closure rho
      (marked_translate_closure (hm_decl_scheme_frame names key s))).
    + apply Includes. unfold marked_solution_context, marked_translate_context.
      apply in_map. apply in_map. apply in_or_app. now left.
    + cbn [hm_decl_scheme_frame marked_solution_closure
        marked_translate_closure]. rewrite instantiate_runtime.
      eapply (proj2 ranked_uniform_pointwise_mutual); [exact Back| |].
      * apply marked_context_pointwise_refl.
      * intros [].
Qed.

(** Семантический случай переменной использует ровно одно раскрытие
    выбранной схемы и стандартный программный поиск индекса. Предпосылка
    доступа относится к конкретному уже построенному контексту. *)
Theorem hm_sem_uniform_variable :
  forall nu g keys local rho bound level i s t,
  nth_error g i = Some s ->
  instance s t ->
  hm_sem_frame_access nu g keys
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    bound level ->
  context_wf bound level
    (erase_context
      (local ++ marked_solution_context rho (marked_translate_context hm_context))) ->
  proof_term bound level (hm_names keys) ->
  proof_term bound level (hm_sem_type nu t) ->
  exists height rank,
    ranked_uniform height rank bound level
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (hvar (hm_index i)) (hm_names keys) (hm_sem_type nu t))).
Proof.
  intros nu g keys local rho bound level i s t At Inst
    [Length Access] WF Names TypeWF.
  assert (IndexBound : i < length keys).
  { rewrite <- Length. apply nth_error_Some. rewrite At. discriminate. }
  destruct (nth_error keys i) as [key|] eqn:Key.
  2: { apply nth_error_None in Key. lia. }
  destruct (hm_sem_instance_witness s t nu bound level Inst TypeWF)
    as [witness [Witness Equal]].
  assert (OpenedWF : proof_term bound level (hm_sem_scheme nu witness s))
    by now rewrite Equal.
  destruct (Access i s key At Key bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    witness ltac:(lia) ltac:(lia) ltac:(unfold incl; auto) WF Witness OpenedWF)
    as [h [rank Binding]].
  rewrite Equal in Binding.
  destruct (hm_synth_variable_from_binding rho keys local i key
    (hm_sem_type nu t) bound level h rank Names TypeWF Key Binding)
    as [height Result].
  now exists height, rank.
Qed.

(** Программная клауза применения соединяет два чистых подвывода с одним
    допустимым промежуточным типом. *)
Lemma hm_sem_uniform_app_rule :
  forall rho local keys bound level f e a b hf rf he re,
  proof_term bound level (hm_names keys) ->
  proof_term bound level a -> proof_term bound level b ->
  ranked_uniform hf rf bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr f) (hm_names keys) (tarrow a b))) ->
  ranked_uniform he re bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr e) (hm_names keys) a)) ->
  exists h, ranked_uniform h (Nat.max rf re) bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (happ (encode_expr f) (encode_expr e)) (hm_names keys) b)).
Proof.
  intros rho local keys bound level f e a b hf rf he re Names A B Left Right.
  set (common := Nat.max hf he).
  exists (S (S (S (S (S (S (S (S common)))))))).
  eapply RU_atom with (c := hm_static_solved_closure rho type_app).
  - apply in_or_app. right. apply hm_static_solved_closure_member.
    unfold hm_program. simpl. tauto.
  - cbn [hm_static_solved_closure type_app marked_translate_closure
      marked_solution_closure marked_translate_clause marked_solution_clause].
    eapply RUB_forall with (witness := encode_expr f).
    + apply hm_synth_ground_witness, encode_expr_ground.
    + eapply RUB_forall with (witness := encode_expr e).
      * apply hm_synth_ground_witness, encode_expr_ground.
      * eapply RUB_forall with (witness := hm_names keys); [exact Names|].
        eapply RUB_forall with (witness := b); [exact B|].
        eapply RUB_rule.
        -- rewrite instantiate_runtime.
           cbn [instantiate extend_environment args3 happ v0 v1 v2 v3].
           reflexivity.
        -- eapply RU_exists with (t := a); [exact A|].
           eapply (RU_and common rf re bound level _ _ _ false).
           ++ eapply hm_ranked_atom_instantiate_transport; [|].
              ** rewrite instantiate_runtime.
                 cbn [instantiate extend_environment args3 tarrow
                   v0 v1 v2 v3 v4]. reflexivity.
              ** eapply (proj1 hm_cover_ranked_height_monotone);
                   [exact Left|unfold common; apply Nat.le_max_l].
           ++ eapply hm_ranked_atom_instantiate_transport; [|].
              ** rewrite instantiate_runtime.
                 cbn [instantiate extend_environment args3 v0 v1 v2 v3].
                 reflexivity.
              ** eapply (proj1 hm_cover_ranked_height_monotone);
                   [exact Right|unfold common; apply Nat.le_max_r].
Qed.

(** Программная клауза пары соединяет независимые чистые выводы компонент. *)
Lemma hm_sem_uniform_pair_rule :
  forall rho local keys bound level e1 e2 a b h1 r1 h2 r2,
  proof_term bound level (hm_names keys) ->
  proof_term bound level a -> proof_term bound level b ->
  ranked_uniform h1 r1 bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr e1) (hm_names keys) a)) ->
  ranked_uniform h2 r2 bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof (args3 (encode_expr e2) (hm_names keys) b)) ->
  exists h, ranked_uniform h (Nat.max r1 r2) bound level
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 (hpair (encode_expr e1) (encode_expr e2)) (hm_names keys)
        (tpair a b))).
Proof.
  intros rho local keys bound level e1 e2 a b h1 r1 h2 r2 Names A B Left Right.
  set (common := Nat.max h1 h2).
  exists (S (S (S (S (S (S (S (S (S (S common)))))))))).
  eapply RU_atom with (c := hm_static_solved_closure rho type_pair).
  - apply in_or_app. right. apply hm_static_solved_closure_member.
    unfold hm_program. simpl. tauto.
  - cbn [hm_static_solved_closure type_pair marked_translate_closure
      marked_solution_closure marked_translate_clause marked_solution_clause].
    eapply RUB_forall with (witness := encode_expr e1).
    + apply hm_synth_ground_witness, encode_expr_ground.
    + eapply RUB_forall with (witness := encode_expr e2).
      * apply hm_synth_ground_witness, encode_expr_ground.
      * eapply RUB_forall with (witness := hm_names keys); [exact Names|].
        eapply RUB_forall with (witness := tpair a b).
        -- unfold tpair. repeat apply hm_synth_con_witness; auto.
           unfold proof_term, ids_below. simpl. firstorder.
        -- eapply RUB_rule.
           ++ rewrite instantiate_runtime.
              cbn [instantiate extend_environment args3 hpair tpair
                v0 v1 v2 v3]. reflexivity.
           ++ eapply RU_exists with (t := a); [exact A|].
              eapply RU_exists with (t := b); [exact B|].
              change (Nat.max r1 r2) with
                (conjunction_rank false 0 (Nat.max r1 r2)).
              eapply (RU_and (S common) 0 (Nat.max r1 r2)
                bound level _ _ _ false).
              ** apply RU_eq. cbn [instantiate extend_environment tpair
                   v0 v1 v2]. reflexivity.
              ** eapply (RU_and common r1 r2 bound level _ _ _ false).
                 --- eapply hm_ranked_atom_instantiate_transport; [|].
                     +++ rewrite instantiate_runtime.
                         cbn [instantiate extend_environment args3
                           v0 v1 v2 v3 v4 v5]. reflexivity.
                     +++ eapply (proj1 hm_cover_ranked_height_monotone);
                           [exact Left|unfold common; apply Nat.le_max_l].
                 --- eapply hm_ranked_atom_instantiate_transport; [|].
                     +++ rewrite instantiate_runtime.
                         cbn [instantiate extend_environment args3
                           v0 v1 v2 v3 v4]. reflexivity.
                     +++ eapply (proj1 hm_cover_ranked_height_monotone);
                           [exact Right|unfold common; apply Nat.le_max_r].
Qed.

(** Повторное добавление уже присутствующей базы сохраняет корректность
    контекста; используются только принадлежность и корректность элементов. *)
Lemma hm_sem_context_duplicate_wf : forall n l base ctx,
  incl base ctx ->
  context_wf n l (erase_context ctx) ->
  context_wf n l (erase_context (ctx ++ base)).
Proof.
  intros n l base ctx Included WF.
  unfold context_wf, erase_context in *. rewrite map_app. apply Forall_app.
  split; [exact WF|].
  apply Forall_forall. intros c InC.
  apply in_map_iff in InC as [raw [<- InRaw]].
  apply Forall_forall with (x := erase_closure raw) in WF; [exact WF|].
  apply in_map. now apply Included.
Qed.

(** Из повторного добавления базы вывод переносится обратно в исходный
    контекст без изменения высоты и ранга, включая вложенные правила. *)
Lemma hm_sem_context_duplicate_remove :
  forall h r n l base ctx B (env : environment B) goal,
  incl base ctx ->
  ranked_uniform h r n l (ctx ++ base) B env goal ->
  ranked_uniform h r n l ctx B env goal.
Proof.
  intros h r n l base ctx B env goal Included D.
  eapply (proj1 hm_ranked_context_weaken_mutual); [exact D|].
  split.
  - intros c C. apply in_app_or in C. destruct C; auto.
  - unfold erase_context, context_weaken. rewrite map_app. split.
    + intros c C. apply in_app_or in C. destruct C as [C|C]; [exact C|].
      apply in_map_iff in C as [raw [<- C]]. apply in_map. now apply Included.
    + intros c C. left. apply in_or_app. now left.
Qed.

(** Один вызов настоящего охраняемого закона требует именно вывод RHS
    для запрошенного типа; готовая продуктивность закона не предполагается. *)
Lemma hm_sem_guarded_binding :
  forall ctx c saved key value typ h rank bound level,
  In c ctx ->
  hm_lexical_law_at saved key value (marked_env c) (marked_body c) ->
  proof_term bound level typ ->
  ranked_uniform h rank bound level ctx Empty_set closed_environment
    (MGAtom hm_typeof (args3 value (hm_names saved) typ)) ->
  ranked_uniform (S (S (S h))) rank bound level ctx Empty_set
    closed_environment (MGAtom hm_binding (Con (Terms.EVar key) typ)).
Proof.
  intros ctx [B d env] saved key value typ h rank bound level Member Shape
    TypeWF Query.
  cbn in Shape.
  destruct d as [p head|g p head|inner|left right];
    cbn [hm_lexical_law_at] in Shape;
    try (destruct Shape as [_ Contra]; contradiction).
  destruct Shape as [_ Instances].
  eapply RU_atom; [exact Member|].
  rewrite instantiate_runtime.
  eapply RUB_forall with (witness := typ); [exact TypeWF|].
  eapply hm_synth_law_instance_back; [apply Instances|exact Query].
Qed.

(** Если правая часть выводится при каждом допустимом открытии обобщения,
    охраняемый закон предоставляет доступ к новому кадру во всех
    продолжениях мира. Высота и ранг выбираются отдельно для каждого
    обращения; равенство или различие образов оценки не предполагается. *)
Lemma hm_sem_generalized_guarded_access :
  forall nu g keys ctx bound level a key value c,
  In c ctx ->
  hm_lexical_law_at keys key value (marked_env c) (marked_body c) ->
  hm_sem_frame_access nu g keys ctx bound level ->
  (forall n l later witness,
    bound <= n -> level <= l -> incl ctx later ->
    context_wf n l (erase_context later) ->
    (forall x, In x (gen_vars g a) -> proof_term n l (witness x)) ->
    proof_term n l (hm_sem_scheme nu witness (Gen g a)) ->
    exists h rank,
      ranked_uniform h rank n l later Empty_set closed_environment
        (MGAtom hm_typeof
          (args3 value (hm_names keys)
            (hm_sem_type (hm_sem_override (gen_vars g a) nu witness) a)))) ->
  hm_sem_frame_access nu (Gen g a :: g) (key :: keys) ctx bound level.
Proof.
  intros nu g keys ctx bound level a key value c Member Law Access Query.
  apply hm_sem_frame_access_cons; [exact Access|].
  intros n l later witness N L Included WF Witness TypeWF.
  destruct (Query n l later witness N L Included WF Witness TypeWF)
    as [h [rank Derivation]].
  exists (S (S (S h))), rank.
  eapply hm_sem_guarded_binding with (c := c) (saved := keys) (value := value)
    (typ := hm_sem_scheme nu witness (Gen g a)).
  - now apply Included.
  - exact Law.
  - exact TypeWF.
  - exact Derivation.
Qed.

(** Усиленная индукция по типизации строит чистый равномерный вывод
    при допустимой runtime-оценке и заданном доступе к кадрам. Для [let]
    индукционная гипотеза правой части используется дважды по смыслу:
    для исходной проверки и для каждого обращения к охраняемому закону
    после открытия обобщения. Старые схемы сохраняют доступ при этом
    открытии; в корне доступ выводится из представления окружения. *)
Theorem hm_sem_uniform_sound :
  forall g e t, hm_has_type g e t ->
  forall nu keys local rho bound level,
  (forall x, proof_term bound level (nu x)) ->
  hm_sem_frame_access nu g keys
    (local ++ marked_solution_context rho (marked_translate_context hm_context))
    bound level ->
  context_wf bound level
    (erase_context
      (local ++ marked_solution_context rho (marked_translate_context hm_context))) ->
  proof_term bound level (hm_names keys) ->
  exists height rank,
    ranked_uniform height rank bound level
      (local ++ marked_solution_context rho (marked_translate_context hm_context))
      Empty_set closed_environment
      (MGAtom hm_typeof
        (args3 (encode_expr e) (hm_names keys) (hm_sem_type nu t))).
Proof.
  intros g e t Typ. induction Typ;
    intros nu keys local rho bound level Valid Access WF Names; simpl.
  - eapply hm_sem_uniform_variable; eauto.
    apply hm_sem_type_wf. auto.
  - exists 2, 0.
    eapply RU_atom with (c := hm_static_solved_closure rho type_int).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. auto.
    + cbn [hm_static_solved_closure type_int marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := hm_names keys); [exact Names|].
      apply RUB_fact. rewrite instantiate_runtime.
      cbn [instantiate extend_environment args3 v0 hint tint]. reflexivity.
  - exists 2, 0.
    eapply RU_atom with (c := hm_static_solved_closure rho type_bool).
    + apply in_or_app. right. apply hm_static_solved_closure_member.
      unfold hm_program. simpl. auto.
    + cbn [hm_static_solved_closure type_bool marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := hm_names keys); [exact Names|].
      apply RUB_fact. rewrite instantiate_runtime.
      cbn [instantiate extend_environment args3 v0 hbool tbool]. reflexivity.
  - set (key := (bound, S level)).
    set (aval := hm_sem_type nu a).
    set (bval := hm_sem_type nu b).
    set (tail := local ++ marked_solution_context rho
      (marked_translate_context hm_context)).
    assert (A : proof_term bound level aval).
    { unfold aval. apply hm_sem_type_wf. auto. }
    assert (B : proof_term bound level bval).
    { unfold bval. apply hm_sem_type_wf. auto. }
    assert (ArrowWF : proof_term bound level (tarrow aval bval)).
    { unfold tarrow. repeat apply hm_synth_con_witness; auto.
      unfold proof_term, ids_below. simpl. firstorder. }
    assert (BodyWF : proof_term bound level (encode_expr e)).
    { apply hm_synth_ground_witness, encode_expr_ground. }
    assert (KeyWF : proof_term (S bound) (S level) (Terms.EVar key)).
    { unfold key, proof_term, ids_below. simpl. split.
      - intros i [E|[]]. subst. lia.
      - lia. }
    assert (NamesLift : proof_term (S bound) (S level) (hm_names keys)).
    { eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact Names]. }
    assert (NamesNew : proof_term (S bound) (S level) (hm_names (key :: keys))).
    { cbn [hm_names hcons]. repeat apply hm_synth_con_witness; auto.
      unfold proof_term, ids_below. simpl. firstorder. }
    assert (ValidLift : forall x, proof_term (S bound) (S level) (nu x)).
    { intros x. eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|apply Valid]. }
    assert (TailWF : context_wf (S bound) (S level) (erase_context tail)).
    { eapply (context_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact WF]. }
    set (e0 := solution_environment rho closed_environment).
    set (e1 := extend_environment (encode_expr e) e0).
    set (e2 := extend_environment (hm_names keys) e1).
    set (e3 := extend_environment (tarrow aval bval) e2).
    set (e4 := extend_environment aval e3).
    set (e5 := extend_environment bval e4).
    set (e6 := extend_environment (Terms.EVar key) e5).
    set (dynamic := {| marked_binders := option (option (option (option
      (option (option Empty_set)))));
      marked_body := MDAtom hm_binding
        (Con (BVar None) (BVar (Some (Some None))));
      marked_env := e6 |}).
    assert (Env5WF : environment_wf bound level e5).
    { unfold e5, e4, e3, e2, e1, e0.
      apply hm_synth_extend_environment_wf; [|exact B].
      apply hm_synth_extend_environment_wf; [|exact A].
      apply hm_synth_extend_environment_wf; [|exact ArrowWF].
      apply hm_synth_extend_environment_wf; [|exact Names].
      apply hm_synth_extend_environment_wf; [|exact BodyWF].
      intros []. }
    assert (Env6WF : environment_wf (S bound) (S level) e6).
    { unfold e6. apply hm_synth_extend_environment_wf; [|exact KeyWF].
      intros x. eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|apply Env5WF]. }
    assert (NextWF : context_wf (S bound) (S level)
      (erase_context (dynamic :: tail))).
    { cbn [erase_context]. constructor; [|exact TailWF].
      unfold dynamic, erase_closure, closure_wf. simpl.
      split; [exact Env6WF|]. simpl. tauto. }
    assert (TailAccess : hm_sem_frame_access nu g keys (dynamic :: tail)
      (S bound) (S level)).
    { eapply hm_sem_frame_access_mono; [exact Access|lia|lia|].
      unfold incl. intros c C. now right. }
    assert (NextAccess : hm_sem_frame_access nu (mono a :: g) (key :: keys)
      (dynamic :: tail) (S bound) (S level)).
    { apply hm_sem_frame_access_cons; [exact TailAccess|].
      intros n l later witness N L Included LaterWF Witness TypeWF.
      exists 1, 0.
      eapply RU_atom with (c := dynamic).
      - apply Included. now left.
      - unfold dynamic. cbn [marked_binders marked_body marked_env].
        apply RUB_fact. rewrite instantiate_runtime.
        unfold hm_sem_scheme, hm_sem_override, mono, e6, e5, e4, aval.
        cbn [instantiate extend_environment]. reflexivity. }
    destruct (IHTyp nu (key :: keys) (dynamic :: local) rho (S bound) (S level)
      ValidLift NextAccess NextWF NamesNew) as [height [rank Body]].
    exists (S (S (S (S (S (S (S (S (S (S height)))))))))), rank.
    eapply RU_atom with (c := hm_static_solved_closure rho type_lam).
    + unfold tail. apply in_or_app. right.
      apply hm_static_solved_closure_member. unfold hm_program. simpl. tauto.
    + cbn [hm_static_solved_closure type_lam marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := encode_expr e); [exact BodyWF|].
      eapply RUB_forall with (witness := hm_names keys); [exact Names|].
      eapply RUB_forall with (witness := tarrow aval bval); [exact ArrowWF|].
      eapply RUB_rule.
      * rewrite instantiate_runtime.
        cbn [instantiate extend_environment args3 hlam tarrow v0 v1 v2].
        reflexivity.
      * eapply RU_exists with (t := aval); [exact A|].
        eapply RU_exists with (t := bval); [exact B|].
        replace rank with (conjunction_rank false 0 rank)
          by (unfold conjunction_rank; simpl; lia).
        eapply (RU_and (S (S height)) 0 rank bound level _ _ _ false).
        -- apply RU_eq. cbn [instantiate extend_environment tarrow v0 v1 v2].
           reflexivity.
        -- apply RU_forall.
           ++ exact WF.
           ++ exact Env5WF.
           ++ cbn [erase_goal erase_clause marked_solution_goal
                marked_solution_clause marked_translate_goal marked_translate_clause
                goal_wf clause_wf formula_term_wf binding_fact typeof args3 hcons
                v0 v1 v2 v3 v4 v5 solution_term]. tauto.
           ++ apply RU_implies.
              eapply hm_ranked_atom_instantiate_transport; [|exact Body].
              rewrite instantiate_runtime.
              cbn [instantiate extend_environment args3 hcons v0 v1 v2 v3
                v4 v5 e6 e5 e4 e3 e2 e1 e0 key].
              reflexivity.
  - destruct (IHTyp1 nu keys local rho bound level Valid Access WF Names)
      as [hf [rf Left]].
    destruct (IHTyp2 nu keys local rho bound level Valid Access WF Names)
      as [he [re Right]].
    assert (A : proof_term bound level (hm_sem_type nu a)).
    { apply hm_sem_type_wf. auto. }
    assert (B : proof_term bound level (hm_sem_type nu b)).
    { apply hm_sem_type_wf. auto. }
    destruct (hm_sem_uniform_app_rule rho local keys bound level f e
      (hm_sem_type nu a) (hm_sem_type nu b) hf rf he re Names A B Left Right)
      as [h Result].
    now exists h, (Nat.max rf re).
  - destruct (IHTyp1 nu keys local rho bound level Valid Access WF Names)
      as [h1 [r1 Left]].
    destruct (IHTyp2 nu keys local rho bound level Valid Access WF Names)
      as [h2 [r2 Right]].
    assert (A : proof_term bound level (hm_sem_type nu a)).
    { apply hm_sem_type_wf. auto. }
    assert (B : proof_term bound level (hm_sem_type nu b)).
    { apply hm_sem_type_wf. auto. }
    destruct (hm_sem_uniform_pair_rule rho local keys bound level e1 e2
      (hm_sem_type nu a) (hm_sem_type nu b) h1 r1 h2 r2 Names A B Left Right)
      as [h Result].
    now exists h, (Nat.max r1 r2).
  - set (key := (bound, S level)).
    set (value_type := hm_sem_type nu a).
    set (result_type := hm_sem_type nu b).
    set (base := marked_solution_context rho (marked_translate_context hm_context)).
    set (tail := local ++ base).
    assert (ValueWF : proof_term bound level value_type).
    { unfold value_type. apply hm_sem_type_wf. auto. }
    assert (ResultWF : proof_term bound level result_type).
    { unfold result_type. apply hm_sem_type_wf. auto. }
    assert (ValueExprWF : proof_term bound level (encode_expr rhs)).
    { apply hm_synth_ground_witness, encode_expr_ground. }
    assert (BodyExprWF : proof_term bound level (encode_expr body)).
    { apply hm_synth_ground_witness, encode_expr_ground. }
    assert (KeyWF : proof_term (S bound) (S level) (Terms.EVar key)).
    { unfold key, proof_term, ids_below. simpl. split.
      - intros i [E|[]]. subst. lia.
      - lia. }
    assert (NamesLift : proof_term (S bound) (S level) (hm_names keys)).
    { eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact Names]. }
    assert (NamesNew : proof_term (S bound) (S level) (hm_names (key :: keys))).
    { cbn [hm_names hcons]. repeat apply hm_synth_con_witness; auto.
      unfold proof_term, ids_below. simpl. firstorder. }
    assert (ValueLift : proof_term (S bound) (S level) value_type).
    { eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact ValueWF]. }
    assert (ValidLift : forall x, proof_term (S bound) (S level) (nu x)).
    { intros x. eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|apply Valid]. }
    assert (TailWF : context_wf (S bound) (S level) (erase_context tail)).
    { eapply (context_wf_mono _ bound (S bound) level (S level));
        [lia|lia|exact WF]. }
    assert (LiftAccess : hm_sem_frame_access nu g keys tail (S bound) (S level)).
    { eapply hm_sem_frame_access_mono; [exact Access|lia|lia|].
      unfold incl. auto. }
    destruct (IHTyp1 nu keys local rho (S bound) (S level)
      ValidLift LiftAccess TailWF NamesLift) as [query_height [query_rank Query]].
    set (e0 := solution_environment rho closed_environment).
    set (e1 := extend_environment (encode_expr rhs) e0).
    set (e2 := extend_environment (encode_expr body) e1).
    set (e3 := extend_environment (hm_names keys) e2).
    set (e4 := extend_environment result_type e3).
    set (e5 := extend_environment (Terms.EVar key) e4).
    set (e6 := extend_environment value_type e5).
    set (law := marked_law 1
      (MGAtom hm_typeof (args3 v6 v4 v0))
      (MDAtom hm_binding (Con v2 v0)) :
        marked_clause (option (option (option (option (option
          (option Empty_set))))))).
    set (dynamic := {| marked_binders := option (option (option (option
      (option (option Empty_set)))));
      marked_body := law; marked_env := e6 |}).
    assert (Env4WF : environment_wf bound level e4).
    { unfold e4, e3, e2, e1, e0.
      apply hm_synth_extend_environment_wf; [|exact ResultWF].
      apply hm_synth_extend_environment_wf; [|exact Names].
      apply hm_synth_extend_environment_wf; [|exact BodyExprWF].
      apply hm_synth_extend_environment_wf; [|exact ValueExprWF].
      intros []. }
    assert (Env6WF : environment_wf (S bound) (S level) e6).
    { unfold e6, e5. apply hm_synth_extend_environment_wf; [|exact ValueLift].
      apply hm_synth_extend_environment_wf; [|exact KeyWF].
      intros z. eapply (runtime_wf_mono _ bound (S bound) level (S level));
        [lia|lia|apply Env4WF]. }
    assert (NextWF : context_wf (S bound) (S level)
      (erase_context (dynamic :: tail))).
    { cbn [erase_context]. constructor; [|exact TailWF].
      unfold dynamic, erase_closure, closure_wf. simpl.
      split; [exact Env6WF|]. unfold law.
      change ((True /\ (True /\ True)) /\ (True /\ True)). tauto. }
    assert (LawAt : hm_lexical_law_at keys key (encode_expr rhs)
      (marked_env dynamic) (marked_body dynamic)).
    { unfold dynamic, law, e6, e5, e4, e3, e2, e1. simpl.
      eapply hm_marked_rule_law_lexical_at
        with (value := v5) (names := v3) (b := Some None)
          (F := encode_expr rhs); simpl; eauto using encode_expr_ground. }
    assert (TailAccess : hm_sem_frame_access nu g keys (dynamic :: tail)
      (S bound) (S level)).
    { eapply hm_sem_frame_access_mono; [exact Access|lia|lia|].
      unfold incl. intros c C. now right. }
    assert (NextAccess : hm_sem_frame_access nu (Gen g a :: g) (key :: keys)
      (dynamic :: tail) (S bound) (S level)).
    { apply hm_sem_frame_access_cons; [exact TailAccess|].
      intros n l later witness N L Included LaterWF Witness TypeWF.
      set (nu' := hm_sem_override (gen_vars g a) nu witness).
      assert (Valid' : forall x, proof_term n l (nu' x)).
      { unfold nu'. apply hm_sem_override_wf.
        - intros x. eapply (runtime_wf_mono _ bound n level l);
            [lia|lia|apply Valid].
        - exact Witness. }
      assert (BaseIncluded : incl base later).
      { unfold incl. intros c C. apply Included. right. unfold tail.
        apply in_or_app. now right. }
      assert (ExtendedWF : context_wf n l (erase_context (later ++ base))).
      { now apply hm_sem_context_duplicate_wf. }
      assert (OldAccess : hm_sem_frame_access nu' g keys (later ++ base) n l).
      { eapply (hm_sem_frame_access_mono nu' g keys tail bound level n l
          (later ++ base)).
        - unfold nu'. now apply hm_sem_frame_access_generalization.
        - lia.
        - lia.
        - unfold incl. intros c C. apply in_or_app. left.
          apply Included. now right. }
      assert (OldNames : proof_term n l (hm_names keys)).
      { eapply (runtime_wf_mono _ bound n level l); [lia|lia|exact Names]. }
      destruct (IHTyp1 nu' keys later rho n l Valid' OldAccess ExtendedWF OldNames)
        as [h [r RHS]].
      assert (RHSHere : ranked_uniform h r n l later Empty_set closed_environment
        (MGAtom hm_typeof (args3 (encode_expr rhs) (hm_names keys)
          (hm_sem_scheme nu witness (Gen g a))))).
      { change (ranked_uniform h r n l later Empty_set closed_environment
          (MGAtom hm_typeof (args3 (encode_expr rhs) (hm_names keys)
            (hm_sem_type nu' a)))).
        eapply hm_sem_context_duplicate_remove; [exact BaseIncluded|exact RHS]. }
      exists (S (S (S h))), r.
      eapply hm_sem_guarded_binding; [|exact LawAt|exact TypeWF|exact RHSHere].
      apply Included. now left. }
    destruct (IHTyp2 nu (key :: keys) (dynamic :: local) rho (S bound) (S level)
      ValidLift NextAccess NextWF NamesNew) as [body_height [body_rank Body]].
    set (common := Nat.max query_height body_height).
    exists (S (S (S (S (S (S (S (S (S (S common)))))))))),
      (S (Nat.max query_rank body_rank)).
    eapply RU_atom with (c := hm_static_solved_closure rho type_let).
    + unfold tail, base. apply in_or_app. right.
      apply hm_static_solved_closure_member. unfold hm_program. simpl. tauto.
    + cbn [hm_static_solved_closure type_let marked_translate_closure
        marked_solution_closure marked_translate_clause marked_solution_clause].
      eapply RUB_forall with (witness := encode_expr rhs); [exact ValueExprWF|].
      eapply RUB_forall with (witness := encode_expr body); [exact BodyExprWF|].
      eapply RUB_forall with (witness := hm_names keys); [exact Names|].
      eapply RUB_forall with (witness := result_type); [exact ResultWF|].
      eapply RUB_rule.
      * rewrite instantiate_runtime.
        cbn [instantiate extend_environment args3 hlet v0 v1 v2 v3].
        reflexivity.
      * apply RU_forall.
        -- exact WF.
        -- exact Env4WF.
        -- cbn [erase_goal erase_clause marked_solution_goal
             marked_solution_clause marked_translate_goal marked_translate_clause
             goal_wf clause_wf formula_term_wf marked_law marked_guard_close
             marked_guard typeof binding_fact args3 hcons
             v0 v1 v2 v3 v4 v5 v6 solution_term]. tauto.
        -- eapply RU_exists with (t := value_type); [exact ValueLift|].
           eapply ranked_rule_construct.
           ++ eapply hm_ranked_atom_instantiate_transport; [|].
              ** rewrite instantiate_runtime.
                 cbn [instantiate extend_environment args3 v0 v1 v2 v3 v4 v5].
                 reflexivity.
              ** eapply (proj1 hm_cover_ranked_height_monotone);
                   [exact Query|unfold common; lia].
           ++ eapply hm_ranked_atom_instantiate_transport; [|].
              ** rewrite instantiate_runtime.
                 cbn [instantiate extend_environment args3 hcons v0 v1 v2 v3 v4
                   e6 e5 e4 e3 e2 e1 e0 key]. reflexivity.
              ** eapply (proj1 hm_cover_ranked_height_monotone);
                   [exact Body|unfold common; lia].
Qed.
