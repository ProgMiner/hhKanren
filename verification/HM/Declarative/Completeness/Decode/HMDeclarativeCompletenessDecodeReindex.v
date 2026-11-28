From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms HM.Program.HMProgram HM.Declarative.HMDeclarativeSyntax
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeContext HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecode
  HM.Declarative.HMDeclarativeSubstitution
  HM.Declarative.Completeness.Decode.HMDeclarativeCompletenessDecodeInstance
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsRelative
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsPrincipal Unification.Unification
  Pure.PureFormulas HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Lexical.HMLexicalStack HM.Constraints.HMConstraintsExtraction
  HM.Constraints.HMConstraintsLayout HM.Constraints.HMConstraintsObservation
  HM.Constraints.HMConstraintsCanonical HM.Constraints.HMConstraintsModelInduction
  HM.Declarative.Completeness.Constraints.HMDeclarativeCompletenessConstraintsLayout
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Search.Freshness.RuleSearchFreshness.

(** * Конечное расширение инъективного кодирования имён

    Кодирование можно изменить вне конечной защищённой области, чтобы
    дать прообразы всем дополнительным листьям. В частности, это
    позволяет сохранить коды уже представленных схем. *)

(** Перестановка двух полных runtime-имён, включая их уровни;
    при совпадении аргументов она тождественна. *)
Definition hm_decl_swap_names (a b x : variable) : variable :=
  if variable_eq_dec x a then b
  else if variable_eq_dec x b then a else x.

(** Перестановка является инволюцией и потому не отождествляет имена. *)
Lemma hm_decl_swap_names_involutive : forall a b x,
  hm_decl_swap_names a b (hm_decl_swap_names a b x) = x.
Proof.
  intros a b x. unfold hm_decl_swap_names.
  repeat destruct (variable_eq_dec _ _); congruence.
Qed.

(** Относительная принципиальность может включать заранее заданную
    числовую границу, в частности ID результата, не закрепляя его
    значение как захваченное. *)
Lemma hm_decl_relative_empty_above :
  forall work ports fixed base,
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  scoped_instance fixed -> equations_model fixed work ->
  (forall x, In x ports -> hm_type_code (fun _ => False) (fixed x)) ->
  exists bound pi,
    base <= bound /\ scoped_instance pi /\ equations_model pi work /\
    (forall x, In x ports -> fst x < bound /\ pi x = fixed x) /\
    (forall x, fst x < bound -> hm_type_code (fun _ => False) (pi x)) /\
    (forall model, scoped_instance model -> equations_model model work ->
      (forall x, In x ports -> model x = fixed x) ->
      exists epsilon, scoped_instance epsilon /\
        forall x, fst x < bound ->
          model x = Terms.instance epsilon (pi x)).
Proof.
  intros work ports fixed base Work Scoped Model PortSorted.
  destruct (hm_relative_ports_bound ports) as [portBound PortBound].
  destruct (hm_decl_empty_store_sorted_principal work (Nat.max base portBound)
    Work ltac:(exists fixed; auto))
    as [bound [out [sigma [Above [_ [S [M [Sorted Principal]]]]]]]].
  assert (Old : forall x, In x ports -> fst x < bound).
  { intros x X. specialize (PortBound x X). lia. }
  assert (Factor : forall model, scoped_instance model ->
    equations_model model work -> exists delta, scoped_instance delta /\
      forall x, fst x < bound ->
        model x = Terms.instance delta (sigma x)).
  { intros model MS MM. destruct (Principal model MS MM) as [d [D [_ F]]].
    exists d. auto. }
  destruct (hm_relative_equations_principal work ports sigma fixed bound
    S M Sorted Old Scoped Model PortSorted Factor)
    as [pi [PS [PM [PT [PF Relative]]]]].
  exists bound, pi. split; [lia|]. split; [exact PS|]. split; [exact PM|].
  split.
  - intros x X. split; [now apply Old|now apply PF].
  - split; assumption.
Qed.

(** Инъективность перестановки не требует равенства функций. *)
Lemma hm_decl_swap_names_injective : forall a b x y,
  hm_decl_swap_names a b x = hm_decl_swap_names a b y -> x = y.
Proof.
  intros a b x y Equal.
  apply (f_equal (hm_decl_swap_names a b)) in Equal.
  now rewrite !hm_decl_swap_names_involutive in Equal.
Qed.

(** Конечный список индексов допускает новый натуральный индекс. *)
Lemma hm_decl_fresh_nat_index : forall xs : list nat, exists n, ~ In n xs.
Proof.
  intros xs.
  assert (Bound : exists m, forall x, In x xs -> x <= m).
  { induction xs as [|x xs [m IH]].
    - exists 0. intros y [].
    - exists (Nat.max x m). intros y [E|Y].
      + subst y. lia.
      + specialize (IH y Y). lia. }
  destruct Bound as [m Bound]. exists (S m). intro In.
  specialize (Bound (S m) In). lia.
Qed.

(** Одно дополнительное имя включается в образ кодирования, при этом все
    ранее закреплённые индексы и инъективность сохраняются буквально. *)
Lemma hm_decl_extend_one_name :
  forall (names : nat -> variable) (protected : list nat) (v : variable),
  (forall x y, names x = names y -> x = y) ->
  exists extended index,
    (forall x y, extended x = extended y -> x = y) /\
    (forall x, In x protected -> extended x = names x) /\
    extended index = v.
Proof.
  intros names protected v Inject.
  destruct (in_dec variable_eq_dec v (map names protected)) as [Present|Absent].
  - apply in_map_iff in Present as [index [Equal Member]].
    exists names, index. repeat split; auto.
  - destruct (hm_decl_fresh_nat_index protected) as [index Fresh].
    set (extended := fun x => hm_decl_swap_names (names index) v (names x)).
    exists extended, index. split.
    + intros x y Equal. apply Inject.
      now apply (hm_decl_swap_names_injective (names index) v).
    + split.
      * intros x Member. unfold extended, hm_decl_swap_names.
        destruct (variable_eq_dec (names x) (names index)) as [Same|Different].
        -- apply Inject in Same. subst x. contradiction.
        -- destruct (variable_eq_dec (names x) v) as [Same|Different'].
           ++ exfalso. apply Absent. rewrite <- Same. now apply in_map.
           ++ reflexivity.
      * unfold extended, hm_decl_swap_names.
        destruct (variable_eq_dec (names index) (names index)); congruence.
Qed.

(** Конечное множество runtime-имён включается в образ нового инъективного
    кодирования; значения на произвольном конечном наборе индексов
    сохраняются. Исходное кодирование не предполагается сюръективным. *)
Theorem hm_decl_extend_finite_names :
  forall (values : list variable) (names : nat -> variable) (protected : list nat),
  (forall x y, names x = names y -> x = y) ->
  exists extended,
    (forall x y, extended x = extended y -> x = y) /\
    (forall x, In x protected -> extended x = names x) /\
    (forall v, In v values -> exists x, extended x = v).
Proof.
  induction values as [|v values IH]; intros names protected Inject.
  - exists names. repeat split; auto. intros v [].
  - destruct (hm_decl_extend_one_name names protected v Inject)
      as [middle [index [MidInject [Preserve Value]]]].
    destruct (IH middle (index :: protected) MidInject)
      as [extended [ExtInject [Keep Cover]]].
    exists extended. split; [exact ExtInject|]. split.
    + intros x Member. rewrite Keep by now right. now apply Preserve.
    + intros w [Equal|Member].
      * subst w. exists index. rewrite Keep by now left. exact Value.
      * now apply Cover.
Qed.

(** Согласие отображений только на свободных именах сохраняет код типа. *)
Lemma hm_decl_encode_type_finite_names : forall t names extended,
  (forall x, In x (type_fv t) -> extended x = names x) ->
  encode_type extended t = encode_type names t.
Proof.
  induction t; intros names extended Agree; simpl in *; try reflexivity.
  - now rewrite Agree by now left.
  - unfold tarrow in *. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
  - unfold tpair in *. simpl. f_equal; f_equal.
    + apply IHt1. intros x X. apply Agree, in_or_app. now left.
    + apply IHt2. intros x X. apply Agree, in_or_app. now right.
Qed.

(** Для буквального сохранения схемы защищаются как все имена её тела,
    так и все связанные имена, включая вакуумные кванторы. *)
Definition hm_decl_scheme_names (s : hm_scheme) : list nat :=
  scheme_bound s ++ type_fv (scheme_body s).

(** Код представленного кадра сохраняется, если на всех этих конечных
    именах отображения совпадают. *)
Lemma hm_decl_scheme_frame_finite_names : forall names extended key s,
  (forall x, In x (hm_decl_scheme_names s) -> extended x = names x) ->
  hm_decl_scheme_frame extended key s = hm_decl_scheme_frame names key s.
Proof.
  intros names extended key s Agree. unfold hm_decl_scheme_frame.
  assert (Bound : map extended (scheme_bound s) = map names (scheme_bound s)).
  { apply map_ext_in. intros x X. apply Agree.
    unfold hm_decl_scheme_names. apply in_or_app. now left. }
  assert (Body : encode_type extended (scheme_body s) =
      encode_type names (scheme_body s)).
  { apply hm_decl_encode_type_finite_names. intros x X. apply Agree.
    unfold hm_decl_scheme_names. apply in_or_app. now right. }
  now rewrite Bound, Body.
Qed.

(** Лексическое представление Γ сохраняется буквально, а не только по
    свободной поддержке, если защищены имена всех его схем. *)
Lemma hm_decl_context_finite_names :
  forall names extended g keys ctx,
  hm_decl_context_representation names g keys ctx ->
  (forall s x, In s g -> In x (hm_decl_scheme_names s) ->
    extended x = names x) ->
  hm_decl_context_representation extended g keys ctx.
Proof.
  intros names extended g keys ctx [Unique [Length Context]] Agree.
  split; [exact Unique|]. split; [exact Length|].
  rewrite Context. apply map_ext_in. intros [s key] Member. simpl. symmetry.
  apply hm_decl_scheme_frame_finite_names. intros x X.
  apply Agree with (s := s); [|exact X].
  apply in_combine_l in Member. exact Member.
Qed.

(** Сортированный принципиальный runtime-тип всегда декодируется после
    конечного переиндексирования. Новое инъективное отображение сохраняет
    буквально и представленный Γ, и закодированный целевой тип. *)
Theorem hm_decl_reindex_sorted_principal :
  forall names g keys ctx result principal,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  hm_type_code (fun _ => False) principal ->
  exists extended decoded,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended result = encode_type names result /\
    encode_type extended decoded = principal /\
    (forall x, In x (type_fv result) -> extended x = names x) /\
    (forall s x, In s g -> In x (hm_decl_scheme_names s) ->
      extended x = names x).
Proof.
  intros names g keys ctx result principal Inject Rep Sorted.
  set (protected := type_fv result ++ flat_map hm_decl_scheme_names g).
  destruct (hm_decl_extend_finite_names (term_logical_support principal)
    names protected Inject) as [extended [ExtInject [Keep Cover]]].
  assert (ResultAgree : forall x, In x (type_fv result) ->
    extended x = names x).
  { intros x X. apply Keep. unfold protected. apply in_or_app. now left. }
  assert (ContextAgree : forall s x, In s g ->
    In x (hm_decl_scheme_names s) -> extended x = names x).
  { intros s x S X. apply Keep. unfold protected. apply in_or_app. right.
    apply in_flat_map. exists s. auto. }
  destruct (hm_decl_decode_sorted_type extended principal Sorted)
    as [decoded Decode].
  { intros v Occ. apply Cover. now apply runtime_support_occurs. }
  exists extended, decoded. split; [exact ExtInject|].
  split; [eapply hm_decl_context_finite_names; eauto|].
  split; [now apply hm_decl_encode_type_finite_names|].
  split; [exact Decode|]. auto.
Qed.

(** Свободное имя окружения обязательно содержится в теле одной из его
    схем и потому защищается при конечном переиндексировании. *)
Lemma hm_decl_env_fv_scheme_names : forall g x,
  In x (env_fv g) ->
  exists s, In s g /\ In x (hm_decl_scheme_names s).
Proof.
  intros g x InEnv. unfold env_fv in InEnv.
  apply in_flat_map in InEnv as [s [S X]].
  apply scheme_fv_spec in X as [Body _].
  exists s. split; [exact S|].
  unfold hm_decl_scheme_names. apply in_or_app. now right.
Qed.

(** Условная общая схема из относительного принципиального решения:
    переиндексирование строится внутри доказательства и не ограничивает
    произвольные модели переименованиями. Результат и представление Γ
    сохраняются буквально; любая совместимая модель данного layout с
    закодированным целевым типом даёт экземпляр одной схемы. *)
Theorem hm_decl_reindexed_relative_gen :
  forall names g keys ctx result work bound pi slot,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  fst slot < bound ->
  hm_type_code (fun _ => False) (pi slot) ->
  (forall x, In x (env_fv g) ->
    fst (names x) < bound /\ pi (names x) = LVar (names x)) ->
  (forall model, scoped_instance model -> equations_model model work ->
    (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
    exists epsilon, scoped_instance epsilon /\
      forall x, fst x < bound ->
        model x = Terms.instance epsilon (pi x)) ->
  exists extended principal,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended result = encode_type names result /\
    encode_type extended principal = pi slot /\
    (forall model, scoped_instance model -> equations_model model work ->
      (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
      model slot = encode_type names result ->
      HMDeclarativeSyntax.instance (Gen g principal) result).
Proof.
  intros names g keys ctx result work bound pi slot Inject Rep Slot Sorted
    Ports Relative.
  destruct (hm_decl_reindex_sorted_principal names g keys ctx result (pi slot)
    Inject Rep Sorted) as [extended [principal [ExtInject [ExtRep
      [Target [TypeCode [ResultNames ContextNames]]]]]]].
  assert (EnvNames : forall x, In x (env_fv g) -> extended x = names x).
  { intros x X. destruct (hm_decl_env_fv_scheme_names g x X)
      as [s [S Member]]. now apply (ContextNames s x S). }
  exists extended, principal. split; [exact ExtInject|].
  split; [exact ExtRep|]. split; [exact Target|]. split; [exact TypeCode|].
  intros model Scoped Model Env Goal.
  eapply (hm_decl_relative_principal_gen_instance
    extended g work bound pi slot principal).
  - exact ExtInject.
  - exact Slot.
  - symmetry. exact TypeCode.
  - intros x X. rewrite (EnvNames x X). now apply Ports.
  - intros m S M A. apply Relative; auto.
    intros x X. specialize (A x X). now rewrite (EnvNames x X) in A.
  - exact Scoped.
  - exact Model.
  - intros x X. rewrite (EnvNames x X). now apply Env.
  - now rewrite Target.
Qed.

(** Из совместной модели сортированной системы строится одна
    декларативная схема, покрывающая любой её закодированный результат при
    фиксированном представленном Γ. Принципиальность и конечное изменение
    кодирования доказываются здесь; декларативный вывод не предполагается.

    Фиксация свободных портов описывает буквальное представление данного
    Γ. За его пределами допускаются произвольные scoped-образы модели. *)
Theorem hm_decl_system_relative_gen :
  forall names g keys ctx result work slot fixed,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) work ->
  scoped_instance fixed -> equations_model fixed work ->
  (forall x, In x (env_fv g) -> fixed (names x) = LVar (names x)) ->
  exists extended principal bound pi,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended result = encode_type names result /\
    scoped_instance pi /\ equations_model pi work /\
    fst slot < bound /\ encode_type extended principal = pi slot /\
    (forall model, scoped_instance model -> equations_model model work ->
      (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
      model slot = encode_type names result ->
      HMDeclarativeSyntax.instance (Gen g principal) result).
Proof.
  intros names g keys ctx result work slot fixed Inject Rep Work Scoped Model Env.
  set (ports := map names (env_fv g)).
  assert (PortSorted : forall v, In v ports ->
    hm_type_code (fun _ => False) (fixed v)).
  { intros v V. unfold ports in V. apply in_map_iff in V as [x [<- X]].
    rewrite (Env x X). constructor. }
  destruct (hm_decl_relative_empty_above work ports fixed (S (fst slot))
    Work Scoped Model PortSorted)
    as [bound [pi [Above [PiScoped [PiModel [Port [Sorted Relative]]]]]]].
  assert (Old : fst slot < bound) by lia.
  assert (EnvPorts : forall x, In x (env_fv g) ->
    fst (names x) < bound /\ pi (names x) = LVar (names x)).
  { intros x X. assert (V : In (names x) ports).
    { unfold ports. now apply in_map. }
    destruct (Port _ V) as [Below Equal]. rewrite Equal, (Env x X). auto. }
  assert (Rel : forall m, scoped_instance m -> equations_model m work ->
    (forall x, In x (env_fv g) -> m (names x) = LVar (names x)) ->
    exists epsilon, scoped_instance epsilon /\
      forall x, fst x < bound ->
        m x = Terms.instance epsilon (pi x)).
  { intros m S M A. apply Relative; auto.
    intros v V. unfold ports in V. apply in_map_iff in V as [x [<- X]].
    rewrite (Env x X). now apply A. }
  destruct (hm_decl_reindexed_relative_gen names g keys ctx result work bound
    pi slot Inject Rep Old (Sorted slot Old) EnvPorts Rel)
    as [extended [principal [ExtInject [ExtRep [Target [TypeCode Every]]]]]].
  exists extended, principal, bound, pi.
  split; [exact ExtInject|]. split; [exact ExtRep|]. split; [exact Target|].
  split; [exact PiScoped|]. split; [exact PiModel|]. split; [exact Old|].
  split; [exact TypeCode|exact Every].
Qed.

(** Из чистого вывода извлекается допустимая модель фактического layout,
    которая сохраняет старые свободные имена Γ. Относительная
    принципиальность и конечное переиндексирование дают одну схему:
    любая модель этой же системы, фиксирующая эти имена и кодирующая
    целевой тип в выходном порте, даёт экземпляр схемы. Декларативный
    вывод и извлечение моделей для отдельных обращений к [let] не
    входят в это утверждение. *)
Theorem hm_decl_ranked_layout_relative_gen :
  forall names g keys ctx result source h r proof_bound level rho
    stack_names frames local e slot start out,
  (forall x y, names x = names y -> x = y) ->
  hm_decl_context_representation names g keys ctx ->
  scoped_instance rho ->
  hm_observed_stack rho stack_names frames local ->
  hm_lexical_stack stack_names local ->
  hm_layout_stack_linear frames ->
  Forall hm_decl_layout_frame_sorted frames ->
  hm_ground_expression e ->
  fst slot < start ->
  (forall x, In x (hm_observed_frames_support frames) -> fst x < start) ->
  (forall x, In x (env_fv g) ->
    fst (names x) < start /\ rho (names x) = LVar (names x)) ->
  ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source
      (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names stack_names) (rho slot))) ->
  hm_layout_expr frames e (LVar slot) start level out ->
  exists extended principal bound pi,
    (forall x y, extended x = extended y -> x = y) /\
    hm_decl_context_representation extended g keys ctx /\
    encode_type extended result = encode_type names result /\
    scoped_instance pi /\ equations_model pi (hm_layout_work out) /\
    fst slot < bound /\ encode_type extended principal = pi slot /\
    (forall model, scoped_instance model ->
      equations_model model (hm_layout_work out) ->
      (forall x, In x (env_fv g) -> model (names x) = LVar (names x)) ->
      model slot = encode_type names result ->
      HMDeclarativeSyntax.instance (Gen g principal) result).
Proof.
  intros names g keys ctx result source h r proof_bound level rho stack_names
    frames local e slot start out Inject Rep Scoped Stack Lexical Linear Frames
    Ground Slot FrameBound Env Derivation Layout.
  assert (TargetBound : ids_below start (LVar slot)).
  { unfold ids_below. simpl. intros i [E|[]]. now subst i. }
  assert (Derivation' : ranked_uniform h r proof_bound level
    (local ++ marked_solution_context source (marked_translate_context hm_context))
    Empty_set closed_environment
    (MGAtom hm_typeof
      (args3 e (hm_names stack_names) (Terms.instance rho (LVar slot))))).
  { exact Derivation. }
  destruct (hm_observed_canonical_layout_model source h r proof_bound level rho
    stack_names frames local e (LVar slot) start out Scoped Stack Lexical Linear
    Ground TargetBound FrameBound Derivation' Layout)
    as [table [_ [_ [S [Same [_ M]]]]]].
  assert (Work : Forall (fun ab =>
    hm_type_code (fun _ => False) (fst ab) /\
    hm_type_code (fun _ => False) (snd ab)) (hm_layout_work out)).
  { eapply hm_decl_layout_sorted; [exact Layout|exact Frames|constructor]. }
  eapply hm_decl_system_relative_gen; [exact Inject|exact Rep|exact Work|
    exact S|exact M|].
  intros x X. destruct (Env x X) as [Old Fixed].
  rewrite (Same (names x) Old). exact Fixed.
Qed.
