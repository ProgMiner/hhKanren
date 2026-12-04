From Stdlib Require Import List.
Require Import Terms Store Streams
  Substitution.SubstitutionNormal Rule.Search.RuleSearch
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalSuppliedFrames
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeTypeCodec
  HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeContextRepresentation
  HM.Declarative.HMDeclarativeEquivalence
  HM.Declarative.HMDeclarativeForallEquivalence
  HM.Declarative.Completeness.HMDeclarativeCompletenessCommon
  HM.W.HMWExecution.

(** * Экземпляры главного типа W и представляющие ответы

    Теперь декларативная типизация служит общим звеном для вычислимого W
    и поиска Rule. В одном Γ и для одного выражения сравниваем экземпляры
    главной схемы с тем, какие решения представляют ответы. Это ещё не
    чтение главного типа из самого хранилища: оно потребует отдельного
    результата для фиксированного запроса с открытым портом. *)

(** ** Экземпляры результата W и декларативная типизация *)

(** W при успехе возвращает главный монотип; [Gen] обобщает его
    относительно Γ. Принимаются в точности экземпляры этой схемы.
    При отказе не принимается ни один тип. *)
Definition hm_w_accepts (g : hm_env) (e : hm_expr) (t : hm_type) : Prop :=
  match hm_w_infer g e with
  | Some principal => HMDeclarativeSyntax.instance (Gen g principal) t
  | None => False
  end.

(** Вычисленная W схема и декларативное отношение имеют те же типы. *)
Theorem hm_w_accepts_iff_typing : forall g e t,
  hm_w_accepts g e t <-> hm_has_type g e t.
Proof.
  intros g e t. unfold hm_w_accepts.
  destruct (hm_w_infer g e) as [p|] eqn:W.
  - destruct (hm_w_infer_principal g e p W) as [Typed Covers].
    split; [eapply hm_decl_gen_instance_typable; exact Typed|exact (Covers t)].
  - split; [contradiction|].
    intro Typed. apply hm_w_infer_failure in W. apply W. now exists t.
Qed.

(** У закодированного экземпляра только одно декодирование. Поэтому
    сравнивается именно тип и выражение, заданные на входе сравнения. *)
Local Lemma hm_w_accepts_iff_instance : forall gamma E T e t,
  e = encode_expr E ->
  t = hm_open_eigen_encode_type T ->
  (hm_w_accepts gamma E T <->
    exists E' T', e = encode_expr E' /\
      t = hm_open_eigen_encode_type T' /\ hm_has_type gamma E' T').
Proof.
  intros gamma E T e t Expr TypeEq. rewrite hm_w_accepts_iff_typing.
  split.
  - intro D. now exists E, T.
  - intros [E' [T' [Expr' [Type' D]]]].
    assert (E' = E) by (apply encode_expr_injective; congruence).
    assert (T' = T) by (apply hm_open_eigen_encode_injective; congruence).
    now subst E' T'.
Qed.

(** ** Представляющие ответы атомарного запроса и телескопа *)

(** Для атомарного запроса заданы [E], [T], [gamma] и модель хранилища
    [rho], допустимая по уровням. Она задаёт коды уже выбранных [E] и [T]
    и вместе с предоставленными кадрами представляет Γ. Начальный лист
    структурно корректен, его хранилище нормализуемо.
    W принимает [T] тогда и только тогда, когда в каждом исполнении
    есть ответ, представляющий [rho] на исходной границе имён. Это
    сравнение с экземпляром, а не с собственной нормальной формой
    состояния ответа. *)
Theorem hm_w_iff_fohh_answer :
  forall local env e t gamma E T keys level s
    (N : store_normalizes (store s)) rho,
  hm_supplied_frames keys local ->
  hm_open_context_representation rho env local gamma keys ->
  Terms.subst_logical rho e = encode_expr E ->
  Terms.subst_logical rho t = hm_open_eigen_encode_type T ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  (hm_w_accepts gamma E T <->
   forall tr, RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
     (local ++ hm_context) closed_environment level (typeof e env t) s)) tr ->
   exists out, in_stream (RuleSearch.RAnswer out) tr /\
     represents_below (next_id s) rho out).
Proof.
  intros local env e t gamma E T keys level s N rho Stack Rep
    Expr TypeEq Root Model Scoped.
  rewrite (hm_w_accepts_iff_instance _ _ _ _ _ Expr TypeEq).
  rewrite (hm_open_context_instance_iff_answer local env e t gamma
    keys level s N rho Stack Rep Root Model Scoped).
  assert (Sort : hm_type_code (fun _ => True) (Terms.subst_logical rho t)).
  { rewrite TypeEq. apply hm_open_eigen_encode_sorted. }
  tauto.
Qed.

(** Если кадры представляют одно Γ при всех допустимых по уровням
    подстановках, отказ W исключает любой ответ на заданное выражение.
    Из фактического состояния берётся нормальная проекция типового
    терма; её исправление дало бы декларативный тип в Γ. Сортированность
    сырой проекции заранее не предполагается. Отсутствие ответа
    не является утверждением о завершении или наблюдаемом отказе поиска. *)
Theorem hm_w_failure_no_fohh_answer :
  forall local E t gamma keys level s,
  (forall rho, scoped_instance rho ->
    hm_open_context_representation rho (hm_names keys) local gamma keys) ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (typeof (encode_expr E) (hm_names keys) t) s ->
  hm_w_infer gamma E = None ->
  ~ exists out tr,
    RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
      (local ++ hm_context) closed_environment level
      (typeof (encode_expr E) (hm_names keys) t) s)) tr /\
    in_stream (RuleSearch.RAnswer out) tr.
Proof.
  intros local E t gamma keys level s Stable Root No [out [tr [Run Out]]].
  apply hm_w_infer_failure in No. apply No.
  destruct (hm_open_context_actual_answer_repaired _ _ _ _ _ _ _ _ _
    Stable Root Run Out) as [N Read].
  destruct (Read N) as [_ [T [_ Typed]]]. now exists T.
Qed.

(** При внешнем [forall] код заданного [T] получается из раскрытого
    типового шаблона той же фиксированной [rho]. Каждый квантор
    выделяет жёсткий параметр только для этого шаблона. Представляющий
    ответ наблюдается в трассе исходной цели; сравнение по-прежнему
    ведётся на границе до раскрытия кванторов. *)
Theorem hm_w_iff_fohh_forall_answer :
  forall k local env e t gamma E T keys level s
    (N : store_normalizes (store s)) rho,
  hm_supplied_frames keys local ->
  hm_open_context_representation rho env local gamma keys ->
  Terms.subst_logical rho e = encode_expr E ->
  Terms.subst_logical rho (hm_open_forall_type k level s t) =
    hm_open_eigen_encode_type T ->
  RuleSearch.leaf_wf (local ++ hm_context) closed_environment level
    (hm_open_forall_query k e env t) s ->
  store_model rho (store s) -> scoped_instance rho ->
  (hm_w_accepts gamma E T <->
   forall tr, RuleSearch.executes (RuleSearch.RRunning (RuleSearch.RLeaf
     (local ++ hm_context) closed_environment level
     (hm_open_forall_query k e env t) s)) tr ->
   exists out, in_stream (RuleSearch.RAnswer out) tr /\
     represents_below (next_id s) rho out).
Proof.
  intros k local env e t gamma E T keys level s N rho Stack Rep
    Expr TypeEq Root Model Scoped.
  pose proof (hm_open_forall_declarative_instance_iff_answer k local e env t
    gamma keys level s N rho Stack Rep Root Model Scoped) as R.
  unfold hm_open_forall_declarative_instance in R.
  rewrite (hm_w_accepts_iff_instance _ _ _ _ _ Expr TypeEq), R.
  assert (Sort : hm_type_code (fun _ => True)
    (Terms.subst_logical rho (hm_open_forall_type k level s t))).
  { rewrite TypeEq. apply hm_open_eigen_encode_sorted. }
  tauto.
Qed.
