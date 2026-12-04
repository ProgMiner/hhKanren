From Stdlib Require Import List Lia.
From Stdlib Require Arith.Cantor.
Import ListNotations.
Require Import Pure.PureSemanticsSolution.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Rule.RuleFormulas Rule.RuleTranslation
  Rule.Search.RuleSearch Rule.RuleTranslationContext
  Rule.Search.Invariants.RuleSearchInvariants
  HM.Program.HMProgram HM.Lexical.HMLexical HM.Lexical.HMLexicalReplay
  HM.Declarative.HMDeclarativeSyntax HM.Declarative.HMDeclarativeTyping
  HM.Declarative.HMDeclarativeEncoding HM.Declarative.HMDeclarativeTypeEncoding
  HM.Declarative.HMDeclarativeTypeCodec tests.HMDeclarativeOpenEmpty.

(** * Границы общезначимости частичного выражения *)

(** Пустое хранилище с одним выделенным идентификатором для дырки. *)
Definition open_expr_state : state :=
  {| store := StoreImpl.empty; next_id := 1 |}.

(** Вложенный шаблон с одной общей дыркой в обеих компонентах пары. *)
Definition open_expr_pair : runtime_term :=
  hpair (LVar (0, 0)) (LVar (0, 0)).

(** Новая дырка занимает только позицию тега, а не всё выражение. *)
Definition open_expr_tag : runtime_term := Con (LVar (0, 0)) hint.

(** В пустом хранилище все подстановки являются его моделями. *)
Lemma open_expr_store_model :
  forall rho, store_model rho (store open_expr_state).
Proof.
  intros rho x t H. simpl in H.
  rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** При пустом хранилище достаточно проверить имена самого запроса:
    статическая программа замкнута при любых границе и уровне. *)
Local Lemma open_expr_empty_root : forall e t bound level,
  RuleFormulas.goal_wf bound level (hm_query e t) ->
  RuleSearch.leaf_wf hm_context closed_environment level (hm_query e t)
    {| store := StoreImpl.empty; next_id := bound |}.
Proof.
  intros e t bound level G.
  unfold RuleSearch.leaf_wf, RuleSearch.state_wf, fresh_state, store_below,
    store_normalizes, scoped_store.
  simpl. split.
  - split.
    + intros x v H. rewrite StoreImpl.lookup_empty in H. discriminate.
    + split; intros x v H; rewrite StoreImpl.lookup_empty in H; discriminate.
  - split.
    + unfold hm_context, hm_program, RuleFormulas.context_wf,
        RuleFormulas.closure_wf.
      simpl. repeat (constructor; [split; [intros []|simpl; tauto]|]).
      constructor.
    + split; [intros []|exact G].
Qed.

(** Оба шаблона используют границу один и уровень ноль. *)
Lemma open_expr_root : forall e t,
  RuleFormulas.goal_wf 1 0 (hm_query e t) ->
  RuleSearch.leaf_wf hm_context closed_environment 0
    (hm_query e t) open_expr_state.
Proof. intros e t G. now apply open_expr_empty_root. Qed.

(** Существование дополнения не даёт ни общезначимости при тождественной
    подстановке, ни типизируемости всех синтаксически правильных дополнений.
    Подстановка [hint] даёт пару целых, а [hbool] — пару булевых. *)
Example open_expr_existential_not_universal :
  let e := open_expr_pair in
  let t := tpair tint tint in
  (exists rho, scoped_instance rho /\ store_model rho (store open_expr_state) /\
     hm_open_declarative_instance e t rho) /\
  (exists sigma, scoped_instance sigma /\
     store_model sigma (store open_expr_state) /\
     hm_ground_expression (Terms.subst_logical sigma e) /\
     hm_type_code (fun _ => False) (Terms.subst_logical sigma t) /\
     ~ hm_open_declarative_instance e t sigma) /\
  ~ open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t))
    (fun x => LVar x).
Proof.
  cbn zeta. split.
  - exists (fun _ => hint). split; [intros x; exact I|].
    split; [apply open_expr_store_model|].
    exists (EPair EInt EInt), (TPair TInt TInt).
    do 2 (split; [reflexivity|]). repeat constructor.
  - split.
    + exists (fun _ => hbool). split; [intros x; exact I|].
      split; [apply open_expr_store_model|].
      split; [repeat constructor|]. split; [apply encode_type_sorted with
        (t := TPair TInt TInt) (names := fun x => (x, 0))|].
      intros [E [T [Expr [TypeEq Typ]]]].
      assert (Expr' : E = EPair EBool EBool).
      { apply encode_expr_injective. now symmetry. }
      assert (Type' : T = TPair TInt TInt).
      { apply (encode_type_injective _ Cantor.of_nat_inj).
        now symmetry. }
      subst E T. inversion Typ; subst.
      match goal with H : hm_has_type [] EBool TInt |- _ => inversion H end.
    + eapply hm_open_expression_with_hole_not_valid
        with (s := open_expr_state) (level := 0);
        [apply open_expr_root|exact scoped_identity|discriminate].
      unfold open_expr_pair, hm_query, typeof, args3, hpair, hnil, tpair, tint.
      simpl. lia.
Qed.

(** Если разрешены только синтаксически правильные дополнения, их
    универсальная типизируемость тоже не означает общезначимости
    частичного экземпляра: правильный тег здесь единственен. *)
Example open_expr_all_sorted_not_raw :
  let e := open_expr_tag in
  let t := tarrow tint tint in
  (forall rho E, Terms.subst_logical rho e = encode_expr E ->
     hm_has_type [] E (TArrow TInt TInt)) /\
  (exists rho, scoped_instance rho /\ store_model rho (store open_expr_state) /\
     hm_open_declarative_instance e t rho) /\
  ~ open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t))
    (fun x => LVar x).
Proof.
  cbn zeta. split.
  - intros rho E Expr.
    change (Con (rho (0, 0)) hint = encode_expr E) in Expr.
    destruct E; simpl in Expr; try discriminate.
    + destruct n; discriminate.
    + injection Expr as _ Body.
      assert (E = EInt) by (apply encode_expr_injective; now symmetry).
      subst. repeat constructor.
  - split.
    + exists (fun _ => Cst 7). split; [intros x; exact I|].
      split; [apply open_expr_store_model|].
      exists (ELam EInt), (TArrow TInt TInt).
      do 2 (split; [reflexivity|]). repeat constructor.
    + eapply hm_open_expression_with_hole_not_valid
        with (s := open_expr_state) (level := 0);
        [apply open_expr_root|exact scoped_identity|discriminate].
      unfold open_expr_tag, hm_query, typeof, args3, hnil, tarrow, tint.
      simpl. lia.
Qed.

(** FOHH допускает выражения на месте типовых листьев: тождественная
    функция общезначима при типовом аргументе [tarrow hint hint].
    Это не обычный код монотипа; сорт нельзя убрать из эквивалентности
    декларативной типизации и общезначимости. *)
Example open_expr_unsorted_result_valid :
  let e := encode_expr (ELam (HMDeclarativeSyntax.EVar 0)) in
  let t := tarrow hint hint in
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal (hm_query e t))
    (fun x => LVar x) /\
  ~ hm_open_declarative_instance e t (fun x => LVar x).
Proof.
  cbn zeta. split.
  - eapply (hm_declarative_open_interpreted_valid _ _
      (ELam (HMDeclarativeSyntax.EVar 0)) (TArrow (TVar 0) (TVar 0))
      Cantor.of_nat 0 open_expr_state (fun x => LVar x) (fun _ => hint)).
    + exact Cantor.of_nat_inj.
    + apply open_expr_root. simpl. tauto.
    + apply scoped_identity.
    + intros x. exact I.
    + reflexivity.
    + reflexivity.
    + apply HT_Lam. eapply HT_Var; [reflexivity|].
      apply instance_mono. reflexivity.
  - intros [E [T [Expr [Eq Typ]]]].
    pose proof (encode_type_sorted (fun _ => False) Cantor.of_nat T)
      as Sort.
    rewrite <- Eq in Sort. cbn in Sort.
    apply (hm_hint_not_type (fun _ => False)).
    inversion Sort; subst; assumption.
Qed.

(** * Население заданных типов с жёстким именем *)

(** Жёсткий лист [a] уже доступен на уровне один. Для него и для
    логической дырки выражения выделены разные идентификаторы. *)
Local Definition open_expr_eigen : runtime_term := Terms.EVar (0, 1).

(** Дырка [LVar (1, 1)] занимает всё место выражения; поиск начинает
    выделять новые идентификаторы с двух. *)
Local Definition open_expr_eigen_state : state :=
  {| store := StoreImpl.empty; next_id := 2 |}.

(** Модель ответа дополняет только выражение и ничего не подставляет
    за жёсткие листья типа. *)
Local Definition open_expr_fill (E : hm_expr) (x : variable) : runtime_term :=
  if variable_eq_dec x (1, 1) then encode_expr E else LVar x.

(** Код декларативного выражения не содержит переменных FOHH, поэтому
    заполнение дырки сохраняет ограничение уровней. *)
Local Lemma open_expr_fill_scoped : forall E,
  scoped_instance (open_expr_fill E).
Proof.
  assert (Index : forall i level, scoped_term level (hm_index i)).
  { induction i; simpl; auto. }
  assert (Code : forall E level, scoped_term level (encode_expr E)).
  { induction E; simpl; auto. }
  intros E x. unfold open_expr_fill.
  destruct (variable_eq_dec x (1, 1)); simpl; auto.
Qed.

(** Заполнение неизвестного выражения даёт указанный код и оставляет
    заданный тип без изменений. Исходный запрос общезначим для этой
    модели, имеет трассу и выдаёт представляющий ответ в каждой трассе. *)
Local Definition open_expr_eigen_inhabits (t : runtime_term) (E : hm_expr)
    : Prop :=
  let e : runtime_term := LVar (1, 1) in
  let rho := open_expr_fill E in
  let g := hm_query e t in
  let c := RuleSearch.RRunning
    (RuleSearch.RLeaf hm_context closed_environment 1 g
      open_expr_eigen_state) in
  Terms.subst_logical rho e = encode_expr E /\
  Terms.subst_logical rho t = t /\
  open_solution_valid (RuleTranslationContext.translate_context hm_context)
    closed_environment (RuleTranslation.translate_goal g) rho /\
  (exists tr, RuleSearch.executes c tr) /\
  (forall tr, RuleSearch.executes c tr ->
    exists out, in_stream (RuleSearch.RAnswer out) tr /\
      represents_below (next_id open_expr_eigen_state) rho out).

(** Декларативный вывод служит свидетелем через отдельную интерпретацию
    имён монотипа в [a]. Имена кодируются на уровне один, а интерпретация
    сохраняет уровень каждого листа. Полученный тип содержит настоящий
    eigen-лист, а не логическую переменную из обычного кода монотипа. *)
Local Lemma open_expr_eigen_inhabitant : forall t E T,
  RuleFormulas.goal_wf 2 1 (hm_query (LVar (1, 1)) t) ->
  Terms.subst_logical (fun x => Terms.EVar (0, snd x))
    (encode_type (fun i => (i, 1)) T) = t ->
  hm_has_type [] E T ->
  open_expr_eigen_inhabits t E.
Proof.
  intros t E T Goal Interpreted Typ.
  unfold open_expr_eigen_inhabits. cbn zeta.
  pose proof (open_expr_empty_root _ _ _ _ Goal) as Root.
  pose proof (open_expr_fill_scoped E) as Scoped.
  assert (Fixed : Terms.subst_logical (open_expr_fill E) t = t).
  { rewrite <- Interpreted. clear - E T.
    induction T; cbn [encode_type tarrow tpair Terms.subst_logical open_expr_eigen];
      now rewrite ?IHT1, ?IHT2. }
  assert (Valid :
    open_solution_valid (RuleTranslationContext.translate_context hm_context)
      closed_environment
      (RuleTranslation.translate_goal (hm_query (LVar (1, 1)) t))
      (open_expr_fill E)).
  { eapply (hm_declarative_open_interpreted_valid _ _ E T (fun i => (i, 1))
      1 open_expr_eigen_state _ (fun x => Terms.EVar (0, snd x))).
    - congruence.
    - exact Root.
    - exact Scoped.
    - intros x. simpl. lia.
    - reflexivity.
    - now rewrite Fixed.
    - exact Typ. }
  split; [reflexivity|]. split; [exact Fixed|]. split; [exact Valid|].
  split.
  - pose proof (leaf_future_ready _ _ _ _ _ _ Root) as Ready.
    exists (RuleSearch.ready_trace (RuleSearch.RRunning
      (RuleSearch.RLeaf hm_context closed_environment 1
        (hm_query (LVar (1, 1)) t) open_expr_eigen_state)) Ready).
    apply RuleSearch.ready_trace_executes.
  - pose proof (proj1 (proj2 (proj1 Root))) as Normal.
    apply (proj1 (hm_open_answer_equivalence _ _ _ _ Normal _ Root Scoped
      (open_expr_store_model (open_expr_fill E)))).
    exact Valid.
Qed.

(** Запрос населения [a -> a] представляет тождественную функцию.
    Тип задан в исходном запросе, а выражение целиком неизвестно. *)
Example open_expr_inhabits_eigen_identity :
  open_expr_eigen_inhabits (tarrow open_expr_eigen open_expr_eigen)
    (ELam (HMDeclarativeSyntax.EVar 0)).
Proof.
  eapply open_expr_eigen_inhabitant with (T := TArrow (TVar 0) (TVar 0)).
  - simpl. repeat split; lia.
  - reflexivity.
  - apply HT_Lam. eapply HT_Var; [reflexivity|].
    apply instance_mono. reflexivity.
Qed.

(** Запрос населения [a -> (a * a)] представляет функцию, которая
    кладёт аргумент в обе компоненты пары. Все три листа типа имеют
    одно и то же жёсткое имя [a]. *)
Example open_expr_inhabits_eigen_diagonal :
  open_expr_eigen_inhabits
    (tarrow open_expr_eigen (tpair open_expr_eigen open_expr_eigen))
    (ELam (EPair (HMDeclarativeSyntax.EVar 0) (HMDeclarativeSyntax.EVar 0))).
Proof.
  eapply open_expr_eigen_inhabitant
    with (T := TArrow (TVar 0) (TPair (TVar 0) (TVar 0))).
  - simpl. repeat split; lia.
  - reflexivity.
  - apply HT_Lam, HT_Pair; eapply HT_Var; [reflexivity| |reflexivity|];
      apply instance_mono; reflexivity.
Qed.
