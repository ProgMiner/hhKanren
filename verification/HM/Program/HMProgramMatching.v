From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  HM.Program.HMProgram Matching.Matching
  Pure.Uniform.PureUniformStructural
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.MatchingSyntax.RuleMatchingSyntaxSoundness
  Rule.MatchingSyntax.RuleMatchingSyntaxFormulas
  Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationMatchingSemantics
  Pure.PureFormulas Rule.Search.RuleSearch
  Rule.Search.Invariants.RuleSearchInvariants
  Rule.Search.Scheduling.RuleSearchScheduling
  Rule.Search.Completeness.RuleSearchCompletenessMatchingEligibility.
Require Rule.RuleFormulas.
Require Rule.RuleInstantiation.
Require TermBinders.

Module RF := RuleFormulas.
Module MS := RuleMatchingSyntax.
Module RP := RulePreparation.
Module RI := RuleInstantiation.
Module RS := RuleSearch.
Module RSI := RuleSearchInvariants.
Module RSS := RuleSearchScheduling.
Module ME := RuleSearchCompletenessMatchingEligibility.

(** * Локальное сопоставление атома программы HM

    Сначала свежесть обеспечивает успешное сопоставление типового
    параметра; затем свежесть выводится из корректности подготовки. Для
    структурно корректного корневого [typeof] в безопасном контексте
    предпосылку о форме активных узлов разряжает
    [hm_matching_root_well_formed] из [HMProgramMatchingControl].
    Полученная [matching_well_formed] относится к операционному дереву.
    Это не направляющий инвариант: она не выбирает целевую подстановку
    для запроса правила и не переносит вывод его продолжения. *)

(** Терм, не содержащий выделенного имени, сопоставляется с собой без
    изменения накопленного хранилища. Это относится ко всей алгебре
    runtime-термов, а не только к кодам выражений HM. *)
Lemma hm_matching_fresh_rigid_self :
    forall (t : runtime_term) v s,
    ~ In v (term_logical_support t) ->
    Matching.match_term [v] t t s = Some s.
Proof.
  induction t as [x|x|x|c|left IHl right IHr]; intros v s Fresh;
    cbn [term_logical_support term_fold] in Fresh.
  - change ((if in_dec variable_eq_dec x [v] then
       match StoreImpl.lookup x s with
       | None => Some (StoreImpl.set x (LVar x) s)
       | Some c => if runtime_term_eq_dec c (LVar x) then Some s else None
       end
     else if runtime_term_eq_dec (LVar x) (LVar x) then Some s else None) =
       Some s).
    destruct (in_dec variable_eq_dec x [v]) as [Member|Absent].
    + simpl in Member. destruct Member as [Equal|Impossible];
        [subst x; exfalso; apply Fresh; now left|contradiction].
    + destruct (runtime_term_eq_dec (LVar x) (LVar x)); congruence.
  - change ((if runtime_term_eq_dec (EVar x) (EVar x)
       then Some s else None) = Some s).
    destruct (runtime_term_eq_dec (EVar x) (EVar x)); congruence.
  - destruct x.
  - change ((if runtime_term_eq_dec (Cst c) (Cst c)
       then Some s else None) = Some s).
    destruct (runtime_term_eq_dec (Cst c) (Cst c)); congruence.
  - assert (Left : ~ In v (term_logical_support left)).
    { intro Member. apply Fresh. apply in_or_app. now left. }
    assert (Right : ~ In v (term_logical_support right)).
    { intro Member. apply Fresh. apply in_or_app. now right. }
    cbn [Matching.match_term]. now rewrite IHl, IHr.
Qed.

(** Свободное логическое имя с новым идентификатором отсутствует в
    поддержке любого ограниченного runtime-терма, на любом уровне. *)
Lemma hm_matching_ids_fresh :
    forall (t : runtime_term) bound v,
    ids_below bound t -> bound <= fst v ->
    ~ In v (term_logical_support t).
Proof.
  induction t as [x|x|x|c|left IHl right IHr]; intros bound v Below Fresh;
    simpl; try tauto.
  - intros [Eq|Impossible]; [subst x|contradiction].
    specialize (Below (fst v) ltac:(simpl; auto)). lia.
  - intros Member. apply in_app_or in Member. destruct Member as [L|R].
    + eapply IHl; [|exact Fresh|exact L].
      intros i InId. apply Below. simpl. apply in_or_app. now left.
    + eapply IHr; [|exact Fresh|exact R].
      intros i InId. apply Below. simpl. apply in_or_app. now right.
Qed.

(** Для атома типизации две общие компоненты проходят без связываний,
    а свежая переменная третьей компоненты получает точный тип цели.
    Тип цели произволен; проверка occurs-check не добавляется. *)
Theorem hm_matching_typeof_fresh_parameter :
    forall (expr names typ : runtime_term) v,
    ~ In v (term_logical_support expr) ->
    ~ In v (term_logical_support names) ->
    Matching.match_term [v] (args3 expr names (LVar v))
      (args3 expr names typ) StoreImpl.empty =
      Some (StoreImpl.set v typ StoreImpl.empty).
Proof.
  intros expr names typ v Expr Names.
  cbn [args3 Matching.match_term].
  rewrite (hm_matching_fresh_rigid_self expr v StoreImpl.empty Expr).
  rewrite (hm_matching_fresh_rigid_self names v StoreImpl.empty Names).
  change ((if in_dec variable_eq_dec v [v] then
      match StoreImpl.lookup v StoreImpl.empty with
      | None => Some (StoreImpl.set v typ StoreImpl.empty)
      | Some c => if runtime_term_eq_dec c typ then Some StoreImpl.empty else None
      end
    else if runtime_term_eq_dec (LVar v) typ
      then Some StoreImpl.empty else None) =
    Some (StoreImpl.set v typ StoreImpl.empty)).
  destruct (in_dec variable_eq_dec v [v]) as [_|Impossible].
  - now rewrite StoreImpl.lookup_empty.
  - exfalso. apply Impossible. now left.
Qed.

(** Тот же результат для формульного сопоставителя, вызываемого подготовкой
    правила: проверяется настоящий предикат [typeof], а не только терм. *)
Theorem hm_matching_typeof_goal_fresh_parameter :
    forall (expr names typ : runtime_term) v,
    ~ In v (term_logical_support expr) ->
    ~ In v (term_logical_support names) ->
    MS.match_goal_full closed_environment RP.empty_binder_eq [v]
      (typeof expr names (LVar v)) (typeof expr names typ) StoreImpl.empty =
      Some (StoreImpl.set v typ StoreImpl.empty).
Proof.
  intros expr names typ v Expr Names.
  unfold MS.match_goal_full, typeof.
  cbn [MS.build_gpair MS.match_gpair].
  rewrite <- (lift_runtime_runtime (args3 expr names (LVar v))).
  rewrite <- (lift_runtime_runtime (args3 expr names typ)).
  destruct (Nat.eq_dec hm_typeof hm_typeof) as [_|Impossible];
    [|contradiction Impossible; reflexivity].
  cbn [MS.match_gpair].
  rewrite !reveal_lift_runtime, match_term_full_lift.
  now apply hm_matching_typeof_fresh_parameter.
Qed.

(** Если нормализованные открытая посылка и запрос имеют общие первые
    два поля, а выделенный параметр свеж в них, реальная подготовка
    одноарного правила успешно завершается. Равенства нормализованных
    форм являются явными предпосылками и не подменяют инвариант
    операционной достижимости. *)
Theorem hm_matching_prepare_one_typeof :
    forall B level s (S : store_normalizes (store s)) (env : environment B)
      (q : RF.goal B) (a : RF.goal (RF.binders 1 B))
      (d : RF.clause (RF.binders 1 B)) expr names typ,
    let v := (next_id s, level) in
    RP.norm_goal (store s) S
      (RP.close_goal env (RI.open_telescope_goal (Cst 0) [LVar v] 1 a)) =
      typeof expr names (LVar v) ->
    RP.norm_goal (store s) S (RP.close_goal env q) = typeof expr names typ ->
    ~ In v (term_logical_support expr) ->
    ~ In v (term_logical_support names) ->
    exists vs a' d' sigma prepared,
      RP.prepare level s S env q 1 a d = Some (vs, a', d', sigma, prepared).
Proof.
  intros B level s S env q a d expr names typ.
  cbn zeta. intros Pattern Target FreshExpr FreshNames.
  unfold RP.prepare. cbn [RP.allocate_fresh map fst snd].
  unfold RP.match_closed_goals.
  rewrite Pattern, Target.
  pose proof (hm_matching_typeof_goal_fresh_parameter expr names typ
    (next_id s, level) FreshExpr FreshNames) as Matched.
  repeat eexists. exact (f_equal
    (fun result =>
      match result with
      | Some sigma => Some ([(next_id s, level)],
          RI.open_telescope_goal (Cst 0) [LVar (next_id s, level)] 1 a,
          RI.open_telescope_clause (Cst 0) [LVar (next_id s, level)] 1 d,
          sigma, {| store := store s; next_id := Datatypes.S (next_id s) |})
      | None => None end) Matched).
Qed.

(** Закрытие лексического окружения для терма совпадает с обычным
    раскрытием связанных имён. *)
Lemma hm_matching_close_term :
    forall B (env : environment B) (t : term B),
    RP.subst_binders_term env t = apply_bound_env env t.
Proof.
  unfold TermBinders.subst_binders_term.
  intros B env t. induction t; simpl; congruence.
Qed.

(** Закрытие атома типизации сохраняет его упаковку и раскрывает ровно
    три поля с одним и тем же лексическим окружением. *)
Lemma hm_matching_close_typeof :
    forall B (env : environment B) (e ns t : term B),
    RP.close_goal env (typeof e ns t) =
      typeof (apply_bound_env env e) (apply_bound_env env ns) (apply_bound_env env t).
Proof.
  intros B env e ns t. unfold RP.close_goal, typeof.
  cbn [RI.subst_binders_goal].
  rewrite hm_matching_close_term. reflexivity.
Qed.

(** Подготовка успешна при сырой форме, непосредственно возникающей из
    атомарной посылки [type_let]: открытие оставляет выражение и список
    имён прежними и помещает свежую переменную в типовой порт.
    Ограничены только исходный store и два раскрытых терма, не образы
    произвольной внешней модели. *)
Theorem hm_matching_prepare_open_typeof :
    forall B level s (S : store_normalizes (store s)) (env : environment B)
      (e ns typ : term B) (a : RF.goal (RF.binders 1 B))
      (d : RF.clause (RF.binders 1 B)),
    fresh_state s ->
    ids_below (next_id s) (apply_bound_env env e) ->
    ids_below (next_id s) (apply_bound_env env ns) ->
    RI.open_telescope_goal (Cst 0) [LVar (next_id s, level)] 1 a =
      typeof e ns (LVar (next_id s, level)) ->
    exists vs a' d' sigma prepared,
      RP.prepare level s S env (typeof e ns typ) 1 a d =
        Some (vs, a', d', sigma, prepared).
Proof.
  intros B level s S env e ns typ a d Fresh EBound NBound Open.
  set (v := (next_id s, level)).
  set (en := normal_form (store s) S (apply_bound_env env e)).
  set (nn := normal_form (store s) S (apply_bound_env env ns)).
  set (tn := normal_form (store s) S (apply_bound_env env typ)).
  assert (Absent : StoreImpl.lookup v (store s) = None).
  { destruct (StoreImpl.lookup v (store s)) eqn:Lookup; [|reflexivity].
    exfalso. destruct (Fresh v r Lookup) as [Bound _].
    change (next_id s < next_id s) in Bound. lia. }
  assert (VNorm : RP.norm_term (store s) S (LVar v : runtime_term) = LVar v).
  { rewrite norm_term_normal_form.
    change (normal_substitution (store s) S v = LVar v).
    eapply normal_substitution_free;
      [intro x; apply normal_substitution_correct|exact Absent]. }
  assert (EB : ids_below (next_id s) en).
  { unfold en. eapply normal_ids_below; [apply normal_form_correct|exact Fresh|exact EBound]. }
  assert (NB : ids_below (next_id s) nn).
  { unfold nn. eapply normal_ids_below; [apply normal_form_correct|exact Fresh|exact NBound]. }
  eapply hm_matching_prepare_one_typeof with (expr := en) (names := nn) (typ := tn).
  - rewrite Open, hm_matching_close_typeof.
     cbn [RuleInstantiation.sigma_subst_goal typeof args3
       Terms.solution_term apply_bound_env].
    change (typeof (RP.norm_term (store s) S (apply_bound_env env e))
      (RP.norm_term (store s) S (apply_bound_env env ns))
      (RP.norm_term (store s) S (LVar v)) = typeof en nn (LVar v)).
    now rewrite VNorm, !norm_term_normal_form.
  - rewrite hm_matching_close_typeof.
     cbn [RuleInstantiation.sigma_subst_goal typeof args3 Terms.solution_term].
    change (typeof (RP.norm_term (store s) S (apply_bound_env env e))
      (RP.norm_term (store s) S (apply_bound_env env ns))
      (RP.norm_term (store s) S (apply_bound_env env typ)) = typeof en nn tn).
    now rewrite !norm_term_normal_form.
  - eapply (hm_matching_ids_fresh en (next_id s) (next_id s, level) EB).
    simpl. lia.
  - eapply (hm_matching_ids_fresh nn (next_id s) (next_id s, level) NB).
    simpl. lia.
Qed.

(** Открытие свежего связующего отменяет поднятие имён через [Some];
    свидетель может быть произвольным runtime-термом. *)
Lemma hm_matching_open_weaken :
    forall B (t : term B) witness,
    RI.rename_open_term (fun x => x) witness
      (TermBinders.rename_binders_term Some t) = t.
Proof.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intro witness; try reflexivity.
  change (Con
    (RI.rename_open_term (fun x => x) witness
      (TermBinders.rename_binders_term Some a))
    (RI.rename_open_term (fun x => x) witness
      (TermBinders.rename_binders_term Some b)) = Con a b).
  now rewrite IHa, IHb.
Qed.

(** Конкретная форма одноарной посылки программы [type_let] всегда
    подготавливается при сырой ограниченности двух сохранённых полей.
    Никаких условий на тип запроса или успешность последующего поиска нет. *)
Theorem hm_matching_prepare_type_let :
    forall B level s (S : store_normalizes (store s)) (env : environment B)
      (e ns typ : term B) (d : RF.clause (RF.binders 1 B)),
    fresh_state s ->
    ids_below (next_id s) (apply_bound_env env e) ->
    ids_below (next_id s) (apply_bound_env env ns) ->
    exists vs a' d' sigma prepared,
      RP.prepare level s S env (typeof e ns typ) 1
        (typeof (TermBinders.rename_binders_term Some e)
          (TermBinders.rename_binders_term Some ns) (BVar None)) d =
        Some (vs, a', d', sigma, prepared).
Proof.
  intros B level s S env e ns typ d Fresh EBound NBound.
  eapply hm_matching_prepare_open_typeof; eauto.
  set (witness := LVar (next_id s, level) : runtime_term).
  change (typeof
    (RI.rename_open_term (fun x => x) witness
      (TermBinders.rename_binders_term Some e))
    (RI.rename_open_term (fun x => x) witness
      (TermBinders.rename_binders_term Some ns)) (LVar (next_id s, level)) =
    typeof e ns (LVar (next_id s, level))).
  now rewrite !hm_matching_open_weaken.
Qed.

(** Корректность реального узла подготовки обеспечивает все ограничения
    предыдущей леммы: граница счётчика относится к сырым термам и полному
    окружению, но не к образам произвольной модели. *)
Theorem hm_matching_prepare_type_let_wf :
    forall B ctx level s (S : store_normalizes (store s)) (env : environment B)
      (e ns typ : term B) (d : RF.clause (RF.binders 1 B)) (k : RF.goal B),
    RS.prepare_wf ctx env level (typeof e ns typ) 1
      (typeof (TermBinders.rename_binders_term Some e)
        (TermBinders.rename_binders_term Some ns) (BVar None))
      d k s ->
    exists vs a' d' sigma prepared,
      RP.prepare level s S env (typeof e ns typ) 1
        (typeof (TermBinders.rename_binders_term Some e)
          (TermBinders.rename_binders_term Some ns) (BVar None)) d =
        Some (vs, a', d', sigma, prepared).
Proof.
  intros B ctx level s S env e ns typ d k WF.
  unfold RS.prepare_wf, RS.leaf_wf in WF.
  destruct WF as (State & Context & Env & Goal).
  destruct State as (Fresh & _).
  cbn [RF.goal_wf typeof args3 TermBinders.formula_term_wf Terms.term_fold]
    in Goal.
  destruct Goal as ((E & Names & Ty) & Rest).
  assert (EB : ids_below (next_id s) (apply_bound_env env e)).
  { apply (proj1 (instantiate_wf e env (next_id s) level
      (apply_bound_env env e) E Env eq_refl)). }
  assert (NB : ids_below (next_id s) (apply_bound_env env ns)).
  { apply (proj1 (instantiate_wf ns env (next_id s) level
      (apply_bound_env env ns) Names Env eq_refl)). }
  eapply hm_matching_prepare_type_let; eauto.
Qed.

(** Точная форма запроса и посылки единственного программного [rule].
    Здесь не требуется совпадение типов в запросе и в заключении. *)
Inductive hm_matching_rule_shape {B} :
    forall (q : RF.goal B) (n : nat), RF.goal (RF.binders n B) -> Prop :=
| hm_matching_rule_type_let : forall e ns typ,
    hm_matching_rule_shape (typeof e ns typ) 1
      (typeof (TermBinders.rename_binders_term Some e)
        (TermBinders.rename_binders_term Some ns) (BVar None)).

(** Единственное правило в исходной статической клаузе [type_let]
    действительно имеет требуемую форму до каких-либо подстановок. *)
Lemma hm_matching_static_type_let_shape :
    forall B,
    @hm_matching_rule_shape
      (option (option (option (option (option (option B))))))
      (typeof v5 v3 v0) 1 (typeof v6 v4 v0).
Proof.
  intros B.
  exact (@hm_matching_rule_type_let
    (option (option (option (option (option (option B))))))
    (@v5 B) (@v3 (option (option B)))
    (@v0 (option (option (option (option (option B))))))).
Qed.

(** Структурная корректность дерева передаёт корректность любому его
    активному узлу подготовки, в том числе под суммами и произведениями. *)
Lemma hm_matching_active_prepare_wf :
    forall tree active,
    ME.active_subtree tree active ->
    forall bound, RSI.tree_structural bound tree ->
    forall B ctx (env : environment B) level q n a d k s,
    active = @RS.RPrepare B ctx env level q n a d k s ->
    RS.prepare_wf ctx env level q n a d k s.
Proof.
  intros tree active Active. induction Active; intros bound WF
    B ctx env level q n a d goalK s Eq.
  - subst t. simpl in WF. tauto.
  - simpl in WF. destruct WF as [Left Right].
    eapply IHActive; [exact Left|exact Eq].
  - simpl in WF. destruct WF as [Left Right].
    eapply IHActive; [exact Right|exact Eq].
  - simpl in WF. destruct WF as (inner & _ & Left & _).
    eapply IHActive; eauto.
  - simpl in WF. destruct WF as (inner & _ & Left & _).
    eapply IHActive; eauto.
Qed.

(** Для любого структурно корректного корня глобальная допустимость
    matching следует из отдельного синтаксического инварианта всех
    реально достижимых активных узлов. Это явное оставшееся обязательство,
    а не предположение готового ответа или продуктивности. *)
Theorem hm_matching_well_formed_from_operational_shape :
    forall tree bound,
    RSI.tree_structural bound tree ->
    (forall u B ctx (env : environment B) level q n a d k s,
      RS.tree_reaches tree u ->
      ME.active_subtree u (@RS.RPrepare B ctx env level q n a d k s) ->
      hm_matching_rule_shape q n a) ->
    ME.matching_well_formed tree.
Proof.
  intros tree bound Structural Shape u B ctx env level q n a d k s S
    Reach Active rho Scoped Model Uniform.
  pose proof (RSS.tree_structural_reaches tree bound u Structural Reach) as WF.
  pose proof (hm_matching_active_prepare_wf u _ Active bound WF
    B ctx env level q n a d k s eq_refl) as PrepareWF.
  pose proof (Shape u B ctx env level q n a d k s Reach Active) as Actual.
  destruct Actual.
  eapply hm_matching_prepare_type_let_wf; exact PrepareWF.
Qed.
