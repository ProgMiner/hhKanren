From Stdlib Require Import List.
Require Import Terms Store Substitution.SubstitutionNormal.
Require Rule.RuleFormulas Rule.RuleInstantiation
  Rule.MatchingSyntax.RuleMatchingSyntax
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive.

Module RF := RuleFormulas.
Module RI := RuleInstantiation.
Module MS := RuleMatchingSyntax.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.

(** * Символическая подготовка конструкции [GRule]

    Чтобы сформулировать протокол независимо от трассы, заменим входное
    хранилище его подстановкой и числовой границей. Этого достаточно
    для выделения имён, раскрытия телескопа и сопоставления формул.
    Если подстановка — нормальная подстановка фактического хранилища,
    обе подготовки совпадают на открытых формулах и результате
    сопоставления. *)

(** Символическая подготовка использует полный matcher и внутреннее пустое
    хранилище самого matcher; входного store поиска в ней нет. Результат
    хранит область частичной подстановки, включая тождественные записи. *)
Definition symbolic_prepare {B} (old level : nat)
    (initial : variable -> runtime_term) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) :=
  let vs := variable_block old level n in
  let ts := map (fun x => LVar x) vs in
  let a' := RI.open_telescope_goal (Cst 0) ts n a in
  let d' := RI.open_telescope_clause (Cst 0) ts n d in
  match MS.match_goal_full closed_environment RP.empty_binder_eq vs
    (RD.sigma_subst_goal initial (RP.close_goal env a'))
    (RD.sigma_subst_goal initial (RP.close_goal env q))
    StoreImpl.empty with
  | Some sigma => Some (vs, a', d', sigma)
  | None => None
  end.

(** Символическая подготовка совпадает с реальной на канонической
    подстановке. Начальное состояние нужно только при формулировании моста. *)
Lemma symbolic_prepare_prepare :
  forall B level s (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) vs a' d' sigma prepared,
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, prepared) ->
  symbolic_prepare (next_id s) level
    (normal_substitution (store s) S) env q n a d =
      Some (vs, a', d', sigma).
Proof.
  intros B level s S env q n a d vs a' d' sigma prepared H.
  unfold symbolic_prepare. rewrite RP.symbolic_fresh_allocate.
  unfold RP.prepare in H.
  destruct (RP.allocate_fresh level n s) as [xs st] eqn:A.
  simpl in *.
  unfold RP.match_closed_goals in H.
  unfold RP.norm_goal in H.
  destruct (MS.match_goal_full closed_environment RP.empty_binder_eq xs
    (RI.sigma_subst_goal (normal_substitution (store s) S)
      (RP.close_goal env (RI.open_telescope_goal (Cst 0)
        (map (fun x => LVar x) xs) n a)))
    (RI.sigma_subst_goal (normal_substitution (store s) S)
      (RP.close_goal env q)) StoreImpl.empty)
    eqn:M; try discriminate.
  inversion H; subst. reflexivity.
Qed.

(** Поточечно равные оценки одинаково действуют на синтаксический терм. *)
Lemma symbolic_solution_term_pointwise :
  forall B (t : term B) rho sigma,
    (forall x, rho x = sigma x) ->
    solution_term rho t = solution_term sigma t.
Proof.
  intros B t. induction t; intros rho sigma Eq; simpl; try reflexivity.
  - now rewrite Eq.
  - now rewrite (IHt1 rho sigma Eq), (IHt2 rho sigma Eq).
Qed.

(** Поточечное равенство сохраняется при обходе всех частей вложенного
    [GRule], включая телескоп и тела программных формул. *)
Lemma symbolic_solution_rule_pointwise :
  (forall B (g : RF.goal B) rho sigma,
    (forall x, rho x = sigma x) ->
    RD.sigma_subst_goal rho g = RD.sigma_subst_goal sigma g) /\
  (forall B (d : RF.clause B) rho sigma,
    (forall x, rho x = sigma x) ->
    RD.sigma_subst_clause rho d = RD.sigma_subst_clause sigma d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl;
    try reflexivity;
    try solve [f_equal; eauto using symbolic_solution_term_pointwise].
Qed.

(** [symbolic_prepare] зависит от начальной оценки только через её
    поточечное действие. Результат matcher сравнивается буквально. *)
Lemma symbolic_prepare_initial_pointwise :
  forall B old level rho sigma (env : environment B) q n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B)),
    (forall x, rho x = sigma x) ->
    symbolic_prepare old level rho env q n a d =
      symbolic_prepare old level sigma env q n a d.
Proof.
  intros B old level rho sigma env q n a d Eq.
  unfold symbolic_prepare.
  rewrite (proj1 symbolic_solution_rule_pointwise _ _ rho sigma Eq).
  rewrite (proj1 symbolic_solution_rule_pointwise _ _ rho sigma Eq).
  reflexivity.
Qed.
