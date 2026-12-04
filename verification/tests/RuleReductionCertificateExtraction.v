From Stdlib Require Import List.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformObservations Pure.Search.PureSearchLifting
  Pure.Search.PureSearchPreparation
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.RuleTranslationContext
  tests.RuleReductionCertificateFinite.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RS := RuleSearch.
Module Sound := RuleTranslationContext.
Module Cert := RuleReductionCertificateFinite.

(** * Начальные случаи извлечения

    Следующие два случая используют исходный чистый вывод. Для истины и
    равенства инварианты фактически не нужны: вызова [GRule] в корне нет.
    Существующий [matching_well_formed] не изменяется. Это не доказывает
    извлечение для произвольного синтаксиса, особенно для рекурсивного
    применения конкретной производной в продолжении [GRule]. Третий случай
    ниже относится к факту обратной цепочки и использует заданное равенство
    после подстановки. Условная глобальная ранговая полнота — отдельный
    результат с дополнительными предпосылками, а не обобщение, доказанное
    одним этим извлечением. *)

(** Истина имеет сертификат, представляющий заданную модель: поиск сразу
    выдаёт исходное состояние, которое представляет собственную модель. *)
Theorem extract_true_certificate :
  forall B (ctx : RF.context) (env : environment B) level s rho,
  store_model rho (store s) -> scoped_instance rho ->
  uniform (next_id s) level
    (solution_context rho (Sound.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RT.translate_goal RF.GTrue)) ->
  exists out, Cert.finite_certificate
      (RS.RLeaf ctx env level RF.GTrue s) out /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level s rho Model Scoped U.
  exists s. split.
  - eapply Cert.Cert_leaf_answer. apply RS.Step_true.
  - now apply model_represents_itself.
Qed.

(** Для равенства ограниченный унификатор извлекается из чистого вывода;
    сертификат содержит именно его успешный фактический шаг. *)
Theorem extract_equality_certificate :
  forall B (ctx : RF.context) (env : environment B) level a b s rho,
  RS.leaf_wf ctx env level (RF.GEq a b) s ->
  store_model rho (store s) -> scoped_instance rho ->
  uniform (next_id s) level
    (solution_context rho (Sound.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RT.translate_goal (RF.GEq a b))) ->
  exists out, Cert.finite_certificate
      (RS.RLeaf ctx env level (RF.GEq a b) s) out /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level a b s rho W Model Scoped U.
  pose proof (uniform_equality_observation _ _ _ _ _ _ U) as Eq.
  simpl in Eq. repeat rewrite apply_bound_env_solution_term in Eq.
  destruct W as [SW [CW [EW [AW BW]]]].
  destruct (instantiate_wf a env (next_id s) level (apply_bound_env env a)
    AW EW eq_refl) as [A _].
  destruct (instantiate_wf b env (next_id s) level (apply_bound_env env b)
    BW EW eq_refl) as [B0 _].
  destruct (equation_has_representing_unifier _ _ _ _ SW A B0
    Model Scoped Eq) as [out [Unify Rep]].
  exists out. split; [|exact Rep].
  eapply Cert.Cert_leaf_answer.
  eapply RS.Step_eq_success; [reflexivity|reflexivity|exact Unify].
Qed.

(** Факт обратной цепочки также даёт сертификат из равенства экземпляров
    головы и цели. Корректность термов и модель хранилища дают представляющий
    унификатор, а успешный шаг обратной цепочки становится листом сертификата. *)
Theorem extract_back_fact_certificate :
  forall B (ctx : RF.context) (env : environment B) level p head target s rho,
  RS.backchain_wf ctx env level (RF.DAtom p head) target s ->
  store_model rho (store s) -> scoped_instance rho ->
  subst_logical rho (apply_bound_env env head) = subst_logical rho target ->
  exists out, Cert.finite_certificate
      (RS.RBackchain ctx env level (RF.DAtom p head) p target s) out /\
    represents_below (next_id s) rho out.
Proof.
  intros B ctx env level p head target s rho W Model Scoped Eq.
  destruct W as [SW [CW [EW [HW TW]]]].
  destruct (instantiate_wf head env (next_id s) level (apply_bound_env env head)
    HW EW eq_refl) as [Head _].
  destruct (equation_has_representing_unifier _ _ _ _ SW Head (proj1 TW)
    Model Scoped Eq) as [out [Unify Rep]].
  exists out. split; [|exact Rep].
  eapply Cert.Cert_back_answer.
  eapply RS.Step_back_atom_success; [reflexivity|exact Unify].
Qed.
