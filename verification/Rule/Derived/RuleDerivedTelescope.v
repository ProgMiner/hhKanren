From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal Matching.Matching
  Pure.Uniform.PureUniformLemmaReuse Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Search.Freshness.RuleSearchFreshness Rule.Search.Freshness.RuleSearchFreshnessConnection
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge Rule.Search.RuleSearchBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Rule.Search.Invariants.RuleSearchInvariantsSupport
  Rule.Search.Freshness.RuleSearchFreshnessProof Pure.Search.PureSearchAnswerUniform.
Require Rule.Search.Invariants.RuleSearchInvariants.
Require Pure.Search.PureSearchCompleteness.
Require Import Pure.Uniform.PureUniformObservations.

Module RF := RuleFormulas.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RT := RuleTranslation.

Require Export Rule.Derived.RuleDerivedOpening.

(** * Нормальные факторы и закон телескопа

    При расширении хранилища нормализация [mid] поглощается подстановкой
    [out], но порядок сопоставления и свидетелей не переставляется.
    [close_many_back_parallel] раскрывает настоящую обратную цепочку
    одновременной заменой: свидетели и образы не подставляются повторно.
    Затем [uniform_back_law] собирает цепочку исходного закона из вывода
    посылки и цепочки заключения при допустимых свидетелях. *)

(** ** Поглощение промежуточной нормализации *)

(** Нормализация промежуточного хранилища поглощается нормализацией
    расширяющего конечного хранилища даже после последующей произвольной
    подстановки свидетелей. Равенство поточечное: порядок «[mid], затем
    [out], затем свидетели» не заменяется коммутированием подстановок.
    Модель конечного хранилища ограничивается промежуточным, после чего
    применяется корректность нормальной формы. *)
Lemma mid_final_witness_normal_factor :
  forall mid out (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out)) tau,
    lookup_extends (store mid) (store out) ->
    forall x,
      subst_logical (fun y => subst_logical tau (normal_substitution (store out) Sout y))
        (normal_substitution (store mid) Smid x) =
      subst_logical tau (normal_substitution (store out) Sout x).
Proof.
  intros mid out Smid Sout tau Ext x.
  symmetry.
  exact (normal_instance (store mid) (LVar x)
    (normal_substitution (store mid) Smid x)
    (fun y => subst_logical tau (normal_substitution (store out) Sout y))
    (normal_form_correct (store mid) Smid (LVar x))
    (store_model_restrict _ _ _ Ext
      (answer_normal_model_postcompose out Sout tau))).
Qed.


(** Та же факторизация действует на произвольном runtime-терме, а не
    только на отдельных переменных. Свидетели применяются после обеих
    нормализаций и могут содержать любые другие имена. *)
Lemma mid_final_witness_term_factor :
  forall mid out (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out)) tau,
    lookup_extends (store mid) (store out) ->
    forall t,
      subst_logical
        (fun y => subst_logical tau (normal_substitution (store out) Sout y))
        (subst_logical (normal_substitution (store mid) Smid) t) =
      subst_logical
        (fun y => subst_logical tau (normal_substitution (store out) Sout y)) t.
Proof.
  intros mid out Smid Sout tau Ext t.
  rewrite subst_logical_compose.
  induction t as [x|x|b|c|a IHa b IHb]; simpl; try reflexivity.
  - apply mid_final_witness_normal_factor. exact Ext.
  - now rewrite IHa, IHb.
Qed.


(** Поглощение промежуточной нормализации на целях и программных формулах.
    Взаимная индукция проходит под всеми чистыми связками и кванторами,
    поэтому применима и к полному переводу формул с вложенными [GRule]. *)
Lemma mid_final_witness_formulas_factor :
  (forall B (g : goal B), forall mid out
    (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out)) tau,
    lookup_extends (store mid) (store out) ->
    solution_goal
      (fun y => subst_logical tau (normal_substitution (store out) Sout y))
      (solution_goal (normal_substitution (store mid) Smid) g) =
    solution_goal
      (fun y => subst_logical tau (normal_substitution (store out) Sout y)) g) /\
  (forall B (d : clause B), forall mid out
    (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out)) tau,
    lookup_extends (store mid) (store out) ->
    solution_clause
      (fun y => subst_logical tau (normal_substitution (store out) Sout y))
      (solution_clause (normal_substitution (store mid) Smid) d) =
    solution_clause
      (fun y => subst_logical tau (normal_substitution (store out) Sout y)) d).
Proof.
  assert (Term : forall B (t : term B) mid out
    (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out)) tau,
    lookup_extends (store mid) (store out) ->
    solution_term
      (fun y => subst_logical tau (normal_substitution (store out) Sout y))
      (solution_term (normal_substitution (store mid) Smid) t) =
    solution_term
      (fun y => subst_logical tau (normal_substitution (store out) Sout y)) t).
  { intros B t mid out Smid Sout tau Ext.
    rewrite RuleReductionSyntacticBridge.bridge_solution_term_comp.
    induction t as [x|x|b|c|a IHa b IHb]; simpl; try reflexivity.
    - f_equal. apply mid_final_witness_normal_factor. exact Ext.
    - now rewrite IHa, IHb.
  }
  apply formula_mutual_ind; intros; simpl.
  - now rewrite Term.
  - now rewrite !Term.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite Term.
  - now rewrite H, Term.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Значения окружения удовлетворяют той же композиции поточечно: для
    каждого связанного имени сначала применяется нормализация [mid], затем
    нормализация [out] и подстановка [tau]. Требуются нормализуемость обоих
    хранилищ и расширение первого вторым; функциональная экстенсиональность
    не используется. *)
Lemma mid_final_witness_environment_factor :
  forall B (e : environment B) mid out
    (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out)) tau,
    lookup_extends (store mid) (store out) ->
    forall b,
      solution_environment
        (fun y => subst_logical tau (normal_substitution (store out) Sout y))
        (solution_environment (normal_substitution (store mid) Smid) e) b =
      solution_environment
        (fun y => subst_logical tau (normal_substitution (store out) Sout y)) e b.
Proof.
  intros B e mid out Smid Sout tau Ext b.
  unfold solution_environment.
  apply mid_final_witness_term_factor. exact Ext.
Qed.


(** ** Остаточная подстановка в теле производной *)

(** Открытое тело [derive_ctx] после нормализации [mid] и сопоставления
    [sigma] имеет тот же образ при конечной нормализации [out] и последующей
    подстановке свидетелей, что исходное заключение после [sigma]. Порядок
    «[sigma], [mid], [out], свидетели» сохранён; никакого переставления
    [sigma] с нормализацией не требуется. *)
Lemma derived_body_mid_final_factor :
  forall B (d : RF.clause B) mid out
    (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out))
    (sigma tau : variable -> runtime_term),
    lookup_extends (store mid) (store out) ->
    solution_clause
      (fun y => subst_logical tau (normal_substitution (store out) Sout y))
      (RT.translate_clause
        (RP.norm_clause (store mid) Smid (RD.sigma_subst_clause sigma d))) =
    solution_clause
      (fun y => subst_logical tau (normal_substitution (store out) Sout y))
      (solution_clause sigma (RT.translate_clause d)).
Proof.
  intros B d mid out Smid Sout sigma tau Ext.
  rewrite RuleReductionSyntacticBridge.bridge_translate_norm_clause.
  rewrite (proj2 mid_final_witness_formulas_factor); [|exact Ext].
  now rewrite (proj2 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
Qed.


(** Фактическая обратная цепочка производной, построенной по [mid] и
    инстанцированной ответом [out], раскрывается тем же списком свидетелей,
    который используется для равенства сопоставленных посылки и запроса.
    Остаточная открытая программная формула снабжена реальной цепочкой; её отождествление
    с экземпляром исходного заключения эта лемма пока не утверждает.
    Список [quantified] без повторений объединяет обобщаемые логические
    переменные запроса с теми подготовленными переменными, для которых
    сопоставление не определено. Первые исключают имена контекста и
    захваченные переменные. Длина списка свидетелей равна длине этого списка,
    а каждый свидетель допустим в текущей чистой секвенции.

    При успешной подготовке, свежести исходного состояния, выдаче [mid]
    указанным листом поиска и расширении его хранилища до [out] требуются
    также корректность контекста, окружения и производной формулы и её
    обратная цепочка. Перенос открытой цепочки соединяется с факторизацией
    нормализованного тела; равенство посылки и запроса сформулировано после
    сопоставления, конечной нормализации и подстановки этих свидетелей. *)
Theorem derive_mid_opened_matching :
  forall B (ctx : RF.context) level (s : state)
    (S : store_normalizes (store s)) (env : environment B)
    (q : RF.goal B) arity (a : RF.goal (RF.binders arity B))
    (d : RF.clause (RF.binders arity B))
    vs (a' : RF.goal B) (d' : RF.clause B) sigma prepared mid
    (Smid : store_normalizes (store mid)) out
    (Sout : store_normalizes (store out)) bound lev D p t,
  RP.prepare level s S env q arity a d =
    Some (vs, a', d', sigma, prepared) ->
  fresh_state s ->
  RuleReductionSyntacticTrace.emits (RuleSearch.RLeaf ctx env level q prepared) mid ->
  lookup_extends (store mid) (store out) ->
  let theta := normal_substitution (store out) Sout in
  let captured := RD.list_minus
    (RD.goal_free_norm (store mid) Smid env a' ++
     RD.clause_free_norm (store mid) Smid env d') vs in
  let general := RD.list_minus
    (RD.list_minus (RD.goal_free_norm (store mid) Smid env q)
      (RD.context_free_support (store mid) Smid ctx)) captured in
  let remain := filter
    (fun x => match StoreImpl.lookup x sigma with
              | None => true | Some _ => false end) vs in
  let quantified := nodup variable_eq_dec (general ++ remain) in
  let derived := solution_clause theta
    (RT.translate_clause (RD.derive_ctx mid Smid env q a' d' vs sigma ctx)) in
  context_wf bound lev D ->
  environment_wf bound lev (solution_environment theta env) ->
  clause_wf bound lev derived ->
  uniform_back bound lev D B (solution_environment theta env) derived p t ->
  exists ws opened,
    length ws = length quantified /\
    Forall (runtime_term_wf bound lev) ws /\
    pure_open_many ws derived = Some opened /\
    clause_wf bound lev opened /\
    uniform_back bound lev D B (solution_environment theta env) opened p t /\
    (forall x w, In (x, w) (combine quantified ws) ->
      generalization_substitution bound lev quantified
        (quantified_witness_assignment quantified ws) x = w) /\
    RuleMatchingSyntaxFormulas.sigma_subst_goal
      (fun x => subst_logical
        (generalization_substitution bound lev quantified
          (quantified_witness_assignment quantified ws)) (theta x))
      (RuleMatchingSyntaxFormulas.sigma_subst_goal
        (Matching.Matching.match_image vs sigma) (RP.close_goal env a')) =
    RuleMatchingSyntaxFormulas.sigma_subst_goal
      (fun x => subst_logical
        (generalization_substitution bound lev quantified
          (quantified_witness_assignment quantified ws)) (theta x))
      (RP.close_goal env q) /\
    solution_clause
      (fun x => subst_logical
        (generalization_substitution bound lev quantified
          (quantified_witness_assignment quantified ws)) (theta x))
      (RT.translate_clause
        (RP.norm_clause (store mid) Smid
          (RD.sigma_subst_clause
            (fun x => match StoreImpl.lookup x sigma with
                      | Some u => u | None => LVar x end) d'))) =
    solution_clause
      (fun x => subst_logical
        (generalization_substitution bound lev quantified
          (quantified_witness_assignment quantified ws)) (theta x))
      (solution_clause
        (fun x => match StoreImpl.lookup x sigma with
                  | Some u => u | None => LVar x end) (RT.translate_clause d')).
Proof.
  intros B ctx level s S env q arity a d vs a' d' sigma prepared mid Smid
    out Sout bound lev D p t Prep Fresh Emits Ext theta captured general remain
    quantified derived CW EW DW Back.
  destruct (derive_mid_witnesses_matching B ctx level s S env q arity a d
    vs a' d' sigma prepared mid Smid out Sout bound lev D p t
    Prep Fresh Emits Ext Back)
    as [ws [Len [WW [Chain [Pairs Eq]]]]].
  destruct (backchain_open_many_transport ws bound lev D B
    (solution_environment theta env) derived p t CW EW DW WW Chain)
    as [opened [Open [OW UB]]].
  exists ws, opened. repeat split; try assumption.
  apply derived_body_mid_final_factor. exact Ext.
Qed.


(** ** Композиция закрытия, подстановки и открытия *)

(** Для одного терма закрытие логической переменной [x], применение [rho] и
    открытие произвольным свидетелем дают одновременную замену этой
    переменной. Отображение [det] восстанавливает каждое связанное имя после
    сдвига [sh], а маркер [ms O] направляет на свидетель. В частности,
    свидетель и образы [rho] не подвергаются повторной подстановке. *)
Lemma close_open_solution_term :
  forall B (t : term B) (sh : B -> option B) (ms : RD.mstream B)
    (det : option B -> option B) x w rho,
    (forall b, det (sh b) = Some b) -> det (ms O) = None ->
    RuleInstantiation.rename_open_term det w
      (solution_term rho (RD.closeTerm x sh ms t)) =
    solution_term
      (fun y => if variable_eq_dec y x then w else rho y) t.
Proof.
  unfold RD.closeTerm, TermBinders.rename_open_term,
    TermBinders.subst_binders_term.
  intros B t; induction t as [y|y|b|c|a IHa b IHb];
    intros sh ms det x w rho Shift Marker; simpl.
  - destruct (variable_eq_dec y x); simpl; [now rewrite Marker|].
    apply RuleInstantiation.rename_open_term_lift_runtime.
  - reflexivity.
  - now rewrite Shift.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.


(** Открытие и подстановка на расширенном синтаксисе коммутируют, если
    вставляемый до подстановки свидетель [v] заменяется после неё на
    [subst_logical rho v]. На runtime-образах самой [rho] открытие тождественно;
    под телескопом [GRule] обе операции используют одно поднятое отображение. *)
Lemma rename_open_sigma_subst :
  (forall B (g : RF.goal B), forall (C : Type) (pm : B -> option C) v rho,
    RuleInstantiation.rename_open_goal pm (subst_logical rho v)
      (RD.sigma_subst_goal rho g) =
    RD.sigma_subst_goal rho (RuleInstantiation.rename_open_goal pm v g)) /\
  (forall B (d : RF.clause B), forall (C : Type) (pm : B -> option C) v rho,
    RuleInstantiation.rename_open_clause pm (subst_logical rho v)
      (RD.sigma_subst_clause rho d) =
    RD.sigma_subst_clause rho (RuleInstantiation.rename_open_clause pm v d)).
Proof.
  assert (T : forall B (t : term B) (C : Type) (pm : B -> option C) v rho,
    RuleInstantiation.rename_open_term pm (subst_logical rho v) (solution_term rho t) =
    solution_term rho (RuleInstantiation.rename_open_term pm v t)).
  { unfold TermBinders.rename_open_term, TermBinders.subst_binders_term.
    intros B t; induction t as [x|x|b|c|a IHa b IHb];
      intros C pm v rho; simpl; try reflexivity.
    - apply RuleInstantiation.rename_open_term_lift_runtime.
    - destruct (pm b); simpl; [reflexivity|].
      symmetry. apply RuleReductionSyntacticBridge.bridge_solution_term_lift.
    - now rewrite IHa, IHb.
  }
  apply RF.formula_mutual_ind; intros; simpl.
  - now rewrite T.
  - now rewrite !T.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite H, H0, H1, H2.
  - now rewrite T.
  - now rewrite H, T.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Фузия на расширенном синтаксисе при порядке «закрытие, [rho], открытие».
    Согласование [sh], [ms], [det] задаётся поточечно и поднимается под
    связанные имена. Случай [GRule] использует фузию переупорядочивания
    телескопа с подстановкой [rho]. *)
Lemma close_subst_solution_fusion :
  (forall B (g : RF.goal B) (sh : B -> option B) (ms : RD.mstream B)
    (det : option B -> option B) x w rho,
    (forall b, det (sh b) = Some b) -> det (ms O) = None ->
    RuleInstantiation.rename_open_goal det w
      (RD.sigma_subst_goal rho (RD.closeGen x sh ms g)) =
    RD.sigma_subst_goal
      (fun y => if variable_eq_dec y x then w else rho y) g) /\
  (forall B (d : RF.clause B) (sh : B -> option B) (ms : RD.mstream B)
    (det : option B -> option B) x w rho,
    (forall b, det (sh b) = Some b) -> det (ms O) = None ->
    RuleInstantiation.rename_open_clause det w
      (RD.sigma_subst_clause rho (RD.closeCen x sh ms d)) =
    RD.sigma_subst_clause
      (fun y => if variable_eq_dec y x then w else rho y) d).
Proof.
  apply RF.formula_mutual_ind; intros;
    cbn [RD.closeGen RD.closeCen RD.sigma_subst_goal RD.sigma_subst_clause
      RuleInstantiation.rename_open_goal RuleInstantiation.rename_open_clause].
  - f_equal. now apply close_open_solution_term.
  - f_equal; now apply close_open_solution_term.
  - reflexivity.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal. apply H; auto using RD.shLift_pmap, RD.ms_lift_pmap.
  - f_equal. apply H; auto using RD.shLift_pmap, RD.ms_lift_pmap.
  - f_equal; auto.
  - (* Телескоп [GRule] и перестановка его связанных имён. *)
    cbn [fst snd].
    rewrite (H sh ms det x w rho H3 H4).
    rewrite (H2 sh ms det x w rho H3 H4).
    rewrite <- (proj1 rename_open_sigma_subst _ _ _ _ (Cst 0) rho).
    rewrite <- (proj2 rename_open_sigma_subst _ _ _ _ (Cst 0) rho).
    simpl subst_logical.
    assert (E1 : forall (A : RF.goal (option (RF.binders n B))),
      RuleInstantiation.rename_open_goal
        (fun b => Some (RD.swapRep n b)) (Cst 0) A =
      RuleInstantiation.rename_open_goal
        (fun b => Some (RD.swapRep n b)) w A).
    { intros A. apply (proj1 RD.rename_open_default_irrel).
      intros b E. discriminate E. }
    assert (E2 : forall (A : RF.clause (option (RF.binders n B))),
      RuleInstantiation.rename_open_clause
        (fun b => Some (RD.swapRep n b)) (Cst 0) A =
      RuleInstantiation.rename_open_clause
        (fun b => Some (RD.swapRep n b)) w A).
    { intros A. apply (proj2 RD.rename_open_default_irrel).
      intros b E. discriminate E. }
    rewrite E1, E2, (proj1 RD.rename_open_comp), (proj2 RD.rename_open_comp).
    rewrite (H0 (RD.shTele n sh) (RD.ms_tele n ms)
      (fun b => RuleInstantiation.binders_pmap n det (RD.swapRep n b)));
      auto using RD.shTele_swapRep_pmap, RD.ms_tele_marker.
    rewrite (H1 (RD.shTele n sh) (RD.ms_tele n ms)
      (fun b => RuleInstantiation.binders_pmap n det (RD.swapRep n b)));
      auto using RD.shTele_swapRep_pmap, RD.ms_tele_marker.
  - f_equal. now apply close_open_solution_term.
  - f_equal; [eauto|now apply close_open_solution_term].
  - f_equal. apply H; auto using RD.shLift_pmap, RD.ms_lift_pmap.
  - f_equal; auto.
Qed.


(** Фузия закрытия, подстановки и открытия взаимно для расширенных целей и
    программных формул после чистого перевода. Вставляемый свидетель и образы
    [rho] не инстанцируются повторно; формулировка допускает любые связанные
    имена, кванторы и вложенные [GRule].

    Согласованность поднятых отображения [sh], маркера [ms] и открытия [det]
    формулируется поточечно, как в [RD.close_subst_fusion]. *)
Lemma close_open_solution_formulas :
  (forall B (g : RF.goal B) (sh : B -> option B) (ms : RD.mstream B)
    (det : option B -> option B) x w rho,
    (forall b, det (sh b) = Some b) -> det (ms O) = None ->
    pure_open_goal det w
      (solution_goal rho
        (RT.translate_goal (RD.closeGen x sh ms g))) =
    solution_goal (fun y => if variable_eq_dec y x then w else rho y)
      (RT.translate_goal g)) /\
  (forall B (d : RF.clause B) (sh : B -> option B) (ms : RD.mstream B)
    (det : option B -> option B) x w rho,
    (forall b, det (sh b) = Some b) -> det (ms O) = None ->
    pure_open_clause det w
      (solution_clause rho
        (RT.translate_clause (RD.closeCen x sh ms d))) =
    solution_clause (fun y => if variable_eq_dec y x then w else rho y)
      (RT.translate_clause d)).
Proof.
  split.
  - intros B g sh ms det x w rho Shift Marker.
    rewrite <- (proj1 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
    rewrite <- (proj1 pure_open_translate).
    rewrite (proj1 close_subst_solution_fusion); auto.
    apply (proj1 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
  - intros B d sh ms det x w rho Shift Marker.
    rewrite <- (proj2 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
    rewrite <- (proj2 pure_open_translate).
    rewrite (proj2 close_subst_solution_fusion); auto.
    apply (proj2 RuleReductionSyntacticBridge.bridge_translate_sigma_subst).
Qed.








(** ** Перестановка независимых открытий *)

(** Поточечное согласование двух порядков открытия: результатом для
    связанного имени является первый свидетель, второй свидетель либо
    сохранённое имя. Вложенный [option] в условии различает эти три случая,
    включая совпадение сохранённых имён. Разные runtime-свидетели не
    отождествляются и не открываются повторно. *)
Lemma pure_open_term_commute :
  forall (B C D E : Type) (q : B -> option C) (p : C -> option D)
    (s : B -> option E) (r : E -> option D) a b (t : term B),
  (forall z,
    (match q z with
     | None => None
     | Some c => match p c with None => Some None | Some d => Some (Some d) end
     end) =
    (match s z with
     | None => Some None
     | Some e => match r e with None => None | Some d => Some (Some d) end
     end)) ->
  RuleInstantiation.rename_open_term p a
    (RuleInstantiation.rename_open_term q b t) =
  RuleInstantiation.rename_open_term r b
    (RuleInstantiation.rename_open_term s a t).
Proof.
  unfold TermBinders.rename_open_term, TermBinders.subst_binders_term.
  intros B C D E q p s r a b t Agree.
  induction t as [x|x|z|c|u IHu v IHv]; simpl; try reflexivity.
  - specialize (Agree z).
    destruct (q z) as [c|] eqn:Q; destruct (s z) as [e|] eqn:S;
      simpl in *.
    + destruct (p c) as [d|] eqn:P; destruct (r e) as [d'|] eqn:R;
        simpl in *; try discriminate; inversion Agree; reflexivity.
    + destruct (p c) as [d|] eqn:P; simpl in *; try discriminate.
      symmetry. apply RuleInstantiation.rename_open_term_lift_runtime.
    + destruct (r e) as [d|] eqn:R; simpl in *; try discriminate.
      apply RuleInstantiation.rename_open_term_lift_runtime.
    + discriminate.
  - now rewrite IHu, IHv.
Qed.

(** То же коммутирование для целей и программных формул. Поточечное
    согласование поднимается под каждый квантор, сохраняя оба свидетеля. *)
Lemma pure_open_formulas_commute :
  (forall B (g : goal B), forall (C D E : Type)
    (q : B -> option C) (p : C -> option D)
    (s : B -> option E) (r : E -> option D) a b,
    (forall z,
      (match q z with
       | None => None
       | Some c => match p c with None => Some None | Some d => Some (Some d) end
       end) =
      (match s z with
       | None => Some None
       | Some e => match r e with None => None | Some d => Some (Some d) end
       end)) ->
    pure_open_goal p a (pure_open_goal q b g) =
    pure_open_goal r b (pure_open_goal s a g)) /\
  (forall B (g : clause B), forall (C D E : Type)
    (q : B -> option C) (p : C -> option D)
    (s : B -> option E) (r : E -> option D) a b,
    (forall z,
      (match q z with
       | None => None
       | Some c => match p c with None => Some None | Some d => Some (Some d) end
       end) =
      (match s z with
       | None => Some None
       | Some e => match r e with None => None | Some d => Some (Some d) end
       end)) ->
    pure_open_clause p a (pure_open_clause q b g) =
    pure_open_clause r b (pure_open_clause s a g)).
Proof.
  assert (Lift : forall (B C D E : Type)
    (q : B -> option C) (p : C -> option D)
    (s : B -> option E) (r : E -> option D),
    (forall z,
      (match q z with
       | None => None
       | Some c => match p c with None => Some None | Some d => Some (Some d) end
       end) =
      (match s z with
       | None => Some None
       | Some e => match r e with None => None | Some d => Some (Some d) end
       end)) ->
    forall z,
      (match RuleInstantiation.lift_pmap q z with
       | None => None
       | Some c => match RuleInstantiation.lift_pmap p c with
                   | None => Some None | Some d => Some (Some d) end
       end) =
      (match RuleInstantiation.lift_pmap s z with
       | None => Some None
       | Some e => match RuleInstantiation.lift_pmap r e with
                   | None => None | Some d => Some (Some d) end
       end)).
  { intros B C D E q p s r A [z|]; [|reflexivity].
    specialize (A z).
    cbn [RuleInstantiation.lift_pmap].
    destruct (q z) as [c|]; destruct (s z) as [e|]; simpl in *.
    - destruct (p c), (r e); simpl in *; congruence.
    - destruct (p c); simpl in *; congruence.
    - destruct (r e); simpl in *; congruence.
    - discriminate.
  }
  apply formula_mutual_ind; intros; simpl.
  - f_equal. now apply pure_open_term_commute.
  - f_equal; now apply pure_open_term_commute.
  - reflexivity.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal. apply H. now apply Lift.
  - f_equal. apply H. now apply Lift.
  - f_equal; auto.
  - f_equal. now apply pure_open_term_commute.
  - f_equal; [eauto|now apply pure_open_term_commute].
  - f_equal. apply H. now apply Lift.
  - f_equal; auto.
Qed.

(** Открытие внешнего слоя коммутирует с раскрытием независимых внутренних
    кванторов данным списком runtime-свидетелей. Свидетели не подвергаются
    повторному открытию: они не содержат связанных имён. Формулировка
    допускает любое частичное отображение и любую чистую программную
    формулу, включая полный перевод вложенных [GRule]. Кванторный случай
    использует коммутирование разных свидетелей под поднятием отображений. *)
Lemma pure_open_many_open :
  forall ws (B C : Type) (pm : B -> option C) w (d : clause B),
    pure_open_many ws (pure_open_clause pm w d) =
    option_map (pure_open_clause pm w) (pure_open_many ws d).
Proof.
  intros ws. induction ws as [|v ws IH]; intros B C pm w d.
  - reflexivity.
  - destruct d as [B p t|B g p t|B body|B left0 right0];
      simpl; try reflexivity.
    rewrite IH.
    destruct (pure_open_many ws body) as [opened|] eqn:Open; simpl;
      [|reflexivity].
    f_equal. apply (proj2 pure_open_formulas_commute).
    intros [z|]; simpl; [destruct (pm z)|]; reflexivity.
Qed.


(** ** Параллельное открытие обобщённых имён *)

(** Поточечно совпадающие подстановки дают одинаковые формулы без перехода
    к равенству функций. *)
Lemma solution_formulas_pointwise :
  (forall B (g : goal B) rho sigma,
    (forall x, rho x = sigma x) -> solution_goal rho g = solution_goal sigma g) /\
  (forall B (d : clause B) rho sigma,
    (forall x, rho x = sigma x) ->
    solution_clause rho d = solution_clause sigma d).
Proof.
  assert (T : forall B (t : term B) rho sigma,
    (forall x, rho x = sigma x) -> solution_term rho t = solution_term sigma t).
  { intros B t. induction t; intros rho sigma A; simpl; try reflexivity.
    - now rewrite A.
    - f_equal; auto.
  }
  apply formula_mutual_ind; intros; simpl.
  - f_equal. now apply T.
  - f_equal; now apply T.
  - reflexivity.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal. now apply T.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

(** Параллельное раскрытие закрытия соответствует одновременной замене:
    каждое закрытое имя получает свидетель на той же позиции, прочие имена
    получают образ исходной подстановки [rho]. Образы [rho] и свидетели
    повторно друг в друга не подставляются. Уникальность имён соответствует
    [nodup] фактического [derive_ctx]; ограничений на строение формулы и
    вложенные [GRule] нет.

    Доказательство использует коммутирование независимых открытий
    [pure_open_many_open]. *)
Lemma close_many_parallel_open :
  forall xs ws B (d : RF.clause B) rho,
    NoDup xs -> length ws = length xs ->
    pure_open_many ws
      (solution_clause rho (RT.translate_clause (RD.close_many xs d))) =
    Some (solution_clause
      (fun x => if in_dec variable_eq_dec x xs
                then quantified_witness_assignment xs ws x
                else rho x)
      (RT.translate_clause d)).
Proof.
  intros xs. induction xs as [|x xs IH]; intros ws B d rho ND Len.
  - destruct ws as [|w ws]; [reflexivity|discriminate].
  - destruct ws as [|w ws]; [discriminate|].
    inversion ND as [|? ? NotIn TailND]; subst.
    simpl in Len.
    change (option_map (pure_open_clause (fun b : option B => b) w)
      (pure_open_many ws
        (solution_clause rho
          (RT.translate_clause (RD.close_body x (RD.close_many xs d))))) =
      Some (solution_clause
        (fun y => if in_dec variable_eq_dec y (x :: xs)
          then quantified_witness_assignment (x :: xs) (w :: ws) y
          else rho y) (RT.translate_clause d))).
    rewrite <- pure_open_many_open.
    unfold RD.close_body.
    rewrite (proj2 close_open_solution_formulas); try reflexivity.
    rewrite (IH ws B d (fun y => if variable_eq_dec y x then w else rho y)
      TailND ltac:(lia)).
    f_equal. apply (proj2 solution_formulas_pointwise). intros y.
    simpl.
    destruct (variable_eq_dec y x) as [E|E].
    + subst y. destruct (in_dec variable_eq_dec x xs); [contradiction|].
      destruct (variable_eq_dec x x); [reflexivity|contradiction].
    + destruct (in_dec variable_eq_dec y xs) as [In|Not].
      * destruct (variable_eq_dec y x); [contradiction|].
        destruct (variable_eq_dec x y); [subst; contradiction|reflexivity].
      * destruct (variable_eq_dec y x); [contradiction|].
        destruct (variable_eq_dec x y); [subst; contradiction|reflexivity].
Qed.


(** Фактическая остаточная обратная цепочка после раскрытия [close_many]
    является цепочкой исходной программной формулы с одновременной
    подстановкой свидетелей. Для этого имена должны быть различны, длины
    списков совпадать, свидетели быть допустимы, а контекст, окружение и
    закрытая формула — корректны в данной секвенции. Свидетели и образы
    [rho] могут содержать любые закрываемые логические переменные. *)
Theorem close_many_back_parallel :
  forall xs ws n l D B (e : environment B) (d : RF.clause B) rho p t,
    NoDup xs -> length ws = length xs ->
    context_wf n l D -> environment_wf n l e ->
    clause_wf n l
      (solution_clause rho (RT.translate_clause (RD.close_many xs d))) ->
    Forall (runtime_term_wf n l) ws ->
    backchain_open_many n l D p t ws e
      (solution_clause rho (RT.translate_clause (RD.close_many xs d))) ->
    uniform_back n l D B e
      (solution_clause
        (fun x => if in_dec variable_eq_dec x xs
                  then quantified_witness_assignment xs ws x
                  else rho x)
        (RT.translate_clause d)) p t.
Proof.
  intros xs ws n l D B e d rho p t ND Len CW EW DW WW Back.
  destruct (backchain_open_many_transport ws n l D B e
    (solution_clause rho (RT.translate_clause (RD.close_many xs d))) p t
    CW EW DW WW Back) as [opened [Open [_ UB]]].
  rewrite (close_many_parallel_open xs ws B d rho ND Len) in Open.
  inversion Open; subst. exact UB.
Qed.


(** ** Обратный вывод для охранённого заключения *)

(** Открытие, которое сохраняет все связанные имена через [f], совпадает
    с переименованием охраны. Равенство отображений требуется лишь поточечно. *)
Lemma pure_open_total_rename :
  (forall B (g : goal B), forall (C : Type) (f : B -> C)
    (pm : B -> option C) w, (forall b, pm b = Some (f b)) ->
    pure_open_goal pm w g = RuleGuard.rename_binders_goal f g) /\
  (forall B (d : clause B), forall (C : Type) (f : B -> C)
    (pm : B -> option C) w, (forall b, pm b = Some (f b)) ->
    pure_open_clause pm w d = RuleGuard.rename_binders_clause f d).
Proof.
  assert (T : forall B (t : term B) (C : Type) (f : B -> C)
    (pm : B -> option C) w, (forall b, pm b = Some (f b)) ->
    RuleInstantiation.rename_open_term pm w t = RuleGuard.rename_binders_term f t).
  { unfold TermBinders.rename_open_term, TermBinders.subst_binders_term,
      TermBinders.rename_binders_term.
    intros B t. induction t; intros C f pm w A; simpl; try reflexivity.
    - now rewrite A.
    - f_equal; auto.
  }
  apply formula_mutual_ind; intros; simpl.
  - f_equal. now apply T.
  - f_equal; now apply T.
  - reflexivity.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal. apply H. intros [b|]; simpl; [now rewrite H0|reflexivity].
  - f_equal. apply H. intros [b|]; simpl; [now rewrite H0|reflexivity].
  - f_equal; auto.
  - f_equal. now apply T.
  - f_equal; [eauto|now apply T].
  - f_equal. apply H. intros [b|]; simpl; [now rewrite H0|reflexivity].
  - f_equal; auto.
Qed.


(** Если исходное заключение имеет обратную цепочку, а условие закона имеет
    равномерный вывод в том же окружении, то цепочка переносится на
    охранённое заключение. Под внутренним квантором условие переносится
    переименованием связанных имён в расширенное окружение свидетеля. *)
Lemma uniform_back_pure_guard :
  forall B (d : clause B) n l D (e : environment B) a p t,
    context_wf n l D -> environment_wf n l e ->
    clause_wf n l d -> goal_wf n l a ->
    uniform n l D B e a ->
    uniform_back n l D B e d p t ->
    uniform_back n l D B e (RuleGuard.pure_guard a d) p t.
Proof.
  intros B d. induction d as [B q h|B g q h|B body IH|B left0 IHl right0 IHr];
    intros n l D e a p t CW EW DW AW UA Back.
  - cbn [RuleGuard.pure_guard].
    pose proof (uniform_back_fact_pred n l D B e q h p t Back) as Ep.
    subst p. apply UB_rule.
    + exact (uniform_back_fact_head n l D B e q h q t Back).
    + exact UA.
  - cbn [RuleGuard.pure_guard].
    assert (Obs : forall n0 l0 D0 B0 (e0 : environment B0)
        (cl : clause B0) p0 t0,
      uniform_back n0 l0 D0 B0 e0 cl p0 t0 ->
      match cl in clause X return environment X -> Prop with
      | DImplies body pred head => fun e1 =>
          p0 = pred /\ apply_bound_env e1 head = t0 /\
          uniform n0 l0 D0 _ e1 body
      | _ => fun _ => True
      end e0).
    { intros. destruct H; simpl; auto. }
    destruct (Obs n l D B e (DImplies g q h) p t Back)
      as [Ep [Eh Ug]].
    subst p. apply UB_rule; [exact Eh|]. now apply U_and.
  - cbn [RuleGuard.pure_guard].
    destruct (uniform_back_forall_elim n l D B e body p t Back)
      as [w [W Chain]].
    assert (EE : environment_wf n l (extend_environment w e)).
    { intros [b|]; simpl; [apply EW|exact W]. }
    assert (AU : uniform n l D (option B) (extend_environment w e)
      (RuleGuard.rename_binders_goal (@Some B) a)).
    { rewrite <- (proj1 pure_open_total_rename B a (option B) (@Some B)
        (fun b => Some (Some b)) w); [|reflexivity].
      eapply (proj1 pure_open_uniform_mutual); eauto.
      intros c I. exists c. split; [exact I|].
      destruct c as [X cl ec].
      exists X, (@Some X), ec. simpl.
      rewrite (proj2 pure_open_identity X cl (@Some X) w); [|reflexivity].
      split; [reflexivity|]. intros b. reflexivity.
    }
    eapply UB_forall; [exact W|].
    eapply IH; eauto.
    apply (proj2 (proj1 RuleGuard.rename_binders_formulas_wf B a
      (option B) (@Some B) n l)). exact AW.
  - cbn [RuleGuard.pure_guard].
    assert (Obs : forall n0 l0 D0 B0 (e0 : environment B0)
        (cl : clause B0) p0 t0,
      uniform_back n0 l0 D0 B0 e0 cl p0 t0 ->
      match cl in clause X return environment X -> Prop with
      | DAnd a0 b0 => fun e1 =>
          uniform_back n0 l0 D0 _ e1 a0 p0 t0 \/
          uniform_back n0 l0 D0 _ e1 b0 p0 t0
      | _ => fun _ => True
      end e0).
    { intros. destruct H; simpl; auto. }
    destruct (Obs n l D B e (DAnd left0 right0) p t Back) as [L|R].
    + apply UB_and_l. eapply IHl; eauto. exact (proj1 DW).
    + apply UB_and_r. eapply IHr; eauto. exact (proj2 DW).
Qed.


(** ** Окружение и свидетели исходного телескопа *)

(** Окружение исходного телескопа закона: [f 0] задаёт внешний
    синтаксический слой, [f (S i)] — остальные. Порядок совпадает с
    [RuleTranslation.binders_valuation]. На каждом шаге окружение
    расширяется значением очередного слоя, а индексы хвоста сдвигаются.
    При нулевой длине результатом является исходное окружение [e];
    значения [f] за пределами телескопа не используются. *)
Fixpoint law_binders_environment {B : Type} (n : nat)
    (f : nat -> runtime_term) (e : environment B)
    : environment (RF.binders n B) :=
  match n with
  | O => e
  | S n' =>
      extend_environment (f O)
        (law_binders_environment n' (fun i => f (S i)) e)
  end.

(** Подстановка в окружение телескопа действует поточечно на каждое
    значение binder и на исходное окружение. Порядок слоёв не меняется,
    равенство функций не используется. *)
Lemma law_binders_environment_solution :
  forall n B (e : environment B) f rho b,
    solution_environment rho (law_binders_environment n f e) b =
    law_binders_environment n (fun i => subst_logical rho (f i))
      (solution_environment rho e) b.
Proof.
  induction n as [|n IH]; intros B e f rho b.
  - reflexivity.
  - destruct b as [b|].
    + cbn [law_binders_environment solution_environment extend_environment].
      apply IH.
    + reflexivity.
Qed.

(** Три последовательные подстановки распределяются по окружению
    телескопа поточечно, в исходном порядке их применения. *)
Lemma law_binders_environment_solution3 :
  forall n B (e : environment B) f sigma theta parallel b,
    solution_environment parallel
      (solution_environment theta
        (solution_environment sigma (law_binders_environment n f e))) b =
    law_binders_environment n
      (fun i => subst_logical parallel (subst_logical theta (subst_logical sigma (f i))))
      (solution_environment parallel
        (solution_environment theta (solution_environment sigma e))) b.
Proof.
  induction n as [|n IH]; intros B e f sigma theta parallel b.
  - reflexivity.
  - destruct b as [b|]; simpl.
    + apply IH.
    + reflexivity.
Qed.

(** Окружения телескопа с поточечно одинаковыми выбранными значениями
    совпадают на каждом связанном имени, без равенства функций. *)
Lemma law_binders_environment_pointwise :
  forall n B (e : environment B) f g,
    (forall i, i < n -> f i = g i) ->
    forall b, law_binders_environment n f e b =
      law_binders_environment n g e b.
Proof.
  induction n as [|n IH]; intros B e f g Agree b.
  - reflexivity.
  - destruct b as [b|]; simpl.
    + apply IH. intros i I. apply Agree. lia.
    + apply Agree. lia.
Qed.

(** Поточечная замена исходного окружения сохраняет значения телескопа,
    если выбранные значения его binders не меняются. *)
Lemma law_binders_environment_base_agree :
  forall n B (e e' : environment B) f,
    (forall b, e b = e' b) ->
    forall b, law_binders_environment n f e b =
      law_binders_environment n f e' b.
Proof.
  induction n as [|n IH]; intros B e e' f Agree b.
  - apply Agree.
  - destruct b as [b|]; simpl.
    + apply IH. exact Agree.
    + reflexivity.
Qed.

(** При неизменных значениях телескопа два его окружения могут различаться
    только на именах, происходящих из внешнего окружения. *)
Lemma law_binders_environment_external_agree :
  forall n B (e e' : environment B) f b,
    (forall x, b = RuleReductionSyntacticBridge.tele_some n x -> e x = e' x) ->
    law_binders_environment n f e b = law_binders_environment n f e' b.
Proof.
  induction n as [|n IH]; intros B e e' f b Agree.
  - apply (Agree b). reflexivity.
  - destruct b as [b|]; simpl.
    + apply IH. intros x E. apply Agree. now rewrite E.
    + reflexivity.
Qed.

(** Для атома раскрытие исходного телескопа списком runtime-термов
    эквивалентно чтению исходной головы в окружении связанных переменных.
    Утверждение учитывает точный порядок [hd]/[tl] операции
    [open_telescope_goal] и не требует равенства функций окружений. Если
    список короче телескопа, недостающие значения задаются термом [dflt];
    отдельное условие на длину списка здесь не требуется. *)
Lemma law_telescope_atom_instantiate :
  forall n B (t : term (RF.binders n B)) (env : environment B)
    (dflt : runtime_term) ts p (h : term B),
    RuleInstantiation.open_telescope_goal dflt ts n (RF.GAtom p t) =
      RF.GAtom p h ->
    apply_bound_env env h =
    apply_bound_env (law_binders_environment n (fun i => nth i ts dflt) env) t.
Proof.
  induction n as [|n IH]; intros B t env dflt ts p h Open.
  - simpl in Open.
    pose proof (f_equal
      (fun g : RF.goal B =>
        match g in RF.goal X return term X with
        | RF.GAtom _ u => u
        | _ => Cst 0
        end) Open) as E.
    simpl in E. now rewrite <- E.
  - cbn [RuleInstantiation.open_telescope_goal RuleInstantiation.open_layers
      RuleInstantiation.open_goal RuleInstantiation.rename_open_goal] in Open.
    specialize (IH B
      (RuleInstantiation.rename_open_term (fun b => b) (hd dflt ts) t)
      env dflt (tl ts) p h Open).
    rewrite IH, RuleReductionSyntacticBridge.bridge_instantiate_open_term.
    apply apply_bound_env_pointwise. intros [b|]; simpl.
    + apply law_binders_environment_pointwise. intros i I.
      destruct ts as [|v ts]; [destruct i|]; reflexivity.
    + destruct ts; reflexivity.
Qed.

(** Инстанцирование головы или произвольного терма исходного заключения
    в решённом окружении binders совпадает с применением решения после
    инстанцирования исходного телескопа. Значения binder и лексического
    окружения сравниваются только поточечно. *)
Lemma law_binders_instantiate_solution :
  forall n B (e : environment B) f rho
    (t : term (RF.binders n B)),
    apply_bound_env
      (law_binders_environment n (fun i => subst_logical rho (f i))
        (solution_environment rho e))
      (solution_term rho t) =
    subst_logical rho (apply_bound_env (law_binders_environment n f e) t).
Proof.
  intros n B e f rho t.
  rewrite <- (apply_bound_env_solution_term
    (RF.binders n B) (law_binders_environment n f e) rho t).
  apply apply_bound_env_pointwise.
  intro b. symmetry. apply law_binders_environment_solution.
Qed.

(** Допустимые свидетели и корректное исходное окружение образуют
    корректное окружение всего телескопа. *)
Lemma law_binders_environment_wf :
  forall n B (e : environment B) f bound level,
    environment_wf bound level e ->
    (forall i, i < n -> runtime_term_wf bound level (f i)) ->
    environment_wf bound level (law_binders_environment n f e).
Proof.
  induction n as [|n IH]; intros B e f bound level EW WF; simpl.
  - exact EW.
  - intros [b|]; simpl.
    + apply (IH B e (fun i => f (S i)) bound level EW).
      intros i I. apply WF. lia.
    + apply WF. lia.
Qed.

(** ** Открытие чистого телескопа и перенос подстановок *)

(** Последовательное раскрытие чистой программной формулы снимает внешний слой первым;
    свидетель с номером [i] соответствует одноимённому слою закона. *)
Fixpoint pure_telescope_open_clause (n : nat) {B : Type}
    (f : nat -> runtime_term)
    : clause (RF.binders n B) -> clause B :=
  match n with
  | O => fun d => d
  | S m => fun d =>
      pure_telescope_open_clause m (fun i => f (S i))
        (pure_open_clause (fun x => x) (f 0) d)
  end.

(** Обратная цепочка раскрытого телескопа поднимается к исходной программной
    формуле в окружении всех выбранных свидетелей. Требуются корректность
    контекста, исходного окружения и формулы, а также допустимость первых
    [n] свидетелей. Свежесть или инъективность свидетелей не требуется:
    каждый слой раскрывается соответствующим значением [f]. *)
Lemma pure_telescope_back_reverse :
  forall n B (d : clause (RF.binders n B)) bound level D
    (e : environment B) f p t,
    context_wf bound level D ->
    environment_wf bound level e ->
    clause_wf bound level d ->
    (forall i, i < n -> runtime_term_wf bound level (f i)) ->
    uniform_back bound level D B e (pure_telescope_open_clause n f d) p t ->
    uniform_back bound level D (RF.binders n B)
      (law_binders_environment n f e) d p t.
Proof.
  induction n as [|n IH]; intros B d bound level D e f p t CW EW DW FW Back.
  - exact Back.
  - cbn [pure_telescope_open_clause] in Back.
    assert (FW0 : runtime_term_wf bound level (f 0)) by (apply FW; lia).
    assert (FT : forall i, i < n -> runtime_term_wf bound level (f (S i))).
    { intros i I. apply FW. lia. }
    assert (TailW : environment_wf bound level
      (law_binders_environment n (fun i => f (S i)) e)).
    { apply law_binders_environment_wf; assumption. }
    assert (OpenedW : clause_wf bound level
      (pure_open_clause (fun x => x) (f 0) d)).
    { apply (proj2 pure_open_wf); assumption. }
    pose proof (IH B _ bound level D e (fun i => f (S i)) p t
      CW EW OpenedW FT Back) as Opened.
    cbn [law_binders_environment].
    eapply (proj2 pure_open_uniform_reverse_mutual);
      [exact Opened|reflexivity|exact FW0|exact CW| |exact DW|
       exact CW|exact TailW|apply pure_open_context_birel_refl|].
    + intros [b|]; simpl; [apply TailW|exact FW0].
    + intros [b|]; reflexivity.
Qed.


(** Чистое телескопическое открытие совпадает с переводом фактического
    открытия [RuleInstantiation], если список покрывает все [n] слоёв.
    При этом [nth] выбирает свидетелей в порядке списка; значение [dflt]
    в первых [n] позициях не используется. *)
Lemma pure_telescope_open_translate :
  forall n B (d : RF.clause (RF.binders n B)) dflt ts,
    n <= length ts ->
    pure_telescope_open_clause n (fun i => nth i ts dflt)
      (RT.translate_clause d) =
    RT.translate_clause (RuleInstantiation.open_telescope_clause dflt ts n d).
Proof.
  induction n as [|n IH]; intros B d dflt ts Len.
  - reflexivity.
  - cbn [pure_telescope_open_clause RuleInstantiation.open_layers].
    destruct ts as [|v ts]; simpl in *; [lia|].
    rewrite <- (proj2 pure_open_translate).
    apply IH. lia.
Qed.


(** Подстановка коммутирует с раскрытием одного слоя, если она применяется
    и к вставляемому свидетелю. Повторной подстановки в его образ нет. *)
Lemma pure_open_solution_commute :
  (forall B (g : goal B), forall C (pm : B -> option C) w rho,
    pure_open_goal pm (subst_logical rho w) (solution_goal rho g) =
    solution_goal rho (pure_open_goal pm w g)) /\
  (forall B (d : clause B), forall C (pm : B -> option C) w rho,
    pure_open_clause pm (subst_logical rho w) (solution_clause rho d) =
    solution_clause rho (pure_open_clause pm w d)).
Proof.
  assert (T : forall B (t : term B) C (pm : B -> option C) w rho,
    RuleInstantiation.rename_open_term pm (subst_logical rho w)
      (solution_term rho t) =
    solution_term rho (RuleInstantiation.rename_open_term pm w t)).
  { unfold TermBinders.rename_open_term, TermBinders.subst_binders_term.
    intros B t. induction t as [x|x|b|c|a IHa b IHb];
      intros C pm w rho; simpl; try reflexivity.
    - apply RuleInstantiation.rename_open_term_lift_runtime.
    - destruct (pm b); simpl; [reflexivity|].
      symmetry. apply RuleReductionSyntacticBridge.bridge_solution_term_lift.
    - now rewrite IHa, IHb. }
  apply formula_mutual_ind; intros; simpl.
  - now rewrite T.
  - now rewrite !T.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite T.
  - now rewrite H, T.
  - now rewrite H.
  - now rewrite H, H0.
Qed.


(** Подстановка проходит через весь телескоп с покомпонентным преобразованием
    свидетелей и без равенства функций свидетелей. *)
Lemma pure_telescope_solution_commute :
  forall n B (d : clause (RF.binders n B)) f rho,
    pure_telescope_open_clause n (fun i => subst_logical rho (f i))
      (solution_clause rho d) =
    solution_clause rho (pure_telescope_open_clause n f d).
Proof.
  induction n as [|n IH]; intros B d f rho.
  - reflexivity.
  - cbn [pure_telescope_open_clause].
    rewrite (proj2 pure_open_solution_commute).
    apply IH.
Qed.


(** Раскрытие телескопа зависит только от первых [n] свидетелей. *)
Lemma pure_telescope_open_pointwise :
  forall n B (d : clause (RF.binders n B)) f g,
    (forall i, i < n -> f i = g i) ->
    pure_telescope_open_clause n f d = pure_telescope_open_clause n g d.
Proof.
  induction n as [|n IH]; intros B d f g Agree; [reflexivity|].
  cbn [pure_telescope_open_clause].
  rewrite (Agree 0) by lia.
  apply IH. intros i I. apply Agree. lia.
Qed.


(** Точное вынесение трёх последовательных подстановок из телескопа:
    образы свидетелей вычисляются в порядке [sigma], [theta], [parallel]. *)
Lemma pure_telescope_solution_three :
  forall n B (d : clause (RF.binders n B)) f sigma theta parallel,
    solution_clause parallel
      (solution_clause theta (solution_clause sigma
        (pure_telescope_open_clause n f d))) =
    pure_telescope_open_clause n
      (fun i => subst_logical parallel (subst_logical theta (subst_logical sigma (f i))))
      (solution_clause parallel
        (solution_clause theta (solution_clause sigma d))).
Proof.
  intros.
  rewrite <- (pure_telescope_solution_commute n B d f sigma).
  rewrite <- (pure_telescope_solution_commute n B
    (solution_clause sigma d) (fun i => subst_logical sigma (f i)) theta).
  rewrite <- (pure_telescope_solution_commute n B
    (solution_clause theta (solution_clause sigma d))
    (fun i => subst_logical theta (subst_logical sigma (f i))) parallel).
  reflexivity.
Qed.


(** ** Подъём обратного вывода к исходному закону *)

(** Обратная цепочка под всеми слоями телескопа закона поднимается к
    [guard_close], если каждый выбранный свидетель допустим. Здесь не
    предполагается совпадение исходной посылки с запросом: лемма отвечает
    только за реальные применения правил [UB_forall]. *)
Lemma uniform_back_guard_close :
  forall n B (c : clause (RF.binders n B)) bound level D
    (e : environment B) f p t,
    (forall i, i < n -> runtime_term_wf bound level (f i)) ->
    uniform_back bound level D (RF.binders n B)
      (law_binders_environment n f e) c p t ->
    uniform_back bound level D B e (RT.guard_close n c) p t.
Proof.
  induction n as [|n IH]; intros B c bound level D e f p t WF Back.
  - exact Back.
  - cbn [RT.guard_close].
    eapply IH with (f := fun i => f (S i)).
    + intros i I. apply WF. lia.
    + cbn [law_binders_environment] in Back.
      eapply UB_forall with (witness := f O); [apply WF; lia|exact Back].
Qed.

(** Специализация исходного охранённого закона конкретными допустимыми
    свидетелями: при корректности контекста, расширенного окружения, посылки
    и заключения из равномерного вывода посылки и обратной цепочки заключения
    в одном окружении строится цепочка по всему [law]. Сначала к заключению
    добавляется охрана, затем последовательно восстанавливаются кванторы
    закона. Это утверждение о выводимости, а не отдельное утверждение об
    истинности закона в произвольной модели. *)
Theorem uniform_back_law :
  forall n B (a : goal (RF.binders n B)) (d : clause (RF.binders n B))
    bound level D (e : environment B) f p t,
    context_wf bound level D ->
    environment_wf bound level (law_binders_environment n f e) ->
    goal_wf bound level a -> clause_wf bound level d ->
    (forall i, i < n -> runtime_term_wf bound level (f i)) ->
    uniform bound level D (RF.binders n B)
      (law_binders_environment n f e) a ->
    uniform_back bound level D (RF.binders n B)
      (law_binders_environment n f e) d p t ->
    uniform_back bound level D B e (RT.law n a d) p t.
Proof.
  intros n B a d bound level D e f p t CW EW AW DW WF UA Back.
  unfold RT.law. eapply uniform_back_guard_close; [exact WF|].
  eapply uniform_back_pure_guard; eauto.
Qed.
