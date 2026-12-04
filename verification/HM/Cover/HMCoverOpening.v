From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Pure.PureFormulas HM.Program.HMProgram HM.Lexical.HMLexical
  HM.Lexical.HMLexicalReplay HM.Cover.HMCoverWitness
  HM.Cover.HMCoverDerivedHead HM.Cover.HMCoverResidual
  HM.Cover.HMCoverEncoding HM.Cover.HMCoverCaptured
  HM.Cover.HMCover HM.Cover.HMCoverGeneralization
  HM.Cover.HMCoverContextReads
  Pure.PureSolution Rule.Derived.RuleDerivedOpening Rule.Derived.RuleDerivedTelescope
  Rule.Derived.RuleDerivedWitnesses
  Rule.Reduction.Ranked.RuleReductionRankedUniform
  Rule.Reduction.Syntactic.RuleReductionSyntacticBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport
  Rule.Search.Completeness.RuleSearchCompletenessGuidedInvariant.
Require Rule.RuleInstantiation Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module RD := RulePreparationDerive.
Module SG := RulePreparationSymbolicGeneralization.
Module SC := RuleSearchCompletenessSymbolic.
Module SI := RulePreparationSymbolicInterface.

(** * Переход от синтаксического раскрытия к помеченному вектору *)

(** Вычисленный телескоп и локальные свидетели необходимо сопоставить с
    настоящей обратной цепочкой, а не только с равенством типов. Ниже
    синтаксическое раскрытие связывается с помеченным выводом; для
    фактической производной нужны допустимость свидетелей, свежесть
    констант и согласование свободных имён с общей подстановкой. *)

(** Раскрытие не меняет внешний конструктор и предикат атомарной клаузы.
    Головной терм извлекается проекцией, без зависимой инъективности
    индекса формулы и без [Eqdep]. *)
Lemma hm_cover_pure_open_atom_inv :
    forall B C (d : clause B) (pm : B -> option C) w p head,
    pure_open_clause pm w d = DAtom p head ->
    exists raw : term B,
      d = DAtom p raw /\ RuleInstantiation.rename_open_term pm w raw = head.
Proof.
  intros B C d pm w p head Open.
  destruct d; cbn [pure_open_clause] in Open; try discriminate.
  pose proof (f_equal
    (fun d : clause C => match d with DAtom k _ => k | _ => 0 end) Open)
    as Pred.
  pose proof (f_equal
    (fun d : clause C =>
      match d in clause X return term X with
      | DAtom _ t => t | _ => Cst 0 end) Open) as Head.
  cbn in Pred, Head. subst p. exists t. auto.
Qed.

(** Если чистое последовательное раскрытие стирания помеченной формулы
    приводит к атому, те же свидетели образуют фактический помеченный
    вектор. На каждом шаге синтаксическое открытие и расширение зависимого
    окружения дают один и тот же раскрытый терм головы. *)
Theorem hm_cover_fact_vector_from_pure_open :
    forall ws n level B (env : environment B) (d : marked_clause B) p head,
    Forall (runtime_term_wf n level) ws ->
    pure_open_many ws (erase_clause d) = Some (DAtom p head) ->
    hm_cover_fact_vector n level p (apply_bound_env env head) ws env d.
Proof.
  induction ws as [|w ws IH]; intros n level B env d p head Valid Open.
  - destruct d; cbn [pure_open_many erase_clause] in Open; try discriminate.
    pose proof (f_equal
      (fun o : option (clause B) =>
        match o with
        | Some c => match c in clause X return term X with
                    | DAtom _ t => t | _ => Cst 0 end
        | None => Cst 0
        end) Open) as Heads.
    pose proof (f_equal
      (fun o : option (clause B) =>
        match o with Some c => match c with DAtom k _ => k | _ => 0 end
                   | None => 0 end) Open) as Preds.
    cbn in Heads, Preds. cbn [hm_cover_fact_vector].
    split; [exact Preds|now rewrite Heads].
  - inversion Valid as [|? ? Witness Rest]; subst.
    destruct d; cbn [pure_open_many erase_clause] in Open; try discriminate.
    destruct (pure_open_many ws (erase_clause d)) as [opened|] eqn:Inner;
      try discriminate.
    cbn in Open.
    pose proof (f_equal
      (fun o : option (clause B) =>
        match o with Some c => c | None => DAtom p head end) Open) as OpenEq.
    cbn in OpenEq.
    destruct (hm_cover_pure_open_atom_inv _ _ opened (fun b => b) w p head OpenEq)
      as [raw [Atom Head]].
    subst opened. rewrite <- Head.
    cbn [hm_cover_fact_vector]. split; [exact Witness|].
    rewrite RuleReductionSyntacticBridge.bridge_instantiate_open_term.
    eapply IH; eauto.
Qed.

(** Закрытие произвольной атомарной головы с последующим решением [beta]
    допускает реальную помеченную обратную цепочку ранга ноль. На закрытых
    именах голова получает заданный вектор в точном порядке, остальные
    свободные имена интерпретируются исходной [beta]. *)
Theorem hm_cover_close_many_atomic_back :
    forall xs ws n level ctx B (env : environment B)
      (head : term B) pred beta,
    NoDup xs -> length ws = length xs ->
    Forall (runtime_term_wf n level) ws ->
    ranked_uniform_back (length ws) 0 n level ctx B env
      (marked_solution_clause beta
        (marked_translate_clause (RD.close_many xs (RF.DAtom pred head))))
      pred
      (apply_bound_env env
        (solution_term
          (fun x => if in_dec variable_eq_dec x xs
            then quantified_witness_assignment xs ws x else beta x) head)).
Proof.
  intros xs ws n level ctx B env head pred beta Unique Length Valid.
  apply hm_cover_fact_vector_back.
  eapply hm_cover_fact_vector_from_pure_open; [exact Valid|].
  rewrite (proj2 erase_marked_solution), (proj2 erase_marked_translate).
  rewrite (close_many_parallel_open xs ws B (RF.DAtom pred head) beta
    Unique Length).
  reflexivity.
Qed.

(** Закрытая атомарная голова связывания строит ранговую обратную цепочку
    с точным выбранным типом. Реальные свидетели идут в порядке [xs],
    свободные имена интерпретируются единой [beta], а внешний ключ читается
    из данного окружения без сравнения функций окружения. *)
Theorem hm_cover_closed_binding_rank_zero :
    forall xs n level ctx B (env : environment B) b key typ
      gamma epsilon beta base codes result,
    env b = EVar key -> NoDup xs ->
    Forall (runtime_term_wf n level)
      (map (hm_cover_local_vector_witness typ gamma epsilon base codes) xs) ->
    hm_cover_decode base codes (subst_logical epsilon (subst_logical gamma typ)) = result ->
    (forall c, In c (term_constants typ) ->
      c < base \/ base + length codes <= c) ->
    (forall x, In x (term_logical_support typ) -> ~ In x xs ->
      hm_cover_decode base codes (subst_logical epsilon (gamma x)) = beta x) ->
    ranked_uniform_back (length xs) 0 n level ctx B env
      (marked_solution_clause beta
        (marked_translate_clause
          (RD.close_many xs
            (RF.DAtom hm_binding (Con (BVar b) (lift_runtime typ))))))
      hm_binding (Con (EVar key) result).
Proof.
  intros xs n level ctx B env b key typ gamma epsilon beta base codes result
    Key Unique Valid Output Fresh Free.
  set (witness := hm_cover_local_vector_witness typ gamma epsilon base codes).
  set (theta := hm_cover_opened_assignment xs witness beta).
  assert (TypeEqual : subst_logical theta typ = result).
  { unfold theta, witness. eapply hm_cover_opened_type_exact; eauto. }
  pose proof (hm_cover_close_many_atomic_back xs (map witness xs) n level ctx B
    env (Con (BVar b) (lift_runtime typ)) hm_binding beta Unique
    ltac:(apply length_map) Valid) as Back.
  change (ranked_uniform_back (length (map witness xs)) 0 n level ctx B env
    (marked_solution_clause beta
      (marked_translate_clause
        (RD.close_many xs
          (RF.DAtom hm_binding (Con (BVar b) (lift_runtime typ))))))
    hm_binding
    (apply_bound_env env (solution_term theta (Con (BVar b) (lift_runtime typ)))))
    in Back.
  cbn [solution_term apply_bound_env] in Back.
  rewrite solution_term_lift_runtime, apply_bound_env_lift_runtime in Back.
  rewrite Key, TypeEqual, length_map in Back. exact Back.
Qed.

(** Фактическая [symbolic_derived] подготовленного HM-закона строит
    обратную цепочку ранга ноль с выбранным типом использования. Конечная
    граница свидетелей выбирается в текущем мире; на свободных именах
    явно требуется уже доказанное согласование с единой [beta]. *)
Theorem hm_cover_actual_derived_rank_zero :
    forall B (env : environment (hm_cover_let_binders B)) old open_level alpha
      vs a' d' matching mu slot old_ctx beta gamma epsilon base codes result
      proof_level initial mctx key,
    RulePreparationSymbolic.symbolic_prepare old open_level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    env (Some None) = EVar key ->
    scoped_term proof_level result ->
    hm_cover_decode base codes (subst_logical epsilon (subst_logical gamma (mu slot))) =
      result ->
    (forall c, In c (term_constants (mu slot)) ->
      c < base \/ base + length codes <= c) ->
    (forall x, In x (term_logical_support (mu slot)) ->
      ~ In x (hm_cover_quantified mu
        (fun y => StoreImpl.lookup y matching) env (@hm_cover_let_query B)
        a' d' vs old_ctx) ->
      hm_cover_decode base codes (subst_logical epsilon (gamma x)) = beta x) ->
    exists bound,
      initial <= bound /\
      ranked_uniform_back
        (length (hm_cover_quantified mu
          (fun y => StoreImpl.lookup y matching) env (@hm_cover_let_query B)
          a' d' vs old_ctx))
        0 bound proof_level mctx _
        (solution_environment beta env)
        (marked_solution_clause beta (marked_translate_clause
          (SG.symbolic_derived mu (fun y => StoreImpl.lookup y matching) env
            (@hm_cover_let_query B) a' d' vs old_ctx)))
        hm_binding (Con (EVar key) result).
Proof.
  intros B env old open_level alpha vs a' d' matching mu slot old_ctx beta gamma
    epsilon base codes result proof_level initial mctx key Prepare Matcher Key
    Scoped Output Fresh Free.
  set (quantified := hm_cover_quantified mu
    (fun y => StoreImpl.lookup y matching) env (@hm_cover_let_query B)
    a' d' vs old_ctx).
  destruct (hm_cover_local_vector_proof_terms (mu slot) gamma epsilon base codes
    proof_level result quantified initial Scoped Output)
    as (bound & Above & Vector & Exact).
  exists bound. split; [exact Above|].
  rewrite (hm_cover_prepared_derived_binding_exact B env old open_level alpha
    vs a' d' matching mu slot old_ctx Prepare Matcher).
  change (ranked_uniform_back (length quantified) 0 bound proof_level mctx _
    (solution_environment beta env)
    (marked_solution_clause beta
      (marked_translate_clause (RD.close_many quantified
        (binding_fact v1 (lift_runtime (mu slot))))))
    hm_binding (Con (EVar key) result)).
  unfold binding_fact.
  eapply hm_cover_closed_binding_rank_zero
    with (gamma := gamma) (epsilon := epsilon) (base := base) (codes := codes).
  - unfold solution_environment. cbn [v1]. now rewrite Key.
  - unfold quantified. apply hm_cover_quantified_nodup.
  - exact Vector.
  - exact Output.
  - exact Fresh.
  - exact Free.
Qed.

(** Для фактического подготовленного [let] конечная граница кодирования
    выбирается по полному старому контексту, типу [mu slot] и выбранному
    результату. После этого согласование свободных alias выводится из
    факторизаций, а настоящая производная строит обратную цепочку ранга
    ноль. Входное условие о локальном декодированном результате получается
    отдельным применением принципиальности к конкретной модели. *)
Theorem hm_cover_actual_derived_rank_zero_context :
    forall B (env : environment (hm_cover_let_binders B)) old open_level alpha
      vs a' d' matching mu ground saved key slot old_ctx rho result,
    RulePreparationSymbolic.symbolic_prepare old open_level alpha env (@hm_cover_let_query B) 1
      (@hm_cover_let_premise B) (@hm_cover_let_binding B) =
        Some (vs, a', d', matching) ->
    (forall v, In v vs -> StoreImpl.lookup v matching = Some (LVar slot)) ->
    guided_fresh_frame old 1 open_level mu ->
    SI.symbolic_factor old mu alpha mu ->
    ids_below old (apply_bound_env env v3) ->
    subst_logical alpha (apply_bound_env env v3) = hm_names saved ->
    subst_logical mu (apply_bound_env env v5) = ground ->
    hm_ground_expression ground ->
    env (Some None) = EVar key ->
    apply_bound_env env v0 = LVar slot ->
    RF.context_wf (fst slot) open_level old_ctx ->
    exists base,
      (forall c, In c (term_constants result) -> c < base) /\
      (forall factor_bound model pi epsilon delta gamma codes
        proof_level initial mctx,
        fst slot <= factor_bound ->
        same_below (fst slot) model rho ->
        SI.symbolic_factor factor_bound model pi epsilon ->
        SI.symbolic_factor factor_bound rho pi delta ->
        SI.symbolic_factor factor_bound pi mu gamma ->
        scoped_term proof_level result ->
        hm_cover_decode base codes
          (subst_logical epsilon (subst_logical gamma (mu slot))) = result ->
        exists bound,
          initial <= bound /\
          ranked_uniform_back
            (length (hm_cover_quantified mu
              (fun y => StoreImpl.lookup y matching) env (@hm_cover_let_query B)
              a' d' vs old_ctx))
            0 bound proof_level mctx _
            (solution_environment
              (fun x => subst_logical delta (gamma x)) env)
            (marked_solution_clause (fun x => subst_logical delta (gamma x))
              (marked_translate_clause
                (SG.symbolic_derived mu (fun y => StoreImpl.lookup y matching) env
                  (@hm_cover_let_query B) a' d' vs old_ctx)))
            hm_binding (Con (EVar key) result)).
Proof.
  intros B env old open_level alpha vs a' d' matching mu ground saved key slot
    old_ctx rho result Prepare Matcher Fresh Factor Bound Names Expr Ground
    Key Slot ContextWF.
  destruct (hm_cover_let_nonquantified_free_alias B env old open_level alpha
    vs a' d' matching mu ground saved key slot old_ctx rho [mu slot; result]
    Prepare Fresh Factor Bound Names Expr Ground Key Slot ContextWF)
    as [base [FreshConstants Alias]].
  exists base. split.
  - intros c Used. exact (FreshConstants result c (or_intror (or_introl eq_refl)) Used).
  - intros factor_bound model pi epsilon delta gamma codes proof_level initial
      mctx FactorBound Same FactorModel FactorRho FactorGamma Scoped Output.
    eapply hm_cover_actual_derived_rank_zero
      with (gamma := gamma) (epsilon := epsilon) (base := base) (codes := codes);
      try eassumption.
    + intros c Used. left. exact (FreshConstants (mu slot) c (or_introl eq_refl) Used).
    + intros x Used NotQuantified.
      eapply Alias; eauto.
Qed.
