From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Unification.Unification
  Unification.UnificationSoundness Unification.UnificationTermination
  Streams Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness Pure.Search.PureSearchFairness
  Pure.Search.PureSearchOpenCompleteness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Search.RuleSearch Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerCoverage.

Require Import Rule.Search.RuleSearchBridge.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RS := RuleSearch.
Module PS := PureSearch.
Module PI := PureSearchInvariants.

(** ** Узкое обязательство для [GRule]/[derive]

    Сложный случай — единственный шаг, у которого нет чистого образа:
    после ответа запроса [q] Rule-поиск добавляет в контекст производную
    программную формулу [derive_ctx ...] и продолжает цель [k]. Декларативное
    чтение [rule] (ilps91 §3.1) требует, чтобы эта формула была следствием закона
    [∀X. GX ⇒ DX] в силу решённого запроса. Ниже сформулирована попытка
    локального семантического утверждения; она не
    предполагает ни корректности всего поиска, ни завершения, ни того, что
    сама производная программная формула устроена каким-либо конкретным образом.

    Гипотезы обязательства:

    - [prepare ... = Some ...] — успешная подготовка Rule-шага;
    - закон [law n a d] истинен в каждом мире при каждой оценке
      [environment_valuation rho env], где модель реализует хранилище
      ответа запроса; это в точности компонент денотации [GRule];
    - открытая посылка [a'] истинна в тех же моделях. Сама по себе эта
      гипотеза не выражает перенос решённого запроса через [σX]: нужны
      дополнительные условия согласования и свежести;
    - [S'] — сертификат нормализуемости хранилища ответа, нужный
      вычислимой [derive_ctx].

    Заключение требует истинности производной программной формулы в каждой
    мире при каждой указанной оценке, реализующей хранилище. Из этого
    требования условно выводится истинность расширенного контекста
    ([derive_context_forcing]). Однако само обязательство ложно для модели
    из [tests.RuleForwardSoundExamples.derive_forward_sound_counterexample]: состояние
    ответа не обязано быть фактическим ответом поиска и сохранять свежесть.
    Контрпример не опровергает более сильную теорему с предпосылками о
    действительном ответе. *)

Definition derive_forward_sound (M : kripke_model) : Prop :=
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    (s : state) (S : store_normalizes (store s))
    (s_mid : state) (vs : list variable) (a' : RF.goal B)
    (d' : RF.clause B) (sigma : StoreImpl.t) (s' : state)
    (S' : store_normalizes (store s')),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s_mid) ->
  (forall w (rho : valuation M Empty_set),
      Kripke.valuation_in M w rho ->
      SubstitutionSemantics.realizes M rho (store s') ->
      forces_clause M w (environment_valuation M rho env)
        (RT.law n (RT.translate_goal a) (RT.translate_clause d))) ->
  (forall w (rho : valuation M Empty_set),
      Kripke.valuation_in M w rho ->
      SubstitutionSemantics.realizes M rho (store s') ->
      forces_goal M w (environment_valuation M rho env)
        (RT.translate_goal a')) ->
  forall w (rho : valuation M Empty_set),
    Kripke.valuation_in M w rho ->
    SubstitutionSemantics.realizes M rho (store s') ->
    forces_clause M w (environment_valuation M rho env)
      (RT.translate_clause
        (RD.derive_ctx s' S' env q a' d' vs sigma ctx)).

(** ** Точка использования обязательства

    Если обязательство выполнено, то добавление производной программной
    формулы к переведённому контексту сохраняет истинность контекста в мире:
    голова нового контекста истинна по обязательству, хвост — по
    предположению. Именно этот шаг нужен индукции корректности при
    возобновлении продолжения
    [resume_rule]; никаких других следствий из [derive] здесь не
    используется. *)

Lemma derive_context_forcing : forall (M : kripke_model)
    (Obl : derive_forward_sound M) B (ctx : RF.context)
    (env : environment B) level (q : RF.goal B) n
    (a : RF.goal (RF.binders n B)) (d : RF.clause (RF.binders n B))
    (k : RF.goal B) (s : state) (S : store_normalizes (store s))
    (s_mid : state) (vs : list variable) (a' : RF.goal B)
    (d' : RF.clause B) (sigma : StoreImpl.t) (s' : state)
    (S' : store_normalizes (store s')),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s_mid) ->
  (forall w (rho : valuation M Empty_set),
      Kripke.valuation_in M w rho ->
      SubstitutionSemantics.realizes M rho (store s') ->
      forces_clause M w (environment_valuation M rho env)
        (RT.law n (RT.translate_goal a) (RT.translate_clause d))) ->
  (forall w (rho : valuation M Empty_set),
      Kripke.valuation_in M w rho ->
      SubstitutionSemantics.realizes M rho (store s') ->
      forces_goal M w (environment_valuation M rho env)
        (RT.translate_goal a')) ->
  forall w (rho : valuation M Empty_set),
    Kripke.valuation_in M w rho ->
    SubstitutionSemantics.realizes M rho (store s') ->
    forces_context M w rho (translate_context ctx) ->
    forces_context M w rho
      (translate_context
        ({| RF.closure_binders := B;
            RF.closure_clause :=
              RD.derive_ctx s' S' env q a' d' vs sigma ctx;
            RF.closure_env := env |} :: ctx)).
Proof.
  intros M Obl B ctx env level q n a d k s S s_mid vs a' d' sigma s' S'
    Prepared Law Premise w rho V Real Ctx.
  simpl. constructor.
  - change (forces_clause M w (environment_valuation M rho env)
      (RT.translate_clause
        (RD.derive_ctx s' S' env q a' d' vs sigma ctx))).
    exact (Obl B ctx env level q n a d k s S s_mid vs a' d' sigma s' S'
      Prepared Law Premise w rho V Real).
  - exact Ctx.
Qed.

