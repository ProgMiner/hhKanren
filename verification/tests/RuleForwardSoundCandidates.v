From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureSemantics Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive
  Rule.Preparation.RulePreparationForwardSound.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.

(** ** Исправленная узкая формулировка и её открытые части

    Доказанный выше [law_forward_telescope] — это точный локальный
    forward-шаг: закон и посылка берутся в ОДНОЙ телескопной инстанциации
    [ts]. Исправленный инвариант добавляет к нему две связи с исполнением
    поиска, которых в исходном обязательстве не было (и из-за отсутствия
    которых оно ложно).

    Ниже инвариант и обе связи сформулированы как определения. Это НЕ
    аксиомы и НЕ доказанные утверждения: они фиксируют ровно те
    обязанности, которые остаются открытыми, чтобы их нельзя было
    замаскировать. Доказанная часть — [law_forward_telescope] и
    семантические леммы о нормализации, подстановке и телескопе. *)

(** Хранилище [σX], читаемое [derive]: связь выделенной переменной её
    образом, свободные имена — собой. *)
Definition derive_sigma (sigma : StoreImpl.t) : variable -> runtime_term :=
  fun x => match StoreImpl.lookup x sigma with
           | Some t => t
           | None => LVar x
           end.

(** Связь «ответ запроса даёт посылку в σX-инстанциации». Если запрос [q]
    истинен во всех моделях хранилища ответа, то σX-образ открытой посылки
    [a'] истинен в σ-составной оценке. Такая связь мотивирована уравнением
    сопоставления [σX(θ a') = θ q], но определение ниже не предполагает
    этого уравнения. Оно только СФОРМУЛИРОВАНО и в таком общем
    виде ложно: [tests.RuleMatchingSemanticsExamples.sigma_premise_link_false] даёт
    контрпример. Там же доказана связь при явных предпосылках сопоставления
    и свежести. *)
Definition sigma_premise_link (M : kripke_model) : Prop :=
  forall B (env : environment B) (q a' : RF.goal B)
    (sigma : StoreImpl.t) (s' : state),
  (forall w (rho : valuation M Empty_set),
     valuation_in M w rho ->
     SubstitutionSemantics.realizes M rho (store s') ->
     forces_goal M w (environment_valuation M rho env)
       (RT.translate_goal q)) ->
  (forall w (rho : valuation M Empty_set),
     valuation_in M w rho ->
     SubstitutionSemantics.realizes M rho (store s') ->
     forces_goal M w
       (environment_valuation M
         (sigma_valuation M rho (derive_sigma sigma)) env)
       (RT.translate_goal a')).

(** Семантика замыкания производной программной формулы: если нормализованный
    σX-образ заключения истинен при всех значениях обобщённых переменных,
    то замыкание [close_many] истинно. Такая формулировка ложна для
    растущих областей: [tests.RuleMatchingSemanticsClosure.close_many_bridge_false]
    использует значение будущего мира, отсутствующее в текущем. Достаточный
    мост с другими предпосылками доказан в [RulePreparationCloseSemantics]. *)
Definition close_many_bridge (M : kripke_model) : Prop :=
  forall B (qs : list variable) (d : RF.clause B) w
    (rho : valuation M B),
  NoDup qs ->
  (forall assign : variable -> individual M,
     (forall v, In v qs -> domain M w (assign v)) ->
     forall rho',
       (forall x, In x qs -> logical_value M rho' x = assign x) ->
       (forall x, ~ In x qs ->
          logical_value M rho' x = logical_value M rho x) ->
       forces_clause M w rho' (RT.translate_clause d)) ->
  forces_clause M w rho (RT.translate_clause (RD.close_many qs d)).

(** Исправленный инвариант: локальная корректность forward-шага при
    правильной связи запроса, ответа, [σX], обобщения и контекста.
    В отличие от [derive_forward_sound]:

    - денотация берётся у ЗАПРОСА [q], а не у открытой посылки [a'];
    - требуется свежесть [vs] относительно хранилища ответа и отсутствие
      [vs] в лексическом окружении;
    - заключение относится к телу [norm(σX d')] до замыкания, а замыкание
      вынесено в отдельную обязанность [close_many_bridge].

    Формулировка приведена как кандидат; в этом файле она не доказана.
    Нельзя обосновать её простым обращением к [sigma_premise_link] или
    [close_many_bridge]: оба широко сформулированных свойства опровергнуты
    в последующих файлах. *)
Definition derive_forward_sound_fixed (M : kripke_model) : Prop :=
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    (s : state) (S : store_normalizes (store s))
    (s_mid : state) (vs : list variable) (a' : RF.goal B)
    (d' : RF.clause B) (sigma : StoreImpl.t) (s' : state)
    (S' : store_normalizes (store s')),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, s_mid) ->
  store_normalizes (store s') ->
  (forall v, In v vs -> StoreImpl.lookup v (store s') = None) ->
  (forall v, In v vs -> forall x t,
     StoreImpl.lookup x (store s') = Some t -> ~ occurs v t) ->
  (forall b v, In v vs -> ~ occurs v (env b)) ->
  (forall x t, StoreImpl.lookup x sigma = Some t -> In x vs) ->
  (forall w (rho : valuation M Empty_set),
     valuation_in M w rho ->
     SubstitutionSemantics.realizes M rho (store s') ->
     forces_goal M w (environment_valuation M rho env)
       (RT.translate_goal q)) ->
  (forall w (rho : valuation M Empty_set),
     valuation_in M w rho ->
     SubstitutionSemantics.realizes M rho (store s') ->
     forces_clause M w (environment_valuation M rho env)
       (RT.law n (RT.translate_goal a) (RT.translate_clause d))) ->
  forall w (rho : valuation M Empty_set),
    valuation_in M w rho ->
    SubstitutionSemantics.realizes M rho (store s') ->
    forces_clause M w (environment_valuation M rho env)
      (RT.translate_clause
        (RP.norm_clause (store s') S'
           (RD.sigma_subst_clause (derive_sigma sigma) d'))).

(** Замечание о свежести формул. Помимо явно перечисленных условий
    инвариант опирается на стандартную корректность исполнения: [q], [a],
    [d], [k], замыкания контекста и значения [env] не содержат
    идентификаторов из [vs] (в реальном прогоне это следует из
    [RuleSearch.prepare_wf]/[leaf_wf] и [next_id s]-границы, поскольку
    [vs] выделяются после формул). Условие [dom σ ⊆ vs] включено в
    инвариант явно. Свежесть формул относительно [vs] — часть той же
    обязанности [sigma_premise_link], а не отдельная аксиома. *)

(** ** Что доказано, а что нет

    Доказано (без аксиом, FE и равенства доказательств):

    - [tests.RuleForwardSoundExamples.derive_forward_sound_counterexample]: исходное обязательство
      [derive_forward_sound] ЛОЖНО;
    - [norm_rule_forces]: нормализация хранилищем сохраняет истинность
      целей и программных формул;
    - [sigma_subst_rule_forces]: семантика подстановки [σX] через
      [sigma_valuation];
    - [open_telescope_translate_goal]/[open_telescope_translate_clause]:
      семантика телескопического открытия переведённых формул;
    - [telescope_valuation_binders]: телескопная оценка совпадает с
      [binders_valuation];
    - [law_forward_telescope]: forward-шаг закона при одной инстанциации.

    Не доказано и явно вынесено в определения:

    - [sigma_premise_link] и [close_many_bridge] заданы как свойства и
      опровергнуты в файлах семантики сопоставления и замыкания;
    - [derive_forward_sound_fixed] здесь только сформулировано. Его
      название не является доказательством; последующие результаты о
      фактических ответах необходимо рассматривать с их предпосылками.

    Поэтому общая корректность Rule-поиска здесь не утверждается. *)

(** Отчёт об аксиомах: у доказанных утверждений нет нестандартных аксиом. *)
