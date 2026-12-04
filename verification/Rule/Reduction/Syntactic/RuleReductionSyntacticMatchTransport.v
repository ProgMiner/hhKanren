From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Matching.Matching Matching.MatchingSoundness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Preparation.RulePreparation
  Rule.Search.RuleSearch Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Search.Freshness.RuleSearchFreshness
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatching.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module M := Matching.Matching.
Module MS := Matching.MatchingSoundness.
Module RS := RuleSearch.

(** * Алгебра подстановок для переноса равенства сопоставления

    Успешная подготовка связывает нормализованные посылку и запрос
    синтаксическим равенством чистых формул:

      [solution_goal (match_image vs sigma) (solution_goal theta Ga)
         = solution_goal theta Gq],

    где [theta] — нормальная подстановка исходного хранилища.

    Равенство согласуется с подстановкой, моделирующей последующее
    хранилище [store out]. Достаточно, чтобы оно расширяло исходное
    хранилище в смысле [lookup_extends]. При нормализуемости [store out]
    такой моделью служит его нормальная подстановка.

    Ключевое наблюдение [solution_goal_norm_model]: применение модели
    хранилища к нормализованной цели даёт тот же результат, что применение
    её к исходной цели. По [store_model_restrict] модель расширяющего
    хранилища моделирует и исходное. Так на стороне запроса устраняется
    старая нормализация; на стороне посылки она остаётся под действием
    сопоставления. Перестановка нормализации с произвольной подстановкой
    здесь не используется и в общем случае неверна.

    Порядок подстановок. Равенство из [RuleReductionSyntacticMatching] содержит
    [match_image], применённый к нормализованной в исходном хранилище
    посылке. Перенос сохраняет этот порядок: сначала [match_image vs sigma],
    затем финальная подстановка. Этому соответствует композиция
    [fun v => subst_logical rho (match_image vs sigma v)],
    что и выражает лемма о композиции [solution_goal_compose]. Это
    композиция в указанном порядке, а не перестановка подстановок.

    Используемые факты о хранилищах:

    - расширение [lookup_extends (store s) (store out)] берётся из
      фактического ответа ([RuleSearchInvariantsStore.leaf_answer_lookup_extends]);
    - отсутствие имён списка [vs] в [store out] вносится явной гипотезой
      [store_absent vs (store out)]; соответствующий результат для ответа
      при дополнительных условиях находится в
      [Rule.Search.Freshness.RuleSearchFreshnessConnection.query_answer_store_absent].
      Из отсутствия следует, что при нормализуемости хранилища его
      нормальная подстановка тождественна на [vs]
      ([normal_substitution_fresh]) и что модель можно переопределять на [vs]
      ([store_model_reassign_absent]);
    - нормальная подстановка моделирует финальное хранилище
      ([normal_substitution_is_model]) и сохраняет образы нормальных форм
      ([norm_term_instance_closed] из [RulePreparation]).

    Все равенства здесь синтаксические. Модель хранилища — подстановка,
    удовлетворяющая его связям, а не модель истинности формул; ни модели
    Крипке, ни корректность секвенции [derive] здесь не рассматриваются.
    Перенос для фактического ответа даёт [prepare_answer_match_translated].

    Ни аксиом, ни [FE], ни [Eqdep], ни [proof_irrelevance] не используется. *)

(** ** 1. Термы: вложение, композиция и прозрачность нормализации

    Вспомогательные факты о термах позволяют перенести рассуждение на
    чистые цели и программные формулы: [solution_term] действует на
    термовые компоненты формулы при подстановке, а [RP.norm_term] —
    соответствующая операция нормализации. *)

(** Для вложенного runtime-терма действие [solution_term] совпадает с
    вложением результата [subst_logical]: логические переменные заменяются,
    а eigen-переменные и конструкторы терма сохраняются. *)
Lemma solution_term_lift_runtime : forall B (rho : variable -> runtime_term)
    (u : runtime_term),
  solution_term rho (lift_runtime (B := B) u) =
  lift_runtime (subst_logical rho u).
Proof.
  intros B rho u; induction u as [x|x|z|c|a IHa b IHb]; simpl.
  - reflexivity.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Композиция листовых подстановок: применение [rho] после [sigma] равно
    применению композиции [fun v => subst_logical rho (sigma v)]. Порядок
    существенен и сохранён буквально. *)
Lemma solution_term_compose : forall B (rho sigma : variable -> runtime_term)
    (t : term B),
  solution_term rho (solution_term sigma t) =
  solution_term (fun v => subst_logical rho (sigma v)) t.
Proof.
  intros B rho sigma t; induction t as [x|x|z|c|a IHa b IHb]; simpl.
  - (* переменная: обе стороны — вложение образа композиции *)
    rewrite solution_term_lift_runtime. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Если [s] нормализуемо и [rho] моделирует [s], применение [rho] к
    нормализованному терму совпадает с применением к исходному терму.
    В случае логической переменной используются корректность нормальной
    формы и [normal_instance]; связанные и eigen-переменные не заменяются. *)
Lemma solution_term_norm_model : forall B (s : StoreImpl.t)
    (S : store_normalizes s) (rho : variable -> runtime_term) (t : term B),
  store_model rho s ->
   solution_term rho (RP.norm_term s S t) = solution_term rho t.
Proof.
  unfold RP.norm_term.
  intros B s S rho t; induction t as [x|x|z|c|a IHa b IHb]; simpl; intros M.
  - (* переменная: нормальная форма сохраняет образ в модели *)
    rewrite (solution_term_lift_runtime B rho (normal_substitution s S x)).
    rewrite <- (normal_instance s (LVar x) (normal_substitution s S x) rho
      (normal_form_correct s S (LVar x)) M).
    reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** ** 2. Чистые формулы: прозрачность и композиция

    Прозрачность нормализации и закон композиции поднимаются совместной
    индукцией на взаимный синтаксис целей и программных формул. Это
    позволяет выразить применение сопоставления к старой нормальной форме
    с последующим применением модели хранилища. *)

(** Для цели и программной формулы нормализация относительно [s] не меняет
    результат применения [rho], если [s] нормализуемо и [rho] — его модель.
    Равенства относятся к синтаксису формул, а не к их истинности. *)
Theorem solution_goal_norm_model_both :
  (forall B (g : PureFormulas.goal B) (s : StoreImpl.t)
      (S : store_normalizes s) (rho : variable -> runtime_term),
     store_model rho s ->
      solution_goal rho (solution_goal (normal_substitution s S) g) =
      solution_goal rho g) /\
  (forall B (c : PureFormulas.clause B) (s : StoreImpl.t)
      (S : store_normalizes s) (rho : variable -> runtime_term),
     store_model rho s ->
      solution_clause rho (solution_clause (normal_substitution s S) c) =
      solution_clause rho c).
Proof.
  pose proof solution_term_norm_model as NormTerm.
  unfold RP.norm_term in NormTerm.
  apply (PureFormulas.formula_mutual_ind
    (fun B (g : PureFormulas.goal B) =>
       forall (s : StoreImpl.t) (S : store_normalizes s)
         (rho : variable -> runtime_term),
         store_model rho s ->
          solution_goal rho (solution_goal (normal_substitution s S) g) =
          solution_goal rho g)
    (fun B (c : PureFormulas.clause B) =>
       forall (s : StoreImpl.t) (S : store_normalizes s)
         (rho : variable -> runtime_term),
         store_model rho s ->
          solution_clause rho (solution_clause (normal_substitution s S) c) =
          solution_clause rho c)).
  - intros B0 p t s S rho M. simpl.
    rewrite (NormTerm B0 s S rho t M). reflexivity.
  - intros B0 a b s S rho M. simpl.
    rewrite (NormTerm B0 s S rho a M), (NormTerm B0 s S rho b M). reflexivity.
  - intros B0 s S rho M. reflexivity.
  - intros B0 s S rho M. reflexivity.
  - intros B0 a Ha b Hb s S rho M. simpl. rewrite (Ha s S rho M), (Hb s S rho M).
    reflexivity.
  - intros B0 a Ha b Hb s S rho M. simpl. rewrite (Ha s S rho M), (Hb s S rho M).
    reflexivity.
  - intros B0 a Ha s S rho M. simpl.
    rewrite (Ha s S rho M). reflexivity.
  - intros B0 a Ha s S rho M. simpl.
    rewrite (Ha s S rho M). reflexivity.
  - intros B0 c Hc a Ha s S rho M. simpl.
    rewrite (Hc s S rho M), (Ha s S rho M). reflexivity.
  - intros B0 n t s S rho M. simpl.
    rewrite (NormTerm B0 s S rho t M). reflexivity.
  - intros B0 g Hg n t s S rho M. simpl.
    rewrite (Hg s S rho M), (NormTerm B0 s S rho t M).
    reflexivity.
  - intros B0 c Hc s S rho M. simpl. rewrite (Hc s S rho M). reflexivity.
  - intros B0 c Hc d Hd s S rho M. simpl. rewrite (Hc s S rho M),
      (Hd s S rho M). reflexivity.
Qed.

(** Для цели нормализацию можно убрать после применения модели того же
    хранилища; для произвольной подстановки это не утверждается. *)
Corollary solution_goal_norm_model : forall B (s : StoreImpl.t)
    (S : store_normalizes s) (rho : variable -> runtime_term)
    (g : PureFormulas.goal B),
  store_model rho s ->
   solution_goal rho (solution_goal (normal_substitution s S) g) =
   solution_goal rho g.
Proof.
  intros B s S rho g M. exact (proj1 solution_goal_norm_model_both B g s S rho M).
Qed.

(** На чистых целях и программных формулах последовательное применение
    [sigma], затем [rho], совпадает с указанной поточечной композицией.
    Связанные и eigen-переменные при этом не подставляются. *)
Theorem solution_goal_compose_both :
  (forall B (g : PureFormulas.goal B) (rho sigma : variable -> runtime_term),
     solution_goal rho (solution_goal sigma g) =
     solution_goal (fun v => subst_logical rho (sigma v)) g) /\
  (forall B (c : PureFormulas.clause B) (rho sigma : variable -> runtime_term),
     solution_clause rho (solution_clause sigma c) =
     solution_clause (fun v => subst_logical rho (sigma v)) c).
Proof.
  apply (PureFormulas.formula_mutual_ind
    (fun B (g : PureFormulas.goal B) =>
       forall (rho sigma : variable -> runtime_term),
         solution_goal rho (solution_goal sigma g) =
         solution_goal (fun v => subst_logical rho (sigma v)) g)
    (fun B (c : PureFormulas.clause B) =>
       forall (rho sigma : variable -> runtime_term),
         solution_clause rho (solution_clause sigma c) =
         solution_clause (fun v => subst_logical rho (sigma v)) c)).
  - intros B0 p t rho sigma. simpl. rewrite (solution_term_compose B0 rho sigma t).
    reflexivity.
  - intros B0 a b rho sigma. simpl.
    rewrite (solution_term_compose B0 rho sigma a),
      (solution_term_compose B0 rho sigma b). reflexivity.
  - intros B0 rho sigma. reflexivity.
  - intros B0 rho sigma. reflexivity.
  - intros B0 a Ha b Hb rho sigma. simpl. rewrite (Ha rho sigma), (Hb rho sigma).
    reflexivity.
  - intros B0 a Ha b Hb rho sigma. simpl. rewrite (Ha rho sigma), (Hb rho sigma).
    reflexivity.
  - intros B0 a Ha rho sigma. simpl. rewrite (Ha rho sigma). reflexivity.
  - intros B0 a Ha rho sigma. simpl. rewrite (Ha rho sigma). reflexivity.
  - intros B0 c Hc a Ha rho sigma. simpl. rewrite (Hc rho sigma), (Ha rho sigma).
    reflexivity.
  - intros B0 n t rho sigma. simpl. rewrite (solution_term_compose B0 rho sigma t).
    reflexivity.
  - intros B0 g Hg n t rho sigma. simpl.
    rewrite (Hg rho sigma), (solution_term_compose B0 rho sigma t). reflexivity.
  - intros B0 c Hc rho sigma. simpl. rewrite (Hc rho sigma). reflexivity.
  - intros B0 c Hc d Hd rho sigma. simpl. rewrite (Hc rho sigma), (Hd rho sigma).
    reflexivity.
Qed.

(** Следствие для целей: композиция подстановок применяется в порядке
    «сначала [sigma], затем [rho]». *)
Corollary solution_goal_compose : forall B
    (rho sigma : variable -> runtime_term) (g : PureFormulas.goal B),
  solution_goal rho (solution_goal sigma g) =
  solution_goal (fun v => subst_logical rho (sigma v)) g.
Proof.
  intros B rho sigma g. exact (proj1 solution_goal_compose_both B g rho sigma).
Qed.

(** ** 3. Свежие имена: отсутствие в финальном хранилище

    [store_absent vs st] означает, что ни одно имя из [vs] не встречается в
    видимых связях [st] — ни ключом, ни внутри образа
    ([Store.store_absent]). Если хранилище нормализуемо, его
    нормальная подстановка тождественна на [vs]; модель хранилища можно
    свободно переопределять на [vs]. *)

(** Две подстановки, совпадающие вне списка имён [vs], одинаково действуют
    на runtime-терм, в котором ни одно имя из [vs] не встречается.
    Предположений о хранилище или о том, что подстановки — модели, нет. *)
Lemma instance_fresh_insensitive : forall (rho rho' : variable -> runtime_term)
    (vs : list variable) (t : runtime_term),
  (forall x, ~ In x vs -> rho' x = rho x) ->
  (forall v, In v vs -> ~ occurs v t) ->
  subst_logical rho' t = subst_logical rho t.
Proof.
  intros rho rho' vs t Agree Free.
  apply MS.instance_occurs_agree. intros v O.
  destruct (in_dec variable_eq_dec v vs) as [X|X].
  - exfalso. exact (Free v X O).
  - exact (Agree v X).
Qed.

(** Нормальная подстановка нормализуемого хранилища тождественна на именах
    списка [vs], отсутствующего в хранилище: в частности, для этих имён
    нет связей по ключу. *)
Lemma normal_substitution_fresh : forall (st : StoreImpl.t)
    (S : store_normalizes st) (vs : list variable),
  store_absent vs st ->
  forall x, In x vs -> normal_substitution st S x = LVar x.
Proof.
  intros st S vs Abs x X.
  apply (normal_substitution_free st (normal_substitution st S)
    (normal_substitution_correct st S) x (proj1 Abs x X)).
Qed.

(** Если имена из [vs] отсутствуют в ключах и образах связей хранилища,
    то подстановка, совпадающая с его моделью вне [vs], также является
    моделью. Значения на именах списка могут выбираться произвольно. *)
Lemma store_model_reassign_absent : forall (st : StoreImpl.t)
    (vs : list variable) (rho rho' : variable -> runtime_term),
  store_absent vs st -> store_model rho st ->
  (forall x, ~ In x vs -> rho' x = rho x) ->
  store_model rho' st.
Proof.
  intros st vs rho rho' [Keys Imgs] M Agree x t L.
  assert (X : ~ In x vs) by (intros X; rewrite (Keys x X) in L; discriminate L).
  rewrite (Agree x X).
  rewrite (instance_fresh_insensitive rho rho' vs t Agree (Imgs x t L)).
  exact (M x t L).
Qed.
