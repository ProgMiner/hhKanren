From Stdlib Require Import List Lia.
Require Import Terms Substitution.Substitution Substitution.SubstitutionNormal
  Rule.Preparation.RulePreparationSymbolicInterface
  Rule.Search.Completeness.RuleSearchCompleteness.

(** * Алгебра направляющего решения

    Все равенства подстановок поточечные; ограничение факторизации касается
    идентификаторов ключей, но не идентификаторов в их образах и не уровней.
    Эти леммы связывают выбранное направляющее решение и условные данные
    результата запроса; сами по себе они не строят ни такого результата,
    ни направляющего выбора с требуемыми свойствами. *)

(** Последовательное применение сначала [inner], затем [outer]. *)
Definition guided_compose (outer inner : variable -> runtime_term) :=
  fun x => instance outer (inner x).

(** Поглощение означает неподвижность после подстановки на всех именах. *)
Definition guided_absorbs (rho sigma : variable -> runtime_term) : Prop :=
  forall x, instance rho (sigma x) = rho x.

(** Композиция допустимых подстановок сохраняет уровни eigen-переменных. *)
Lemma guided_compose_scoped : forall outer inner,
  scoped_instance outer -> scoped_instance inner ->
  scoped_instance (guided_compose outer inner).
Proof. intros; now apply scoped_instance_compose. Qed.

(** Последовательная факторизация не требует ограниченности образов. *)
Lemma guided_factor_compose : forall p rho pi mu delta gamma,
  symbolic_factor p rho pi delta ->
  symbolic_factor p pi mu gamma ->
  symbolic_factor p rho mu (guided_compose delta gamma).
Proof.
  intros p rho pi mu delta gamma A B x X.
  unfold guided_compose.
  rewrite <- instance_compose, (B x X). apply A; exact X.
Qed.

(** Поглощение сохраняется после произвольной внешней подстановки. *)
Lemma guided_compose_absorbs : forall delta gamma mu,
  guided_absorbs gamma mu ->
  guided_absorbs (guided_compose delta gamma) mu.
Proof.
  intros delta gamma mu A x. unfold guided_compose.
  rewrite <- instance_compose, A. reflexivity.
Qed.

(** Факторизация через поглощённую подстановку даёт буквальное совпадение
    ниже границы для всех уровней; новые имена внутри образов разрешены. *)
Lemma guided_factor_same_below : forall p rho mu beta,
  symbolic_factor p rho mu beta -> guided_absorbs beta mu ->
  same_below p rho beta.
Proof.
  intros p rho mu beta F A x X.
  rewrite <- (F x X). apply A.
Qed.

(** Сводка алгебраического шага после получения условных данных ответа. *)
Theorem guided_answer_factor : forall p rho pi mu delta gamma,
  scoped_instance delta -> scoped_instance gamma ->
  symbolic_factor p rho pi delta ->
  symbolic_factor p pi mu gamma -> guided_absorbs gamma mu ->
  scoped_instance (guided_compose delta gamma) /\
  symbolic_factor p rho mu (guided_compose delta gamma) /\
  guided_absorbs (guided_compose delta gamma) mu /\
  same_below p rho (guided_compose delta gamma).
Proof.
  intros p rho pi mu delta gamma SD SG F G A.
  assert (B : guided_absorbs (guided_compose delta gamma) mu).
  { now apply guided_compose_absorbs. }
  assert (H : symbolic_factor p rho mu (guided_compose delta gamma)).
  { eapply guided_factor_compose; eauto. }
  split; [now apply guided_compose_scoped|].
  split; [exact H|].
  split; [exact B|]. eapply guided_factor_same_below; eauto.
Qed.

(** Внешняя подстановка сохраняет уравнения модели хранилища. *)
Lemma guided_compose_store_model : forall delta gamma st,
  store_model gamma st -> store_model (guided_compose delta gamma) st.
Proof.
  intros delta gamma st M x t L. unfold guided_compose.
  rewrite (M x t L), instance_compose. reflexivity.
Qed.

(** Поглощение на переменных распространяется на любой runtime-терм. *)
Lemma guided_absorbs_term : forall rho sigma,
  guided_absorbs rho sigma ->
  forall t, instance rho (instance sigma t) = instance rho t.
Proof.
  intros rho sigma A t.
  induction t as [y|y|y|c|a IH b IHb]; simpl; try reflexivity.
  - apply A.
  - destruct y.
  - now rewrite IH, IHb.
Qed.

(** Поглощение канонической подстановки эквивалентно модели исходного
    нормализуемого хранилища; равенство функций не используется. *)
Lemma guided_normal_absorbs_iff : forall st (N : store_normalizes st) rho,
  guided_absorbs rho (normal_substitution st N) <-> store_model rho st.
Proof.
  intros st N rho; split.
  - intros A x t L.
    rewrite <- (A x), (normal_substitution_is_model st N x t L).
    now apply guided_absorbs_term.
  - intros M x.
    now apply RuleSearchCompleteness.model_absorbs_normal_substitution.
Qed.

(** Выбор модели нормализуемого входного хранилища автоматически даёт
    глобальное поглощение её канонической подстановки; существование выбора
    с дополнительными свойствами факторизации здесь не утверждается. *)
Lemma guided_choice_absorbs_input : forall st (N : store_normalizes st) pi,
  store_model pi st -> guided_absorbs pi (normal_substitution st N).
Proof. intros; apply guided_normal_absorbs_iff; assumption. Qed.

(** Обратно, глобальное поглощение уже обеспечивает модель входа. *)
Lemma guided_choice_models_input : forall st (N : store_normalizes st) pi,
  guided_absorbs pi (normal_substitution st N) -> store_model pi st.
Proof. intros; apply (proj1 (guided_normal_absorbs_iff st N pi)); assumption. Qed.

(** Если фактический ответ сохраняет каноническую входную подстановку на
    старых ключах, результирующая факторизация сохраняет и её экземпляры.
    В образах старых ключей допустимы как новые идентификаторы, в том числе
    выделенные имена, так и любые уровни, разрешённые scoped-условиями. *)
Lemma guided_retarget_initial : forall old p rho alpha mu beta,
  old <= p ->
  symbolic_factor old mu alpha mu ->
  symbolic_factor p rho mu beta ->
  forall x, fst x < old ->
    instance beta (instance mu (alpha x)) = rho x.
Proof.
  intros old p rho alpha mu beta Bound Stable Factor x X.
  rewrite (Stable x X). apply Factor. lia.
Qed.

(** Полный условный стык для ответа: остаток допустим, факторизует исходную
    подстановку, совпадает с ней на всех старых уровнях и моделирует ответ.
    Утверждение применяется к заданным [mu] и [gamma] при перечисленных
    предпосылках; существование удовлетворяющих им данных оно не доказывает. *)
Theorem guided_answer_store_factor : forall p rho pi mu delta gamma st,
  scoped_instance delta -> scoped_instance gamma ->
  symbolic_factor p rho pi delta ->
  symbolic_factor p pi mu gamma -> guided_absorbs gamma mu ->
  store_model gamma st ->
  scoped_instance (guided_compose delta gamma) /\
  symbolic_factor p rho mu (guided_compose delta gamma) /\
  same_below p rho (guided_compose delta gamma) /\
  guided_absorbs (guided_compose delta gamma) mu /\
  store_model (guided_compose delta gamma) st.
Proof.
  intros p rho pi mu delta gamma st D G F H A M.
  destruct (guided_answer_factor p rho pi mu delta gamma D G F H A)
    as [S [Fact [Abs Same]]].
  split; [exact S|]. split; [exact Fact|]. split; [exact Same|].
  split; [exact Abs|]. now apply guided_compose_store_model.
Qed.
