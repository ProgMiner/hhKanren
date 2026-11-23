Require Import tests.RuleOrdinarySearchBridge.
From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Kripke Streams Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchSoundness Pure.Search.PureSearchFairness
  Pure.Search.PureSearchOpenCompleteness
  Rule.RuleFormulas Rule.RuleTranslation Rule.Search.RuleSearch
  Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerCoverage Rule.Search.RuleSearchBridge.

Module RT := RuleTranslation.
Module RS := RuleSearch.
Module PS := PureSearch.
Module PI := PureSearchInvariants.
Module RB := RuleOrdinarySearchBridge.
Module RF := RuleFormulas.

(** * Мост от денотации обычного ответа к открытой общезначимости

    Файл закрывает ту часть композиции «Rule-поиск → чистый вывод», которая
    до сих пор оставалась явной гипотезой [open_solution_valid] в
    [RuleReductionSyntacticAnswerCoverage.open_answer_coverage] и в
    [RuleOrdinarySearchBridge.rule_ordinary_answer_coverage]. А именно: денотация
    фактического ответа обычного (свободного от [GRule]) листа уже содержит
    ровно ту семантическую информацию, которую требует открытая
    общезначимость преобразованной секвенции.

    Первый слой — чисто семантическая лемма о подстановке решения. Она
    связывает истинность формулы после [solution_goal] с истинностью исходной
    формулы в переоценке [substituted_valuation]: логическая переменная [x]
    получает значение своего образа [sigma x]. Результат не требует ни
    нормализуемости, ни ограниченности области видимости: это общая
    семантика подстановки свободных логических переменных.

    Второй слой — перенос этой леммы на контекст замыканий и вывод
    [open_solution_valid] из [leaf_denotation]. Здесь существенно только одно
    синтаксическое условие на решение: [store_model sigma (store out)]. Оно
    выражает, что образы [sigma] согласованы со связями выходного хранилища,
    и в конкретном случае канонической нормальной подстановки выполняется по
    [normal_substitution_is_model]. Никакой другой семантической гипотезы не
    нужно: области видимости, допустимость [sigma] и нормализуемость в этот
    шаг не входят, потому что [leaf_denotation] кванторно по всем моделям,
    мирам и допустимым оценкам.

    Третий слой — сборка с уже доказанным покрытием. Из денотации ответа
    выводятся [open_solution_valid], [scoped_instance] канонической
    подстановки и моделирование входного хранилища; последнее получается из
    [lookup_extends (store s) (store out)] — естественного инварианта
    исполнения, состоящего только из добавления связей. Так как [lookup_extends]
    в текущей базе не доказан ни для Rule-LTS, ни для чистого LTS, он
    предъявлен явной гипотезой и не замаскирован: это единственное
    синтаксическое условие, оставшееся за пределами семантического моста. *)

(** ** Семантика применения решения

    Всё дальнейшее до конца раздела параметризовано произвольной моделью
    Крипке: именно квантор по моделям делает перенос денотации в открытую
    общезначимость возможным. *)

Section SemanticBridge.
  Context (M : kripke_model).

  (** Вложение runtime-терма вычисляется как [eval_runtime]: связанных имён
      у runtime-терма нет, поэтому тип связанных имён оценки не важен. *)
  Lemma bridge_eval_lift_runtime : forall B (v : valuation M B) t,
      eval M v (lift_runtime t) = eval_runtime M v t.
  Proof.
    intros B v t; induction t as [x|x|x|c|a IHa b IHb]; simpl;
      try reflexivity.
    - destruct x.
    - now rewrite IHa, IHb.
  Qed.

  (** Вычисление подставленного терма совпадает с вычислением исходного
      терма в переоценке [substituted_valuation]. Логическая переменная
      получает значение своего образа; связанные и eigen-переменные
      переоценка не меняет. *)
  Lemma bridge_eval_solution_term : forall B (t : term B)
      (v : valuation M B) sigma,
      eval M v (solution_term sigma t) =
      eval M (substituted_valuation M v sigma) t.
  Proof.
    intros B t; induction t as [x|x|x|c|a IHa b IHb];
      intros v sigma; simpl.
    - rewrite bridge_eval_lift_runtime. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - now rewrite IHa, IHb.
  Qed.

  (** Согласие двух оценок по всем трём компонентам. Функциональная
      экстенсиональность не нужна и не используется: согласие остаётся
      отдельными поточечными равенствами. *)
  Definition bridge_valuation_agrees {B} (v q : valuation M B) : Prop :=
    (forall x, logical_value M v x = logical_value M q x) /\
    (forall x, eigen_value M v x = eigen_value M q x) /\
    (forall b, bound_value M v b = bound_value M q b).

  (** Поточечно согласные оценки дают одинаковую истинность цели. *)
  Lemma bridge_forcing_goal : forall B (g : PureFormulas.goal B) w
      (v q : valuation M B),
      bridge_valuation_agrees v q ->
      (forces_goal M w v g <-> forces_goal M w q g).
  Proof.
    intros B g w v q [L [E V]].
    exact (proj1 (open_forcing_pointwise M) B g w v q L E V).
  Qed.

  (** Поточечно согласные оценки дают одинаковую истинность программной
      формулы. *)
  Lemma bridge_forcing_clause : forall B (c : PureFormulas.clause B) w
      (v q : valuation M B),
      bridge_valuation_agrees v q ->
      (forces_clause M w v c <-> forces_clause M w q c).
  Proof.
    intros B c w v q [L [E V]].
    exact (proj2 (open_forcing_pointwise M) B c w v q L E V).
  Qed.

  (** Переоценка продолжается под квантор: расширение оценки новым связанным
      именем коммутирует с [substituted_valuation] поточечно. Логические
      значения не меняются ни там, ни там; значение нового имени одно и то
      же; значения старых связанных имён сохраняются. *)
  Lemma bridge_agrees_extend : forall B (v : valuation M B) sigma x,
      bridge_valuation_agrees
        (substituted_valuation M (extend M x v) sigma)
        (extend M x (substituted_valuation M v sigma)).
  Proof.
    intros B v sigma x; split; [|split].
    - intro y. simpl. rewrite eval_runtime_extend. reflexivity.
    - intro y. reflexivity.
    - intros [b|]; reflexivity.
  Qed.

  (** ** Подстановка решения и истинность формул

      Основная семантическая лемма: подстановка решения в цель или
      программную формулу равносильна вычислению исходной формулы в
      переоценке [substituted_valuation]. Доказательство — взаимная индукция
      по синтаксису; кванторы используют [bridge_agrees_extend], импликация —
      индукционные предположения в будущем мире. *)
  Lemma solution_forcing_mutual :
    (forall B (g : PureFormulas.goal B) w (v : valuation M B) sigma,
        forces_goal M w v (solution_goal sigma g) <->
        forces_goal M w (substituted_valuation M v sigma) g) /\
    (forall B (c : PureFormulas.clause B) w (v : valuation M B) sigma,
        forces_clause M w v (solution_clause sigma c) <->
        forces_clause M w (substituted_valuation M v sigma) c).
  Proof.
    apply (PureFormulas.formula_mutual_ind
      (fun B (g : PureFormulas.goal B) => forall w (v : valuation M B) sigma,
          forces_goal M w v (solution_goal sigma g) <->
          forces_goal M w (substituted_valuation M v sigma) g)
      (fun B (c : PureFormulas.clause B) => forall w (v : valuation M B) sigma,
          forces_clause M w v (solution_clause sigma c) <->
          forces_clause M w (substituted_valuation M v sigma) c)).
    - (* GAtom *) intros B p t w v sigma. simpl.
      rewrite bridge_eval_solution_term. reflexivity.
    - (* GEq *) intros B a b w v sigma. simpl.
      rewrite !bridge_eval_solution_term. reflexivity.
    - (* GTrue *) intros B w v sigma. simpl. tauto.
    - (* GFalse *) intros B w v sigma. simpl. tauto.
    - (* GAnd *) intros B a IHa b IHb w v sigma. simpl.
      split; intros [A C].
      + split.
        * exact (proj1 (IHa w v sigma) A).
        * exact (proj1 (IHb w v sigma) C).
      + split.
        * exact (proj2 (IHa w v sigma) A).
        * exact (proj2 (IHb w v sigma) C).
    - (* GOr *) intros B a IHa b IHb w v sigma. simpl.
      split; intros [A|C].
      + left. exact (proj1 (IHa w v sigma) A).
      + right. exact (proj1 (IHb w v sigma) C).
      + left. exact (proj2 (IHa w v sigma) A).
      + right. exact (proj2 (IHb w v sigma) C).
    - (* GExists *) intros B a IH w v sigma. simpl.
      split.
      + intros [x [D H]]. exists x. split; [exact D|].
        apply (proj1 (bridge_forcing_goal (option B) a w _ _
            (bridge_agrees_extend B v sigma x))).
        exact (proj1 (IH w (extend M x v) sigma) H).
      + intros [x [D H]]. exists x. split; [exact D|].
        apply (proj2 (IH w (extend M x v) sigma)).
        apply (proj2 (bridge_forcing_goal (option B) a w _ _
            (bridge_agrees_extend B v sigma x)) H).
    - (* GForall *) intros B a IH w v sigma. simpl.
      split; intros H u x R D.
      + apply (proj1 (bridge_forcing_goal (option B) a u _ _
          (bridge_agrees_extend B v sigma x))).
        exact (proj1 (IH u (extend M x v) sigma) (H u x R D)).
      + apply (proj2 (IH u (extend M x v) sigma)).
        apply (proj2 (bridge_forcing_goal (option B) a u _ _
          (bridge_agrees_extend B v sigma x)) (H u x R D)).
    - (* GImplies *) intros B d IHd a IHa w v sigma. simpl.
      split; intros H u R C.
      + apply (proj1 (IHa u v sigma)).
        apply H; [exact R|].
        exact (proj2 (IHd u v sigma) C).
      + apply (proj2 (IHa u v sigma)).
        apply H; [exact R|].
        exact (proj1 (IHd u v sigma) C).
    - (* DAtom *) intros B p t w v sigma. simpl.
      rewrite bridge_eval_solution_term. reflexivity.
    - (* DImplies *) intros B a IHa p t w v sigma. simpl.
      split; intros H u R G.
      + rewrite <- bridge_eval_solution_term.
        apply H; [exact R|].
        exact (proj2 (IHa u v sigma) G).
      + rewrite bridge_eval_solution_term.
        apply H; [exact R|].
        exact (proj1 (IHa u v sigma) G).
    - (* DForall *) intros B a IH w v sigma. simpl.
      split; intros H u x R D.
      + apply (proj1 (bridge_forcing_clause (option B) a u _ _
          (bridge_agrees_extend B v sigma x))).
        exact (proj1 (IH u (extend M x v) sigma) (H u x R D)).
      + apply (proj2 (IH u (extend M x v) sigma)).
        apply (proj2 (bridge_forcing_clause (option B) a u _ _
          (bridge_agrees_extend B v sigma x)) (H u x R D)).
    - (* DAnd *) intros B a IHa b IHb w v sigma. simpl.
      split; intros [A C].
      + split.
        * exact (proj1 (IHa w v sigma) A).
        * exact (proj1 (IHb w v sigma) C).
      + split.
        * exact (proj2 (IHa w v sigma) A).
        * exact (proj2 (IHb w v sigma) C).
  Qed.

  (** Следствие для целей. *)
  Corollary solution_forcing_goal : forall B (g : PureFormulas.goal B) w
      (v : valuation M B) sigma,
      forces_goal M w v (solution_goal sigma g) <->
      forces_goal M w (substituted_valuation M v sigma) g.
  Proof. exact (proj1 solution_forcing_mutual). Qed.

  (** Следствие для программных формул. *)
  Corollary solution_forcing_clause : forall B (c : PureFormulas.clause B) w
      (v : valuation M B) sigma,
      forces_clause M w v (solution_clause sigma c) <->
      forces_clause M w (substituted_valuation M v sigma) c.
  Proof. exact (proj2 solution_forcing_mutual). Qed.

  (** ** Оценка окружения после применения решения

      Оценка [environment_valuation] переоценки решения совпадает
      поточечно с [substituted_valuation] лексического окружения. Для
      связанного имени используется [eval_runtime_instance]: применение
      решения к терму окружения вычисляется переоценкой. *)
  Lemma bridge_environment_valuation_solution : forall B
      (rho : valuation M Empty_set) (e : environment B) sigma,
      bridge_valuation_agrees
        (substituted_valuation M
          (environment_valuation M rho (solution_environment sigma e)) sigma)
        (environment_valuation M (substituted_valuation M rho sigma) e).
  Proof.
    intros B rho e sigma; split; [|split].
    - intro x. simpl. apply eval_runtime_logical_agrees; reflexivity.
    - intro x. reflexivity.
    - intro b. simpl. change (eval_runtime M rho (instance sigma (e b)) =
        eval_runtime M (substituted_valuation M rho sigma) (e b)).
      apply eval_runtime_instance.
  Qed.

  (** ** Истинность контекста после применения решения

      Контекст замыканий преобразуется решением покомпонентно. Истинность
      преобразованного контекста в оценке [rho] равносильна истинности
      исходного контекста в переоценке [substituted_valuation rho sigma].
      Доказательство — индукция по списку замыканий; для головы применяются
      лемма о программных формулах и согласие оценок окружений. *)
  Lemma solution_context_forcing : forall w
      (rho : valuation M Empty_set) (d : PureFormulas.context) sigma,
      forces_context M w rho (solution_context sigma d) <->
      forces_context M w (substituted_valuation M rho sigma) d.
  Proof.
    intros w rho d; induction d as [|c rest IH]; intro sigma.
    - simpl. split; constructor.
    - destruct c as [B cl e]. simpl.
      split; intro H; inversion H as [|? ? Hc Hr]; constructor.
      + unfold forces_closure in Hc.
        unfold forces_closure.
        simpl in Hc.
        simpl.
        assert (HcSub : forces_clause M w
            (substituted_valuation M
              (environment_valuation M rho (solution_environment sigma e))
              sigma) cl).
        { exact (proj1 (solution_forcing_clause B cl w
            (environment_valuation M rho (solution_environment sigma e))
            sigma) Hc). }
        exact (proj1 (bridge_forcing_clause B cl w _ _
          (bridge_environment_valuation_solution B rho e sigma)) HcSub).
      + exact (proj1 (IH sigma) Hr).
      + unfold forces_closure in Hc.
        unfold forces_closure.
        simpl in Hc.
        simpl.
        assert (HcSub : forces_clause M w
            (substituted_valuation M
              (environment_valuation M rho (solution_environment sigma e))
              sigma) cl).
        { exact (proj2 (bridge_forcing_clause B cl w _ _
            (bridge_environment_valuation_solution B rho e sigma)) Hc). }
        exact (proj2 (solution_forcing_clause B cl w
          (environment_valuation M rho (solution_environment sigma e))
          sigma) HcSub).
      + exact (proj2 (IH sigma) Hr).
  Qed.
End SemanticBridge.

(** ** Мост к открытой общезначимости

    Денотация листа кванторна по всем моделям, мирам и допустимым оценкам.
    Поэтому она уже влечёт общезначимость секвенции в любом решении,
    моделирующем выходное хранилище. Именно это и есть недостающее звено:
    [open_solution_valid] перестаёт быть отдельным постулатом и становится
    следствием фактического ответа. *)

(** Переоценка решения сохраняет допустимость: логическая переменная
    получает значение терма при исходной оценке, а значение терма в
    допустимой оценке принадлежит текущей области. *)
Lemma substituted_valuation_admissible : forall (M : kripke_model) B w
    (rho : valuation M B) sigma,
  valuation_in M w rho ->
  valuation_in M w (substituted_valuation M rho sigma).
Proof.
  intros M B w rho sigma V.
  destruct V as [L [E D]]; split; [|split]; simpl.
  - intro x. exact (eval_runtime_in_domain M B w rho (sigma x)
      (conj L (conj E D))).
  - exact E.
  - exact D.
Qed.

(** Денотация ответа реализует и входное хранилище, но только семантически:
    в переоценке решения. Это точное семантическое содержание [store_model]
    на входе. Синтаксическое равенство [sigma x = instance sigma t] из него
    не выводится: для этого нужна разделяющая модель, которой в базе нет.
    Поэтому в теореме покрытия ниже синтаксическое условие берётся из
    [lookup_extends], а не постулируется заново. *)
Lemma leaf_denotation_realizes_input : forall B
    (d : PureFormulas.context) (e : environment B)
    (g : PureFormulas.goal B) s out sigma (M : kripke_model) w
    (rho : valuation M Empty_set),
  PureSearchSoundness.leaf_denotation M d e g s out ->
  store_model sigma (store out) ->
  valuation_in M w rho ->
  realizes M rho (store out) ->
  realizes M (substituted_valuation M rho sigma) (store s).
Proof.
  intros B d e g s out sigma M w rho Den Model V R.
  assert (R' : realizes M (substituted_valuation M rho sigma) (store out)).
  { intros x t L.
    change (eval_runtime M rho (sigma x) =
      eval_runtime M (substituted_valuation M rho sigma) t).
    rewrite <- eval_runtime_instance.
    rewrite (Model x t L). reflexivity. }
  exact (proj1 (Den w (substituted_valuation M rho sigma)
    (substituted_valuation_admissible M Empty_set w rho sigma V) R')).
Qed.

(** Денотация ответа обычного листа даёт [open_solution_valid] для любого
    решения, моделирующего выходное хранилище. Ни нормализуемость, ни
    [scoped_store], ни [scoped_instance] здесь не нужны: доказательство
    предъявляет переоценку [substituted_valuation rho sigma] и пользуется
    только кванторной денотацией. *)
Lemma leaf_denotation_open_solution_valid : forall B
    (d : PureFormulas.context) (e : environment B)
    (g : PureFormulas.goal B) s out sigma,
  (forall M : kripke_model,
     PureSearchSoundness.leaf_denotation M d e g s out) ->
  store_model sigma (store out) ->
  open_solution_valid d e g sigma.
Proof.
  intros B d e g s out sigma Den Model.
  unfold open_solution_valid, sequent_valid.
  intros M w rho V C.
  assert (V' : valuation_in M w (substituted_valuation M rho sigma)).
  { exact (substituted_valuation_admissible M Empty_set w rho sigma V). }
  assert (R' : realizes M (substituted_valuation M rho sigma) (store out)).
  { intros x t L.
    change (eval_runtime M rho (sigma x) =
      eval_runtime M (substituted_valuation M rho sigma) t).
    rewrite <- eval_runtime_instance.
    rewrite (Model x t L). reflexivity. }
  destruct (Den M w (substituted_valuation M rho sigma) V' R')
    as [RealS Goal].
  assert (C' : forces_context M w (substituted_valuation M rho sigma) d).
  { exact (proj1 (solution_context_forcing M w rho d sigma) C). }
  specialize (Goal C').
  apply (proj2 (solution_forcing_goal M B g w
    (environment_valuation M rho (solution_environment sigma e)) sigma)).
  apply (proj2 (bridge_forcing_goal M B g w _ _
    (bridge_environment_valuation_solution M B rho e sigma))).
  exact Goal.
Qed.

(** Каноническая нормальная подстановка корректного по области видимости
    нормализуемого хранилища сама является scoped-подстановкой: нормальная
    форма каждой переменной допустима на её уровне. *)
Lemma normal_substitution_scoped : forall s (S : store_normalizes s),
  scoped_store s -> scoped_instance (normal_substitution s S).
Proof.
  intros s S Sc x.
  destruct (scoped_store_normal_forms s Sc S x) as [u [N U]].
  pose proof (normal_deterministic s (LVar x) (normal_substitution s S x) u
    (normal_substitution_correct s S x) N) as E.
  rewrite E. exact U.
Qed.

(** ** Покрытие фактического ответа без постулируемой общезначимости

    Гипотезы имеют следующее содержание:

    - [RS.leaf_wf] — локальная корректность исходного Rule-листа;
    - [grule_free_context] и [grule_free_goal] — лист принадлежит обычному
      фрагменту, то есть траектория не входит в [GRule];
    - [RS.tree_reaches] и [RS.step ... (RAnswer out)] — [out] есть
      фактический ответ Rule-поиска на этом листе;
    - [lookup_extends (store s) (store out)] — исполнение только добавляет
      связи (единственное синтаксическое условие, не выводимое из денотации;
      в текущей базе такого инварианта для Rule-LTS нет);
    - [PS.executes] — исполнение чистого образа того же листа.

    Заключение: в этом чистом исполнении есть один ответ [pure_out], который
    представляет КАЖДУЮ scoped-модель хранилища Rule-ответа на исходной
    границе [next_id s]. В частности, все модели ответа покрыты одним
    чистым ответом, а не по отдельности.

    Все остальные предпосылки [open_answer_coverage] — [scoped_store],
    [store_normalizes], [scoped_instance] и [store_model] канонической
    подстановки на входном хранилище — выведены внутри доказательства из
    фактического ответа и [lookup_extends]. *)
Theorem rule_ordinary_answer_open_coverage : forall B (ctx : RF.context)
    (env : environment B) level (g : RF.goal B) s u out next tr,
  RS.leaf_wf ctx env level g s ->
  RB.grule_free_context ctx ->
  RB.grule_free_goal g ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  lookup_extends (store s) (store out) ->
  PS.executes (PS.Running (PS.Leaf (RuleSearchBridge.translate_context ctx) env level
    (RT.translate_goal g) s)) tr ->
  exists pure_out, in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho -> store_model rho (store out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s u out next tr W FC FG R S Ext Ex.
  pose proof (RB.translate_tree_leaf B ctx env level g s FC FG) as Ht.
  destruct (RB.translate_answer_step (RS.RLeaf ctx env level g s) u
    (PS.Leaf (RuleSearchBridge.translate_context ctx) env level (RT.translate_goal g) s)
    out next Ht R S) as [q [next' [Rq [Sq _]]]].
  assert (W' : PI.leaf_wf (RuleSearchBridge.translate_context ctx) env level
      (RT.translate_goal g) s).
  { exact (RuleSearchBridge.rule_leaf_wf_translate B ctx env level g s W). }
  assert (Str : PI.tree_structural (next_id s)
      (PS.Leaf (RuleSearchBridge.translate_context ctx) env level
        (RT.translate_goal g) s)).
  { exact (PI.leaf_structural_initial (RuleSearchBridge.translate_context ctx) env level
      (RT.translate_goal g) s W'). }
  destruct (PI.structural_answer_contract _ _ Str q out next' Rq Sq)
    as [SWf _].
  destruct SWf as [_ [Norm Scoped]].
  assert (Valid : open_solution_valid (RuleSearchBridge.translate_context ctx) env
      (RT.translate_goal g) (normal_substitution (store out) Norm)).
  { apply (leaf_denotation_open_solution_valid B (RuleSearchBridge.translate_context ctx)
      env (RT.translate_goal g) s out (normal_substitution (store out) Norm)).
    - intro M.
      exact (RB.rule_ordinary_answer_denotation M B ctx env level g s u out
        next W FC FG R S).
    - apply normal_substitution_is_model. }
  assert (ModelIn : store_model (normal_substitution (store out) Norm)
      (store s)).
  { eapply store_model_restrict; [exact Ext|].
    apply normal_substitution_is_model. }
  assert (ScopedSigma : scoped_instance
      (normal_substitution (store out) Norm)).
  { apply normal_substitution_scoped; exact Scoped. }
  exact (RuleReductionSyntacticAnswerCoverage.open_answer_coverage B
    (RuleSearchBridge.translate_context ctx) env level (RT.translate_goal g) s out Norm tr
    W' Scoped ScopedSigma ModelIn Valid Ex).
Qed.

(** Если чистое исполнение не предъявлено, оно строится по структурной
    корректности переведённого листа: покрытие существует для фактического
    ответа Rule-поиска. *)
Corollary rule_ordinary_answer_open_coverage_exists : forall B
    (ctx : RF.context) (env : environment B) level (g : RF.goal B)
    s u out next,
  RS.leaf_wf ctx env level g s ->
  RB.grule_free_context ctx ->
  RB.grule_free_goal g ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  lookup_extends (store s) (store out) ->
  exists tr, exists pure_out, in_stream (PS.Answer pure_out) tr /\
    (forall rho, scoped_instance rho -> store_model rho (store out) ->
       represents_below (next_id s) rho pure_out).
Proof.
  intros B ctx env level g s u out next W FC FG R S Ext.
  destruct (PureSearchFairness.structural_execution_exists
    (PS.Leaf (RuleSearchBridge.translate_context ctx) env level (RT.translate_goal g) s)
    (next_id s)
    (PI.leaf_structural_initial (RuleSearchBridge.translate_context ctx) env level
      (RT.translate_goal g) s
      (RuleSearchBridge.rule_leaf_wf_translate B ctx env level g s W))) as [tr Ex].
  exists tr. eapply rule_ordinary_answer_open_coverage; eauto.
Qed.

(** ** Отчёт об аксиомах

    Ни одно из утверждений не использует аксиом, функциональной
    экстенсиональности, равенства доказательств или [Eqdep]. *)
Print Assumptions solution_forcing_mutual.
Print Assumptions solution_context_forcing.
Print Assumptions substituted_valuation_admissible.
Print Assumptions leaf_denotation_realizes_input.
Print Assumptions leaf_denotation_open_solution_valid.
Print Assumptions normal_substitution_scoped.
Print Assumptions rule_ordinary_answer_open_coverage.
Print Assumptions rule_ordinary_answer_open_coverage_exists.
