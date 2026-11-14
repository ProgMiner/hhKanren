From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Kripke Streams Pure.PureFormulas Pure.PureSemantics
  Pure.PureSearch Substitution.SubstitutionNormal Unification.Unification
  Unification.UnificationSoundness.

(** * Корректность чистого поиска

    В [PureSearch] мы описали переходы, а в [PureSearchProgress] построили
    исполнение корректного листа. Теперь спросим, что означает появившийся
    ответ. Сначала свяжем его с конечным префиксом, затем интерпретируем
    выходное хранилище в модели Крипке и перенесём денотацию назад к запросу.
    Наконец, уточним результат для проекции на наблюдаемые переменные.
    Корректность не утверждает полноты, завершения поиска или существования ответа. *)


(** Появление ответа в потоке означает достижимость шага, выдавшего его;
    индукция по конечному свидетельству принадлежности не требует завершения
    всего исполнения. *)
Lemma executes_answer_reaches : forall trace out,
    in_stream (Answer out) trace -> forall tree,
    executes (Running tree) trace ->
    exists reached next, tree_reaches tree reached /\
      step reached (Answer out) next.
Proof.
  intros trace out In; induction In as [x rest|x head rest In IH];
    intros tree Ex.
  - inversion Ex; subst. exists tree, next. split; [constructor|assumption].
  - inversion Ex; subst. destruct next as [|tree'].
    + match goal with H : executes Stop _ |- _ => inversion H; subst end.
      inversion In.
    + match goal with H : executes (Running tree') rest |- _ =>
        destruct (IH tree' H) as [reached [next' [R S]]] end.
      exists reached, next'. split; [eapply Reaches_step; eauto|exact S].
Qed.


(** Сырое хранилище может содержать внутренние связи, не предназначенные для
    наблюдения. Проекция сопоставляет каждой выбранной переменной её нормальную
    форму. Остаточные переменные имеют общее пространство имён: в семантике
    они служат совместными экзистенциальными параметрами. *)
Definition projected_answer (s : substitution) (observed : list variable)
    (terms : list runtime_term) : Prop :=
  Forall2 (fun x t => normal s (LVar x) t) observed terms.


(** Вычислимая проекция по доказательству нормализуемости хранилища: к каждой
    наблюдаемой переменной применяется один и тот же нормализатор. Доказательство
    нормализуемости задаёт доступность, а не числовую границу поиска. *)
Definition project (s : substitution) (N : store_normalizes s)
    (observed : list variable) : list runtime_term :=
  map (fun x => NormalFormImplementation.normal_form s N (LVar x)) observed.

(** Реляционное описание не оставляет свободы выбора ответа: каждый его
    компонент равен вычисленной нормальной форме той же переменной. В одну
    сторону нужна единственность нормальной формы, в другую — корректность
    вычислителя. В частности, повторы наблюдаемых сохраняются в списке ответа. *)
Lemma projected_answer_project : forall s N observed terms,
    projected_answer s observed terms <-> terms = project s N observed.
Proof.
  intros s N observed terms; split.
  - intro P; induction P; simpl; [reflexivity|].
    unfold project in *; simpl in *; f_equal; auto.
    eapply normal_deterministic; [eassumption|].
    apply NormalFormImplementation.normal_form_correct.
  - intro E; subst terms; unfold project.
    induction observed; simpl; constructor; auto.
    apply NormalFormImplementation.normal_form_correct.
Qed.

(** Для нормализуемого хранилища любая конечная последовательность наблюдаемых
    переменных допускает проекцию: нормальные формы выбираются поэлементно. *)
Lemma projected_answer_exists : forall s,
    store_normalizes s -> forall observed, exists terms,
      projected_answer s observed terms.
Proof.
  intros s N observed; induction observed as [|x xs [ts IH]].
  - exists []; constructor.
  - exists (normal_substitution s N x :: ts); constructor; auto.
    apply normal_substitution_correct.
Qed.

(** Корректная область видимости хранилища сохраняется в каждой компоненте
    проекции благодаря сохранению уровней при нормализации. *)
Lemma projected_answer_scoped : forall s observed terms,
    scoped_store s -> projected_answer s observed terms ->
    Forall2 (fun x t => scoped_term (snd x) t) observed terms.
Proof.
  intros s observed terms S P; induction P; constructor; auto.
  eapply normal_preserves_scope; [eassumption|exact S|simpl; lia].
Qed.

Section RelationalSemantics.
  Context (M : kripke_model).

  (** ** От хранилища к оценкам

      Дальнейшие утверждения фиксируют произвольную модель [M]. Хранилище
      остаётся синтаксическим объектом; его связи накладывают уравнения на
      оценку, но не требуют, чтобы носитель модели состоял из термов. *)

  (** Оценка реализует хранилище, если каждое видимое связывание отождествляет
      значение своего ключа со значением его терма. Свободность или инъективность
      операции пары в модели не предполагаются. *)
  Definition realizes {B} (rho : valuation M B) (s : substitution) : Prop :=
    forall x t, lookup x s = Some t ->
      logical_value M rho x = eval_runtime M rho t.

  (** Разыменование сохраняет значение при реализации хранилища; индукция по
      разыменованию использует уравнение соответствующего связывания. *)
  Lemma walk_realizes : forall B (rho : valuation M B) s t u,
      walk s t u -> realizes rho s ->
      eval_runtime M rho t = eval_runtime M rho u.
  Proof.
    intros B rho s t u W; induction W; intros R; simpl; try reflexivity.
    change (logical_value M rho x = eval_runtime M rho u).
    rewrite (R x t H); auto.
  Qed.


  (** Все переменные заданной поддержки входят в список наблюдаемых; порядок
      и кратность в этом условии несущественны. *)
  Definition support_in (xs observed : list variable) : Prop :=
    forall x, In x xs -> In x observed.


  (** Поддержка хранилища содержит его ключи и переменные видимых значений;
      скрытые перекрытыми связываниями значения не учитываются. *)
  Definition store_logical_support (s : substitution) : list variable :=
    StoreImpl.keys s ++
    flat_map (fun x => match lookup x s with
                       | Some t => term_logical_support t
                       | None => []
                       end) (StoreImpl.keys s).


  (** Наблюдаемые покрывают поддержки значений лишь тех переменных окружения,
      которые действительно используются формулой. *)
  Definition environment_support_in {B} (env : environment B)
      (used : list B) observed :=
    forall b, In b used -> support_in (term_logical_support (env b)) observed.

  (** Для каждого замыкания наблюдаемы свободные логические переменные его
      программы и поддержки используемых компонентов лексического окружения. *)
  Definition context_support_in (d : context) observed :=
    Forall (fun c => support_in (clause_logical_support (closure_program c))
      observed /\ environment_support_in (closure_env c)
        (program_binder_support (closure_program c)) observed) d.

  (** Совпадение на наблюдаемой поддержке и всех эйгенпеременных даёт согласие
      на свободных переменных терма; доказательство структурной индукцией. *)
  Lemma term_support_agrees : forall B (t : term B) C
      (rho sigma : valuation M C) observed,
      support_in (term_logical_support t) observed ->
      (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      term_free_agrees M rho sigma t.
  Proof.
    intros B t; induction t; simpl; intros C rho sigma observed S L E;
      try exact I; try apply E.
    - apply L, S; simpl; auto.
    - split; [apply IHt1 with (observed := observed)|
              apply IHt2 with (observed := observed)]; auto;
        intros x X; apply S, in_or_app; auto.
  Qed.

  (** Аналогичный переход для целей и программ доказывается взаимной индукцией,
      сводящей атомарные случаи к согласию на поддержке термов. *)
  Lemma formula_support_agrees :
    (forall B (g : goal B) C (rho sigma : valuation M C) observed,
       support_in (goal_logical_support g) observed ->
       (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
       (forall x, eigen_value M rho x = eigen_value M sigma x) ->
       goal_free_agrees M rho sigma g) /\
    (forall B (d : clause B) C (rho sigma : valuation M C) observed,
       support_in (clause_logical_support d) observed ->
       (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
       (forall x, eigen_value M rho x = eigen_value M sigma x) ->
       program_free_agrees M rho sigma d).
  Proof.
    apply formula_mutual_ind; simpl; intros;
      unfold support_in in *;
      intuition eauto using term_support_agrees, in_or_app.
    all: try (eapply term_support_agrees; eauto).
    all: unfold support_in; intros; eauto using in_or_app.
  Qed.

  (** Нормализация сохраняет семантическое значение при реализации хранилища;
      индукция сочетает разыменование с рекурсией по компонентам пары. *)
  Lemma normal_realizes : forall B (rho : valuation M B) s t u,
      normal s t u -> realizes rho s ->
      eval_runtime M rho t = eval_runtime M rho u.
  Proof.
    intros B rho s t u N; induction N; intros R.
    - eapply walk_realizes; eauto.
    - eapply walk_realizes; eauto.
    - eapply walk_realizes; eauto.
    - rewrite (walk_realizes B rho s t (Con a b) H R); simpl.
      change (pair M (eval_runtime M rho a) (eval_runtime M rho b) =
        pair M (eval_runtime M rho a') (eval_runtime M rho b')).
      now rewrite IHN1, IHN2 by assumption.
  Qed.

  (** Если исходная оценка реализует хранилище, нормальная подстановка не
      меняет значения логических переменных: нормализация сохраняет значение. *)
  Lemma normalized_valuation_agrees : forall B (rho : valuation M B) s
      (N : store_normalizes s), realizes rho s -> forall x,
      logical_value M (substituted_valuation M rho (normal_substitution s N)) x =
      logical_value M rho x.
  Proof.
    intros B rho s N R x; simpl.
    symmetry. change (eval_runtime M rho (LVar x) =
      eval_runtime M rho (normal_substitution s N x)).
    eapply normal_realizes; [apply normal_substitution_correct|exact R].
  Qed.

  (** Нормальная подстановка строит реализующую оценку из любой исходной:
      её синтаксическая модель хранилища переносится через вычисление термов. *)
  Lemma normalized_realizes : forall B (rho : valuation M B) s
      (N : store_normalizes s),
      realizes (substituted_valuation M rho (normal_substitution s N)) s.
  Proof.
    intros B rho s N x t L.
    pose proof (normal_substitution_is_model s N x t L) as E.
    simpl. rewrite <- eval_runtime_instance, E; reflexivity.
  Qed.

  (** Нормальная подстановка сохраняет допустимость оценки в мире, поскольку
      значения runtime-термов допустимой оценки принадлежат его домену. *)
  Lemma normalized_admissible : forall B w (rho : valuation M B) s
      (N : store_normalizes s), valuation_in M w rho ->
      valuation_in M w (substituted_valuation M rho (normal_substitution s N)).
  Proof.
    intros B w rho s N V. destruct V as [L [E T]].
    repeat split; simpl; auto.
    intro x; apply eval_runtime_in_domain; repeat split; assumption.
  Qed.


  (** В любом мире нормализуемое хранилище имеет допустимую реализацию:
      нормальная подстановка применяется к базовой оценке из константы, которая
      принадлежит каждому домену; принцип выбора не нужен. *)
  Theorem normalizing_store_has_admissible_realization : forall B w s,
      store_normalizes s ->
      exists rho : valuation M B, valuation_in M w rho /\ realizes rho s.
  Proof.
    intros B w s N.
    set (base := {| logical_value := fun _ => constant M 0;
                    eigen_value := fun _ => constant M 0;
                    bound_value := fun _ : B => constant M 0 |}).
    exists (substituted_valuation M base (normal_substitution s N)).
    split; [apply normalized_admissible|apply normalized_realizes].
    repeat split; intros; apply constant_in_domain.
  Qed.


  (** Проекция истинна относительно оценки, когда одна допустимая оценка
      совместно интерпретирует все остаточные переменные и совпадает с ней
      на эйгенпеременных и заданных значениях наблюдаемых компонент. *)
  Definition projection_holds {B} w (rho : valuation M B) observed terms :=
    exists witness : valuation M B,
      valuation_in M w witness /\
      (forall z, eigen_value M rho z = eigen_value M witness z) /\
      Forall2 (fun x t => logical_value M rho x = eval_runtime M witness t)
        observed terms.

  (** Проекция полностью описывает ограничения хранилища на выбранные имена.
      Из свидетеля проекции строим реализацию нормальной подстановкой: она
      допустима и, по единственности нормальных форм, сохраняет заданные
      значения наблюдаемых. Обратно, сама реализация служит свидетелем,
      поскольку нормализация не меняет значений в реализующей оценке.
      Согласие на эйгенпеременных сохраняется в обоих направлениях. *)
  Theorem projection_represents_store : forall B w (rho : valuation M B)
      s (N : store_normalizes s) observed terms,
      projected_answer s observed terms ->
      (projection_holds w rho observed terms <->
       exists r : valuation M B, valuation_in M w r /\ realizes r s /\
         (forall z, eigen_value M rho z = eigen_value M r z) /\
         (forall x, In x observed ->
           logical_value M rho x = logical_value M r x)).
  Proof.
    intros B w rho s N observed terms P; split.
    - intros [witness [V [E Values]]].
      exists (substituted_valuation M witness (normal_substitution s N)).
      split; [now apply normalized_admissible|].
      split; [apply normalized_realizes|]. split; [exact E|].
      intros x In. revert terms P Values In.
      induction observed as [|y ys IH]; intros terms P Values In.
      + contradiction.
      + inversion P; subst. inversion Values; subst.
        destruct In as [Eq|In']; subst.
        * simpl. match goal with
          | V0 : logical_value M rho _ = eval_runtime M witness ?t,
            N0 : normal s (LVar _) ?t |- _ =>
              rewrite V0; f_equal;
              eapply normal_deterministic;
              [exact N0|apply normal_substitution_correct]
          end.
        * eapply IH; eauto.
    - intros [r [V [R [E A]]]]. exists r; split; [exact V|].
      split; [exact E|].
      induction P; constructor; auto.
      + rewrite A by (simpl; auto).
        change (eval_runtime M r (LVar x) = eval_runtime M r y).
        eapply normal_realizes; eauto.
      + apply IHP. intros; apply A; simpl; auto.
  Qed.


  (** Теперь перенесём синтаксическую корректность унификации в произвольную
      модель. Нормальная подстановка выхода служит синтаксической моделью,
      поэтому унификация сохраняет через неё старые связи и уравнивает работу.
      Если оценка уже реализует выход, подстановка не меняет значений термов;
      значит, те же уравнения верны в исходной оценке. Предполагается успешный
      вывод, а не завершимость поиска унификатора. *)
  Theorem unify_realizes : forall B (rho : valuation M B) work s out,
      unify work s (Some out) -> store_normalizes (store out) ->
      realizes rho (store out) ->
      realizes rho (store s) /\
      Forall (fun ab => eval_runtime M rho (fst ab) =
                        eval_runtime M rho (snd ab)) work.
  Proof.
    intros B rho work s out U N R.
    set (sigma := normal_substitution (store out) N).
    assert (SM : store_model sigma (store out)).
    { apply normal_substitution_is_model. }
    destruct (unify_model_sound work s out sigma U SM) as [Old Eq].
    assert (A : forall t, eval_runtime M rho (instance sigma t) =
                          eval_runtime M rho t).
    { intro t; rewrite eval_runtime_instance.
      apply eval_runtime_logical_agrees; [|reflexivity].
      intros x; apply normalized_valuation_agrees; exact R. }
    split.
    - intros x t L. specialize (Old x t L).
      pose proof (f_equal (eval_runtime M rho) Old) as E.
      rewrite A in E.
      change (logical_value M (substituted_valuation M rho sigma) x =
        eval_runtime M rho t) in E.
      unfold sigma in E.
      rewrite (normalized_valuation_agrees B rho (store out) N R x) in E.
      exact E.
    - eapply Forall_impl; [|exact Eq].
      intros [a b] H; simpl in *.
      pose proof (f_equal (eval_runtime M rho) H) as E.
      now repeat rewrite A in E.
  Qed.

  (** Успешная унификация экземпляров двух термов доказывает равенство и
      сохраняет реализацию входа при согласованном окружении; используется
      семантика инстанцирования. *)
  Lemma equality_answer_sound : forall B w (rho : valuation M B)
      (env : environment B) a b s out,
      environment_agrees M rho env ->
      unify [(instantiate env a, instantiate env b)] s (Some out) ->
      store_normalizes (store out) -> realizes rho (store out) ->
      realizes rho (store s) /\ forces_goal M w rho (GEq a b).
  Proof.
    intros B w rho env a b s out E U N R.
    destruct (unify_realizes B rho _ _ _ U N R) as [Old Eq].
    inversion Eq as [|ab rest Head Tail]; subst; simpl in Head.
    split; [exact Old|]. simpl.
    now rewrite (instantiate_semantics M B a env rho E),
      (instantiate_semantics M B b env rho E).
  Qed.

  (** Унификация головы истинного факта с целью переносит предикат на цель и
      сохраняет реализацию входного хранилища. *)
  Lemma backchain_fact_answer_sound : forall B w (rho : valuation M B)
      (env : environment B) p head target s out,
      environment_agrees M rho env ->
      unify [(instantiate env head, target)] s (Some out) ->
      store_normalizes (store out) -> realizes rho (store out) ->
      forces_program M w rho (DAtom p head) ->
      realizes rho (store s) /\ predicate M p (eval_runtime M rho target) w.
  Proof.
    intros B w rho env p head target s out E U N R Fact.
    destruct (unify_realizes B rho _ _ _ U N R) as [Old Eq].
    inversion Eq as [|ab rest Head Tail]; subst; simpl in Head.
    split; [exact Old|]. simpl in Fact.
    rewrite (instantiate_semantics M B head env rho E) in Fact.
    now rewrite <- Head.
  Qed.

  (** Оценка замыкания сохраняет свободные компоненты и вычисляет связанные
      переменные по сохранённому лексическому окружению. *)
  Definition closure_valuation (rho : valuation M Empty_set) (c : closure)
      : valuation M (closure_binders c) :=
    {| logical_value := logical_value M rho;
       eigen_value := eigen_value M rho;
       bound_value := fun x => eval_runtime M rho (closure_env c x) |}.

  (** Замыкание выполнено в мире, когда выполнена его программа при оценке,
      восстановленной из его окружения. *)
  Definition forces_closure w (rho : valuation M Empty_set) (c : closure) :=
    forces_program M w (closure_valuation rho c) (closure_program c).

  (** Контекст выполнен, если выполнено каждое его замыкание. *)
  Definition forces_context w (rho : valuation M Empty_set) (d : context) :=
    Forall (forces_closure w rho) d.

  (** Лексическое окружение дополняет оценку значениями связанных переменных,
      полученными вычислением соответствующих runtime-термов. *)
  Definition environment_valuation {B} (rho : valuation M Empty_set)
      (env : environment B) : valuation M B :=
    {| logical_value := logical_value M rho;
       eigen_value := eigen_value M rho;
       bound_value := fun x => eval_runtime M rho (env x) |}.

  (** ** Денотации узлов поиска

      Денотация листа читается в обратном направлении: всякая допустимая
      реализация выхода реализует и вход; если при ней истинен контекст, то
      истинна и цель. Квантификация по мирам и оценкам понадобится при переходе
      под импликацию и универсальный квантор. *)
  Definition leaf_denotation {B} d (env : environment B) (g : goal B)
      s out : Prop :=
    forall w (rho : valuation M Empty_set), valuation_in M w rho ->
      realizes rho (store out) ->
      realizes rho (store s) /\
      (forces_context w rho d ->
       forces_goal M w (environment_valuation rho env) g).

  (** Денотация обратной цепочки дополнительно предполагает истинность
      выбранной программной формулы и заключает истинность целевого атома. *)
  Definition backchain_denotation {B} d (env : environment B)
      (clause : clause B) p target s out : Prop :=
    forall w (rho : valuation M Empty_set), valuation_in M w rho ->
      realizes rho (store out) ->
      realizes rho (store s) /\
      (forces_context w rho d ->
       forces_program M w (environment_valuation rho env) clause ->
       predicate M p (eval_runtime M rho target) w).

  (** Денотация выбора требует истинности исходного и оставшегося контекстов;
      при реализации выхода она обеспечивает вход и целевой предикат. *)
  Definition select_denotation d remaining p target s out : Prop :=
    forall w (rho : valuation M Empty_set), valuation_in M w rho ->
      realizes rho (store out) ->
      realizes rho (store s) /\
      (forces_context w rho d -> forces_context w rho remaining ->
       predicate M p (eval_runtime M rho target) w).

  (** Продолжение интерпретируется как лист с сохранёнными контекстом,
      окружением и целью, начиная с переданного состояния. *)
  Definition continuation_denotation (k : continuation) s out : Prop :=
    leaf_denotation (cont_context k) (cont_env k) (cont_goal k) s out.


  (** Денотация дерева комбинирует локальные денотации: сумма означает выбор
      ветви, произведение — существование общего промежуточного состояния.
      Это интерпретация конструкторов дерева, а не определение исполнения. *)
  Fixpoint tree_denotation (tree : search_tree) (out : state) : Prop :=
    match tree with
    | Leaf d env _ g s => leaf_denotation d env g s out
    | Select d remaining _ p target s =>
        select_denotation d remaining p target s out
    | Backchain d env _ clause p target s =>
        backchain_denotation d env clause p target s out
    | Sum lhs rhs => tree_denotation lhs out \/ tree_denotation rhs out
    | Product lhs k => exists mid, tree_denotation lhs mid /\
        continuation_denotation k mid out
    end.

  (** Возобновлённое продолжение и само продолжение имеют одинаковую
      денотацию непосредственно по определению. *)
  Lemma resume_denotation : forall k s out,
      tree_denotation (resume k s) out <-> continuation_denotation k s out.
  Proof. reflexivity. Qed.

  (** Построенная по окружению оценка согласована с ним: runtime-вычисление
      не зависит от добавленных связанных значений. *)
  Lemma environment_valuation_agrees : forall B rho (env : environment B),
      environment_agrees M (environment_valuation rho env) env.
  Proof.
    intros B rho env x; simpl; symmetry.
    apply eval_runtime_logical_agrees; reflexivity.
  Qed.

  (** Добавление связанных значений из окружения не меняет реализации
      хранилища, так как значения логических и эйгенпеременных не меняются. *)
  Lemma realizes_environment_valuation : forall B rho (env : environment B) s,
      realizes (environment_valuation rho env) s <-> realizes rho s.
  Proof.
    intros B rho env s; split; intros R x t L;
      specialize (R x t L); simpl in *;
      rewrite (eval_runtime_logical_agrees M _ _
        (environment_valuation rho env) rho t
        (fun _ => eq_refl) (fun _ => eq_refl)) in *; exact R.
  Qed.

  (** Истинная цель выдаёт неизменённое состояние: её семантика тривиальна. *)
  Lemma true_answer_denotation : forall B d (env : environment B) s,
      leaf_denotation d env GTrue s s.
  Proof. intros B d env s w rho V R; split; [exact R|intros; exact I]. Qed.

  (** Успешный шаг равенства денотационно корректен при нормализуемости выхода;
      применяются корректность унификации и согласованность окружения. *)
  Lemma equality_step_denotation : forall B d (env : environment B) a b s out,
      unify [(instantiate env a, instantiate env b)] s (Some out) ->
      store_normalizes (store out) ->
      leaf_denotation d env (GEq a b) s out.
  Proof.
    intros B d env a b s out U N w rho V R.
    pose proof (proj2 (realizes_environment_valuation B rho env (store out)) R)
      as RE.
    destruct (equality_answer_sound B w (environment_valuation rho env)
      env a b s out (environment_valuation_agrees B rho env) U N RE)
      as [Old Eq].
    split; [apply (proj1 (realizes_environment_valuation B rho env _));
      exact Old|auto].
  Qed.

  (** Успешное сопоставление с фактом корректно как шаг обратной цепочки;
      равенство аргументов получается из корректности унификации. *)
  Lemma backchain_fact_step_denotation :
    forall B d (env : environment B) p head target s out,
      unify [(instantiate env head, target)] s (Some out) ->
      store_normalizes (store out) ->
      backchain_denotation d env (DAtom p head) p target s out.
  Proof.
    intros B d env p head target s out U N w rho V R.
    pose proof (proj2 (realizes_environment_valuation B rho env (store out)) R)
      as RE.
    destruct (unify_realizes Empty_set rho _ _ _ U N R) as [Old Eq].
    inversion Eq as [|ab rest Head Tail]; subst; simpl in Head.
    split; [exact Old|]. intros C Fact; simpl in Fact.
    rewrite (instantiate_semantics M B head env
      (environment_valuation rho env) (environment_valuation_agrees B rho env))
      in Fact.
    rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation rho env)
      rho (instantiate env head) (fun _ => eq_refl) (fun _ => eq_refl)) in Fact.
    now rewrite <- Head.
  Qed.

  (** После унификации головы и корректного решения тела истинная импликация
      даёт целевой атом; импликация применяется в текущем мире. *)
  Lemma backchain_implies_step_denotation :
    forall B d (env : environment B) body p head target s mid out,
      unify [(instantiate env head, target)] s (Some mid) ->
      store_normalizes (store mid) ->
      leaf_denotation d env body mid out ->
      backchain_denotation d env (DImplies body p head) p target s out.
  Proof.
    intros B d env body p head target s mid out U N L w rho V R.
    destruct (L w rho V R) as [RM Body].
    destruct (unify_realizes Empty_set rho _ _ _ U N RM) as [Old Eq].
    inversion Eq as [|ab rest Head Tail]; subst; simpl in Head.
    split; [exact Old|]. intros C Clause; simpl in Clause.
    specialize (Clause w (future_refl M w) (Body C)).
    rewrite (instantiate_semantics M B head env
      (environment_valuation rho env) (environment_valuation_agrees B rho env))
      in Clause.
    rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation rho env)
      rho (instantiate env head) (fun _ => eq_refl) (fun _ => eq_refl)) in Clause.
    now rewrite <- Head.
  Qed.

  (** Ответ левой ветви является ответом суммы по определению дизъюнкции. *)
  Lemma sum_denotation_left : forall lhs rhs out,
      tree_denotation lhs out -> tree_denotation (Sum lhs rhs) out.
  Proof. simpl; auto. Qed.

  (** Ответ правой ветви является ответом суммы по определению дизъюнкции. *)
  Lemma sum_denotation_right : forall lhs rhs out,
      tree_denotation rhs out -> tree_denotation (Sum lhs rhs) out.
  Proof. simpl; auto. Qed.

  (** Перестановка ветвей суммы сохраняет денотацию коммутативностью «или». *)
  Lemma sum_denotation_rotate : forall lhs rhs out,
      tree_denotation (Sum rhs lhs) out -> tree_denotation (Sum lhs rhs) out.
  Proof. simpl; tauto. Qed.

  (** Ответ первого множителя и ответ продолжения после него составляют ответ
      произведения с тем же промежуточным состоянием. *)
  Lemma product_denotation_resume : forall lhs k mid out,
      tree_denotation lhs mid -> tree_denotation (resume k mid) out ->
      tree_denotation (Product lhs k) out.
  Proof. simpl; intros; exists mid; auto. Qed.

  (** Обратное включение денотаций первого множителя поднимается на всё
      произведение, не меняя промежуточного состояния и продолжения. *)
  Lemma product_denotation_map : forall lhs lhs' k out,
      (forall mid, tree_denotation lhs' mid -> tree_denotation lhs mid) ->
      tree_denotation (Product lhs' k) out ->
      tree_denotation (Product lhs k) out.
  Proof. simpl; intros lhs lhs' k out H [mid [L K]]; exists mid; auto. Qed.


  (** ** Структурная денотация и шаги

      Обычной денотации недостаточно для индукции по исполнению произведения:
      её промежуточный свидетель не обязан быть достижимым ответом. Поэтому
      усилим её, потребовав корректности промежуточного состояния и продолжения
      на его границе. Эти свидетельства затем можно забыть, но при обратном
      переносе денотации они позволяют применить индукционное предположение. *)
  Fixpoint structural_denotation (tree : search_tree) (out : state) : Prop :=
    match tree with
    | Leaf d env _ g s => leaf_denotation d env g s out
    | Select d remaining _ p target s =>
        select_denotation d remaining p target s out
    | Backchain d env _ clause p target s =>
        backchain_denotation d env clause p target s out
    | Sum lhs rhs => structural_denotation lhs out \/ structural_denotation rhs out
    | Product lhs k => exists mid, state_wf mid /\
        continuation_wf (next_id mid) k /\ structural_denotation lhs mid /\
        continuation_denotation k mid out
    end.

  (** Забывание структурных условий даёт обычную денотацию; индукция по дереву
      отбрасывает дополнительные свидетельства в произведении. *)
  Lemma structural_denotation_forget : forall t out,
      structural_denotation t out -> tree_denotation t out.
  Proof.
    induction t; simpl; intros out H; try exact H.
    - destruct H; [left; apply IHt1|right; apply IHt2]; assumption.
    - destruct H as [mid [_ [_ [L K]]]]. exists mid; split; auto.
  Qed.

  (** Ответ левого множителя с последующим ответом возобновлённого продолжения
      образует структурную денотацию произведения. Корректность промежуточного
      состояния и границы следует из структурного сохранения шага. *)
  Lemma structural_product_answer_resume : forall lhs k bound mid next out,
      tree_structural bound (Product lhs k) ->
      step lhs (Answer mid) next -> structural_denotation lhs mid ->
      structural_denotation (resume k mid) out ->
      structural_denotation (Product lhs k) out.
  Proof.
    intros lhs k bound mid next out [inner [B [T K]]] S L R.
    destruct (structural_step lhs (Answer mid) next inner T S)
      as [_ [W I]].
    simpl in R |- *. exists mid. split; [exact W|]. split.
    - eapply continuation_wf_mono; eauto.
    - split; assumption.
  Qed.

  (** Структурную денотацию множителя можно заменить обратным включением,
      применимым к корректным промежуточным состояниям и продолжению. *)
  Lemma structural_product_map : forall lhs lhs' k out,
      (forall mid, state_wf mid -> continuation_wf (next_id mid) k ->
        structural_denotation lhs' mid -> structural_denotation lhs mid) ->
      structural_denotation (Product lhs' k) out ->
      structural_denotation (Product lhs k) out.
  Proof.
    simpl; intros lhs lhs' k out H [mid [W [K [L R]]]].
    exists mid. split; [exact W|]. split; [exact K|]. split; auto.
  Qed.

  (** Семантика шага состоит из двух независимых обязательств. Если поиск
      продолжается, денотация корректного будущего ответа переносится назад;
      если метка содержит ответ, его денотация устанавливается непосредственно.
      Для остановки и метки [Tick] соответствующие обязательства тривиальны. *)
  Definition structural_semantic_step (t : search_tree) (l : label)
      (next : configuration) : Prop :=
    (match next with
     | Stop => True
     | Running u => forall out, state_wf out ->
         structural_denotation u out -> structural_denotation t out
     end) /\
    (match l with Tick => True
     | Answer out => structural_denotation t out end).

  (** Семантическая корректность шагов левого множителя поднимается на
      структурно корректное произведение; разбор шага использует корректность
      промежуточного ответа и отображение денотации множителя. *)
  Lemma structural_semantic_product_step : forall lhs k bound l next,
      tree_structural bound (Product lhs k) ->
      (forall a result, step lhs a result ->
        structural_semantic_step lhs a result) ->
      step (Product lhs k) l next ->
      structural_semantic_step (Product lhs k) l next.
  Proof.
    intros lhs k bound l next T IH S; inversion S; subst;
      unfold structural_semantic_step in *; simpl; split; try exact I.
    - intros out W R. eapply structural_product_answer_resume; eauto.
      match goal with H : step lhs (Answer s) Stop |- _ =>
        exact (proj2 (IH (Answer s) Stop H)) end.
    - intros out W R. eapply structural_product_map; [|exact R].
      intros mid MW K L.
      match goal with H : step lhs Tick (Running left') |- _ =>
        exact (proj1 (IH Tick (Running left') H) mid MW L) end.
    - intros out W [R|R].
      + eapply structural_product_answer_resume; eauto.
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj2 (IH (Answer s) (Running left') H)) end.
      + eapply structural_product_map; [|exact R].
        intros mid MW K L.
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj1 (IH (Answer s) (Running left') H) mid MW L) end.
  Qed.

  (** Семантическая корректность шага левой ветви переносится на сумму,
      включая перестановку ветвей при продолжении поиска. *)
  Lemma structural_semantic_sum_step : forall lhs rhs l next,
      (forall a result, step lhs a result ->
        structural_semantic_step lhs a result) ->
      step (Sum lhs rhs) l next ->
      structural_semantic_step (Sum lhs rhs) l next.
  Proof.
    intros lhs rhs l next IH S; inversion S; subst;
      unfold structural_semantic_step in *.
    - match goal with H : step lhs l Stop |- _ =>
        destruct (IH l Stop H) as [_ A] end.
      simpl in *; split; [intros; auto|].
      destruct l; simpl in *; auto.
    - match goal with H : step lhs l (Running left') |- _ =>
        destruct (IH l (Running left') H) as [P A] end.
      simpl in *; split.
      + intros out W [R|L]; [right; exact R|left; now apply P].
      + destruct l; simpl in *; auto.
  Qed.

  (** Структурная денотация последовательного решения двух целей влечёт
      денотацию их конъюнкции: реализация передаётся через общий промежуток. *)
  Lemma structural_conjunction_step_denotation :
    forall B d (env : environment B) level a b s out,
      structural_denotation
        (Product (Leaf d env level a s)
          {| cont_context := d; cont_binders := B; cont_env := env;
             cont_level := level; cont_goal := b |}) out ->
      leaf_denotation d env (GAnd a b) s out.
  Proof.
    intros B d env level a b s out [mid [_ [_ [Left Right]]]] w rho V R.
    destruct (Right w rho V R) as [RM HB].
    destruct (Left w rho V RM) as [RS HA].
    split; [exact RS|]. intro C; simpl; split; auto.
  Qed.

  (** То же для обычной денотации: обе цели истинны при одном контексте,
      а реализация входа восстанавливается через промежуточное состояние. *)
  Lemma conjunction_step_denotation :
    forall B d (env : environment B) level a b s out,
      tree_denotation
        (Product (Leaf d env level a s)
          {| cont_context := d; cont_binders := B; cont_env := env;
             cont_level := level; cont_goal := b |}) out ->
      leaf_denotation d env (GAnd a b) s out.
  Proof.
    intros B d env level a b s out [mid [Left Right]] w rho V R.
    destruct (Right w rho V R) as [RM HB].
    destruct (Left w rho V RM) as [RS HA].
    split; [exact RS|]. intro C; simpl; split; auto.
  Qed.

  (** Денотация любой ветви суммы даёт истинность соответствующей дизъюнкты
      и сохраняет реализацию входного состояния. *)
  Lemma disjunction_step_denotation :
    forall B d (env : environment B) level a b s out,
      tree_denotation (Sum (Leaf d env level a s) (Leaf d env level b s)) out ->
      leaf_denotation d env (GOr a b) s out.
  Proof.
    intros B d env level a b s out [Left|Right] w rho V R;
      [destruct (Left w rho V R) as [RS H]|
       destruct (Right w rho V R) as [RS H]];
      split; [exact RS|intros C; simpl; auto|exact RS|intros C; simpl; auto].
  Qed.

  (** Неусиленная семантика шага переносит будущие денотации назад и отдельно
      удостоверяет непосредственный ответ, без структурных ограничений. *)
  Definition semantic_step (t : search_tree) (l : label)
      (next : configuration) : Prop :=
    (match next with
     | Stop => True
     | Running u => forall out, tree_denotation u out -> tree_denotation t out
     end) /\
    (match l with Tick => True | Answer out => tree_denotation t out end).

  (** Непосредственный ответ истинной цели семантически корректен по её
      денотации. *)
  Lemma semantic_true_transition : forall B d (env : environment B) level s,
      semantic_step (Leaf d env level GTrue s) (Answer s) Stop.
  Proof. intros; simpl; split; [exact I|apply true_answer_denotation]. Qed.

  (** Успешный переход равенства семантически корректен, если результат
      унификации нормализуем; используется денотация шага равенства. *)
  Lemma semantic_equality_transition :
    forall B d (env : environment B) level a b s out,
      unify [(instantiate env a, instantiate env b)] s (Some out) ->
      store_normalizes (store out) ->
      semantic_step (Leaf d env level (GEq a b) s) (Answer out) Stop.
  Proof.
    intros; simpl; split; [exact I|]. eapply equality_step_denotation; eauto.
  Qed.

  (** Успешный переход по факту корректен при нормализуемом результате
      унификации, непосредственно по денотации обратной цепочки. *)
  Lemma semantic_backchain_fact_transition :
    forall B d (env : environment B) level p head target s out,
      unify [(instantiate env head, target)] s (Some out) ->
      store_normalizes (store out) ->
      semantic_step (Backchain d env level (DAtom p head) p target s)
        (Answer out) Stop.
  Proof.
    intros; simpl; split; [exact I|].
    eapply backchain_fact_step_denotation; eauto.
  Qed.

  (** Обычная семантическая корректность шага распространяется с левой ветви
      на сумму; случаи остановки и перестановки разбираются по правилу шага. *)
  Lemma semantic_sum_step : forall lhs rhs l next,
      (forall a result, step lhs a result -> semantic_step lhs a result) ->
      step (Sum lhs rhs) l next -> semantic_step (Sum lhs rhs) l next.
  Proof.
    intros lhs rhs l next IH S; inversion S; subst; unfold semantic_step in *.
    - match goal with H : step lhs l Stop |- _ =>
        destruct (IH l Stop H) as [_ A] end.
      simpl in *; split; [intros; auto|].
      destruct l; simpl in *; auto.
    - match goal with H : step lhs l (Running left') |- _ =>
        destruct (IH l (Running left') H) as [P A] end.
      simpl in *; split.
      + intros out [R|L]; [right; exact R|left; now apply P].
      + destruct l; simpl in *; auto.
  Qed.

  (** Обычная корректность шага левого множителя поднимается на произведение:
      ответ запускает продолжение, а продолжение поиска отображается назад. *)
  Lemma semantic_product_step : forall lhs k l next,
      (forall a result, step lhs a result -> semantic_step lhs a result) ->
      step (Product lhs k) l next -> semantic_step (Product lhs k) l next.
  Proof.
    intros lhs k l next IH S; inversion S; subst; unfold semantic_step in *;
      simpl; split; try exact I.
    - intros out R. eapply product_denotation_resume; [|exact R].
      match goal with H : step lhs (Answer s) Stop |- _ =>
        exact (proj2 (IH (Answer s) Stop H)) end.
    - intros out R. eapply product_denotation_map; [|exact R].
      match goal with H : step lhs Tick (Running left') |- _ =>
        exact (proj1 (IH Tick (Running left') H)) end.
    - intros out [R|R].
      + eapply product_denotation_resume; [|exact R].
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj2 (IH (Answer s) (Running left') H)) end.
      + eapply product_denotation_map; [|exact R].
        match goal with H : step lhs (Answer s) (Running left') |- _ =>
          exact (proj1 (IH (Answer s) (Running left') H)) end.
  Qed.

  (** Оценка замыкания согласуется с сохранённым окружением, поскольку
      добавление связанных значений не влияет на runtime-термы. *)
  Lemma closure_valuation_agrees : forall rho c,
      environment_agrees M (closure_valuation rho c) (closure_env c).
  Proof.
    intros rho c x; simpl.
    symmetry; apply eval_runtime_logical_agrees; reflexivity.
  Qed.

  (** Истинность контекста сохраняется в будущем мире Крипке; индукция по
      списку применяет монотонность истинности каждой программной формулы. *)
  Lemma forces_context_future : forall w v rho d,
      future M w v -> forces_context w rho d -> forces_context v rho d.
  Proof.
    intros w v rho d F H; induction H; constructor; auto.
    eapply (proj2 (forcing_persistence M)); eauto.
  Qed.

  (** ** Свежий параметр и универсальная цель

      Для интерпретации универсальной цели нужно придать свежему параметру
      произвольное значение будущего домена. Простое обновление меняет только
      эйгенкомпоненту оценки; ниже мы уточним, когда оно сохраняет хранилище
      и почему в общем случае приходится дополнительно нормализовать оценку. *)
  Definition update_eigen {B} (rho : valuation M B) z a : valuation M B :=
    {| logical_value := logical_value M rho;
       eigen_value := fun x => if variable_eq_dec x z then a
                               else eigen_value M rho x;
       bound_value := bound_value M rho |}.

  (** Обновлённая эйгенпеременная действительно получает выбранное значение;
      следует из разрешимости равенства переменных. *)
  Lemma update_eigen_at : forall B (rho : valuation M B) z a,
      eigen_value M (update_eigen rho z a) z = a.
  Proof.
    intros; simpl; destruct (variable_eq_dec z z); congruence.
  Qed.

  (** В будущем мире обновлённая оценка допустима, если новое значение
      принадлежит его домену; остальные значения сохраняются монотонностью. *)
  Lemma update_eigen_admissible : forall B w v (rho : valuation M B) z a,
      future M w v -> valuation_in M w rho -> domain M v a ->
      valuation_in M v (update_eigen rho z a).
  Proof.
    intros B w v rho z a F V D.
    destruct (valuation_in_future M B w v rho F V) as [L [E T]].
    repeat split; simpl; auto.
    intro x; destruct (variable_eq_dec x z); auto.
  Qed.


  (** Обновление эйгенпеременной уровня выше k не меняет значение терма,
      ограниченного уровнем k; индукция исключает её вхождение. *)
  Lemma scoped_eigen_update : forall B (rho : valuation M B) t k z a,
      scoped_term k t -> k < snd z ->
      eval_runtime M (update_eigen rho z a) t = eval_runtime M rho t.
  Proof.
    intros B rho t; induction t as [x|x|x|c|p IH q IH'];
      intros k z a S K; simpl in *; try reflexivity.
    - change ((if variable_eq_dec x z then a else eigen_value M rho x) =
        eigen_value M rho x).
      destruct (variable_eq_dec x z); [subst; simpl in S; lia|reflexivity].
    - destruct S.
      change (pair M (eval_runtime M (update_eigen rho z a) p)
        (eval_runtime M (update_eigen rho z a) q) =
        pair M (eval_runtime M rho p) (eval_runtime M rho q)).
      now rewrite (IH k z a), (IH' k z a).
  Qed.


  (** Поднятая оценка сначала меняет значение эйгенпеременной, затем вычисляет
      все логические переменные через нормальные формы хранилища. Второй шаг
      восстанавливает реализацию связей, которую первое обновление могло
      нарушить. Значения локальных ключей высокого уровня при этом не обязаны
      сохраняться; ниже доказывается сохранение только достаточно низких имён. *)
  Definition lifted_valuation {B} (rho : valuation M B) s
      (N : store_normalizes s) z a : valuation M B :=
    substituted_valuation M (update_eigen rho z a) (normal_substitution s N).

  (** Поднятая оценка реализует нормализуемое хранилище даже при изменении
      эйгенпеременной: нормальная подстановка является моделью хранилища. *)
  Lemma lifted_valuation_realizes : forall B (rho : valuation M B) s
      (N : store_normalizes s) z a,
      realizes (lifted_valuation rho s N z a) s.
  Proof.
    intros B rho s N z a x t L.
    pose proof (normal_substitution_is_model s N x t L) as E.
    unfold lifted_valuation; simpl.
    rewrite <- eval_runtime_instance, E; reflexivity.
  Qed.

  (** Поднятая оценка допустима в будущем мире, если исходная допустима,
      а новое значение эйгенпеременной принадлежит будущему домену. *)
  Lemma lifted_valuation_in : forall B w v (rho : valuation M B) s
      (N : store_normalizes s) z a,
      future M w v -> valuation_in M w rho -> domain M v a ->
      valuation_in M v (lifted_valuation rho s N z a).
  Proof.
    intros B w v rho s N z a F V D.
    pose proof (update_eigen_admissible B w v rho z a F V D) as U.
    destruct U as [L [E T]].
    repeat split; simpl; auto.
    intro x; apply eval_runtime_in_domain; repeat split; assumption.
  Qed.

  (** При реализации и корректной области видимости хранилища поднятие сохраняет
      значение логической переменной уровня не выше k, если эйгенпеременная
      строго выше k: её нормальная форма не может содержать этот параметр. *)
  Lemma lifted_valuation_low : forall B (rho : valuation M B) s
      (N : store_normalizes s) k z a,
      realizes rho s -> scoped_store s -> k < snd z ->
      forall x, snd x <= k ->
      logical_value M (lifted_valuation rho s N z a) x =
      logical_value M rho x.
  Proof.
    intros B rho s N k z a R S K x X.
    unfold lifted_valuation; simpl.
    rewrite (scoped_eigen_update B rho (normal_substitution s N x) k z a).
    - symmetry; change (eval_runtime M rho (LVar x) =
        eval_runtime M rho (normal_substitution s N x)).
      eapply normal_realizes; [apply normal_substitution_correct|exact R].
    - eapply normal_preserves_scope; [apply normal_substitution_correct|exact S|].
      simpl; exact X.
    - exact K.
  Qed.

  (** При тех же условиях поднятие сохраняет значение любого runtime-терма
      уровня видимости k: для [LVar] сохраняются низкие значения, равенство
      [EVar] обновляемой переменной противоречит границе уровней, а для [Con]
      используются оба индукционных предположения. *)
  Lemma lifted_runtime_low : forall B (rho : valuation M B) s
      (N : store_normalizes s) k z a t,
      realizes rho s -> scoped_store s -> k < snd z -> scoped_term k t ->
      eval_runtime M (lifted_valuation rho s N z a) t = eval_runtime M rho t.
  Proof.
    intros B rho s N k z a t; induction t as [x|x|x|c|p IH q IH'];
      intros R S K T; simpl in *; try reflexivity.
    - eapply lifted_valuation_low; eauto.
    - change ((if variable_eq_dec x z then a else eigen_value M rho x) =
        eigen_value M rho x).
      destruct (variable_eq_dec x z); [subst; lia|reflexivity].
    - destruct T.
      change (pair M (eval_runtime M (lifted_valuation rho s N z a) p)
        (eval_runtime M (lifted_valuation rho s N z a) q) =
        pair M (eval_runtime M rho p) (eval_runtime M rho q)).
      now rewrite IH, IH' by assumption.
  Qed.

  (** Корректное окружение уровня видимости k остаётся согласованным после поднятия:
      значения его термов не меняются, как и связанные компоненты оценки. *)
  Lemma lifted_environment_agrees : forall B (rho : valuation M B)
      (env : environment B) s (N : store_normalizes s) n k z a,
      realizes rho s -> scoped_store s -> k < snd z ->
      environment_wf n k env -> environment_agrees M rho env ->
      environment_agrees M (lifted_valuation rho s N z a) env.
  Proof.
    intros B rho env s N n k z a R S K W E x.
    simpl; rewrite (lifted_runtime_low B rho s N k z a (env x));
      auto; exact (proj2 (W x)).
  Qed.

  (** Корректный терм уровня видимости k имеет одинаковые свободные компоненты
      до и после поднятия: случай [LVar] использует сохранение низких значений,
      случай [EVar] исключает равенство по уровням, а [Con] разбирает части. *)
  Lemma lifted_term_agrees : forall B C (t : term B) (rho : valuation M C)
      s (N : store_normalizes s) n k z a,
      realizes rho s -> scoped_store s -> k < snd z ->
      formula_term_wf n k t ->
      term_free_agrees M rho (lifted_valuation rho s N z a) t.
  Proof.
    intros B C t; induction t as [x|x|x|c|p IH q IH'];
      intros rho s N n k z a R S K T; simpl in *; try exact I.
    - symmetry; eapply lifted_valuation_low; eauto; tauto.
    - destruct T as [_ T].
      destruct (variable_eq_dec x z); [subst; lia|reflexivity].
    - destruct T; split; eauto.
  Qed.

  (** Взаимная индукция распространяет согласие при поднятии на корректные
      цели и программные формулы, пользуясь предыдущим фактом для термов. *)
  Lemma lifted_formula_agrees :
    (forall B (g : goal B) C (rho : valuation M C) s
       (N : store_normalizes s) n k z a,
       realizes rho s -> scoped_store s -> k < snd z -> goal_wf n k g ->
       goal_free_agrees M rho (lifted_valuation rho s N z a) g) /\
    (forall B (d : clause B) C (rho : valuation M C) s
       (N : store_normalizes s) n k z a,
       realizes rho s -> scoped_store s -> k < snd z -> program_wf n k d ->
       program_free_agrees M rho (lifted_valuation rho s N z a) d).
  Proof.
    apply formula_mutual_ind; simpl; intros;
      intuition eauto using lifted_term_agrees.
  Qed.

  (** Согласие на свободных переменных терма зависит только от логических и
      значений эйгенпеременных сравниваемых оценок. *)
  Lemma term_free_agrees_components : forall B C (t : term B)
      (rho sigma rho' sigma' : valuation M C),
      (forall x, logical_value M rho x = logical_value M rho' x) ->
      (forall x, eigen_value M rho x = eigen_value M rho' x) ->
      (forall x, logical_value M sigma x = logical_value M sigma' x) ->
      (forall x, eigen_value M sigma x = eigen_value M sigma' x) ->
      term_free_agrees M rho sigma t -> term_free_agrees M rho' sigma' t.
  Proof.
    intros B C t; induction t; simpl; intros; try tauto; try congruence.
    destruct H3; split; eauto.
  Qed.

  (** Аналогичная независимость от связанных компонент для целей и программ
      получается взаимной индукцией по формулам. *)
  Lemma formula_free_agrees_components :
    (forall B (g : goal B) C (rho sigma rho' sigma' : valuation M C),
       (forall x, logical_value M rho x = logical_value M rho' x) ->
       (forall x, eigen_value M rho x = eigen_value M rho' x) ->
       (forall x, logical_value M sigma x = logical_value M sigma' x) ->
       (forall x, eigen_value M sigma x = eigen_value M sigma' x) ->
       goal_free_agrees M rho sigma g -> goal_free_agrees M rho' sigma' g) /\
    (forall B (d : clause B) C (rho sigma rho' sigma' : valuation M C),
       (forall x, logical_value M rho x = logical_value M rho' x) ->
       (forall x, eigen_value M rho x = eigen_value M rho' x) ->
       (forall x, logical_value M sigma x = logical_value M sigma' x) ->
       (forall x, eigen_value M sigma x = eigen_value M sigma' x) ->
       program_free_agrees M rho sigma d -> program_free_agrees M rho' sigma' d).
  Proof.
    apply formula_mutual_ind; simpl; intros;
      intuition eauto using term_free_agrees_components.
  Qed.

  (** Корректный контекст, истинный в исходном мире, остаётся истинным в
      будущем мире при поднятой оценке. Сначала применяется монотонность
      Крипке, затем согласие формул и низких значений окружений замыканий. *)
  Lemma lifted_context : forall w v (rho : valuation M Empty_set) d s
      (N : store_normalizes s) n k z a,
      future M w v -> realizes rho s -> scoped_store s -> k < snd z ->
      context_wf n k d -> forces_context w rho d ->
      forces_context v (lifted_valuation rho s N z a) d.
  Proof.
    intros w v rho d s N n k z a F R S K W C.
    pose proof (forces_context_future w v rho d F C) as CV.
    induction W as [|c d [Env Prog] W IH]; inversion CV; subst; constructor.
    - unfold forces_closure in *.
      assert (A : program_free_agrees M (closure_valuation rho c)
        (closure_valuation (lifted_valuation rho s N z a) c)
        (closure_program c)).
      { eapply (proj2 formula_free_agrees_components) with
          (rho := closure_valuation rho c)
          (sigma := lifted_valuation (closure_valuation rho c) s N z a);
          try solve [intro; reflexivity];
          try solve [intro; simpl; apply eval_runtime_logical_agrees;
            reflexivity].
        eapply (proj2 lifted_formula_agrees) with (n := n) (k := k);
          eauto. }
      assert (Bnd : forall x, bound_value M (closure_valuation rho c) x =
        bound_value M (closure_valuation (lifted_valuation rho s N z a) c) x).
      { intro x; simpl; symmetry; apply lifted_runtime_low with (k := k);
          auto; exact (proj2 (Env x)). }
      apply (proj1 (proj2 (free_support_semantics M) _ (closure_program c) v
        (closure_valuation rho c)
        (closure_valuation (lifted_valuation rho s N z a) c) A Bnd));
        assumption.
    - apply IH; [inversion C; assumption|assumption].
  Qed.

  (** Стирание связанных компонент сохраняет свободную часть оценки и заменяет
      тип связанных переменных пустым. *)
  Definition erase_bounds {B} (rho : valuation M B) : valuation M Empty_set :=
    {| logical_value := logical_value M rho;
       eigen_value := eigen_value M rho;
       bound_value := fun x : Empty_set => match x with end |}.

  (** Всякая оценка согласована сама с собой на свободных переменных цели и
      программы; взаимная индукция опирается на рефлексивность для термов. *)
  Lemma formula_free_agrees_refl :
    (forall B (g : goal B) C (rho : valuation M C),
      goal_free_agrees M rho rho g) /\
    (forall B (d : clause B) C (rho : valuation M C),
      program_free_agrees M rho rho d).
  Proof.
    assert (T : forall B (t : term B) C (rho : valuation M C),
      term_free_agrees M rho rho t).
    { intros B t; induction t; simpl; intros; auto. }
    apply formula_mutual_ind; simpl; intros; intuition eauto.
  Qed.

  (** Расширение окружения термом семантически эквивалентно расширению оценки
      его значением для цели; связанные компоненты совпадают по случаям. *)
  Lemma environment_cons_goal : forall B w rho (env : environment B) t
      (g : goal (option B)),
      forces_goal M w (environment_valuation rho (extend_environment t env)) g <->
      forces_goal M w (extend M (eval_runtime M rho t)
        (environment_valuation rho env)) g.
  Proof.
    intros. apply (proj1 (free_support_semantics M)).
    - eapply (proj1 formula_free_agrees_components) with
        (rho := environment_valuation rho (extend_environment t env))
        (sigma := environment_valuation rho (extend_environment t env));
        try solve [intro; reflexivity].
      apply (proj1 formula_free_agrees_refl).
    -
    intros [x|]; reflexivity.
  Qed.

  (** Та же эквивалентность расширений для программной формулы следует из
      семантической независимости от представления связанного значения. *)
  Lemma environment_cons_program : forall B w rho (env : environment B) t
      (d : clause (option B)),
      forces_program M w (environment_valuation rho (extend_environment t env)) d <->
      forces_program M w (extend M (eval_runtime M rho t)
        (environment_valuation rho env)) d.
  Proof.
    intros. apply (proj2 (free_support_semantics M)).
    - eapply (proj2 formula_free_agrees_components) with
        (rho := environment_valuation rho (extend_environment t env))
        (sigma := environment_valuation rho (extend_environment t env));
        try solve [intro; reflexivity].
      apply (proj2 formula_free_agrees_refl).
    -
    intros [x|]; reflexivity.
  Qed.

  (** Истинность контекста переносится между оценками, совпадающими на всех
      логических и эйгенпеременных; значения окружений замыканий тоже равны. *)
  Lemma forces_context_components : forall w rho sigma d,
      (forall x, logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      forces_context w rho d -> forces_context w sigma d.
  Proof.
    intros w rho sigma d L E C; induction C; constructor; auto.
    unfold forces_closure in *.
    assert (A : program_free_agrees M (closure_valuation rho x)
        (closure_valuation sigma x) (closure_program x)).
    { eapply (proj2 formula_free_agrees_components) with
        (rho := closure_valuation rho x) (sigma := closure_valuation rho x);
        simpl; try solve [intro; reflexivity]; auto.
      apply (proj2 formula_free_agrees_refl). }
    assert (Bnd : forall y, bound_value M (closure_valuation rho x) y =
        bound_value M (closure_valuation sigma x) y).
    { intro y; simpl; apply eval_runtime_logical_agrees; assumption. }
    apply (proj1 (proj2 (free_support_semantics M) _ (closure_program x) w
      (closure_valuation rho x) (closure_valuation sigma x) A Bnd)); assumption.
  Qed.


  (** Типизированное обобщение по свежей эйгенпеременной: при нормализуемом
      хранилище, ограничениях области видимости и гипотезе тела для всех допустимых
      реализаций следует универсальная цель. Для произвольного будущего мира
      и элемента строится поднятая оценка, затем истинность переносится назад. *)
  Theorem scoped_fresh_eigen_generalization_typed :
    forall B w (rho : valuation M B) d (g : goal (option B))
      out (N : store_normalizes out) n k,
      valuation_in M w rho -> realizes rho out -> scoped_store out ->
      context_wf n k d -> goal_wf n k g ->
      forces_context w (erase_bounds rho) d ->
      (forall v (r : valuation M B), valuation_in M v r ->
        realizes r out -> forces_context v (erase_bounds r) d ->
        forces_goal M v (extend M (eigen_value M r (n, S k)) r) g) ->
      forces_goal M w rho (GForall g).
  Proof.
    intros B w rho d g out N n k V R SS CW GW C IH v a F D.
    set (r := lifted_valuation rho out N (n, S k) a).
    assert (RV : valuation_in M v r).
    { unfold r; eapply lifted_valuation_in; eauto. }
    assert (RR : realizes r out) by (unfold r; apply lifted_valuation_realizes).
    assert (RC : forces_context v (erase_bounds r) d).
    { eapply forces_context_components with
        (rho := lifted_valuation (erase_bounds rho) out N (n, S k) a).
      - intro x; simpl; apply eval_runtime_logical_agrees; reflexivity.
      - intro x; reflexivity.
      - eapply lifted_context with (n := n) (k := k); eauto; simpl; try lia. }
    specialize (IH v r RV RR RC).
    assert (EV : eigen_value M r (n, S k) = a).
    { unfold r, lifted_valuation, substituted_valuation; simpl.
      apply update_eigen_at. }
    rewrite EV in IH.
    assert (A : goal_free_agrees M (extend M a rho) (extend M a r) g).
    { apply (proj1 (formula_free_agrees_extend M)); unfold r.
      eapply (proj1 lifted_formula_agrees) with (n := n) (k := k);
        eauto; simpl; lia. }
    assert (Bnd : forall x, bound_value M (extend M a rho) x =
      bound_value M (extend M a r) x).
    { intros [x|]; reflexivity. }
    apply (proj2 (proj1 (free_support_semantics M) _ g v
      (extend M a rho) (extend M a r) A Bnd)); exact IH.
  Qed.

  (** Решение тела с новой логической переменной даёт экзистенциальную цель:
      значение свежего терма служит свидетелем, а расширения окружения и
      оценки семантически согласованы. *)
  Lemma exists_step_denotation : forall B d (env : environment B) level g s out,
      leaf_denotation d (extend_environment (fst (fresh level s)) env) g
        (snd (fresh level s)) out ->
      leaf_denotation d env (GExists g) s out.
  Proof.
    intros B d env level g s out H w rho V R.
    destruct (H w rho V R) as [Old Body].
    split; [exact Old|]. intro C.
    apply forces_exists_runtime with (t := fst (fresh level s)).
    - destruct V as [L [E X]]; repeat split; simpl; auto.
      intro x; apply eval_runtime_in_domain; repeat split; auto.
    - apply (proj1 (environment_cons_goal B w rho env
        (fst (fresh level s)) g)); auto.
  Qed.

  (** Универсальную программную формулу можно использовать с новым термом:
      её семантика даёт нужный экземпляр при допустимой оценке окружения. *)
  Lemma backchain_forall_step_denotation :
    forall B d (env : environment B) level clause p t s out,
      backchain_denotation d (extend_environment (fst (fresh level s)) env)
        clause p t (snd (fresh level s)) out ->
      backchain_denotation d env (DForall clause) p t s out.
  Proof.
    intros B d env level clause p t s out H w rho V R.
    destruct (H w rho V R) as [Old Body]; split; [exact Old|].
    intros C All; apply Body; [exact C|].
    apply (proj2 (environment_cons_program B w rho env
      (fst (fresh level s)) clause)).
    rewrite <- (eval_runtime_logical_agrees M _ _ (environment_valuation rho env)
      rho (fst (fresh level s)) (fun _ => eq_refl) (fun _ => eq_refl)).
    apply forces_forall_program_runtime; [|exact All].
    destruct V as [L [E X]]; repeat split; simpl; auto.
    intro x; apply eval_runtime_in_domain; repeat split; auto.
  Qed.

  (** Обратная цепочка по любой ветви конъюнкции программы корректна, так как
      истинность конъюнкции обеспечивает истинность выбранного компонента. *)
  Lemma backchain_and_step_denotation : forall B d (env : environment B)
      level a b p t s out,
      tree_denotation (Sum (Backchain d env level a p t s)
        (Backchain d env level b p t s)) out ->
      backchain_denotation d env (DAnd a b) p t s out.
  Proof.
    intros B d env level a b p t s out [H|H] w rho V R;
      destruct (H w rho V R) as [Old Body]; split; try exact Old;
      intros C [A B']; eauto.
  Qed.

  (** При выборе из непустого контекста корректны обе альтернативы: применить
      голову либо продолжить выбор в хвосте; истинность головы и хвоста
      извлекается из истинности списка замыканий. *)
  Lemma select_cons_step_denotation : forall B d clause (env : environment B)
      rest level p t s out,
      tree_denotation (Sum (Backchain d env level clause p t s)
        (Select d rest level p t s)) out ->
      select_denotation d
        ({| closure_binders := B; closure_program := clause;
            closure_env := env |} :: rest) p t s out.
  Proof.
    intros B d clause env rest level p t s out [H|H] w rho V R;
      destruct (H w rho V R) as [Old Body]; split; try exact Old;
      intros C Rem; inversion Rem; subst; eauto.
  Qed.

  (** Корректный выбор формулы для инстанцированного аргумента даёт денотацию
      атомарной цели благодаря семантике инстанцирования окружения. *)
  Lemma atom_step_denotation : forall B d (env : environment B) p t s out,
      select_denotation d d p (instantiate env t) s out ->
      leaf_denotation d env (GAtom p t) s out.
  Proof.
    intros B d env p t s out H w rho V R.
    destruct (H w rho V R) as [Old Body]; split; [exact Old|].
    intro C; simpl. rewrite (instantiate_semantics M B t env
      (environment_valuation rho env) (environment_valuation_agrees B rho env)).
    rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation rho env)
      rho (instantiate env t) (fun _ => eq_refl) (fun _ => eq_refl)).
    auto.
  Qed.

  (** Решение цели в контексте, расширенном посылкой, доказывает импликацию:
      в произвольном будущем мире старый контекст сохраняется монотонностью. *)
  Lemma implies_step_denotation : forall B d (env : environment B) clause g s out,
      leaf_denotation
        ({| closure_binders := B; closure_program := clause;
            closure_env := env |} :: d) env g s out ->
      leaf_denotation d env (GImplies clause g) s out.
  Proof.
    intros B d env clause g s out H w rho V R.
    destruct (H w rho V R) as [Old _]; split; [exact Old|].
    intros C v F Clause; destruct (H v rho
      (valuation_in_future M Empty_set w v rho F V) R) as [_ Body].
    apply Body; constructor.
    - exact Clause.
    - eapply forces_context_future; eauto.
  Qed.

  (** Шаг универсальной цели корректен при нормализуемом и корректно
      ограниченном выходе и корректности контекста, окружения и тела. Для
      произвольного будущего элемента поднятая оценка реализует выход,
      сохраняет низкие данные и придаёт свежей эйгенпеременной этот элемент. *)
  Lemma forall_step_denotation : forall B d (env : environment B) level g s out
      (N : store_normalizes (store out)),
      scoped_store (store out) -> context_wf (next_id s) level d ->
      environment_wf (next_id s) level env -> goal_wf (next_id s) level g ->
      leaf_denotation d
        (extend_environment (EVar (next_id s, S level)) env) g
        {| store := store s; next_id := S (next_id s) |} out ->
      leaf_denotation d env (GForall g) s out.
  Proof.
    intros B d env level g s out N SS CW EW GW H w rho V R.
    destruct (H w rho V R) as [Old _]; split; [exact Old|].
    intros C v a F D.
    set (r := lifted_valuation rho (store out) N (next_id s, S level) a).
    assert (RV : valuation_in M v r).
    { unfold r; eapply lifted_valuation_in; eauto. }
    assert (RR : realizes r (store out)).
    { unfold r; apply lifted_valuation_realizes. }
    assert (RC : forces_context v r d).
    { unfold r; eapply lifted_context with (n := next_id s) (k := level);
        eauto; simpl; lia. }
    destruct (H v r RV RR) as [_ Body].
    specialize (Body RC).
    apply (proj1 (environment_cons_goal B v r env
      (EVar (next_id s, S level)) g)) in Body.
    assert (EV : eigen_value M r (next_id s, S level) = a).
    { unfold r, lifted_valuation, substituted_valuation; simpl.
      apply update_eigen_at. }
    change (forces_goal M v
      (extend M (eigen_value M r (next_id s, S level))
        (environment_valuation r env)) g) in Body.
    rewrite EV in Body.
    assert (A : goal_free_agrees M
      (extend M a (environment_valuation rho env))
      (extend M a (environment_valuation r env)) g).
    { apply (proj1 (formula_free_agrees_extend M)).
      eapply (proj1 formula_free_agrees_components) with
        (rho := environment_valuation rho env)
        (sigma := lifted_valuation (environment_valuation rho env)
          (store out) N (next_id s, S level) a);
        try solve [intro; reflexivity];
        try solve [intro; simpl; apply eval_runtime_logical_agrees; reflexivity].
      eapply (proj1 lifted_formula_agrees)
        with (n := next_id s) (k := level); eauto; simpl; try lia. }
    assert (Bnd : forall x,
      bound_value M (extend M a (environment_valuation rho env)) x =
      bound_value M (extend M a (environment_valuation r env)) x).
    { intros [x|]; [|reflexivity]. simpl. symmetry; unfold r.
      eapply lifted_runtime_low with (k := level); eauto; simpl; try lia.
      exact (proj2 (EW x)). }
    apply (proj2 (proj1 (free_support_semantics M) _ g v _ _ A Bnd)); exact Body.
  Qed.


  (** Обобщение по свежей эйгенпеременной для контекста замыканий и цели с
      пустым типом внешних связанных имён:
      гипотеза тела действует для всех допустимых реализаций.
      Поднятая оценка сохраняет контекст и позволяет выбрать произвольный
      элемент будущего домена без ограничения уровней всех ключей выхода. *)
  Theorem scoped_fresh_eigen_generalization :
    forall w (rho : valuation M Empty_set) d (g : goal (option Empty_set))
      out (N : store_normalizes out) n k,
      valuation_in M w rho -> realizes rho out -> scoped_store out ->
      context_wf n k d -> goal_wf n k g -> forces_context w rho d ->
      (forall v (r : valuation M Empty_set), valuation_in M v r ->
        realizes r out -> forces_context v r d ->
        forces_goal M v (extend M (eigen_value M r (n, S k)) r) g) ->
      forces_goal M w rho (GForall g).
  Proof.
    intros w rho d g out N n k V R SS CW GW C IH v a F D.
    set (r := lifted_valuation rho out N (n, S k) a).
    assert (RV : valuation_in M v r).
    { unfold r; eapply lifted_valuation_in; eauto. }
    assert (RR : realizes r out) by (unfold r; apply lifted_valuation_realizes).
    assert (RC : forces_context v r d).
    { unfold r; eapply lifted_context with (n := n) (k := k); eauto; simpl; lia. }
    specialize (IH v r RV RR RC).
    assert (EV : eigen_value M r (n, S k) = a).
    { unfold r, lifted_valuation, substituted_valuation; simpl.
      apply update_eigen_at. }
    rewrite EV in IH.
    assert (A : goal_free_agrees M (extend M a rho) (extend M a r) g).
    { apply (proj1 (formula_free_agrees_extend M)); unfold r.
      eapply (proj1 lifted_formula_agrees) with (n := n) (k := k);
        eauto; simpl; lia. }
    assert (Bnd : forall x, bound_value M (extend M a rho) x =
      bound_value M (extend M a r) x).
    { intros [x|]; [destruct x|reflexivity]. }
    apply (proj2 (proj1 (free_support_semantics M) _ g v
      (extend M a rho) (extend M a r) A Bnd)); exact IH.
  Qed.


  (** Простое обновление значения эйгенпеременной сохраняет реализацию, если уровни всех
      видимых ключей не выше k, а уровень параметра выше k, и хранилище
      корректно ограничено.
      Для произвольного выходного хранилища это дополнительное условие может
      не выполняться, поэтому выше используется поднятая оценка. *)
  Lemma realizes_eigen_update_below : forall B (rho : valuation M B) s k z a,
      realizes rho s -> scoped_store s -> k < snd z ->
      (forall x t, lookup x s = Some t -> snd x <= k) ->
      realizes (update_eigen rho z a) s.
  Proof.
    intros B rho s k z a R S K Low x t L; simpl.
    rewrite (scoped_eigen_update B rho t (snd x) z a (S x t L)) by
      (specialize (Low x t L); lia).
    now apply R.
  Qed.


  (** Абстрактное обобщение обновляет значение эйгенпеременной в оценке,
      а не интерпретацию конструктора [Cst]. Отдельно предполагается
      устойчивость реализации, контекста и свободных переменных тела; последняя
      предпосылка — гипотеза для тела, а не искомое универсальное заключение. *)
  Lemma fresh_eigen_generalization : forall B w (rho : valuation M B)
      d g out z,
      valuation_in M w rho ->
      realizes rho out -> forces_context w
        {| logical_value := logical_value M rho;
           eigen_value := eigen_value M rho;
           bound_value := fun x : Empty_set => match x with end |} d ->
      (forall v a, future M w v -> domain M v a ->
        realizes (update_eigen rho z a) out) ->
      (forall a, goal_free_agrees M rho (update_eigen rho z a) g) ->
      (forall v a, future M w v -> domain M v a ->
        forces_context v
          {| logical_value := logical_value M (update_eigen rho z a);
             eigen_value := eigen_value M (update_eigen rho z a);
             bound_value := fun x : Empty_set => match x with end |} d) ->
      (forall v (r : valuation M B), valuation_in M v r ->
        realizes r out ->
        forces_context v
          {| logical_value := logical_value M r;
             eigen_value := eigen_value M r;
             bound_value := fun x : Empty_set => match x with end |} d ->
        forces_goal M v (extend M (eigen_value M r z) r) g) ->
      forces_goal M w rho (GForall g).
  Proof.
    intros B w rho d g out z V R C Stable Fresh Context IH v a F D.
    specialize (IH v (update_eigen rho z a)
      (update_eigen_admissible B w v rho z a F V D)
      (Stable v a F D) (Context v a F D)).
    rewrite update_eigen_at in IH.
    assert (A : goal_free_agrees M (extend M a rho)
      (extend M a (update_eigen rho z a)) g).
    { apply (proj1 (formula_free_agrees_extend M)); apply Fresh. }
    assert (Bnd : forall x, bound_value M (extend M a rho) x =
      bound_value M (extend M a (update_eigen rho z a)) x).
    { intros [x|]; reflexivity. }
    apply (proj2 (proj1 (free_support_semantics M) _ g v
      (extend M a rho) (extend M a (update_eigen rho z a)) A Bnd)); exact IH.
  Qed.
  (** ** От одного шага к ответу потока

      Каждый шаг структурно корректного дерева семантически корректен в
      усиленном смысле. Индукция по выводу шага объединяет локальные леммы;
      структурное сохранение предоставляет нормализуемость выходов унификации,
      а случай универсальной цели использует построенную поднятую оценку.
      Сумма и произведение требуют отдельно рассмотреть выдачу ответа и
      продолжение поиска. *)
  Theorem structural_semantic_preservation : forall t l next bound,
      tree_structural bound t -> step t l next ->
      structural_semantic_step t l next.
  Proof.
    intros t l next bound T S; revert bound T.
    induction S; intros bound T;
      try (unfold structural_semantic_step; simpl; split; [exact I|exact I]).
    - simpl in T. unfold structural_semantic_step; simpl; split; [exact I|].
      apply true_answer_denotation.
    - subst a' b'. unfold structural_semantic_step; simpl; split; [exact I|].
      eapply equality_step_denotation; [eassumption|].
      destruct (structural_step _ _ _ bound T (Step_eq_success _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl H1))
        as [_ [W _]]. exact (proj1 (proj2 W)).
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H.
      exact (disjunction_step_denotation B d env level a b s out H).
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply structural_conjunction_step_denotation in H.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply exists_step_denotation in H.
    - simpl in T. destruct T as [[SW [CW [EW GW]]] Bound].
      unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. destruct W as [_ [N SS]].
      eapply forall_step_denotation; eauto.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply implies_step_denotation in H.
    - subst t'. unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply atom_step_denotation in H.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply select_cons_step_denotation in H.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply backchain_and_step_denotation in H.
    - unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. now apply backchain_forall_step_denotation in H.
    - subst h. unfold structural_semantic_step; simpl; split; [exact I|].
      eapply backchain_fact_step_denotation; [eassumption|].
      assert (S0 : step (Backchain d env level (DAtom p head) p t s)
        (Answer s') Stop) by (eapply Step_back_atom_success; eauto).
      destruct (structural_step _ _ _ bound T S0) as [_ [W _]].
      exact (proj1 (proj2 W)).
    - subst h. unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W H. eapply backchain_implies_step_denotation; [eassumption| |exact H].
      assert (S0 : step (Backchain d env level (DImplies body p head) p t s)
        Tick (Running (Leaf d env level body s')))
        by (eapply Step_back_implies_success; eauto).
      pose proof (structural_step _ _ _ bound T S0) as [Next _].
      simpl in Next. exact (proj1 (proj2 (proj1 (proj1 Next)))).
    - destruct (IHS bound (proj1 T)) as [_ A].
      unfold structural_semantic_step in *; simpl in *; split; [intros; auto|].
      destruct l; simpl in *; auto.
    - destruct (IHS bound (proj1 T)) as [P A].
      unfold structural_semantic_step in *; simpl in *; split.
      + intros out W [R|L]; [right; exact R|left; now apply P].
      + destruct l; simpl in *; auto.
    - assert (A : structural_denotation left s).
      { destruct T as [inner [_ [L K]]]. exact (proj2 (IHS inner L)). }
      unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W R.
      eapply (structural_product_answer_resume left k bound s Stop out); eauto.
    - assert (P : forall mid, state_wf mid -> structural_denotation left' mid ->
          structural_denotation left mid).
      { destruct T as [inner [_ [L K]]]. exact (proj1 (IHS inner L)). }
      unfold structural_semantic_step; simpl; split; [|exact I].
      intros out W R. eapply structural_product_map; [|exact R]. auto.
    - assert (P : structural_semantic_step left (Answer s) (Running left')).
      { destruct T as [inner [_ [L K]]]. exact (IHS inner L). }
      unfold structural_semantic_step in *; simpl in *; split; [|exact I].
      intros out W [R|R].
      + eapply (structural_product_answer_resume left k bound s
          (Running left') out); eauto. exact (proj2 P).
      + eapply structural_product_map; [|exact R]. intros mid MW K L.
        exact (proj1 P mid MW L).
  Qed.

  (** На конечном достижимом префиксе сохраняется структурная корректность,
      а денотация любого корректного ответа переносится к начальному дереву;
      доказательство индукцией по достижимости. *)
  Theorem structural_semantic_prefix : forall t u bound,
      tree_structural bound t -> tree_reaches t u ->
      tree_structural bound u /\
      (forall out, state_wf out -> structural_denotation u out ->
        structural_denotation t out).
  Proof.
    intros t u bound T R; revert bound T.
    induction R; intros bound T.
    - split; auto.
    - pose proof (structural_step _ _ _ bound T H) as [U _].
      destruct (IHR bound U) as [V P]. split; [exact V|].
      intros out W D. apply (proj1 (structural_semantic_preservation _ _ _
        bound T H) out W). now apply P.
  Qed.

  (** Ответ, выданный после достижимого префикса структурно корректного дерева,
      сам корректен и принадлежит его структурной денотации. Применяются
      сохранение шага и обратный перенос вдоль префикса. *)
  Theorem structural_answer_sound : forall t u bound out next,
      tree_structural bound t -> tree_reaches t u ->
      step u (Answer out) next ->
      state_wf out /\ structural_denotation t out.
  Proof.
    intros t u bound out next T R S.
    destruct (structural_semantic_prefix t u bound T R) as [U P].
    destruct (structural_step _ _ _ bound U S) as [_ [W _]].
    split; [exact W|]. apply P; [exact W|].
    exact (proj2 (structural_semantic_preservation _ _ _ bound U S)).
  Qed.

  (** Для корректного начального листа каждый достигнутый ответ корректен и
      удовлетворяет денотации листа; это специализация структурной теоремы. *)
  Corollary leaf_answer_sound : forall B d (env : environment B) level g s
      u out next,
      leaf_wf d env level g s ->
      tree_reaches (Leaf d env level g s) u ->
      step u (Answer out) next ->
      state_wf out /\ leaf_denotation d env g s out.
  Proof.
    intros B d env level g s u out next W R S.
    exact (structural_answer_sound (Leaf d env level g s) u (next_id s)
      out next (leaf_structural_initial d env level g s W) R S).
  Qed.

  (** При допустимой реализации достигнутого выхода и истинном контексте
      исходное хранилище реализовано и исходная цель истинна. Следует из
      денотации листа для произвольного мира и оценки. *)
  Corollary answer_sound : forall B d (env : environment B) level g s
      u out next w (rho : valuation M Empty_set),
      leaf_wf d env level g s ->
      tree_reaches (Leaf d env level g s) u ->
      step u (Answer out) next -> valuation_in M w rho ->
      realizes rho (store out) -> forces_context w rho d ->
      realizes rho (store s) /\
      forces_goal M w (environment_valuation rho env) g.
  Proof.
    intros B d env level g s u out next w rho W R S V Real C.
    destruct (leaf_answer_sound B d env level g s u out next W R S)
      as [_ Den].
    destruct (Den w rho V Real) as [Old Goal]. auto.
  Qed.


  (** Корректность сырого ответа потока: при допустимой реализации выходного
      хранилища и истинности контекста выход корректен, вход реализован, цель
      истинна. Принадлежность потоку сначала сводится к достижимому шагу. *)
  Theorem executes_answer_sound : forall B d (env : environment B) level g s
      trace out w (rho : valuation M Empty_set),
      leaf_wf d env level g s ->
      executes (Running (Leaf d env level g s)) trace ->
      in_stream (Answer out) trace -> valuation_in M w rho ->
      realizes rho (store out) -> forces_context w rho d ->
      state_wf out /\ realizes rho (store s) /\
      forces_goal M w (environment_valuation rho env) g.
  Proof.
    intros B d env level g s trace out w rho W Ex In V Real C.
    destruct (executes_answer_reaches trace out In _ Ex)
      as [u [next [R S]]].
    split.
    - exact (proj1 (leaf_answer_sound B d env level g s u out next W R S)).
    - eapply answer_sound; eauto.
  Qed.


  (** Корректность проецированного ответа даёт корректность выхода и областей
      компонент и существование одной допустимой реализации выхода, согласной
      с исходной оценкой на наблюдаемых и эйгенпеременных. Проекция скрывает
      локальные ключи, но не ограничения: остаточные имена интерпретируются
      совместно. Полная оценка-свидетель нужна, поскольку наблюдаемые могут
      не покрывать формулы и контекст. В этой реализации
      истинность контекста влечёт реализацию входа и истинность цели. *)
  Theorem executes_projected_answer_sound :
    forall B d (env : environment B) level g s trace out w
      (rho : valuation M Empty_set) observed terms,
      leaf_wf d env level g s ->
      executes (Running (Leaf d env level g s)) trace ->
      in_stream (Answer out) trace ->
      projected_answer (store out) observed terms ->
      projection_holds w rho observed terms ->
      state_wf out /\
      Forall2 (fun x t => scoped_term (snd x) t) observed terms /\
      exists r : valuation M Empty_set,
        valuation_in M w r /\ realizes r (store out) /\
        (forall z, eigen_value M rho z = eigen_value M r z) /\
        (forall x, In x observed ->
          logical_value M rho x = logical_value M r x) /\
        (forces_context w r d -> realizes r (store s) /\
          forces_goal M w (environment_valuation r env) g).
  Proof.
    intros B d env level g s trace out w rho observed terms W Ex In P H.
    destruct (executes_answer_reaches trace out In _ Ex)
      as [u [next [Reach Step]]].
    destruct (leaf_answer_sound B d env level g s u out next W Reach Step)
      as [Out Den].
    destruct Out as [Fresh [N Scope]].
    split; [exact (conj Fresh (conj N Scope))|].
    split; [eapply projected_answer_scoped; eauto|].
    destruct (proj1 (projection_represents_store Empty_set w rho
      (store out) N observed terms P) H) as [r [V [R [E A]]]].
    exists r; split; [exact V|]. split; [exact R|].
    split; [exact E|]. split; [exact A|].
    intro C. destruct (Den w r V R) as [Old Goal]; auto.
  Qed.

  (** Если поддержки используемых значений окружения наблюдаемы, согласие на
      наблюдаемых и эйгенпеременных обеспечивает равенство этих значений;
      применяется согласие на поддержке терма. *)
  Lemma supported_environment_values : forall B (env : environment B)
      (rho sigma : valuation M Empty_set) used observed,
      environment_support_in env used observed ->
      (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
      (forall z, eigen_value M rho z = eigen_value M sigma z) ->
      forall b, In b used ->
        eval_runtime M rho (env b) = eval_runtime M sigma (env b).
  Proof.
    intros B env rho sigma used observed S L E b Used.
    unfold eval_runtime; apply eval_free_agrees; [|intros []].
    eapply term_support_agrees; simpl; eauto.
  Qed.

  (** При покрытии поддержки контекста истинность переносится между оценками,
      согласными на наблюдаемых и всех эйгенпеременных. Для каждого замыкания
      используются поддержки программы и используемых связей окружения. *)
  Lemma supported_context_agrees : forall w rho sigma d observed,
      context_support_in d observed ->
      (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
      (forall z, eigen_value M rho z = eigen_value M sigma z) ->
      forces_context w rho d -> forces_context w sigma d.
  Proof.
    intros w rho sigma d observed S L E F.
    induction S as [|c d [P Env] S IH]; inversion F; subst; constructor; auto.
    unfold forces_closure in *.
    assert (A : program_free_agrees M (closure_valuation rho c)
      (closure_valuation sigma c) (closure_program c)).
    { eapply (proj2 formula_support_agrees) with (observed := observed);
        simpl; eauto. }
    assert (Bnd : forall b, In b (program_binder_support (closure_program c)) ->
      bound_value M (closure_valuation rho c) b =
      bound_value M (closure_valuation sigma c) b).
    { simpl; eapply supported_environment_values; eauto. }
    apply (proj1 (proj2 (binder_support_semantics M) _ (closure_program c) w
      (closure_valuation rho c) (closure_valuation sigma c) A Bnd)); assumption.
    apply IH; assumption.
  Qed.

  (** Если наблюдаются ключи и поддержки видимых значений хранилища, его
      реализация переносится между согласными оценками. Для каждого успешного
      [lookup] наблюдаемость ключа даёт равенство его значений, а наблюдаемость
      поддержки правой части — равенство её вычислений. Именно поэтому финальная
      теорема, в отличие от утверждения только о цели, требует поддержки входа. *)
  Lemma supported_store_realizes : forall B (rho sigma : valuation M B)
      s observed,
      support_in (store_logical_support s) observed ->
      (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
      (forall z, eigen_value M rho z = eigen_value M sigma z) ->
      realizes sigma s -> realizes rho s.
  Proof.
    intros B rho sigma s observed S L E R x t Lookup.
    assert (Key : In x (StoreImpl.keys s)).
    { apply StoreImpl.keys_spec; eauto. }
    assert (X : In x observed).
    { apply S; unfold store_logical_support; apply in_or_app; auto. }
    assert (T : support_in (term_logical_support t) observed).
    { intros y Y; apply S; unfold store_logical_support; apply in_or_app; right.
      apply in_flat_map; exists x; split; [exact Key|]. now rewrite Lookup. }
    assert (Eval : eval_runtime M rho t = eval_runtime M sigma t).
    { unfold eval_runtime; apply eval_free_agrees; [|intros []].
      eapply term_support_agrees; simpl; eauto. }
    rewrite (L x X), (R x t Lookup); symmetry; exact Eval.
  Qed.


  (** При покрытии поддержек цели, используемой части окружения и контекста
      корректность проекции переносит истинность цели к исходной допустимой
      оценке. Ей не требуется самой реализовывать выходное хранилище. *)
  Corollary executes_projected_answer_sound_at_input :
    forall B d (env : environment B) level g s trace out w
      (rho : valuation M Empty_set) observed terms,
      leaf_wf d env level g s ->
      executes (Running (Leaf d env level g s)) trace ->
      in_stream (Answer out) trace ->
      projected_answer (store out) observed terms ->
      projection_holds w rho observed terms -> valuation_in M w rho ->
      support_in (goal_logical_support g) observed ->
      environment_support_in env (goal_binder_support g) observed ->
      context_support_in d observed ->
      forces_context w rho d ->
      state_wf out /\
      Forall2 (fun x t => scoped_term (snd x) t) observed terms /\
      forces_goal M w (environment_valuation rho env) g.
  Proof.
    intros B d env level g s trace out w rho observed terms W Ex In P H V
      GS ES CS C.
    destruct (executes_projected_answer_sound B d env level g s trace out w
      rho observed terms W Ex In P H) as [Out [Scope [r [RV [R [E [A Den]]]]]]].
    split; [exact Out|]. split; [exact Scope|].
    assert (C' : forces_context w r d).
    { eapply supported_context_agrees; eauto. }
    destruct (Den C') as [_ Goal].
    assert (Agree : goal_free_agrees M (environment_valuation rho env)
      (environment_valuation r env) g).
    { eapply (proj1 formula_support_agrees) with (observed := observed);
        simpl; eauto. }
    assert (Bnd : forall b, List.In b (goal_binder_support g) ->
      bound_value M (environment_valuation rho env) b =
      bound_value M (environment_valuation r env) b).
    { simpl; eapply supported_environment_values; eauto. }
    apply (proj2 (proj1 (binder_support_semantics M) _ g w
      (environment_valuation rho env) (environment_valuation r env)
      Agree Bnd)); exact Goal.
  Qed.

  (** Если дополнительно наблюдается поддержка входного хранилища, к истинности
      цели в исходной оценке добавляется и реализация входа. Оба свойства
      переносятся из общей реализации-свидетеля по соответствующим поддержкам. *)
  Corollary executes_projected_answer_sound_with_input_store :
    forall B d (env : environment B) level g s trace out w
      (rho : valuation M Empty_set) observed terms,
      leaf_wf d env level g s ->
      executes (Running (Leaf d env level g s)) trace ->
      in_stream (Answer out) trace ->
      projected_answer (store out) observed terms ->
      projection_holds w rho observed terms -> valuation_in M w rho ->
      support_in (store_logical_support (store s)) observed ->
      support_in (goal_logical_support g) observed ->
      environment_support_in env (goal_binder_support g) observed ->
      context_support_in d observed -> forces_context w rho d ->
      state_wf out /\
      Forall2 (fun x t => scoped_term (snd x) t) observed terms /\
      realizes rho (store s) /\
      forces_goal M w (environment_valuation rho env) g.
  Proof.
    intros B d env level g s trace out w rho observed terms W Ex In P H V
      SS GS ES CS C.
    destruct (executes_projected_answer_sound B d env level g s trace out w
      rho observed terms W Ex In P H) as [Out [Scope [r [RV [R [E [A Den]]]]]]].
    assert (C' : forces_context w r d).
    { eapply supported_context_agrees; eauto. }
    destruct (Den C') as [Old Goal].
    split; [exact Out|]. split; [exact Scope|]. split.
    - eapply supported_store_realizes; eauto.
    - assert (Agree : goal_free_agrees M (environment_valuation rho env)
        (environment_valuation r env) g).
      { eapply (proj1 formula_support_agrees) with (observed := observed);
          simpl; eauto. }
      assert (Bnd : forall b, List.In b (goal_binder_support g) ->
        bound_value M (environment_valuation rho env) b =
        bound_value M (environment_valuation r env) b).
      { simpl; eapply supported_environment_values; eauto. }
      apply (proj2 (proj1 (binder_support_semantics M) _ g w
        (environment_valuation rho env) (environment_valuation r env)
        Agree Bnd)); exact Goal.
  Qed.
End RelationalSemantics.
