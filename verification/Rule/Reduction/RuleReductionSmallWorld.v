From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Pure.PureFormulas
  Pure.PureSolution Pure.Uniform.PureUniformStructural.
Require Pure.Herbrand.PureHerbrandOpenCompleteness Pure.PureSemanticsContext.
Require Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.RuleTranslation Rule.RuleFormulas.

(** * Малая сигнатура для модели исходного хранилища

    Сначала проверяется отображение термов и модели исходного хранилища:
    оно не даёт факторизации исходного решения. Затем строится перенос
    равномерного вывода: под всеобщей целью вновь введённые eigen-переменные
    необходимо отображать по глубине, а не заменять константой.

    При корректности исходной секвенции и scoped-модели [rho] вывод на
    произвольной границе переносится к другой модели на старой границе.
    Это позволяет применить условие [matching_well_formed], требующее вывод
    на [next_id]. Малая модель служит свидетелем этой предпосылки, а не
    заменой [rho] в утверждении о представлении ответа. *)

(** Все логические переменные и новые eigen-переменные отображаются в
    константу; прежние eigen-переменные и структура пар сохраняются. *)
Fixpoint small_world_term (old : nat) (t : runtime_term) : runtime_term :=
  match t with
  | LVar _ => Cst 0
  | EVar x => if lt_dec (fst x) old then EVar x else Cst 0
  | BVar x => match x with end
  | Cst c => Cst c
  | Con a b => Con (small_world_term old a) (small_world_term old b)
  end.

(** Образ любого терма имеет идентификаторы строго ниже старой границы,
    независимо от величины идентификаторов исходного терма. *)
Lemma small_world_ids : forall old t,
  ids_below old (small_world_term old t).
Proof.
  intros old t. induction t as [x|x|x|c|a IHa b IHb]; simpl.
  - unfold ids_below. simpl. tauto.
  - destruct (lt_dec (fst x) old) as [H|H].
    + unfold ids_below. simpl. intros i [E|[]]. subst. exact H.
    + unfold ids_below. simpl. tauto.
  - destruct x.
  - unfold ids_below. simpl. tauto.
  - apply ids_below_pair. auto.
Qed.

(** Отображение не повышает уровни свободных имён. *)
Lemma small_world_scoped : forall old t level,
  scoped_term level t -> scoped_term level (small_world_term old t).
Proof.
  intros old t. induction t as [x|x|x|c|a IHa b IHb]; intros level W; simpl in *.
  - exact I.
  - destruct (lt_dec (fst x) old); [exact W|exact I].
  - destruct x.
  - exact I.
  - destruct W as [A B]. split; auto.
Qed.

(** Сжатое решение строится без выбора и без равенства функций. *)
Definition small_world_solution old (rho : variable -> runtime_term)
    (x : variable) : runtime_term := small_world_term old (rho x).

(** Если исходное решение scoped, его образ также scoped и каждый его терм
    ограничен старой границей, хотя образы исходного решения произвольны. *)
Lemma small_world_solution_wf : forall old rho,
  scoped_instance rho ->
  scoped_instance (small_world_solution old rho) /\
  (forall x, ids_below old (small_world_solution old rho x)).
Proof.
  intros old rho Scoped. split.
  - intro x. unfold small_world_solution. now apply small_world_scoped, Scoped.
  - intro x. apply small_world_ids.
Qed.

(** На терме со старыми идентификаторами сжатие после подстановки совпадает
    с подстановкой сжатых образов: старые eigen-переменные не изменяются. *)
Lemma small_world_instance_old : forall old rho t,
  ids_below old t ->
  small_world_term old (instance rho t) =
  instance (small_world_solution old rho) t.
Proof.
  intros old rho t. induction t as [x|x|x|c|a IHa b IHb]; intro Bound; simpl.
  - reflexivity.
  - destruct (lt_dec (fst x) old) as [H|H]; [reflexivity|].
    exfalso. apply H. apply Bound. simpl; auto.
  - destruct x.
  - reflexivity.
  - apply ids_below_pair in Bound as [A B].
    now rewrite (IHa A), (IHb B).
Qed.

(** Любая модель хранилища, ограниченного старой границей, после сжатия
    остаётся его моделью. Равенство требуется только поточечно на связях. *)
Theorem small_world_store_model : forall old st rho,
  store_below old st -> store_model rho st ->
  store_model (small_world_solution old rho) st.
Proof.
  intros old st rho Bound Model x t Lookup.
  unfold small_world_solution.
  rewrite (Model x t Lookup).
  rewrite (small_world_instance_old old rho t (proj2 (Bound x t Lookup))).
  reflexivity.
Qed.

(** Исходное ограниченное хранилище и scoped-модель всегда допускают малую
    scoped-модель. Утверждение не требует совпадения с исходной моделью и
    не заявляет факторизацию её значений. *)
Corollary small_world_store_has_model : forall old st rho,
  store_below old st -> store_model rho st -> scoped_instance rho ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 st /\
    forall x, ids_below old (rho0 x).
Proof.
  intros old st rho Bound Model Scoped.
  exists (small_world_solution old rho).
  destruct (small_world_solution_wf old rho Scoped) as [S I].
  split; [exact S|]. split; [now apply small_world_store_model with (rho := rho)|exact I].
Qed.

(** Инстанцирование старого корректного runtime-терма малой моделью
    сохраняет и старую границу, и исходный уровень. *)
Lemma small_world_instance_wf : forall old level rho t,
  scoped_instance rho -> runtime_wf old level t ->
  runtime_wf old level (instance (small_world_solution old rho) t).
Proof.
  intros old level rho t Scoped [Ids Levels].
  rewrite <- (small_world_instance_old old rho t Ids).
  split; [apply small_world_ids|].
  apply small_world_scoped. now apply instance_scoped.
Qed.

(** Подстановка малой модели сохраняет корректность любого старого терма
    формулы, включая связанные переменные под произвольными кванторами. *)
Lemma small_world_solution_term_wf : forall B (t : term B) old level rho,
  scoped_instance rho -> formula_term_wf old level t ->
  formula_term_wf old level (solution_term (small_world_solution old rho) t).
Proof.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros old level rho Scoped W; simpl in *; try exact I.
  - apply lift_runtime_formula_wf.
    + apply small_world_ids.
    + apply small_world_scoped.
      eapply scoped_term_mono; [exact (proj2 W)|apply Scoped].
  - exact W.
  - destruct W as [A B0]. split; [apply IHa|apply IHb]; auto.
Qed.

(** Малая модель сохраняет корректность полной чистой грамматики целей и
    программных формул, в том числе под всеми связующими и импликациями. *)
Lemma small_world_solution_formulas_wf :
  (forall B (g : goal B) old level rho,
    scoped_instance rho -> goal_wf old level g ->
    goal_wf old level (solution_goal (small_world_solution old rho) g)) /\
  (forall B (c : clause B) old level rho,
    scoped_instance rho -> clause_wf old level c ->
    clause_wf old level (solution_clause (small_world_solution old rho) c)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using small_world_solution_term_wf.
Qed.

(** Корректное лексическое окружение остаётся корректным при сжатии модели,
    даже если тип связанных имён бесконечен. *)
Lemma small_world_solution_environment_wf : forall B (e : environment B)
    old level rho,
  scoped_instance rho -> environment_wf old level e ->
  environment_wf old level (solution_environment (small_world_solution old rho) e).
Proof.
  intros B e old level rho Scoped W x. unfold solution_environment.
  now apply small_world_instance_wf.
Qed.

(** Поэлементная подстановка малой модели сохраняет корректность полного
    контекста замыканий, их порядок и кратность. *)
Lemma small_world_solution_context_wf : forall ctx old level rho,
  scoped_instance rho -> context_wf old level ctx ->
  context_wf old level (solution_context (small_world_solution old rho) ctx).
Proof.
  intros ctx old level rho Scoped W.
  unfold solution_context, context_wf in *. apply Forall_forall.
  intros c In. apply in_map_iff in In.
  destruct In as [[B body env] [<- I]].
  apply Forall_forall with (x :=
    {| closure_binders := B; closure_clause := body; closure_env := env |}) in W;
    [|exact I].
  destruct W as [E C]. unfold closure_wf, solution_closure; simpl in *.
  split.
  - eapply small_world_solution_environment_wf; eauto.
  - eapply (proj2 small_world_solution_formulas_wf); eauto.
Qed.

(** Для произвольной корректной чистой секвенции и модели старого
    хранилища существует малая scoped-модель, сохраняющая модель хранилища
    и корректность всей преобразованной секвенции на исходной границе.
    Выводимость преобразованной цели этим утверждением не устанавливается. *)
Theorem small_world_structural_data : forall old level st rho ctx B
    (env : environment B) (g : goal B),
  store_below old st -> store_model rho st -> scoped_instance rho ->
  context_wf old level ctx -> environment_wf old level env ->
  goal_wf old level g ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 st /\
    (forall x, ids_below old (rho0 x)) /\
    context_wf old level (solution_context rho0 ctx) /\
    environment_wf old level (solution_environment rho0 env) /\
    goal_wf old level (solution_goal rho0 g).
Proof.
  intros old level st rho ctx B env g Bound Model Scoped C E G.
  exists (small_world_solution old rho).
  destruct (small_world_solution_wf old rho Scoped) as [S I].
  split; [exact S|]. split.
  - eapply small_world_store_model; eauto.
  - split; [exact I|]. split.
    + eapply small_world_solution_context_wf; eauto.
    + split.
      * eapply small_world_solution_environment_wf; eauto.
      * eapply (proj1 small_world_solution_formulas_wf); eauto.
Qed.

(** Если общезначимость сжатой секвенции установлена отдельно, логическая
    полнота даёт искомый малый равномерный вывод с той же моделью store.
    Предпосылка общезначимости здесь явная: её перенос из исходного вывода
    эта лемма не доказывает. *)
Theorem small_world_from_small_validity : forall old level st rho ctx B
    (env : environment B) (g : goal B),
  store_below old st -> store_model rho st -> scoped_instance rho ->
  context_wf old level ctx -> environment_wf old level env ->
  goal_wf old level g ->
  PureSemanticsContext.sequent_valid
    (solution_context (small_world_solution old rho) ctx)
    (solution_environment (small_world_solution old rho) env)
    (solution_goal (small_world_solution old rho) g) ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 st /\
    uniform old level (solution_context rho0 ctx) B
      (solution_environment rho0 env) (solution_goal rho0 g).
Proof.
  intros old level st rho ctx B env g Bound Model Scoped C E G Valid.
  exists (small_world_solution old rho). split.
  - exact (proj1 (small_world_solution_wf old rho Scoped)).
  - split.
    + eapply small_world_store_model; eauto.
    + eapply PureHerbrandOpenCompleteness.open_sequent_logical_completeness.
      * eapply small_world_solution_context_wf; eauto.
      * eapply small_world_solution_environment_wf; eauto.
      * eapply (proj1 small_world_solution_formulas_wf); eauto.
      * exact Valid.
Qed.

(** На глубине [depth] ранее введённые eigen-имена исходного вывода занимают
    полуинтервал от [source] до [source + depth], не включая правую границу,
    а соответствующие имена малого вывода — аналогичный полуинтервал от
    [old] до [old + depth]. Старые имена с идентификатором меньше [old]
    сохраняются; остальные eigen-имена вне исходного интервала отображаются
    в константу. Для переноса свежего имени далее требуется [old <= source]. *)
Definition small_world_depth_eigen old source depth (x : variable) :
    runtime_term :=
  if lt_dec (fst x) old then EVar x
  else if le_dec source (fst x) then
    if lt_dec (fst x) (source + depth) then
      EVar (old + (fst x - source), snd x)
    else Cst 0
  else Cst 0.

(** Отображение действует гомоморфно на runtime-термы; логические имена
    по-прежнему сжимаются в константу. *)
Fixpoint small_world_depth_term old source depth (t : runtime_term) :
    runtime_term :=
  match t with
  | LVar _ => Cst 0
  | EVar x => small_world_depth_eigen old source depth x
  | BVar x => match x with end
  | Cst c => Cst c
  | Con a b => Con (small_world_depth_term old source depth a)
      (small_world_depth_term old source depth b)
  end.

(** Любое отображённое eigen-имя лежит ниже целевой границы текущей глубины. *)
Lemma small_world_depth_eigen_ids : forall old source depth x,
  ids_below (old + depth) (small_world_depth_eigen old source depth x).
Proof.
  intros old source depth x. unfold small_world_depth_eigen.
  destruct (lt_dec (fst x) old) as [A|A].
  - unfold ids_below. simpl. intros i [<-|[]]. lia.
  - destruct (le_dec source (fst x)) as [B|B].
    + destruct (lt_dec (fst x) (source + depth)) as [C|C].
      * unfold ids_below. simpl. intros i [<-|[]]. lia.
      * unfold ids_below. simpl. tauto.
    + unfold ids_below. simpl. tauto.
Qed.

(** На любой глубине образы всех runtime-термов ограничены текущей малой
    границей, даже если исходные термы не имеют никакой границы. *)
Lemma small_world_depth_ids : forall old source depth t,
  ids_below (old + depth) (small_world_depth_term old source depth t).
Proof.
  intros old source depth t.
  induction t as [x|x|x|c|a IHa b IHb]; simpl.
  - unfold ids_below. simpl. tauto.
  - apply small_world_depth_eigen_ids.
  - destruct x.
  - unfold ids_below. simpl. tauto.
  - apply ids_below_pair. auto.
Qed.

(** Отображение сохраняет ограничение уровня eigen-имени. *)
Lemma small_world_depth_eigen_scoped : forall old source depth x level,
  snd x <= level ->
  scoped_term level (small_world_depth_eigen old source depth x).
Proof.
  intros old source depth x level W. unfold small_world_depth_eigen.
  destruct (lt_dec (fst x) old); simpl; auto.
  destruct (le_dec source (fst x)); simpl; auto.
  destruct (lt_dec (fst x) (source + depth)); simpl; auto.
Qed.

(** Отображение на каждой глубине не нарушает ограничение уровня
    runtime-терма; некоторые переменные при этом заменяются константой. *)
Lemma small_world_depth_scoped : forall old source depth t level,
  scoped_term level t ->
  scoped_term level (small_world_depth_term old source depth t).
Proof.
  intros old source depth t.
  induction t as [x|x|x|c|a IHa b IHb]; intros level W; simpl in *.
  - exact I.
  - now apply small_world_depth_eigen_scoped.
  - destruct x.
  - exact I.
  - destruct W as [A B]. split; auto.
Qed.

(** Допустимый свидетель исходного вывода отображается в допустимый
    свидетель при соответствующей целевой границе и том же уровне. *)
Lemma small_world_depth_proof_term : forall old source depth level t,
  proof_term (source + depth) level t ->
  proof_term (old + depth) level (small_world_depth_term old source depth t).
Proof.
  intros old source depth level t [_ Scoped]. split.
  - apply small_world_depth_ids.
  - now apply small_world_depth_scoped.
Qed.

(** При переходе на следующую глубину отображение любого eigen-имени,
    старого для текущего исходного мира, не меняется. *)
Lemma small_world_depth_eigen_stable : forall old source depth x,
  fst x < source + depth ->
  small_world_depth_eigen old source (S depth) x =
  small_world_depth_eigen old source depth x.
Proof.
  intros old source depth x Bound. unfold small_world_depth_eigen.
  destruct (lt_dec (fst x) old); [reflexivity|].
  destruct (le_dec source (fst x)); [|reflexivity].
  destruct (lt_dec (fst x) (source + S depth));
    destruct (lt_dec (fst x) (source + depth)); try reflexivity; lia.
Qed.

(** Всё ограниченное содержимое текущей секвенции отображается одинаково до
    и после введения следующего eigen-имени. *)
Lemma small_world_depth_term_stable : forall old source depth t,
  ids_below (source + depth) t ->
  small_world_depth_term old source (S depth) t =
  small_world_depth_term old source depth t.
Proof.
  intros old source depth t.
  induction t as [x|x|x|c|a IHa b IHb]; intro Bound; simpl; try reflexivity.
  - apply small_world_depth_eigen_stable. apply Bound. simpl; auto.
  - apply ids_below_pair in Bound as [A B]. now rewrite (IHa A), (IHb B).
Qed.

(** Новое eigen-имя исходного правила [forall] переходит именно в новое
    eigen-имя целевого правила, причём уровень остаётся прежним. *)
Lemma small_world_depth_fresh : forall old source depth level,
  old <= source ->
  small_world_depth_term old source (S depth)
    (EVar (source + depth, S level)) =
  EVar (old + depth, S level).
Proof.
  intros old source depth level Bound.
  simpl. unfold small_world_depth_eigen. simpl.
  destruct (lt_dec (source + depth) old); [lia|].
  destruct (le_dec source (source + depth)); [|lia].
  destruct (lt_dec (source + depth) (source + S depth)); [|lia].
  f_equal. f_equal. lia.
Qed.

(** На нулевой глубине отображение совпадает с исходным сжатием χ. *)
Lemma small_world_depth_zero : forall old source t,
  small_world_depth_term old source 0 t = small_world_term old t.
Proof.
  intros old source t. induction t as [x|x|x|c|a IHa b IHb]; simpl;
    try reflexivity.
  - unfold small_world_depth_eigen. destruct (lt_dec (fst x) old); [reflexivity|].
    destruct (le_dec source (fst x)); [|reflexivity].
    destruct (lt_dec (fst x) (source + 0)); [lia|reflexivity].
  - now rewrite IHa, IHb.
Qed.

(** Окружение отображается поточечно; его тип связанных имён не меняется. *)
Definition small_world_depth_environment {B} old source depth
    (env : environment B) : environment B :=
  fun x => small_world_depth_term old source depth (env x).

(** Корректное на исходной границе окружение не меняет своего отображения
    при переходе на следующую глубину. Равенство функций не требуется. *)
Lemma small_world_depth_environment_stable : forall B old source depth level
    (env : environment B),
  environment_wf (source + depth) level env ->
  forall x, small_world_depth_environment old source (S depth) env x =
    small_world_depth_environment old source depth env x.
Proof.
  intros B old source depth level env W x.
  unfold small_world_depth_environment.
  apply small_world_depth_term_stable. exact (proj1 (W x)).
Qed.

(** Под [forall] свежее исходное eigen-имя переходит в свежее целевое,
    а все прежние значения окружения остаются согласованными поточечно. *)
Lemma small_world_depth_forall_environment : forall B old source depth level
    (env : environment B),
  old <= source -> environment_wf (source + depth) level env ->
  forall x,
    small_world_depth_environment old source (S depth)
      (extend_environment (EVar (source + depth, S level)) env) x =
    extend_environment (EVar (old + depth, S level))
      (small_world_depth_environment old source depth env) x.
Proof.
  intros B old source depth level env Bound W [x|]; simpl.
  - change (small_world_depth_term old source (S depth) (env x) =
      small_world_depth_term old source depth (env x)).
    apply small_world_depth_term_stable. exact (proj1 (W x)).
  - change (small_world_depth_term old source (S depth)
      (EVar (source + depth, S level)) = EVar (old + depth, S level)).
    now apply small_world_depth_fresh.
Qed.

(** Отображение терма формулы сохраняет связанные имена буквально; свободное
    eigen-имя может перейти как в имя, так и в константу. *)
Fixpoint small_world_depth_formula_term {B} old source depth (t : term B) :
    term B :=
  match t with
  | LVar _ => Cst 0
  | EVar x => lift_runtime (small_world_depth_eigen old source depth x)
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (small_world_depth_formula_term old source depth a)
      (small_world_depth_formula_term old source depth b)
  end.

(** Раскрытие связанных имён коммутирует с отображением терма и окружения;
    в частности, равенство и сопоставление голов сохраняются гомоморфно. *)
Lemma small_world_depth_instantiate : forall B (t : term B)
    (env : environment B) old source depth,
  instantiate (small_world_depth_environment old source depth env)
    (small_world_depth_formula_term old source depth t) =
  small_world_depth_term old source depth (instantiate env t).
Proof.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros env old source depth; simpl; try reflexivity.
  - apply instantiate_lift_runtime.
  - now rewrite IHa, IHb.
Qed.

(** Корректный терм формулы переходит в корректный терм целевой сигнатуры.
    Никакого ограничения на идентификаторы исходного терма кроме проверки
    уровня здесь не требуется: новые имена вне интервала заменяются. *)
Lemma small_world_depth_formula_term_wf : forall B (t : term B)
    old source depth n level,
  formula_term_wf n level t ->
  formula_term_wf (old + depth) level
    (small_world_depth_formula_term old source depth t).
Proof.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros old source depth n level W; simpl in *; try exact I.
  - apply lift_runtime_formula_wf.
    + apply small_world_depth_eigen_ids.
    + apply small_world_depth_eigen_scoped. exact (proj2 W).
  - destruct W as [A B0]. split; [eapply IHa|eapply IHb]; eauto.
Qed.

(** Содержимое старого терма формулы стабильно при переходе на следующую
    глубину — ключевое условие для поточечного переноса под [forall]. *)
Lemma small_world_depth_formula_term_stable : forall B (t : term B)
    old source depth level,
  formula_term_wf (source + depth) level t ->
  small_world_depth_formula_term old source (S depth) t =
  small_world_depth_formula_term old source depth t.
Proof.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros old source depth level W; simpl in *; try reflexivity.
  - now rewrite small_world_depth_eigen_stable by exact (proj1 W).
  - destruct W as [A B0]. now rewrite (IHa old source depth level A),
      (IHb old source depth level B0).
Qed.

(** Если исходное решение имеет неограниченные образы, границу данного
    вывода можно увеличить до вычисляемого максимума, на котором вся
    преобразованная секвенция корректна. Само решение не заменяется.
    Это подготовка к переносу под всеобщими кванторами, а не уменьшение
    границы вывода. *)
Lemma small_world_source_raise_wf : forall old bound level rho ctx B
    (env : environment B) (g : goal B),
  scoped_instance rho -> context_wf old level ctx ->
  environment_wf old level env -> goal_wf old level g ->
  uniform bound level (solution_context rho ctx) B
    (solution_environment rho env) (solution_goal rho g) ->
  exists source, old <= source /\ bound <= source /\
    context_wf source level (solution_context rho ctx) /\
    environment_wf source level (solution_environment rho env) /\
    goal_wf source level (solution_goal rho g) /\
    uniform source level (solution_context rho ctx) B
      (solution_environment rho env) (solution_goal rho g).
Proof.
  intros old bound level rho ctx B env g Scoped C E G U.
  set (rectangle :=
    PureHerbrandOpenCompleteness.open_rectangle_bound old level rho).
  exists (Nat.max bound rectangle).
  assert (Old : old <= rectangle).
  { unfold rectangle, PureHerbrandOpenCompleteness.open_rectangle_bound.
    apply Nat.le_max_l. }
  assert (Rect : rectangle <= Nat.max bound rectangle) by apply Nat.le_max_r.
  split; [lia|]. split; [apply Nat.le_max_l|]. split.
  - eapply context_wf_mono; [exact Rect|apply le_n|].
    unfold rectangle. now apply
      PureHerbrandOpenCompleteness.open_rectangle_solution_context_wf.
  - split.
    + intros x. eapply runtime_wf_mono; [exact Rect|apply le_n|].
      unfold rectangle. eapply
        PureHerbrandOpenCompleteness.open_rectangle_solution_environment_wf;
        eauto.
    + split.
      * eapply (proj1 formulas_wf_mono); [exact Rect|apply le_n|].
        unfold rectangle. now apply
          (proj1 PureHerbrandOpenCompleteness.open_rectangle_solution_formulas_wf).
      * eapply (proj1 lifting_uniform_bound_mutual); [exact U|].
        apply Nat.le_max_l.
Qed.

(** Отображение распространяется на полную чистую цель, включая обе ветви,
    кванторы и программные формулы локальных предположений. *)
Fixpoint small_world_depth_goal {B} old source depth (g : goal B) : goal B :=
  match g with
  | GAtom p t => GAtom p (small_world_depth_formula_term old source depth t)
  | GEq a b => GEq (small_world_depth_formula_term old source depth a)
      (small_world_depth_formula_term old source depth b)
  | GTrue => GTrue
  | GFalse => GFalse
  | GAnd a b => GAnd (small_world_depth_goal old source depth a)
      (small_world_depth_goal old source depth b)
  | GOr a b => GOr (small_world_depth_goal old source depth a)
      (small_world_depth_goal old source depth b)
  | GExists a => GExists (small_world_depth_goal old source depth a)
  | GForall a => GForall (small_world_depth_goal old source depth a)
  | GImplies d a => GImplies (small_world_depth_clause old source depth d)
      (small_world_depth_goal old source depth a)
  end
with small_world_depth_clause {B} old source depth (d : clause B) : clause B :=
  match d with
  | DAtom p t => DAtom p (small_world_depth_formula_term old source depth t)
  | DImplies g p t => DImplies (small_world_depth_goal old source depth g) p
      (small_world_depth_formula_term old source depth t)
  | DForall a => DForall (small_world_depth_clause old source depth a)
  | DAnd a b => DAnd (small_world_depth_clause old source depth a)
      (small_world_depth_clause old source depth b)
  end.

(** Отображение замыкания сохраняет тип связанных переменных и преобразует
    программную формулу вместе с лексическим окружением. *)
Definition small_world_depth_closure old source depth (c : closure) : closure :=
  {| closure_binders := closure_binders c;
     closure_clause := small_world_depth_clause old source depth (closure_clause c);
     closure_env := small_world_depth_environment old source depth (closure_env c) |}.

(** Контекст отображается поэлементно, сохраняя порядок и кратность. *)
Definition small_world_depth_context old source depth (d : context) : context :=
  map (small_world_depth_closure old source depth) d.

(** Конкретное выбранное вхождение замыкания остаётся в образе контекста. *)
Lemma small_world_depth_context_member : forall old source depth d c,
  In c d -> In (small_world_depth_closure old source depth c)
    (small_world_depth_context old source depth d).
Proof. intros; apply in_map; assumption. Qed.

(** Корректность переносится на весь чистый синтаксис при одной глубине. *)
Lemma small_world_depth_formulas_wf :
  (forall B (g : goal B) old source depth n level,
    goal_wf n level g ->
    goal_wf (old + depth) level (small_world_depth_goal old source depth g)) /\
  (forall B (d : clause B) old source depth n level,
    clause_wf n level d ->
    clause_wf (old + depth) level (small_world_depth_clause old source depth d)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using small_world_depth_formula_term_wf.
Qed.

(** Свободные имена корректной формулы стабильны при увеличении глубины;
    связанные имена и все конструкторы при этом сохраняются. *)
Lemma small_world_depth_formulas_stable :
  (forall B (g : goal B) old source depth level,
    goal_wf (source + depth) level g ->
    small_world_depth_goal old source (S depth) g =
      small_world_depth_goal old source depth g) /\
  (forall B (d : clause B) old source depth level,
    clause_wf (source + depth) level d ->
    small_world_depth_clause old source (S depth) d =
      small_world_depth_clause old source depth d).
Proof.
  apply formula_mutual_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using small_world_depth_formula_term_stable.
Qed.

(** Окружение корректного источника после отображения корректно на целевой
    границе и исходном уровне. *)
Lemma small_world_depth_environment_wf : forall B old source depth n level
    (env : environment B),
  environment_wf n level env ->
  environment_wf (old + depth) level
    (small_world_depth_environment old source depth env).
Proof.
  intros B old source depth n level env W x.
  unfold small_world_depth_environment. split.
  - apply small_world_depth_ids.
  - apply small_world_depth_scoped. exact (proj2 (W x)).
Qed.

(** Корректность контекста переносится поэлементно и не требует конечности
    типа связанных имён замыканий. *)
Lemma small_world_depth_context_wf : forall old source depth n level d,
  context_wf n level d ->
  context_wf (old + depth) level (small_world_depth_context old source depth d).
Proof.
  intros old source depth n level d W. unfold small_world_depth_context.
  apply Forall_forall. intros c I. apply in_map_iff in I.
  destruct I as [[B body env] [<- I]].
  apply Forall_forall with (x :=
    {| closure_binders := B; closure_clause := body; closure_env := env |}) in W;
    [|exact I].
  destruct W as [E C]. unfold closure_wf, small_world_depth_closure; simpl in *.
  split.
  - eapply small_world_depth_environment_wf; eauto.
  - eapply (proj2 small_world_depth_formulas_wf); eauto.
Qed.

(** Одна и та же корректная исходная программа на соседних глубинах даёт
    поточечно соответствующие целевые контексты без экстенсиональности. *)
Lemma small_world_depth_context_stable : forall old source depth level d,
  context_wf (source + depth) level d ->
  lifting_context_rel (small_world_depth_context old source (S depth) d)
    (small_world_depth_context old source depth d).
Proof.
  intros old source depth level d W.
  assert (R : forall c, In c d ->
    lifting_closure_rel (small_world_depth_closure old source (S depth) c)
      (small_world_depth_closure old source depth c)).
  { intros [B body env] I.
    pose proof W as C. apply Forall_forall with (x :=
      {| closure_binders := B; closure_clause := body; closure_env := env |}) in C;
      [|exact I].
    destruct C as [E F]. unfold small_world_depth_closure. simpl.
    rewrite (proj2 small_world_depth_formulas_stable B body old source depth level F).
    constructor. intro x.
    now apply small_world_depth_environment_stable with (level := level). }
  unfold small_world_depth_context. split; intros c I; apply in_map_iff in I;
    destruct I as [c0 [<- I]].
  - exists (small_world_depth_closure old source depth c0).
    split; [now apply in_map|now apply R].
  - exists (small_world_depth_closure old source (S depth) c0).
    split; [now apply in_map|now apply R].
Qed.

(** Взаимный перенос равномерного и обратного выводов по отображению малого
    мира. Корректность исходной секвенции передаётся на каждом шаге;
    свидетели отображаются гомоморфно, а под [forall] новая пара
    eigen-переменных обрабатывается увеличением глубины. Стабильность старых
    данных и поточечное соответствие окружений согласуют соседние глубины. *)
Theorem small_world_uniform_mutual :
  (forall n l d B (e : environment B) g,
    uniform n l d B e g ->
    forall old source depth, n = source + depth -> old <= source ->
      context_wf n l d -> environment_wf n l e -> goal_wf n l g ->
      uniform (old + depth) l (small_world_depth_context old source depth d) B
        (small_world_depth_environment old source depth e)
        (small_world_depth_goal old source depth g)) /\
  (forall n l d B (e : environment B) c p t,
    uniform_back n l d B e c p t ->
    forall old source depth, n = source + depth -> old <= source ->
      context_wf n l d -> environment_wf n l e -> clause_wf n l c ->
      uniform_back (old + depth) l (small_world_depth_context old source depth d) B
        (small_world_depth_environment old source depth e)
        (small_world_depth_clause old source depth c) p
        (small_world_depth_term old source depth t)).
Proof.
  apply lifting_uniform_mutind; intros; subst n; simpl in *.
  - constructor.
  - apply U_eq. rewrite !small_world_depth_instantiate, e0. reflexivity.
  - apply U_and; [eapply H|eapply H0]; eauto; tauto.
  - apply U_or_l. eapply H; eauto; tauto.
  - apply U_or_r. eapply H; eauto; tauto.
  - eapply U_exists with (t := small_world_depth_term old source depth t).
    + now apply small_world_depth_proof_term.
    + eapply (proj1 lifting_uniform_pointwise_mutual).
      * eapply H; eauto. intros [x|]; simpl; auto.
      * apply lifting_context_rel_refl.
      * intros [x|]; reflexivity.
  - apply U_forall.
    + now apply small_world_depth_context_wf with (n := source + depth).
    + now apply small_world_depth_environment_wf with
        (n := source + depth).
    + now apply (proj1 small_world_depth_formulas_wf) with
        (n := source + depth).
    + replace (S (old + depth)) with (old + S depth) by lia.
      rewrite <- (proj1 small_world_depth_formulas_stable _ g old source
        depth l H4).
      eapply (proj1 lifting_uniform_pointwise_mutual).
      * eapply (H old source (S depth)); try reflexivity; try lia; eauto.
        -- eapply (context_wf_mono d (source + depth) _
             l); [lia|lia|exact H2].
        -- intros [x|]; simpl.
           ++ eapply (runtime_wf_mono _ (source + depth) _ l);
                [lia|lia|apply H3].
           ++ split; [unfold ids_below; simpl; intros i [<-|[]]; lia|simpl; lia].
        -- eapply (proj1 formulas_wf_mono _ g (source + depth) _ l);
             [lia|lia|exact H4].
      * now apply small_world_depth_context_stable with (level := l).
      * now apply small_world_depth_forall_environment.
  - apply U_implies. eapply H; eauto.
    + constructor; [split; tauto|exact H2].
    + tauto.
  - eapply U_atom with (c := small_world_depth_closure old source depth c).
    + now apply small_world_depth_context_member.
    + simpl. rewrite small_world_depth_instantiate.
      eapply H; eauto.
      all: pose proof H2 as W;
        apply Forall_forall with (x := c) in W;
        [unfold closure_wf in W; tauto|exact i].
  - apply UB_fact. rewrite small_world_depth_instantiate, e0. reflexivity.
  - apply UB_rule.
    + rewrite small_world_depth_instantiate, e0. reflexivity.
    + eapply H; eauto; tauto.
  - apply UB_and_l. eapply H; eauto; tauto.
  - apply UB_and_r. eapply H; eauto; tauto.
  - eapply UB_forall with
      (witness := small_world_depth_term old source depth witness).
    + now apply small_world_depth_proof_term.
    + eapply (proj2 lifting_uniform_pointwise_mutual).
      * eapply H; eauto. intros [x|]; simpl; auto.
      * apply lifting_context_rel_refl.
      * intros [x|]; reflexivity.
Qed.

(** Вложение runtime-терма в формулу коммутирует с отображением малого мира. *)
Lemma small_world_depth_lift_runtime : forall B old source depth t,
  small_world_depth_formula_term old source depth (@lift_runtime B t) =
  lift_runtime (small_world_depth_term old source depth t).
Proof.
  intros B old source depth t.
  induction t as [x|x|x|c|a IHa b IHb]; simpl; try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** На нулевой глубине применение решения, затем сжатия, совпадает с
    применением сжатого решения к корректному старому терму формулы. *)
Lemma small_world_solution_term_zero : forall B (t : term B) old source level rho,
  formula_term_wf old level t ->
  small_world_depth_formula_term old source 0 (solution_term rho t) =
  solution_term (small_world_solution old rho) t.
Proof.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros old source level rho W; simpl in *; try reflexivity.
  - rewrite small_world_depth_lift_runtime, small_world_depth_zero. reflexivity.
  - unfold small_world_depth_eigen.
    destruct (lt_dec (fst x) old); [reflexivity|].
    exfalso. apply n. exact (proj1 W).
  - destruct W as [A B0].
    now rewrite (IHa old source level rho A), (IHb old source level rho B0).
Qed.

(** Корневое сжатие после подстановки коммутирует со сжатой подстановкой
    на всём синтаксисе корректной старой секвенции. *)
Lemma small_world_solution_formulas_zero :
  (forall B (g : goal B) old source level rho,
    goal_wf old level g ->
    small_world_depth_goal old source 0 (solution_goal rho g) =
      solution_goal (small_world_solution old rho) g) /\
  (forall B (d : clause B) old source level rho,
    clause_wf old level d ->
    small_world_depth_clause old source 0 (solution_clause rho d) =
      solution_clause (small_world_solution old rho) d).
Proof.
  apply formula_mutual_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using small_world_solution_term_zero.
Qed.

(** Корневой переход для окружения выражен поточечно и не использует
    функциональную экстенсиональность. *)
Lemma small_world_solution_environment_zero : forall B old source level rho
    (env : environment B),
  environment_wf old level env ->
  forall x, small_world_depth_environment old source 0
    (solution_environment rho env) x =
    solution_environment (small_world_solution old rho) env x.
Proof.
  intros B old source level rho env W x.
  unfold small_world_depth_environment, solution_environment.
  rewrite small_world_depth_zero.
  now apply small_world_instance_old, (proj1 (W x)).
Qed.

(** На нулевой глубине два способа преобразовать исходный корректный
    контекст соотносятся поточечно, сохраняя каждое выбранное вхождение. *)
Lemma small_world_solution_context_zero : forall old source level rho ctx,
  context_wf old level ctx ->
  lifting_context_rel
    (small_world_depth_context old source 0 (solution_context rho ctx))
    (solution_context (small_world_solution old rho) ctx).
Proof.
  intros old source level rho ctx W.
  assert (Rel : forall c, In c ctx ->
    lifting_closure_rel
      (small_world_depth_closure old source 0 (solution_closure rho c))
      (solution_closure (small_world_solution old rho) c)).
  { intros [B body env] I.
    pose proof W as C. apply Forall_forall with (x :=
      {| closure_binders := B; closure_clause := body; closure_env := env |}) in C;
      [|exact I].
    destruct C as [E F].
    unfold small_world_depth_closure, solution_closure. simpl.
    rewrite (proj2 small_world_solution_formulas_zero B body old source level rho F).
    constructor. intro x.
    now apply small_world_solution_environment_zero with (level := level). }
  unfold small_world_depth_context, solution_context. rewrite map_map.
  split; intros c I; apply in_map_iff in I; destruct I as [c0 [<- I]].
  - exists (solution_closure (small_world_solution old rho) c0).
    split; [now apply in_map|now apply Rel].
  - exists (small_world_depth_closure old source 0 (solution_closure rho c0)).
    split; [apply in_map_iff; exists c0; auto|now apply Rel].
Qed.

(** Равномерный вывод под произвольной scoped-моделью ограниченного
    хранилища допускает малую scoped-модель того же хранилища и вывод на
    исходной границе при корректности исходной секвенции. Сначала граница
    источника увеличивается до достаточной, затем вывод переносится по
    глубинам и сопоставляется с подстановкой сжатой модели. Связь с исходным
    решением по факторизации не утверждается: далее малая модель нужна для
    проверки локальной готовности сопоставления. *)
Theorem small_world_uniform_at_old : forall old bound level st rho ctx B
    (env : environment B) (g : goal B),
  store_below old st -> store_model rho st -> scoped_instance rho ->
  context_wf old level ctx -> environment_wf old level env ->
  goal_wf old level g ->
  uniform bound level (solution_context rho ctx) B
    (solution_environment rho env) (solution_goal rho g) ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 st /\
    uniform old level (solution_context rho0 ctx) B
      (solution_environment rho0 env) (solution_goal rho0 g).
Proof.
  intros old bound level st rho ctx B env g Store Model Scoped C E G U.
  destruct (small_world_source_raise_wf old bound level rho ctx B env g
    Scoped C E G U) as [source [Old [Bound [CW [EW [GW Raised]]]]]].
  pose proof (proj1 small_world_uniform_mutual source level
    (solution_context rho ctx) B (solution_environment rho env)
    (solution_goal rho g) Raised old source 0) as Transport.
  rewrite !Nat.add_0_r in Transport.
  specialize (Transport eq_refl Old CW EW GW).
  rewrite (proj1 small_world_solution_formulas_zero B g old source level rho G)
    in Transport.
  exists (small_world_solution old rho). split.
  - exact (proj1 (small_world_solution_wf old rho Scoped)).
  - split; [now apply small_world_store_model with (rho := rho)|].
    eapply (proj1 lifting_uniform_pointwise_mutual); [exact Transport| |].
    + now apply small_world_solution_context_zero with (level := level).
    + now apply small_world_solution_environment_zero with (level := level).
Qed.

(** Для любого корректного исходного Rule-листа вывод чистого перевода на
    произвольной границе даёт малую scoped-модель того же хранилища и вывод
    на [next_id]. Условие сопоставления и связь малого решения с исходным
    ответом здесь не усиливаются и не предполагаются. *)
Corollary small_world_rule_leaf : forall B
    (ctx : RuleFormulas.context) (env : environment B) level
    (g : RuleFormulas.goal B) s rho bound,
  RuleSearch.leaf_wf ctx env level g s ->
  store_model rho (store s) -> scoped_instance rho ->
  uniform bound level
    (solution_context rho (RuleSearchBridge.translate_context ctx)) B
    (solution_environment rho env)
    (solution_goal rho (RuleTranslation.translate_goal g)) ->
  exists rho0, scoped_instance rho0 /\ store_model rho0 (store s) /\
    uniform (next_id s) level
      (solution_context rho0 (RuleSearchBridge.translate_context ctx)) B
      (solution_environment rho0 env)
      (solution_goal rho0 (RuleTranslation.translate_goal g)).
Proof.
  intros B ctx env level g s rho bound W Model Scoped U.
  destruct W as [[Fresh State] [C [E G]]].
  eapply small_world_uniform_at_old; [exact Fresh|exact Model|exact Scoped| | | |exact U].
  - now apply RuleSearchBridge.translate_context_wf.
  - exact E.
  - apply (proj2 (proj1 RuleTranslation.translate_wf B g (next_id s) level)).
    exact G.
Qed.
