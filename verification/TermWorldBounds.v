From Stdlib Require Import List Arith Lia.
Require Import Terms TermBinders.

(** * Ограничение идентификаторов и уровней в термах

    Сжатие сохраняет eigen-имена ниже старой границы и заменяет прочие
    свободные имена константой. Вариант с глубиной дополнительно переносит
    непрерывный диапазон eigen-идентификаторов в такой же диапазон у целевой
    границы. Отсечение, напротив, ничего не переименовывает: оно сохраняет
    листья в заданных границах идентификаторов и уровней, а остальные
    заменяет константой. *)

(** Все логические переменные и новые eigen-переменные отображаются в
    константу; прежние eigen-переменные и структура пар сохраняются. *)
Definition small_world_term (old : nat) (t : runtime_term) : runtime_term :=
  @term_fold Empty_set runtime_term
    (fun _ => Cst 0) (fun x => if lt_dec (fst x) old then EVar x else Cst 0)
    (fun x => match x with end) (fun c => Cst c) (fun a b => Con a b) t.
Arguments small_world_term old !t /.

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
  unfold scoped_term, term_names_satisfy, small_world_term.
  intros old t. induction t as [x|x|x|c|a IHa b IHb]; intros level W; simpl in *.
  - exact I.
  - destruct (lt_dec (fst x) old); [exact W|exact I].
  - destruct x.
  - exact I.
  - destruct W as [A B]. split; auto.
Qed.

(** Сжатая подстановка получается применением [small_world_term] к каждому
    образу исходной подстановки. *)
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
  small_world_term old (subst_logical rho t) =
  subst_logical (small_world_solution old rho) t.
Proof.
  unfold small_world_solution, small_world_term.
  intros old rho t. induction t as [x|x|x|c|a IHa b IHb]; intro Bound; simpl.
  - reflexivity.
  - destruct (lt_dec (fst x) old) as [H|H]; [reflexivity|].
    exfalso. apply H. apply Bound. simpl; auto.
  - destruct x.
  - reflexivity.
  - apply ids_below_pair in Bound as [A B].
    now rewrite (IHa A), (IHb B).
Qed.

(** Инстанцирование старого корректного runtime-терма сжатым решением
    сохраняет и старую границу, и исходный уровень. *)
Lemma small_world_instance_wf : forall old level rho t,
  scoped_instance rho -> runtime_term_wf old level t ->
  runtime_term_wf old level (subst_logical (small_world_solution old rho) t).
Proof.
  intros old level rho t Scoped [Ids Levels].
  rewrite <- (small_world_instance_old old rho t Ids).
  split; [apply small_world_ids|].
  apply small_world_scoped. now apply subst_logical_scoped.
Qed.

(** Сжатое решение сохраняет корректность старого терма, включая
    связанные переменные. *)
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
Definition small_world_depth_term (old source depth : nat)
    (t : runtime_term) : runtime_term :=
  @term_fold Empty_set runtime_term
    (fun _ => Cst 0) (fun x => small_world_depth_eigen old source depth x)
    (fun x => match x with end) (fun c => Cst c) (fun a b => Con a b) t.
Arguments small_world_depth_term old source depth !t /.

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
  unfold scoped_term, term_names_satisfy, small_world_depth_term.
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
  runtime_term_wf (source + depth) level t ->
  runtime_term_wf (old + depth) level (small_world_depth_term old source depth t).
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
  unfold small_world_depth_term.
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
  unfold small_world_depth_term, small_world_term.
  intros old source t. induction t as [x|x|x|c|a IHa b IHb]; simpl;
    try reflexivity.
  - unfold small_world_depth_eigen. destruct (lt_dec (fst x) old); [reflexivity|].
    destruct (le_dec source (fst x)); [|reflexivity].
    destruct (lt_dec (fst x) (source + 0)); [lia|reflexivity].
  - now rewrite IHa, IHb.
Qed.

(** Отображение терма формулы сохраняет связанные имена буквально; свободное
    eigen-имя может перейти как в имя, так и в константу. *)
Definition small_world_depth_formula_term {B} (old source depth : nat)
    (t : term B) : term B :=
  term_fold (fun _ => Cst 0)
    (fun x => lift_runtime (small_world_depth_eigen old source depth x))
    (fun b => BVar b) (fun c => Cst c) (fun a b => Con a b) t.
Arguments small_world_depth_formula_term {B} old source depth !t /.

(** Окружение отображается поточечно; его тип связанных имён не меняется. *)
Definition small_world_depth_environment {B} old source depth
    (env : environment B) : environment B :=
  fun x => small_world_depth_term old source depth (env x).

(** Раскрытие связанных имён коммутирует со сжатием терма и окружения. *)
Lemma small_world_depth_instantiate : forall B (t : term B)
    (env : environment B) old source depth,
  apply_bound_env (small_world_depth_environment old source depth env)
    (small_world_depth_formula_term old source depth t) =
  small_world_depth_term old source depth (apply_bound_env env t).
Proof.
  unfold small_world_depth_formula_term, small_world_depth_term,
    small_world_depth_environment.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros env old source depth; simpl; try reflexivity.
  - apply apply_bound_env_lift_runtime.
  - now rewrite IHa, IHb.
Qed.

(** Корректный терм переходит в корректный терм целевой сигнатуры
    без дополнительных ограничений на исходные идентификаторы. *)
Lemma small_world_depth_formula_term_wf : forall B (t : term B)
    old source depth n level,
  formula_term_wf n level t ->
  formula_term_wf (old + depth) level
    (small_world_depth_formula_term old source depth t).
Proof.
  unfold small_world_depth_formula_term, formula_term_wf.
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
  unfold small_world_depth_formula_term.
  intros B t. induction t as [x|x|x|c|a IHa b IHb];
    intros old source depth level W; simpl in *; try reflexivity.
  - now rewrite small_world_depth_eigen_stable by exact (proj1 W).
  - destruct W as [A B0]. now rewrite (IHa old source depth level A),
      (IHb old source depth level B0).
Qed.

(** Вложение runtime-терма в формулу коммутирует с отображением малого мира. *)
Lemma small_world_depth_lift_runtime : forall B old source depth t,
  small_world_depth_formula_term old source depth (@lift_runtime B t) =
  lift_runtime (small_world_depth_term old source depth t).
Proof.
  unfold small_world_depth_formula_term, small_world_depth_term.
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
     f_equal.
     + exact (IHa old source level rho A).
     + exact (IHb old source level rho B0).
Qed.

(** ** Ограничение терма по идентификаторам и уровням *)

(** Недопустимые листья заменяются константой; допустимые сохраняются. *)
Definition bound_term (n l : nat) (t : runtime_term) : runtime_term :=
  @term_fold Empty_set runtime_term
    (fun x => if lt_dec (fst x) n then
      if le_dec (snd x) l then LVar x else Cst 0 else Cst 0)
    (fun x => if lt_dec (fst x) n then
      if le_dec (snd x) l then EVar x else Cst 0 else Cst 0)
    (fun x => match x with end) (fun c => Cst c) (fun a b => Con a b) t.
Arguments bound_term n l !t /.

(** Очистка всегда даёт допустимый свидетель. *)
Lemma bound_term_valid :
    forall n l t, runtime_term_wf n l (bound_term n l t).
Proof.
  intros n l t; induction t as [x|x|x|c|a IHa b IHb]; simpl.
  - destruct (lt_dec (fst x) n); [destruct (le_dec (snd x) l)|];
      unfold runtime_term_wf, ids_below; simpl; intuition; subst; lia.
  - destruct (lt_dec (fst x) n); [destruct (le_dec (snd x) l)|];
      unfold runtime_term_wf, ids_below; simpl; intuition; subst; lia.
  - destruct x.
  - unfold runtime_term_wf, ids_below; simpl; intuition.
  - destruct IHa as [A SA], IHb as [B SB].
    split; [apply ids_below_pair; auto|simpl; auto].
Qed.

(** Допустимый свидетель очистка не меняет. *)
Lemma bound_term_fixed :
    forall n l t, runtime_term_wf n l t -> bound_term n l t = t.
Proof.
  unfold bound_term.
  intros n l t; induction t as [x|x|x|c|a IHa b IHb]; intros [IDs Scope];
    simpl in *.
  - assert (fst x < n) by (apply IDs; now left).
    destruct (lt_dec (fst x) n); [|lia].
    destruct (le_dec (snd x) l); [reflexivity|lia].
  - assert (fst x < n) by (apply IDs; now left).
    destruct (lt_dec (fst x) n); [|lia].
    destruct (le_dec (snd x) l); [reflexivity|lia].
  - destruct x.
  - reflexivity.
  - apply ids_below_pair in IDs as [A B].
    destruct Scope as [SA SB].
    rewrite (IHa (conj A SA)), (IHb (conj B SB)). reflexivity.
Qed.

(** При допустимом раскрытом терме достаточно совпадения окружений на
    допустимых прочитанных значениях. *)
Lemma instantiate_valid_agree :
    forall B (head : term B) n l (env env' : environment B),
    runtime_term_wf n l (apply_bound_env env head) ->
    (forall x, runtime_term_wf n l (env x) -> env' x = env x) ->
    apply_bound_env env' head = apply_bound_env env head.
Proof.
  intros B head; induction head as [x|x|x|c|a IHa b IHb];
    intros n l env env' Valid Agree; simpl in *; try reflexivity.
  - now apply Agree.
  - destruct Valid as [IDs [SA SB]].
    apply ids_below_pair in IDs as [A BoundB].
    rewrite (IHa n l env env' (conj A SA) Agree).
    rewrite (IHb n l env env' (conj BoundB SB) Agree). reflexivity.
Qed.
