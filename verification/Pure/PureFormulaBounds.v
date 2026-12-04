From Stdlib Require Import List Arith.
Require Import Terms TermWorldBounds Pure.PureFormulas Pure.PureSolution.

(** * Сжатие границ имён в чистых формулах

    Чтобы ограничить идентификаторы в образах подстановки, применяем к
    ним термовое сжатие из [TermWorldBounds]. При переносе под кванторы
    дополнительно учитываем глубину: свежие eigen-имена получают
    соответствующие идентификаторы в меньшей сигнатуре. Здесь
    проверяется корректность синтаксиса, а не истинность в модели
    Крипке; перенос самого вывода доказывается отдельно. *)

(** Сокращения для термового сжатия и его свойств. *)
Notation small_world_depth_environment :=
  TermWorldBounds.small_world_depth_environment (only parsing).
Notation small_world_solution_term_wf :=
  TermWorldBounds.small_world_solution_term_wf (only parsing).
Notation small_world_depth_instantiate :=
  TermWorldBounds.small_world_depth_instantiate (only parsing).
Notation small_world_depth_formula_term_wf :=
  TermWorldBounds.small_world_depth_formula_term_wf (only parsing).

(** ** Корректность секвенции после сжатой подстановки *)

(** Применение сжатой подстановки сохраняет корректность целей и
    программных формул на исходной границе, в том числе под кванторами
    и импликациями. *)
Lemma small_world_solution_formulas_wf :
  (forall B (g : goal B) old level rho,
    scoped_instance rho -> goal_wf old level g ->
    goal_wf old level (solution_goal (small_world_solution old rho) g)) /\
  (forall B (c : clause B) old level rho,
    scoped_instance rho -> clause_wf old level c ->
    clause_wf old level (solution_clause (small_world_solution old rho) c)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using TermWorldBounds.small_world_solution_term_wf.
Qed.

(** Применение сжатой подстановки сохраняет корректность окружения,
    даже если тип связанных имён бесконечен. *)
Lemma small_world_solution_environment_wf : forall B (e : environment B)
    old level rho,
  scoped_instance rho -> environment_wf old level e ->
  environment_wf old level (solution_environment (small_world_solution old rho) e).
Proof.
  intros B e old level rho Scoped W x. unfold solution_environment.
  now apply small_world_instance_wf.
Qed.

(** Поэлементная сжатая подстановка сохраняет корректность полного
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

(** ** Отображение окружения под кванторами *)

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

(** ** Послойное отображение формул и контекстов *)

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
    intuition eauto using TermWorldBounds.small_world_depth_formula_term_wf.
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

(** ** Согласование с подстановкой на нулевой глубине *)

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
