From Stdlib Require Import List Lia.
Import ListNotations.
Require Export Renaming Pure.PureFormulas.

(** * Переименование чистых формул и контекстов

    Для введения свежих параметров потребуется менять границы сигнатуры,
    сохраняя структуру секвенции. Продолжим переименование термов на формулы,
    окружения и замыкания; поточечные отношения позволяют сравнивать окружения
    без равенства функций. Затем установим сохранение корректности и то, что
    сдвиг оставляет старую ограниченную сигнатуру неподвижной. Различаем
    переименование только eigen-имён и переименование обоих свободных
    пространств имён. *)

(** ** Полное переименование формул и окружений *)

(** Полное переименование применяется поточечно к типизированному окружению. *)
Definition rename_full_env {B} (f : variable -> variable)
    (e : environment B) : environment B :=
  fun x => rename_eigen_term f (e x).

(** Переименование целей сохраняет типы связанных имён на любой глубине. *)
Fixpoint rename_full_goal {B} (f : variable -> variable)
    (g : goal B) : goal B :=
  match g with
  | GAtom p t => GAtom p (rename_eigen_term f t)
  | GEq a b => GEq (rename_eigen_term f a)
                    (rename_eigen_term f b)
  | GTrue => GTrue
  | GFalse => GFalse
  | GAnd a b => GAnd (rename_full_goal f a)
                       (rename_full_goal f b)
  | GOr a b => GOr (rename_full_goal f a)
                     (rename_full_goal f b)
  | GExists a => GExists (rename_full_goal f a)
  | GForall a => GForall (rename_full_goal f a)
  | GImplies d a => GImplies (rename_full_clause f d)
                               (rename_full_goal f a)
  end
(** Программные формулы переименовываются одновременно с целями. *)
with rename_full_clause {B} (f : variable -> variable)
    (d : clause B) : clause B :=
  match d with
  | DAtom p t => DAtom p (rename_eigen_term f t)
  | DImplies g p t => DImplies (rename_full_goal f g) p
                                 (rename_eigen_term f t)
  | DForall a => DForall (rename_full_clause f a)
  | DAnd a b => DAnd (rename_full_clause f a)
                       (rename_full_clause f b)
  end.

(** Замыкание и его окружение переименовываются с сохранением типа имён. *)
Definition rename_full_closure (f : variable -> variable)
    (c : closure) : closure :=
  {| closure_binders := closure_binders c;
     closure_clause := rename_full_clause f (closure_clause c);
     closure_env := rename_full_env f (closure_env c) |}.

(** Контекст отображается поэлементно, без изменения порядка замыканий. *)
Definition rename_full_context (f : variable -> variable)
    (d : context) : context := map (rename_full_closure f) d.

(** Расширение окружения коммутирует с полным переименованием поточечно. *)
Lemma rename_full_extend : forall B (e : environment B) t f x,
    rename_full_env f (extend_environment t e) x =
    extend_environment (rename_eigen_term f t)
      (rename_full_env f e) x.
Proof. intros B e t f [x|]; reflexivity. Qed.

(** ** Корректность при сдвиге и допустимом переименовании *)

(** Допустимость окружения сохраняется сдвигом на произвольной глубине. *)
Lemma rename_shift_environment_wf : forall B (e : environment B) n m l k r,
    n <= m -> l <= k -> environment_wf (n + r) (l + r) e ->
    environment_wf (m + r) (k + r)
      (rename_full_env (rename_shift_variable n m l k) e).
Proof.
  intros B e n m l k r N L E x.
  unfold rename_full_env.
  exact (rename_shift_proof_term (e x) n m l k r N L (E x)).
Qed.

(** Корректность типизированного терма сохраняется при парном сдвиге. *)
Lemma rename_shift_formula_term_wf : forall B (t : term B) n m l k r,
    n <= m -> l <= k -> formula_term_wf (n + r) (l + r) t ->
    formula_term_wf (m + r) (k + r)
      (rename_eigen_term (rename_shift_variable n m l k) t).
Proof.
  intros B t; induction t as [x|[i j]|x|c|a IH b IH'];
    intros n m l k r N L W; simpl in *; try tauto.
  - destruct W as [I J]; split; lia.
  - destruct W as [I J].
    exact (rename_shift_variable_bounds n m l k r i j N L I J).
  - destruct W as [A B0]; split;
      [exact (IH n m l k r N L A)|exact (IH' n m l k r N L B0)].
Qed.

(** Корректность обеих разновидностей формул сохраняется на всех глубинах. *)
Lemma rename_shift_formulas_wf :
  (forall B (g : goal B) n m l k r,
    n <= m -> l <= k -> goal_wf (n + r) (l + r) g ->
    goal_wf (m + r) (k + r)
      (rename_full_goal (rename_shift_variable n m l k) g)) /\
  (forall B (d : clause B) n m l k r,
    n <= m -> l <= k -> clause_wf (n + r) (l + r) d ->
    clause_wf (m + r) (k + r)
      (rename_full_clause (rename_shift_variable n m l k) d)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using rename_shift_formula_term_wf.
Qed.

(** Поэлементный сдвиг сохраняет корректность всего контекста замыканий. *)
Lemma rename_shift_context_wf : forall d n m l k r,
    n <= m -> l <= k -> context_wf (n + r) (l + r) d ->
    context_wf (m + r) (k + r)
      (rename_full_context (rename_shift_variable n m l k) d).
Proof.
  intros d n m l k r N L D.
  unfold context_wf, rename_full_context in *.
  apply Forall_map. eapply Forall_impl; [|exact D].
  intros [B p e] [E P]. unfold closure_wf in *; simpl in *.
  split.
  - exact (rename_shift_environment_wf B e n m l k r N L E).
  - exact (proj2 rename_shift_formulas_wf B p n m l k r N L P).
Qed.
(** Корректность типизированного терма сохраняется при допустимом переносе
    eigen-переменных и расширении обеих границ. *)
Lemma rename_full_formula_term_wf : forall B (t : term B) f n m k l,
    n <= m -> k <= l ->
    (forall x, fst x < n -> snd x <= k ->
      fst (f x) < m /\ snd (f x) <= l) ->
    formula_term_wf n k t -> formula_term_wf m l (rename_eigen_term f t).
Proof.
  unfold formula_term_wf, rename_eigen_term.
  intros B t; induction t as [x|x|x|c|a IH b IH'];
    intros f n m k l N L F W; simpl in *;
    try tauto; try (destruct W; split; simpl; eauto; lia).
  destruct W as [I J]. now apply F.
Qed.

(** Корректность целей и программных формул переносится структурной индукцией, в том
    числе под кванторами; сама операция определена и для некорректных формул. *)
Lemma rename_full_formulas_wf :
  (forall B (g : goal B) f n m k l,
    n <= m -> k <= l ->
    (forall x, fst x < n -> snd x <= k ->
      fst (f x) < m /\ snd (f x) <= l) ->
    goal_wf n k g -> goal_wf m l (rename_full_goal f g)) /\
  (forall B (d : clause B) f n m k l,
    n <= m -> k <= l ->
    (forall x, fst x < n -> snd x <= k ->
      fst (f x) < m /\ snd (f x) <= l) ->
    clause_wf n k d -> clause_wf m l (rename_full_clause f d)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using rename_full_formula_term_wf.
Qed.

(** Корректность всего контекста сохраняется при допустимом отображении имён;
    для окружений применяется перенос runtime-термов. *)
Lemma rename_full_context_wf : forall d f n m k l,
    n <= m -> k <= l ->
    (forall x, fst x < n -> fst (f x) < m) ->
    (forall x, snd (f x) = snd x) ->
    context_wf n k d -> context_wf m l (rename_full_context f d).
Proof.
  intros d f n m k l N L F Level D. unfold context_wf in *.
  unfold rename_full_context. apply Forall_map.
  eapply Forall_impl; [|exact D]. intros [B p e] [E P].
  unfold closure_wf, rename_full_closure in *; simpl in *.
  split.
  - intros x. apply (rename_eigen_term_wf (e x) f n m k l N L F Level).
    apply E.
  - eapply (proj2 rename_full_formulas_wf); eauto.
    intros x I J; split; [now apply F|rewrite Level; lia].
Qed.
(** ** Соответствие контекстов и неподвижность старых имён *)

(** Окружения соответствуют друг другу поточечно после переименования. *)
Definition rename_env_rel {B} (f : variable -> variable)
    (e e' : environment B) : Prop :=
  forall x, e' x = rename_eigen_term f (e x).

(** Соответствие замыканий сохраняет тип связанных переменных и связывает
    формулу с её переименованием. Окружения сравниваются поточечно, без
    функциональной экстенсиональности. *)
Inductive rename_closure_rel (f : variable -> variable) : closure -> closure -> Prop :=
| rename_closure_rel_intro : forall B (c : clause B) (e e' : environment B),
    rename_env_rel f e e' ->
    rename_closure_rel f
      {| closure_binders := B; closure_clause := c; closure_env := e |}
      {| closure_binders := B; closure_clause := rename_full_clause f c;
         closure_env := e' |}.

(** Каждый исходный элемент контекста представлен соответствующим целевым. *)
Definition rename_context_rel (f : variable -> variable) (d d' : context) :=
  forall c, In c d -> exists c', In c' d' /\ rename_closure_rel f c c'.

(** Раскрытие при соответствующих окружениях коммутирует с переименованием. *)
Lemma rename_instantiate_rel : forall B (t : term B) e e' f,
    rename_env_rel f e e' ->
    apply_bound_env e' (rename_eigen_term f t) =
      rename_eigen_term f (apply_bound_env e t).
Proof.
  intros B t; induction t; intros e e' f E; simpl; try reflexivity.
  - apply E.
  - f_equal; [exact (IHt1 e e' f E)|exact (IHt2 e e' f E)].
Qed.

(** Соответствие окружений сохраняется при добавлении пары соответствующих
    значений, включая свежий параметр всеобщего квантора. *)
Lemma rename_env_rel_extend : forall B (e e' : environment B) f t,
    rename_env_rel f e e' ->
    rename_env_rel f (extend_environment t e)
      (extend_environment (rename_eigen_term f t) e').
Proof. intros B e e' f t E [x|]; simpl; auto. Qed.
(** На старой сигнатуре корректный типизированный терм неподвижен. *)
Lemma rename_shift_old_formula_term : forall B (t : term B) n m l k,
    formula_term_wf n l t ->
    rename_eigen_term (rename_shift_variable n m l k) t = t.
Proof.
  unfold rename_eigen_term.
  intros B t; induction t as [x|[i j]|x|c|a IH b IH'];
    intros n m l k W; simpl in *; try reflexivity.
  - destruct W as [I J]. now rewrite rename_shift_variable_old by assumption.
  - destruct W as [A B0]. now rewrite IH, IH' by assumption.
Qed.
(** Корректные старые цели и программные формулы неподвижны одновременно, включая
    формулы под связующими конструкциями. *)
Lemma rename_shift_old_formulas :
  (forall B (g : goal B) n m l k, goal_wf n l g ->
    rename_full_goal (rename_shift_variable n m l k) g = g) /\
  (forall B (c : clause B) n m l k, clause_wf n l c ->
    rename_full_clause (rename_shift_variable n m l k) c = c).
Proof.
  apply formula_mutual_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using rename_shift_old_formula_term.
Qed.

(** Всякое старое корректное замыкание соответствует самому себе. *)
Lemma rename_shift_old_closure : forall c n m l k,
    closure_wf n l c ->
    rename_closure_rel (rename_shift_variable n m l k) c c.
Proof.
  intros [B c e] n m l k [E C]. simpl in *.
  rewrite <- (proj2 rename_shift_old_formulas B c n m l k C) at 2.
  constructor. intros x. symmetry. apply rename_shift_old_runtime, E.
Qed.

(** ** Переименование логических и eigen-имён в формулах *)

(** Расширение окружений сохраняет их отношение без равенства функций. *)
Lemma search_env_rel_extend : forall B (e e' : environment B) f t,
    search_env_rel f e e' ->
    search_env_rel f (extend_environment t e)
      (extend_environment (rename_free_term f t) e').
Proof. intros B e e' f t E [x|]; simpl; auto. Qed.

(** Цели и программные формулы переименовываются под всеми связующими
    конструкциями. *)
Fixpoint search_rename_goal {B} f (g : goal B) : goal B :=
  match g with
  | GAtom p t => GAtom p (rename_free_term f t)
  | GEq a b => GEq (rename_free_term f a) (rename_free_term f b)
  | GTrue => GTrue
  | GFalse => GFalse
  | GAnd a b => GAnd (search_rename_goal f a) (search_rename_goal f b)
  | GOr a b => GOr (search_rename_goal f a) (search_rename_goal f b)
  | GExists a => GExists (search_rename_goal f a)
  | GForall a => GForall (search_rename_goal f a)
  | GImplies d a => GImplies (search_rename_clause f d)
                               (search_rename_goal f a)
  end
(** Программная часть преобразуется совместно с целями. *)
with search_rename_clause {B} f (d : clause B) : clause B :=
  match d with
  | DAtom p t => DAtom p (rename_free_term f t)
  | DImplies g p t => DImplies (search_rename_goal f g) p
                                (rename_free_term f t)
  | DForall a => DForall (search_rename_clause f a)
  | DAnd a b => DAnd (search_rename_clause f a) (search_rename_clause f b)
  end.

(** Старые цели и программные формулы неподвижны на любой глубине кванторов. *)
Lemma search_old_formulas :
  (forall B (g : goal B) n m level, goal_wf n level g ->
    search_rename_goal (search_rename_var n m) g = g) /\
  (forall B (d : clause B) n m level, clause_wf n level d ->
    search_rename_clause (search_rename_var n m) d = d).
Proof.
  apply formula_mutual_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using search_old_formula_term.
Qed.

(** Замыкания сохраняют тип связанных имён, а окружения сравнивают поточечно. *)
Inductive search_closure_rel (f : variable -> variable) :
    closure -> closure -> Prop :=
| Search_closure_rel : forall B (d : clause B) (e e' : environment B),
    search_env_rel f e e' ->
    search_closure_rel f
      {| closure_binders := B; closure_clause := d; closure_env := e |}
      {| closure_binders := B; closure_clause := search_rename_clause f d;
         closure_env := e' |}.

(** Замыкания сравниваются попарно в исходном порядке, с учётом повторов. *)
Definition search_context_rel f := Forall2 (search_closure_rel f).

(** Корректный старый контекст связан сам с собой поточечно. *)
Lemma search_old_context : forall d n m level,
    context_wf n level d -> search_context_rel (search_rename_var n m) d d.
Proof.
  intros d n m level W. induction W as [|[B c e] d [E C] W IH].
  - constructor.
  - constructor; [|exact IH].
    rewrite <- (proj2 search_old_formulas B c n m level C) at 2.
    constructor. intros x. symmetry. apply search_old_runtime. exact (proj1 (E x)).
Qed.
