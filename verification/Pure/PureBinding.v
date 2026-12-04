From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas.
Require Import TermBinders.

(** * Связанные имена чистых формул

    Как подставить свидетель под квантор, не захватив другие связанные
    имена? Переименование меняет метки связанных листьев, а открытие
    заменяет выбранные листья термом времени исполнения. При спуске
    под квантор обе операции оставляют имя этого квантора нетронутым.
    Порядок последовательного открытия задаётся списком свидетелей. *)

(** ** Переименование связанных имён под кванторами *)

(** Переименование связанных имён цели с учётом вложенных кванторов. *)
Fixpoint rename_binders_goal {B C} (f : B -> C) (g : goal B) : goal C :=
  (match g in goal B return (B -> C) -> goal C with
  | GAtom p t => fun f => GAtom p (rename_binders_term f t)
  | GEq t u => fun f => GEq (rename_binders_term f t) (rename_binders_term f u)
  | GTrue => fun _ => GTrue
  | GFalse => fun _ => GFalse
  | GAnd g h => fun f => GAnd (rename_binders_goal f g) (rename_binders_goal f h)
  | GOr g h => fun f => GOr (rename_binders_goal f g) (rename_binders_goal f h)
  | GExists g => fun f => GExists (rename_binders_goal (option_map f) g)
  | GForall g => fun f => GForall (rename_binders_goal (option_map f) g)
  | GImplies d g => fun f => GImplies (rename_binders_clause f d)
                                (rename_binders_goal f g)
  end) f
(** Переименование связанных имён программной формулы. *)
with rename_binders_clause {B C} (f : B -> C) (d : clause B) : clause C :=
  (match d in clause B return (B -> C) -> clause C with
  | DAtom p t => fun f => DAtom p (rename_binders_term f t)
  | DImplies g p t => fun f => DImplies (rename_binders_goal f g) p
                                    (rename_binders_term f t)
  | DForall d => fun f => DForall (rename_binders_clause (option_map f) d)
  | DAnd d e => fun f => DAnd (rename_binders_clause f d) (rename_binders_clause f e)
  end) f.

(** Корректность цели и программы не зависит от имён связанных переменных. *)
Lemma rename_binders_formulas_wf :
  (forall B (g : goal B) C (f : B -> C) n l,
      goal_wf n l (rename_binders_goal f g) <-> goal_wf n l g) /\
  (forall B (d : clause B) C (f : B -> C) n l,
      clause_wf n l (rename_binders_clause f d) <-> clause_wf n l d).
Proof.
  apply formula_mutual_ind; cbn [rename_binders_goal rename_binders_clause
    goal_wf clause_wf]; intros; try tauto;
    repeat rewrite rename_binders_term_wf; firstorder.
  all: first [solve [eapply H; eassumption] |
              solve [eapply H0; eassumption]].
Qed.

(** ** Открытие связанных имён и подстановка свидетелей *)

(** Частичное отображение [pm] задаёт действие на внешнем имени [b]:
    при [Some c] оно переименовывается в [c], при [None] вставляется
    терм [w]. Под квантором [lift_pmap] сохраняет имя самого квантора,
    которое внутри тела обозначается [None]. *)
Fixpoint pure_open_goal {B C : Type} (pm : B -> option C) (w : runtime_term)
    (g : goal B) : goal C :=
  (match g in goal B0 return (B0 -> option C) -> goal C with
  | GAtom p t => fun f => GAtom p (rename_open_term f w t)
  | GEq a b => fun f => GEq (rename_open_term f w a)
      (rename_open_term f w b)
  | GTrue => fun _ => GTrue
  | GFalse => fun _ => GFalse
  | GAnd a b => fun f => GAnd (pure_open_goal f w a) (pure_open_goal f w b)
  | GOr a b => fun f => GOr (pure_open_goal f w a) (pure_open_goal f w b)
  | GExists a => fun f => GExists
      (pure_open_goal (lift_pmap f) w a)
  | GForall a => fun f => GForall
      (pure_open_goal (lift_pmap f) w a)
  | GImplies d a => fun f =>
      GImplies (pure_open_clause f w d) (pure_open_goal f w a)
  end) pm
(** То же открытие для программных формул, в том числе для голов правил. *)
with pure_open_clause {B C : Type} (pm : B -> option C) (w : runtime_term)
    (d : clause B) : clause C :=
  (match d in clause B0 return (B0 -> option C) -> clause C with
  | DAtom p t => fun f => DAtom p (rename_open_term f w t)
  | DImplies g p t => fun f => DImplies (pure_open_goal f w g) p
      (rename_open_term f w t)
  | DForall d => fun f => DForall
      (pure_open_clause (lift_pmap f) w d)
  | DAnd a b => fun f => DAnd (pure_open_clause f w a) (pure_open_clause f w b)
  end) pm.

(** Открытие сохраняет корректность обеих категорий формул, если вставляемый
    свидетель допустим. Взаимная индукция по формулам использует сохранение
    корректности при открытии терма и не ограничивает форму формулы. *)
Lemma pure_open_wf :
  (forall B (g : goal B), forall (C : Type) (pm : B -> option C) w n l,
    runtime_term_wf n l w -> goal_wf n l g -> goal_wf n l (pure_open_goal pm w g)) /\
  (forall B (d : clause B), forall (C : Type) (pm : B -> option C) w n l,
    runtime_term_wf n l w -> clause_wf n l d ->
    clause_wf n l (pure_open_clause pm w d)).
Proof.
  apply formula_mutual_ind; intros; simpl in *; try tauto;
    try solve [eapply rename_open_term_wf; eauto];
    try solve [intuition eauto using rename_open_term_wf].
Qed.

(** Открытие, сохраняющее каждое связанное имя, тождественно на формулах.
    Поточечное условие остаётся верным после поднятия под квантор.
    После индукции по термам применяется взаимная индукция по формулам. *)
Lemma pure_open_identity :
  (forall B (a : goal B), forall (f : B -> option B) w,
    (forall b, f b = Some b) -> pure_open_goal f w a = a) /\
  (forall B (d : clause B), forall (f : B -> option B) w,
    (forall b, f b = Some b) -> pure_open_clause f w d = d).
Proof.
  assert (T : forall B (t : term B) (f : B -> option B) w,
    (forall b, f b = Some b) ->
    rename_open_term f w t = t).
  { unfold rename_open_term, subst_binders_term.
    intros B t. induction t; intros f w A; simpl; try reflexivity.
    - now rewrite A.
    - now rewrite IHt1, IHt2.
  }
  apply formula_mutual_ind; intros; simpl.
  - f_equal. now apply T.
  - f_equal; now apply T.
  - reflexivity.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal. apply H. intros [b|]; simpl; [now rewrite H0|reflexivity].
  - f_equal. apply H. intros [b|]; simpl; [now rewrite H0|reflexivity].
  - f_equal; auto.
  - f_equal. now apply T.
  - f_equal; [auto|now apply T].
  - f_equal. apply H. intros [b|]; simpl; [now rewrite H0|reflexivity].
  - f_equal; auto.
Qed.

(** Первый свидетель относится к внешнему квантору, остальные — к
    следующим кванторам по порядку. Рекурсия сначала обрабатывает тело
    со списком оставшихся свидетелей; если кванторов не хватает,
    результатом будет [None]. *)
Fixpoint pure_open_many (ws : list runtime_term) {B : Type}
    (d : clause B) : option (clause B) :=
  match ws with
  | [] => Some d
  | w :: rest =>
      (match d in clause X return option (clause X) with
       | DForall body =>
           option_map (pure_open_clause (fun b => b) w)
             (pure_open_many rest body)
       | _ => None
       end)
  end.

(** Естественность открытия относительно переименования связанных имён
    взаимно для целей и программных формул; под кванторами согласование
    поднимается поточечно. Взаимная индукция использует
    [TermBinders.open_renamed_binders_term] для термов. *)
Lemma pure_open_rename_formulas :
  (forall B (a : goal B), forall (C D E : Type) (f : B -> C) (k : D -> E)
    (g : C -> option E) (h : B -> option D) w,
    (forall b, g (f b) = option_map k (h b)) ->
    pure_open_goal g w (rename_binders_goal f a) =
    rename_binders_goal k (pure_open_goal h w a)) /\
  (forall B (d : clause B), forall (C D E : Type) (f : B -> C) (k : D -> E)
    (g : C -> option E) (h : B -> option D) w,
    (forall b, g (f b) = option_map k (h b)) ->
    pure_open_clause g w (rename_binders_clause f d) =
    rename_binders_clause k (pure_open_clause h w d)).
Proof.
  apply formula_mutual_ind; intros; simpl.
  - f_equal. now apply open_renamed_binders_term.
  - f_equal; now apply open_renamed_binders_term.
  - reflexivity.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal. apply H. intros [b|]; simpl; [rewrite H0; destruct (h b)|];
      reflexivity.
  - f_equal. apply H. intros [b|]; simpl; [rewrite H0; destruct (h b)|];
      reflexivity.
  - f_equal; auto.
  - f_equal. now apply open_renamed_binders_term.
  - f_equal; [now apply H|now apply open_renamed_binders_term].
  - f_equal. apply H. intros [b|]; simpl; [rewrite H0; destruct (h b)|];
      reflexivity.
  - f_equal; auto.
Qed.
