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

(** Переименование связанных имён цели с учётом вложенных кванторов. *)
Fixpoint guard_rename_goal {B C} (f : B -> C) (g : goal B) : goal C :=
  (match g in goal B return (B -> C) -> goal C with
  | GAtom p t => fun f => GAtom p (guard_rename_term f t)
  | GEq t u => fun f => GEq (guard_rename_term f t) (guard_rename_term f u)
  | GTrue => fun _ => GTrue
  | GFalse => fun _ => GFalse
  | GAnd g h => fun f => GAnd (guard_rename_goal f g) (guard_rename_goal f h)
  | GOr g h => fun f => GOr (guard_rename_goal f g) (guard_rename_goal f h)
  | GExists g => fun f => GExists (guard_rename_goal (guard_lift f) g)
  | GForall g => fun f => GForall (guard_rename_goal (guard_lift f) g)
  | GImplies d g => fun f => GImplies (guard_rename_clause f d)
                                (guard_rename_goal f g)
  end) f
(** Переименование связанных имён программной формулы. *)
with guard_rename_clause {B C} (f : B -> C) (d : clause B) : clause C :=
  (match d in clause B return (B -> C) -> clause C with
  | DAtom p t => fun f => DAtom p (guard_rename_term f t)
  | DImplies g p t => fun f => DImplies (guard_rename_goal f g) p
                                    (guard_rename_term f t)
  | DForall d => fun f => DForall (guard_rename_clause (guard_lift f) d)
  | DAnd d e => fun f => DAnd (guard_rename_clause f d) (guard_rename_clause f e)
  end) f.

(** Корректность цели и программы не зависит от имён связанных переменных. *)
Lemma guard_rename_formulas_wf :
  (forall B (g : goal B) C (f : B -> C) n l,
      goal_wf n l (guard_rename_goal f g) <-> goal_wf n l g) /\
  (forall B (d : clause B) C (f : B -> C) n l,
      clause_wf n l (guard_rename_clause f d) <-> clause_wf n l d).
Proof.
  apply formula_mutual_ind; cbn [guard_rename_goal guard_rename_clause
    goal_wf clause_wf]; intros; try tauto;
    repeat rewrite guard_rename_term_wf; firstorder.
  all: first [solve [eapply H; eassumption] |
              solve [eapply H0; eassumption]].
Qed.

(** Открытие связанных имён чистой цели частичным отображением. Лист
    [None] заменяется данным runtime-термом; под квантором отображение
    поднимается существующей операцией [lift_pmap]. Взаимное определение
    одновременно открывает цели и программные формулы. *)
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
    proof_term n l w -> goal_wf n l g -> goal_wf n l (pure_open_goal pm w g)) /\
  (forall B (d : clause B), forall (C : Type) (pm : B -> option C) w n l,
    proof_term n l w -> clause_wf n l d ->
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
  { intros B t. induction t; intros f w A; simpl; try reflexivity.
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

(** Последовательное открытие внешних кванторов фактическими свидетелями.
    Сначала открывается оставшийся внутренний телескоп в расширенном типе
    имён, после чего снимается внешний слой; это сохраняет порядок и не
    предполагает перестановочности подстановок. *)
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
    поднимается поточечно. Взаимная индукция сводит атомарные случаи к
    предыдущей лемме, а кванторы — к разбору поднятого отображения. *)
Lemma pure_open_rename_formulas :
  (forall B (a : goal B), forall (C D E : Type) (f : B -> C) (k : D -> E)
    (g : C -> option E) (h : B -> option D) w,
    (forall b, g (f b) = option_map k (h b)) ->
    pure_open_goal g w (guard_rename_goal f a) =
    guard_rename_goal k (pure_open_goal h w a)) /\
  (forall B (d : clause B), forall (C D E : Type) (f : B -> C) (k : D -> E)
    (g : C -> option E) (h : B -> option D) w,
    (forall b, g (f b) = option_map k (h b)) ->
    pure_open_clause g w (guard_rename_clause f d) =
    guard_rename_clause k (pure_open_clause h w d)).
Proof.
  apply formula_mutual_ind; intros; simpl.
  - f_equal. now apply pure_open_rename_term.
  - f_equal; now apply pure_open_rename_term.
  - reflexivity.
  - reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal. apply H. intros [b|]; simpl; [rewrite H0; destruct (h b)|];
      reflexivity.
  - f_equal. apply H. intros [b|]; simpl; [rewrite H0; destruct (h b)|];
      reflexivity.
  - f_equal; auto.
  - f_equal. now apply pure_open_rename_term.
  - f_equal; [now apply H|now apply pure_open_rename_term].
  - f_equal. apply H. intros [b|]; simpl; [rewrite H0; destruct (h b)|];
      reflexivity.
  - f_equal; auto.
Qed.
