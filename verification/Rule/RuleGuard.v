Require Import Pure.PureFormulas.
Require TermBinders Pure.PureBinding.

(** * Компиляция условия в чистую программную формулу

    Под квантором старые связанные имена отображаются через [Some]; новое
    имя [None] при этом не захватывает переменные исходного условия. *)

(** Переименование листьев охраны выполняется на уровне термов. *)
Notation guard_lift :=
  TermBinders.guard_lift (only parsing).
Notation guard_rename_term :=
  TermBinders.guard_rename_term (only parsing).
Notation guard_rename_term_wf :=
  TermBinders.guard_rename_term_wf (only parsing).

(** Для чистых формул используется то же переименование под связующими. *)
Notation guard_rename_goal :=
  PureBinding.guard_rename_goal (only parsing).
Notation guard_rename_clause :=
  PureBinding.guard_rename_clause (only parsing).
Notation guard_rename_formulas_wf :=
  PureBinding.guard_rename_formulas_wf (only parsing).

(** Охрана добавляет условие ко всем атомарным головам программной формулы:
    у факта оно становится телом, у правила соединяется с прежним телом.
    Конъюнкция обходится по частям, а под квантором условие переименовывается,
    чтобы новое связанное имя не захватило старые. *)
Fixpoint pure_guard {B} (a : goal B) (d : clause B) : clause B :=
  (match d in clause B return goal B -> clause B with
  | DAtom p t => fun a => DImplies a p t
  | DImplies b p t => fun a => DImplies (GAnd a b) p t
  | DForall body => fun a => DForall (pure_guard (guard_rename_goal Some a) body)
  | DAnd d e => fun a => DAnd (pure_guard a d) (pure_guard a e)
  end) a.

(** Если условие и исходная программная формула корректны, результат тоже
    корректен. Индукция по формуле использует сохранение корректности при
    переименовании под квантором. *)
Theorem pure_guard_wf : forall B (d : clause B) (a : goal B) n l,
    goal_wf n l a -> clause_wf n l d -> clause_wf n l (pure_guard a d).
Proof.
  intros B d; induction d; intros a nn ll A D; simpl in *; try tauto.
  - apply IHd; auto. apply (proj2 (proj1 guard_rename_formulas_wf
      _ a _ (@Some B) nn ll)); exact A.
  - destruct D; split; auto.
Qed.
