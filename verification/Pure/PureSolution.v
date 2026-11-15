From Stdlib Require Import List.
Import ListNotations.
Require Export Terms Pure.PureFormulas.

(** * Решения и формулы

    Решение сопоставляет логическим переменным runtime-термы. Его необходимо
    применять согласованно не только к цели, но и к программным формулам и
    лексическим окружениям: иначе общие переменные секвенции потеряют связь.
    Следующая взаимная рекурсия действует также под связками и кванторами,
    не подменяя связанные переменные. *)
Fixpoint solution_goal {B} (rho : variable -> runtime_term) (g : goal B)
    : goal B :=
  match g with
  | GAtom p t => GAtom p (solution_term rho t)
  | GEq a b => GEq (solution_term rho a) (solution_term rho b)
  | GTrue => GTrue
  | GFalse => GFalse
  | GAnd a b => GAnd (solution_goal rho a) (solution_goal rho b)
  | GOr a b => GOr (solution_goal rho a) (solution_goal rho b)
  | GExists a => GExists (solution_goal rho a)
  | GForall a => GForall (solution_goal rho a)
  | GImplies c a => GImplies (solution_clause rho c) (solution_goal rho a)
  end
(** Программные формулы преобразуются вместе с телами и головами правил. *)
with solution_clause {B} (rho : variable -> runtime_term) (c : clause B)
    : clause B :=
  match c with
  | DAtom p t => DAtom p (solution_term rho t)
  | DImplies g p t => DImplies (solution_goal rho g) p (solution_term rho t)
  | DForall a => DForall (solution_clause rho a)
  | DAnd a b => DAnd (solution_clause rho a) (solution_clause rho b)
  end.

(** Замыкание сохраняет свой тип связанных имён при преобразовании. *)
Definition solution_closure (rho : variable -> runtime_term) (c : closure)
    : closure :=
  {| closure_binders := closure_binders c;
     closure_clause := solution_clause rho (closure_clause c);
     closure_env := solution_environment rho (closure_env c) |}.

(** Контекст преобразуется поэлементно, сохраняя порядок и повторения. *)
Definition solution_context (rho : variable -> runtime_term) (d : context)
    : context := map (solution_closure rho) d.

(** На ограниченном исходном терме совпадающие ниже границы решения дают
    буквально одинаковый преобразованный терм, без ограничений на образы. *)
Lemma solution_term_same_below : forall B (t : term B) n l rho q,
    formula_term_wf n l t -> same_below n rho q ->
    solution_term rho t = solution_term q t.
Proof.
  intros B t; induction t; intros bound level rho q W S; simpl in *;
    try reflexivity.
  - now rewrite (S v (proj1 W)).
  - destruct W as [A B0]. now rewrite (IHt1 bound level rho q A S),
      (IHt2 bound level rho q B0 S).
Qed.

(** Равенство распространяется на цели и программы, включая вложенные
    кванторы и локальные программы; ограничивается исходный синтаксис. *)
Lemma solution_formulas_same_below :
  (forall B (g : goal B) n l rho q,
    goal_wf n l g -> same_below n rho q ->
    solution_goal rho g = solution_goal q g) /\
  (forall B (c : clause B) n l rho q,
    clause_wf n l c -> same_below n rho q ->
    solution_clause rho c = solution_clause q c).
Proof.
  apply formula_mutual_ind; simpl; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    f_equal; eauto using solution_term_same_below.
Qed.

(** Значения ограниченного исходного окружения совпадают поточечно после
    подстановки; равенство функций не требуется. *)
Lemma solution_environment_same_below : forall B (e : environment B) n l rho q,
    environment_wf n l e -> same_below n rho q ->
    forall x, solution_environment rho e x = solution_environment q e x.
Proof.
  intros B e n l rho q W S x. apply instance_same_below with (n := n).
  - exact (proj1 (W x)).
  - exact S.
Qed.
