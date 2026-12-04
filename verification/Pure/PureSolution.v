From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Terms Pure.PureFormulas.
Require TermBinders.

(** * Решения и формулы

    Решение сопоставляет логическим переменным термы без связанных
    имён. Во всей секвенции используется одна подстановка: так
    совпадающие имена в цели, программных формулах и лексических
    окружениях получают одинаковые образы. *)

(** Сокращение для термового закона о корректности подстановки на
    расширенной границе. *)
Notation open_rectangle_solution_term_wf :=
  TermBinders.open_rectangle_solution_term_wf (only parsing).

(** Подстановка в цель действует под связками и кванторами, не меняя
    связанные и eigen-имена. *)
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

(** Тождественное решение не меняет цели и программные формулы. *)
Lemma solution_formula_identity :
    (forall B (g : goal B), solution_goal (fun x => LVar x) g = g) /\
    (forall B (c : clause B), solution_clause (fun x => LVar x) c = c).
Proof.
  apply formula_mutual_ind; simpl; intros;
    rewrite ?solution_term_identity; congruence.
Qed.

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
  intros B e n l rho q W S x. apply subst_logical_same_below with (n := n).
  - exact (proj1 (W x)).
  - exact S.
Qed.

(** ** Корректность формул после применения решения

    Граница образов берётся по прямоугольнику исходных имён. Корректность
    термов и окружений установлена в [TermBinders] и [PureFormulas];
    здесь распространяем её на формулы и контекст. *)

(** Одновременная подстановка корректна во всей цели и программной формуле,
    в том числе под кванторами и локальными правилами. *)
Lemma open_rectangle_solution_formulas_wf :
  (forall B (g : goal B) n level rho,
    scoped_instance rho -> goal_wf n level g ->
    goal_wf (open_rectangle_bound n level rho) level (solution_goal rho g)) /\
  (forall B (c : clause B) n level rho,
    scoped_instance rho -> clause_wf n level c ->
    clause_wf (open_rectangle_bound n level rho) level
      (solution_clause rho c)).
Proof.
  apply formula_mutual_ind; simpl; intros;
    intuition eauto using TermBinders.open_rectangle_solution_term_wf.
Qed.

(** Весь контекст после применения решения корректен на общей границе;
    порядок и совместное использование переменных замыканий сохраняются. *)
Lemma open_rectangle_solution_context_wf : forall d n level rho,
    scoped_instance rho -> context_wf n level d ->
    context_wf (open_rectangle_bound n level rho) level
      (solution_context rho d).
Proof.
  intros d n level rho SC W. unfold solution_context, context_wf in *.
  apply Forall_forall. intros c InC. apply in_map_iff in InC.
  destruct InC as [[B p e] [<- InD]].
  apply Forall_forall with (x :=
    {| closure_binders := B; closure_clause := p; closure_env := e |}) in W;
    [|exact InD].
  destruct W as [E P]. unfold closure_wf, solution_closure; simpl in *.
  split; [eapply open_rectangle_solution_environment_wf|
    eapply (proj2 open_rectangle_solution_formulas_wf)]; eauto.
Qed.
