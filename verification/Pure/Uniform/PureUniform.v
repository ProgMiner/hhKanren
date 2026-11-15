From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas.
Require Export Pure.PureSemantics.

(** * Равномерные выводы и семантика секвенций

    Между общезначимостью и конкретным алгоритмом поиска вводится независимая
    система конечных выводов. Она разбирает неатомарную цель по её главной
    связке, а для атома выбирает программную формулу и переходит к обратному
    выводу. Свидетели здесь задаются явно; работа унификатора и планировщика
    не входит в определение. *)

(** Взаимные отношения представляют правые правила цели и сфокусированный
    обратный вывод выбранной программной формулы. Равенство проверяется
    синтаксически после раскрытия окружения, а не посредством модели.
    Для [forall] числовая граница гарантирует свежесть параметра во всей
    секвенции; новая eigen-переменная имеет следующий уровень. Истина не
    требует посылок, конъюнкция требует обеих частей, дизъюнкция — одной;
    для существования выбирается допустимый runtime-терм. Импликация добавляет
    замыкание в контекст, а атом запускает обратный вывод по одному замыканию. *)
Inductive uniform : nat -> nat -> context -> forall B,
    environment B -> goal B -> Prop :=
| U_true : forall n l d B (e : environment B),
    uniform n l d B e GTrue
| U_eq : forall n l d B (e : environment B) a b,
    instantiate e a = instantiate e b -> uniform n l d B e (GEq a b)
| U_and : forall n l d B (e : environment B) a b,
    uniform n l d B e a -> uniform n l d B e b ->
    uniform n l d B e (GAnd a b)
| U_or_l : forall n l d B (e : environment B) a b,
    uniform n l d B e a -> uniform n l d B e (GOr a b)
| U_or_r : forall n l d B (e : environment B) a b,
    uniform n l d B e b -> uniform n l d B e (GOr a b)
| U_exists : forall n l d B (e : environment B) g t,
    proof_term n l t ->
    uniform n l d (option B) (extend_environment t e) g ->
    uniform n l d B e (GExists g)
| U_forall : forall n l d B (e : environment B) g,
    context_wf n l d -> environment_wf n l e -> goal_wf n l (GForall g) ->
    uniform (S n) (S l) d (option B)
      (extend_environment (EVar (n, S l)) e) g ->
    uniform n l d B e (GForall g)
| U_implies : forall n l d B (e : environment B) c g,
    uniform n l ({| closure_binders := B; closure_clause := c;
                     closure_env := e |} :: d) B e g ->
    uniform n l d B e (GImplies c g)
| U_atom : forall n l d B (e : environment B) p t c,
    In c d -> uniform_back n l d (closure_binders c) (closure_env c)
      (closure_clause c) p (instantiate e t) ->
    uniform n l d B e (GAtom p t)
(** Обратная цепочка выбирает конъюнкт, специализирует всеобщую программу
    допустимым термом или использует факт/правило с совпадающей головой. *)
with uniform_back : nat -> nat -> context -> forall B,
    environment B -> clause B -> nat -> runtime_term -> Prop :=
| UB_fact : forall n l d B (e : environment B) p h t,
    instantiate e h = t -> uniform_back n l d B e (DAtom p h) p t
| UB_rule : forall n l d B (e : environment B) g p h t,
    instantiate e h = t -> uniform n l d B e g ->
    uniform_back n l d B e (DImplies g p h) p t
| UB_and_l : forall n l d B (e : environment B) a b p t,
    uniform_back n l d B e a p t ->
    uniform_back n l d B e (DAnd a b) p t
| UB_and_r : forall n l d B (e : environment B) a b p t,
    uniform_back n l d B e b p t ->
    uniform_back n l d B e (DAnd a b) p t
| UB_forall : forall n l d B (e : environment B) c p t witness,
    proof_term n l witness ->
    uniform_back n l d (option B) (extend_environment witness e) c p t ->
    uniform_back n l d B e (DForall c) p t.

(** Для runtime-терма ограничения вывода дают корректность как терма формулы. *)
Lemma herbrand_runtime_formula_wf : forall t n l,
    proof_term n l t -> formula_term_wf n l t.
Proof.
  induction t as [x|x|x|c|a IH b IH']; intros n l [I S]; simpl in *.
  - split; [unfold ids_below in I; apply I; simpl; auto|exact S].
  - split; [unfold ids_below in I; apply I; simpl; auto|exact S].
  - destruct x.
  - exact S.
  - apply ids_below_pair in I as [A B0]. destruct S as [C D].
    split; [exact (IH n l (conj A C))|exact (IH' n l (conj B0 D))].
Qed.

(** Атомарный равномерный вывод содержит выбранное замыкание и обратную
    цепочку с тем же раскрытым аргументом. *)
Lemma herbrand_uniform_atomic_back : forall n l d B (e : environment B) g,
    uniform n l d B e g ->
    match g in goal C return environment C -> Prop with
    | GAtom p t => fun e0 => exists c, In c d /\
        uniform_back n l d (closure_binders c) (closure_env c)
          (closure_clause c) p (instantiate e0 t)
    | _ => fun _ => True
    end e.
Proof.
  intros n l d B e g D. destruct D; simpl; eauto.
Qed.
