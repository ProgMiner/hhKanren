From Stdlib Require Import List.
Import ListNotations.
Require Import HM.Declarative.HMDeclarativeSyntax.

(** * Декларативная типизация HM

    Это самостоятельное синтаксическое суждение: оно не предполагает
    существование вывода FOHH, принципиального типа или алгоритма W.
    Построение и обратное отражение равномерного вывода доказываются
    независимо от определения этого суждения. *)

(** Индекс переменной выбирает схему, которая затем независимо
    инстанцируется; параметр лямбды связывается мономорфно. Правая часть
    нерекурсивного [let] обязательно типизируется в исходном окружении,
    после чего её произвольный выведенный тип обобщается в этом окружении. *)
Inductive hm_has_type : hm_env -> hm_expr -> hm_type -> Prop :=
| HT_Var : forall g x s t,
    nth_error g x = Some s ->
    instance s t ->
    hm_has_type g (EVar x) t
| HT_Int : forall g, hm_has_type g EInt TInt
| HT_Bool : forall g, hm_has_type g EBool TBool
| HT_Lam : forall g e a b,
    hm_has_type (mono a :: g) e b ->
    hm_has_type g (ELam e) (TArrow a b)
| HT_App : forall g f e a b,
    hm_has_type g f (TArrow a b) ->
    hm_has_type g e a ->
    hm_has_type g (EApp f e) b
| HT_Pair : forall g e1 e2 a b,
    hm_has_type g e1 a ->
    hm_has_type g e2 b ->
    hm_has_type g (EPair e1 e2) (TPair a b)
| HT_Let : forall g rhs body a b,
    hm_has_type g rhs a ->
    hm_has_type (Gen g a :: g) body b ->
    hm_has_type g (ELet rhs body) b.

(** Любой типизируемый индекс относится к окружению его связываний. *)
Lemma hm_decl_typing_scoped : forall g e t,
  hm_has_type g e t -> hm_decl_expr_scoped (length g) e.
Proof.
  intros g e t D. induction D; simpl in *; auto.
  apply nth_error_Some. congruence.
Qed.
