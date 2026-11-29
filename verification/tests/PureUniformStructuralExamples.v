From Stdlib Require Import List Arith Lia.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.
Require Export Pure.Uniform.PureUniformObservations.
Require Export Pure.Uniform.PureUniformTransport.

Require Import Pure.Uniform.PureUniformStructural.

(** ** Контрпримеры к наивным формулировкам

    Здесь два отрицательных результата, существенных для дальнейшей работы:
    первый показывает, что ослабление обязано требовать корректности
    добавляемых замыканий, второй — что удаление программной формулы невозможно без
    гипотезы о её избыточности. Третий контрпример, об одновременном
    понижении границы и уровня, находится в конце файла. *)

(** Некорректное замыкание: факт с eigen-переменной, уровень которой
    превышает допустимый уровень [0]. *)
Definition bad_closure : closure :=
  {| closure_binders := Empty_set;
     closure_clause := DAtom 0 (EVar (0, 5));
     closure_env := closed_environment |}.

(** Это замыкание не корректно при границах [0 0]: уровень [5] и
    идентификатор [0] нарушают проверку терма головы. *)
Lemma bad_closure_not_wf : ~ closure_wf 0 0 bad_closure.
Proof.
  intros [_ C]. simpl in C. unfold formula_term_wf in C. simpl in C. lia.
Qed.

(** Контекст из одного такого замыкания некорректен. *)
Lemma bad_context_not_wf : ~ context_wf 0 0 (bad_closure :: []).
Proof.
  intros W. apply Forall_forall with (x := bad_closure) in W;
    [|left; reflexivity].
  exact (bad_closure_not_wf W).
Qed.

(** Наивное ослабление без проверки корректности ложно: цель
    [GForall GTrue] выводима в пустом контексте, но не выводима после
    добавления [bad_closure]. Причина ровно в том, что правило [U_forall]
    обязано проверить [context_wf], а добавленное замыкание некорректно.
    Заметим, что корректность исходной цели здесь не помогает: препятствие
    находится в контексте, а не в цели. *)
Theorem uniform_weakening_without_wf_fails :
  exists (g : goal Empty_set) (c : closure),
    uniform 0 0 [] Empty_set closed_environment g /\
    ~ uniform 0 0 (c :: []) Empty_set closed_environment g.
Proof.
  exists (GForall GTrue), bad_closure. split.
  - apply U_forall.
    + apply Forall_nil.
    + intros x. destruct x.
    + simpl. exact I.
    + apply U_true.
  - intros U.
    pose proof (uniform_forall_premises 0 0 (bad_closure :: []) Empty_set
      closed_environment (GForall GTrue) U) as P.
    exact (bad_context_not_wf (proj1 P)).
Qed.

(** Факт с константой: атом выводим в контексте с этим фактом. *)
Definition unit_fact : closure :=
  {| closure_binders := Empty_set;
     closure_clause := DAtom 0 (Cst 0);
     closure_env := closed_environment |}.

(** Атом [0 (Cst 0)] выводим из [unit_fact]: обратная цепочка раскрывает
    голову факта и совпадает с аргументом цели. *)
Lemma unit_fact_uniform :
    uniform 0 0 [unit_fact] Empty_set closed_environment (GAtom 0 (Cst 0)).
Proof.
  eapply U_atom.
  - left; reflexivity.
  - apply UB_fact. simpl. reflexivity.
Qed.

(** Тот же атом не выводим в пустом контексте: атомарное правило требует
    замыкание в контексте, а он пуст. Это строгий контрпример к «удалению
    программной формулы без условий». *)
Lemma unit_fact_absent :
    ~ uniform 0 0 [] Empty_set closed_environment (GAtom 0 (Cst 0)).
Proof.
  intros U. apply uniform_atom_inv in U. destruct U as [c [I _]].
  destruct I.
Qed.


(** ** Понижение границ: контрпример к забыванию индексов

    Правило [U_forall] переходит к уровню [S l] и вводит там eigen-переменную.
    Естественный вопрос: можно ли забыть увеличение границы и уровня готового
    вывода? Контрпример ниже отвечает отрицательно: свидетель, допустимый
    при [1, 1], не допускается при [0, 0]. Этот результат не опровергает
    отдельно сформулированную подстановку вместо eigen-переменной и сам по
    себе не устанавливает невозможности понижения одного только уровня.

    В этом файле доказана эквивалентность всеобщей цели её eigen-экземпляру
    ([uniform_forall_iff]); инстанцирование программной формулы правилом
    обратной цепочки рассматривается в [Pure.Uniform.PureUniformCut]. *)

(** Терм с границей [0] не может быть eigen-переменной: идентификатор
    любой его переменной должен быть меньше нуля. *)
Lemma ids_below_zero_evar : forall (t : runtime_term) x,
    ids_below 0 t -> t <> EVar x.
Proof.
  intros t x I E. destruct t as [y|y|y|c|a b]; try discriminate.
  (* остаётся случай [EVar y]: граница [0] делает его невозможным *)
  exfalso. assert (H : fst y < 0). { apply (I (fst y)). simpl; auto. }
  lia.
Qed.

(** Цель «существует терм, равный [EVar (0, 1)]» выводима на уровне [1]:
    свидетелем служит сама эта переменная. *)
Lemma eigen_exists_level_one :
    uniform 1 1 [] Empty_set closed_environment
      (GExists (GEq (BVar None) (EVar (0, 1)))).
Proof.
  eapply U_exists with (t := EVar (0, 1)).
  - split.
    + unfold ids_below. simpl. intros i [<-|[]]; lia.
    + simpl. lia.
  - apply U_eq. reflexivity.
Qed.

(** Та же цель не выводима при границе и уровне [0]: любой свидетель при
    границе [0] не содержит переменных, а значит, не может совпасть с
    [EVar (0, 1)]. *)
Lemma eigen_exists_level_zero_absent :
    ~ uniform 0 0 [] Empty_set closed_environment
        (GExists (GEq (BVar None) (EVar (0, 1)))).
Proof.
  intros U. apply uniform_exists_observation in U.
  destruct U as [t [P B]].
  destruct P as [I S].
  apply uniform_equality_observation in B. simpl in B.
  exact (ids_below_zero_evar t (0, 1) I B).
Qed.

(** Отсюда одновременное понижение границы идентификаторов и уровня не
    является общим преобразованием равномерных выводов. Это не утверждение
    о подстановке терма вместо eigen-переменной. *)
Theorem uniform_level_lowering_fails :
  ~ (forall n l (d : context) B (e : environment B) g,
        uniform (S n) (S l) d B e g -> uniform n l d B e g).
Proof.
  intros H.
  apply eigen_exists_level_zero_absent.
  apply (H 0 0 [] Empty_set closed_environment
    (GExists (GEq (BVar None) (EVar (0, 1))))).
  exact eigen_exists_level_one.
Qed.
