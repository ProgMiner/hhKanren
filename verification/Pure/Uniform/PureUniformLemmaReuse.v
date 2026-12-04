From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Export Pure.Uniform.PureUniformCut.

(** * Атомарные выводы и головы фактов

    При контракции удалённое вхождение замыкания заменяется его копией.
    Что требуется, если такой копии нет? Атомарный вывод всё равно должен
    выбрать замыкание из оставшегося контекста. Для факта этот выбор можно
    проанализировать точно: обратная цепочка определяет и предикат, и
    раскрытый аргумент головы. Эти наблюдения используются при разборе
    производных формул в [RuleDerivedTelescope]. Само устранение замыкания,
    отличного от своих возможных замен, потребует отдельной атомарной
    предпосылки; её роль объясняется в следующем разделе о сечении. *)

(** Всякий вывод атомарной цели свидетельствует о наличии хотя бы одного
    замыкания в контексте: такое замыкание выбирает правило [U_atom]. *)

Lemma uniform_atom_requires_member :
  forall n l (d : context) B (e : environment B) p (t : term B),
    uniform n l d B e (GAtom p t) -> exists c, In c d.
Proof.
  intros n l d B e p t U.
  apply uniform_atom_inv in U.
  destruct U as [c [I _]]. eauto.
Qed.

(** Следствие: в пустом контексте атомарная цель не выводима ни при каких
    границах, уровне и окружении. Поэтому атомарный перенос для сечения
    не может выполняться, если удалённое замыкание даёт обратную цепочку
    уже в пустом оставшемся контексте: [U_atom] нечего выбрать. *)
Corollary uniform_atom_empty_context :
  forall n l B (e : environment B) p (t : term B),
    ~ uniform n l [] B e (GAtom p t).
Proof.
  intros n l B e p t U.
  destruct (uniform_atom_requires_member n l [] B e p t U) as [c I].
  destruct I.
Qed.

(** ** Обращение обратной цепочки для факта

    Для [DAtom] применимо только правило [UB_fact]. В первой формулировке
    зависимое сопоставление выделяет равенство аргументов во всех цепочках,
    которые начинаются с факта, не вводя равенств типов. *)

Lemma uniform_back_fact_observation : forall n l d B (e : environment B)
    (g : clause B) p t,
    uniform_back n l d B e g p t ->
    match g in clause C return environment C -> Prop with
    | DAtom q h => fun e0 => apply_bound_env e0 h = t
    | _ => fun _ => True
    end e.
Proof. intros n l d B e g p t U. destruct U; simpl; auto. Qed.

(** Аргумент цели обратной цепочки по факту равен раскрытому аргументу
    его головы. *)
Lemma uniform_back_fact_head : forall n l d B (e : environment B)
    q (h : term B) p t,
    uniform_back n l d B e (DAtom q h) p t -> apply_bound_env e h = t.
Proof.
  intros n l d B e q h p t U.
  exact (uniform_back_fact_observation n l d B e (DAtom q h) p t U).
Qed.

(** Предикат атома в обратной цепочке факта совпадает с предикатом головы:
    единственное правило для [DAtom] — [UB_fact]. Формула запоминается
    переменной, чтобы обойтись без зависимой инверсии по индексам. *)
Lemma uniform_back_fact_pred : forall n l d B (e : environment B)
    q (h : term B) p t,
    uniform_back n l d B e (DAtom q h) p t -> p = q.
Proof.
  intros n l d B e q h p t U.
  remember (DAtom q h) as cl eqn:E.
  destruct U; simpl in *; try discriminate.
  (* остаётся [UB_fact]: из равенства формул следует равенство предикатов *)
  injection E as Ep _.
  exact Ep.
Qed.
