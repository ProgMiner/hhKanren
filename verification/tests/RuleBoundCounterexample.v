From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.Uniform.PureUniform
  Pure.PureSolution Pure.Uniform.PureUniformObservations.

(** * Граница имён не является чисто административной

    Этот чистый пример не опровергает полноту [GRule] и не утверждает, что
    он возникает из предпосылок её локального контракта. Он показывает,
    почему из вывода на некоторой достаточной границе нельзя без отдельного
    аргумента просто получить вывод на меньшей: свидетель существования
    также должен укладываться в границу. Здесь [LVar] обозначает логическую
    переменную, а [BVar] под квантором — связанную переменную; после
    раскрытия свидетель является runtime-термом.

    Поэтому при произвольных образах решения недостаточно сохранить одну
    лишь корректность исходной секвенции. Позднее малый мир заменяет модель
    другой для проверки допустимости matching, а широкий ранговый контракт
    допускает отдельную большую границу для исходного целевого решения. *)

(** Свидетель обязан совпасть со свободной логической переменной с
    идентификатором сто. *)
Definition boundary_goal : goal Empty_set :=
  GExists (GEq (BVar None) (LVar (100, 0))).

(** На границе 101 свидетель допустим и цель выводится. *)
Lemma boundary_goal_large :
  uniform 101 0 [] Empty_set closed_environment boundary_goal.
Proof.
  unfold boundary_goal. eapply U_exists with (t := LVar (100, 0)).
  - split; [unfold ids_below; simpl; intros i [E|[]]; subst; lia|simpl; lia].
  - apply U_eq. reflexivity.
Qed.

(** На границе один допустимый свидетель не может содержать идентификатор
    сто. Наблюдение правил существования и равенства вынуждает свидетель
    быть в точности [LVar (100, 0)], что противоречит этой границе. *)
Lemma boundary_goal_not_small :
  ~ uniform 1 0 [] Empty_set closed_environment boundary_goal.
Proof.
  intro U.
  pose proof (uniform_exists_observation _ _ _ _ _ _ U) as Obs.
  unfold boundary_goal in Obs. simpl in Obs.
  destruct Obs as [w [WF Body]].
  pose proof (uniform_equality_observation _ _ _ _ _ _ Body) as Eq.
  simpl in Eq. subst w.
  destruct WF as [Ids _].
  unfold ids_below in Ids. simpl in Ids.
  specialize (Ids 100 (or_introl eq_refl)). lia.
Qed.

(** Исходная формула корректна на малой границе до подстановки. *)
Definition boundary_source : goal Empty_set :=
  GExists (GEq (BVar None) (LVar (0, 0))).

(** Допустимая подстановка может иметь образ со свежим идентификатором,
    далеко выходящим за исходную границу. *)
Definition boundary_solution (x : variable) : runtime_term :=
  if variable_eq_dec x (0, 0) then LVar (100, 0) else LVar x.

(** Исходная цель корректна по именам и уровням. *)
Lemma boundary_source_wf : goal_wf 1 0 boundary_source.
Proof. unfold boundary_source. simpl. lia. Qed.

(** Подстановка соблюдает уровни, хотя её образы не ограничены единицей. *)
Lemma boundary_solution_scoped : scoped_instance boundary_solution.
Proof.
  intros x. unfold boundary_solution.
  destruct (variable_eq_dec x (0, 0)) as [Eq|Ne].
  - subst x. simpl. lia.
  - simpl. lia.
Qed.

(** Применение scoped-подстановки к корректной исходной формуле даёт
    предыдущий пример, в котором малую границу восстановить нельзя.
    Это равенство вычисляется непосредственно; оно не утверждает
    существования вывода исходной цели на малой границе. *)
Lemma boundary_solution_image :
  solution_goal boundary_solution boundary_source = boundary_goal.
Proof. vm_compute. reflexivity. Qed.
