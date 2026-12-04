From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas Pure.PureSemantics
  Pure.Uniform.PureUniform.

(** * Границы прямого переноса классического аргумента

    Здесь не предполагается полнота и не утверждается её эквивалентность
    какому-либо метапринципу. Контрмодель относится только к буквальному
    представлению отрицания отдельной программной формулой. *)

(** Одномировая модель с единственным элементом и истинными атомами. *)
Definition all_atoms_model : kripke_model.
Proof.
  refine {| world := unit; future := fun _ _ => True;
            individual := unit; domain := fun _ _ => True;
            constant := fun _ => tt; pair := fun _ _ => tt;
            predicate := fun _ _ _ => True |}; intros; auto.
  exists tt; exact I.
Defined.

(** Любая оценка в одноэлементной модели допустима. *)
Lemma all_atoms_valuation_in : forall B (rho : valuation all_atoms_model B),
    valuation_in all_atoms_model tt rho.
Proof. intros; repeat split; intros; exact I. Qed.

(** Все программные формулы истинны, включая правила с произвольной целью
    в теле: их головы в этой модели истинны независимо от тела. *)
Lemma all_atoms_force_clause : forall B (d : clause B)
    (rho : valuation all_atoms_model B),
    forces_clause all_atoms_model tt rho d.
Proof.
  fix IH 2. intros B d; destruct d; intros rho; simpl.
  - exact I.
  - intros; exact I.
  - intros [] x R D. apply IH.
  - split; apply IH.
Qed.

(** Ни одна клауза не может интерпретироваться во всех моделях как
    метаязыковое отрицание данного атома: в модели истинных атомов она
    истинна одновременно с ним. Это не исключает сложные переводы. *)
Theorem no_clause_is_atomic_negation : forall B (d : clause B) p t,
    ~ (forall (M : kripke_model) w (rho : valuation M B),
         valuation_in M w rho ->
         (forces_clause M w rho d <-> ~ forces_goal M w rho (GAtom p t))).
Proof.
  intros B d p t H.
  pose (rho := @Build_valuation all_atoms_model B
    (fun _ => tt) (fun _ => tt) (fun _ => tt)).
  pose proof (proj1 (H all_atoms_model tt rho
    (all_atoms_valuation_in B rho)) (all_atoms_force_clause B d rho)) as N.
  apply N. exact I.
Qed.

(** Вывод дизъюнкции содержит вывод одной из её ветвей. Зависимый разбор
    формулы позволяет получить это без аксиом о равенстве типов. *)
Lemma uniform_disjunction_inversion : forall n l d B (e : environment B) g,
    uniform n l d B e g ->
    (match g in goal B' return environment B' -> Prop with
    | GOr a b => fun e' => uniform n l d _ e' a \/ uniform n l d _ e' b
    | _ => fun _ => True
    end) e.
Proof. intros n l d B e g H; destruct H; simpl; auto. Qed.

(** Полнота в точной формулировке проекта влечёт свойство выбора вывода
    для общезначимой закрытой дизъюнкции. Предпосылка здесь не заменяет
    целевую полноту другим постулатом и не используется как глобальная аксиома. *)
Theorem completeness_gives_uniform_disjunction :
    (forall g, closed_goal g -> binder_closed_goal_valid g ->
      uniform 0 0 [] Empty_set closed_environment g) ->
    forall a b : goal Empty_set,
      closed_goal (GOr a b) -> binder_closed_goal_valid (GOr a b) ->
      uniform 0 0 [] Empty_set closed_environment a \/
      uniform 0 0 [] Empty_set closed_environment b.
Proof.
  intros Complete a b C V.
  exact (uniform_disjunction_inversion _ _ _ _ _ _
    (Complete (GOr a b) C V)).
Qed.

(** Ложная цель не имеет равномерного вывода ни из какого контекста:
    у отношения [uniform] нет правила взрыва. *)
Theorem no_uniform_false : forall n l d B (e : environment B),
    ~ uniform n l d B e GFalse.
Proof. intros n l d B e H; inversion H. Qed.

Print Assumptions all_atoms_force_clause.
Print Assumptions no_clause_is_atomic_negation.
Print Assumptions uniform_disjunction_inversion.
Print Assumptions completeness_gives_uniform_disjunction.
Print Assumptions no_uniform_false.
