From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Pure.Uniform.PureUniform.
Require Pure.PureFormulas Rule.RuleFormulas Rule.MatchingSyntax.RuleMatchingSyntax.

Module RF := RuleFormulas.
Module PF := PureFormulas.
Module MS := RuleMatchingSyntax.

(** * Успех запроса не гарантирует достаточность производной *)

(** Конкретная производная: замыкание единственного факта [1(0)]. *)
Definition counterexample_derived : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DAtom 1 (Cst 0);
     PF.closure_env := closed_environment |}.

(** Одного конкретного факта недостаточно для другого экземпляра цели. *)
Lemma counterexample_specific_fact :
  ~ uniform 0 0 [counterexample_derived] Empty_set closed_environment
      (PF.GAtom 1 (Cst 1)).
Proof.
  intro U.
  pose proof (herbrand_uniform_atomic_back _ _ _ _ _ _ U) as H.
  simpl in H. destruct H as [c [[E|[]] Back]].
  subst c. unfold counterexample_derived in Back. simpl in Back.
  inversion Back; subst.
  destruct h; simpl in H5; try discriminate.
  injection H5 as N. subst n.
  pose proof (f_equal
    (fun z : {A : Type & term A} =>
      match projT2 z with Cst k => k | _ => 2 end) H6) as E.
  discriminate E.
Qed.

(** Универсальный закон: для связанной переменной [BVar] из [0(X)]
    следует [1(X)], в частности при экземпляре [1]. *)
Definition counterexample_law : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause :=
       PF.DForall (PF.DImplies (PF.GAtom 0 (BVar None)) 1 (BVar None));
     PF.closure_env := closed_environment |}.

(** Программный факт, нужный другому экземпляру закона. *)
Definition counterexample_input : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DAtom 0 (Cst 1);
     PF.closure_env := closed_environment |}.

(** Факт для успешного запроса [0(0)]. *)
Definition counterexample_query_fact : PF.closure :=
  {| PF.closure_binders := Empty_set;
     PF.closure_clause := PF.DAtom 0 (Cst 0);
     PF.closure_env := closed_environment |}.

(** Запрос выводится из исходной программы. *)
Lemma counterexample_query_succeeds :
  uniform 0 0 [counterexample_query_fact; counterexample_input]
    Empty_set closed_environment (PF.GAtom 0 (Cst 0)).
Proof.
  eapply U_atom with (c := counterexample_query_fact); [now left|].
  unfold counterexample_query_fact; simpl. apply UB_fact. reflexivity.
Qed.

(** Сопоставление образца [0(X)] с запросом [0(0)] успешно и связывает
    выделенную переменную с нулём. *)
Lemma counterexample_match_succeeds :
  MS.match_goal_full closed_environment
    (fun x : Empty_set => match x with end) [(0, 0)]
    (RF.GAtom 0 (LVar (0, 0))) (RF.GAtom 0 (Cst 0)) StoreImpl.empty =
  Some (StoreImpl.set (0, 0) (Cst 0) StoreImpl.empty).
Proof.
  unfold MS.match_goal_full, MS.build_gpair, MS.match_gpair, MS.env_opening.
  cbn. rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** Другой экземпляр действительно выводим из закона и факта. *)
Lemma counterexample_law_applies :
  uniform 0 0 [counterexample_law; counterexample_query_fact;
    counterexample_input]
    Empty_set closed_environment (PF.GAtom 1 (Cst 1)).
Proof.
  eapply U_atom with (c := counterexample_law); [now left|].
  unfold counterexample_law; simpl.
  eapply UB_forall with (witness := Cst 1).
  - split; [intros i H; contradiction|exact I].
  - eapply UB_rule; [reflexivity|].
    eapply U_atom with (c := counterexample_input);
      [now right; right; left|].
    unfold counterexample_input; simpl. apply UB_fact. reflexivity.
Qed.

(** Даже вместе с обоими фактами исходной программы производная [1(0)]
    не позволяет получить [1(1)]. Вместе с предыдущими леммами это показывает,
    почему успех запроса и сопоставления не заменяет гипотезу достаточности
    продолжения: исходный закон допускает нужный другой экземпляр. *)
Lemma counterexample_derived_insufficient :
  ~ uniform 0 0 [counterexample_derived; counterexample_query_fact;
      counterexample_input]
      Empty_set closed_environment (PF.GAtom 1 (Cst 1)).
Proof.
  intro U.
  pose proof (herbrand_uniform_atomic_back _ _ _ _ _ _ U) as H.
  simpl in H. destruct H as [c [[E|[E|[E|[]]]] Back]]; subst c.
  - unfold counterexample_derived in Back. simpl in Back.
    inversion Back; subst.
    destruct h; simpl in H5; try discriminate.
    injection H5 as N. subst n.
    pose proof (f_equal
      (fun z : {A : Type & term A} =>
        match projT2 z with Cst k => k | _ => 2 end) H6) as E.
    discriminate E.
  - unfold counterexample_query_fact in Back. simpl in Back.
    inversion Back.
  - unfold counterexample_input in Back. simpl in Back.
    inversion Back.
Qed.
