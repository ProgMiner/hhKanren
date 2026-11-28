From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Pure.PureFormulas Pure.Uniform.PureUniform Rule.RuleFormulas
  Rule.RuleTranslation Rule.RuleTranslationContext
  Rule.Preparation.RulePreparationSymbolicGeneralization
  Rule.Search.Completeness.RuleSearchCompletenessSymbolic.
Require Import Rule.Preparation.RulePreparationSymbolic.

Module RF := RuleFormulas.
Module SG := RulePreparationSymbolicGeneralization.
Module RT := RuleTranslation.
Module RSound := RuleTranslationContext.

(** * Расширение контекста меняет конкретную производную

    В обоих случаях используется один и тот же полный matcher и одна
    подстановка решения. Добавляемый факт не участвует в запросе, но его
    поддержка запрещает обобщить переменную запроса. Это контрпример
    стабильности производной при включении контекстов, а не контрпример
    полноте или существованию продуктивного выбора. *)

(** Исходная программа позволяет доказать запрос при любом аргументе. *)
Definition progress_program : RF.context :=
  [{| RF.closure_binders := Empty_set;
      RF.closure_clause := RF.DForall (RF.DAtom 0 (BVar None));
      RF.closure_env := closed_environment |}].

(** Добавляемое локальное замыкание содержит переменную запроса. *)
Definition progress_support : RF.closure :=
  {| RF.closure_binders := Empty_set;
     RF.closure_clause := RF.DAtom 2 (LVar (0, 0));
     RF.closure_env := closed_environment |}.

(** Запрос и закрытые посылка и заключение локального правила. *)
Definition progress_query : RF.goal Empty_set := RF.GAtom 0 (LVar (0, 0)).
(** Посылка связывает аргумент запроса с выделенной переменной. *)
Definition progress_premise : RF.goal (option Empty_set) :=
  RF.GAtom 0 (BVar None).
(** Заключение переносит этот аргумент в другой предикат. *)
Definition progress_conclusion : RF.clause (option Empty_set) :=
  RF.DAtom 1 (BVar None).
(** Результат раскрытия посылки на свежем имени. *)
Definition progress_open_premise : RF.goal Empty_set :=
  RF.GAtom 0 (LVar (1, 0)).
(** Результат раскрытия заключения на том же имени. *)
Definition progress_open_conclusion : RF.clause Empty_set :=
  RF.DAtom 1 (LVar (1, 0)).
(** Фактическое хранилище полного matcher. *)
Definition progress_matching :=
  StoreImpl.set (1, 0) (LVar (0, 0)) StoreImpl.empty.

(** Дополнительная поддержка может быть получена другим реальным вызовом
    [GRule] с истинными запросом и продолжением, без выделенных имён. *)
Lemma progress_support_prepare :
  symbolic_prepare 1 0 (fun x => LVar x) closed_environment
    RF.GTrue 0 RF.GTrue (RF.DAtom 2 (LVar (0, 0))) =
  Some ([], RF.GTrue, RF.DAtom 2 (LVar (0, 0)), StoreImpl.empty).
Proof. reflexivity. Qed.

(** Этот вызов добавляет именно рассмотренное замыкание: свободное имя
    захвачено заключением и не обобщается. *)
Lemma progress_support_derived :
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x StoreImpl.empty) closed_environment
    RF.GTrue RF.GTrue (RF.DAtom 2 (LVar (0, 0))) [] progress_program =
  RF.closure_clause progress_support.
Proof.
  unfold progress_support.
  cbv beta zeta delta [SG.symbolic_derived].
  cbn [SG.RD.sigma_subst_clause solution_term].
  rewrite StoreImpl.lookup_empty. vm_compute. reflexivity.
Qed.

(** Полное сопоставление действительно выдаёт использованное хранилище. *)
Lemma progress_prepare :
  symbolic_prepare 1 0 (fun x => LVar x) closed_environment
    progress_query 1 progress_premise progress_conclusion =
  Some ([(1, 0)], progress_open_premise, progress_open_conclusion,
    progress_matching).
Proof.
  unfold symbolic_prepare, progress_query, progress_premise,
    progress_conclusion, progress_open_premise, progress_open_conclusion,
    progress_matching, symbolic_fresh.
  cbn. rewrite StoreImpl.lookup_empty. reflexivity.
Qed.

(** В исходной программе аргумент закрывается всеобщим квантором. *)
Lemma progress_derived_before :
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x progress_matching) closed_environment
    progress_query progress_open_premise progress_open_conclusion [(1, 0)]
    progress_program = RF.DForall (RF.DAtom 1 (BVar None)).
Proof.
  unfold progress_query, progress_open_premise, progress_open_conclusion,
    progress_matching.
  cbv beta zeta delta [SG.symbolic_derived].
  cbn [filter SG.RD.sigma_subst_clause solution_term].
  repeat rewrite StoreImpl.lookup_set_eq.
  vm_compute. reflexivity.
Qed.

(** В расширенной программе тот же аргумент остаётся свободным. *)
Lemma progress_derived_after :
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x progress_matching) closed_environment
    progress_query progress_open_premise progress_open_conclusion [(1, 0)]
    (progress_support :: progress_program) = RF.DAtom 1 (LVar (0, 0)).
Proof.
  unfold progress_query, progress_open_premise, progress_open_conclusion,
    progress_matching.
  cbv beta zeta delta [SG.symbolic_derived].
  cbn [filter SG.RD.sigma_subst_clause solution_term].
  repeat rewrite StoreImpl.lookup_set_eq.
  vm_compute. reflexivity.
Qed.

(** Обычное включение контекстов не гарантирует равенства производных. *)
Theorem progress_context_extension_changes_derived :
  (forall c, In c progress_program -> In c (progress_support :: progress_program))
  /\
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x progress_matching) closed_environment
    progress_query progress_open_premise progress_open_conclusion [(1, 0)]
    progress_program <>
  SG.symbolic_derived (fun x => LVar x)
    (fun x => StoreImpl.lookup x progress_matching) closed_environment
    progress_query progress_open_premise progress_open_conclusion [(1, 0)]
    (progress_support :: progress_program).
Proof.
  split; [intros c H; now right|].
  rewrite progress_derived_before, progress_derived_after. discriminate.
Qed.

(** Запрос выводится и без нового замыкания: программный факт всеобщий. *)
Lemma progress_query_uniform :
  uniform 1 0 (RSound.translate_context progress_program) Empty_set
    closed_environment (RT.translate_goal progress_query).
Proof.
  eapply U_atom.
  - simpl. left. reflexivity.
  - simpl. eapply UB_forall with (witness := LVar (0, 0)).
    + unfold runtime_wf, proof_term, ids_below. simpl.
      split; [intros i [<-|[]]; auto|auto].
    + apply UB_fact. reflexivity.
Qed.

(** Замыкание полученной до расширения программы. *)
Definition progress_before_closure : PureFormulas.closure :=
  {| PureFormulas.closure_binders := Empty_set;
     PureFormulas.closure_clause :=
       PureFormulas.DForall (PureFormulas.DAtom 1 (BVar None));
     PureFormulas.closure_env := closed_environment |}.

(** Замыкание полученной после расширения программы. *)
Definition progress_after_closure : PureFormulas.closure :=
  {| PureFormulas.closure_binders := Empty_set;
     PureFormulas.closure_clause := PureFormulas.DAtom 1 (LVar (0, 0));
     PureFormulas.closure_env := closed_environment |}.

(** Всеобщая производная позволяет доказать константный экземпляр. *)
Lemma progress_before_proves_constant :
  uniform 1 0 (progress_before_closure ::
    RSound.translate_context progress_program) Empty_set
    closed_environment (PureFormulas.GAtom 1 (Cst 0)).
Proof.
  eapply U_atom with (c := progress_before_closure); [now left|].
  unfold progress_before_closure. simpl.
  eapply UB_forall with (witness := Cst 0).
  - unfold runtime_wf, proof_term, ids_below. simpl.
    split; [intros i []|exact I].
  - apply UB_fact. reflexivity.
Qed.

(** Та же цель не выводится из менее общей производной и расширенного
    контекста: другие две программные головы имеют другие предикаты. *)
(** Наблюдение атомарной головы без инъективности зависимых пар. *)
Lemma progress_back_atom_observation :
  forall n l ctx B (e : environment B) d p t,
  uniform_back n l ctx B e d p t ->
  (match d in PureFormulas.clause B0 return environment B0 -> Prop with
  | PureFormulas.DAtom p' h => fun e' => p' = p /\ instantiate e' h = t
  | _ => fun _ => True
  end) e.
Proof.
  intros n l ctx B e d p t H. destruct H; simpl; auto.
Qed.

(** Список предикатов, встречающихся в головах программной формулы. *)
Fixpoint progress_heads {B} (d : PureFormulas.clause B) : list nat :=
  match d with
  | PureFormulas.DAtom p _ | PureFormulas.DImplies _ p _ => [p]
  | PureFormulas.DForall d => progress_heads d
  | PureFormulas.DAnd a b => progress_heads a ++ progress_heads b
  end.

(** Обратная цепочка всегда выбирает один из предикатов головы. *)
Lemma progress_back_head :
  forall n l ctx B (e : environment B) d p t,
  uniform_back n l ctx B e d p t -> In p (progress_heads d).
Proof.
  intros n l ctx B e d p t H. induction H; simpl; auto using in_or_app.
Qed.

(** В расширенном контексте константный экземпляр недоказуем. *)
Lemma progress_after_cannot_prove_constant :
  ~ uniform 1 0 (progress_after_closure ::
    RSound.translate_context (progress_support :: progress_program)) Empty_set
    closed_environment (PureFormulas.GAtom 1 (Cst 0)).
Proof.
  intro H. apply herbrand_uniform_atomic_back in H.
  destruct H as [c [InC Back]].
  simpl in InC. destruct InC as [E|[E|[E|[]]]]; subst c;
    simpl in Back.
  - apply progress_back_atom_observation in Back.
    unfold progress_after_closure in Back. simpl in Back.
    destruct Back as [_ E]. discriminate.
  - apply progress_back_head in Back. simpl in Back. intuition discriminate.
  - apply progress_back_head in Back. simpl in Back. intuition discriminate.
Qed.
