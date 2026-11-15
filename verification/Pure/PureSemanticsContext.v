From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms Kripke Pure.PureFormulas.
Require Export Pure.PureSemanticsSupport.

(** * Семантика лексических контекстов и секвенций

    Замыкание хранит программную формулу вместе с окружением связанных
    переменных. Оценим элементы окружения в текущей модели и получим оценку
    самой формулы. Так семантика формул распространяется на контекст, а затем
    на секвенцию: истинность контекста должна влечь истинность цели во всех
    моделях Крипке, мирах и допустимых оценках. *)
Section ContextSemantics.
  Context (M : kripke_model).

  (** Оценка окружения сохраняет свободные компоненты исходной оценки. *)
  Definition environment_valuation {B} (rho : valuation M Empty_set)
      (env : environment B) : valuation M B :=
    {| logical_value := logical_value M rho;
       eigen_value := eigen_value M rho;
       bound_value := fun x => eval_runtime M rho (env x) |}.

  (** Оценка замыкания вычисляет связанные имена в его окружении. *)
  Definition closure_valuation (rho : valuation M Empty_set) (c : closure)
      : valuation M (closure_binders c) :=
    environment_valuation rho (closure_env c).

  (** Замыкание истинно, когда истинна его программная формула при оценке,
      вычисленной из сохранённого окружения. *)
  Definition forces_closure w (rho : valuation M Empty_set) (c : closure) :=
    forces_clause M w (closure_valuation rho c) (closure_clause c).

  (** Контекст истинен, когда истинно каждое его замыкание. *)
  Definition forces_context w (rho : valuation M Empty_set) (d : context) :=
    Forall (forces_closure w rho) d.

  (** Вычисленная оценка согласована с окружением. *)
  Lemma environment_valuation_agrees : forall B rho (env : environment B),
      environment_agrees M (environment_valuation rho env) env.
  Proof.
    intros B rho env x; simpl; symmetry.
    apply eval_runtime_logical_agrees; reflexivity.
  Qed.

  (** Оценка замыкания согласована с его окружением. *)
  Lemma closure_valuation_agrees : forall rho c,
      environment_agrees M (closure_valuation rho c) (closure_env c).
  Proof.
    intros rho c x; simpl.
    symmetry; apply eval_runtime_logical_agrees; reflexivity.
  Qed.

  (** Истинность контекста сохраняется во всех будущих мирах. *)
  Lemma forces_context_future : forall w v rho d,
      future M w v -> forces_context w rho d -> forces_context v rho d.
  Proof.
    intros w v rho d F H; induction H; constructor; auto.
    eapply (proj2 (forcing_persistence M)); eauto.
  Qed.
End ContextSemantics.

(** Логические имена используемых значений окружения входят в список
    наблюдаемых переменных. *)
Definition environment_support_in {B} (env : environment B)
    (used : list B) observed :=
  forall b, In b used -> support_in (term_logical_support (env b)) observed.

(** Наблюдаемы логические переменные программных формул и используемых
    значений окружений контекста. *)
Definition context_support_in (d : context) observed :=
  Forall (fun c => support_in (clause_logical_support (closure_clause c))
    observed /\ environment_support_in (closure_env c)
      (clause_binder_support (closure_clause c)) observed) d.

Section ContextProperties.
  Context (M : kripke_model).
  Local Notation environment_valuation := (environment_valuation M).
  Local Notation closure_valuation := (closure_valuation M).
  Local Notation forces_closure := (forces_closure M).
  Local Notation forces_context := (forces_context M).
  Local Notation formula_free_agrees_components :=
    (formula_free_agrees_components M).
  Local Notation formula_free_agrees_refl := (formula_free_agrees_refl M).
  Local Notation term_support_agrees := (term_support_agrees M).
  Local Notation formula_support_agrees := (formula_support_agrees M).

  (** Стирание связанных компонент сохраняет свободную часть оценки. *)
  Definition erase_bounds {B} (rho : valuation M B) : valuation M Empty_set :=
    {| logical_value := logical_value M rho;
       eigen_value := eigen_value M rho;
       bound_value := fun x : Empty_set => match x with end |}.

  (** Расширение окружения эквивалентно расширению оценки для цели. *)
  Lemma environment_cons_goal : forall B w rho (env : environment B) t
      (g : goal (option B)),
      forces_goal M w (environment_valuation rho (extend_environment t env)) g <->
      forces_goal M w (extend M (eval_runtime M rho t)
        (environment_valuation rho env)) g.
  Proof.
    intros. apply (proj1 (free_support_semantics M)).
    - eapply (proj1 formula_free_agrees_components) with
        (rho := environment_valuation rho (extend_environment t env))
        (sigma := environment_valuation rho (extend_environment t env));
        try solve [intro; reflexivity].
      apply (proj1 formula_free_agrees_refl).
    - intros [x|]; reflexivity.
  Qed.

  (** Эквивалентность расширений сохраняется и для программных формул. *)
  Lemma environment_cons_clause : forall B w rho (env : environment B) t
      (d : clause (option B)),
      forces_clause M w (environment_valuation rho (extend_environment t env)) d <->
      forces_clause M w (extend M (eval_runtime M rho t)
        (environment_valuation rho env)) d.
  Proof.
    intros. apply (proj2 (free_support_semantics M)).
    - eapply (proj2 formula_free_agrees_components) with
        (rho := environment_valuation rho (extend_environment t env))
        (sigma := environment_valuation rho (extend_environment t env));
        try solve [intro; reflexivity].
      apply (proj2 formula_free_agrees_refl).
    - intros [x|]; reflexivity.
  Qed.

  (** Истинность контекста зависит только от свободных компонент оценки. *)
  Lemma forces_context_components : forall w rho sigma d,
      (forall x, logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      forces_context w rho d -> forces_context w sigma d.
  Proof.
    intros w rho sigma d L E C; induction C; constructor; auto.
    unfold forces_closure in *.
    assert (A : clause_free_agrees M (closure_valuation rho x)
        (closure_valuation sigma x) (closure_clause x)).
    { eapply (proj2 formula_free_agrees_components) with
        (rho := closure_valuation rho x) (sigma := closure_valuation rho x);
        simpl; try solve [intro; reflexivity]; auto.
      apply (proj2 formula_free_agrees_refl). }
    assert (Bnd : forall y, bound_value M (closure_valuation rho x) y =
        bound_value M (closure_valuation sigma x) y).
    { intro y; simpl; apply eval_runtime_logical_agrees; assumption. }
    apply (proj1 (proj2 (free_support_semantics M) _ (closure_clause x) w
      (closure_valuation rho x) (closure_valuation sigma x) A Bnd)); assumption.
  Qed.

  (** При покрытии списков логических имён используемых термов согласие на
      наблюдаемых логических и всех eigen-переменных сохраняет их значения. *)
  Lemma supported_environment_values : forall B (env : environment B)
      (rho sigma : valuation M Empty_set) used observed,
      environment_support_in env used observed ->
      (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
      (forall z, eigen_value M rho z = eigen_value M sigma z) ->
      forall b, In b used ->
        eval_runtime M rho (env b) = eval_runtime M sigma (env b).
  Proof.
    intros B env rho sigma used observed S L E b Used.
    unfold eval_runtime; apply eval_free_agrees; [|intros []].
    eapply term_support_agrees; simpl; eauto.
  Qed.

  (** При покрытии списков логических имён контекста и согласии оценок на
      наблюдаемых логических и всех eigen-переменных его истинность сохраняется. *)
  Lemma supported_context_agrees : forall w rho sigma d observed,
      context_support_in d observed ->
      (forall x, In x observed -> logical_value M rho x = logical_value M sigma x) ->
      (forall z, eigen_value M rho z = eigen_value M sigma z) ->
      forces_context w rho d -> forces_context w sigma d.
  Proof.
    intros w rho sigma d observed S L E F.
    induction S as [|c d [P Env] S IH]; inversion F; subst; constructor; auto.
    unfold forces_closure in *.
    assert (A : clause_free_agrees M (closure_valuation rho c)
      (closure_valuation sigma c) (closure_clause c)).
    { eapply (proj2 formula_support_agrees) with (observed := observed);
        simpl; eauto. }
    assert (Bnd : forall b, In b (clause_binder_support (closure_clause c)) ->
      bound_value M (closure_valuation rho c) b =
      bound_value M (closure_valuation sigma c) b).
    { simpl; eapply supported_environment_values; eauto. }
    apply (proj1 (proj2 (binder_support_semantics M) _ (closure_clause c) w
      (closure_valuation rho c) (closure_valuation sigma c) A Bnd)); assumption.
    apply IH; assumption.
  Qed.
End ContextProperties.

(** Секвенция общезначима во всех моделях, мирах и допустимых оценках. *)
Definition sequent_valid {B} (d : context) (e : environment B) (g : goal B) :=
  forall (M : kripke_model) w (rho : valuation M Empty_set),
    valuation_in M w rho -> forces_context M w rho d ->
    forces_goal M w (environment_valuation M rho e) g.

(** Правило конъюнкции сохраняет общезначимость секвенций. *)
Lemma sequent_valid_and : forall B d (e : environment B) a b,
    sequent_valid d e a -> sequent_valid d e b ->
    sequent_valid d e (GAnd a b).
Proof. intros B d e a b A B0 M w rho V D; split; auto. Qed.

(** Гипотетическая цель использует монотонность контекста в будущем. *)
Lemma sequent_valid_implies : forall B d (e : environment B) c g,
    sequent_valid
      ({| closure_binders := B; closure_clause := c; closure_env := e |} :: d)
      e g -> sequent_valid d e (GImplies c g).
Proof.
  intros B d e c g H M w rho V D v R C; apply H.
  - eapply valuation_in_future; eauto.
  - constructor.
    + exact C.
    + eapply forces_context_future; eauto.
Qed.

(** Выбор факта корректен без предположения инъективности пары. *)
Lemma sequent_valid_fact : forall B C d (e : environment B)
    (f : environment C) p a h,
    In {| closure_binders := C; closure_clause := DAtom p h;
          closure_env := f |} d ->
    instantiate e a = instantiate f h -> sequent_valid d e (GAtom p a).
Proof.
  intros B C d e f p a h InD Eq M w rho V D.
  apply Forall_forall with
    (x := {| closure_binders := C; closure_clause := DAtom p h;
             closure_env := f |}) in D; [|exact InD].
  unfold forces_closure, closure_valuation in D; simpl in D.
  simpl. rewrite (instantiate_semantics M B a e
    (environment_valuation M rho e) (environment_valuation_agrees M B rho e)).
  rewrite Eq.
  rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation M rho e)
    (environment_valuation M rho f) (instantiate f h)) by reflexivity.
  rewrite <- (instantiate_semantics M C h f (environment_valuation M rho f)
    (environment_valuation_agrees M C rho f)).
  exact D.
Qed.
