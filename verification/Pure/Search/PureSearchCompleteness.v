From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Streams Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Unification.UnificationCompleteness Unification.UnificationTermination
  Pure.PureFormulas Pure.Search.PureSearchInvariants Pure.Search.PureSearchSoundness
  Pure.Search.PureSearchProgress Pure.Search.PureSearchFairness
  Pure.Uniform.PureUniform Pure.Herbrand.PureHerbrandCompleteness.
Require Export Pure.Search.PureSearchLifting.

(** * Замкнутая семантическая полнота поиска

    Семантическая полнота равномерного вывода соединяется с lifting при
    тождественном решении и пустом начальном хранилище. Утверждение относится
    к замкнутой корректной цели и конкретной построенной трассе; оно не
    утверждает конечного завершения всей трассы. *)

(** Тождественное решение не меняет терм, включая связанные имена. *)
Lemma solution_term_identity : forall B (t : term B),
    solution_term (fun x => LVar x) t = t.
Proof. intros B t; induction t; simpl; congruence. Qed.

(** Тождественное решение не меняет цели и программные формулы. *)
Lemma solution_formula_identity :
    (forall B (g : goal B), solution_goal (fun x => LVar x) g = g) /\
    (forall B (c : clause B), solution_clause (fun x => LVar x) c = c).
Proof.
  apply formula_mutual_ind; simpl; intros;
    rewrite ?solution_term_identity; congruence.
Qed.

(** Общезначимая во всех моделях Крипке замкнутая корректная цель имеет
    конечное вхождение ответа в построенной коиндуктивной трассе из пустых
    контекста и хранилища. Корректность ответов доказывается отдельно. *)
Theorem pure_closed_search_completeness : forall (g : goal Empty_set)
    (Closed : closed_goal g), valid_closed g ->
    exists out, in_stream (Answer out)
      (leaf_trace [] closed_environment 0 g pure_initial_state
        (closed_initial_leaf_wf g Closed)).
Proof.
  intros g Closed Valid.
  pose proof (pure_logical_completeness g Closed Valid) as U.
  assert (US : uniform 0 0
      (solution_context (fun x => LVar x) []) Empty_set
      (solution_environment (fun x => LVar x) closed_environment)
      (solution_goal (fun x => LVar x) g)).
  { rewrite (proj1 solution_formula_identity Empty_set g).
    eapply (proj1 lifting_uniform_pointwise_mutual); [exact U| |intros []].
    unfold lifting_context_rel, solution_context; simpl; firstorder. }
  destruct (uniform_search_lifting Empty_set [] closed_environment 0 g
    pure_initial_state (fun x => LVar x)
    (leaf_trace [] closed_environment 0 g pure_initial_state
      (closed_initial_leaf_wf g Closed))) as [out [Answer _]].
  - exact (closed_initial_leaf_wf g Closed).
  - intros x t H; rewrite StoreImpl.lookup_empty in H; discriminate.
  - apply scoped_identity.
  - exact US.
  - apply leaf_trace_executes.
  - now exists out.
Qed.
