From Stdlib Require Import List.
Require Import Terms Store Kripke Substitution.Substitution
  Substitution.SubstitutionNormal Substitution.SubstitutionSemantics
  Pure.PureFormulas Pure.PureSemantics
  Pure.Search.PureSearchSoundness Pure.Uniform.PureUniformRenaming.

(** * Семантическая корректность равномерного вывода

    Прямой вывод обосновывает секвенцию, а обратный — атом при истинности
    выбранной клаузы и контекста. В обоих случаях речь идёт о произвольных
    модели Крипке, мире и допустимой оценке. Этот переход позволяет
    интерпретировать помеченные выводы HM после стирания меток, не строя
    ни трассу, ни ответ поиска. *)

(** Пустое хранилище нормализуемо независимо от оценки. *)
Lemma uniform_kripke_empty_normalizes :
  store_normalizes StoreImpl.empty.
Proof.
  intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate.
Qed.

(** Обратный вывод при истинном контексте и выбранной формуле доказывает
    целевой атом во всех мирах и при всех допустимых оценках. *)
Definition uniform_back_valid {B} d (env : environment B)
    (c : clause B) p t : Prop :=
  forall (M : kripke_model) w (rho : valuation M Empty_set),
    valuation_in M w rho -> forces_context M w rho d ->
    forces_clause M w (environment_valuation M rho env) c ->
    predicate M p (eval_runtime M rho t) w.

(** Свежий eigen-параметр корректно обобщается в произвольной модели.
    Применяется уже доказанная корректность универсального шага поиска,
    специализированная на пустое хранилище; ответ поиска не предполагается. *)
Lemma uniform_kripke_forall :
  forall B d (env : environment B) g n level,
  context_wf n level d ->
  environment_wf n level env ->
  goal_wf n level g ->
  sequent_valid d (extend_environment (EVar (n, S level)) env) g ->
  sequent_valid d env (GForall g).
Proof.
  intros B d env g n level CW EW GW IH M w rho V C.
  set (s := {| store := StoreImpl.empty; next_id := n |}).
  assert (E : forall B' (v : valuation M B'),
      realizes M v StoreImpl.empty).
  { intros B' v x t H. rewrite StoreImpl.lookup_empty in H. discriminate. }
  assert (Scoped : scoped_store StoreImpl.empty).
  { intros x t H. rewrite StoreImpl.lookup_empty in H. discriminate. }
  assert (D : PureSearchSoundness.leaf_denotation M d
      (extend_environment (EVar (n, S level)) env) g
      {| store := StoreImpl.empty; next_id := S n |} s).
  { intros w' v V' R. split; [apply E|]. apply IH; exact V'. }
  pose proof (PureSearchSoundness.forall_step_denotation M B d env level g s s
    uniform_kripke_empty_normalizes Scoped CW EW GW D w rho V (E _ rho))
    as [_ Result].
  now apply Result.
Qed.

(** Взаимная индукция обосновывает прямые и обратные шаги вывода
    относительно произвольной модели Крипке. *)
Theorem uniform_kripke_mutual :
  (forall n l d B (env : environment B) g,
    uniform n l d B env g -> sequent_valid d env g) /\
  (forall n l d B (env : environment B) c p t,
    uniform_back n l d B env c p t -> uniform_back_valid d env c p t).
Proof.
  apply uniform_renaming_mutind; intros.
  - unfold sequent_valid; simpl; auto.
  - unfold sequent_valid; intros M w rho V C; simpl.
    rewrite !(instantiate_semantics M B _ e (environment_valuation M rho e)
      (environment_valuation_agrees M B rho e)).
    now rewrite e0.
  - now apply sequent_valid_and.
  - intros M w rho V C; simpl; left; auto.
  - intros M w rho V C; simpl; right; auto.
  - intros M w rho V C. simpl. exists (eval_runtime M rho t). split.
    + apply eval_runtime_in_domain; exact V.
    + apply (proj1 (environment_cons_goal M B w rho e t g)).
      now apply H.
  - eapply uniform_kripke_forall; eauto.
  - now apply sequent_valid_implies.
  - intros M w rho V C. simpl.
    rewrite (instantiate_semantics M B t e (environment_valuation M rho e)
      (environment_valuation_agrees M B rho e)).
    rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation M rho e)
      rho (instantiate e t)) by reflexivity.
    eapply H; eauto. apply Forall_forall with (x := c) in C; auto.
  - unfold uniform_back_valid. intros M w rho V C Fact. simpl in Fact.
    rewrite (instantiate_semantics M B h e (environment_valuation M rho e)
      (environment_valuation_agrees M B rho e)) in Fact.
    rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation M rho e)
      rho (instantiate e h)) in Fact by reflexivity.
    now rewrite e0 in Fact.
  - unfold uniform_back_valid. intros M w rho V C Rule. simpl in Rule.
    specialize (Rule w (future_refl M w) (H M w rho V C)).
    rewrite (instantiate_semantics M B h e (environment_valuation M rho e)
      (environment_valuation_agrees M B rho e)) in Rule.
    rewrite (eval_runtime_logical_agrees M _ _ (environment_valuation M rho e)
      rho (instantiate e h)) in Rule by reflexivity.
    now rewrite e0 in Rule.
  - unfold uniform_back_valid in *. intros M w rho V C [A D].
    eapply H; eauto.
  - unfold uniform_back_valid in *. intros M w rho V C [A D].
    eapply H; eauto.
  - unfold uniform_back_valid in *. intros M w rho V C All.
    eapply H; [exact V|exact C|].
    apply (proj2 (environment_cons_clause M B w rho e witness c)).
    rewrite <- (eval_runtime_logical_agrees M _ _
      (environment_valuation M rho e) rho witness) by reflexivity.
    apply forces_forall_clause_runtime; [|exact All].
    destruct V as [L [E X]]; repeat split; simpl; auto.
    intro x; apply eval_runtime_in_domain; repeat split; auto.
Qed.
