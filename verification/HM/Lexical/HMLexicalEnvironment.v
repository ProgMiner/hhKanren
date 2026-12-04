From Stdlib Require Import List.
Import ListNotations.
Require Import Terms Pure.PureFormulas Pure.PureSolution HM.Program.HMProgram.
Require Import Rule.Reduction.Ranked.RuleReductionRankedUniform.

(** * Ключ локального связывания через окружение замыкания

    В реальных HM-клаузах ключ нередко записан как [BVar], а eigen-имя
    находится в сохранённом окружении. Поэтому буквальная проверка [EVar]
    внутри формулы недостаточна. *)

(** Линейный телескоп раскрывает голову [binding] с заданным eigen-ключом
    при любом выборе свидетелей. Параметр [allow_body] разрешает тело
    правила в конце телескопа; конъюнкция не допускается в обоих режимах. *)
Fixpoint hm_linear_environment_keyed (allow_body : bool) (key : variable)
    {B} (env : environment B) (c : marked_clause B) : Prop :=
  (match c in marked_clause T return environment T -> Prop with
  | MDAtom p h =>
      fun e => p = hm_binding /\ exists t, apply_bound_env e h = Con (EVar key) t
  | MDImplies _ p h => fun e =>
      if allow_body then
        p = hm_binding /\ exists t, apply_bound_env e h = Con (EVar key) t
      else False
  | MDForall c' =>
      fun e => forall w,
        hm_linear_environment_keyed allow_body key (extend_environment w e) c'
  | MDAnd _ _ => fun _ => False
  end) env.

(** Сфокусированное обращение допускает и факт, и правило с телом. *)
Definition hm_environment_keyed {B} (key : variable)
    (env : environment B) (c : marked_clause B) : Prop :=
  hm_linear_environment_keyed true key env c.

(** Ранговый обратный вывод действительно использует тот ключ, который
    содержится в окружении замыкания, а не обязательно в исходном AST. *)
Lemma hm_environment_keyed_back : forall h r n l ctx B (env : environment B)
    (c : marked_clause B) p arg key,
    ranked_uniform_back h r n l ctx B env c p arg ->
    hm_environment_keyed key env c ->
    p = hm_binding /\ exists ty, arg = Con (EVar key) ty.
Proof.
  intros h r n l ctx B env c p arg key H.
  induction H; intros K; simpl in K; try contradiction.
  - destruct K as [-> [u E]]. split; [reflexivity|]. exists u. congruence.
  - destruct K as [-> [u E]]. split; [reflexivity|]. exists u. congruence.
  - apply IHranked_uniform_back. apply K.
Qed.

(** Мономорфное локальное предположение лямбды раскрывает ключ из окружения. *)
Lemma hm_environment_mono_keyed : forall B (env : environment B) b key t,
    env b = EVar key ->
    hm_environment_keyed key env
      (MDAtom hm_binding (Con (BVar b) t)).
Proof.
  intros. unfold hm_environment_keyed. simpl.
  split; [reflexivity|]. eexists. now rewrite H.
Qed.

(** Закон [let] под квантором использует старое имя через [Some b]; его
    тело и типовая часть полностью произвольны. *)
Lemma hm_environment_let_law_keyed :
    forall B (env : environment B) b key
      (g : marked_goal (option B)) t,
    env b = EVar key ->
    hm_environment_keyed key env
      (MDForall
        (MDImplies g hm_binding (Con (BVar (Some b)) t))).
Proof.
  intros B env b key g t H w. unfold hm_environment_keyed. simpl.
  split; [reflexivity|]. eexists. now rewrite H.
Qed.

(** Применение произвольного решения к старому окружению сохраняет
    раскрытый eigen-ключ: логическая подстановка eigen-имена не заменяет. *)
Lemma hm_environment_key_solution : forall B (env : environment B) b key rho,
    env b = EVar key -> solution_environment rho env b = EVar key.
Proof. intros. unfold solution_environment. now rewrite H. Qed.

(** Тот же закон после одновременного применения решения к формуле и её
    окружению сохраняет ключ; образы решения и тип тела не ограничиваются. *)
Lemma hm_environment_let_solution_keyed :
    forall B (env : environment B) b key
      (g : marked_goal (option B)) t rho,
    env b = EVar key ->
    hm_environment_keyed key (solution_environment rho env)
      (marked_solution_clause rho
        (MDForall
          (MDImplies g hm_binding (Con (BVar (Some b)) t)))).
Proof.
  intros B env b key g t rho H.
  change (hm_environment_keyed key (solution_environment rho env)
    (MDForall (MDImplies (marked_solution_goal rho g) hm_binding
      (Con (BVar (Some b)) (solution_term rho t))))).
  apply hm_environment_let_law_keyed.
  now apply hm_environment_key_solution.
Qed.

(** Ни одна поздняя локальная гипотеза с ключом вне сохранённой среды не
    может быть выбрана для связывания имени, найденного в старой среде.
    Ключи извлекаются через реальные окружения замыканий. *)
Lemma hm_environment_later_excludes_old :
    forall xs i old later cl h r n l ctx ty,
    nth_error xs i = Some old ->
    (forall c, In c later ->
      exists key, ~ In key xs /\
        hm_environment_keyed key (marked_env c) (marked_body c)) ->
    In cl later ->
    ~ ranked_uniform_back h r n l ctx (marked_binders cl) (marked_env cl)
        (marked_body cl) hm_binding (Con (EVar old) ty).
Proof.
  intros xs i old later cl h r n l ctx ty N Shape Member D.
  destruct (Shape cl Member) as [key [Fresh Keyed]].
  apply hm_environment_keyed_back with (key := key) in D; auto.
  destruct D as [_ [u E]].
  assert (key = old) by congruence. subst key.
  apply Fresh. eapply nth_error_In; eauto.
Qed.
