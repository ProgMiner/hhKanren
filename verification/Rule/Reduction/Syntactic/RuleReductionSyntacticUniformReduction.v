From Stdlib Require Import List Arith Lia Bool.
Import ListNotations.
Require Import Terms Store Streams Substitution.Substitution
  Substitution.SubstitutionNormal Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform Rule.RuleFormulas Rule.RuleTranslation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Rule.Search.RuleSearch Rule.Search.RuleSearchBridge
  Rule.Search.Invariants.RuleSearchInvariants Rule.Search.Invariants.RuleSearchInvariantsStore
  Rule.Reduction.Syntactic.RuleReductionSyntacticTrace Pure.Search.PureSearchAnswerUniform
  Rule.Search.Scheduling.RuleSearchSchedulingStepDeterminism Pure.Uniform.PureUniformCut
  Rule.Reduction.Syntactic.RuleReductionSyntacticMatchTransport Rule.Reduction.Syntactic.RuleReductionSyntacticStreamBridge
  Rule.Reduction.Syntactic.RuleReductionSyntacticAnswerCoverage.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module RS := RuleSearch.
Module RSound := RuleSearchBridge.
Module PF := PureFormulas.

(** * От конечной цепочки к равномерному интерфейсу

    Сначала формулируется условный локальный контракт
    [concrete_forward_uniform] для конкретных результатов подготовки и
    построения производной программной формулы. Основное сведение и теоремы
    покрытия в этом файле зависят от него как от явной гипотезы. Сам контракт
    доказывается для фактических операций в [RuleDerivedUniform], где
    получается конечный безусловный относительно этого контракта результат.

    Факторизация конечной цепочки различает промежуточное состояние ответа
    запроса и конечное состояние ответа продолжения. При корректности исходного
    листа и указанной локальной гипотезе конечный ответ даёт равномерный
    вывод чистой секвенции, к которой применена нормальная подстановка
    конечного хранилища, на некоторой достаточной границе имён.
    Для покрытия дополнительно задаётся исполнение чистого перевода; в
    формулировке через потоки задаётся также исполнение Rule. Один выбранный
    чистый ответ представляет все подстановки, соблюдающие уровни и
    моделирующие хранилище Rule-ответа, ниже исходной границы имён. Это не
    утверждение о равенстве состояний, потоков или списков имён. *)

(** Если конечное хранилище расширяет поиск связей промежуточного и оба
    нормализуемы, применение конечной нормальной подстановки к результату
    промежуточной равно её непосредственному применению. Равенство относится
    ко всем логическим переменным, без ограничений на идентификаторы и уровни. *)
Lemma canonical_lookup_factor :
  forall mid out
    (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out)),
  lookup_extends (store mid) (store out) ->
  forall x,
  instance (normal_substitution (store out) Sout)
    (normal_substitution (store mid) Smid x) =
  normal_substitution (store out) Sout x.
Proof.
  intros mid out Smid Sout Ext x.
  symmetry.
  exact (normal_instance (store mid) (LVar x)
    (normal_substitution (store mid) Smid x)
    (normal_substitution (store out) Sout)
    (normal_form_correct (store mid) Smid (LVar x))
    (store_model_restrict _ _ _ Ext
      (normal_substitution_is_model (store out) Sout))).
Qed.

(** На логических переменных с идентификатором меньше [n] и уровнем не выше
    [level] берётся каноническая подстановка ответа, а вне этой области —
    константа [Cst 0]. Такое продолжение обеспечивает глобальное требование
    [substitution_wf]; равенство с канонической подстановкой вне области
    не утверждается. *)
Definition bounded_answer_substitution (out : state)
    (Sout : store_normalizes (store out)) (n level : nat)
    (x : variable) : runtime_term :=
  if (Nat.ltb (fst x) n && Nat.leb (snd x) level)%bool
  then normal_substitution (store out) Sout x else Cst 0.

(** Ограниченная подстановка допустима глобально при границе, покрывающей
    исходные имена и идентификаторы конечного хранилища. *)
Lemma bounded_answer_substitution_wf :
  forall out (Sout : store_normalizes (store out)) n level,
  RS.state_wf out ->
  substitution_wf (Nat.max n (next_id out)) level
    (bounded_answer_substitution out Sout n level).
Proof.
  intros out Sout n level [Fresh [Norm Scope]] x.
  unfold bounded_answer_substitution.
  destruct (Nat.ltb (fst x) n && Nat.leb (snd x) level)%bool eqn:E.
  - apply Bool.andb_true_iff in E as [Id Lev].
    apply Nat.ltb_lt in Id. apply Nat.leb_le in Lev.
    split.
    + exact (rho_image_ids_below out Sout n x Fresh Id).
    + exact (rho_image_scoped out Sout level x Scope Lev).
  - unfold ids_below. simpl. split; [intros i H; contradiction|exact I].
Qed.

(** На runtime-терме, корректном при [n] и [level], ограниченная подстановка
    действует так же, как нормальная подстановка выходного хранилища. *)
Lemma bounded_answer_instance :
  forall out (Sout : store_normalizes (store out)) n level t,
  PF.runtime_wf n level t ->
  instance (bounded_answer_substitution out Sout n level) t =
  instance (normal_substitution (store out) Sout) t.
Proof.
  intros out Sout n level t.
  induction t as [x|x|z|c|a IHa b IHb]; intros [Ids Scope]; simpl in *.
  - unfold bounded_answer_substitution.
    assert (Ix : fst x < n) by (apply Ids; left; reflexivity).
    rewrite (proj2 (Nat.ltb_lt _ _) Ix), (proj2 (Nat.leb_le _ _) Scope).
    reflexivity.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - apply ids_below_pair in Ids as [Ia Ib].
    destruct Scope as [Sa Sb].
    rewrite (IHa (conj Ia Sa)), (IHb (conj Ib Sb)). reflexivity.
Qed.

(** При корректности промежуточного состояния и расширении его хранилища
    ограниченная конечная подстановка после промежуточной нормализации
    совпадает с конечной нормальной подстановкой на логических переменных
    ниже [n] и не выше [level]. Её граница равна максимуму [n] и
    промежуточного счётчика имён. *)
Lemma bounded_canonical_lookup_factor :
  forall mid out (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out)) n level,
  RS.state_wf mid ->
  lookup_extends (store mid) (store out) ->
  forall x, fst x < n -> snd x <= level ->
  instance
    (bounded_answer_substitution out Sout (Nat.max n (next_id mid)) level)
    (normal_substitution (store mid) Smid x) =
  normal_substitution (store out) Sout x.
Proof.
  intros mid out Smid Sout n level [Fresh [Norm Scope]] Ext x Id Lev.
  rewrite bounded_answer_instance.
  - apply canonical_lookup_factor. exact Ext.
  - split.
    + exact (rho_image_ids_below mid Smid n x Fresh Id).
    + exact (rho_image_scoped mid Smid level x Scope Lev).
Qed.

(** [scoped_agree n level rho sigma] требует совпадения подстановок только
    на логических переменных с идентификатором меньше [n] и уровнем не выше
    [level]. Вне этой области их значения могут различаться. *)
Definition scoped_agree (n level : nat)
    (rho sigma : variable -> runtime_term) : Prop :=
  forall x, fst x < n -> snd x <= level -> rho x = sigma x.

(** Обмен двух имён; при равенстве их уровней он используется для замены
    eigen-переменной всеобщности и не затрагивает имена других уровней.
    Само определение допускает и имена разных уровней. *)
Definition eigen_swap (a b x : variable) : variable :=
  if variable_eq_dec x a then b
  else if variable_eq_dec x b then a else x.

(** Перестановка обратна самой себе, даже если оба имени совпадают. *)
Lemma eigen_swap_involution : forall a b x,
  eigen_swap a b (eigen_swap a b x) = x.
Proof.
  intros a b x. unfold eigen_swap.
  destruct (variable_eq_dec x a) as [Xa|Xa].
  - subst x. destruct (variable_eq_dec b a) as [Ba|Ba].
    + subst b. reflexivity.
    + destruct (variable_eq_dec b b); congruence.
  - destruct (variable_eq_dec x b) as [Xb|Xb].
    + subst x. destruct (variable_eq_dec a a); congruence.
    + destruct (variable_eq_dec x a); [contradiction|].
      destruct (variable_eq_dec x b); congruence.
Qed.

(** При одинаковом уровне переставляемых имён уровень любого имени
    сохраняется, а имена другого уровня остаются неподвижными. *)
Lemma eigen_swap_levels : forall a b x,
  snd a = snd b ->
  snd (eigen_swap a b x) = snd x /\
  (snd x <> snd a -> eigen_swap a b x = x).
Proof.
  intros a b x Level. unfold eigen_swap.
  destruct (variable_eq_dec x a) as [Xa|Xa]; [subst x|].
  - split; [symmetry; exact Level|intro H; exfalso; apply H; reflexivity].
  - destruct (variable_eq_dec x b) as [Xb|Xb]; [subst x|].
    + split; [exact Level|intro H; exfalso; apply H; symmetry; exact Level].
    + auto.
Qed.

(** Если оба выбранных имени и исходное имя лежат ниже границы, то и
    результат перестановки лежит ниже неё. *)
Lemma eigen_swap_below : forall n a b x,
  fst a < n -> fst b < n -> fst x < n -> fst (eigen_swap a b x) < n.
Proof.
  intros n a b x A B X. unfold eigen_swap.
  destruct (variable_eq_dec x a); [exact B|].
  destruct (variable_eq_dec x b); assumption.
Qed.

(** Обмен eigen-переменных одного уровня сохраняет допустимость runtime-терма,
    если оба их идентификатора лежат ниже границы. Неподвижность старых
    термов при обмене имён более высокого уровня доказана отдельно ниже. *)
Lemma eigen_swap_runtime_wf :
  forall t n level a b,
  fst a < n -> fst b < n -> snd a = snd b ->
  PF.runtime_wf n level t ->
  PF.runtime_wf n level (lifting_rename_term (eigen_swap a b) t).
Proof.
  intros t. induction t as [x|x|z|c|u IHu v IHv];
    intros n level a b A B Same [Ids Scope]; simpl in *.
  - split; assumption.
  - split.
    + unfold ids_below in *. simpl in *.
      intros i [<-|[]].
      apply eigen_swap_below; try assumption. apply Ids. left. reflexivity.
    + change (snd (eigen_swap a b x) <= level).
      rewrite (proj1 (eigen_swap_levels a b x Same)). exact Scope.
  - destruct z.
  - split; assumption.
  - apply ids_below_pair in Ids as [Iu Iv]. destruct Scope as [Su Sv].
    destruct (IHu n level a b A B Same (conj Iu Su)) as [Iu' Su'].
    destruct (IHv n level a b A B Same (conj Iv Sv)) as [Iv' Sv'].
    split; [apply ids_below_pair; auto|simpl; auto].
Qed.

(** Обмен eigen-переменных одного уровня выше [level] не меняет
    runtime-терм, все eigen-переменные которого ограничены уровнем [level].
    В частности, это применяется к образам исходных переменных после
    нормализации хранилища с соблюдением уровней. *)
Lemma eigen_swap_scoped_fixed :
  forall (t : runtime_term) level a b,
  snd a = snd b -> level < snd a -> scoped_term level t ->
  lifting_rename_term (eigen_swap a b) t = t.
Proof.
  intros t. induction t as [x|x|z|c|u IHu v IHv];
    intros level a b Same Above Scope; simpl in *; try reflexivity.
  - rewrite (proj2 (eigen_swap_levels a b x Same)); [reflexivity|lia].
  - destruct Scope as [Su Sv].
    now rewrite (IHu level a b Same Above Su),
      (IHv level a b Same Above Sv).
Qed.

(** Переименование обменом сохраняет корректность типизированного терма;
    логические имена остаются неподвижными. *)
Lemma swap_formula_term_wf :
  forall B (t : term B) n level a b,
  fst a < n -> fst b < n -> snd a = snd b ->
  PF.formula_term_wf n level t ->
  PF.formula_term_wf n level (rename_full_term (eigen_swap a b) t).
Proof.
  intros B t. induction t as [x|x|z|c|u IHu v IHv];
    intros n level a b A Bnd Same W; simpl in *; try exact I.
  - exact W.
  - destruct W as [I L]. split.
    + apply eigen_swap_below; assumption.
    + rewrite (proj1 (eigen_swap_levels a b x Same)). exact L.
  - destruct W as [Wu Wv]. split;
      [eapply IHu|eapply IHv]; eauto.
Qed.

(** Обмен сохраняет корректность всех формул на заданной границе. *)
Lemma swap_formulas_wf :
  (forall B (g : PF.goal B) n level a b,
    fst a < n -> fst b < n -> snd a = snd b ->
    PF.goal_wf n level g ->
    PF.goal_wf n level (rename_full_goal (eigen_swap a b) g)) /\
  (forall B (cl : PF.clause B) n level a b,
    fst a < n -> fst b < n -> snd a = snd b ->
    PF.clause_wf n level cl ->
    PF.clause_wf n level (rename_full_clause (eigen_swap a b) cl)).
Proof.
  apply PF.formula_mutual_ind; simpl; intros;
    intuition eauto using swap_formula_term_wf.
Qed.

(** Обмен сохраняет допустимость runtime-терма; сохранение допустимости
    окружения применяется поточечно к его значениям. *)
Lemma swap_runtime_wf :
  forall t n level a b,
  fst a < n -> fst b < n -> snd a = snd b ->
  PF.runtime_wf n level t ->
  PF.runtime_wf n level (rename_full_term (eigen_swap a b) t).
Proof.
  intros t n level a b A Bnd Same W.
  pose proof (swap_formula_term_wf Empty_set t n level a b A Bnd Same
    (herbrand_runtime_formula_wf t n level W)) as H.
  split.
  - induction (rename_full_term (eigen_swap a b) t) as [x|x|z|c|u IHu v IHv];
      simpl in *.
    + unfold ids_below; simpl; intros i [<-|[]]. exact (proj1 H).
    + unfold ids_below; simpl; intros i [<-|[]]. exact (proj1 H).
    + destruct z.
    + unfold ids_below; simpl; intros i [].
    + destruct H as [Hu Hv]. apply ids_below_pair. split; auto.
  - induction (rename_full_term (eigen_swap a b) t) as [x|x|z|c|u IHu v IHv];
      simpl in *; try tauto.
Qed.

(** Обмен сохраняет оба вида равномерного вывода. Свежий параметр каждого
    вложенного [U_forall] имеет идентификатор на текущей границе и потому
    не совпадает ни с одним из двух обмениваемых имён. *)
Lemma swap_uniform_mutual :
  (forall n level d B (env : environment B) g,
    uniform n level d B env g ->
    forall a b, fst a < n -> fst b < n -> snd a = snd b ->
    uniform n level (rename_full_context (eigen_swap a b) d) B
      (rename_full_env (eigen_swap a b) env)
      (rename_full_goal (eigen_swap a b) g)) /\
  (forall n level d B (env : environment B) cl p t,
    uniform_back n level d B env cl p t ->
    forall a b, fst a < n -> fst b < n -> snd a = snd b ->
    uniform_back n level (rename_full_context (eigen_swap a b) d) B
      (rename_full_env (eigen_swap a b) env)
      (rename_full_clause (eigen_swap a b) cl) p
      (rename_full_term (eigen_swap a b) t)).
Proof.
  apply uniform_renaming_mutind; intros.
  - apply U_true.
  - apply U_eq.
    rewrite (rename_instantiate_rel B a e (rename_full_env (eigen_swap a0 b0) e)
      (eigen_swap a0 b0) ltac:(intros x; reflexivity)).
    rewrite (rename_instantiate_rel B b e (rename_full_env (eigen_swap a0 b0) e)
      (eigen_swap a0 b0) ltac:(intros x; reflexivity)).
    now rewrite e0.
  - apply U_and; [eapply H|eapply H0]; eauto.
  - apply U_or_l. eapply H; eauto.
  - apply U_or_r. eapply H; eauto.
  - eapply U_exists with (t := rename_full_term (eigen_swap a b) t).
    + eapply swap_runtime_wf; eauto.
    + eapply uniform_env_pointwise.
      * eapply H; eauto.
      * intros [x|]; reflexivity.
  - apply U_forall.
    + eapply rename_full_context_wf; try reflexivity; eauto.
      * intros x X. eapply eigen_swap_below; eauto.
      * intros x. exact (proj1 (eigen_swap_levels _ _ x H2)).
    + intros x. apply swap_runtime_wf; eauto.
    + apply (proj1 swap_formulas_wf); eauto.
    + eapply uniform_env_pointwise.
      * eapply H; eauto; lia.
      * intros [x|]; simpl; [reflexivity|].
        change (@EVar Empty_set (eigen_swap a b (n, S l)) = EVar (n, S l)).
        unfold eigen_swap.
        destruct (variable_eq_dec (n, S l) a) as [Eq|Ne].
        -- apply (f_equal fst) in Eq. simpl in Eq. lia.
        -- destruct (variable_eq_dec (n, S l) b) as [Eq|Ne'].
           ++ apply (f_equal fst) in Eq. simpl in Eq. lia.
           ++ reflexivity.
  - apply U_implies. eapply H; eauto.
  - eapply U_atom with (c := rename_full_closure (eigen_swap a b) c).
    + unfold rename_full_context. now apply in_map.
    + simpl. rewrite (rename_instantiate_rel B t e
        (rename_full_env (eigen_swap a b) e) (eigen_swap a b)
        ltac:(intros x; reflexivity)).
      eapply H; eauto.
  - apply UB_fact.
    rewrite (rename_instantiate_rel B h e (rename_full_env (eigen_swap a b) e)
      (eigen_swap a b) ltac:(intros x; reflexivity)).
    now rewrite e0.
  - apply UB_rule.
    + rewrite (rename_instantiate_rel B h e (rename_full_env (eigen_swap a b) e)
        (eigen_swap a b) ltac:(intros x; reflexivity)).
      now rewrite e0.
    + eapply H; eauto.
  - apply UB_and_l. eapply H; eauto.
  - apply UB_and_r. eapply H; eauto.
  - eapply UB_forall with (witness := rename_full_term (eigen_swap a b) witness).
    + eapply swap_runtime_wf; eauto.
    + eapply uniform_back_env_pointwise.
      * eapply H; eauto.
      * intros [x|]; reflexivity.
Qed.

(** Обмен имён более высокого уровня не меняет корректный терм формулы. *)
Lemma swap_formula_term_fixed :
  forall B (t : term B) n level a b,
  snd a = snd b -> level < snd a ->
  PF.formula_term_wf n level t ->
  rename_full_term (eigen_swap a b) t = t.
Proof.
  intros B t. induction t as [x|x|z|c|u IHu v IHv];
    intros n level a b Same Above W; simpl in *; try reflexivity.
  - destruct W as [_ L].
    rewrite (proj2 (eigen_swap_levels a b x Same)); [reflexivity|lia].
  - destruct W as [Wu Wv].
    now rewrite (IHu n level a b Same Above Wu),
      (IHv n level a b Same Above Wv).
Qed.

(** Цели и программные формулы, корректные на [level], неподвижны при обмене
    eigen-переменных одного любого уровня строго выше [level]. Связанные и
    логические переменные при этом не переименовываются. *)
Lemma swap_formulas_fixed :
  (forall B (g : PF.goal B) n level a b,
    snd a = snd b -> level < snd a -> PF.goal_wf n level g ->
    rename_full_goal (eigen_swap a b) g = g) /\
  (forall B (cl : PF.clause B) n level a b,
    snd a = snd b -> level < snd a -> PF.clause_wf n level cl ->
    rename_full_clause (eigen_swap a b) cl = cl).
Proof.
  apply PF.formula_mutual_ind.
  - intros B p t n l a b Same Above W. simpl. f_equal.
    eapply swap_formula_term_fixed; eauto.
  - intros B u v n l a b Same Above [Wu Wv]. simpl. f_equal;
      eapply swap_formula_term_fixed; eauto.
  - intros. reflexivity.
  - intros. reflexivity.
  - intros B u Hu v Hv n l a b Same Above [Wu Wv]. simpl.
    now rewrite (Hu n l a b Same Above Wu), (Hv n l a b Same Above Wv).
  - intros B u Hu v Hv n l a b Same Above [Wu Wv]. simpl.
    now rewrite (Hu n l a b Same Above Wu), (Hv n l a b Same Above Wv).
  - intros B g Hg n l a b Same Above W. simpl.
    now rewrite (Hg n l a b Same Above W).
  - intros B g Hg n l a b Same Above W. simpl.
    now rewrite (Hg n l a b Same Above W).
  - intros B c Hc g Hg n l a b Same Above [Wc Wg]. simpl.
    now rewrite (Hc n l a b Same Above Wc), (Hg n l a b Same Above Wg).
  - intros B p t n l a b Same Above W. simpl. f_equal.
    eapply swap_formula_term_fixed; eauto.
  - intros B g Hg p t n l a b Same Above [Wg Wt]. simpl.
    rewrite (Hg n l a b Same Above Wg).
    now rewrite (swap_formula_term_fixed B t n l a b Same Above Wt).
  - intros B c Hc n l a b Same Above W. simpl.
    now rewrite (Hc n l a b Same Above W).
  - intros B c Hc d Hd n l a b Same Above [Wc Wd]. simpl.
    now rewrite (Hc n l a b Same Above Wc), (Hd n l a b Same Above Wd).
Qed.

(** Обмен eigen-переменных одного уровня выше [level] соотносит переименованный
    корректный контекст с исходным: для замыканий используются совпадение
    программных формул и поточечное равенство окружений, а не равенство
    функций или списков как объектов. *)
Lemma swap_context_fixed :
  forall d n level a b,
  snd a = snd b -> level < snd a -> PF.context_wf n level d ->
  lifting_context_rel (rename_full_context (eigen_swap a b) d) d.
Proof.
  intros d n level a b Same Above WF.
  assert (R : forall c, In c d ->
    lifting_closure_rel (rename_full_closure (eigen_swap a b) c) c).
  { intros [B cl env] InC.
    pose proof WF as W.
    apply Forall_forall with
      (x := {| PF.closure_binders := B; PF.closure_clause := cl;
               PF.closure_env := env |}) in W; [|exact InC].
    destruct W as [WE WC]. unfold rename_full_closure. simpl.
    rewrite (proj2 swap_formulas_fixed B cl n level a b Same Above WC).
    constructor. intros x. unfold rename_full_env.
    change (lifting_rename_term (eigen_swap a b) (env x) = env x).
    apply eigen_swap_scoped_fixed with (level := level); try assumption.
    exact (proj2 (WE x)). }
  split.
  - intros c I. unfold rename_full_context in I.
    apply in_map_iff in I. destruct I as [c0 [<- I]].
    exists c0. split; [exact I|now apply R].
  - intros c I. exists (rename_full_closure (eigen_swap a b) c).
    split; [unfold rename_full_context; now apply in_map|now apply R].
Qed.

(** Терм формулы, корректный при [n] и [level], не различает подстановки,
    совпадающие на логических переменных этой области. Связанные переменные
    и eigen-переменные таким применением подстановки не заменяются. *)
Lemma solution_term_scoped_agree :
  forall B (t : term B) n level rho sigma,
  PF.formula_term_wf n level t -> scoped_agree n level rho sigma ->
  solution_term rho t = solution_term sigma t.
Proof.
  intros B t. induction t as [x|x|z|c|a IHa b IHb];
    intros n level rho sigma W Agree; simpl in *; try reflexivity.
  - destruct W as [Id Lev]. now rewrite (Agree x Id Lev).
  - destruct W as [Wa Wb]. now rewrite (IHa n level rho sigma Wa Agree),
      (IHb n level rho sigma Wb Agree).
Qed.

(** Совпадение на допустимых именах переносится на весь взаимный синтаксис
    чистых целей и программных формул, без исключения вложенных переводов. *)
Lemma solution_formulas_scoped_agree :
  (forall B (g : PF.goal B) n level rho sigma,
    PF.goal_wf n level g -> scoped_agree n level rho sigma ->
    solution_goal rho g = solution_goal sigma g) /\
  (forall B (c : PF.clause B) n level rho sigma,
    PF.clause_wf n level c -> scoped_agree n level rho sigma ->
    solution_clause rho c = solution_clause sigma c).
Proof.
  apply PF.formula_mutual_ind.
  - intros B p t n l rho sigma W A. simpl. f_equal.
    eapply solution_term_scoped_agree; eauto.
  - intros B a b n l rho sigma [Wa Wb] A. simpl. f_equal;
      eapply solution_term_scoped_agree; eauto.
  - intros. reflexivity.
  - intros. reflexivity.
  - intros B a Ha b Hb n l rho sigma [Wa Wb] A. simpl.
    rewrite (Ha n l rho sigma Wa A), (Hb n l rho sigma Wb A). reflexivity.
  - intros B a Ha b Hb n l rho sigma [Wa Wb] A. simpl.
    rewrite (Ha n l rho sigma Wa A), (Hb n l rho sigma Wb A). reflexivity.
  - intros B g Hg n l rho sigma W A. simpl. now rewrite (Hg n l rho sigma W A).
  - intros B g Hg n l rho sigma W A. simpl. now rewrite (Hg n l rho sigma W A).
  - intros B c Hc g Hg n l rho sigma [Wc Wg] A. simpl.
    now rewrite (Hc n l rho sigma Wc A), (Hg n l rho sigma Wg A).
  - intros B p t n l rho sigma W A. simpl. f_equal.
    eapply solution_term_scoped_agree; eauto.
  - intros B g Hg p t n l rho sigma [Wg Wt] A. simpl.
    rewrite (Hg n l rho sigma Wg A).
    rewrite (solution_term_scoped_agree B t n l rho sigma Wt A). reflexivity.
  - intros B c Hc n l rho sigma W A. simpl. now rewrite (Hc n l rho sigma W A).
  - intros B c Hc d Hd n l rho sigma [Wc Wd] A. simpl.
    now rewrite (Hc n l rho sigma Wc A), (Hd n l rho sigma Wd A).
Qed.

(** Для корректного runtime-терма достаточно того же ограниченного
    совпадения, включая окружения замыканий. *)
Lemma instance_scoped_agree :
  forall t n level rho sigma,
  PF.runtime_wf n level t -> scoped_agree n level rho sigma ->
  instance rho t = instance sigma t.
Proof.
  intros t. induction t as [x|x|z|c|a IHa b IHb];
    intros n level rho sigma [Ids Sc] A; simpl in *; try reflexivity.
  - apply A; [apply Ids; left; reflexivity|exact Sc].
  - apply ids_below_pair in Ids as [Ia Ib]. destruct Sc as [Sa Sb].
    now rewrite (IHa n level rho sigma (conj Ia Sa) A),
      (IHb n level rho sigma (conj Ib Sb) A).
Qed.

(** Двойное преобразование одного корректного замыкания согласовано с
    однократным преобразованием, если композиция совпадает на области
    секвенции. Равенство функциональных окружений не требуется. *)
Lemma composed_solution_closure_rel :
  forall n level (c : PF.closure) rho sigma tau,
  PF.closure_wf n level c ->
  scoped_agree n level (fun x => instance rho (sigma x)) tau ->
  lifting_closure_rel
    (solution_closure rho (solution_closure sigma c))
    (solution_closure tau c).
Proof.
  intros n level [B cl env] rho sigma tau [WE WC] A.
  unfold solution_closure. simpl.
  rewrite (proj2 solution_goal_compose_both B cl rho sigma).
  rewrite (proj2 solution_formulas_scoped_agree B cl n level _ _ WC A).
  constructor. intros x. unfold solution_environment.
  rewrite instance_compose.
  eapply instance_scoped_agree; eauto.
Qed.

(** Двукратно и однократно преобразованные контексты соотносятся через
    [lifting_context_rel]: каждому замыканию одной стороны соответствует
    замыкание другой стороны с поточечно согласованным окружением. Здесь
    не требуется равенство функциональных окружений или списков контекста. *)
Lemma composed_solution_context_rel :
  forall n level d rho sigma tau,
  PF.context_wf n level d ->
  scoped_agree n level (fun x => instance rho (sigma x)) tau ->
  lifting_context_rel
    (solution_context rho (solution_context sigma d))
    (solution_context tau d).
Proof.
  intros n level d rho sigma tau WF A.
  assert (R : forall c, In c d ->
    lifting_closure_rel (solution_closure rho (solution_closure sigma c))
      (solution_closure tau c)).
  { intros c I. apply composed_solution_closure_rel with (n := n)
      (level := level); [|exact A].
    apply Forall_forall with (x := c) in WF; assumption. }
  unfold solution_context. rewrite map_map. split; intros c I;
    apply in_map_iff in I; destruct I as [c0 [<- I]].
  - exists (solution_closure tau c0). split; [now apply in_map|].
    now apply R.
  - exists (solution_closure rho (solution_closure sigma c0)).
    split; [apply in_map_iff; exists c0; split; [reflexivity|exact I]|].
    now apply R.
Qed.

(** Каноническое решение корректного контекста корректно на максимуме
    прежней границы и счётчика корректного выходного состояния. Для каждого
    замыкания отдельно сохраняется корректность окружения и формулы. *)
Lemma canonical_context_wf :
  forall d n level out (Sout : store_normalizes (store out)),
  PF.context_wf n level d -> RS.state_wf out ->
  PF.context_wf (Nat.max n (next_id out)) level
    (solution_context (normal_substitution (store out) Sout) d).
Proof.
  intros d n level out Sout W [Fresh [Norm Scope]].
  unfold PF.context_wf, solution_context in *.
  apply Forall_map. eapply Forall_impl; [|exact W].
  intros [B cl env] [EW CW]. simpl in *.
  split.
  - apply answer_environment_wf; assumption.
  - exact (proj2 solution_formulas_wf_both B cl n level out Sout
      Fresh Scope CW).
Qed.

(** Продвижение вывода от промежуточного к конечному хранилищу. Обе
    нормализации предъявлены, оба состояния корректны, конечное хранилище
    расширяет поиск связей промежуточного, а исходные контекст, окружение и
    цель корректны при [n] и [level]. Тогда вывод секвенции после
    промежуточной подстановки переносится на конечную с некоторой не меньшей
    границей имён и тем же уровнем. Ограниченная подстановка действует на
    логические переменные и не изменяет eigen-переменные. *)
Theorem canonical_uniform_transport :
  forall B (d : PF.context) (env : environment B) (g : PF.goal B)
    n level mid out
    (Smid : store_normalizes (store mid))
    (Sout : store_normalizes (store out)) bound,
  PF.context_wf n level d -> PF.environment_wf n level env ->
  PF.goal_wf n level g ->
  RS.state_wf mid -> RS.state_wf out ->
  lookup_extends (store mid) (store out) ->
  uniform bound level
    (solution_context (normal_substitution (store mid) Smid) d)
    B (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid) g) ->
  exists bound', bound <= bound' /\
  uniform bound' level
    (solution_context (normal_substitution (store out) Sout) d)
    B (solution_environment (normal_substitution (store out) Sout) env)
    (solution_goal (normal_substitution (store out) Sout) g).
Proof.
  intros B d env g n level mid out Smid Sout bound WD WE WG WM WO Ext U.
  set (cutoff := Nat.max n (next_id mid)).
  set (rho := bounded_answer_substitution out Sout cutoff level).
  set (sigma := normal_substitution (store mid) Smid).
  set (tau := normal_substitution (store out) Sout).
  set (bound' := Nat.max bound (Nat.max cutoff (next_id out))).
  assert (Agree : scoped_agree n level (fun x => instance rho (sigma x)) tau).
  { intros x Id Lev. unfold rho, sigma, tau, cutoff.
    eapply bounded_canonical_lookup_factor; eauto. }
  assert (RW : substitution_wf bound' level rho).
  { unfold rho, bound'.
    eapply (substitution_wf_mono (Nat.max cutoff (next_id out))
      (Nat.max bound (Nat.max cutoff (next_id out))) level level);
      [apply Nat.le_max_r|lia|].
    apply bounded_answer_substitution_wf. exact WO. }
  assert (Raised : uniform bound' level (solution_context sigma d) B
    (solution_environment sigma env) (solution_goal sigma g)).
  { eapply uniform_bound_raise; [exact U|]. unfold bound'. apply Nat.le_max_l. }
  pose proof (uniform_substitute bound' level (solution_context sigma d) B
    (solution_environment sigma env) (solution_goal sigma g) Raised rho RW)
    as Sub.
  rewrite (proj1 solution_goal_compose_both B g rho sigma) in Sub.
  rewrite (proj1 solution_formulas_scoped_agree B g n level _ _ WG Agree)
    in Sub.
  exists bound'. split; [unfold bound'; apply Nat.le_max_l|].
  eapply (proj1 lifting_uniform_pointwise_mutual); [exact Sub| |].
  - eapply composed_solution_context_rel; eauto.
  - intros x. unfold solution_environment.
    rewrite instance_compose. eapply instance_scoped_agree; eauto.
Qed.

(** * Сведение конечного ответа к равномерному выводу

    Единственная локальная гипотеза ниже касается конкретных результатов
    [prepare] и [derive_ctx]. Она не утверждает реализуемости произвольной
    программной формулы и не содержит общей корректности поиска. Общая
    индукция доказана при этой явно предъявленной гипотезе; доказательство
    самой гипотезы находится в [RuleDerivedUniform]. *)

(** Локальное обязательство forward-шага. Запрос действительно выдаёт
    промежуточный ответ [mid]; его uniform-вывод на [mid] поступает из
    индукционного предположения по меньшей субтрассе. Кроме него требуются
    вывод запроса на [out] и вывод продолжения на [out] с конкретной
    производной, вычисленной на [mid]. При корректности состояний, расширении
    хранилища от [mid] к [out] и границе, покрывающей все три счётчика,
    контракт заменяет производную переведённым законом в выводе продолжения.
    Вывод запроса на [out] затем используется для внешней конъюнкции.
    Граница не фиксируется равной счётчику; вложенные [GRule] не запрещены. *)
Definition concrete_forward_uniform : Prop :=
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid
    (Smid : store_normalizes (store mid)) out
    (Sout : store_normalizes (store out)) bound,
  RS.prepare_wf ctx env level q n a d k s ->
  RP.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  emits (RS.RLeaf ctx env level q prepared) mid ->
  RS.state_wf mid -> RS.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= bound ->
  let rho := normal_substitution (store out) Sout in
  let base := solution_context rho (RSound.translate_context ctx) in
  let ee := solution_environment rho env in
  let derived :=
    {| PF.closure_binders := B;
       PF.closure_clause :=
         RT.translate_clause
           (RD.derive_ctx mid Smid env q a' d' vs sigma ctx);
       PF.closure_env := env |} in
  let law :=
    {| PF.closure_binders := B;
       PF.closure_clause := RT.law n (RT.translate_goal a)
         (RT.translate_clause d);
       PF.closure_env := env |} in
  uniform bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RSound.translate_context ctx))
    B (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RT.translate_goal q)) ->
  uniform bound level base B ee (solution_goal rho (RT.translate_goal q)) ->
  uniform bound level (solution_closure rho derived :: base) B ee
    (solution_goal rho (RT.translate_goal k)) ->
  uniform bound level (solution_closure rho law :: base) B ee
    (solution_goal rho (RT.translate_goal k)).

(** Последняя чистая композиция: вывод запроса и вывод продолжения с
    добавленной программной формулой [law] дают конъюнкцию запроса и
    импликации. Это чисто синтаксический шаг на любой заданной границе и
    при любом уровне; замену производной обеспечивает отдельный контракт. *)
Lemma rule_uniform_introduction :
  forall B (base : PF.context) (env : environment B) level bound
    (rho : variable -> runtime_term) (q k : PF.goal B)
    (law : PF.clause B),
  uniform bound level base B (solution_environment rho env)
    (solution_goal rho q) ->
  uniform bound level
    (solution_closure rho
      {| PF.closure_binders := B; PF.closure_clause := law;
         PF.closure_env := env |} :: base)
    B (solution_environment rho env) (solution_goal rho k) ->
  uniform bound level base B (solution_environment rho env)
    (solution_goal rho (PF.GAnd q (PF.GImplies law k))).
Proof.
  intros B base env level bound rho q k law Q K.
  simpl. apply U_and; [exact Q|]. apply U_implies. exact K.
Qed.

(** [bounded_emits n t out] свидетельствует об ответе не более чем за [n]
    шагов, включая выдающий шаг. Это логическая оценка конечной трассы,
    а не вычислительный запас шагов поиска. *)
Inductive bounded_emits : nat -> RS.search_tree -> state -> Prop :=
| Bounded_answer : forall n t out next,
    RS.step t (RS.RAnswer out) next ->
    bounded_emits (S n) t out
| Bounded_step : forall n t lab u out,
    RS.step t lab (RS.RRunning u) ->
    bounded_emits n u out -> bounded_emits (S n) t out.

(** Добавление запаса шагов не изменяет ответа. *)
Lemma bounded_emits_mono : forall n t out,
  bounded_emits n t out ->
  forall m, n <= m -> bounded_emits m t out.
Proof.
  intros n t out H. induction H as
    [n t out next Step|n t lab u out Step E IH]; intros m Le.
  - destruct m; [lia|]. constructor 1 with (next := next). exact Step.
  - destruct m; [lia|]. eapply Bounded_step; [exact Step|].
    apply IH. lia.
Qed.

(** Любой фактический конечный ответ имеет конечную оценку числа шагов. *)
Lemma emits_has_bound : forall t out, emits t out ->
  exists n, bounded_emits n t out.
Proof.
  intros t out E. induction E as
    [t out next Step|t lab u out Step E [n IH]].
  - exists 1. eapply Bounded_answer; exact Step.
  - exists (S n). eapply Bounded_step; eassumption.
Qed.

(** Ограниченный ответ действительно является ответом LTS. *)
Lemma bounded_emits_sound : forall n t out,
  bounded_emits n t out -> emits t out.
Proof.
  intros n t out H. induction H.
  - eapply Emits_answer; eassumption.
  - eapply Emits_step; eassumption.
Qed.

(** Атрибуция суммы сохраняет ту же оценку числа шагов, в том числе при
    перестановке ветвей планировщиком. *)
Lemma bounded_sum_factor : forall n l r out,
  bounded_emits n (RS.RSum l r) out ->
  bounded_emits n l out \/ bounded_emits n r out.
Proof.
  induction n as [|n IH]; intros l r out E.
  - inversion E.
  - inversion E as [n0 t out0 next Step|n0 t lab u out0 Step Sub];
      subst.
    + destruct (step_sum_inv l r (RS.RAnswer out) next Step)
        as [[l' [Sl Eq]]|[Sl Eq]];
        left; eapply Bounded_answer; exact Sl.
    + destruct (step_sum_inv l r lab (RS.RRunning u) Step)
        as [[l' [Sl Eq]]|[Sl Eq]].
      * injection Eq as Hu. subst u.
        destruct (IH r l' out Sub) as [Er|El].
        -- right. eapply bounded_emits_mono; [exact Er|lia].
        -- left. eapply Bounded_step; eassumption.
      * injection Eq as Hu. subst u.
        right. eapply bounded_emits_mono; [exact Sub|lia].
Qed.

(** Если ответ произведения ограничен [S n] шагами, то существуют
    промежуточный ответ левого дерева и ответ продолжения из этого состояния,
    каждый с оценкой [n]. Это строгие меньшие оценки относительно данной
    оценки, а не утверждение о точной длине произвольно выбранных трасс.
    В случае [answer-more] атрибуция суммы сначала отделяет
    продолжение от отложенного произведения; во втором случае индукция
    применяется к отложенному произведению. *)
Theorem bounded_product_factor : forall n left k out,
  bounded_emits (S n) (RS.RProduct left k) out ->
  exists mid, bounded_emits n left mid /\
    bounded_emits n (RS.resume k mid) out.
Proof.
  induction n as [|n IH]; intros left k out E.
  - inversion E as [n0 t out0 next Step|n0 t lab u out0 Step Sub];
      subst.
    + exfalso. eapply product_step_not_answer; eassumption.
    + inversion Sub.
  - inversion E as [n0 t out0 next Step|n0 t lab u out0 Step Sub];
      subst.
    + exfalso. eapply product_step_not_answer; eassumption.
    + destruct (step_product_inv left k lab (RS.RRunning u) Step)
        as [_ Cases].
      destruct Cases as
        [[l [Silent [Sl Eq]]]|[[l [l' [Silent [Sl Eq]]]]|
          [[mid [Sl Eq]]|[mid [l' [Sl Eq]]]]]].
      * discriminate Eq.
      * injection Eq as Hu. subst u.
        destruct (IH l' k out Sub) as [mid [Left Cont]].
        exists mid. split.
        -- eapply Bounded_step; eassumption.
        -- eapply bounded_emits_mono; [exact Cont|lia].
      * injection Eq as Hu. subst u.
        exists mid. split.
        -- eapply Bounded_answer. exact Sl.
        -- exact Sub.
      * injection Eq as Hu. subst u.
        destruct (bounded_sum_factor _ _ _ _ Sub) as [Cont|Other].
        -- exists mid. split.
           ++ eapply Bounded_answer. exact Sl.
           ++ exact Cont.
        -- destruct (IH l' k out Other) as [mid' [Left Cont]].
           exists mid'. split.
           ++ eapply Bounded_step; eassumption.
           ++ eapply bounded_emits_mono; [exact Cont|lia].
Qed.

(** Аналогичная факторизация для правила даёт оценку [n] каждому из двух
    ответов при исходной оценке [S n] и предъявляет сертификат нормализации
    промежуточного хранилища, с которым запущено продолжение. *)
Theorem bounded_rule_product_factor : forall n left k out,
  bounded_emits (S n) (RS.RRuleProduct left k) out ->
  exists mid (S : store_normalizes (store mid)),
    bounded_emits n left mid /\
    bounded_emits n (RS.resume_rule k mid S) out.
Proof.
  induction n as [|n IH]; intros left k out E.
  - inversion E as [n0 t out0 next Step|n0 t lab u out0 Step Sub];
      subst.
    + exfalso. eapply rule_product_step_not_answer; eassumption.
    + inversion Sub.
  - inversion E as [n0 t out0 next Step|n0 t lab u out0 Step Sub];
      subst.
    + exfalso. eapply rule_product_step_not_answer; eassumption.
    + destruct (step_rule_product_inv left k lab (RS.RRunning u) Step)
        as [_ Cases].
      destruct Cases as
        [[l [Silent [Sl Eq]]]|[[l [l' [Silent [Sl Eq]]]]|
          [[mid [Smid [Sl Eq]]]|[mid [Smid [l' [Sl Eq]]]]]]].
      * discriminate Eq.
      * injection Eq as Hu. subst u.
        destruct (IH l' k out Sub) as [mid [Smid [Left Cont]]].
        exists mid, Smid. split.
        -- eapply Bounded_step; eassumption.
        -- eapply bounded_emits_mono; [exact Cont|lia].
      * injection Eq as Hu. subst u.
        exists mid, Smid. split.
        -- eapply Bounded_answer. exact Sl.
        -- exact Sub.
      * injection Eq as Hu. subst u.
        destruct (bounded_sum_factor _ _ _ _ Sub) as [Cont|Other].
        -- exists mid, Smid. split.
           ++ eapply Bounded_answer. exact Sl.
           ++ exact Cont.
        -- destruct (IH l' k out Other) as [mid' [Smid' [Left Cont]]].
           exists mid', Smid'. split.
           ++ eapply Bounded_step; eassumption.
           ++ eapply bounded_emits_mono; [exact Cont|lia].
Qed.

(** Для конъюнкции оба подответа имеют меньший бюджет, чем исходный лист;
    правый лист начинается с фактического ответа левого. *)
Lemma bounded_and_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (a b : RF.goal B) s out,
  bounded_emits (S fuel) (RS.RLeaf ctx env level (RF.GAnd a b) s) out ->
  exists mid,
    bounded_emits fuel (RS.RLeaf ctx env level a s) mid /\
    bounded_emits fuel (RS.RLeaf ctx env level b mid) out.
Proof.
  intros fuel B ctx env level a b s out E.
  inversion E as [n t out0 next Step|n t lab u out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    injection G as _ Eq. subst u.
    destruct fuel as [|fuel]; [inversion Sub|].
    destruct (bounded_product_factor fuel _ _ _ Sub) as [mid [L R]].
    exists mid. split.
    + eapply bounded_emits_mono; [exact L|lia].
    + eapply bounded_emits_mono; [exact R|lia].
Qed.

(** Из структурного инварианта следует корректность каждого конечного
    ответа и монотонность счётчика, в том числе после вложенного [GRule]. *)
Lemma bounded_answer_safe : forall n t out,
  bounded_emits n t out ->
  forall bound, RuleSearchInvariants.tree_structural bound t ->
    RS.state_wf out /\ bound <= next_id out.
Proof.
  intros n t out E. induction E as
    [n t out next Step|n t lab u out Step Sub IH]; intros bound W.
  - exact (proj2 (RuleSearchInvariants.structural_step t
      (RS.RAnswer out) next bound W Step)).
  - apply IH. exact (proj1 (RuleSearchInvariants.structural_step t
      lab (RS.RRunning u) bound W Step)).
Qed.

(** Для исходного листа это даёт нормализуемость и область видимости
    конечного хранилища, а не только предъявляемый извне сертификат. *)
Corollary bounded_leaf_answer_safe :
  forall n B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s out,
  RS.leaf_wf ctx env level g s ->
  bounded_emits n (RS.RLeaf ctx env level g s) out ->
  RS.state_wf out /\ next_id s <= next_id out.
Proof.
  intros n B ctx env level g s out W E.
  eapply bounded_answer_safe; [exact E|].
  apply RuleSearchInvariants.leaf_structural_initial. exact W.
Qed.

(** Полный локальный случай успешного [GRule] после факторизации: на одной
    конечной подстановке вводятся конъюнкция и импликация, а производная
    заменяется только экземпляром конкретного forward-обязательства. *)
Theorem concrete_rule_uniform :
  concrete_forward_uniform ->
  forall B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B)
    s (Sin : store_normalizes (store s))
    vs a' d' sigma prepared mid
    (Smid : store_normalizes (store mid)) out
    (Sout : store_normalizes (store out)) bound,
  RS.prepare_wf ctx env level q n a d k s ->
  RP.prepare level s Sin env q n a d =
    Some (vs, a', d', sigma, prepared) ->
  emits (RS.RLeaf ctx env level q prepared) mid ->
  RS.state_wf mid -> RS.state_wf out ->
  lookup_extends (store mid) (store out) ->
  next_id s <= bound -> next_id mid <= bound -> next_id out <= bound ->
  let rho := normal_substitution (store out) Sout in
  let base := solution_context rho (RSound.translate_context ctx) in
  let ee := solution_environment rho env in
  let derived :=
    {| PF.closure_binders := B;
       PF.closure_clause :=
         RT.translate_clause
           (RD.derive_ctx mid Smid env q a' d' vs sigma ctx);
       PF.closure_env := env |} in
  uniform bound level
    (solution_context (normal_substitution (store mid) Smid)
      (RSound.translate_context ctx))
    B (solution_environment (normal_substitution (store mid) Smid) env)
    (solution_goal (normal_substitution (store mid) Smid)
      (RT.translate_goal q)) ->
  uniform bound level base B ee (solution_goal rho (RT.translate_goal q)) ->
  uniform bound level (solution_closure rho derived :: base) B ee
    (solution_goal rho (RT.translate_goal k)) ->
  uniform bound level base B ee
    (solution_goal rho (RT.translate_goal (RF.GRule q n a d k))).
Proof.
  intros Forward B ctx env level q n a d k s Sin vs a' d' sigma
    prepared mid Smid out Sout bound W P E WM WO Ext Ns Nm No.
  cbn zeta. intros Qmid Q K.
  cbn [RT.translate_goal].
  eapply rule_uniform_introduction; [exact Q|].
  eapply (Forward B ctx env level q n a d k s Sin vs a' d' sigma
    prepared mid Smid out Sout bound); eassumption.
Qed.

(** Случай истинности завершён для любого числа шагов: её лист отвечает сразу
    и не имеет продолжающего шага. *)
Theorem bounded_true_uniform :
  forall fuel B (ctx : RF.context) (env : environment B) level s out,
  bounded_emits fuel (RS.RLeaf ctx env level RF.GTrue s) out ->
  forall Sout : store_normalizes (store out),
  exists bound, next_id s <= bound /\
    uniform bound level
      (solution_context (normal_substitution (store out) Sout)
        (RSound.translate_context ctx))
      B (solution_environment (normal_substitution (store out) Sout) env)
      (solution_goal (normal_substitution (store out) Sout)
        (RT.translate_goal RF.GTrue)).
Proof.
  intros fuel B ctx env level s out E.
  inversion E as [n t out0 next Step|n t lab u out0 Step Sub]; subst.
  - inversion Step; subst. intros Sout. exists (next_id out).
    split; [lia|]. apply U_true.
  - inversion Step.
Qed.

(** Локальный случай успешной унификации: равенство образов выводится из
    корректности унификации, а запас границы можно увеличить. *)
Theorem rule_eq_success_uniform :
  forall B (ctx : RF.context) (env : environment B) level
    (a b : term B) s out
    (Sout : store_normalizes (store out)),
  Unification.unify [(instantiate env a, instantiate env b)] s (Some out) ->
  forall bound, next_id s <= bound -> next_id out <= bound ->
  uniform bound level
    (solution_context (normal_substitution (store out) Sout)
      (RSound.translate_context ctx))
    B (solution_environment (normal_substitution (store out) Sout) env)
    (solution_goal (normal_substitution (store out) Sout)
      (RT.translate_goal (RF.GEq a b))).
Proof.
  intros B ctx env level a b s out Sout U bound _ Hbound.
  eapply uniform_bound_raise; [|exact Hbound].
  apply leaf_eq_uniform with (s := s). exact U.
Qed.

(** Равенство не делает продолжающих шагов. Граф шага позволяет извлечь
    настоящую унификацию без равенства зависимых доказательств. *)
Theorem bounded_eq_uniform :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (a b : term B) s out,
  bounded_emits fuel (RS.RLeaf ctx env level (RF.GEq a b) s) out ->
  forall Sout : store_normalizes (store out),
  exists bound, next_id s <= bound /\
    uniform bound level
      (solution_context (normal_substitution (store out) Sout)
        (RSound.translate_context ctx))
      B (solution_environment (normal_substitution (store out) Sout) env)
      (solution_goal (normal_substitution (store out) Sout)
        (RT.translate_goal (RF.GEq a b))).
Proof.
  intros fuel B ctx env level a b s out E.
  inversion E as [n t out0 next Step|n t lab u out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    destruct G as [r [U Eq]]. destruct r as [res|].
    + cbn [RuleSearchSchedulingStepDeterminism.unify_answer] in Eq.
      injection Eq as Eout _. subst res.
      intros Sout. exists (Nat.max (next_id s) (next_id out)). split.
      * apply Nat.le_max_l.
      * eapply rule_eq_success_uniform; [exact U|apply Nat.le_max_l|
          apply Nat.le_max_r].
    + discriminate Eq.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    destruct G as [[res|] [U Eq]];
      cbn [RuleSearchSchedulingStepDeterminism.unify_answer] in Eq; discriminate Eq.
Qed.

(** Ложь никогда не выдаёт конечного ответа. *)
Lemma bounded_false_no_answer :
  forall fuel B (ctx : RF.context) (env : environment B) level s out,
  ~ bounded_emits fuel (RS.RLeaf ctx env level RF.GFalse s) out.
Proof.
  intros fuel B ctx env level s out E.
  inversion E as [n t out0 next Step|n t lab u out0 Step Sub]; subst;
    pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G;
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G; discriminate G.
Qed.

(** При дизъюнкции первый шаг детерминирован; затем атрибуция суммы
    выбирает отвечающую ветвь с строго меньшим бюджетом. *)
Lemma bounded_or_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (a b : RF.goal B) s out,
  bounded_emits (S fuel) (RS.RLeaf ctx env level (RF.GOr a b) s) out ->
  bounded_emits fuel (RS.RLeaf ctx env level a s) out \/
  bounded_emits fuel (RS.RLeaf ctx env level b s) out.
Proof.
  intros fuel B ctx env level a b s out E.
  inversion E as [n t out0 next Step|n t lab u out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    injection G as _ Eq. subst u.
    eapply bounded_sum_factor. exact Sub.
Qed.

(** Импликация за один шаг добавляет именно своё лексическое замыкание. *)
Lemma bounded_implies_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (d : RF.clause B) (g : RF.goal B) s out,
  bounded_emits (S fuel) (RS.RLeaf ctx env level (RF.GImplies d g) s) out ->
  bounded_emits fuel
    (RS.RLeaf
      ({| RF.closure_binders := B; RF.closure_clause := d;
          RF.closure_env := env |} :: ctx) env level g s) out.
Proof.
  intros fuel B ctx env level d g s out E.
  inversion E as [n t out0 next Step|n t lab u out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    injection G as _ Eq. subst u. exact Sub.
Qed.

(** Экзистенциальный шаг выделяет фактическую свежую логическую переменную. *)
Lemma bounded_exists_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (g : RF.goal (option B)) s out,
  bounded_emits (S fuel) (RS.RLeaf ctx env level (RF.GExists g) s) out ->
  bounded_emits fuel
    (RS.RLeaf ctx (extend_environment (fst (fresh level s)) env)
      level g (snd (fresh level s))) out.
Proof.
  intros fuel B ctx env level g s out E.
  inversion E as [n t out0 next Step|n t lab u out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    injection G as _ Eq. subst u. exact Sub.
Qed.

(** Всеобщный шаг выделяет eigen-переменную следующего уровня. *)
Lemma bounded_forall_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (g : RF.goal (option B)) s out,
  bounded_emits (S fuel) (RS.RLeaf ctx env level (RF.GForall g) s) out ->
  bounded_emits fuel
    (RS.RLeaf ctx
      (extend_environment (EVar (next_id s, S level)) env) (S level) g
      {| store := store s; next_id := S (next_id s) |}) out.
Proof.
  intros fuel B ctx env level g s out E.
  inversion E as [n t out0 next Step|n t lab u out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    injection G as _ Eq. subst u. exact Sub.
Qed.

(** Атом после единственного внутреннего шага запускает выбор исходного
    контекста с раскрытым аргументом. *)
Lemma bounded_atom_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    p (t : term B) s out,
  bounded_emits (S fuel) (RS.RLeaf ctx env level (RF.GAtom p t) s) out ->
  bounded_emits fuel
    (RS.RSelect ctx ctx level p (instantiate env t) s) out.
Proof.
  intros fuel B ctx env level p t s out E.
  inversion E as [n u out0 next Step|n u lab v out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    injection G as _ Eq. subst v. exact Sub.
Qed.

(** Конечный выбор обязательно выдаёт ответ через одно из замыканий в
    списке [remaining]. Оценка длины при переходе к обратной цепочке не
    увеличивается, но здесь не утверждается строгое уменьшение. Перестановки
    сумм учитываются атрибуцией; полная программа [ctx] не меняется. *)
Lemma bounded_select_factor :
  forall fuel ctx remaining level p target s out,
  bounded_emits fuel (RS.RSelect ctx remaining level p target s) out ->
  exists c, In c remaining /\
    bounded_emits fuel
      (RS.RBackchain ctx (RF.closure_env c) level
        (RF.closure_clause c) p target s) out.
Proof.
  induction fuel as [|fuel IH]; intros ctx remaining level p target s out E.
  - inversion E.
  - destruct remaining as [|[B cl env] rest].
    + inversion E as [n u out0 next Step|n u lab v out0 Step Sub]; subst;
        pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G;
        cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G; discriminate G.
    + inversion E as [n u out0 next Step|n u lab v out0 Step Sub]; subst.
      * pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step)
          as G.
        cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
      * pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step)
          as G.
        cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
        injection G as _ Eq. subst v.
        destruct (bounded_sum_factor _ _ _ _ Sub) as [Back|Later].
        -- exists {| RF.closure_binders := B; RF.closure_clause := cl;
                     RF.closure_env := env |}.
           split; [left; reflexivity|].
           eapply bounded_emits_mono; [exact Back|lia].
        -- destruct (IH ctx rest level p target s out Later) as [c [InC Back]].
           exists c. split; [right; exact InC|].
           eapply bounded_emits_mono; [exact Back|lia].
Qed.

(** Базовый случай обратной цепочки: факт может ответить только при
    совпадении предикатов и успешной унификации раскрытой головы. *)
Lemma bounded_back_fact_unifies :
  forall fuel B (ctx : RF.context) (env : environment B) level
    p h target s out predicate,
  bounded_emits fuel
    (RS.RBackchain ctx env level (RF.DAtom predicate h) p target s) out ->
  predicate = p /\
  Unification.unify [(instantiate env h, target)] s (Some out).
Proof.
  intros fuel B ctx env level p h target s out predicate E.
  inversion E as [n u out0 next Step|n u lab v out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    destruct (Nat.eq_dec predicate p) as [EqPred|Ne].
    + destruct G as [r [U Eq]]. destruct r as [res|].
      * cbn [RuleSearchSchedulingStepDeterminism.unify_answer] in Eq.
        injection Eq as Eout _. subst res. auto.
      * discriminate Eq.
    + discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    destruct (Nat.eq_dec predicate p).
    + destruct G as [[res|] [U Eq]];
        cbn [RuleSearchSchedulingStepDeterminism.unify_answer] in Eq; discriminate Eq.
    + discriminate G.
Qed.

(** Успешная обратная цепочка факта даёт равномерный обратный вывод на любой
    границе при предъявленной нормализуемости выходного хранилища:
    унификация обеспечивает равенство после нормализации ответа. *)
Lemma bounded_back_fact_uniform :
  forall fuel B (ctx : RF.context) (env : environment B) level
    p h target s out predicate (Sout : store_normalizes (store out)) bound,
  bounded_emits fuel
    (RS.RBackchain ctx env level (RF.DAtom predicate h) p target s) out ->
  uniform_back bound level
    (solution_context (normal_substitution (store out) Sout)
      (RSound.translate_context ctx))
    B (solution_environment (normal_substitution (store out) Sout) env)
    (solution_clause (normal_substitution (store out) Sout)
      (RT.translate_clause (RF.DAtom predicate h))) p
    (instance (normal_substitution (store out) Sout) target).
Proof.
  intros fuel B ctx env level p h target s out predicate Sout bound E.
  destruct (bounded_back_fact_unifies _ _ _ _ _ _ _ _ _ _ _ E) as [Eq U].
  subst predicate. simpl. apply UB_fact.
  exact (unify_canonical_head_eq B env h target s out Sout U).
Qed.

(** Обратная цепочка правила сначала унифицирует голову и продолжает
    поиском тела на полученном состоянии; ответ тела имеет меньший бюджет. *)
Lemma bounded_back_rule_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (body : RF.goal B) predicate h p target s out,
  bounded_emits (S fuel)
    (RS.RBackchain ctx env level (RF.DImplies body predicate h) p target s) out ->
  predicate = p /\
  exists mid,
    Unification.unify [(instantiate env h, target)] s (Some mid) /\
    bounded_emits fuel (RS.RLeaf ctx env level body mid) out.
Proof.
  intros fuel B ctx env level body predicate h p target s out E.
  inversion E as [n u out0 next Step|n u lab v out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    destruct (Nat.eq_dec predicate p).
    + destruct G as [[mid|] [U Eq]];
        cbn [RuleSearchSchedulingStepDeterminism.unify_body] in Eq; discriminate Eq.
    + discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    destruct (Nat.eq_dec predicate p) as [Equal|Different].
    + destruct G as [[mid|] [U Eq]].
      * cbn [RuleSearchSchedulingStepDeterminism.unify_body] in Eq.
        injection Eq as _ Ev. subst v. split; [exact Equal|].
        exists mid. split; assumption.
      * discriminate Eq.
    + discriminate G.
Qed.

(** Конъюнкция программных формул отвечает через один из своих
    конъюнктов; её шаг и последующая сумма дают строгую оценку длины. *)
Lemma bounded_back_and_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (a b : RF.clause B) p target s out,
  bounded_emits (S fuel)
    (RS.RBackchain ctx env level (RF.DAnd a b) p target s) out ->
  bounded_emits fuel (RS.RBackchain ctx env level a p target s) out \/
  bounded_emits fuel (RS.RBackchain ctx env level b p target s) out.
Proof.
  intros fuel B ctx env level a b p target s out E.
  inversion E as [n u out0 next Step|n u lab v out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    injection G as _ Eq. subst v. eapply bounded_sum_factor. exact Sub.
Qed.

(** Всеобщая программная формула специализируется на свежей логической
    переменной, выделенной настоящим шагом LTS. *)
Lemma bounded_back_forall_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (cl : RF.clause (option B)) p target s out,
  bounded_emits (S fuel)
    (RS.RBackchain ctx env level (RF.DForall cl) p target s) out ->
  bounded_emits fuel
    (RS.RBackchain ctx (extend_environment (fst (fresh level s)) env) level
      cl p target (snd (fresh level s))) out.
Proof.
  intros fuel B ctx env level cl p target s out E.
  inversion E as [n u out0 next Step|n u lab v out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    injection G as _ Eq. subst v. exact Sub.
Qed.

(** Взаимная часть индукции: предположение о целях относится только к
    ответам с заданной верхней оценкой. Обратная цепочка разбирается
    отдельной индукцией по её фактической длине; тело правила имеет меньшую
    оценку и передаётся индукции по целям. *)
Lemma bounded_back_uniform_mutual :
  forall budget,
  (forall B (ctx : RF.context) (env : environment B) level
      (g : RF.goal B) s out,
    RS.leaf_wf ctx env level g s ->
    bounded_emits budget (RS.RLeaf ctx env level g s) out ->
    forall Sout : store_normalizes (store out),
    exists bound, next_id s <= bound /\
      uniform bound level
        (solution_context (normal_substitution (store out) Sout)
          (RSound.translate_context ctx))
        B (solution_environment (normal_substitution (store out) Sout) env)
        (solution_goal (normal_substitution (store out) Sout)
          (RT.translate_goal g))) ->
  forall fuel, fuel <= budget ->
  forall B (ctx : RF.context) (env : environment B) level
    (cl : RF.clause B) p target s out,
  RS.backchain_wf ctx env level cl target s ->
  bounded_emits fuel (RS.RBackchain ctx env level cl p target s) out ->
  forall Sout : store_normalizes (store out),
  exists bound, next_id s <= bound /\
    uniform_back bound level
      (solution_context (normal_substitution (store out) Sout)
        (RSound.translate_context ctx))
      B (solution_environment (normal_substitution (store out) Sout) env)
      (solution_clause (normal_substitution (store out) Sout)
        (RT.translate_clause cl)) p
      (instance (normal_substitution (store out) Sout) target).
Proof.
  intros budget GoalIH fuel. induction fuel as [|fuel IH];
    intros Le B ctx env level cl p target s out W E Sout.
  - inversion E.
  - destruct cl as [B pred head|B body pred head|B cl|B a b].
    + exists (next_id s). split; [lia|].
      eapply bounded_back_fact_uniform. exact E.
    + destruct (bounded_back_rule_factor _ _ _ _ _ _ _ _ _ _ _ _ E)
        as [Equal [mid [Unify Body]]]. subst pred.
      destruct (RuleSearchInvariants.back_implies_success_wf
        _ _ _ _ _ _ _ _ _ _ _ W eq_refl Unify) as [BodyWF MidBound].
      assert (Body' : bounded_emits budget (RS.RLeaf ctx env level body mid) out).
      { eapply bounded_emits_mono; [exact Body|lia]. }
      destruct (GoalIH _ _ _ _ _ _ _ BodyWF Body' Sout) as [bound [Nb Ub]].
      destruct (emits_reaches _ _ (bounded_emits_sound _ _ _ Body))
        as [u [next [Reach Step]]].
      pose proof (leaf_answer_lookup_extends _ _ _ _ _ _ _ _ _ Reach Step)
        as Ext.
      exists bound. split; [lia|]. simpl. apply UB_rule.
      * rewrite instantiate_solution_term.
        eapply unify_equation_equality; [exact Unify|].
        eapply store_model_restrict; [exact Ext|apply normal_substitution_is_model].
      * exact Ub.
    + pose proof E as Child. apply bounded_back_forall_factor in Child.
      pose proof (RuleSearchInvariants.back_forall_wf _ _ _ _ _ _ _ W) as Wchild.
      destruct (IH ltac:(lia) _ _ _ _ _ _ _ _ _ Wchild Child Sout)
        as [bound [N U]].
      assert (OutWF : RS.state_wf out).
      { pose proof (bounded_answer_safe _ _ _ E (next_id s)
          (conj W (le_n _))) as [Safe _]. exact Safe. }
      set (big := Nat.max bound (Nat.max (S (next_id s)) (next_id out))).
      exists big. split.
      * unfold big. lia.
      * simpl. eapply UB_forall with
          (witness := normal_substitution (store out) Sout (next_id s, level)).
        -- destruct OutWF as [Fresh [Norm Scope]]. split.
           ++ eapply ids_below_mono.
              ** unfold big. apply Nat.le_max_r.
              ** apply rho_image_ids_below; [exact Fresh|simpl; lia].
           ++ apply rho_image_scoped; [exact Scope|simpl; lia].
        -- eapply uniform_back_env_pointwise.
           ++ eapply (proj2 lifting_uniform_bound_mutual); [exact U|].
              unfold big. apply Nat.le_max_l.
           ++ intros [x|]; reflexivity.
    + destruct (bounded_back_and_factor _ _ _ _ _ _ _ _ _ _ _ E)
        as [Left|Right].
      * assert (Wa : RS.backchain_wf ctx env level a target s).
        { destruct W as [Ws [Wc [We [[Wa Wb] Wt]]]].
          exact (conj Ws (conj Wc (conj We (conj Wa Wt)))). }
        destruct (IH ltac:(lia) _ _ _ _ _ _ _ _ _ Wa Left Sout)
          as [bound [N U]].
        exists bound. split; [exact N|]. simpl. now apply UB_and_l.
      * assert (Wb : RS.backchain_wf ctx env level b target s).
        { destruct W as [Ws [Wc [We [[Wa Wb] Wt]]]].
          exact (conj Ws (conj Wc (conj We (conj Wb Wt)))). }
        destruct (IH ltac:(lia) _ _ _ _ _ _ _ _ _ Wb Right Sout)
          as [bound [N U]].
        exists bound. split; [exact N|]. simpl. now apply UB_and_r.
Qed.

(** Вход в правило — один детерминированный внутренний шаг. *)
Lemma bounded_rule_enter_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) s out,
  bounded_emits (S fuel) (RS.RLeaf ctx env level (RF.GRule q n a d k) s) out ->
  bounded_emits fuel (RS.RPrepare ctx env level q n a d k s) out.
Proof.
  intros fuel B ctx env level q n a d k s out E.
  inversion E as [n0 t out0 next Step|n0 t lab u out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G. discriminate G.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    injection G as _ Eq. subst u. exact Sub.
Qed.

(** Успешный конечный ответ подготовки проходит через вычисленный результат
    [prepare], фактический ответ запроса и продолжение [resume_rule].
    Никакой свободы от вложенных правил не предполагается. *)
Lemma bounded_prepare_factor :
  forall fuel B (ctx : RF.context) (env : environment B) level
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B)) (k : RF.goal B) s out,
  bounded_emits (S fuel) (RS.RPrepare ctx env level q n a d k s) out ->
  exists (Sin : store_normalizes (store s)) vs a' d' sigma prepared mid
    (Smid : store_normalizes (store mid)),
    RP.prepare level s Sin env q n a d =
      Some (vs, a', d', sigma, prepared) /\
    bounded_emits fuel (RS.RLeaf ctx env level q prepared) mid /\
    bounded_emits fuel
      (RS.resume_rule
        {| RS.rr_context := ctx; RS.rr_binders := B; RS.rr_env := env;
           RS.rr_level := level; RS.rr_query := q;
           RS.rr_open_premise := a'; RS.rr_open_conclusion := d';
           RS.rr_fresh := vs; RS.rr_match_store := sigma;
           RS.rr_continuation := k |} mid Smid) out.
Proof.
  intros fuel B ctx env level q n a d k s out E.
  inversion E as [n0 t out0 next Step|n0 t lab u out0 Step Sub]; subst.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    destruct G as [Sin Eq].
    destruct (RP.prepare level s Sin env q n a d)
      as [[[[[vs a'] d'] sigma] prepared]|] eqn:P;
      cbn [RuleSearchSchedulingStepDeterminism.prepare_result] in Eq; discriminate Eq.
  - pose proof (RuleSearchSchedulingStepDeterminism.step_graph_of_step _ _ _ Step) as G.
    cbn [RuleSearchSchedulingStepDeterminism.step_graph] in G.
    destruct G as [Sin Eq].
    destruct (RP.prepare level s Sin env q n a d)
      as [[[[[vs a'] d'] sigma] prepared]|] eqn:P;
      cbn [RuleSearchSchedulingStepDeterminism.prepare_result] in Eq.
    + injection Eq as _ Eq. subst u.
      destruct fuel as [|fuel]; [inversion Sub|].
      destruct (bounded_rule_product_factor fuel _ _ _ Sub)
        as [mid [Smid [Left Right]]].
      exists Sin, vs, a', d', sigma, prepared, mid, Smid. split; [exact P|].
      split.
      * eapply bounded_emits_mono; [exact Left|lia].
      * eapply bounded_emits_mono; [exact Right|lia].
    + discriminate Eq.
Qed.

(** Композиционная индукция для произвольного конечного ответа корректного
    листа, при предъявленном сертификате нормализуемости ответа.
    Она охватывает произведения, обратную цепочку и вложенные правила.
    Единственная локальная гипотеза — [concrete_forward_uniform];
    продвижение между хранилищами и переименование eigen-переменной
    доказаны независимо от неё. *)
Theorem rule_answer_chain_uniform :
  concrete_forward_uniform ->
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s out,
  RS.leaf_wf ctx env level g s ->
  answer_chain (RS.RLeaf ctx env level g s) out ->
  forall Sout : store_normalizes (store out),
  exists bound,
    next_id s <= bound /\
    uniform bound level
      (solution_context (normal_substitution (store out) Sout)
        (RSound.translate_context ctx))
      B (solution_environment (normal_substitution (store out) Sout) env)
      (solution_goal (normal_substitution (store out) Sout)
        (RT.translate_goal g)).
Proof.
  intros Forward B ctx env level g s out W C Sout.
  destruct (emits_has_bound _ _ (chain_sound _ _ C)) as [fuel E].
  clear C.
  revert B ctx env level g s out W E Sout.
  induction fuel as [|fuel IH]; intros B ctx env level g s out W E Sout.
  - inversion E.
  - destruct g as [p t|a b| | |a b|a b|g|g|d g|q n a d k].
    + pose proof E as Ea. apply bounded_atom_factor in Ea.
      destruct (bounded_select_factor _ _ _ _ _ _ _ _ Ea)
        as [selected [InSelected Back]].
      destruct W as [Ws [Wctx [Wenv Watom]]].
      pose proof Wctx as SelectedWF.
      apply Forall_forall with (x := selected) in SelectedWF;
        [|exact InSelected].
      destruct SelectedWF as [Wec Wcl].
      assert (TargetWF : PureFormulas.runtime_wf (next_id s) level
        (instantiate env t0)).
      { eapply PF.instantiate_wf; eauto. }
      assert (BackWF : RS.backchain_wf ctx (RF.closure_env selected) level
        (RF.closure_clause selected) (instantiate env t0) s).
      { exact (conj Ws (conj Wctx (conj Wec (conj Wcl TargetWF)))). }
      destruct (bounded_back_uniform_mutual fuel IH fuel (le_n _)
        _ _ _ _ _ _ _ _ _ BackWF Back Sout) as [bound [N U]].
      exists bound. split; [exact N|]. simpl.
      eapply U_atom with
        (c := solution_closure (normal_substitution (store out) Sout)
          (RSound.translate_closure selected)).
      * unfold solution_context, RSound.translate_context.
        apply in_map. apply in_map. exact InSelected.
      * destruct selected as [C cl ec]. simpl in U |- *.
        rewrite instantiate_solution_term. exact U.
    + eapply bounded_eq_uniform. exact E.
    + eapply bounded_true_uniform. exact E.
    + exfalso. eapply bounded_false_no_answer. exact E.
    + destruct (bounded_and_factor fuel _ ctx env level b g1 s out E)
        as [mid [Left Right]].
      assert (Wa : RS.leaf_wf ctx env level b s).
      { destruct W as [Ws [Wc [We [Wa Wb]]]].
        exact (conj Ws (conj Wc (conj We Wa))). }
      destruct (bounded_leaf_answer_safe _ _ _ _ _ _ _ _ Wa Left)
        as [MidWF MidBound].
      pose proof (proj1 (proj2 MidWF)) as Smid.
      destruct (IH _ _ _ _ _ _ _ Wa Left Smid) as [bound [N UL]].
      destruct (emits_reaches _ _ (bounded_emits_sound _ _ _ Right))
        as [u [next [R Step]]].
      pose proof (leaf_answer_lookup_extends _ _ _ _ _ _ _ _ _ R Step)
        as StoreExt.
      assert (Wb : RS.leaf_wf ctx env level g1 mid).
      { destruct W as [Ws [Wc [We [Wleft Wright]]]].
        unfold RS.leaf_wf. split; [exact MidWF|]. split.
        - eapply RuleSearchInvariants.context_wf_mono with
            (n := next_id s) (level := level);
            [exact MidBound|lia|exact Wc].
        - split.
          + eapply RuleSearchInvariants.environment_wf_mono with
              (n := next_id s) (level := level);
              [exact MidBound|lia|exact We].
          + eapply (proj1 RF.formulas_wf_mono) with
              (n := next_id s) (k := level);
              [exact MidBound|lia|exact Wright]. }
      destruct (IH _ _ _ _ _ _ _ Wb Right Sout) as [boundR [NR UR]].
      destruct (bounded_leaf_answer_safe _ _ _ _ _ _ _ _ W E)
        as [OutWF OutBound].
      pose proof (RSound.rule_leaf_wf_translate _ _ _ _ _ _ Wa)
        as [_ [CW [EW GW]]].
      destruct (canonical_uniform_transport _ _ _ _ _ _ _ _ Smid Sout
        bound CW EW GW MidWF OutWF StoreExt UL) as [boundL [NL UL']].
      exists (Nat.max boundL boundR). split.
      * eapply Nat.le_trans; [exact N|].
        eapply Nat.le_trans; [exact NL|apply Nat.le_max_l].
      * simpl. apply U_and.
        -- eapply uniform_bound_raise; [exact UL'|apply Nat.le_max_l].
        -- eapply uniform_bound_raise; [exact UR|apply Nat.le_max_r].
    + destruct (bounded_or_factor fuel _ ctx env level b g1 s out E)
        as [Ea|Eb].
      * assert (Wa : RS.leaf_wf ctx env level b s).
        { destruct W as [Ws [Wc [We [Wa Wb]]]].
          exact (conj Ws (conj Wc (conj We Wa))). }
        destruct (IH _ ctx env level b s out Wa Ea Sout) as [bound [N U]].
        exists bound. split; [exact N|]. simpl. apply U_or_l. exact U.
      * assert (Wb : RS.leaf_wf ctx env level g1 s).
        { destruct W as [Ws [Wc [We [Wa Wb]]]].
          exact (conj Ws (conj Wc (conj We Wb))). }
        destruct (IH _ ctx env level g1 s out Wb Eb Sout) as [bound [N U]].
        exists bound. split; [exact N|]. simpl. apply U_or_r. exact U.
    + pose proof E as Ee. apply bounded_exists_factor in Ee.
      pose proof (RuleSearchInvariants.exists_leaf_wf _ _ _ _ _ _ W) as We.
      destruct (IH _ _ _ _ _ _ _ We Ee Sout) as [bound [N U]].
      destruct (bounded_leaf_answer_safe _ _ _ _ _ _ _ _ W E)
        as [OutWF OutBound].
      set (bound' := Nat.max bound (Nat.max (S (next_id s)) (next_id out))).
      exists bound'. split.
      * unfold bound' in *. cbn [fresh] in N. lia.
      * simpl. eapply U_exists with
          (t := normal_substitution (store out) Sout (next_id s, level)).
        -- destruct OutWF as [Fresh [Norm Scope]]. split.
           ++ eapply ids_below_mono.
              ** unfold bound'. apply Nat.le_max_r.
              ** apply rho_image_ids_below; [exact Fresh|simpl; lia].
           ++ apply rho_image_scoped; [exact Scope|simpl; lia].
        -- eapply uniform_env_pointwise.
           ++ eapply uniform_bound_raise; [exact U|].
              unfold bound'. apply Nat.le_max_l.
           ++ intros [x|]; reflexivity.
    + pose proof E as Ef. apply bounded_forall_factor in Ef.
      pose proof (RuleSearchInvariants.forall_leaf_wf _ _ _ _ _ _ W) as Wf.
      destruct (IH _ _ _ _ _ _ _ Wf Ef Sout) as [bound [N U]].
      destruct (bounded_leaf_answer_safe _ _ _ _ _ _ _ _ W E)
        as [OutWF OutBound].
      pose proof (RSound.rule_leaf_wf_translate _ _ _ _ _ _ W)
        as [_ [CW [EW GW]]].
      set (base := Nat.max (next_id s) (next_id out)).
      set (big := Nat.max bound base).
      exists big. split.
      * unfold big, base. lia.
      * simpl. apply U_forall.
        -- eapply PF.context_wf_mono with (n := base) (k := level).
           ++ unfold big. lia.
           ++ lia.
           ++ unfold base. eapply canonical_context_wf; eauto.
        -- intros x. eapply PF.runtime_wf_mono with (n := base) (k := level).
           ++ unfold big. lia.
           ++ lia.
           ++ unfold base. apply answer_environment_wf.
              ** exact (proj1 OutWF).
              ** exact (proj2 (proj2 OutWF)).
              ** exact EW.
        -- eapply (proj1 PF.formulas_wf_mono) with (n := base) (k := level).
           ++ unfold big. lia.
           ++ lia.
           ++ unfold base.
              eapply answer_goal_wf; [exact (proj1 OutWF)|
                exact (proj2 (proj2 OutWF))|exact GW].
        -- assert (CD : PF.context_wf base level
             (solution_context (normal_substitution (store out) Sout)
               (RSound.translate_context ctx))).
           { unfold base. eapply canonical_context_wf; eauto. }
           assert (CE : PF.environment_wf base level
             (solution_environment (normal_substitution (store out) Sout) env)).
           { unfold base. eapply answer_environment_wf;
               [exact (proj1 OutWF)|exact (proj2 (proj2 OutWF))|exact EW]. }
           assert (CG : PF.goal_wf base level
             (solution_goal (normal_substitution (store out) Sout)
               (RT.translate_goal g0))).
           { unfold base. eapply answer_goal_wf;
               [exact (proj1 OutWF)|exact (proj2 (proj2 OutWF))|exact GW]. }
           pose proof (uniform_bound_raise _ _ _ _ _ _ (S big) U
             ltac:(unfold big; lia)) as Raised.
           pose proof (proj1 swap_uniform_mutual _ _ _ _ _ _ Raised
             (next_id s, S level) (big, S level)
             ltac:(unfold big, base; simpl; lia)
             ltac:(simpl; lia) eq_refl) as Swapped.
           rewrite (proj1 swap_formulas_fixed _ _ base level
             (next_id s, S level) (big, S level) eq_refl
             ltac:(simpl; lia) CG) in Swapped.
           eapply (proj1 lifting_uniform_pointwise_mutual);
             [exact Swapped| |].
           ++ eapply swap_context_fixed with (n := base) (level := level);
                [reflexivity|simpl; lia|exact CD].
           ++ intros [x|].
              ** change
                (lifting_rename_term
                  (eigen_swap (next_id s, S level) (big, S level))
                  (solution_environment (normal_substitution (store out) Sout)
                    env x) =
                 solution_environment (normal_substitution (store out) Sout)
                   env x).
                 apply eigen_swap_scoped_fixed with (level := level);
                   [reflexivity|simpl; lia|exact (proj2 (CE x))].
              ** change (@EVar Empty_set
                   (eigen_swap (next_id s, S level) (big, S level)
                     (next_id s, S level)) = EVar (big, S level)).
                 unfold eigen_swap.
                 destruct (variable_eq_dec (next_id s, S level)
                   (next_id s, S level)); [reflexivity|contradiction].
    + pose proof E as Ei.
      apply bounded_implies_factor in Ei.
      pose proof (RuleSearchInvariants.implies_leaf_wf _ _ _ _ _ _ _ W)
        as Wi.
      destruct (IH _ _ _ _ _ _ _ Wi Ei Sout) as [bound [N U]].
      exists bound. split; [exact N|].
      simpl in U |- *. apply U_implies. exact U.
    + pose proof E as Er. apply bounded_rule_enter_factor in Er.
      destruct fuel as [|fuel]; [inversion Er|].
      destruct (bounded_prepare_factor _ _ _ _ _ _ _ _ _ _ _ _ Er)
        as (Sin & vs & opened & conclusion & sigma & prepared & mid &
            Smid & Prepared & Query & Cont).
      pose proof (RuleSearchInvariants.prepare_success_structural
        _ _ _ _ _ _ _ _ _ _ (next_id s) Sin _ _ _ _ _
        W (le_n _) Prepared) as SW.
      cbn [RuleSearchInvariants.tree_structural] in SW.
      destruct SW as [inner [InnerBound [[QueryWF QueryBound] KWF]]].
      destruct (bounded_leaf_answer_safe _ _ _ _ _ _ _ _ QueryWF Query)
        as [MidWF MidBound].
      assert (InnerMid : inner <= next_id mid) by lia.
      pose proof (RuleSearchInvariants.structural_resume_rule
        RuleSearchInvariants.derive_clause_wf_obligation_holds
        _ inner mid Smid KWF MidWF InnerMid) as ResumeWF.
      cbn [RuleSearchInvariants.tree_structural RS.resume_rule] in ResumeWF.
      destruct ResumeWF as [ContinuationWF ContinuationBound].
      pose proof (bounded_emits_mono _ _ _ Query (S fuel) (Nat.le_succ_diag_r _))
        as Query'.
      pose proof (bounded_emits_mono _ _ _ Cont (S fuel) (Nat.le_succ_diag_r _))
        as Cont'.
      cbn [RS.resume_rule] in Cont'.
      cbn in ContinuationWF.
      destruct (IH _ _ _ _ _ _ _ QueryWF Query' Smid) as [bq [Nq Uq]].
      destruct (IH _ _ _ _ _ _ _ ContinuationWF Cont' Sout)
        as [bk [Nk Uk]].
      destruct (bounded_leaf_answer_safe _ _ _ _ _ _ _ _ W E)
        as [OutWF OutBound].
      destruct (emits_reaches _ _ (bounded_emits_sound _ _ _ Cont'))
        as [u [next [Reach Step]]].
      pose proof (leaf_answer_lookup_extends _ _ _ _ _ _ _ _ _ Reach Step)
        as StoreExt.
      pose proof (RSound.rule_leaf_wf_translate _ _ _ _ _ _ QueryWF)
        as [_ [CW [EW GW]]].
      destruct (canonical_uniform_transport _ _ _ _ _ _ _ _ Smid Sout
        bq CW EW GW MidWF OutWF StoreExt Uq) as [bq' [Nq' Uq']].
      set (big := Nat.max bq' (Nat.max bk
        (Nat.max (next_id s) (Nat.max (next_id mid) (next_id out))))).
      exists big. split.
      * unfold big. lia.
      * eapply (concrete_rule_uniform Forward q ctx env level n a d k g1 s
          Sin vs opened conclusion sigma prepared mid Smid out Sout big);
          try eassumption.
        -- eapply bounded_emits_sound. exact Query.
        -- unfold big. lia.
        -- unfold big. lia.
        -- unfold big. lia.
        -- eapply uniform_bound_raise; [exact Uq|]. unfold big. lia.
        -- eapply uniform_bound_raise; [exact Uq'|]. unfold big. lia.
        -- eapply uniform_bound_raise with (n := bk); [|unfold big; lia].
           cbn [RSound.translate_context RSound.translate_closure
             solution_context] in Uk.
           exact Uk.
Qed.

(** Форма через достижимость и фактический выдающий шаг следует из
    эквивалентности трассы и цепочки; дополнительные аксиомы не вводятся. *)
Corollary rule_answer_reaches_uniform :
  concrete_forward_uniform ->
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s u out next,
  RS.leaf_wf ctx env level g s ->
  RS.tree_reaches (RS.RLeaf ctx env level g s) u ->
  RS.step u (RS.RAnswer out) next ->
  forall Sout : store_normalizes (store out),
  exists bound,
    next_id s <= bound /\
    uniform bound level
      (solution_context (normal_substitution (store out) Sout)
        (RSound.translate_context ctx))
      B (solution_environment (normal_substitution (store out) Sout) env)
      (solution_goal (normal_substitution (store out) Sout)
        (RT.translate_goal g)).
Proof.
  intros F B ctx env level g s u out next W R Step Sout.
  apply (rule_answer_chain_uniform F B ctx env level g s out W).
  apply chain_complete. eapply reaches_emits; eassumption.
Qed.

(** Независимо от локальной forward-гипотезы конечный ответ сохраняет все
    связи входного хранилища. *)
Theorem rule_chain_store_extends :
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s out,
  answer_chain (RS.RLeaf ctx env level g s) out ->
  lookup_extends (store s) (store out).
Proof.
  intros B ctx env level g s out C.
  apply chain_sound in C.
  destruct (emits_reaches _ _ C) as [u [next [R Step]]].
  eapply leaf_answer_lookup_extends; eassumption.
Qed.

(** * Покрытие фактического Rule-ответа одним чистым ответом

    Это условная теорема: [concrete_forward_uniform] остаётся явной
    гипотезой о конкретном forward-шаге. Корректность выходного состояния,
    нормализуемость, соблюдение уровней в хранилище и расширение исходного
    хранилища выводятся из фактической конечной цепочки корректного листа,
    а не предполагаются.
    Каноническая подстановка применяется в [uniform_answer_coverage];
    там же из соблюдения уровней в хранилище доказывается её допустимость.
    Для каждого заданного исполнения чистого перевода существует один ответ
    [pure_out], представляющий всякую соблюдающую уровни модель конечного
    Rule-хранилища ниже исходной границы [next_id s]. Выбор ответа предшествует
    квантору по моделям; существование самого исполнения не утверждается. *)
Theorem rule_chain_uniform_answer_coverage :
  concrete_forward_uniform ->
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s out (pure_trace : @stream PureSearch.label),
  RS.leaf_wf ctx env level g s ->
  answer_chain (RS.RLeaf ctx env level g s) out ->
  PureSearch.executes
    (PureSearch.Running
      (PureSearch.Leaf (RSound.translate_context ctx) env level
        (RT.translate_goal g) s)) pure_trace ->
  exists pure_out,
    in_stream (PureSearch.Answer pure_out) pure_trace /\
    forall rho, scoped_instance rho -> store_model rho (store out) ->
      represents_below (next_id s) rho pure_out.
Proof.
  intros Forward B ctx env level g s out pure_trace W Chain Ex.
  destruct (emits_has_bound _ _ (chain_sound _ _ Chain)) as [fuel E].
  destruct (bounded_leaf_answer_safe _ _ _ _ _ _ _ _ W E)
    as [[Fresh [Sout Scoped]] OutBound].
  pose proof (rule_chain_store_extends B ctx env level g s out Chain) as Ext.
  destruct (rule_answer_chain_uniform Forward B ctx env level g s out
    W Chain Sout) as [bound [Bound Uniform]].
  eapply RuleReductionSyntacticAnswerCoverage.uniform_answer_coverage;
    [apply RSound.rule_leaf_wf_translate; exact W
    |exact Scoped|exact Ext|exact Bound|exact Uniform|exact Ex].
Qed.

(** Если ответ наблюдён в данном фактическом Rule-исполнении, то для
    заданного исполнения чистого перевода выбирается один [pure_out]
    до квантора по всем подстановкам [rho], соблюдающим уровни и моделирующим
    хранилище Rule-ответа. Представление ограничено исходным [next_id s].
    Ни одно из двух исполнений данная теорема не строит. *)
Theorem rule_execution_uniform_answer_coverage :
  concrete_forward_uniform ->
  forall B (ctx : RF.context) (env : environment B) level
    (g : RF.goal B) s out
    (rule_trace : @stream RS.label) (pure_trace : @stream PureSearch.label),
  RS.leaf_wf ctx env level g s ->
  RS.executes (RS.RRunning (RS.RLeaf ctx env level g s)) rule_trace ->
  in_stream (RS.RAnswer out) rule_trace ->
  PureSearch.executes
    (PureSearch.Running
      (PureSearch.Leaf (RSound.translate_context ctx) env level
        (RT.translate_goal g) s)) pure_trace ->
  exists pure_out,
    in_stream (PureSearch.Answer pure_out) pure_trace /\
    forall rho, scoped_instance rho -> store_model rho (store out) ->
      represents_below (next_id s) rho pure_out.
Proof.
  intros Forward B ctx env level g s out rule_trace pure_trace W RuleEx In Ex.
  eapply rule_chain_uniform_answer_coverage; [exact Forward|exact W| |exact Ex].
  apply (proj1 (RuleReductionSyntacticStreamBridge.executes_answer_chain
    (RS.RLeaf ctx env level g s) out rule_trace RuleEx)). exact In.
Qed.
