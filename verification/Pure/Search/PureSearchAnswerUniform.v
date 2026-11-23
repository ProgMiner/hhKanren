From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution
  Substitution.SubstitutionNormal
  Unification.Unification Unification.UnificationSoundness
  Pure.PureFormulas Pure.PureSolution Pure.Uniform.PureUniform
  Pure.Uniform.PureUniformRenaming Pure.Uniform.PureUniformTransport
  Pure.Search.PureSearch Pure.Search.PureSearchInvariants
  Pure.Search.PureSearchStepDeterminism.

Module PF := PureFormulas.
Module PS := PureSearch.
Module PI := PureSearchInvariants.

(** * Ответ поиска и чистый равномерный вывод

    Здесь собраны свойства унификации, повышения границы и корректности
    нормальной подстановки ответа, используемые синтаксическим маршрутом.
    Локальные обёртки и частные случаи прежнего маршрута сохранены среди
    проверочных материалов. Условное сведение ответов Rule-поиска дано в
    [Rule.Reduction.Syntactic.RuleReductionSyntacticUniformReduction], а
    его локальное обязательство доказано в [Rule.Derived.RuleDerivedUniform].

    При нормализуемости хранилища, свежести выходного состояния и
    корректности хранилища по области видимости нормальная подстановка
    сохраняет корректность исходных данных;
    граница результата может вырасти до максимума исходной границы и
    счётчика ответа. Используются синтаксис и [store_model]-модели
    подстановок, но не модели Крипке и не семантическая полнота. *)

(** ** 1. Подстановка окружения и синтаксическое равенство из унификации

    Ядро моста: правила [uniform] читают терм как [instantiate e t], где
    [e] — решённое окружение, а [t] — уже решённый терм
    ([solution_term rho _]); LTS же хранит [instantiate env t] и применяет
    подстановку ответа [rho]. Точная связь между этими записями —
    [instantiate_solution_term] из [Terms]:

      [instantiate (solution_environment rho env) (solution_term rho t)
         = instance rho (instantiate env t)].

    Именно она превращает равенство, полученное унификацией, в
    синтаксическое равенство термов, которого требуют [U_eq], [UB_fact],
    [UB_rule]. *)

(** Мостик между решённым окружением и применением подстановки. *)
Corollary instantiate_solution_term_bridge : forall B
    (env : environment B) (rho : variable -> runtime_term) (t : term B),
  instantiate (solution_environment rho env) (solution_term rho t) =
  instance rho (instantiate env t).
Proof.
  intros B env rho t; apply instantiate_solution_term.
Qed.

(** Следствие для пары термов: равенство образов под [rho] даёт
    синтаксическое равенство решённых [instantiate]-образов. *)
Corollary instantiate_solution_term_eq : forall B
    (env : environment B) (rho : variable -> runtime_term) (a b : term B),
  instance rho (instantiate env a) = instance rho (instantiate env b) ->
  instantiate (solution_environment rho env) (solution_term rho a) =
  instantiate (solution_environment rho env) (solution_term rho b).
Proof.
  intros B env rho a b E.
  rewrite (instantiate_solution_term_bridge B env rho a),
    (instantiate_solution_term_bridge B env rho b). exact E.
Qed.

(** Одноэлементный список уравнений: модель даёт равенство образов. *)
Lemma equations_model_single : forall (rho : variable -> runtime_term)
    (a b : runtime_term),
  equations_model rho [(a, b)] -> instance rho a = instance rho b.
Proof. intros rho a b H; exact (Forall_inv H). Qed.

(** Успешная унификация уравнения даёт синтаксическое равенство его сторон в
    любой модели выходного хранилища. *)
Theorem unify_equation_equality : forall (a b : runtime_term)
    (s out : state) (rho : variable -> runtime_term),
  unify [(a, b)] s (Some out) ->
  store_model rho (store out) ->
  instance rho a = instance rho b.
Proof.
  intros a b s out rho U M.
  exact (equations_model_single rho a b
    (proj2 (unify_model_sound [(a, b)] s out rho U M))).
Qed.

(** При канонической нормальной подстановке ответа посылка [U_eq] выполнена:
    решённые [instantiate]-образы обоих термов совпадают буквально. *)
Theorem unify_canonical_instantiate_eq : forall B (env : environment B)
    (a b : term B) (s out : state)
    (S : store_normalizes (store out)),
  unify [(instantiate env a, instantiate env b)] s (Some out) ->
  instantiate (solution_environment (normal_substitution (store out) S) env)
    (solution_term (normal_substitution (store out) S) a) =
  instantiate (solution_environment (normal_substitution (store out) S) env)
    (solution_term (normal_substitution (store out) S) b).
Proof.
  intros B env a b s out S U.
  apply instantiate_solution_term_eq.
  exact (unify_equation_equality (instantiate env a) (instantiate env b) s out
    (normal_substitution (store out) S) U
    (normal_substitution_is_model (store out) S)).
Qed.

(** То же для головы правила и цели обратного вывода: посылка [UB_fact] и
    [UB_rule] ([instantiate e head = target]). *)
Theorem unify_canonical_head_eq : forall B (env : environment B)
    (head : term B) (target : runtime_term) (s out : state)
    (S : store_normalizes (store out)),
  unify [(instantiate env head, target)] s (Some out) ->
  instantiate (solution_environment (normal_substitution (store out) S) env)
    (solution_term (normal_substitution (store out) S) head) =
  instance (normal_substitution (store out) S) target.
Proof.
  intros B env head target s out S U.
  rewrite (instantiate_solution_term_bridge B env
    (normal_substitution (store out) S) head).
  exact (unify_equation_equality (instantiate env head) target s out
    (normal_substitution (store out) S) U
    (normal_substitution_is_model (store out) S)).
Qed.

(** ** 2. Перенос равномерного вывода по границе

    [uniform n l d B e g] — конечный вывод при границе [n], уровне [l],
    контексте [d], окружении [e]. Повышение границы не меняет вывод. *)

(** Повышение границы идентификаторов сохраняет uniform-вывод. *)
Corollary uniform_bound_raise : forall n level d B (e : environment B)
    (g : PF.goal B) m,
  uniform n level d B e g -> n <= m -> uniform m level d B e g.
Proof.
  intros n level d B e g m U L.
  exact (proj1 lifting_uniform_bound_mutual n level d B e g U m L).
Qed.

(** ** Равенство, отвечающее успешной унификации *)

(** Успешное равенство: вывод [U_eq], посылка — синтаксическое равенство
    решённых [instantiate]-образов из унификации. *)
Theorem leaf_eq_uniform : forall B (d : PF.context) (env : environment B)
    (level : nat) (a b : term B) (s out : state)
    (S : store_normalizes (store out)),
  unify [(instantiate env a, instantiate env b)] s (Some out) ->
  uniform (next_id out) level
    (solution_context (normal_substitution (store out) S) d)
    B (solution_environment (normal_substitution (store out) S) env)
    (solution_goal (normal_substitution (store out) S) (PF.GEq a b)).
Proof.
  intros B d env level a b s out S U.
  apply U_eq.
  exact (unify_canonical_instantiate_eq B env a b s out S U).
Qed.


(** ** 3. Инвариант подстановки ответа: граница и область видимости

    Каноническая подстановка ответа [rho := normal_substitution (store out) S]
    применяется к окружению, контексту и цели. Предпосылки [U_forall]
    ([context_wf], [environment_wf], [goal_wf]) и допустимость свидетелей
    [U_exists]/[UB_forall] относятся к ОБРАЗАМ под [rho], поэтому нужно
    знать, что эти образы лежат ниже некоторой границы и сохраняют уровни
    видимости. Доказываем, что достаточно границы
    [max (next_id s) (next_id out)]: идентификаторы исходных данных
    ограничены [next_id s], а нормальные формы ответа — [next_id out]
    (последнее даёт [fresh_state out] вместе с [store_below]).

    Эти леммы позволяют использовать каноническую подстановку [rho] и
    границу [max (next_id s) (next_id out)] в последующих доказательствах. *)

(** Идентификаторы образа переменной ниже [max n (next_id out)], если сама
    переменная ниже [n]. *)
Lemma rho_image_ids_below : forall (out : state)
    (S : store_normalizes (store out)) n (x : variable),
  fresh_state out -> fst x < n ->
  ids_below (Nat.max n (next_id out)) (normal_substitution (store out) S x).
Proof.
  intros out S n x FS X.
  unfold fresh_state, store_below in FS.
  destruct (StoreImpl.lookup x (store out)) as [t|] eqn:L.
  - (* логическая переменная найдена в хранилище: нормальная форма ограничена *)
    pose proof (FS x t L) as [Xo Tb].
    assert (IX : ids_below (next_id out) (LVar x)).
    { unfold ids_below; simpl. intros i [<-|[]]. exact Xo. }
    exact (ids_below_mono (next_id out) (Nat.max n (next_id out))
      (normal_substitution (store out) S x) (Nat.le_max_r _ _)
      (normal_ids_below (store out) (LVar x)
        (normal_substitution (store out) S x) (next_id out)
        (normal_form_correct (store out) S (LVar x)) FS IX)).
  - (* свободная переменная: образ — она сама *)
    rewrite (normal_substitution_free (store out) (normal_substitution (store out) S)
      (normal_substitution_correct (store out) S) x L).
    unfold ids_below; simpl. intros i [<-|[]].
    exact (Nat.lt_le_trans _ _ _ X (Nat.le_max_l _ _)).
Qed.

(** Уровень видимости образа переменной не превосходит уровня переменной,
    если хранилище ответа корректно по области видимости. *)
Lemma rho_image_scoped : forall (out : state)
    (S : store_normalizes (store out)) level (x : variable),
  scoped_store (store out) -> snd x <= level ->
  scoped_term level (normal_substitution (store out) S x).
Proof.
  intros out S level x SS XL.
  destruct (StoreImpl.lookup x (store out)) as [t|] eqn:L.
  - (* логическая переменная найдена в хранилище: видимость сохраняется *)
    eapply scoped_term_mono.
    + exact XL.
    + exact (normal_preserves_scope (store out) (LVar x)
        (normal_substitution (store out) S x)
        (normal_form_correct (store out) S (LVar x)) SS (snd x)
        (le_n (snd x))).
  - (* свободная переменная: тождественный образ *)
    rewrite (normal_substitution_free (store out) (normal_substitution (store out) S)
      (normal_substitution_correct (store out) S) x L).
    exact XL.
Qed.

(** Вложение runtime-терма корректно, если корректен сам терм: связанных
    имён у вложения нет, а свободные переменные сохраняются. Нужно только
    направление «корректный терм -> корректное вложение». *)
Lemma formula_term_wf_lift : forall B n level (u : runtime_term),
  runtime_wf n level u ->
  formula_term_wf n level (lift_runtime (B := B) u).
Proof.
  intros B n level u; induction u as [x|x|z|c|a IHa b IHb]; simpl;
    intros [Ids Sc].
  - (* логическая переменная *)
    split.
    + exact (Ids (fst x) (or_introl eq_refl)).
    + exact Sc.
  - (* eigen-переменная *)
    split.
    + exact (Ids (fst x) (or_introl eq_refl)).
    + exact Sc.
  - destruct z.
  - (* константа *)
    exact I.
  - (* пара *)
    apply ids_below_pair in Ids as [IA IB].
    destruct Sc as [SA SB].
    split.
    + exact (IHa (conj IA SA)).
    + exact (IHb (conj IB SB)).
Qed.

(** Корректность терма с типизированными связанными переменными сохраняется при
    применении решения ответа: образы логических переменных ограничены и
    допустимы по уровню, а связанные переменные решение не трогает. *)
Lemma rho_solution_term_wf : forall B (t : term B) n level (out : state)
    (S : store_normalizes (store out)),
  fresh_state out -> scoped_store (store out) ->
  formula_term_wf n level t ->
  formula_term_wf (Nat.max n (next_id out)) level
    (solution_term (normal_substitution (store out) S) t).
Proof.
  intros B t n level out S FS SS W.
  induction t as [x|x|b|c|a IHa b IHb]; simpl in W |- *.
  - (* логическая переменная: образ — нормальная форма ответа *)
    destruct W as [X L].
    apply formula_term_wf_lift. split.
    + exact (rho_image_ids_below out S n x FS X).
    + exact (rho_image_scoped out S level x SS L).
  - (* eigen-переменная: решение её не меняет *)
    destruct W as [X L]. split.
    + exact (Nat.lt_le_trans _ _ _ X (Nat.le_max_l _ _)).
    + exact L.
  - (* связанная переменная *)
    exact I.
  - (* константа *)
    exact I.
  - (* пара *)
    destruct W as [WA WB]. split.
    + exact (IHa WA).
    + exact (IHb WB).
Qed.

(** Корректность runtime-терма сохраняется при применении подстановки ответа
    с повышением границы до [max n (next_id out)]. *)
Lemma rho_term_wf : forall (out : state) (S : store_normalizes (store out))
    n level (t : runtime_term),
  fresh_state out -> scoped_store (store out) ->
  runtime_wf n level t ->
  runtime_wf (Nat.max n (next_id out)) level
    (instance (normal_substitution (store out) S) t).
Proof.
  intros out S n level t FS SS W.
  induction t as [x|x|z|c|a IHa b IHb]; simpl in W |- *.
  - (* логическая переменная *)
    destruct W as [Ids Sc]. split.
    + exact (rho_image_ids_below out S n x FS
        (Ids (fst x) (or_introl eq_refl))).
    + exact (rho_image_scoped out S level x SS Sc).
  - (* eigen-переменная: образ тождественен *)
    destruct W as [Ids Sc]. split.
    + unfold ids_below in *; simpl in *.
      intros i [<-|[]].
      exact (Nat.lt_le_trans _ _ _ (Ids (fst x) (or_introl eq_refl))
        (Nat.le_max_l _ _)).
    + exact Sc.
  - destruct z.
  - (* константа *)
    destruct W as [Ids Sc]. split.
    + unfold ids_below; simpl. intros i H; inversion H.
    + exact Sc.
  - (* пара: обе компоненты удовлетворяют одним и тем же границам *)
    destruct W as [Ids Sc]. simpl in Sc. destruct Sc as [SA SB].
    apply ids_below_pair in Ids as [IA IB].
    destruct (IHa (conj IA SA)) as [IA' SA'].
    destruct (IHb (conj IB SB)) as [IB' SB'].
    split.
    + apply ids_below_pair. split; assumption.
    + simpl. split; assumption.
Qed.

(** Совместная корректность целей и программных формул после подстановки
    ответа с повышенной границей. *)
Theorem solution_formulas_wf_both :
  (forall B (g : PF.goal B) n level (out : state)
      (S : store_normalizes (store out)),
     fresh_state out -> scoped_store (store out) ->
     goal_wf n level g ->
     goal_wf (Nat.max n (next_id out)) level
       (solution_goal (normal_substitution (store out) S) g)) /\
  (forall B (c : PF.clause B) n level (out : state)
      (S : store_normalizes (store out)),
     fresh_state out -> scoped_store (store out) ->
     clause_wf n level c ->
     clause_wf (Nat.max n (next_id out)) level
       (solution_clause (normal_substitution (store out) S) c)).
Proof.
  apply (PureFormulas.formula_mutual_ind
    (fun B (g : PF.goal B) =>
       forall n level (out : state) (S : store_normalizes (store out)),
         fresh_state out -> scoped_store (store out) ->
         goal_wf n level g ->
         goal_wf (Nat.max n (next_id out)) level
           (solution_goal (normal_substitution (store out) S) g))
    (fun B (c : PF.clause B) =>
       forall n level (out : state) (S : store_normalizes (store out)),
         fresh_state out -> scoped_store (store out) ->
         clause_wf n level c ->
         clause_wf (Nat.max n (next_id out)) level
           (solution_clause (normal_substitution (store out) S) c))).
  - intros B0 p t n level out S FS SS W. simpl.
    exact (rho_solution_term_wf B0 t n level out S FS SS W).
  - intros B0 a b n level out S FS SS [Wa Wb]. simpl. split.
    + exact (rho_solution_term_wf B0 a n level out S FS SS Wa).
    + exact (rho_solution_term_wf B0 b n level out S FS SS Wb).
  - intros B0 n level out S FS SS W. simpl. exact I.
  - intros B0 n level out S FS SS W. simpl. exact I.
  - intros B0 a Ha b Hb n level out S FS SS [Wa Wb]. simpl. split.
    + exact (Ha n level out S FS SS Wa).
    + exact (Hb n level out S FS SS Wb).
  - intros B0 a Ha b Hb n level out S FS SS [Wa Wb]. simpl. split.
    + exact (Ha n level out S FS SS Wa).
    + exact (Hb n level out S FS SS Wb).
  - intros B0 a Ha n level out S FS SS W. simpl.
    exact (Ha n level out S FS SS W).
  - intros B0 a Ha n level out S FS SS W. simpl.
    exact (Ha n level out S FS SS W).
  - intros B0 c Hc a Ha n level out S FS SS [Wc Wa]. simpl. split.
    + exact (Hc n level out S FS SS Wc).
    + exact (Ha n level out S FS SS Wa).
  - intros B0 p t n level out S FS SS W. simpl.
    exact (rho_solution_term_wf B0 t n level out S FS SS W).
  - intros B0 g Hg pn t n level out S FS SS W. simpl.
    destruct W as [Wg Wt]. split.
    + exact (Hg n level out S FS SS Wg).
    + exact (rho_solution_term_wf B0 t n level out S FS SS Wt).
  - intros B0 c Hc n level out S FS SS W. simpl.
    exact (Hc n level out S FS SS W).
  - intros B0 c Hc d Hd n level out S FS SS [Wc Wd]. simpl. split.
    + exact (Hc n level out S FS SS Wc).
    + exact (Hd n level out S FS SS Wd).
Qed.

(** Следующие два следствия дают корректность решённых окружения и цели
    при повышенной границе, то есть две из предпосылок [U_forall]. *)
Corollary answer_environment_wf : forall B (env : environment B) n level
    (out : state) (S : store_normalizes (store out)),
  fresh_state out -> scoped_store (store out) ->
  environment_wf n level env ->
  environment_wf (Nat.max n (next_id out)) level
    (solution_environment (normal_substitution (store out) S) env).
Proof.
  intros B env n level out S FS SS W x.
  exact (rho_term_wf out S n level (env x) FS SS (W x)).
Qed.

(** Корректность решённой цели при повышенной границе. *)
Corollary answer_goal_wf : forall B (g : PF.goal B) n level
    (out : state) (S : store_normalizes (store out)),
  fresh_state out -> scoped_store (store out) ->
  goal_wf n level g ->
  goal_wf (Nat.max n (next_id out)) level
    (solution_goal (normal_substitution (store out) S) g).
Proof.
  intros B g n level out S FS SS W.
  exact (proj1 solution_formulas_wf_both B g n level out S FS SS W).
Qed.

(** Аналогичная корректность решённого контекста устанавливается и
    используется в [RuleReductionSyntacticUniformReduction.canonical_context_wf]; отдельного
    следствия для контекста в этом файле нет. *)

(** Проверки оснований утверждений находятся в
    [tests/PureSearchAnswerUniformAssumptions.v]. Общая корректность чистого
    поиска, семантическая полнота и свойства [derive] здесь не утверждаются. *)
