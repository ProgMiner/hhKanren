From Stdlib Require Import List Arith Lia.
Import ListNotations.
Require Import Terms Store Substitution.Substitution Substitution.SubstitutionNormal
  Pure.PureFormulas Pure.PureSolution
  Pure.Uniform.PureUniform
  Rule.RuleFormulas Rule.RuleTranslation Rule.RuleGuard Rule.RuleInstantiation
  Rule.Preparation.RulePreparation Rule.Preparation.RulePreparationDerive Pure.Uniform.PureUniformLemmaReuse.

Module RF := RuleFormulas.
Module RT := RuleTranslation.
Module RG := RuleGuard.
Module RI := RuleInstantiation.
Module RP := RulePreparation.
Module RD := RulePreparationDerive.
Module PU := PureUniform.
Module PF := PureFormulas.

(** * Синтаксический мост к производной программной формуле

    Этот слой устанавливает алгебру перевода, подстановки и нормализации,
    а также условные свойства конкретного [derive_ctx]. Сначала применяется
    сопоставление, затем нормальная подстановка хранилища; перестановка этих
    операций не предполагается. [bridge_derived_pure_wf] требует явно
    ограниченности и корректности хранилищ и открытого заключения.

    [mirror] описывает один способ построить обратную цепочку с выбранными
    каноническими свидетелями; он не характеризует все фактические обратные
    цепочки. Развёртка головы [bridge_derived_head_unwind] доказана при
    указанных в её типе условиях. Заключительная секция содержит отдельные
    сильные гипотезы для условной композиции, а не доказательство общей
    реализуемости произвольной программной формулы.

    Дальнейший путь через фактические свидетели и корректный разрез приведён
    в [RuleDerivedWitnesses], [RuleDerivedTelescope] и [RuleDerivedUniform].
    Здесь не утверждается общая семантическая корректность поиска. *)

(** ** Алгебра подстановок

    Подстановки образов [RD.sigma_subst] и решений [PF.solution] заменяют
    логические переменные runtime-термами, не затрагивая eigen-переменные
    и связанные переменные. Фиксируем композицию и согласованность с
    переводом и нормализацией. *)

(** Подстановка внутрь вставленного runtime-терма совпадает с [instance]. *)
Lemma bridge_solution_term_lift : forall B (f : variable -> runtime_term)
    (u : runtime_term),
  Terms.solution_term f (@lift_runtime B u) =
  lift_runtime (instance f u).
Proof.
  intros B f u; induction u as [x|x|z|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct z.
  - now rewrite IHa, IHb.
Qed.

(** Композиция двух подстановок образов на терме сводится к поточечной
    композиции через [instance]. Индукция по терму; случай вставленного
    образа использует предыдущую лемму. *)
Lemma bridge_solution_term_comp : forall (f g : variable -> runtime_term)
    B (t : term B),
  Terms.solution_term f (Terms.solution_term g t) =
  Terms.solution_term (fun x => instance f (g x)) t.
Proof.
  intros f g B t; induction t as [x|x|b|c|a IHa b0 IHb]; simpl;
    try reflexivity.
  - now rewrite bridge_solution_term_lift.
  - now rewrite IHa, IHb.
Qed.

(** Композиция подстановок образов на целях и программных формулах
    расширенного синтаксиса. Взаимная индукция; листья — предыдущая
    лемма. *)
Lemma bridge_sigma_subst_comp :
  (forall B (g : RF.goal B), forall f h : variable -> runtime_term,
    RD.sigma_subst_goal f (RD.sigma_subst_goal h g) =
    RD.sigma_subst_goal (fun x => instance f (h x)) g) /\
  (forall B (d : RF.clause B), forall f h : variable -> runtime_term,
    RD.sigma_subst_clause f (RD.sigma_subst_clause h d) =
    RD.sigma_subst_clause (fun x => instance f (h x)) d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl.
  - now rewrite bridge_solution_term_comp.
  - now rewrite !bridge_solution_term_comp.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite H, H0, H1, H2.
  - now rewrite bridge_solution_term_comp.
  - now rewrite H, bridge_solution_term_comp.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Подстановка решения проходит через добавленные кванторы общности
    закрытия [guard_close]: она действует под каждым [DForall] без
    изменения связанных имён. Индукция по числу кванторов. *)
Lemma bridge_solution_guard_close : forall n B
    (c : PureFormulas.clause (RF.binders n B)) sig,
  solution_clause sig (RT.guard_close n c) =
  RT.guard_close n (solution_clause sig c).
Proof.
  intros n; induction n as [|n IHn]; intros B c sig.
  - reflexivity.
  - cbn [RT.guard_close]. apply IHn.
Qed.

(** Переименование связанных имён тождественно на вложенных
    runtime-термах: связанных листьев у них нет. Индукция по терму. *)
Lemma bridge_guard_rename_lift : forall B C (f : B -> C)
    (u : runtime_term),
  RG.guard_rename_term f (@lift_runtime B u) = lift_runtime u.
Proof.
  intros B C f u; induction u as [x|x|z|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct z.
  - now rewrite IHa, IHb.
Qed.

(** Подстановка логических переменных коммутирует с переименованием
    связанных переменных в терме: подставляемый runtime-терм не содержит
    связанных переменных. *)
Lemma bridge_solution_guard_rename_term : forall B C (f : B -> C)
    (sig : variable -> runtime_term) (t : term B),
  solution_term sig (RG.guard_rename_term f t) =
  RG.guard_rename_term f (solution_term sig t).
Proof.
  intros B C f sig t; induction t as [x|x|b|c|a IHa b0 IHb]; simpl.
  - rewrite (bridge_guard_rename_lift B C f (sig x)). reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** То же равенство для целей и программных формул, включая кванторы;
    взаимная индукция поднимает переименование под каждый связующий слой. *)
Lemma bridge_solution_guard_rename :
  (forall B (g : PureFormulas.goal B), forall C (f : B -> C)
      (sig : variable -> runtime_term),
    solution_goal sig (RG.guard_rename_goal f g) =
    RG.guard_rename_goal f (solution_goal sig g)) /\
  (forall B (d : PureFormulas.clause B), forall C (f : B -> C)
      (sig : variable -> runtime_term),
    solution_clause sig (RG.guard_rename_clause f d) =
    RG.guard_rename_clause f (solution_clause sig d)).
Proof.
  apply PureFormulas.formula_mutual_ind; intros; simpl.
  - now rewrite bridge_solution_guard_rename_term.
  - now rewrite !bridge_solution_guard_rename_term.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite bridge_solution_guard_rename_term.
  - now rewrite H, bridge_solution_guard_rename_term.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Подстановка решения проходит через охрану [pure_guard]: охранённая
    импликация переходит в охрану образов посылки и заключения.
    Индукция по программной формуле; случай [DForall] использует
    коммутирование с переименованием связанных имён. *)
Lemma bridge_solution_pure_guard : forall B
    (d : PureFormulas.clause B) (a : PureFormulas.goal B) sig,
  solution_clause sig (RG.pure_guard a d) =
  RG.pure_guard (solution_goal sig a) (solution_clause sig d).
Proof.
  intros B d; induction d as [B0 p t|B0 b p t|B0 body IH|B0 d1 IH1 d2 IH2];
    intros a sig; simpl.
  - reflexivity.
  - reflexivity.
  - now rewrite IH, (proj1 bridge_solution_guard_rename).
  - now rewrite IH1, IH2.
Qed.

(** Подстановка решения проходит через весь закон [law]: образ закона есть
    закон образов посылки и заключения. *)
Lemma bridge_solution_law : forall n B
    (a : PureFormulas.goal (RF.binders n B))
    (d : PureFormulas.clause (RF.binders n B)) sig,
  solution_clause sig (RT.law n a d) =
  RT.law n (solution_goal sig a) (solution_clause sig d).
Proof.
  intros n B a d sig. unfold RT.law.
  rewrite bridge_solution_guard_close, bridge_solution_pure_guard.
  reflexivity.
Qed.

(** Перевод коммутирует с подстановкой логических переменных для целей и
    программных формул. Взаимная индукция сводит термовые листья к
    определению, а случай [GRule] использует [bridge_solution_law]. *)
Lemma bridge_translate_sigma_subst :
  (forall B (g : RF.goal B), forall sig : variable -> runtime_term,
    RT.translate_goal (RD.sigma_subst_goal sig g) =
    solution_goal sig (RT.translate_goal g)) /\
  (forall B (d : RF.clause B), forall sig : variable -> runtime_term,
    RT.translate_clause (RD.sigma_subst_clause sig d) =
    solution_clause sig (RT.translate_clause d)).
Proof.
  apply RF.formula_mutual_ind; intros; simpl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite H, H0, H1, H2, bridge_solution_law.
  - reflexivity.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Нормализация термов [θ] совпадает с подстановкой канонической
    нормальной подстановки: обе заменяют лист [LVar x] вставкой
    [lift_runtime] нормальной формы [θ(x)] = [θ̂ x]. *)
Lemma bridge_norm_term_solution : forall (s : StoreImpl.t)
    (S : store_normalizes s) B (t : term B),
  RP.norm_term s S t =
  Terms.solution_term (normal_substitution s S) t.
Proof.
  intros s S B t; induction t as [x|x|b|c|a IHa b0 IHb]; simpl;
    try reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Нормализация целей и программных формул [θ] есть подстановка образов
    канонической нормальной подстановки [θ̂]. Следствие совпадения
    определений на листьях. *)
Lemma bridge_norm_sigma_subst :
  (forall B (g : RF.goal B), forall s S,
    RP.norm_goal s S g =
    RD.sigma_subst_goal (normal_substitution s S) g) /\
  (forall B (d : RF.clause B), forall s S,
    RP.norm_clause s S d =
    RD.sigma_subst_clause (normal_substitution s S) d).
Proof.
  apply RF.formula_mutual_ind; intros; simpl.
  - now rewrite bridge_norm_term_solution.
  - now rewrite !bridge_norm_term_solution.
  - reflexivity.
  - reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite H.
  - now rewrite H.
  - now rewrite H, H0.
  - now rewrite H, H0, H1, H2.
  - now rewrite bridge_norm_term_solution.
  - now rewrite H, bridge_norm_term_solution.
  - now rewrite H.
  - now rewrite H, H0.
Qed.

(** Согласованность перевода с нормализацией: перевод нормализованной
    формулы есть [solution] канонической подстановки от перевода.
    Композиция двух предыдущих результатов. *)
Lemma bridge_translate_norm_goal : forall B (g : RF.goal B) s S,
  RT.translate_goal (RP.norm_goal s S g) =
  solution_goal (normal_substitution s S) (RT.translate_goal g).
Proof.
  intros B g s S.
  rewrite (proj1 bridge_norm_sigma_subst).
  exact (proj1 bridge_translate_sigma_subst B g (normal_substitution s S)).
Qed.

(** Аналогичное согласование перевода и нормализации программной формулы. *)
Lemma bridge_translate_norm_clause : forall B (d : RF.clause B) s S,
  RT.translate_clause (RP.norm_clause s S d) =
  solution_clause (normal_substitution s S) (RT.translate_clause d).
Proof.
  intros B d s S.
  rewrite (proj2 bridge_norm_sigma_subst).
  exact (proj2 bridge_translate_sigma_subst B d (normal_substitution s S)).
Qed.

(** ** Открытие связанных имён и листья нормальных форм

    Раскрытие терма лексическим окружением после синтаксического
    открытия внешнего связанного имени совпадает с раскрытием исходной
    терма расширенным окружением: заменяемый лист [BVar None] в обоих
    случаях даёт [w]. Термовый случай — индукция по терму. *)

(** Индукция по терму: для нового связанного имени используется
    неизменность вложенного runtime-терма при инстанцировании. *)
Lemma bridge_instantiate_open_term : forall B (env : environment B)
    (w : runtime_term) (u : term (option B)),
  instantiate env (RI.rename_open_term (fun x => x) w u) =
  instantiate (extend_environment w env) u.
Proof.
  intros B env w u; induction u as [x|x|b|c|a IHa b0 IHb]; simpl.
  - reflexivity.
  - reflexivity.
  - destruct b as [b'|].
    + reflexivity.
    + apply instantiate_lift_runtime.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Окружение для произвольного детектора [pm]: позиции с результатом
    [None] сопоставляется [v], а позиции с результатом [Some c] — значение
    [env c]. Оно используется для раскрытия частично открытого терма. *)
Definition env_of_pmap {B C} (pm : B -> option C) (v : runtime_term)
    (env : environment C) : environment B :=
  fun b => match pm b with
           | None => v
           | Some c => env c
           end.

(** Инстанцирование после частичного открытия терма совпадает с чтением
    исходного терма через окружение [env_of_pmap]. *)
Lemma bridge_instantiate_rename_open_term : forall B C
    (pm : B -> option C) (v : runtime_term) (env : environment C)
    (u : term B),
  instantiate env (RI.rename_open_term pm v u) =
  instantiate (env_of_pmap pm v env) u.
Proof.
  intros B C pm v env u; induction u as [x|x|b|c|a IHa b0 IHb]; simpl.
  - reflexivity.
  - reflexivity.
  - cbv [env_of_pmap]. destruct (pm b) as [c'|].
    + reflexivity.
    + apply instantiate_lift_runtime.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** ** Свобода листьев нормальных форм

    Нормальная форма не содержит связанных логических листьев: всякий
    [LVar z], оставшийся в нормальной форме, свободен в хранилище.
    Индукция по выводу [normal]; случай переменной — [walk_variable_free]. *)
Lemma bridge_normal_leaf_free : forall s t u,
  normal s t u ->
  forall z, occurs z u -> StoreImpl.lookup z s = None.
Proof.
  intros s t u N; induction N; intros z O.
  - inversion O; subst. exact (walk_variable_free _ _ _ H).
  - inversion O.
  - inversion O.
  - inversion O; subst; auto.
Qed.

(** Применение канонической нормальной подстановки тождественно на
    термах, все логические листья которых свободны в хранилище: свободный
    лист [LVar z] есть собственная нормальная форма по [Walk_free] и
    единственности нормализации. Индукция по терму. *)
Lemma bridge_instance_normal_fixed : forall s S u,
  (forall z, occurs z u -> StoreImpl.lookup z s = None) ->
  instance (normal_substitution s S) u = u.
Proof.
  intros s S u; induction u as [x|x|z|c|a IHa b0 IHb]; intros F; simpl.
  - pose proof (F x (Occurs_variable x)) as Free.
    apply (normal_deterministic s (LVar x)
      (normal_substitution s S x) (LVar x)).
    + exact (normal_substitution_correct s S x).
    + apply Normal_variable, Walk_free, Free.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - rewrite (IHa (fun y O => F y (Occurs_left y a b0 O))),
      (IHb (fun y O => F y (Occurs_right y a b0 O))).
    reflexivity.
Qed.

(** ** Корректность производного замыкания в чистом контексте

    Чистое замыкание производной программной формулы [derive_ctx]
    корректно при перечисленных ниже условиях. Явно требуются
    ограниченность и корректность области видимости хранилища ответа,
    инвариант образов [sigma], корректность окружения и открытого
    заключения, а также граница [next_id s + n <= bound]. Лемма принимает
    и равенство результата [prepare], но доказательство использует
    непосредственно указанные инварианты: [derive_wf] устанавливает
    корректность формулы, а [translate_wf] переносит её на чистый образ. *)
Lemma bridge_derived_pure_wf : forall B level (s out : state)
    (S : store_normalizes (store s)) (S_out : store_normalizes (store out))
    (env : environment B) (ctx : RF.context)
    (q : RF.goal B) n (a : RF.goal (RF.binders n B))
    (d : RF.clause (RF.binders n B))
    (vs : list variable) (a' : RF.goal B) (d' : RF.clause B)
    (sigma : StoreImpl.t) (bound : nat),
  RP.prepare level s S env q n a d = Some (vs, a', d', sigma, out) ->
  store_below bound (store out) ->
  scoped_store (store out) ->
  RD.store_wf_invariant bound level sigma ->
  next_id s + n <= bound ->
  @PureFormulas.environment_wf B (next_id s) level env ->
  RF.clause_wf (next_id s + n) level d' ->
  PureFormulas.closure_wf bound level
    {| PureFormulas.closure_binders := B;
       PureFormulas.closure_clause :=
         RT.translate_clause (RD.derive_ctx out S_out env q a' d' vs sigma ctx);
       PureFormulas.closure_env := env |}.
Proof.
  intros B level s out S S_out env ctx q n a d vs a' d' sigma bound
    P SB SS HSigma Next EnvW D'W.
  assert (Le : next_id s <= bound) by lia.
  split.
  - intros x. eapply PureFormulas.runtime_wf_mono.
    + exact Le.
    + apply le_n.
    + exact (EnvW x).
  - eapply (proj2 (RT.translate_wf)).
    eapply (RD.derive_wf B out S_out env q a' d' vs sigma
      (RD.context_free_support (store out) S_out ctx) bound level SB SS HSigma).
    eapply (proj2 RF.formulas_wf_mono).
    + exact Next.
    + apply le_n.
    + exact D'W.
Qed.

(** ** Использование производной программной формулы: предикат пригодности

    [mirror e c qs] раскрывается по слоям [DForall] формулы [c] в
    противофазе со списком квантифицируемых [qs]: каждый слой требует
    допустимого свидетеля [theta x] и переносит условие на тело;
    база требует совпадения предиката и раскрытой головы с целью, а для
    правила — также равномерного вывода посылки. Предикат достаточен для
    обратного вывода по следующей лемме, но не характеризует все способы
    такого вывода и сам по себе не устанавливает истинность секвенции. *)
Section UsePredicate.
  Context (n l : nat) (D : PureFormulas.context)
    (p : nat) (t : runtime_term) (theta : variable -> runtime_term).

  (** Предикат фиксирует свидетеля [theta x] для каждого имени списка;
      в базе допускаются только факт или правило с выводимой посылкой.
      Произвольные обратные цепочки он не характеризует. *)
  Fixpoint mirror {B0 : Type} (e : environment B0)
      (c : RF.clause B0) (qs : list variable) {struct qs} : Prop :=
    match qs with
    | [] =>
        (match c in (RF.clause B1) return (environment B1 -> Prop) with
         | RF.DAtom p' h =>
             fun e' => p' = p /\ instantiate e' h = t
         | RF.DImplies g p' h =>
             fun e' =>
               p' = p /\ instantiate e' h = t /\
               uniform n l D _ e' (RT.translate_goal g)
         | _ => fun _ => False
         end) e
    | x :: qs' =>
        (match c in (RF.clause B1) return (environment B1 -> Prop) with
         | RF.DForall c' =>
             fun e' =>
               proof_term n l (theta x) /\
               mirror (extend_environment (theta x) e') c' qs'
         | _ => fun _ => False
         end) e
    end.

(** Пригодная программная формула даёт обратный вывод: слои разбираются правилом
    всеобщей программы [PU.UB_forall] со свидетелем [theta x], база —
    фактом или правилом с посылкой-выводом. Индукция по списку слоёв с
    обобщением программной формулы и окружения. *)
  Lemma bridge_use_mirror : forall (qs : list variable) (B0 : Type)
      (e : environment B0) (c : RF.clause B0),
    mirror e c qs ->
    uniform_back n l D B0 e (RT.translate_clause c) p t.
  Proof.
    induction qs as [|x qs' IH]; intros B0 e c M;
      destruct c; simpl in M; try contradiction.
    - destruct M as [Ep Et]. subst n0.
      apply UB_fact. exact Et.
    - destruct M as [Ep [Et G]]. subst n0.
      apply UB_rule; [exact Et | exact G].
    - destruct M as [PT M']. eapply UB_forall.
      + exact PT.
      + exact (IH _ (extend_environment (theta x) e) c M').
  Qed.
End UsePredicate.

(** При указанном равенстве [derive_ctx] и гипотезе [mirror] чистый
    образ производной программной формулы даёт обратный вывод цели [p t]
    в заданном чистом контексте [D]. Предикат требует
    [proof_term n l (θ̂ x)] для каждого слоя и в базе совпадения головы;
    для правила требуется также равномерный вывод посылки. Эти условия
    здесь предполагаются, а не выводятся из построения ответа. *)
Theorem bridge_derived_use : forall (B : Type) (env : environment B)
    (out : state) (S_out : store_normalizes (store out))
    (q a' : RF.goal B) (d' : RF.clause B) (vs : list variable)
    (sigma : StoreImpl.t) (ctx : RF.context) (quantified : list variable)
    (n l : nat) (D : PureFormulas.context) (p : nat) (t : runtime_term),
  RD.derive_ctx out S_out env q a' d' vs sigma ctx =
    RD.close_many quantified
      (RP.norm_clause (store out) S_out
        (RD.sigma_subst_clause
          (fun x => match StoreImpl.lookup x sigma with
                    | Some u => u | None => LVar x end) d')) ->
  mirror n l D p t (normal_substitution (store out) S_out) env
    (RD.close_many quantified
      (RP.norm_clause (store out) S_out
        (RD.sigma_subst_clause
          (fun x => match StoreImpl.lookup x sigma with
                    | Some u => u | None => LVar x end) d')))
    quantified ->
  uniform_back n l D B env
    (RT.translate_clause
      (RD.derive_ctx out S_out env q a' d' vs sigma ctx)) p t.
Proof.
  intros B env out S_out q a' d' vs sigma ctx quantified n l D p t
    Eq M.
  rewrite Eq.
  exact (bridge_use_mirror n l D p t (normal_substitution (store out) S_out)
    quantified B env _ M).
Qed.

(** ** Развёртка головы производной программной формулы: образ [θ̂σX]

    Базовое условие [mirror] говорит: [instantiate env_full head = t], где
    [head] — сдвинутая голова производной формулы, а [env_full] — окружение,
    расширенное образами [θ̂] квантифицируемых переменных. Ниже фиксируется
    читаемая [θ̂σX]-форма этой головы. Сначала — носители закрытия на
    глубине [m]: сдвиг [shLift^m Some] и поток маркеров [ms_lift^m ms_root]. *)

(** Сдвиг связанных имён при добавлении внешнего слоя закрытия. *)
Fixpoint sh_iter (j : nat) {B : Type}
    : RF.binders j B -> RF.binders (S j) B :=
  match j as j0 return (RF.binders j0 B -> RF.binders (S j0) B) with
  | O => @Some B
  | S j' => RD.shLift (sh_iter j')
  end.

(** Поток маркеров закрытия, поднятый под [j] связующих слоёв. *)
Fixpoint ms_iter (j : nat) {B : Type}
    : RD.mstream (RF.binders j B) :=
  match j as j0 return (RD.mstream (RF.binders j0 B)) with
  | O => RD.ms_root
  | S j' => RD.ms_lift (ms_iter j')
  end.

(** Сдвинутая голова телескопа [close_many]: внешний слой [x] оборачивает
    сдвинутую голову остатка носителями глубины [length qs']. Это в точности
    голова, с которой работает базовое условие [mirror]. *)
Fixpoint tele_head (qs : list variable) {B : Type}
    : Terms.term B -> Terms.term (RF.binders (length qs) B) :=
  match qs as qs0
        return (Terms.term B -> Terms.term (RF.binders (length qs0) B)) with
  | [] => fun h => h
  | x :: qs' => fun h =>
      RD.closeTerm x (sh_iter (length qs')) (ms_iter (length qs'))
        (tele_head qs' h)
  end.

(** Случай пустого списка: телескоп тождественен, а последовательное
    применение подстановки [sigma] и нормализации совпадает с их
    композицией на открытой голове. Параметры [g] и [p] в равенстве не
    используются. *)
Lemma bridge_derived_head_unwind_nil : forall B (env : environment B)
    (out : state) (S_out : store_normalizes (store out))
    (g : RF.goal B) (p : nat) (h : Terms.term B) (sigma : StoreImpl.t),
  instantiate env
    (tele_head []
      (RP.norm_term (store out) S_out
        (Terms.solution_term
          (fun x => match StoreImpl.lookup x sigma with
                    | Some u => u | None => LVar x end) h))) =
  instantiate env
    (Terms.solution_term
      (fun y => instance (normal_substitution (store out) S_out)
        (match StoreImpl.lookup y sigma with
         | Some u => u | None => LVar y end)) h).
Proof.
  intros B env out S_out g p h sigma.
  cbn [tele_head]. rewrite bridge_norm_term_solution. apply f_equal.
  exact (bridge_solution_term_comp (normal_substitution (store out) S_out)
    (fun x => match StoreImpl.lookup x sigma with
              | Some u => u | None => LVar x end) B h).
Qed.

(** Перекодировка скобок телескопа: [binders (S m) B] и
    [binders m (option B)] представляют [m + 1] слоёв [option].
    Функция сохраняет расположение конструкторов при переходе между
    этими представлениями. *)
Fixpoint binders_opt_back (m : nat) {B : Type}
    : RF.binders (S m) B -> RF.binders m (option B) :=
  match m as m0 return (RF.binders (S m0) B -> RF.binders m0 (option B)) with
  | O => fun o => o
  | S m' => fun b => match b with
                     | None => None
                     | Some b' => Some (binders_opt_back m' b')
                     end
  end.

(** Позиции телескопа: [iter_opt m c] — ядро [c] на глубине [m] в
    [binders m (option B)]; [tele_some m b] — контекстное имя в
    [binders m B]. Обе вычислимы. *)
Fixpoint iter_opt (m : nat) {B : Type} (c : option B)
    : RF.binders m (option B) :=
  match m with
  | O => c
  | S m' => Some (iter_opt m' c)
  end.

(** Внешнее связанное имя [b], поднятое под [m] слоёв телескопа. *)
Fixpoint tele_some (m : nat) {B : Type} (b : B) : RF.binders m B :=
  match m with
  | O => b
  | S m' => Some (tele_some m' b)
  end.

(** Перекодировка скобок поднимает ядро [Some]. *)
Lemma binders_opt_back_iter : forall m B (c : option B),
  binders_opt_back m (Some (iter_opt m c)) = iter_opt m (Some c).
Proof.
  induction m as [|m IHm]; intros B c; simpl.
  - reflexivity.
  - rewrite IHm. reflexivity.
Qed.

(** Перекодировка сдвинутой контекстной позиции (Some-форма). *)
Lemma binders_opt_back_tele_some : forall m B (b : B),
  binders_opt_back m (Some (tele_some m b)) = iter_opt m (Some b).
Proof.
  induction m as [|m IHm]; intros B b; simpl.
  - reflexivity.
  - rewrite IHm. reflexivity.
Qed.

(** На типе [option B] итерация [tele_some] совпадает с [iter_opt]. *)
Lemma tele_some_iter_opt : forall m B (c : option B),
  tele_some m c = iter_opt m c.
Proof.
  induction m as [|m IHm]; intros B c; simpl.
  - reflexivity.
  - rewrite IHm. reflexivity.
Qed.

(** Итерация сдвига переводит Some-телескоп глубины [k] в Some-телескоп
    глубины [S k]: каждый слой [RD.shLift] добавляет один [Some]. *)
Lemma sh_iter_tele_some : forall (k : nat) (Y : Type) (c : Y),
  sh_iter k (tele_some k c) = tele_some (S k) c.
Proof.
  induction k as [|k IH]; intros Y c.
  - reflexivity.
  - change (RD.shLift (sh_iter k) (Some (tele_some k c)) =
      tele_some (S (S k)) c).
    cbv [RD.shLift]. rewrite IH. reflexivity.
Qed.

(** Итерация сдвига на [iter_opt]: после [k] шагов получается ровно
    [iter_opt (S k)], то есть один дополнительный слой [Some]. *)
Lemma sh_iter_iter_opt : forall (k : nat) (Y : Type) (c : option Y),
  sh_iter k (iter_opt k c) = iter_opt (S k) c.
Proof.
  induction k as [|k IH]; intros Y c.
  - reflexivity.
  - cbn [sh_iter shLift iter_opt]. rewrite IH. reflexivity.
Qed.

(** Перекодировка итерации глубины [S k] даёт [iter_opt k (Some X)]:
    дополнительный слой [Some] сохраняется в базовом аргументе.
    Индукция по [k] проходит под конструктором [Some]. *)
Lemma bob_iter_succ : forall (k : nat) (Y : Type) (X : option Y),
  binders_opt_back k (iter_opt (S k) X) = iter_opt k (Some X).
Proof.
  induction k as [|k IH]; intros Y X.
  - reflexivity.
  - change (Some (binders_opt_back k (iter_opt (S k) X)) =
      Some (iter_opt k (Some X))).
    rewrite IH. reflexivity.
Qed.

(** Окружение-телескоп: расширение исходного окружения образами [theta]
    квантифицируемых переменных. Ассоциация слоёв противофазна списку:
    голова списка (внешний квантор [close_many]) занимает самый глубокий
    маркерный слой [Some^{k-1} None] — ровно то место, куда [closeCen]
    ставит её маркер (проверено вычислением:
    [tests.RuleSyntacticBridgeExamples.env_tele_head_two_correct]). Последний элемент списка получает
    внешний слой [None]. Это раскрытие телескопа [DForall] правилами
    [UB_forall] в [mirror]/[bridge_use_mirror]. *)
Fixpoint env_tele (theta : variable -> runtime_term)
    (qs : list variable) {B : Type} (env : environment B)
    : environment (RF.binders (length qs) B) :=
  match qs as qs0 return (environment (RF.binders (length qs0) B)) with
  | [] => env
  | x :: qs' => fun b =>
      env_tele theta qs' (extend_environment (theta x) env)
        (binders_opt_back (length qs') b)
  end.

(** Общая развёртка ниже сопоставляет раскрытие [tele_head] окружением
    [env_tele] с последовательным действием [sigma] и нормальной
    подстановки на исходную голову. Для неё сформулированы условия
    бесповторности списка, свободы листьев указанных нормальных образов
    и отсутствия имён списка в области [sigma]. Доказательство использует
    фузию слоя закрытия и сохранение значений связанных позиций. *)
(** ** Достижимость условия [quantified ∩ dom σX = ∅]

    По [RD.derive_structure] каждый элемент [quantified] — либо
    обобщаемая переменная [general ⊆ free(θG)], либо несвязанная
    выделенная [remain = X − dom σX]. Часть [remain] не пересекается с
    доменом по определению ([RD.derive_remain_spec]). Для [general]
    достаточно свежести [vs] относительно [goal_free_norm] запроса и
    включения области [sigma] в [vs]. Следующая лемма принимает оба
    условия и структурное включение как явные предпосылки; она не
    доказывает их для произвольного результата поиска. *)
Lemma bridge_derived_quantified_domain : forall B (s_mid : state)
    (S_mid : store_normalizes (store s_mid)) (env : environment B)
    (q a' : RF.goal B) (d' : RF.clause B)
    (vs : list variable) (sigma : StoreImpl.t) (prog_support : list variable)
    (quantified : list variable),
  (forall x, In x quantified ->
    In x (list_minus (list_minus
      (RD.goal_free_norm (store s_mid) S_mid env q) prog_support)
      (list_minus
        (RD.goal_free_norm (store s_mid) S_mid env a' ++
         RD.clause_free_norm (store s_mid) S_mid env d') vs)) \/
    In x (filter (fun y => match StoreImpl.lookup y sigma with
                           | None => true | Some _ => false end) vs)) ->
  (forall x, In x (RD.goal_free_norm (store s_mid) S_mid env q) ->
    ~ In x vs) ->
  (forall x t, StoreImpl.lookup x sigma = Some t -> In x vs) ->
  forall x, In x quantified -> StoreImpl.lookup x sigma = None.
Proof.
  intros B s_mid S_mid env q a' d' vs sigma prog_support quantified
    Struct Hfresh Dom x Xq.
  destruct (Struct x Xq) as [G|R].
  - (** [x ∈ general]: свежесть [vs] в списке имён образа запроса. *)
    destruct (StoreImpl.lookup x sigma) as [t|] eqn:L.
    + exfalso.
      assert (Ig : In x (RD.goal_free_norm (store s_mid) S_mid env q)).
      { destruct (proj1 (RD.list_minus_spec x
          (RD.goal_free_norm (store s_mid) S_mid env q) prog_support)
          (proj1 (proj1 (RD.list_minus_spec x
            (list_minus (RD.goal_free_norm (store s_mid) S_mid env q)
              prog_support)
            (list_minus
              (RD.goal_free_norm (store s_mid) S_mid env a' ++
               RD.clause_free_norm (store s_mid) S_mid env d') vs))
            G))) as [Ig _].
        exact Ig. }
      exact (Hfresh x Ig (Dom x t L)).
    + reflexivity.
  - (** [x ∈ remain]: связь отсутствует по построению фильтра. *)
    exact (proj2 (RD.derive_remain_spec vs sigma x R)).
Qed.

(** ** Фузия слоя [closeTerm] при заполнении перекодированным окружением

    Главная индукционная лемма шага развёртки: заполнение образа
    [closeTerm x] с носителями глубины [m] окружением
    [e1 ∘ binders_opt_back m] совпадает с заполнением исходного терма
    окружением [e0], если маркер читает [LVar x] при наличии [x] в
    списке логических имён и [e1] сохраняет значения на сдвинутых позициях
    встречающихся связанных переменных. Индукция по терму разбирает эти
    два случая; равенство функций окружения не требуется. *)
Lemma bridge_close_term_shift : forall (m : nat) (x : variable) B
    (e1 : environment (RF.binders m (option B)))
    (e0 : environment (RF.binders m B))
    (u : Terms.term (RF.binders m B)),
  (forall z, In z (term_logical_support u) -> z = x ->
    e1 (binders_opt_back m (ms_iter m O)) = LVar x) ->
  (forall b, In b (term_binder_support u) ->
    e1 (binders_opt_back m (sh_iter m b)) = e0 b) ->
  instantiate (fun b : RF.binders (S m) B => e1 (binders_opt_back m b))
    (RD.closeTerm x (sh_iter m) (ms_iter m) u) =
  instantiate e0 u.
Proof.
  intros m x B e1 e0 u Mark Track.
  induction u as [z|z|b|c|a IHa b0 IHb]; simpl.
  - destruct (variable_eq_dec z x) as [->|N]; simpl.
    + exact (Mark x (or_introl eq_refl) eq_refl).
    + reflexivity.
  - reflexivity.
  - exact (Track b (or_introl eq_refl)).
  - reflexivity.
  - f_equal.
    + exact (IHa (fun z O => Mark z (in_or_app _ _ _ (or_introl O)))
        (fun b1 I => Track b1 (in_or_app _ _ _ (or_introl I)))).
    + exact (IHb (fun z O => Mark z (in_or_app _ _ _ (or_intror O)))
        (fun b1 I => Track b1 (in_or_app _ _ _ (or_intror I)))).
Qed.

(** ** Общая развёртка

    Маркерные позиции и позиции внешних связанных имён рассматриваются
    раздельно. Лемма [env_tele_track_fold] ниже доказывает сохранение
    значений на всех позициях; вместе с [bridge_tele_head_mark] она
    обеспечивает шаг доказательства [bridge_derived_head_unwind]. *)

(** Перекодировка маркера потока: [binders_opt_back m (ms_iter m O)]
    есть позиция [iter_opt m None] (обе — [Some^m None] в
    [option^{m+1} B]). Индукция по [m]. *)
Lemma binders_opt_back_ms : forall m (B : Type),
  @binders_opt_back m B (@ms_iter m B O) = @iter_opt m B (@None B).
Proof.
  induction m as [|m IHm]; intros B; simpl.
  - reflexivity.
  - rewrite IHm. reflexivity.
Qed.

(** Контекстная дорожка: позиция контекстного имени проходит внутреннее
    расширение прозрачно. Индукция по [qs] с [forall B] в предположении
    и явными типами под [option]. *)
Lemma env_tele_track_context : forall theta qs B (env : environment B)
    (w : runtime_term) (b : B),
  env_tele theta qs (extend_environment w env)
    (iter_opt (length qs) (Some b)) =
  env_tele theta qs env (tele_some (length qs) b).
Proof.
  intros theta qs.
  induction qs as [|y qs' IH]; intros B env w b.
  - reflexivity.
  - simpl.
    rewrite binders_opt_back_iter.
    rewrite (IH (option B) (extend_environment w env) (theta y) (Some b)).
    rewrite tele_some_iter_opt.
    rewrite binders_opt_back_tele_some.
    rewrite (IH B env w b).
    rewrite (IH B env (theta y) b).
    reflexivity.
Qed.

(** Глубокая дорожка при расширенном базовом окружении: позиция
    [iter_opt (length qs) None] в [env_tele qs (extend w env)] даёт
    [w] (расширение — самый внутренний слой). Индукция по [qs]. *)
Lemma env_tele_track_none : forall theta qs B (env : environment B)
    (w : runtime_term),
  env_tele theta qs (extend_environment w env)
    (iter_opt (length qs) None) = w.
Proof.
  intros theta qs.
  induction qs as [|y qs' IH]; intros B env w; simpl.
  - reflexivity.
  - rewrite binders_opt_back_iter.
    rewrite (env_tele_track_context theta qs' (option B)
      (extend_environment w env) (theta y) None).
    rewrite tele_some_iter_opt.
    rewrite (IH B env w).
    reflexivity.
Qed.

(** Глубокая дорожка телескопа: позиция маркера головного элемента —
    [(ms_iter (length qs') O)] — заполняется его образом. Индукция по
    [qs'] через прохождение немаркерных позиций. *)
Lemma env_tele_track_deepest : forall theta (x : variable)
    (qs' : list variable) B (env : environment B),
  env_tele theta (x :: qs') env (ms_iter (length qs') O) = theta x.
Proof.
  intros theta x qs'.
  induction qs' as [|y qs'' IH]; intros B env; simpl.
  - reflexivity.
  - rewrite binders_opt_back_ms.
    rewrite binders_opt_back_iter.
    rewrite (env_tele_track_context theta qs'' (option B)
      (extend_environment (theta x) env) (theta y) None).
    rewrite tele_some_iter_opt.
    rewrite <- binders_opt_back_ms.
    exact (IH B env).
Qed.

(** ** Леммы о списках логических имён

    Достаточная для последующей индукции оценка списка логических имён:
    каждая переменная после закрытия либо равна закрываемой, либо
    встречалась в исходном терме. Закрываемые листья заменяются маркером
    [BVar]; формулировка леммы утверждает только указанное включение. *)
Lemma support_closeTerm : forall (x : variable) B (sh : B -> option B)
    (ms : RD.mstream B) (t : Terms.term B) z,
  In z (term_logical_support (RD.closeTerm x sh ms t)) ->
  z = x \/ In z (term_logical_support t).
Proof.
  intros x B sh ms t; induction t as [z0|z0|b|c|a IHa b0 IHb]; simpl;
    intros z H.
  - destruct (variable_eq_dec z0 x) as [->|N].
    + destruct H.
    + destruct H as [->|[]]. right. left. reflexivity.
  - destruct H.
  - destruct H.
  - destruct H.
  - apply in_app_or in H. destruct H as [H|H].
    + destruct (IHa z H) as [->|I]; [left; reflexivity|].
      right. apply in_or_app. left. exact I.
    + destruct (IHb z H) as [->|I]; [left; reflexivity|].
      right. apply in_or_app. right. exact I.
Qed.

(** Телескоп голов не добавляет логических переменных вне собственных
    имён слоёв. Индукция по [qs']. *)
Lemma support_tele_head : forall (qs' : list variable) B
    (t : Terms.term B) z,
  ~ In z qs' ->
  In z (term_logical_support (tele_head qs' t)) ->
  In z (term_logical_support t).
Proof.
  intros qs' B; induction qs' as [|y qs'' IH]; intros t z Notin H; simpl.
  - exact H.
  - destruct (support_closeTerm y _ _ _ _ z H) as [->|I].
    + exfalso. exact (Notin (or_introl eq_refl)).
    + apply IH; [|exact I]. intros J. exact (Notin (or_intror J)).
Qed.

(** Характеристика списка связанных имён закрытия: каждый связанный лист
    либо сдвиг [sh] исходного связанного листа, либо маркер [ms O]
    слоя (добавляемый при встрече закрываемой переменной). Индукция по
    терму. *)
Lemma support_binder_closeTerm : forall (x : variable) B
    (sh : B -> option B) (ms : RD.mstream B) (t : Terms.term B) b,
  In b (term_binder_support (RD.closeTerm x sh ms t)) ->
  (exists b0, In b0 (term_binder_support t) /\ b = sh b0) \/
  (b = ms O /\ In x (term_logical_support t)).
Proof.
  intros x B sh ms t; induction t as [z0|z0|b0|c|a IHa b1 IHb]; simpl;
    intros b H.
  - destruct (variable_eq_dec z0 x) as [->|N].
    + destruct H as [->|[]]. right. split; [reflexivity|left; reflexivity].
    + destruct H.
  - destruct H.
  - simpl in H. destruct H as [E|[]].
    left. exists b0. split; [left; reflexivity|exact (eq_sym E)].
  - destruct H.
  - apply in_app_or in H. destruct H as [H|H].
    + destruct (IHa b H) as [[b2 [I2 E2]]|[E2 I2]].
      * left. exists b2. split; [apply in_or_app; left; exact I2|exact E2].
      * right. split; [exact E2|apply in_or_app; left; exact I2].
    + destruct (IHb b H) as [[b2 [I2 E2]]|[E2 I2]].
      * left. exists b2. split; [apply in_or_app; right; exact I2|exact E2].
      * right. split; [exact E2|apply in_or_app; right; exact I2].
Qed.

(** Маркерная позиция телескопа: либо маркер текущего слоя [ms_iter], либо
    маркер внутреннего слоя, поднятый через внешний [sh_iter]. Индукция по
    списку слоёв; на пустом списке маркеров нет. *)
Fixpoint is_marker (qs : list variable) {B : Type}
    : RF.binders (length qs) B -> Prop :=
  match qs as qs0 return (RF.binders (length qs0) B -> Prop) with
  | [] => fun _ => False
  | x :: qs' => fun b =>
      b = ms_iter (length qs') O \/
      exists b0, is_marker qs' b0 /\ b = sh_iter (length qs') b0
  end.

(** Каждая позиция списка связанных имён телескопа голов имеет один из видов:
    контекстное имя [tele_some (length qs') c]
    либо маркерная позиция [is_marker qs' b] (внешний маркер или поднятый
    маркер внутреннего слоя). Индукция по [qs'] с обобщением [inner] и [b]. *)
Lemma support_tele_head_shape : forall (qs' : list variable) (B : Type)
    (inner : Terms.term B) (b : RF.binders (length qs') B),
  In b (term_binder_support (tele_head qs' inner)) ->
  (exists c : B, b = tele_some (length qs') c) \/ is_marker qs' b.
Proof.
  intros qs' B; revert B.
  induction qs' as [|y qs'' IH]; intros B inner b H.
  - simpl in H |- *. left. exists b. reflexivity.
  - simpl in H |- *.
    destruct (support_binder_closeTerm y (RF.binders (length qs'') B)
        (sh_iter (length qs'')) (ms_iter (length qs''))
        (tele_head qs'' inner) b H) as [[b0 [H0 Hb]] | [Hb Hlog]].
    + destruct (IH B inner b0 H0) as [[c Hc] | Hm].
      * left. exists c. rewrite Hb, Hc. apply sh_iter_tele_some.
      * right; right. exists b0. split; [exact Hm|exact Hb].
    + right; left; exact Hb.
Qed.

(** Подстановка решения: всякая логическая переменная образа встречалась
    в образе значения какого-то исходного листа. Индукция по терму. *)
Lemma support_solution_term : forall (f : variable -> runtime_term) B
    (t : Terms.term B) z,
  In z (term_logical_support (Terms.solution_term f t)) ->
  exists y, In y (term_logical_support t) /\
    In z (term_logical_support (@lift_runtime B (f y))).
Proof.
  intros f B t; induction t as [z0|z0|b|c|a IHa b0 IHb]; simpl; intros z H.
  - exists z0. split; [left; reflexivity|exact H].
  - destruct H.
  - destruct H.
  - destruct H.
  - apply in_app_or in H. destruct H as [H|H].
    + destruct (IHa z H) as [y [I1 I2]].
      exists y. split; [apply in_or_app; left; exact I1|exact I2].
    + destruct (IHb z H) as [y [I1 I2]].
      exists y. split; [apply in_or_app; right; exact I1|exact I2].
Qed.

(** Листья вложенного runtime-терма — вхождения. Индукция по терму. *)
Lemma support_lift_occurs : forall B (u : runtime_term) z,
  In z (term_logical_support (@lift_runtime B u)) ->
  occurs z u.
Proof.
  induction u as [x|x|x|c|a IHa b IHb]; simpl; intros z H;
    try (destruct H as [E|[]]; discriminate).
  - destruct H as [->|[]]. apply Occurs_variable.
  - destruct H.
  - destruct x.
  - destruct H.
  - apply in_app_or in H. destruct H as [H|H].
    + apply Occurs_left. exact (IHa z H).
    + apply Occurs_right. exact (IHb z H).
Qed.

(** Свободная переменная — собственная нормальная форма. *)
Lemma normal_substitution_unbound : forall s S x,
  StoreImpl.lookup x s = None ->
  normal_substitution s S x = LVar x.
Proof.
  intros s S x Free.
  apply (normal_deterministic s (LVar x)
    (normal_substitution s S x) (LVar x)).
  - exact (normal_substitution_correct s S x).
  - apply Normal_variable, Walk_free, Free.
Qed.

(** ** Маркерное значение и трек-сохранение для телескопа голов

    Маркер: если [x] встречается в списке логических имён телескопа и не
    является именем его слоя, то [x] — лист образа канонической
    подстановки; листья нормальных форм свободны, значит [x] свободна
    и [θ̂ x = LVar x]. *)
Lemma bridge_tele_head_mark : forall (x : variable) (qs' : list variable)
    B (out : state) (S_out : store_normalizes (store out))
    (sigma : StoreImpl.t) (h : Terms.term B),
  ~ In x qs' ->
  (forall x0, In x0 (x :: qs') ->
    (forall z, occurs z (normal_substitution (store out) S_out x0) ->
      StoreImpl.lookup z (store out) = None)) ->
  forall z, In z (term_logical_support
      (tele_head qs' (RP.norm_term (store out) S_out
        (Terms.solution_term
          (fun y => match StoreImpl.lookup y sigma with
                    | Some u => u | None => LVar y end) h)))) ->
  z = x ->
  normal_substitution (store out) S_out x = LVar x.
Proof.
  intros x qs' B out S_out sigma h Notin Free z Hz ->.
  apply support_tele_head in Hz; [|exact Notin].
  rewrite bridge_norm_term_solution in Hz.
  destruct (support_solution_term _ _ _ _ Hz) as [y [Iy Hx]].
  assert (Occ : occurs x (normal_substitution (store out) S_out y)).
  { exact (support_lift_occurs _ _ _ Hx). }
  assert (Unb : StoreImpl.lookup x (store out) = None).
  { exact (bridge_normal_leaf_free _ _ _
      (normal_substitution_correct (store out) S_out y) x Occ). }
  exact (normal_substitution_unbound _ _ _ Unb).
Qed.

(** Следующие леммы строят сохранение значений при перекодировке
    телескопа и расширении окружения; итог дан в [bridge_tele_head_track]. *)
(** ** Позиции телескопа и прозрачность окружения *)




(** Some-головность позиции: на нулевой глубине ложно, иначе — голова
    есть. Предикат задаётся разбором глубины и наличием предшественника. *)
Definition some_headed (m : nat) {B : Type}
    : RF.binders m B -> Prop :=
  match m as m0 return (RF.binders m0 B -> Prop) with
  | O => fun _ => False
  | S m' => fun c => exists c0, c = Some c0
  end.





(** Позиция не является внешним маркером слоя: предикат
    (на каждой конкретной глубине тип есть [option] и сравнение с
    [None] типизируется). *)
Definition pos_not_outer (m : nat) {B : Type}
    : RF.binders m (option B) -> Prop :=
  match m as m0 return (RF.binders m0 (option B) -> Prop) with
  | O => fun P => P <> None
  | S m' => fun P => P <> None
  end.

(** Поточечно равные базовые окружения дают равные значения на всех
    позициях телескопа; равенство функций окружения не требуется. *)
Lemma env_tele_transparent : forall theta (qs : list variable),
  forall (B : Type) (e1 e2 : environment (option B)),
  (forall c : option B, e1 c = e2 c) ->
  forall (P : RF.binders (length qs) (option B)),
  env_tele theta qs e1 P = env_tele theta qs e2 P.
Proof.
  intros theta qs.
  induction qs as [|y qs' IH]; intros B e1 e2 Ag P.
  - cbv [env_tele] in *. exact (Ag P).
  - destruct P as [P'|].
    + simpl.
      apply (IH (option B) (extend_environment (theta y) e1)
        (extend_environment (theta y) e2)).
      intros c. unfold extend_environment.
      destruct c as [c'|]; [exact (Ag c')|reflexivity].
    + simpl.
      apply (IH (option B) (extend_environment (theta y) e1)
        (extend_environment (theta y) e2)).
      intros c. unfold extend_environment.
      destruct c as [c'|]; [exact (Ag c')|reflexivity].
Qed.

(** Позиция [None] непустого телескопа не зависит от базового окружения.
    Индукция по хвосту списка обобщает тип и оба окружения; база следует
    из определения расширения окружения. *)
Lemma env_tele_cons_none : forall (theta : variable -> runtime_term) (z : variable)
    (us : list variable) (B : Type) (e1 e2 : environment B),
  env_tele theta (z :: us) e1 None = env_tele theta (z :: us) e2 None.
Proof.
  intros theta z us.
  revert z.
  induction us as [|w us' IH]; intros z B e1 e2.
  - reflexivity.
  - apply (IH w (option B) (extend_environment (theta z) e1)
      (extend_environment (theta z) e2)).
Qed.

(** Полиморфная форма предыдущей леммы: значение позиции [None] не
    зависит от окружения даже при различных базовых типах. *)
Lemma env_tele_cons_none_poly : forall (theta : variable -> runtime_term) (z : variable)
    (us : list variable) (X Y : Type) (e1 : environment (option X)) (e2 : environment Y),
  env_tele theta (z :: us) e1 None = env_tele theta (z :: us) e2 None.
Proof.
  intros theta z us.
  revert z.
  induction us as [|w us' IH]; intros z X Y e1 e2.
  - reflexivity.
  - apply (IH w (option X) (option Y)
      (extend_environment (theta z) e1)
      (extend_environment (theta z) e2)).
Qed.

(** Итерация [option] глубины [j]: [B] при [j = 0] и [j] слоёв
    [option] над [B] в остальных случаях. Нужна как тип окружения-телескопа,
    наращиваемого по списку переменных. *)
Fixpoint opt_iter (j : nat) (B : Type) : Type :=
  match j with
  | O => B
  | S j' => option (opt_iter j' B)
  end.

(** Последовательное расширение окружения образами [theta x] по всем
    переменным [xs]. Тип результата в точности [opt_iter (length xs) B]. *)
Fixpoint fold_extend (theta : variable -> runtime_term) (xs : list variable)
    {B : Type} (env : environment B) : environment (opt_iter (length xs) B) :=
  match xs as xs0 return environment (opt_iter (length xs0) B) with
  | [] => env
  | x :: xs' => extend_environment (theta x) (fold_extend theta xs' env)
  end.

(** Аналогичная свёртка по скобкам [RF.binders]: слой за слоем применяет
    [binders_opt_back ∘ sh_iter k], сохраняя исходную глубину [k]. *)
Fixpoint fold_bob (theta : variable -> runtime_term) (xs : list variable)
    {B : Type} (k : nat) (b : RF.binders k B)
    : RF.binders k (opt_iter (length xs) B) :=
  match xs with
  | [] => b
  | x :: xs' => binders_opt_back k (sh_iter k (fold_bob theta xs' k b))
  end.

(** Проход по списку добавляет один и тот же слой [Some] как к результату
    глубины [S k], так и к результату глубины [k]. *)
Lemma fold_bob_succ : forall (theta : variable -> runtime_term) (xs : list variable)
    (B : Type) (k : nat) (b : RF.binders k B),
  fold_bob theta xs (S k) (Some b) = Some (fold_bob theta xs k b).
Proof.
  induction xs as [|x xs' IH]; intros B k b.
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

(** Свёртка телескопа: замкнутая форма [fold_bob] на Some-позиции.
    Рекурсивный вызов идёт на глубине [0]: один слой [option] добавляется
    снаружи ядра [opt_iter], а внешние [k] слоёв навешивает [tele_some k];
    по [tele_some_iter_opt] это в точности [iter_opt k (Some ...)]. *)
Fixpoint fold_tele (theta : variable -> runtime_term) (xs : list variable)
    {Y : Type} (k : nat) (c : Y) : RF.binders k (opt_iter (length xs) Y) :=
  match xs as xs0 return (RF.binders k (opt_iter (length xs0) Y)) with
  | [] => tele_some k c
  | x :: xs' => tele_some k (Some (fold_tele theta xs' 0 c))
  end.

(** На внешнем связанном имени свёртка перекодировок совпадает с
    явной конструкцией [fold_tele]. *)
Lemma fold_bob_tele_some : forall (theta : variable -> runtime_term)
    (xs : list variable) (Y : Type) (k : nat) (c : Y),
  fold_bob theta xs k (tele_some k c) = fold_tele theta xs k c.
Proof.
  induction xs as [|x xs' IH]; intros Y k c.
  - reflexivity.
  - simpl. rewrite IH.
    destruct xs' as [|y xs''].
    + simpl.
      rewrite sh_iter_tele_some.
      change (binders_opt_back k (Some (tele_some k c)) =
        tele_some k (Some c)).
      rewrite binders_opt_back_tele_some, tele_some_iter_opt. reflexivity.
    + simpl.
      rewrite sh_iter_tele_some.
      change (binders_opt_back k
        (Some (tele_some k (Some (fold_tele theta xs'' 0 c)))) =
        tele_some k (Some (Some (fold_tele theta xs'' 0 c)))).
      rewrite binders_opt_back_tele_some, tele_some_iter_opt. reflexivity.
Qed.

(** Каждая позиция либо маркер нового слоя, либо сдвиг прежней позиции. *)
Lemma sh_iter_position_cases : forall k B (b : RF.binders (S k) B),
  b = ms_iter k O \/ exists a, b = sh_iter k a.
Proof.
  induction k as [|k IH]; intros B b.
  - destruct b as [b|]; [right; exists b | left]; reflexivity.
  - destruct b as [b|].
    + destruct (IH B b) as [H|[a H]].
      * left. simpl. now rewrite H.
      * right. exists (Some a). simpl. now rewrite H.
    + right. exists None. reflexivity.
Qed.

(** Любая позиция телескопа является контекстным именем либо маркером. *)
Lemma tele_position_shape : forall us B (b : RF.binders (length us) B),
  (exists c : B, b = tele_some (length us) c) \/ is_marker us b.
Proof.
  induction us as [|x us IH]; intros B b.
  - left. exists b. reflexivity.
  - cbn [length].
    destruct (sh_iter_position_cases (length us) B b) as [H|[a H]].
    + right. simpl. now left.
    + destruct (IH B a) as [[c Hc]|Hm].
      * left. exists c. rewrite H, Hc. apply sh_iter_tele_some.
      * right. simpl. right. exists a. auto.
Qed.

(** Перекодировка скобок коммутирует с отображением базовых имён. *)
Lemma binders_opt_back_map : forall k B C (f : B -> C)
    (b : RF.binders (S k) B),
  binders_opt_back k (RD.binders_map (S k) f b) =
  RD.binders_map k (option_map f) (binders_opt_back k b).
Proof.
  induction k as [|k IH]; intros B C f b.
  - reflexivity.
  - destruct b as [b|]; simpl.
    + change (Some (binders_opt_back k (RD.binders_map (S k) f b)) =
        Some (RD.binders_map k (option_map f) (binders_opt_back k b))).
      now rewrite IH.
    + reflexivity.
Qed.

(** Сдвиг с перекодировкой отображает [Some] на базовые имена. *)
Lemma binders_opt_back_sh_map : forall k B (b : RF.binders k B),
  binders_opt_back k (sh_iter k b) = RD.binders_map k (@Some B) b.
Proof.
  induction k as [|k IH]; intros B b.
  - reflexivity.
  - destruct b as [b|]; simpl.
    + change (Some (binders_opt_back k (sh_iter k b)) =
        Some (RD.binders_map k (@Some B) b)).
      now rewrite IH.
    + reflexivity.
Qed.

(** Значение телескопа естественно относительно отображения базовых имён,
    если соответствующие имена имеют одинаковые значения в окружениях. *)
Lemma env_tele_map : forall theta us B C (f : B -> C)
    (env : environment B) (env' : environment C),
  (forall b, env' (f b) = env b) ->
  forall b, env_tele theta us env' (RD.binders_map (length us) f b) =
    env_tele theta us env b.
Proof.
  intros theta us.
  induction us as [|x us IH]; intros B C f env env' H b.
  - apply H.
  - cbn [length env_tele]. rewrite binders_opt_back_map.
    apply IH. intros [a|]; simpl.
    + apply H.
    + reflexivity.
Qed.

(** Сохранение значений под свёртками [fold_extend]/[fold_bob] на позициях
    телескопа, представленных внешними именами ([tele_some]) либо
    маркерами ([is_marker]). Случай [tele_some] использует индукцию
    по [xs] со вспомогательным инвариантом; случай маркера
    [ms_iter] — индукция по [us] через [fold_ms]; для поднятого маркера
    используется естественность [env_tele] относительно [Some]. *)
Lemma env_tele_track_fold_tele : forall (theta : variable -> runtime_term)
    (xs : list variable) (us : list variable) (B : Type)
    (env : environment B) (b : RF.binders (length us) B),
  (exists c : B, b = tele_some (length us) c) \/ is_marker us b ->
  env_tele theta us (fold_extend theta xs env)
    (fold_bob theta xs (length us) b) = env_tele theta us env b.
Proof.
  intros theta xs us B env b H.
  assert (marker_none_nonempty : forall (q : variable) (qs' : list variable) (T : Type),
    is_marker (q :: qs') (@None (RF.binders (length qs') T))).
  { intros z0 zs0 T; induction zs0 as [|q0 qs0 IHq]; simpl.
    - left. reflexivity.
    - right. exists (@None (RF.binders (length qs0) T)). split.
      + apply IHq.
      + cbn [sh_iter RD.shLift]. reflexivity. }
  assert (bob_sh_ms : forall (k : nat) (T : Type),
    binders_opt_back (S k) (sh_iter (S k) (@ms_iter k T O)) = @ms_iter k (option T) O).
  { induction k as [|k' IK]; intros T.
    - reflexivity.
    - cbn [ms_iter sh_iter binders_opt_back RD.ms_lift RD.binders_map RD.shLift].
      cbn [RD.shLift].
      change (Some (binders_opt_back (S k') (sh_iter (S k') (@ms_iter k' T O))) =
        Some (@ms_iter k' (option T) O)).
      rewrite IK. reflexivity. }
  assert (fold_ms : forall (zs : list variable) (T : Type) (k : nat),
    fold_bob theta zs (S k) (@ms_iter k T O) = @ms_iter k (opt_iter (length zs) T) O).
  { induction zs as [|z zs' IHz]; intros T k.
    - reflexivity.
    - cbn [fold_bob]. rewrite IHz.
      change (binders_opt_back (S k) (sh_iter (S k) (@ms_iter k (opt_iter (length zs') T) O)) =
        @ms_iter k (option (opt_iter (length zs') T)) O).
      apply bob_sh_ms. }
  destruct H as [[c Hc] | Hm].
  - subst b.
    rewrite fold_bob_tele_some.
    generalize dependent B.
    induction xs as [|x xs' IH]; intros B env c.
    + reflexivity.
    + cbn [fold_extend fold_tele].
      assert (Cons : forall (zs : list variable),
          forall (E : environment B),
          env_tele theta us (fold_extend theta zs E)
            (tele_some (length us) (fold_tele theta zs 0 c)) =
          env_tele theta us E (tele_some (length us) c)).
      { induction zs as [|z zs' IHc]; intros E.
        - reflexivity.
        - cbn [fold_extend fold_tele].
          change (env_tele theta us (extend_environment (theta z) (fold_extend theta zs' E))
            (tele_some (length us) (Some (fold_tele theta zs' 0 c))) =
            env_tele theta us E (tele_some (length us) c)).
          rewrite tele_some_iter_opt.
          refine (eq_trans (env_tele_track_context theta us (opt_iter (length zs') B)
            (fold_extend theta zs' E) (theta z) (fold_tele theta zs' 0 c)) _).
          apply IHc. }
      rewrite tele_some_iter_opt.
      refine (eq_trans (env_tele_track_context theta us (opt_iter (length xs') B)
        (fold_extend theta xs' env) (theta x) (fold_tele theta xs' 0 c)) _).
      apply (Cons xs' env).
  - induction us as [|x us' IHus] in B, env, b, Hm |- *; simpl in Hm.
    + contradiction.
    + destruct Hm as [Hb | [b0 [Hm0 Hb]]].
      * subst b. cbn [length].
        rewrite (fold_ms xs B (length us')).
        refine (eq_trans (env_tele_track_deepest theta x us' (opt_iter (length xs) B) (fold_extend theta xs env)) _).
        apply eq_sym. apply (env_tele_track_deepest theta x us' B env).
      * subst b.
        clear IHus Hm0 marker_none_nonempty bob_sh_ms fold_ms.
        induction xs as [|z zs IH].
        { reflexivity. }
        { cbn [fold_extend fold_bob].
          rewrite binders_opt_back_sh_map.
          rewrite (env_tele_map theta (x :: us') _ _ Some
            (fold_extend theta zs env)
            (extend_environment (theta z) (fold_extend theta zs env))).
          - exact IH.
          - reflexivity. }
Qed.

(** Внешняя позиция [None] сохраняется свёрткой перекодировок. *)
Lemma fold_bob_none : forall (theta : variable -> runtime_term) (xs : list variable)
    (B : Type) (k : nat),
  fold_bob theta xs (S k) (@None (RF.binders k B)) = @None (RF.binders k (opt_iter (length xs) B)).
Proof.
  induction xs as [|x xs' IH]; intros B k.
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

(** Свёртка [fold_extend] точна на всех позициях телескопа: при
    последовательном расширении окружения по [xs] и соответствующей
    перекодировке скобок [fold_bob] значение [env_tele] не меняется. *)
Lemma env_tele_track_fold : forall (theta : variable -> runtime_term)
    (xs : list variable) (us : list variable) (B : Type)
    (env : environment B) (b : RF.binders (length us) B),
  env_tele theta us (fold_extend theta xs env)
    (fold_bob theta xs (length us) b) = env_tele theta us env b.
Proof.
  intros theta xs us B env b.
  apply env_tele_track_fold_tele.
  apply tele_position_shape.
Qed.

(** Значения связанных позиций головы сохраняются при добавлении слоя
    окружения и соответствующей перекодировке. Более сильная предыдущая
    лемма обеспечивает равенство даже без условия принадлежности списку имён. *)
Lemma bridge_tele_head_track : forall theta (x : variable)
    (qs' : list variable) B (env : environment B) (inner : Terms.term B),
  forall b, In b (term_binder_support (tele_head qs' inner)) ->
    env_tele theta qs' (extend_environment (theta x) env)
      (binders_opt_back (length qs') (sh_iter (length qs') b)) =
    env_tele theta qs' env b.
Proof.
  intros theta x qs' B env inner b Hb.
  change (env_tele theta qs' (fold_extend theta [x] env)
    (fold_bob theta [x] (length qs') b) = env_tele theta qs' env b).
  exact (env_tele_track_fold theta [x] qs' B env b).
Qed.

(** Шаг общей развёртки: применение фузии [bridge_close_term_shift] к
    слою [closeTerm x] с окружениями [e1 = env_tele qs' (extend (θ x)
    env)], [e0 = env_tele qs' env] — [env_tele (x :: qs') env]
    определённо равен [e1 ∘ binders_opt_back (length qs')]. *)
Lemma bridge_unwind_step : forall theta (x : variable) (qs' : list variable)
    B (env : environment B)
    (u : Terms.term (RF.binders (length qs') B)),
  (forall z, In z (term_logical_support u) -> z = x ->
    env_tele theta qs' (extend_environment (theta x) env)
      (binders_opt_back (length qs') (ms_iter (length qs') O)) = LVar x) ->
  (forall b, In b (term_binder_support u) ->
    env_tele theta qs' (extend_environment (theta x) env)
      (binders_opt_back (length qs') (sh_iter (length qs') b)) =
    env_tele theta qs' env b) ->
  instantiate (env_tele theta (x :: qs') env)
    (RD.closeTerm x (sh_iter (length qs')) (ms_iter (length qs')) u) =
  instantiate (env_tele theta qs' env) u.
Proof.
  intros theta x qs' B env u Mark Track.
  change (instantiate
      (fun b : RF.binders (S (length qs')) B =>
        env_tele theta qs' (extend_environment (theta x) env)
          (binders_opt_back (length qs') b))
      (RD.closeTerm x (sh_iter (length qs')) (ms_iter (length qs')) u) =
    instantiate (env_tele theta qs' env) u).
  exact (bridge_close_term_shift (length qs') x B
    (env_tele theta qs' (extend_environment (theta x) env))
    (env_tele theta qs' env) u
    Mark Track).
Qed.

(** Голова после закрытия и раскрытия каноническими свидетелями совпадает
    с нормализованным образом открытой головы. Формулировка предполагает
    бесповторность списка, свободу листьев указанных нормальных образов и
    отсутствие имён списка в области [sigma]. Доказательство использует
    бесповторность; свобода листьев следует из нормальности образов, а
    предпосылка об области [sigma] в нём несущественна. Утверждение
    относится к конкретному выбору свидетелей, а не к произвольной
    обратной цепочке. *)
Lemma bridge_derived_head_unwind : forall (quantified : list variable)
    (B : Type) (env : environment B) (out : state)
    (S_out : store_normalizes (store out)) (sigma : StoreImpl.t)
    (h : Terms.term B),
  NoDup quantified ->
  (forall x, In x quantified ->
    (forall z, occurs z (normal_substitution (store out) S_out x) ->
      StoreImpl.lookup z (store out) = None)) ->
  (forall x, In x quantified ->
    StoreImpl.lookup x sigma = None) ->
  instantiate
    (env_tele (normal_substitution (store out) S_out) quantified env)
    (tele_head quantified
      (RP.norm_term (store out) S_out
        (Terms.solution_term
          (fun x => match StoreImpl.lookup x sigma with
                    | Some u => u | None => LVar x end) h))) =
  instantiate env
    (Terms.solution_term
      (fun y => instance (normal_substitution (store out) S_out)
        (match StoreImpl.lookup y sigma with
         | Some u => u | None => LVar y end)) h).
Proof.
  intros quantified B env out S_out sigma h ND Free Dom.
  (** Индукция по списку с обобщением окружения: шаг — [bridge_unwind_step],
      маркер — [bridge_tele_head_mark] + [env_tele_track_deepest],
      трек — [bridge_tele_head_track]. *)
  revert env.
  induction quantified as [|x qs' IH]; intros env0.
  - cbn [tele_head]. rewrite bridge_norm_term_solution. apply f_equal.
    exact (bridge_solution_term_comp (normal_substitution (store out) S_out)
      (fun x => match StoreImpl.lookup x sigma with
                | Some u => u | None => LVar x end) B h).
  - inversion ND as [|? ? Notin NDqs']; subst.
    set (inner0 := RP.norm_term (store out) S_out
      (Terms.solution_term
        (fun y => match StoreImpl.lookup y sigma with
                  | Some u => u | None => LVar y end) h)).
    set (u := tele_head qs' inner0).
    assert (M : forall z, In z (term_logical_support u) -> z = x ->
      env_tele (normal_substitution (store out) S_out) qs'
        (extend_environment (normal_substitution (store out) S_out x) env0)
        (binders_opt_back (length qs') (ms_iter (length qs') O)) = LVar x).
    { intros z Hz Ex. rewrite Ex in Hz.
      rewrite binders_opt_back_ms.
      rewrite env_tele_track_none.
      exact (bridge_tele_head_mark x qs' B out S_out sigma h Notin
        (fun x0 Ix0 => Free x0 Ix0) x Hz eq_refl). }
    assert (T : forall b, In b (term_binder_support u) ->
      env_tele (normal_substitution (store out) S_out) qs'
        (extend_environment (normal_substitution (store out) S_out x) env0)
        (binders_opt_back (length qs') (sh_iter (length qs') b)) =
      env_tele (normal_substitution (store out) S_out) qs' env0 b).
    { intros b Hb. exact (bridge_tele_head_track
        (normal_substitution (store out) S_out) x qs' B env0 inner0 b Hb). }
    refine (eq_trans
      (bridge_unwind_step (normal_substitution (store out) S_out)
        x qs' B env0 u M T) _).
    cbn [tele_head].
    exact (IH NDqs'
      (fun x0 Ix0 => Free x0 (or_intror Ix0))
      (fun x0 Ix0 => Dom x0 (or_intror Ix0)) env0).
Qed.

(** ** Условная композиция с продолжением

    Следующая секция рассматривает произвольные замыкания и явно принимает
    две сильные гипотезы. В частности, всеуровневая реализуемость здесь
    не выводится из [prepare]. Контрпримеры к ней и к произвольному
    префиксу даны в [RuleDerivedCut]. Для фактического шага дальнейший
    маршрут использует [uniform_replace_wf] и реальные свидетели вместо
    этих гипотез; результат находится в [RuleDerivedUniform]. *)

Section Composition.
  Context (n l : nat).

(** Локальное обязательство forward-переноса продолжения: вывод
    продолжения, использующий замыкание производной формулы, переносится
    на контекст с замыканием закона. Это и есть точное место наблюдений
    1–3 §3.1: реализуемость производной формулы из закона и ответа
    запроса ([clause_realizable_below derived_cl (law_cl :: C)] — та же
    предпосылка, что требуют [Pure.Uniform.PureUniformLemmaReuse.uniform_context_cut_below]
    и [uniform_back_cut_below]), плюс контекстное ослабление, добавляющее
    замыкание закона. Прямой разрез даёт перенос лишь в контекстах вида
    [d1 ++ derived :: law :: C]; переход от операционного контекста
    [derived :: C] к такому — отдельное ослабление, здесь объединённое
    с разрезом в одной явно принятой гипотезе. *)
  Hypothesis bridge_continuation_obligation :
    forall (B : Type) (env : environment B)
      (theta : variable -> runtime_term)
      (C : list PureFormulas.closure)
      (law_cl derived_cl : PureFormulas.closure) (k : RF.goal B),
    PureUniformLemmaReuse.clause_realizable_below derived_cl (law_cl :: C) ->
    uniform n l (derived_cl :: C) B (solution_environment theta env)
      (solution_goal theta (RT.translate_goal k)) ->
    uniform n l (law_cl :: C) B (solution_environment theta env)
      (solution_goal theta (RT.translate_goal k)).

(** Отдельная сильная гипотеза реализуемости: она утверждает её для
    любых двух замыканий и любого контекста указанного вида, без связи
    между замыканиями. Это предпосылка секции, а не установленный факт
    о произвольных программных формулах. *)
  Hypothesis bridge_derived_realizable :
    forall (B : Type) (env : environment B)
      (theta : variable -> runtime_term)
      (C : list PureFormulas.closure)
      (law_cl derived_cl : PureFormulas.closure),
    PureUniformLemmaReuse.clause_realizable_below derived_cl (law_cl :: C).

(** Сведение [GRule] к чистому выводу. Структура доказательства:
    обязательство переносит вывод продолжения на контекст с законом; затем
    конъюнкция запроса с локальной импликацией закона собирается
    конструкторами [U_and] и [U_implies] с учётом дистрибутивности
    [solution] над законом ([bridge_solution_law]). *)
  Theorem rule_syntactic_reduction : forall (B : Type)
      (env : environment B) (theta : variable -> runtime_term)
      (C : list PureFormulas.closure)
      (q k : RF.goal B) (n' : nat)
      (a : RF.goal (RF.binders n' B)) (d' : RF.clause (RF.binders n' B))
      (derived_clause : RF.clause B)
      (law_cl derived_cl : PureFormulas.closure),
    law_cl = {| PureFormulas.closure_binders := B;
                PureFormulas.closure_clause :=
                  solution_clause theta
                    (RT.law n' (RT.translate_goal a)
                      (RT.translate_clause d'));
                PureFormulas.closure_env :=
                  solution_environment theta env |} ->
    derived_cl = {| PureFormulas.closure_binders := B;
                    PureFormulas.closure_clause :=
                      solution_clause theta
                        (RT.translate_clause derived_clause);
                    PureFormulas.closure_env :=
                      solution_environment theta env |} ->
    uniform n l (solution_context theta C) B
      (solution_environment theta env)
      (solution_goal theta (RT.translate_goal q)) ->
    uniform n l (derived_cl :: solution_context theta C) B
      (solution_environment theta env)
      (solution_goal theta (RT.translate_goal k)) ->
    uniform n l (solution_context theta C) B
      (solution_environment theta env)
      (solution_goal theta
        (RT.translate_goal (RF.GRule q n' a d' k))).
  Proof.
    intros B env theta C q k n' a d' derived_clause law_cl derived_cl
      Law Derived UQ UK.
    subst law_cl derived_cl.
    assert (Real : PureUniformLemmaReuse.clause_realizable_below
        {| PureFormulas.closure_binders := B;
           PureFormulas.closure_clause :=
             solution_clause theta (RT.translate_clause derived_clause);
           PureFormulas.closure_env := solution_environment theta env |}
        ({| PureFormulas.closure_binders := B;
            PureFormulas.closure_clause :=
              solution_clause theta
                (RT.law n' (RT.translate_goal a)
                  (RT.translate_clause d'));
            PureFormulas.closure_env := solution_environment theta env |}
          :: solution_context theta C)).
    { exact (bridge_derived_realizable B env theta
        (solution_context theta C)
        {| PureFormulas.closure_binders := B;
           PureFormulas.closure_clause :=
             solution_clause theta
               (RT.law n' (RT.translate_goal a)
                 (RT.translate_clause d'));
           PureFormulas.closure_env := solution_environment theta env |}
        {| PureFormulas.closure_binders := B;
           PureFormulas.closure_clause :=
             solution_clause theta (RT.translate_clause derived_clause);
           PureFormulas.closure_env := solution_environment theta env |}). }
    assert (UK' : uniform n l
        ({| PureFormulas.closure_binders := B;
            PureFormulas.closure_clause :=
              solution_clause theta
                (RT.law n' (RT.translate_goal a)
                  (RT.translate_clause d'));
            PureFormulas.closure_env := solution_environment theta env |}
          :: solution_context theta C) B
        (solution_environment theta env)
        (solution_goal theta (RT.translate_goal k))).
    { exact (bridge_continuation_obligation B env theta
        (solution_context theta C)
        {| PureFormulas.closure_binders := B;
           PureFormulas.closure_clause :=
             solution_clause theta
               (RT.law n' (RT.translate_goal a)
                 (RT.translate_clause d'));
           PureFormulas.closure_env := solution_environment theta env |}
        {| PureFormulas.closure_binders := B;
           PureFormulas.closure_clause :=
             solution_clause theta (RT.translate_clause derived_clause);
           PureFormulas.closure_env := solution_environment theta env |}
        k Real UK). }
    cbn [RT.translate_goal solution_goal].
    apply U_and; [exact UQ |].
    apply U_implies.
    exact UK'.
  Qed.

(** Частный случай обязательства: когда вывод продолжения уже дан в
    контексте [d1 ++ derived :: law :: C], перенос делается прямым
    разрезом [uniform_context_cut_below] без отдельного ослабления. *)
  Lemma bridge_continuation_cut_below : forall (B : Type)
      (env : environment B) (d1 : list PureFormulas.closure)
      (C : list PureFormulas.closure) (k : RF.goal B)
      (law_cl derived_cl : PureFormulas.closure),
    PureUniformLemmaReuse.clause_realizable_below derived_cl (law_cl :: C) ->
    uniform n l (d1 ++ derived_cl :: law_cl :: C) B env
      (RT.translate_goal k) ->
    uniform n l (d1 ++ law_cl :: C) B env (RT.translate_goal k).
  Proof.
    intros B env d1 C k law_cl derived_cl Real UK.
    exact (PureUniformLemmaReuse.uniform_context_cut_below derived_cl
      (law_cl :: C) Real n l d1 B env (RT.translate_goal k) UK).
  Qed.

End Composition.

(** Развёртка головы доказана; результат секции композиции условен по
    явно указанным гипотезам секции. Общая семантическая корректность
    Rule-поиска в этом файле не утверждается. *)
