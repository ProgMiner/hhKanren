From Stdlib Require Import List Arith Lia.
Require Import Terms.

(** * Операции над связанными именами термов

    Здесь меняется представление связанных имён: полное отображение
    переименовывает их, частичное позволяет раскрыть выбранные позиции
    одним термом, а окружение задаёт терм для каждой позиции. Имеющиеся
    в исходном терме логические и eigen-имена при этом не меняются.
    Чтобы добавить одно связанное имя, расширяем тип имён [B] до [option B]:
    [Some b] обозначает старое имя, [None] — новое. *)

(** ** Проверка границ имён в термах формул *)

(** Корректность терма формулы при границе [bound] и уровне [level] требует,
    чтобы идентификаторы свободных имён были строго ниже границы, а уровни
    не превосходили [level]. Допустимость связанного имени определяется
    типом [B]; терм, подставляемый при раскрытии, проверяется отдельно. *)
Definition formula_term_wf {B} (bound level : nat) (t : term B) : Prop :=
  @Terms.term_fold B Prop
    (fun x => fst x < bound /\ snd x <= level)
    (fun x => fst x < bound /\ snd x <= level)
    (fun _ => True) (fun _ => True) and t.
Arguments formula_term_wf {B} bound level !t /.

(** Корректность вставленного runtime-терма совпадает с его корректностью
    как терма без связанных имён: вложение [lift_runtime] сохраняет обе
    компоненты определения [runtime_term_wf]. Индукция разбирает конструкторы
    терма; список идентификаторов пары раскладывается по компонентам. *)
Lemma formula_term_wf_lift_runtime : forall B n level (t : runtime_term),
  formula_term_wf n level (@lift_runtime B t) <->
  runtime_term_wf n level t.
Proof.
  intros B n level t; induction t as [x|x|x|c|a IHa b IHb];
    unfold runtime_term_wf in *; simpl in *.
  - split.
    + intros [A L]; split; [|exact L]. intros i [E|[]]; subst; exact A.
    + intros [A L]; split; auto. apply (A (fst x)); simpl; auto.
  - split.
    + intros [A L]; split; [|exact L]. intros i [E|[]]; subst; exact A.
    + intros [A L]; split; auto. apply (A (fst x)); simpl; auto.
  - destruct x.
  - split; [intros _; split; [intros i []|exact I]|intros _; exact I].
  - split.
    + intros [FA FB]; split.
      * intros i IAB. apply in_app_or in IAB. destruct IAB as [IA|IB].
        -- exact (proj1 (proj1 IHa FA) i IA).
        -- exact (proj1 (proj1 IHb FB) i IB).
      * split; [exact (proj2 (proj1 IHa FA))|exact (proj2 (proj1 IHb FB))].
    + intros [AB [SA SB]]; split.
      * apply (proj2 IHa). split; [|exact SA].
        intros i IA. exact (AB i (in_or_app _ _ _ (or_introl IA))).
      * apply (proj2 IHb). split; [|exact SB].
        intros i IB. exact (AB i (in_or_app _ _ _ (or_intror IB))).
 Qed.

(** При пустом типе связанных имён вложение тождественно, поэтому обе
    проверки корректности применимы к самому runtime-терму. *)
Lemma formula_term_wf_runtime : forall (t : runtime_term) n level,
    formula_term_wf n level t <-> runtime_term_wf n level t.
Proof.
  intros t n level.
  rewrite <- (lift_runtime_runtime t) at 1.
  exact (formula_term_wf_lift_runtime Empty_set n level t).
Qed.

(** Проверка терма с пустым типом связанных имён даёт runtime-проверку. *)
Lemma formula_term_wf_to_runtime : forall (t : runtime_term) n level,
    formula_term_wf n level t -> runtime_term_wf n level t.
Proof.
  intros t n level. exact (proj1 (formula_term_wf_runtime t n level)).
Qed.

(** Допустимый runtime-свидетель проходит проверку терма с пустым
    типом связанных имён. *)
Lemma proof_term_to_formula_term_wf : forall t n l,
    runtime_term_wf n l t -> formula_term_wf n l t.
Proof.
  intros t n l. exact (proj2 (formula_term_wf_runtime t n l)).
Qed.

(** Вложение корректного runtime-терма даёт корректный терм формулы.
    Граница идентификаторов и ограничение уровня даны раздельно. *)
Lemma lift_runtime_formula_wf : forall n l B (t : runtime_term),
    ids_below n t -> scoped_term l t ->
    formula_term_wf n l (@lift_runtime B t).
Proof.
  intros n l B t I S.
  exact (proj2 (formula_term_wf_lift_runtime B n l t) (conj I S)).
Qed.

(** Достаточно корректности исходного runtime-терма. *)
Lemma lift_runtime_wf : forall n l B (u : runtime_term),
  runtime_term_wf n l u ->
  formula_term_wf n l (@lift_runtime B u).
Proof.
  intros n l B u. exact (proj2 (formula_term_wf_lift_runtime B n l u)).
Qed.

(** Увеличение границы и уровня сохраняет корректность терма. Индукция по
    терму использует транзитивность неравенств для переменных. *)
Lemma formula_term_wf_mono : forall B (t : term B) n m k l,
    n <= m -> k <= l -> formula_term_wf n k t ->
    formula_term_wf m l t.
Proof.
  unfold formula_term_wf.
  intros B t; induction t; simpl; intros; try tauto; try lia.
  destruct H1; split; eauto.
Qed.

(** Для синтаксического терма всегда можно выбрать границу и уровень,
    охватывающие все его свободные имена. *)
Lemma open_context_term_bound : forall B (t : term B),
  exists n l, formula_term_wf n l t.
Proof.
  intros B t. induction t as [x|x|x|c|a [n [l A]] b [m [k D]]].
  - exists (S (fst x)), (snd x). simpl. lia.
  - exists (S (fst x)), (snd x). simpl. lia.
  - exists 0, 0. exact I.
  - exists 0, 0. exact I.
  - exists (Nat.max n m), (Nat.max l k). simpl. split.
    + eapply formula_term_wf_mono; [| |exact A]; lia.
    + eapply formula_term_wf_mono; [| |exact D]; lia.
Qed.

(** ** Корректность после подстановки логических имён *)

(** Подстановка [solution_term] сохраняет корректность терма, если
    каждый образ корректен, когда сама переменная корректна
    (свободные переменные — по корректности исходного листа). *)
Lemma solution_term_wf : forall n l (sig : variable -> runtime_term),
  (forall y, formula_term_wf n l (@LVar Empty_set y) ->
              runtime_term_wf n l (sig y)) ->
  forall B (t : term B),
    formula_term_wf n l t ->
    formula_term_wf n l (Terms.solution_term sig t).
Proof.
  intros n l sig Hsig B t.
  unfold formula_term_wf in *.
  induction t; intros W; simpl in *;
    try (exact W); try (exact I);
    try (apply lift_runtime_wf; apply Hsig; exact W);
    try (destruct W as [Wa Wb]; split; auto).
Qed.

(** Подстановка сохраняет корректность терма на расширенной границе
    прямоугольника, не меняя связанные и eigen-переменные. *)
Lemma open_rectangle_solution_term_wf : forall B (t : term B) n level rho,
    scoped_instance rho -> formula_term_wf n level t ->
    formula_term_wf (open_rectangle_bound n level rho) level
      (solution_term rho t).
Proof.
  intros B t; induction t as [x|x|x|c|a IH b IH'];
    intros n level rho SC W; simpl in *; try exact I.
  - apply lift_runtime_wf. split.
    + apply open_rectangle_bound_image; tauto.
    + eapply (scoped_term_mono (rho x) (snd x) level); [tauto|apply SC].
  - destruct W as [X L]. split; [|exact L].
    unfold open_rectangle_bound. pose proof (Nat.le_max_l n
      (open_solution_bound (variable_rectangle n level) rho)); lia.
  - destruct W as [A B0]. split; [apply IH|apply IH']; auto.
Qed.

(** ** Переименование и подстановка связанных имён *)

(** Переименование только связанных имён терма. *)
Definition rename_binders_term {B C} (f : B -> C) (t : term B) : term C :=
  term_fold (fun x => LVar x) (fun x => EVar x)
    (fun b => BVar (f b)) (fun c => Cst c) (fun a b => Con a b) t.
Arguments rename_binders_term {B C} f !t /.

(** Переименование связанных имён сохраняет корректность терма. *)
Lemma rename_binders_term_wf : forall B C (t : term B) (f : B -> C) n l,
    formula_term_wf n l (rename_binders_term f t) <-> formula_term_wf n l t.
Proof.
  unfold rename_binders_term, formula_term_wf.
  intros B C t; induction t; simpl; intros; try tauto.
  now rewrite IHt1, IHt2.
Qed.

(** Подстановка окружения в терм с сохранением остальных листьев. *)
Definition subst_binders_term {B C} (env : B -> term C) (t : term B) : term C :=
  term_fold (fun x => LVar x) (fun x => EVar x)
    env (fun c => Cst c) (fun a b => Con a b) t.
Arguments subst_binders_term {B C} env !t /.

(** ** Открытие термов

    Заменяемые листья [BVar b] с [pm b = None] превращаются во вставленный
    runtime-терм [lift_runtime t]; остальные связанные имена переименовываются
    по [pm], свободные переменные и конструкторы сохраняются. *)
Definition rename_open_term {B C} (pm : B -> option C) (w : runtime_term)
    (t : term B) : term C :=
  subst_binders_term (fun b =>
    match pm b with
    | None => lift_runtime w
    | Some c => BVar c
    end) t.
Arguments rename_open_term {B C} pm w !t /.

(** Открытый терм корректен, если корректен вставляемый runtime-терм:
    заменяемый лист обрабатывается предыдущей леммой, а сохранённые
    связанные имена корректны тривиально. *)
Lemma rename_open_term_wf : forall B C (pm : B -> option C)
    (t : runtime_term) n level,
  runtime_term_wf n level t ->
  forall u : term B,
    formula_term_wf n level u ->
    formula_term_wf n level (rename_open_term pm t u).
Proof.
  unfold formula_term_wf, rename_open_term, subst_binders_term.
  intros B C pm t n level RW u; induction u as [x|x|b|c|a IHa b' IHb];
    simpl in *; intros W; auto.
  - destruct (pm b) as [c|].
    + exact I.
    + apply (proj2 (formula_term_wf_lift_runtime C n level t)); exact RW.
  - destruct W as [Wa Wb]; split; auto.
Qed.

(** Открытие не меняет термов без связанных имён: вставленный runtime-терм
    не содержит связанных листьев, поэтому его повторный проход любым
    частичным отображением тождественен. Индукция по строению терма. *)
Lemma rename_open_term_lift_runtime : forall B C (pm : B -> option C)
    (t : runtime_term) (u : runtime_term),
  rename_open_term pm t (@lift_runtime B u) = lift_runtime u.
Proof.
  unfold rename_open_term, subst_binders_term.
  intros B C pm t u; induction u as [x|x|x|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Поточечно равные отображения открывают терм одинаково: индукция
    использует равенство на каждом связанном листе. *)
Lemma rename_open_term_agree : forall B C (pm1 pm2 : B -> option C)
    (t : runtime_term) (u : term B),
  (forall b, pm1 b = pm2 b) ->
  rename_open_term pm1 t u = rename_open_term pm2 t u.
Proof.
  unfold rename_open_term, subst_binders_term.
  intros B C pm1 pm2 t u A; induction u as [x|x|b|c|a IHa b IHb]; simpl;
    auto.
  - rewrite (A b). reflexivity.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** Два открытия терма с одним вставляемым термом сводятся к композиции
    частичных отображений; вставленный терм не меняется вторым проходом. *)
Lemma rename_open_term_comp : forall B C (pm2 : B -> option C)
    D (pm1 : C -> option D) (t : runtime_term) (u : term B),
  rename_open_term pm1 t (rename_open_term pm2 t u) =
  rename_open_term
    (fun b => match pm2 b with
              | None => None
              | Some c => pm1 c
              end) t u.
Proof.
  unfold rename_open_term, subst_binders_term.
  intros B C pm2 D pm1 t u; induction u as [x|x|b|c|a IHa b IHb];
    simpl; auto.
  - destruct (pm2 b) as [c'|]; simpl; auto.
    apply rename_open_term_lift_runtime.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** Если отображение имён нигде не отдаёт [None], вставляемый по умолчанию
    терм не используется и может быть произвольным. *)
Lemma rename_open_term_default_irrel : forall B C (pm : B -> option C)
    (t1 t2 : runtime_term) (u : term B),
  (forall b, pm b <> None) ->
  rename_open_term pm t1 u = rename_open_term pm t2 u.
Proof.
  unfold rename_open_term, subst_binders_term.
  intros B C pm t1 t2 u N; induction u as [x|x|b|c|a IHa b IHb];
    simpl; auto.
  - destruct (pm b) as [c'|] eqn:E; simpl; auto.
    exfalso. apply (N b). exact E.
  - rewrite IHa, IHb. reflexivity.
Qed.

(** ** Раскрытие окружения под произвольными связующими операторами

    Отображение имён в термы поднимается под квантор: новое имя остаётся
    связанным, а прежние образы переименовываются с помощью [Some].
    Поэтому раскрытие не требует разрешимого равенства исходного типа имён
    и не захватывает внутренние связанные переменные. *)
Definition lift_term_env {B C} (env : B -> term C)
    : option B -> term (option C) :=
  fun b => match b with
           | None => BVar None
           | Some x => rename_binders_term (@Some C) (env x)
           end.

(** Корректное отображение имён сохраняет корректность при подъёме
    под квантор и под телескоп любой длины. *)
Lemma lift_term_env_wf : forall B C (env : B -> term C) n level,
  (forall b, formula_term_wf n level (env b)) ->
  forall b, formula_term_wf n level
    (lift_term_env env b).
Proof.
  intros B C env n level H [b|]; cbn [lift_term_env].
  - apply (proj2 (rename_binders_term_wf C (option C)
      (env b) (@Some C) n level)). apply H.
  - exact I.
Qed.

(** Подстановка корректных образов связанных имён сохраняет проверку терма. *)
Lemma subst_binders_term_wf : forall B C (env : B -> term C) n level t,
  (forall b, formula_term_wf n level (env b)) ->
  formula_term_wf n level t ->
  formula_term_wf n level (subst_binders_term env t).
Proof.
  unfold subst_binders_term, formula_term_wf.
  intros B C env n level t; induction t; cbn
    [Terms.term_fold];
    intros Env W; eauto.
  destruct W. split; eauto.
Qed.

(** Переименование связанных имён тождественно на вложенных
    runtime-термах: связанных листьев у них нет. Индукция по терму. *)
Lemma rename_binders_lift_runtime : forall B C (f : B -> C)
    (u : runtime_term),
  rename_binders_term f (@lift_runtime B u) = lift_runtime u.
Proof.
  unfold rename_binders_term.
  intros B C f u; induction u as [x|x|z|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct z.
  - now rewrite IHa, IHb.
Qed.

(** Подстановка логических переменных коммутирует с переименованием
    связанных переменных в терме: подставляемый runtime-терм не содержит
    связанных переменных. *)
Lemma solution_rename_binders_term : forall B C (f : B -> C)
    (sig : variable -> runtime_term) (t : term B),
  solution_term sig (rename_binders_term f t) =
  rename_binders_term f (solution_term sig t).
Proof.
  unfold rename_binders_term.
  intros B C f sig t; induction t as [x|x|b|c|a IHa b0 IHb]; simpl.
  - symmetry. apply rename_binders_lift_runtime.
  - reflexivity.
  - reflexivity.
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
Lemma apply_bound_env_open_term : forall B C
    (pm : B -> option C) (v : runtime_term) (env : environment C)
    (u : term B),
  apply_bound_env env (rename_open_term pm v u) =
  apply_bound_env (env_of_pmap pm v env) u.
Proof.
  unfold rename_open_term, subst_binders_term.
  intros B C pm v env u; induction u as [x|x|b|c|a IHa b0 IHb]; simpl.
  - reflexivity.
  - reflexivity.
  - cbv [env_of_pmap]. destruct (pm b) as [c'|].
    + reflexivity.
    + apply apply_bound_env_lift_runtime.
  - reflexivity.
  - now rewrite IHa, IHb.
Qed.

(** Открытие терма коммутирует с согласованными переименованиями имён.
    Согласование задано поточечно и не требует равенства функций. Индукция
    по терму разбирает образ связанной переменной и составной терм. *)
Lemma open_renamed_binders_term :
  forall (B C D E : Type) (f : B -> C) (k : D -> E)
    (g : C -> option E) (h : B -> option D) w (t : term B),
    (forall b, g (f b) = option_map k (h b)) ->
    rename_open_term g w (rename_binders_term f t) =
    rename_binders_term k (rename_open_term h w t).
Proof.
  unfold rename_open_term, subst_binders_term, rename_binders_term.
  intros B C D E f k g h w t A.
  induction t as [x|x|b|c|t IHt u IHu]; simpl; try reflexivity.
  - rewrite A. destruct (h b); simpl; [reflexivity|].
    symmetry. apply rename_binders_lift_runtime.
  - now rewrite IHt, IHu.
Qed.
