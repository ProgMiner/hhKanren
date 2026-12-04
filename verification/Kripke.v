From Stdlib Require Import List Lia.
Import ListNotations.
Require Import Terms TermBinders.

(** * Модели Крипке и значения термов

    Первопорядковая модель имеет общий носитель, из которого каждый мир
    выделяет непустую область. Области растут при переходе в будущее.
    Интерпретации констант и пары не зависят от мира, а истинность унарного
    предиката сохраняется в будущем. В отличие от синтаксического
    конструктора [Con], интерпретация пары не обязана быть инъективной. *)
Record kripke_model : Type := {
  (** Миры с рефлексивным и транзитивным отношением будущего. *)
  world : Type;
  future : world -> world -> Prop;
  future_refl : forall w, future w w;
  future_trans : forall u v w, future u v -> future v w -> future u w;
  (** Носитель и непустые, растущие к будущему области миров. *)
  individual : Type;
  domain : world -> individual -> Prop;
  domain_nonempty : forall w, exists x, domain w x;
  domain_future : forall w v x, future w v -> domain w x -> domain v x;
  (** Жёсткие константы и пары сохраняют принадлежность областям. *)
  constant : nat -> individual;
  pair : individual -> individual -> individual;
  constant_in_domain : forall w c, domain w (constant c);
  pair_in_domain : forall w x y,
      domain w x -> domain w y -> domain w (pair x y);
  (** Унарные предикаты сохраняют истинность в будущих мирах. *)
  predicate : nat -> individual -> world -> Prop;
  predicate_future : forall p x w v,
      future w v -> predicate p x w -> predicate p x v
}.

(** ** Оценки и интерпретация термов *)

Section Semantics.
  Context (M : kripke_model).

  (** Семантическая оценка отображает имена в элементы носителя [M], а не
      в термы. У каждого пространства имён своя компонента оценки.
      При входе под квантор расширяется лишь компонента связанных имён. *)
  Record valuation (B : Type) : Type := {
    logical_value : variable -> individual M;
    eigen_value : variable -> individual M;
    bound_value : B -> individual M
  }.

  Arguments logical_value {B} _ _.
  Arguments eigen_value {B} _ _.
  Arguments bound_value {B} _ _.

  (** Добавляем значение новой связанной переменной [None], оставляя прежние
      значения под [Some] и свободные переменные без изменения. *)
  Definition extend {B} (x : individual M) (rho : valuation B)
      : valuation (option B) :=
    {| logical_value := logical_value rho;
       eigen_value := eigen_value rho;
       bound_value := fun n =>
         match n with None => x | Some k => bound_value rho k end |}.

  (** Оценка может принимать значения в общем носителе. Когда нужны значения
      именно из области мира [w], это требование записывается отдельно для
      всех трёх видов переменных. *)
  Definition valuation_in {B} (w : world M) (rho : valuation B) : Prop :=
    (forall x, domain M w (logical_value rho x)) /\
    (forall x, domain M w (eigen_value rho x)) /\
    (forall n, domain M w (bound_value rho n)).

  (** Интерпретация терма по оценке: переменные ищутся в ней, константы
      и пары интерпретируются операциями модели. *)
  Fixpoint eval {B} (rho : valuation B) (t : term B) : individual M :=
    match t with
    | LVar x => logical_value rho x
    | EVar x => eigen_value rho x
    | BVar n => bound_value rho n
    | Cst c => constant M c
    | Con t u => pair M (eval rho t) (eval rho u)
    end.

  (** Для runtime-терма связанных имён нет: сохраняем свободные значения,
      а невозможное связанное имя устраняем пустым разбором. *)
  Definition runtime_valuation {B} (rho : valuation B) : valuation Empty_set :=
    {| logical_value := logical_value rho;
       eigen_value := eigen_value rho;
       bound_value := fun x : Empty_set => match x with end |}.

  (** Значение runtime-терма задаётся общим вычислителем [eval] в оценке без
      связанных имён; отдельный рекурсивный обход не требуется. *)
  Definition eval_runtime {B} (rho : valuation B) (t : runtime_term)
      : individual M := eval (runtime_valuation rho) t.
End Semantics.

Arguments logical_value M {B} _ _.
Arguments eigen_value M {B} _ _.
Arguments bound_value M {B} _ _.

(** Согласованность оценок только на свободных логических и eigen-переменных,
    действительно встречающихся в терме. Типы связанных имён терма и оценок
    могут различаться: значения связанных переменных здесь не сравниваются. *)
Fixpoint term_free_agrees (M : kripke_model) {B C} (rho sigma : valuation M C)
    (t : term B) : Prop :=
  match t with
  | LVar x => logical_value M rho x = logical_value M sigma x
  | EVar x => eigen_value M rho x = eigen_value M sigma x
  | BVar _ | Cst _ => True
  | Con a b => term_free_agrees M rho sigma a /\
               term_free_agrees M rho sigma b
  end.

(** ** Согласие и допустимость оценок *)

Section Properties.
  Context (M : kripke_model).

  (** Согласованные на свободных переменных терма и на всех связанных именах
      оценки дают одно значение терма. Доказательство — индукция по терму. *)
  Lemma eval_free_agrees : forall B (t : term B) (rho sigma : valuation M B),
      term_free_agrees M rho sigma t ->
      (forall n, bound_value M rho n = bound_value M sigma n) ->
      eval M rho t = eval M sigma t.
  Proof.
    intros B t; induction t; intros rho sigma A V; simpl in *; try solve [auto].
    destruct A; now rewrite (IHt1 rho sigma), (IHt2 rho sigma).
  Qed.

  (** В отличие от [eval_free_agrees], требующего согласия на всех связанных
      именах, здесь достаточно равенства значений [bound_value] для имён из
      списка [term_binder_support t], то есть лишь для имён, встречающихся в терме.
      На свободных переменных по-прежнему требуется [term_free_agrees].
      Индукция разбивает список имён пары на списки имён её составляющих. *)
  Lemma eval_binder_support_agrees : forall B (t : term B)
      (rho sigma : valuation M B),
      term_free_agrees M rho sigma t ->
      (forall b, In b (term_binder_support t) ->
        bound_value M rho b = bound_value M sigma b) ->
      eval M rho t = eval M sigma t.
  Proof.
    intros B t; induction t; simpl; intros rho sigma A V; try assumption;
      try reflexivity.
    - apply V; simpl; auto.
    - destruct A as [A A']. rewrite (IHt1 rho sigma A), (IHt2 rho sigma A');
        auto; intros; apply V, in_or_app; auto.
  Qed.

  (** Одинаковое расширение оценок сохраняет их согласованность на свободных
      переменных терма: расширение меняет только связанные имена. Индукция. *)
  Lemma term_free_agrees_extend :
    forall B C (t : term B) (rho sigma : valuation M C) x,
      term_free_agrees M rho sigma t ->
      term_free_agrees M (extend M x rho) (extend M x sigma) t.
  Proof.
    intros B C t; induction t; simpl; intros; try assumption; try exact I.
    destruct H; split; auto.
  Qed.

  (** Оценка, допустимая в мире, допустима и в будущем: каждое её значение
      переносится по монотонности областей. *)
  Lemma valuation_in_future : forall B w v (rho : valuation M B),
      future M w v -> valuation_in M w rho -> valuation_in M v rho.
  Proof.
    intros B w v rho R [L [E V]]; repeat split; intros;
      eapply domain_future; eauto.
  Qed.

  (** Расширение допустимой оценки элементом области остаётся допустимым;
      новая связанная переменная и старые имена рассматриваются отдельно. *)
  Lemma valuation_in_extend : forall B w (rho : valuation M B) x,
      valuation_in M w rho -> domain M w x ->
      valuation_in M w (extend M x rho).
  Proof.
    intros B w rho x [L [E V]] X; repeat split; simpl; auto.
    intros [n|]; simpl; auto.
  Qed.

  (** Значение терма при допустимой оценке принадлежит области мира:
      индукция использует замкнутость области относительно констант и пар. *)
  Lemma eval_in_domain : forall B w (rho : valuation M B) t,
      valuation_in M w rho -> domain M w (eval M rho t).
  Proof.
    intros B w rho t [L [E V]]; induction t; simpl; auto using
      constant_in_domain, pair_in_domain.
  Qed.

  (** Значение runtime-терма зависит только от свободных компонентов оценок,
      даже если типы их связанных имён различаются. Применяем результат о
      совпадении оценок: условие на связанные имена выполняется пустым разбором. *)
  Lemma eval_runtime_logical_agrees : forall B C (rho : valuation M B)
      (sigma : valuation M C) t,
      (forall x, logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      eval_runtime M rho t = eval_runtime M sigma t.
  Proof.
    intros B C rho sigma t L E; unfold eval_runtime.
    apply eval_free_agrees; [|intros []].
    induction t; simpl; auto.
  Qed.

  (** Вычисления согласуются, если оценки согласованы на вхождениях терма. *)
  Lemma eval_runtime_occurs_agree : forall B C (rho : valuation M B)
      (sigma : valuation M C) t,
      (forall x, occurs x t -> logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      eval_runtime M rho t = eval_runtime M sigma t.
  Proof.
    intros B C rho sigma t; induction t as [x|x|z|c|a IHa b IHb];
      intros L E; simpl.
    - apply L; constructor.
    - apply E.
    - destruct z.
    - reflexivity.
    - unfold eval_runtime; simpl. f_equal.
      + apply IHa; [intros y O; apply L|exact E]; now apply Occurs_left.
      + apply IHb; [intros y O; apply L|exact E]; now apply Occurs_right.
  Qed.

  (** Значение runtime-терма не меняется, если его идентификаторы ограничены
      и оценки согласованы на логических и всех eigen-именах. *)
  Lemma bounded_runtime_eval : forall (t : runtime_term)
      (rho sigma : valuation M Empty_set) n,
      ids_below n t ->
      (forall x, fst x < n ->
        logical_value M rho x = logical_value M sigma x) ->
      (forall x, eigen_value M rho x = eigen_value M sigma x) ->
      eval_runtime M rho t = eval_runtime M sigma t.
  Proof.
    intros t; induction t as [x|x|b|c|a IHa b IHb];
      intros rho sigma n I L E; simpl in *.
    - apply L, I; simpl; auto.
    - apply E.
    - destruct b.
    - reflexivity.
    - apply ids_below_pair in I as [A B].
      change (pair M (eval_runtime M rho a) (eval_runtime M rho b) =
        pair M (eval_runtime M sigma a) (eval_runtime M sigma b)).
      now rewrite (IHa rho sigma n A L E), (IHb rho sigma n B L E).
  Qed.

  (** Оценка поднятого runtime-терма не зависит от связанных имён. *)
  Lemma eval_lift_runtime : forall B (v : valuation M B) t,
      eval M v (lift_runtime t) = eval_runtime M v t.
  Proof.
    intros B v t; induction t as [x|x|x|c|a IHa b IHb]; simpl;
      try reflexivity.
    - destruct x.
    - now rewrite IHa, IHb.
  Qed.

  (** Расширение связанных имён не меняет свободные компоненты оценки и,
      следовательно, значение runtime-терма. *)
  Lemma eval_runtime_extend : forall B (rho : valuation M B) x t,
      eval_runtime M (extend M x rho) t = eval_runtime M rho t.
  Proof.
    intros; apply eval_runtime_logical_agrees; reflexivity.
  Qed.

  (** Оценка окружения сохраняет свободные компоненты исходной оценки. *)
  Definition environment_valuation {B} (rho : valuation M Empty_set)
      (env : environment B) : valuation M B :=
    {| logical_value := logical_value M rho;
       eigen_value := eigen_value M rho;
       bound_value := fun x => eval_runtime M rho (env x) |}.

  (** Окружение согласовано с оценкой, когда образ каждого связанного имени
      обозначает именно значение этого имени в оценке. *)
  Definition environment_agrees {B} (rho : valuation M B)
      (env : environment B) : Prop :=
    forall n, bound_value M rho n = eval_runtime M rho (env n).

  (** Вычисленная оценка согласована с окружением. *)
  Lemma environment_valuation_agrees : forall B rho (env : environment B),
      environment_agrees (environment_valuation rho env) env.
  Proof.
    intros B rho env x; simpl; symmetry.
    apply eval_runtime_logical_agrees; reflexivity.
  Qed.

  (** Согласованность окружения и оценки сохраняется при добавлении терма и
      его значения. Для старых имён значение runtime-терма не меняется. *)
  Lemma environment_agrees_cons : forall B (rho : valuation M B) env t,
      environment_agrees rho env ->
      environment_agrees (extend M (eval_runtime M rho t) rho)
        (fun n => match n with None => t | Some k => env k end).
  Proof.
    intros B rho env t H [n|]; simpl; rewrite eval_runtime_extend; auto.
  Qed.

  (** При согласованном окружении инстанцирование сохраняет значение терма.
      Индукция использует согласованность в случае связанной переменной. *)
  Lemma instantiate_semantics : forall B (t : term B) env rho,
      environment_agrees rho env ->
      eval M rho t = eval_runtime M rho (apply_bound_env env t).
  Proof.
    intros B t; induction t; intros env rho A; simpl; auto.
    now rewrite (IHt1 env rho A), (IHt2 env rho A).
  Qed.

  (** При допустимой оценке значение runtime-терма принадлежит области:
      соответствующая оценка без связанных имён также допустима. *)
  Lemma eval_runtime_in_domain : forall B w (rho : valuation M B) t,
      valuation_in M w rho -> domain M w (eval_runtime M rho t).
  Proof.
    intros B w rho t [L [E V]]; unfold eval_runtime.
    apply eval_in_domain; repeat split; simpl; auto; intros [].
  Qed.

  (** Подстановка переинтерпретирует логические переменные значениями своих
      образов, не меняя интерпретации eigen-переменных и связанных переменных. *)
  Definition substituted_valuation {B} (rho : valuation M B)
      (sigma : variable -> runtime_term) : valuation M B :=
    {| logical_value := fun x => eval_runtime M rho (sigma x);
       eigen_value := eigen_value M rho;
       bound_value := bound_value M rho |}.

  (** Вычисление экземпляра совпадает с вычислением исходного терма при
      подставленной оценке. Индукция по runtime-терму в случае логической
      переменной раскрывает определение новой оценки, а для пары применяет
      предположения к обеим компонентам. Это связывает синтаксическую
      подстановку из [Terms] с семантикой модели. *)
  Lemma eval_runtime_instance : forall B (rho : valuation M B) sigma t,
      eval_runtime M rho (subst_logical sigma t) =
      eval_runtime M (substituted_valuation rho sigma) t.
  Proof.
    intros B rho sigma t; induction t as [x|x|x|c|a IH b IH'];
      simpl; try reflexivity.
    - destruct x.
    - change (pair M (eval_runtime M rho (subst_logical sigma a))
        (eval_runtime M rho (subst_logical sigma b)) =
        pair M (eval_runtime M (substituted_valuation rho sigma) a)
          (eval_runtime M (substituted_valuation rho sigma) b)).
      now rewrite IH, IH'.
  Qed.

  (** Синтаксическая подстановка в допустимую оценку сохраняет допустимость:
      значения её runtime-термов принадлежат области мира, а значения
      eigen-переменных и связанных имён остаются прежними. *)
  Lemma substituted_valuation_admissible : forall B w
      (rho : valuation M B) sigma,
    valuation_in M w rho ->
    valuation_in M w (substituted_valuation rho sigma).
  Proof.
    intros B w rho sigma [L [E D]]; split; [|split]; simpl.
    - intro x. exact (eval_runtime_in_domain B w rho (sigma x)
        (conj L (conj E D))).
    - exact E.
    - exact D.
  Qed.

  (** Значение подставленного терма равно значению исходного терма при
      оценке, изменённой подстановкой. *)
  Lemma solution_term_eval : forall B (t : term B)
      (sigma : variable -> runtime_term) (rho : valuation M B),
    eval M rho (solution_term sigma t) =
    eval M (substituted_valuation rho sigma) t.
  Proof.
    intros B t; induction t as [x|x|b|c|a IHa b IHb];
      intros sigma rho; cbn [solution_term eval substituted_valuation].
    - apply eval_lift_runtime.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - rewrite IHa, IHb. reflexivity.
  Qed.

  (** Расширение оценки новым связанным значением коммутирует с
      [substituted_valuation] (подстановка не меняет связанных имён). *)
  Lemma substituted_valuation_extend : forall B (rho : valuation M B)
      (sigma : variable -> runtime_term) x,
    substituted_valuation (extend M x rho) sigma =
    extend M x (substituted_valuation rho sigma).
  Proof. reflexivity. Qed.


End Properties.

(** ** Изменение значения eigen-имени *)

Section EigenUpdates.
  Context (M : kripke_model).

  (** Обновление меняет только значение указанной eigen-переменной. *)
  Definition update_eigen {B} (rho : valuation M B) z a : valuation M B :=
    {| logical_value := logical_value M rho;
       eigen_value := fun x => if variable_eq_dec x z then a
                               else eigen_value M rho x;
       bound_value := bound_value M rho |}.

  (** Обновлённая eigen-переменная получает выбранное значение. *)
  Lemma update_eigen_at : forall B (rho : valuation M B) z a,
      eigen_value M (update_eigen rho z a) z = a.
  Proof.
    intros; simpl; destruct (variable_eq_dec z z); congruence.
  Qed.

  (** В будущем мире обновлённая оценка допустима, если новое значение
      принадлежит его домену. *)
  Lemma update_eigen_admissible : forall B w v (rho : valuation M B) z a,
      future M w v -> valuation_in M w rho -> domain M v a ->
      valuation_in M v (update_eigen rho z a).
  Proof.
    intros B w v rho z a F V D.
    destruct (valuation_in_future M B w v rho F V) as [L [E T]].
    repeat split; simpl; auto.
    intro x; destruct (variable_eq_dec x z); auto.
  Qed.

  (** Обновление eigen-переменной уровня выше k не меняет значение терма,
      ограниченного уровнем k. *)
  Lemma scoped_eigen_update : forall B (rho : valuation M B) t k z a,
      scoped_term k t -> k < snd z ->
      eval_runtime M (update_eigen rho z a) t = eval_runtime M rho t.
  Proof.
    intros B rho t; induction t as [x|x|x|c|p IH q IH'];
      intros k z a S K; simpl in *; try reflexivity.
    - change ((if variable_eq_dec x z then a else eigen_value M rho x) =
        eigen_value M rho x).
      destruct (variable_eq_dec x z); [subst; simpl in S; lia|reflexivity].
    - destruct S.
      change (pair M (eval_runtime M (update_eigen rho z a) p)
        (eval_runtime M (update_eigen rho z a) q) =
        pair M (eval_runtime M rho p) (eval_runtime M rho q)).
      now rewrite (IH k z a), (IH' k z a).
  Qed.
End EigenUpdates.

(** ** Изменение значений логических имён *)

Section LogicalReassignment.
  Context (M : kripke_model).

  (** ** Переоценки логических имён

      [reassign_logical] заменяет значение одного логического имени;
      [reassign_many] — значения всех имён списка (поэлементно, через
      разрешимое вхождение). Связанные и eigen-компоненты не трогаются. *)

  Definition reassign_logical {B} (rho : valuation M B) (x : variable)
      (a : individual M) : valuation M B :=
    {| logical_value := fun y =>
         if variable_eq_dec y x then a else logical_value M rho y;
       eigen_value := eigen_value M rho;
       bound_value := bound_value M rho |}.

  Fixpoint reassign_many {B} (rho : valuation M B)
      (assign : variable -> individual M) (qs : list variable)
      : valuation M B :=
    match qs with
    | [] => rho
    | x :: qs' =>
        reassign_logical (reassign_many rho assign qs') x (assign x)
    end.

  (** Замена логических значений не меняет значения eigen-переменных. *)
  Lemma reassign_many_eigen : forall B (rho : valuation M B)
      (assign : variable -> individual M) (qs : list variable) y,
    eigen_value M (reassign_many rho assign qs) y = eigen_value M rho y.
  Proof.
    intros B rho assign qs; induction qs as [|q qs IH]; intro y.
    - reflexivity.
    - simpl. exact (IH y).
  Qed.

  (** Замена не меняет значения связанных имён. *)
  Lemma reassign_many_bound : forall B (rho : valuation M B)
      (assign : variable -> individual M) (qs : list variable) b,
    bound_value M (reassign_many rho assign qs) b = bound_value M rho b.
  Proof.
    intros B rho assign qs; induction qs as [|q qs IH]; intro b.
    - reflexivity.
    - simpl. exact (IH b).
  Qed.

  (** Одиночная замена вне интересующего имени не влияет на список замен. *)
  Lemma reassign_many_base_reassign : forall B (x : variable) a
      (qs : list variable) (rho : valuation M B)
      (assign : variable -> individual M),
    (forall y, y <> x ->
       logical_value M rho y = logical_value M (reassign_logical rho x a) y) ->
    forall y, y <> x ->
      logical_value M (reassign_many rho assign qs) y =
      logical_value M (reassign_many (reassign_logical rho x a) assign qs) y.
  Proof.
    intros B x a qs. induction qs as [|q qs IH]; intros rho assign Ag y Ny.
    - exact (Ag y Ny).
    - simpl. destruct (variable_eq_dec y q) as [E|E].
      + subst y. reflexivity.
      + exact (IH rho assign Ag y Ny).
  Qed.

  (** Замена имени вне списка коммутирует со свёрткой списка замен. *)
  Lemma reassign_many_commute : forall B (x : variable) (qs : list variable)
      (rho : valuation M B) (assign : variable -> individual M) a,
    ~ In x qs ->
    forall y,
      logical_value M (reassign_many (reassign_logical rho x a) assign qs) y =
      logical_value M (reassign_many rho
        (fun y0 => if variable_eq_dec y0 x then a else assign y0) (x :: qs)) y.
  Proof.
    intros B x qs. induction qs as [|q qs IH]; intros rho assign a Nd y.
    - simpl. destruct (variable_eq_dec y x) as [E|E].
      + subst y. destruct (variable_eq_dec x x) as [E2|NE2].
        * reflexivity.
        * exfalso. exact (NE2 eq_refl).
      + reflexivity.
    - simpl.
      assert (Nd' : x <> q /\ ~ In x qs) by
        (split; intro C; apply Nd; [left; exact (eq_sym C) | right; exact C]).
      destruct Nd' as [NdQ Nd0].
      destruct (variable_eq_dec y q) as [Eq|NEq].
      + subst y. destruct (variable_eq_dec q x) as [Ex|NEx].
        * subst q. exfalso. exact (NdQ eq_refl).
        * destruct (variable_eq_dec q q) as [Eqq|NEqq].
          -- reflexivity.
          -- exfalso. exact (NEqq eq_refl).
      + destruct (variable_eq_dec y x) as [Ex|NEx0].
        * subst y. pose proof (IH rho assign a Nd0 x) as IHx. cbn in IHx.
          destruct (variable_eq_dec x x) as [Exx|NExx].
          -- exact IHx.
          -- exfalso. exact (NExx eq_refl).
        * pose proof (IH rho assign a Nd0 y) as IHy. cbn in IHy.
          destruct (variable_eq_dec y x) as [Ex|NEx].
          -- exfalso. exact (NEx0 Ex).
          -- exact IHy.
  Qed.

End LogicalReassignment.

(** ** Согласованность оценок при переименовании и открытии термов *)

(** Согласованность оценок для переименования связанных имён: свободные
    компоненты совпадают, а значения связанных имён согласованы через [f]. *)
Definition binder_renaming_agrees (M : kripke_model) {B C} (f : B -> C)
    (rho : valuation M B) (sigma : valuation M C) : Prop :=
  (forall x, logical_value M sigma x = logical_value M rho x) /\
  (forall x, eigen_value M sigma x = eigen_value M rho x) /\
  (forall b, bound_value M sigma (f b) = bound_value M rho b).

(** Добавление одного значения новой связанной переменной сохраняет
    согласованность: прежние имена проходят под [Some], новое имя
    получает общее значение [x] с обеих сторон. *)
Lemma guard_rename_agree_extend : forall (M : kripke_model) B C (f : B -> C)
    (x : individual M) (rho : valuation M B) (sigma : valuation M C),
    binder_renaming_agrees M f rho sigma ->
    binder_renaming_agrees M (option_map f) (extend M x rho) (extend M x sigma).
Proof.
  intros M B C f x rho sigma [L [E B']]; split; [|split].
  - intros x0; simpl; exact (L x0).
  - intros x0; simpl; exact (E x0).
  - intros [b|]; simpl; [exact (B' b)|reflexivity].
Qed.

(** Оценка [extend x rho] согласована с [rho] для поднятия [Some]: новое
    связанное имя получает значение [x], а значения прежних имён совпадают
    по определению расширения оценки. *)
Lemma binder_renaming_agrees_some : forall (M : kripke_model) B
    (x : individual M) (rho : valuation M B),
    binder_renaming_agrees M (@Some B) rho (extend M x rho).
Proof.
  intros M B x rho; split; [|split]; intros; reflexivity.
Qed.

(** При согласованных оценках переименование связанных имён не меняет
    значения терма: на связанных листьях значения совпадают по определению
    согласованности, свободные переменные совпадают по условию. *)
Lemma rename_binders_term_eval : forall (M : kripke_model) B C (f : B -> C)
    (t : term B) (rho : valuation M B) (sigma : valuation M C),
    binder_renaming_agrees M f rho sigma ->
    eval M sigma (rename_binders_term f t) = eval M rho t.
Proof.
  unfold rename_binders_term.
  intros M B C f t rho sigma [L [E B']]; induction t; simpl; auto.
  now rewrite IHt1, IHt2.
Qed.

Section TermOpening.
  Context (M : kripke_model).

  (** Согласованность оценок для открытия: свободные переменные совпадают,
      сохраняемое связанное имя [pm b = Some c] обозначает в исходной оценке
      то же значение, что [c] в целевой, а заменяемое имя [pm b = None]
      обозначает в исходной оценке значение вставленного терма в целевой. *)
  Definition open_agree {B C} (pm : B -> option C) (t : runtime_term)
      (rho : valuation M B) (sigma : valuation M C) : Prop :=
    (forall x, logical_value M sigma x = logical_value M rho x) /\
    (forall x, eigen_value M sigma x = eigen_value M rho x) /\
    (forall b, match pm b with
               | None => bound_value M rho b = eval_runtime M sigma t
               | Some c => bound_value M rho b = bound_value M sigma c
               end).

  (** Добавление одного значения новой связанной переменной сохраняет
      согласованность: новое имя получает общее значение с обеих сторон,
      прежние имена проходят через поднятое отображение, а значение
      вставленного терма не меняется при расширении оценки. *)
  Lemma open_agree_lift {B C} {pm : B -> option C} {t : runtime_term}
      {rho : valuation M B} {sigma : valuation M C}
      (H : open_agree pm t rho sigma) (x : individual M) :
    open_agree (lift_pmap pm) t (extend M x rho) (extend M x sigma).
  Proof.
    destruct H as [L [E B']]; split; [|split].
    - intros x0; simpl; exact (L x0).
    - intros x0; simpl; exact (E x0).
    - intros [b|]; simpl.
      + pose proof (B' b) as Hb. destruct (pm b) as [c|];
          simpl in Hb |- *; rewrite ?eval_runtime_extend; auto.
      + reflexivity.
  Qed.

  (** При согласованных оценках открытие терма сохраняет его значение:
      заменяемый лист обозначает значение вставленного терма по условию
      согласованности, сохранённые имена совпадают по построению. *)
  Lemma rename_open_term_eval {B C} {pm : B -> option C} {t : runtime_term}
      {u : term B} {rho : valuation M B} {sigma : valuation M C}
      (H : open_agree pm t rho sigma) :
    eval M sigma (rename_open_term pm t u) = eval M rho u.
  Proof.
    unfold rename_open_term, subst_binders_term.
    destruct H as [L [E B']]; induction u as [x|x|b|c|a IHa b' IHb];
      simpl.
    - exact (L x).
    - exact (E x).
    - pose proof (B' b) as Hb. destruct (pm b) as [c|]; simpl in Hb |- *.
      + exact (eq_sym Hb).
      + rewrite (eval_lift_runtime M). exact (eq_sym Hb).
    - reflexivity.
    - now rewrite IHa, IHb.
  Qed.

  (** Согласованность для единичного открытия: исходная оценка расширяется
      значением вставленного терма, вычисленным в целевой оценке; новое
      связанное имя обозначает это значение, прежние имена сохраняются.
      Условия проверяются разбором имени на внешний слой и глубинное. *)
  Lemma open_agree_outer {B} {t : runtime_term} {rho : valuation M B} :
    open_agree (fun x : option B => x) t
      (extend M (eval_runtime M rho t) rho) rho.
  Proof.
    split; [|split]; intros; try reflexivity.
    destruct b as [b|]; reflexivity.
  Qed.

End TermOpening.
