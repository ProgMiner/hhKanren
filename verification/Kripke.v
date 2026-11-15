From Stdlib Require Import List.
Require Import Terms.

(** * Модели Крипке и значения термов

    Для семантики формул нам понадобится первопорядковая модель с растущими
    областями: все элементы живут в общем носителе, а [domain w] выбирает
    доступные в мире элементы.
    Константы и пары жёсткие, унарные предикаты устойчивы при переходе
    в будущее. Пары не обязаны образовывать свободную алгебру. *)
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

Section Semantics.
  Context (M : kripke_model).

  (** Синтаксически разные пространства имён оцениваются независимо.
      При входе под квантор тип связанных имён расширится одним новым именем;
      значения свободных переменных при этом останутся на месте. *)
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

  (** Расширение связанных имён не меняет свободные компоненты оценки и,
      следовательно, значение runtime-терма. *)
  Lemma eval_runtime_extend : forall B (rho : valuation M B) x t,
      eval_runtime M (extend M x rho) t = eval_runtime M rho t.
  Proof.
    intros; apply eval_runtime_logical_agrees; reflexivity.
  Qed.

  (** Окружение согласовано с оценкой, когда образ каждого связанного имени
      обозначает именно значение этого имени в оценке. *)
  Definition environment_agrees {B} (rho : valuation M B)
      (env : environment B) : Prop :=
    forall n, bound_value M rho n = eval_runtime M rho (env n).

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
      eval M rho t = eval_runtime M rho (instantiate env t).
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
      eval_runtime M rho (instance sigma t) =
      eval_runtime M (substituted_valuation rho sigma) t.
  Proof.
    intros B rho sigma t; induction t as [x|x|x|c|a IH b IH'];
      simpl; try reflexivity.
    - destruct x.
    - change (pair M (eval_runtime M rho (instance sigma a))
        (eval_runtime M rho (instance sigma b)) =
        pair M (eval_runtime M (substituted_valuation rho sigma) a)
          (eval_runtime M (substituted_valuation rho sigma) b)).
      now rewrite IH, IH'.
  Qed.

End Properties.
