From Stdlib Require Import List Bool Arith.
Import ListNotations.

(** * Синтаксис декларативной системы Хиндли — Милнера

    Ответы уже сопоставлены с общезначимостью экземпляра [typeof].
    Чтобы выяснить, когда этот экземпляр действительно выражает
    типизацию Хиндли — Милнера, зададим синтаксис и правила независимо
    от термов FOHH и от поиска.

    Имена типовых переменных натуральные. Схема хранит монотип и конечный
    список связываемых имён без повторений. При инстанцировании
    вхождения остальных имён остаются неизменными. *)

(** Монотипы, включая переменные и бинарные типовые конструкторы. *)
Inductive hm_type : Type :=
| TVar : nat -> hm_type
| TInt : hm_type
| TBool : hm_type
| TArrow : hm_type -> hm_type -> hm_type
| TPair : hm_type -> hm_type -> hm_type.

(** Выражения в точности соответствуют конструкторам программы HM;
    индексы переменных отсчитываются от ближайшего связывания. *)
Inductive hm_expr : Type :=
| EVar : nat -> hm_expr
| EInt : hm_expr
| EBool : hm_expr
| ELam : hm_expr -> hm_expr
| EApp : hm_expr -> hm_expr -> hm_expr
| EPair : hm_expr -> hm_expr -> hm_expr
| ELet : hm_expr -> hm_expr -> hm_expr.

(** Все свободные индексы выражения находятся в конечном префиксе;
    у лямбды и тела [let] глубина увеличивается на единицу. *)
Fixpoint hm_decl_expr_scoped (depth : nat) (e : hm_expr) : Prop :=
  match e with
  | EVar x => x < depth
  | EInt | EBool => True
  | ELam body => hm_decl_expr_scoped (S depth) body
  | EApp f a | EPair f a =>
      hm_decl_expr_scoped depth f /\ hm_decl_expr_scoped depth a
  | ELet rhs body =>
      hm_decl_expr_scoped depth rhs /\ hm_decl_expr_scoped (S depth) body
  end.

(** Список вхождений свободных переменных монотипа. *)
Fixpoint type_fv (t : hm_type) : list nat :=
  match t with
  | TVar x => [x]
  | TInt | TBool => []
  | TArrow a b | TPair a b => type_fv a ++ type_fv b
  end.

(** Схема первого ранга; список связанных переменных конструктивно
    отделён от свободных и не содержит повторов. *)
Record hm_scheme : Type := {
  scheme_bound : list nat;
  scheme_body : hm_type;
  scheme_bound_nodup : NoDup scheme_bound
}.

(** Свободные переменные схемы — переменные тела вне её кванторов. *)
Definition scheme_fv (s : hm_scheme) : list nat :=
  filter (fun x => negb (existsb (Nat.eqb x) (scheme_bound s)))
    (type_fv (scheme_body s)).

(** Окружение схем индексируется индексами де Брейна. *)
Definition hm_env := list hm_scheme.

(** Список свободных переменных окружения. *)
Definition env_fv (g : hm_env) : list nat :=
  flat_map scheme_fv g.

(** Тривиальная схема не связывает ни одной переменной типа. *)
Definition mono (t : hm_type) : hm_scheme :=
  {| scheme_bound := []; scheme_body := t;
     scheme_bound_nodup := NoDup_nil _ |}.

(** Имена для обобщения: в [t], но не в [g], без повторений. *)
Definition gen_vars (g : hm_env) (t : hm_type) : list nat :=
  nodup Nat.eq_dec
    (filter (fun x => negb (existsb (Nat.eqb x) (env_fv g)))
      (type_fv t)).

(** Ровно стандартное обобщение [FV(t) \ FV(g)]. *)
Definition Gen (g : hm_env) (t : hm_type) : hm_scheme :=
  {| scheme_bound := gen_vars g t; scheme_body := t;
     scheme_bound_nodup := NoDup_nodup Nat.eq_dec _ |}.

(** Конечная одновременная подстановка; первое совпадение имеет приоритет. *)
Definition hm_subst := list (nat * hm_type).

(** Поиск образа в конечной подстановке. *)
Fixpoint subst_lookup (x : nat) (s : hm_subst) : option hm_type :=
  match s with
  | [] => None
  | (y, t) :: rest => if Nat.eqb x y then Some t else subst_lookup x rest
  end.

(** Инстанцирование заменяет только связанные имена и не выполняет
    рекурсивную замену внутри образов. Свободные имена остаются свободными;
    захвата нет, поскольку результат является монотипом без кванторов. *)
Fixpoint instantiate_type (bound : list nat) (s : hm_subst)
    (t : hm_type) : hm_type :=
  match t with
  | TVar x =>
      if existsb (Nat.eqb x) bound then
        match subst_lookup x s with Some u => u | None => TVar x end
      else TVar x
  | TInt => TInt
  | TBool => TBool
  | TArrow a b =>
      TArrow (instantiate_type bound s a) (instantiate_type bound s b)
  | TPair a b =>
      TPair (instantiate_type bound s a) (instantiate_type bound s b)
  end.

(** Результат применения подстановки к связанным переменным схемы. *)
Definition instantiate (s : hm_scheme) (theta : hm_subst) : hm_type :=
  instantiate_type (scheme_bound s) theta (scheme_body s).

(** Отношение экземпляра допускает произвольную конечную подстановку. *)
Definition instance (s : hm_scheme) (t : hm_type) : Prop :=
  exists theta, instantiate s theta = t.

(** При пустом множестве связанных имён инстанцирование тождественно. *)
Lemma instantiate_type_empty : forall t s, instantiate_type [] s t = t.
Proof.
  induction t; intros s; simpl; try reflexivity;
    rewrite IHt1, IHt2; reflexivity.
Qed.

(** Мономорфная схема имеет единственный экземпляр. *)
Lemma instance_mono : forall t u, instance (mono t) u <-> u = t.
Proof.
  intros t u; split.
  - intros [s H]. unfold instantiate, mono in H; simpl in H.
    rewrite instantiate_type_empty in H. symmetry; exact H.
  - intros ->. exists []. apply instantiate_type_empty.
Qed.

(** Кванторы обобщения в точности задают разность свободных переменных. *)
Lemma gen_vars_spec : forall g t x,
  In x (gen_vars g t) <-> In x (type_fv t) /\ ~ In x (env_fv g).
Proof.
  intros g t x. unfold gen_vars. rewrite nodup_In, filter_In.
  rewrite Bool.negb_true_iff.
  split.
  - intros [H N]. split; [exact H|]. intros I.
    assert (existsb (Nat.eqb x) (env_fv g) = true) as E.
    { apply existsb_exists. exists x. split; [exact I|apply Nat.eqb_refl]. }
    rewrite N in E. discriminate.
  - intros [H N]. split; [exact H|].
    destruct (existsb (Nat.eqb x) (env_fv g)) eqn:E; [|reflexivity].
    apply existsb_exists in E. destruct E as [y [I E]].
    apply Nat.eqb_eq in E. subst y. contradiction.
Qed.

(** Пустая подстановка сохраняет любой монотип независимо от кванторов. *)
Lemma instantiate_type_identity : forall t bound,
  instantiate_type bound [] t = t.
Proof.
  induction t; intros bound; simpl; try reflexivity.
  - destruct (existsb (Nat.eqb n) bound); reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
  - rewrite IHt1, IHt2. reflexivity.
Qed.

(** Тело любой схемы является её экземпляром. *)
Lemma instance_body : forall s, instance s (scheme_body s).
Proof.
  intros s. exists []. apply instantiate_type_identity.
Qed.

(** Свободное имя схемы не заменяется никакой подстановкой. *)
Lemma instantiate_free_var : forall bound theta x,
  ~ In x bound -> instantiate_type bound theta (TVar x) = TVar x.
Proof.
  intros bound theta x H. simpl.
  destruct (existsb (Nat.eqb x) bound) eqn:E; [|reflexivity].
  apply existsb_exists in E. destruct E as [y [I E]].
  apply Nat.eqb_eq in E. subst y. contradiction.
Qed.
