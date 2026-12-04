From Stdlib Require Import List Arith Lia.
Require Export Utils.
Import ListNotations.

(** * Термы, имена и подстановки

    Один синтаксис служит и для термов формул со связанными именами, и для
    термов после раскрытия этих имён. Для свободного имени идентификатор
    используется при выделении свежих имён, а уровень ограничивает, какие
    имена допустимы в его области видимости. Эти две числовые координаты
    выполняют разные функции. *)

(** Имя свободной переменной — пара её идентификатора и уровня. *)
Definition variable := (nat * nat)%type.

(** Блок из [count] последовательных идентификаторов начиная с [old],
    каждый на уровне [level]. Свежесть блока относительно других имён
    требует, чтобы их идентификаторы лежали строго ниже [old]. *)
Definition variable_block (old level count : nat) : list variable :=
  map (fun i => (old + i, level)) (seq 0 count).

(** Перечисление имён ниже границы и не выше уровня: сначала по ID,
    внутри каждого ID — по возрастанию уровня. *)
Definition variable_rectangle (bound level : nat) : list variable :=
  flat_map (fun i => map (fun k => (i, k)) (seq 0 (S level))) (seq 0 bound).

(** Любая пара с допустимыми ID и уровнем входит в перечисление. *)
Lemma variable_rectangle_member : forall bound level x,
    fst x < bound -> snd x <= level -> In x (variable_rectangle bound level).
Proof.
  intros bound level [i k] I K. cbn [fst snd] in I, K.
  unfold variable_rectangle.
  apply in_flat_map. exists i; split; [apply in_seq; lia|].
  apply in_map_iff. exists k; split; [reflexivity|apply in_seq; lia].
Qed.

(** Идентификаторы всех отслеживаемых имён строго ниже границы счётчика. *)
Definition variable_ids_below (vs : list variable) (n : nat) : Prop :=
  forall v, In v vs -> fst v < n.

(** [variable_ids_below] монотонен по границе. *)
Lemma variable_ids_below_mono : forall vs n m,
    n <= m -> variable_ids_below vs n -> variable_ids_below vs m.
Proof. intros vs n m L H v I; apply H in I; lia. Qed.

(** ** Синтаксис термов и списки имён *)

(** Логические переменные [LVar] допускают подстановку, а собственные
    переменные [EVar] (eigen-переменные) жёстки для неё. Имена этих двух видов
    не отождествляются даже при совпадении обеих числовых координат.
    Конструктор [BVar] использует отдельный тип [B] для имён, связанных
    окружающей формулой. Остальные конструкторы — константа и пара. *)
#[universes(template)]
Inductive term (B : Type) : Type :=
| LVar : variable -> term B
| EVar : variable -> term B
| BVar : B -> term B
| Cst : nat -> term B
| Con : term B -> term B -> term B.

Arguments LVar {B} _.
Arguments EVar {B} _.
Arguments BVar {B} _.
Arguments Cst {B} _.
Arguments Con {B} _ _.

(** В дереве терма вершина [Con] имеет два подтерма. Конструкторы
    [LVar], [EVar], [BVar] и [Cst] не имеют подтермов: это листья.
    Обход задаёт результат для каждого вида листа и объединяет результаты
    левого и правого подтермов функцией [pair] в этом порядке. *)
Fixpoint term_fold {B A : Type}
    (logical eigen : variable -> A) (binder : B -> A)
    (constant : nat -> A) (pair : A -> A -> A) (t : term B) : A :=
  match t with
  | LVar x => logical x
  | EVar x => eigen x
  | BVar x => binder x
  | Cst c => constant c
  | Con t u => pair
      (term_fold logical eigen binder constant pair t)
      (term_fold logical eigen binder constant pair u)
  end.

(** Имена из [BVar] в порядке обхода терма слева направо, с повторами. *)
Definition term_binder_support {B} (t : term B) : list B :=
  term_fold (fun _ => []) (fun _ => []) (fun b => [b]) (fun _ => [])
    (fun xs ys => xs ++ ys) t.
Arguments term_binder_support {B} !t /.

(** Конечный список встречающихся в терме логических переменных, возможно с
    повторами; eigen-переменные и связанные переменные сюда не входят. *)
Definition term_logical_support {B} (t : term B) : list variable :=
  term_fold (fun x => [x]) (fun _ => []) (fun _ => []) (fun _ => [])
    (fun xs ys => xs ++ ys) t.
Arguments term_logical_support {B} !t /.

(** Жёсткие eigen-имена формульного терма; связанные и логические имена
    собираются отдельными списками. *)
Definition term_eigen_support {B} (t : term B) : list variable :=
  term_fold (fun _ => []) (fun x => [x]) (fun _ => []) (fun _ => [])
    (fun xs ys => xs ++ ys) t.
Arguments term_eigen_support {B} !t /.

(** Runtime-терм не содержит связанных переменных: тип [Empty_set] пуст. *)
Definition runtime_term := term Empty_set.

(** Список констант терма с учётом обеих ветвей пары. *)
Definition term_constants (t : runtime_term) : list nat :=
  term_fold
    (fun _ => []) (fun _ => []) (fun _ => []) (fun c => [c])
    (fun xs ys => xs ++ ys) t.
Arguments term_constants !t /.

(** Любое конечное семейство термов имеет общую строгую границу констант. *)
Lemma term_constants_finite_bound :
    forall ts : list runtime_term, exists base,
      forall t c, In t ts -> In c (term_constants t) -> c < base.
Proof.
  intros ts.
  exists (open_ids_bound (flat_map term_constants ts)).
  intros t c Used InTerm. apply open_ids_bound_member.
  apply in_flat_map. exists t. auto.
Qed.

(** ** Раскрытие связанных имён через окружение *)

(** Типизированное лексическое окружение сопоставляет каждому связанному
    имени runtime-терм. *)
Definition environment (B : Type) := B -> runtime_term.

(** Начальное окружение не содержит связанных имён. *)
Definition closed_environment : environment Empty_set :=
  fun x => match x with end.

(** Раскрытие окружения заменяет только листья [BVar] и даёт исполняемый
    терм. Логические и eigen-имена сохраняются. *)
Fixpoint apply_bound_env {B} (env : environment B) (t : term B)
    : runtime_term :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar x => env x
  | Cst c => Cst c
  | Con a b => Con (apply_bound_env env a) (apply_bound_env env b)
  end.

(** Поточечное равенство окружений сохраняет раскрытие терма. *)
Lemma apply_bound_env_pointwise : forall B (t : term B) e e',
    (forall x, e x = e' x) -> apply_bound_env e t = apply_bound_env e' t.
Proof.
  intros B t; induction t; intros e e' E; simpl; try reflexivity.
  - apply E.
  - now rewrite (IHt1 e e' E), (IHt2 e e' E).
Qed.

(** В исполняемом терме нет связанных имён, поэтому раскрытие окружения
    его не меняет. *)
Lemma apply_bound_env_runtime : forall (env : environment Empty_set)
    (t : runtime_term),
    apply_bound_env env t = t.
Proof.
  intros env t. induction t as [x|x|x|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** При раскрытии терма логическое имя происходит либо из самого терма,
    либо из образа одного из действительно используемых связанных имён.
    Сохраняется полная пара имени, а не только его идентификатор. *)
Lemma apply_bound_env_logical_origin :
    forall B (t : term B) (env : environment B) x,
    In x (term_logical_support (apply_bound_env env t)) ->
    In x (term_logical_support t) \/
    exists b, In b (term_binder_support t) /\
      In x (term_logical_support (env b)).
Proof.
  intros B t. induction t; intros env x Used; simpl in *; try contradiction.
  - now left.
  - right. exists b. auto.
  - apply in_app_or in Used. destruct Used as [Left|Right].
    + destruct (IHt1 env x Left) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now left.
      * right. exists b. split; [apply in_or_app; now left|exact Image].
    + destruct (IHt2 env x Right) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now right.
      * right. exists b. split; [apply in_or_app; now right|exact Image].
Qed.

(** При раскрытии eigen-имя приходит только из самого терма или из
    значения реально использованного связанного имени. *)
Lemma apply_bound_env_eigen_origin :
    forall B (t : term B) (env : environment B) x,
    In x (term_eigen_support (apply_bound_env env t)) ->
    In x (term_eigen_support t) \/
    exists b, In b (term_binder_support t) /\
      In x (term_eigen_support (env b)).
Proof.
  intros B t. induction t; intros env x Used; simpl in *; try contradiction.
  - now left.
  - right. exists b. auto.
  - apply in_app_or in Used. destruct Used as [Left|Right].
    + destruct (IHt1 env x Left) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now left.
      * right. exists b. split; [apply in_or_app; now left|exact Image].
    + destruct (IHt2 env x Right) as [Free|[b [Binder Image]]].
      * left. apply in_or_app. now right.
      * right. exists b. split; [apply in_or_app; now right|exact Image].
Qed.

(** Окружение использует наблюдаемые логические имена на указанных позициях. *)
Definition environment_support_in {B} (env : environment B)
    (used : list B) observed :=
  forall b, In b used -> List.incl (term_logical_support (env b)) observed.

(** ** Свойства листьев и граница идентификаторов *)

(** Терм не имеет вида [LVar x]. Это не исключает логических имён в паре. *)
Definition not_logical_var (t : runtime_term) : Prop :=
  match t with LVar _ => False | _ => True end.

(** Допустимость листьев относительно двух независимых предикатов:
    [L] для логических переменных, [R] для жёстких. *)
Definition term_names_satisfy (L R : variable -> Prop) (t : runtime_term) : Prop :=
  @term_fold Empty_set Prop L R
    (fun empty_name => match empty_name with end) (fun _ => True) and t.
Arguments term_names_satisfy L R !t /.

(** Идентификаторы логических и eigen-имён слева направо, с повторами. *)
Definition term_ids (t : runtime_term) : list nat :=
  @term_fold Empty_set (list nat)
    (fun x => [fst x]) (fun x => [fst x]) (fun x => match x with end)
    (fun _ => []) (fun xs ys => xs ++ ys) t.
Arguments term_ids !t /.

(** Все идентификаторы переменных терма строго меньше границы [n]. *)
Definition ids_below n t := forall i, In i (term_ids t) -> i < n.

(** Увеличение границы сохраняет ограниченность идентификаторов;
    достаточно транзитивности неравенства. *)
Lemma ids_below_mono : forall n m t,
    n <= m -> ids_below n t -> ids_below m t.
Proof. unfold ids_below; intros; specialize (H0 _ H1); lia. Qed.

(** Ограниченность пары равносильна ограниченности её компонентов:
    список идентификаторов пары есть конкатенация списков компонентов. *)
Lemma ids_below_pair : forall n a b,
    ids_below n (Con a b) <-> ids_below n a /\ ids_below n b.
Proof.
  unfold ids_below; simpl; intros; split.
  - intros H; split; intros i I; apply H, in_or_app; auto.
  - intros [A B] i I; apply in_app_or in I; destruct I; auto.
Qed.

(** Каждый конечный runtime-терм имеет конечную границу идентификаторов. *)
Lemma runtime_ids_have_bound :
    forall t : runtime_term, exists limit, ids_below limit t.
Proof.
  induction t as [x|x|x|c|a [na A] b [nb B]].
  - exists (S (fst x)). unfold ids_below. simpl. intros i [E|[]]. lia.
  - exists (S (fst x)). unfold ids_below. simpl. intros i [E|[]]. lia.
  - destruct x.
  - exists 0. unfold ids_below. simpl. intros i [].
  - exists (Nat.max na nb). unfold ids_below in *.
    simpl. intros i Member. apply in_app_or in Member.
    destruct Member; [specialize (A i H)|specialize (B i H)]; lia.
Qed.

(** Синтаксическое равенство переменных разрешимо независимо от унификации:
    сравниваем их натуральные компоненты. *)
Definition variable_eq_dec : forall x y : variable, {x = y} + {x <> y}.
Proof.
  decide equality; apply Nat.eq_dec.
Defined.

(** Синтаксическое равенство термов разрешимо при разрешимом равенстве
    связанных имён; сравниваем конструкторы и их аргументы. *)
Definition term_eq_dec {B : Type}
    (binder_eq_dec : forall x y : B, {x = y} + {x <> y}) :
    forall x y : term B, {x = y} + {x <> y}.
Proof.
  decide equality; try apply binder_eq_dec; try apply variable_eq_dec;
    apply Nat.eq_dec.
Defined.

(** Для runtime-термов сравнение связанных имён невозможно, поскольку
    тип этих имён пуст. *)
Definition runtime_term_eq_dec :
    forall x y : runtime_term, {x = y} + {x <> y} :=
  term_eq_dec (fun x : Empty_set => match x with end).

(** ** Подстановка логических имён *)

(** Подстановка [rho] сопоставляет логическому имени терм, а не элемент
    модели. Она заменяет только листья [LVar], одновременно и без
    повторного обхода подставленных образов. *)
Fixpoint subst_logical (rho : variable -> runtime_term) (t : runtime_term)
    : runtime_term :=
  match t with
  | LVar x => rho x
  | EVar x => EVar x
  | BVar x => match x with end
  | Cst c => Cst c
  | Con a b => Con (subst_logical rho a) (subst_logical rho b)
  end.

(** Тождественная подстановка не меняет терм. *)
Lemma subst_logical_identity : forall t,
    subst_logical (fun x => LVar x) t = t.
Proof.
  induction t as [x | x | x | c | a IHa b IHb]; simpl; try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Одноточечная подстановка оставляет все прочие имена на месте. *)
Definition instance_single (x : variable) (u : runtime_term)
    (y : variable) : runtime_term :=
  if variable_eq_dec y x then u else LVar y.

(** Значение подстановки в единственной выделенной позиции. *)
Lemma instance_single_at : forall x u, instance_single x u x = u.
Proof.
  intros x u. unfold instance_single.
  destruct (variable_eq_dec x x); congruence.
Qed.

(** Две подстановки совпадают на переменных с идентификатором ниже границы. *)
Definition same_below n (rho sigma : variable -> runtime_term) :=
  forall x, fst x < n -> rho x = sigma x.

(** Совпадения ниже границы достаточно для одинакового применения к терму;
    индукция по терму разбирает переменную и компоненты пары. *)
Lemma subst_logical_same_below : forall n rho sigma t,
    ids_below n t -> same_below n rho sigma ->
    subst_logical rho t = subst_logical sigma t.
Proof.
  intros n rho sigma t; induction t as [x|x|x|c|a IH1 b IH2];
    intros B A; simpl; try reflexivity.
  - apply A, B; simpl; auto.
  - apply ids_below_pair in B as [Ba Bb]; f_equal; auto.
Qed.

(** В отличие от применения [subst_logical (instance_single old (LVar fresh))]
    ко всему терму, [rename_head] заменяет [old] только тогда, когда сам терм
    является логической переменной. Она не спускается в пару; её связь с
    разыменованием доказывается в [SubstitutionWalk]. *)
Definition rename_head old fresh (t : runtime_term) : runtime_term :=
  match t with
  | LVar v => instance_single old (LVar fresh) v
  | _ => t
  end.

(** ** Границы идентификаторов и уровней термов и подстановок *)

(** Терм допустим на уровне [level], если уровни всех его логических и
    eigen-переменных не превосходят [level]. Здесь не накладывается
    ограничение на идентификаторы и не проверяется принадлежность области
    мира Крипке. *)
Definition scoped_term (level : nat) (t : runtime_term) : Prop :=
  term_names_satisfy (fun x => snd x <= level) (fun x => snd x <= level) t.
Arguments scoped_term level !t /.

(** Корректность исполняемого терма при двух границах: идентификаторы
    строго ниже [bound], уровни не выше [level]. *)
Definition runtime_term_wf (bound level : nat) (t : runtime_term) : Prop :=
  ids_below bound t /\ scoped_term level t.

(** Подстановка допустима, если образ каждой переменной укладывается в её
    собственный уровень вселенной. *)
Definition scoped_instance (rho : variable -> runtime_term) : Prop :=
  forall x, scoped_term (snd x) (rho x).

(** Тождественная подстановка допустима: уровень переменной равен себе. *)
Lemma scoped_identity : scoped_instance (fun x => LVar x).
Proof. intros x; simpl; apply Nat.le_refl. Qed.

(** Для одноточечной подстановки достаточно проверить выделенный образ. *)
Lemma instance_single_scoped : forall x u,
    scoped_term (snd x) u -> scoped_instance (instance_single x u).
Proof.
  intros x u Scope y. unfold instance_single.
  destruct (variable_eq_dec y x) as [->|_]; [exact Scope|apply Nat.le_refl].
Qed.

(** Допустимость терма сохраняется при повышении уровня; индукция по терму
    сводит случай пары к её компонентам. *)
Lemma scoped_term_mono : forall t k l,
    k <= l -> scoped_term k t -> scoped_term l t.
Proof.
  induction t as [x | x | x | c | a IHa b IHb];
    intros k l Hkl H;
    cbn [scoped_term term_names_satisfy term_fold] in *; try lia; try trivial.
  destruct H as [Ha Hb]. split.
  - exact (IHa k l Hkl Ha).
  - exact (IHb k l Hkl Hb).
Qed.

(** Корректность runtime-терма сохраняется при увеличении обеих границ. *)
Lemma runtime_wf_mono : forall t n m k l,
    n <= m -> k <= l -> runtime_term_wf n k t -> runtime_term_wf m l t.
Proof.
  intros t n m k l N L [B S]; split.
  - eapply ids_below_mono; eauto.
  - eapply scoped_term_mono; eauto.
Qed.

(** Константа корректна при любой границе и на любом уровне. *)
Lemma runtime_wf_cst : forall n level (c : nat),
  runtime_term_wf n level (Cst c).
Proof.
  intros n level c. unfold runtime_term_wf; simpl.
  split; [intros i []|exact I].
Qed.

(** Голова списка корректна, если корректен каждый элемент списка
    и отдельно предъявлена корректность значения по умолчанию. *)
Lemma runtime_wf_hd_default : forall n level (dflt : runtime_term)
    (ts : list runtime_term),
  runtime_term_wf n level dflt ->
  Forall (runtime_term_wf n level) ts ->
  runtime_term_wf n level (hd dflt ts).
Proof.
  intros n level dflt ts D F. destruct ts as [|t0 ts'].
  - exact D.
  - exact (Forall_inv F).
Qed.

(** Хвост списка корректных runtime-термов тоже состоит из корректных термов. *)
Lemma runtime_wf_tl : forall n level (ts : list runtime_term),
  Forall (runtime_term_wf n level) ts ->
  Forall (runtime_term_wf n level) (tl ts).
Proof.
  intros n level ts F. destruct ts as [|t0 ts'].
  - exact F.
  - exact (Forall_inv_tail F).
Qed.

(** Верхняя оценка уровней произвольного конечного FOHH-терма. *)
Definition term_level (t : runtime_term) : nat :=
  @term_fold Empty_set nat (fun leaf_name => snd leaf_name)
    (fun leaf_name => snd leaf_name)
    (fun empty_name => match empty_name with end) (fun _ => 0) Nat.max t.
Arguments term_level !t /.

(** Каждый конечный терм допустим на вычисленном для него уровне. *)
Lemma term_level_scoped : forall t,
    scoped_term (term_level t) t.
Proof.
  induction t as [x|x|x|c|a IHa b IHb];
    cbn [scoped_term term_names_satisfy term_level term_fold]; try lia; try exact I.
  - destruct x.
  - split.
    + eapply scoped_term_mono; [apply Nat.le_max_l|exact IHa].
    + eapply scoped_term_mono; [apply Nat.le_max_r|exact IHb].
Qed.

(** Допустимая подстановка сохраняет допустимость терма: для переменной
    используем допустимость её образа и монотонность уровня. *)
Lemma subst_logical_scoped : forall t rho level,
    scoped_instance rho -> scoped_term level t ->
    scoped_term level (subst_logical rho t).
Proof.
  induction t as [x | x | x | c | a IHa b IHb];
    intros rho level Hr Ht; cbn [subst_logical].
  - eapply scoped_term_mono; [exact Ht | apply Hr].
  - exact Ht.
  - destruct x.
  - exact Ht.
  - destruct Ht as [Ha Hb]. split.
    + exact (IHa rho level Hr Ha).
    + exact (IHb rho level Hr Hb).
Qed.

(** ** Композиция и поглощение подстановок *)

(** Поточечная композиция применяет сначала [inner], затем [outer]. *)
Definition compose_instance (outer inner : variable -> runtime_term)
    : variable -> runtime_term :=
  fun x => subst_logical outer (inner x).

(** Внешняя подстановка поглощает внутреннюю, если композиция не меняет
    её образы. Равенство проверяется поточечно. *)
Definition instance_absorbs (outer inner : variable -> runtime_term) : Prop :=
  forall x, subst_logical outer (inner x) = outer x.

(** Поточечное поглощение распространяется на произвольный runtime-терм. *)
Lemma instance_absorbs_term : forall outer inner,
    instance_absorbs outer inner ->
    forall t, subst_logical outer (subst_logical inner t) = subst_logical outer t.
Proof.
  intros outer inner Abs t.
  induction t as [x|x|x|c|a IHa b IHb]; simpl; try reflexivity.
  - apply Abs.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Поточечная идемпотентность — поглощение подстановкой самой себя. *)
Lemma subst_logical_idempotent : forall rho,
    (forall x, subst_logical rho (rho x) = rho x) ->
    forall t, subst_logical rho (subst_logical rho t) = subst_logical rho t.
Proof. intro rho. exact (instance_absorbs_term rho rho). Qed.

(** Два последовательных применения равны поточечной композиции подстановок;
    индукция по терму раскрывает случай переменной и случай пары. *)
Lemma subst_logical_compose : forall rho sigma t,
    subst_logical rho (subst_logical sigma t) =
    subst_logical (fun x => subst_logical rho (sigma x)) t.
Proof.
  intros rho sigma t; induction t as [x | x | x | c | a IHa b IHb];
    simpl; try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Композиция допустимых подстановок допустима по сохранению допустимости
    при подстановке в каждый образ. *)
Lemma scoped_instance_compose : forall rho sigma,
    scoped_instance rho -> scoped_instance sigma ->
    scoped_instance (fun x => subst_logical rho (sigma x)).
Proof.
  intros rho sigma R S x; apply subst_logical_scoped; auto.
Qed.

(** ** Размер терма и замена имени *)

(** Число вершин терма: лист весит единицу, пара — единицу плюс размеры
    двух подтермов. *)
Definition term_size (t : runtime_term) : nat :=
  term_fold (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun left_size right_size => S (left_size + right_size)) t.

Arguments term_size !t /.

(** Вершина пары добавляет единицу к сумме размеров подтермов. *)
Lemma term_size_pair : forall a b,
  term_size (Con a b) = S (term_size a + term_size b).
Proof. reflexivity. Qed.

(** Каждый конструктор добавляет единицу к размеру терма. *)
Lemma term_size_positive : forall t, 0 < term_size t.
Proof.
  destruct t; simpl; lia.
Qed.

(** Замена одной переменной другой сохраняет размер терма; индукция по терму. *)
Lemma rename_logical_var_size : forall old fresh t,
    term_size (subst_logical (instance_single old (LVar fresh)) t) = term_size t.
Proof.
  intros old fresh t; induction t as [v|v|z|c|a IHa b IHb]; simpl.
  - unfold instance_single; destruct (variable_eq_dec v old); reflexivity.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - f_equal; f_equal; assumption.
Qed.

(** Как и размер, ограниченность индексов сохраняется при применении
    [instance_single old (LVar fresh)], если идентификатор нового имени
    ниже той же границы. Индукция по терму разбирает переменную и компоненты
    пары. *)
Lemma rename_logical_var_ids_below : forall t old fresh n,
    ids_below n t -> fst fresh < n ->
    ids_below n (subst_logical (instance_single old (LVar fresh)) t).
Proof.
  induction t as [v|v|z|c|a IH b IH']; intros old fresh n T F; simpl in *.
  - unfold instance_single. destruct (variable_eq_dec v old); simpl in *;
      unfold ids_below in *; simpl in *; intros i [<-|[]]; auto.
  - exact T.
  - destruct z.
  - exact T.
  - apply ids_below_pair in T as [A B]. apply ids_below_pair; split; auto.
Qed.

(** ** Вхождения логических имён и проверка циклов *)

(** Логическая переменная входит
    в себя и в пару, если входит хотя бы в одну её компоненту. Eigen-переменные
    и константы таких вхождений не создают. *)
Inductive occurs (x : variable) : runtime_term -> Prop :=
| Occurs_variable : occurs x (LVar x)
| Occurs_left : forall a b, occurs x a -> occurs x (Con a b)
| Occurs_right : forall a b, occurs x b -> occurs x (Con a b).

(** Ни одна отслеживаемая логическая переменная не встречается в
    runtime-терме. Это условие не запрещает eigen-переменные с теми же
    числовыми компонентами. *)
Definition rt_absent (vs : list variable) (t : runtime_term) : Prop :=
  forall v, In v vs -> ~ occurs v t.

(** Отсутствие в паре распадается на компоненты. *)
Lemma rt_absent_con : forall vs a b,
    rt_absent vs (Con a b) -> rt_absent vs a /\ rt_absent vs b.
Proof.
  intros vs a b H; split; intros v I O.
  - apply (H v I); now apply Occurs_left.
  - apply (H v I); now apply Occurs_right.
Qed.

(** Отсутствие отслеживаемых имён в [LVar x] влечёт [x ∉ vs]. *)
Lemma rt_absent_var_inv : forall vs x,
    rt_absent vs (LVar x) -> ~ In x vs.
Proof.
  intros vs x H I; apply (H x I); constructor.
Qed.

(** Отсутствие сохраняется при переходе к подсписку отслеживаемых имён. *)
Lemma rt_absent_mono : forall vs ws t,
    (forall v, In v ws -> In v vs) -> rt_absent vs t -> rt_absent ws t.
Proof.
  intros vs ws t S A v I; apply (A v (S v I)).
Qed.


(** На runtime-термах принадлежность списку поддержки равносильна
    индуктивному вхождению логической переменной. *)
Lemma runtime_support_occurs : forall (t : runtime_term) (x : variable),
    In x (term_logical_support t) <-> occurs x t.
Proof.
  induction t as [y|y|z|c|a IHa b IHb]; intros x; simpl.
  - split.
    + intros [E|[]]; subst; constructor.
    + intro H; inversion H; subst; auto.
  - split; [contradiction|intro H; inversion H].
  - destruct z.
  - split; [contradiction|intro H; inversion H].
  - rewrite in_app_iff, IHa, IHb. split.
    + intros [H|H]; [now apply Occurs_left|now apply Occurs_right].
    + intro H; inversion H; subst; auto.
Qed.

(** Корень результата замены либо уже встречался в терме, либо пришёл из [u]
    через вхождение [x]. Индукция по терму разбирает переменную и обе ветви пары. *)
Lemma occurs_bind_root : forall t x u y,
    occurs y (subst_logical (instance_single x u) t) ->
    occurs y t \/ (occurs x t /\ occurs y u).
Proof.
  induction t as [v|v|z|c|a IA b IB]; intros x u y O; simpl in O.
  - unfold instance_single in O.
    destruct (variable_eq_dec v x) as [E|E].
    + subst; right; split; [constructor|exact O].
    + inversion O; subst; left; constructor.
  - inversion O.
  - destruct z.
  - inversion O.
  - inversion O; subst.
    + match goal with H : occurs y (subst_logical _ a) |- _ =>
        destruct (IA _ _ _ H) as [A|[A B]] end.
      * left; now apply Occurs_left.
      * right; split; auto using Occurs_left.
    + match goal with H : occurs y (subst_logical _ b) |- _ =>
        destruct (IB _ _ _ H) as [A|[A B]] end.
      * left; now apply Occurs_right.
      * right; split; auto using Occurs_right.
Qed.

(** Теперь опишем действие переименования на вхождения. Каждое исходное
    вхождение сохраняется с соответствующим изменением имени; индукция следует
    пути вхождения в терме. Свежесть нового имени здесь не требуется. *)
Lemma occurs_root_rename : forall t old fresh v,
    occurs v t ->
    occurs (if variable_eq_dec v old then fresh else v)
      (subst_logical (instance_single old (LVar fresh)) t).
Proof.
  intros t old fresh v O; induction O; simpl.
  - unfold instance_single; destruct (variable_eq_dec v old); constructor.
  - now apply Occurs_left.
  - now apply Occurs_right.
Qed.

(** Обратно, каждое вхождение после переименования происходит из некоторого
    исходного вхождения. Без условия свежести разные исходные имена могут иметь
    один образ. Индукция по терму восстанавливает исходное имя и его образ. *)
Lemma occurs_root_rename_inv : forall t old fresh v,
    occurs v (subst_logical (instance_single old (LVar fresh)) t) ->
    exists w, occurs w t /\
      v = (if variable_eq_dec w old then fresh else w).
Proof.
  induction t as [w|w|z|c|a IH b IH']; intros old fresh v O; simpl in O.
  - unfold instance_single in O. destruct (variable_eq_dec w old) as [E|E].
    + subst w. inversion O; subst. exists old; split; [constructor|].
      destruct (variable_eq_dec old old); congruence.
    + inversion O; subst. exists w; split; [constructor|].
      destruct (variable_eq_dec w old); congruence.
  - inversion O.
  - destruct z.
  - inversion O.
  - inversion O; subst.
    + match goal with H : occurs v (subst_logical _ a) |- _ =>
        destruct (IH old fresh v H) as [w [W E]] end.
      exists w; split; [now apply Occurs_left|exact E].
    + match goal with H : occurs v (subst_logical _ b) |- _ =>
        destruct (IH' old fresh v H) as [w [W E]] end.
      exists w; split; [now apply Occurs_right|exact E].
Qed.

(** Свяжем вхождение с введёнными ранее границами: идентификатор встречающейся
    переменной входит в список идентификаторов терма. *)
Lemma occurs_id_in_term_ids : forall t x,
    occurs x t -> In (fst x) (term_ids t).
Proof.
  intros t x H; induction H; simpl; auto using in_or_app.
Qed.

(** Уровень входящей переменной не превышает уровня допустимого терма;
    индукция по свидетельству вхождения спускается по парам. *)
Lemma occurs_scoped : forall t k y,
    scoped_term k t -> occurs y t -> snd y <= k.
Proof.
  intros t k y S O; induction O; simpl in S; intuition.
Qed.

(** Поддержка допустимого runtime-терма содержится в прямоугольнике
    его границы и уровня. *)
Lemma runtime_support_rectangle : forall t n level x,
    runtime_term_wf n level t -> In x (term_logical_support t) ->
    In x (variable_rectangle n level).
Proof.
  intros t n level x [IDs Scope] Member.
  apply runtime_support_occurs in Member.
  apply variable_rectangle_member.
  - apply IDs. now apply occurs_id_in_term_ids.
  - eapply occurs_scoped; eassumption.
Qed.

(** Если переменная входит в терм, её образ не больше результата подстановки;
    индукция по вхождению учитывает положительный размер соседнего подтерма. *)
Lemma subst_logical_occurs_size : forall x t rho,
    occurs x t -> term_size (rho x) <= term_size (subst_logical rho t).
Proof.
  intros x t rho H; induction H; unfold term_size in *; simpl.
  - reflexivity.
  - lia.
  - lia.
Qed.

(** Образ переменной не может совпадать с образом содержащей её пары:
    иначе оценка размеров и положительность второго компонента противоречат
    друг другу. *)
Lemma subst_logical_occurs_pair : forall x a b rho,
    occurs x (Con a b) -> rho x <> subst_logical rho (Con a b).
Proof.
  intros x a b rho H E; inversion H as [|a' b' Hocc|a' b' Hocc]; subst.
  - pose proof (subst_logical_occurs_size _ _ rho Hocc) as Hsize.
    pose proof (term_size_positive (subst_logical rho b)).
    rewrite E in Hsize. unfold term_size in *. simpl in Hsize. lia.
  - pose proof (subst_logical_occurs_size _ _ rho Hocc) as Hsize.
    pose proof (term_size_positive (subst_logical rho a)).
    rewrite E in Hsize. unfold term_size in *. simpl in Hsize. lia.
Qed.

(** ** Подстановка решения в открытый терм *)

(** Вставка runtime-терма в терм с произвольным типом связанных имён. *)
Fixpoint lift_runtime {B} (t : runtime_term) : term B :=
  match t with
  | LVar x => LVar x
  | EVar x => EVar x
  | BVar x => match x with end
  | Cst c => Cst c
  | Con a b => Con (lift_runtime a) (lift_runtime b)
  end.

(** Вложение сохраняет список логических имён, включая порядок и повторы. *)
Lemma lift_runtime_logical_support : forall B (t : runtime_term),
    term_logical_support (lift_runtime (B := B) t) = term_logical_support t.
Proof.
  intros B t; induction t as [x|x|z|c|a IHa b IHb]; simpl.
  - reflexivity.
  - reflexivity.
  - destruct z.
  - reflexivity.
  - f_equal; assumption.
Qed.

(** Вложение runtime-терма в формулу с произвольным типом имён не меняет
    самих термов: при [B = Empty_set] операция [lift_runtime] — тождество. *)
Lemma lift_runtime_runtime : forall (t : runtime_term),
    @lift_runtime Empty_set t = t.
Proof.
  intros t. induction t as [x|x|x|c|a IHa b IHb]; simpl;
    try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Инстанцирование вставленного runtime-терма не зависит от окружения. *)
Lemma apply_bound_env_lift_runtime : forall B (env : environment B) t,
    apply_bound_env env (lift_runtime t) = t.
Proof.
  intros B env t; induction t as [x|x|x|c|a IHa b IHb];
    simpl; try reflexivity.
  - destruct x.
  - now rewrite IHa, IHb.
Qed.

(** Подстановка действует на свободные логические переменные, но оставляет
    связанные имена и eigen-переменные неизменными. *)
Fixpoint solution_term {B} (rho : variable -> runtime_term) (t : term B)
    : term B :=
  match t with
  | LVar x => lift_runtime (rho x)
  | EVar x => EVar x
  | BVar x => BVar x
  | Cst c => Cst c
  | Con a b => Con (solution_term rho a) (solution_term rho b)
  end.

(** Для любой подстановки логических переменных стандартная операция
    [solution_term] на runtime-терме совпадает с [subst_logical]. *)
Lemma solution_term_runtime : forall (rho : variable -> runtime_term)
    (t : runtime_term),
  solution_term rho t = subst_logical rho t.
Proof.
  intros rho t; induction t as [x|x|z|c|a IHa b IHb]; simpl;
    unfold subst_logical; simpl; try reflexivity.
  - rewrite lift_runtime_runtime. reflexivity.
  - destruct z.
  - now rewrite IHa, IHb.
Qed.

(** Тождественное решение не меняет терм, включая связанные имена. *)
Lemma solution_term_identity : forall B (t : term B),
    solution_term (fun x => LVar x) t = t.
Proof. intros B t; induction t; simpl; congruence. Qed.

(** Решение преобразует и лексическое окружение, а не только формулу. *)
Definition solution_environment {B} (rho : variable -> runtime_term)
    (env : environment B) : environment B := fun x => subst_logical rho (env x).

(** Раскрытие преобразованного терма и окружения совпадает с применением
    решения к раскрытому исходному терму. Для логического имени используется
    [apply_bound_env_lift_runtime], для связанного — образ в окружении. *)
Lemma apply_bound_env_solution_term : forall B (env : environment B) rho t,
    apply_bound_env (solution_environment rho env) (solution_term rho t) =
      subst_logical rho (apply_bound_env env t).
Proof.
  intros B env rho t; induction t; simpl; try reflexivity.
  - apply apply_bound_env_lift_runtime.
  - now rewrite IHt1, IHt2.
Qed.

(** ** Границы образов решения

    Сначала ограничим образы заданного списка имён. Прямоугольник даёт
    границу для всех допустимых исходных имён сразу, в том числе если
    не перечислены имена, чьи значения хранит окружение. *)

(** Граница покрывает все идентификаторы образов переменных заданного списка. *)
Definition open_solution_bound (xs : list variable)
    (rho : variable -> runtime_term) : nat :=
  open_ids_bound (flat_map (fun x => term_ids (rho x)) xs).

(** Конечный список даёт одну вычислимую границу для образов всех его
    переменных, без предположений о значениях решения вне этого списка. *)
Lemma open_solution_bound_correct : forall xs rho x,
    In x xs -> ids_below (open_solution_bound xs rho) (rho x).
Proof.
  intros xs rho x X i I. apply open_ids_bound_member.
  apply in_flat_map. exists x; auto.
Qed.

(** Граница учитывает образы всех потенциально встречающихся исходных
    переменных, не перечисляя тип связанных имён. *)
Definition open_rectangle_bound n level rho :=
  Nat.max n (open_solution_bound (variable_rectangle n level) rho).

(** Для любой исходно допустимой пары её образ находится ниже границы. *)
Lemma open_rectangle_bound_image : forall n level rho x,
    fst x < n -> snd x <= level ->
    ids_below (open_rectangle_bound n level rho) (rho x).
Proof.
  intros n level rho x I L. eapply ids_below_mono.
  - unfold open_rectangle_bound. apply Nat.le_max_r.
  - apply open_solution_bound_correct. now apply variable_rectangle_member.
Qed.

(** Применение допустимого решения к ограниченному runtime-терму сохраняет
    уровень и ограничивается вычисленной границей прямоугольника. *)
Lemma open_rectangle_instance_wf : forall t n level rho,
    scoped_instance rho -> runtime_term_wf n level t ->
    runtime_term_wf (open_rectangle_bound n level rho) level (subst_logical rho t).
Proof.
  intros t n level rho SC [Ids Scope]. split.
  - revert Ids Scope. induction t as [x|x|x|c|a IH b IH'];
      intros Ids Scope; simpl in *.
    + apply open_rectangle_bound_image; [|exact Scope].
      apply (Ids (fst x)); simpl; auto.
    + unfold ids_below in *. simpl in *. intros i [<-|[]].
      specialize (Ids (fst x) (or_introl eq_refl)).
      unfold open_rectangle_bound. pose proof (Nat.le_max_l n
        (open_solution_bound (variable_rectangle n level) rho)); lia.
    + destruct x.
    + unfold ids_below; simpl; intuition.
    + apply ids_below_pair in Ids as [A B0]. destruct Scope as [C D].
      apply ids_below_pair. split; auto.
  - now apply subst_logical_scoped.
Qed.
